#!/usr/bin/env python3
"""Verify frozen RR1296 originals without changing source or Lake locks."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parent.parent
CACHE = ROOT / ".rr1296-ci-cache"
OLEANS = CACHE / "oleans"
STATE = CACHE / "fingerprints.json"
REPORT = CACHE / "build-summary.tsv"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}

def sha(data):
    return hashlib.sha256(data).hexdigest()

def preflight():
    names = [line.strip() for line in (ROOT / "BUILD_ORDER.txt").read_text().splitlines() if line.strip()]
    if len(names) < 2122 or len(set(names)) != len(names):
        raise RuntimeError(f"Expected at least 2122 unique roots, got {len(names)} / {len(set(names))}")
    expected = {}
    for line in (ROOT / "SOURCE_SHA256.txt").read_text().splitlines():
        m = re.fullmatch(r"([0-9a-fA-F]{64})\s+\*?(.+\.lean)", line.strip())
        if not m:
            raise RuntimeError(f"Invalid SHA-256 manifest line: {line[:120]!r}")
        digest, file = m.groups()
        if file in expected:
            raise RuntimeError(f"Duplicate SHA entry: {file}")
        expected[file] = digest.lower()
    paths = {n: n.replace(".", "/") + ".lean" for n in names}
    if set(paths.values()) != set(expected):
        raise RuntimeError("Source inventory does not match frozen SHA-256 manifest")
    actual = {str(p.relative_to(ROOT)) for p in ROOT.rglob("*.lean") if ".lake" not in p.parts}
    if actual != set(expected):
        raise RuntimeError("Unexpected or missing Lean sources in frozen subproject")
    source, hashes = {}, {}
    for name, path in paths.items():
        raw = (ROOT / path).read_bytes()
        digest = sha(raw)
        if digest != expected[path]:
            raise RuntimeError(f"Source hash mismatch: {path}")
        source[name] = raw.decode("utf-8-sig")
        hashes[name] = digest
    known, seen, deps = set(names), set(), {}
    for name in names:
        imported = [t for line in re.findall(r"^\s*import\s+([^\n]+)", source[name], re.M)
                    for t in line.split("--", 1)[0].split()]
        deps[name] = [t for t in imported if t in known]
        not_yet = [t for t in deps[name] if t not in seen]
        if not_yet:
            raise RuntimeError(f"Non-topological BUILD_ORDER: {name} before {not_yet[:5]}")
        seen.add(name)
    baseline = sha(b"\0".join((ROOT / n).read_bytes()
                             for n in ("lean-toolchain", "lakefile.toml", "lake-manifest.json")))
    fingerprints = {}
    for name in names:
        fingerprints[name] = sha(json.dumps([baseline, name, hashes[name],
            [(d, fingerprints[d]) for d in deps[name]]], separators=(",", ":")).encode())
    print(f"Static verified: {len(names)} roots; {sum(map(len, deps.values()))} local import edges; baseline={baseline[:16]}", flush=True)
    return names, paths, source, deps, fingerprints

def audit(source, output, name):
    if "sorryAx" in output or "declaration uses" in output and "sorry" in output:
        raise RuntimeError(f"Sorry axiom present: {name}")
    expected = len(re.findall(r"^\s*#print axioms\s+", source, re.M))
    reports = re.findall(r"depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms", output)
    if len(reports) < expected:
        raise RuntimeError(f"{name}: expected {expected} explicit axiom reports, got {len(reports)}")
    for report in reports:
        used = {a.strip() for a in report.split(",") if a.strip()}
        if used - ALLOWED:
            raise RuntimeError(f"{name}: unexpected axioms {sorted(used - ALLOWED)}")
    return expected

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--limit", type=int, default=75)
    parser.add_argument("--preflight-only", action="store_true")
    args = parser.parse_args()
    names, paths, source, deps, fingerprints = preflight()
    if args.limit == 0:
        args.limit = len(names)
    if not 1 <= args.limit <= len(names):
        parser.error(f"limit must be 0 (all) or within 1..{len(names)}")
    if args.preflight_only:
        return 0
    OLEANS.mkdir(parents=True, exist_ok=True)
    try:
        previous = json.loads(STATE.read_text())
    except (OSError, ValueError):
        previous = {}
    state, status = dict(previous), {}
    env = dict(os.environ)
    env["LEAN_PATH"] = str(OLEANS) + os.pathsep + env.get("LEAN_PATH", "")
    passed, cached, failed, audits = 0, 0, [], 0
    audit_repairs = 0
    cached_audits = 0
    identities = {}
    started = time.monotonic()
    try:
        for index, name in enumerate(names[:args.limit], 1):
            output_file = OLEANS / (name.replace(".", "/") + ".olean")
            if any(status.get(d) in ("blocked", "failed") for d in deps[name]):
                status[name] = "blocked"
                continue
            dep_outputs = {d: identities[d] for d in deps[name]}
            receipt = previous.get(name)
            if isinstance(receipt, dict) and output_file.is_file():
                obj = sha(output_file.read_bytes())
                evidence = receipt.get("audit_output")
                if (receipt.get("input") == fingerprints[name] and
                    receipt.get("deps") == dep_outputs and
                    receipt.get("object") == obj and isinstance(evidence, str) and
                    receipt.get("audit_sha") == sha(evidence.encode())):
                    try:
                        count = audit(source[name], evidence, name)
                        if count != receipt.get("audit_count"):
                            raise RuntimeError("Cached audit count mismatch")
                    except RuntimeError:
                        # The trusted object hash still binds the previous output to this source.
                        # Re-render axiom names in the same locked Lean environment using the
                        # compiled object; never silently widen the axiom allowlist.
                        rendered = subprocess.run(["lean", "-Dpp.fullNames=true", paths[name]],
                            cwd=ROOT, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            text=True, errors="replace")
                        if rendered.returncode:
                            print(f"CACHE AUDIT REPRINT FAILED {name}: {rendered.stdout[-5000:]}", flush=True)
                        else:
                            try:
                                new_count = audit(source[name], rendered.stdout, name)
                                if new_count != receipt.get("audit_count"):
                                    raise RuntimeError("Reprinted audit count mismatch")
                            except RuntimeError as exc:
                                print(f"CACHE AUDIT REPRINT INVALID {name}: {exc}", flush=True)
                            else:
                                receipt["audit_output"] = rendered.stdout
                                receipt["audit_sha"] = sha(rendered.stdout.encode())
                                state[name] = receipt
                                count = new_count
                                audit_repairs += 1
                                identities[name] = obj
                                status[name] = "cached"
                                cached += 1
                                cached_audits += count
                                continue
                    else:
                        identities[name] = obj
                        status[name] = "cached"
                        cached += 1
                        cached_audits += count
                        continue
            output_file.parent.mkdir(parents=True, exist_ok=True)
            output_file.unlink(missing_ok=True)
            result = subprocess.run(["lean", "-Dpp.fullNames=true", "-o", str(output_file), paths[name]],
                cwd=ROOT, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                text=True, errors="replace")
            if result.returncode:
                status[name] = "failed"
                state.pop(name, None)
                output_file.unlink(missing_ok=True)
                failed.append(name)
                print(f"COMPILATION FAILED [{index}/{args.limit}] {name}\n{result.stdout[-12000:]}", flush=True)
                continue
            try:
                audits += audit(source[name], result.stdout, name)
            except RuntimeError as exc:
                status[name] = "failed"
                state.pop(name, None)
                output_file.unlink(missing_ok=True)
                failed.append(name)
                print(f"AXIOM AUDIT FAILED [{index}/{args.limit}] {exc}\n{result.stdout[-6000:]}", flush=True)
                continue
            obj = sha(output_file.read_bytes())
            identities[name] = obj
            state[name] = {"input": fingerprints[name], "deps": dep_outputs,
                "object": obj, "audit_output": result.stdout,
                "audit_sha": sha(result.stdout.encode()),
                "audit_count": len(re.findall(r"^\s*#print axioms\s+", source[name], re.M))}
            status[name] = "passed"
            passed += 1
            if index <= 12 or index % 25 == 0 or index == args.limit:
                print(f"PASS [{index}/{args.limit}] {name} ({time.monotonic()-started:.0f}s)", flush=True)
    finally:
        STATE.parent.mkdir(parents=True, exist_ok=True)
        STATE.write_text(json.dumps(state, sort_keys=True) + "\n")
        REPORT.write_text("module\tstatus\n" +
            "".join(f"{n}\t{status[n]}\n" for n in names[:args.limit] if n in status))
    blocked = sum(s == "blocked" for s in status.values())
    print(f"SUMMARY prefix={args.limit} new={passed} cached={cached} failed={len(failed)} blocked={blocked} explicit_axiom_checks_new={audits} explicit_axiom_checks_cached={cached_audits} reprinted_audits={audit_repairs}", flush=True)
    return int(bool(failed or blocked))

if __name__ == "__main__":
    try:
        sys.exit(main())
    except (RuntimeError, OSError, UnicodeDecodeError) as exc:
        print(f"RR1296 VALIDATION ERROR: {exc}", file=sys.stderr)
        sys.exit(2)
