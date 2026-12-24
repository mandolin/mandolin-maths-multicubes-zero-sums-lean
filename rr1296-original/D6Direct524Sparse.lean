import D6Direct524Source
namespace D6Direct524Sparse
open D6Direct524Source D6Direct524Data D6DirectWeightedBasisCore
def denseRow (r:Nat):List (Nat×Six Int):=(List.range 45).map (fun j=>(j,sourceRow r j))
def sparseRow (r:Nat):List (Nat×Six Int):=(denseRow r).filter (fun z=>!decide (z.2=(zero6:Six Int)))
end D6Direct524Sparse

