import D5FixedTableShared
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
namespace D5FullFixedLabel5
def piv : Array Nat := #[0,1,2,3,12,13]
def kept : Array Nat := #[4,5,6,7,8,9,10,11,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29]
def weights : Array Nat := #[1,2,4,8,16,32,64,128,256,512,1024,2048,32,64,128,256,512,1024,2048,4096,8192,16384,1024,2048,4096,8192,16384,32768,65536,131072]
def scales : Array Nat := #[16,32,64,128,256,512,1024,2048,128,256,512,1024,2048,4096,8192,16384,1024,2048,4096,8192,16384,32768,65536,131072]
def T : Array (Array (Array Int)) := #[#[#[(-16),0,0,0,0,0],#[32,0,0,0,0,0],#[(-64),0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[(-1024),0,0,0,0,0],#[2048,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0]],#[#[(-8),0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[(-64),0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[(-512),0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0]],#[#[0,0,0,0,0,0],#[(-8),0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[(-64),0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[(-512),0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0]],#[#[2,0,0,0,0,0],#[(-4),0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[(-64),0,0,0,0,0],#[128,0,0,0,0,0],#[(-256),0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0]],#[#[1,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0]],#[#[0,0,0,0,0,0],#[1,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0]],#[#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[1,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0]],#[#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[1,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0]],#[#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[1,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0]],#[#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[1,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0]],#[#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[1,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0]],#[#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[1,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0]],#[#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[(-4),0,0,0,0,0],#[0,0,0,0,0,0],#[(-16),0,0,0,0,0],#[0,0,0,0,0,0],#[(-64),0,0,0,0,0],#[0,0,0,0,0,0],#[(-256),0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0]],#[#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[(-4),0,0,0,0,0],#[0,0,0,0,0,0],#[(-16),0,0,0,0,0],#[0,0,0,0,0,0],#[(-64),0,0,0,0,0],#[0,0,0,0,0,0],#[(-256),0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0]],#[#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[1,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0]],#[#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[1,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0]],#[#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[1,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0]],#[#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[1,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0]],#[#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[1,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0]],#[#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[1,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0]],#[#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[1,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0]],#[#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[1,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0]],#[#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[1,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0]],#[#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[1,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0]],#[#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[1,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0]],#[#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[1,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0]],#[#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[1,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0]],#[#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[1,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0]],#[#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[1,0,0,0,0,0],#[0,0,0,0,0,0]],#[#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[1,0,0,0,0,0]]]
def Fnum : Array (Array (Array Int)) := #[#[#[1,0,0,0,0,0],#[(-1),0,0,0,0,0],#[1,0,0,0,0,0],#[(-1),0,0,0,0,0],#[1,0,0,0,0,0],#[(-1),0,0,0,0,0],#[1,0,0,0,0,0],#[(-1),0,0,0,0,0],#[1,0,0,0,0,0],#[(-1),0,0,0,0,0],#[1,0,0,0,0,0],#[(-1),0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0]],#[#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[1,0,0,0,0,0],#[(-1),0,0,0,0,0],#[1,0,0,0,0,0],#[(-1),0,0,0,0,0],#[1,0,0,0,0,0],#[(-1),0,0,0,0,0],#[1,0,0,0,0,0],#[(-1),0,0,0,0,0],#[1,0,0,0,0,0],#[(-1),0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0]],#[#[1,0,0,0,0,0],#[0,0,0,0,0,0],#[(-1),0,0,0,0,0],#[1,0,0,0,0,0],#[0,0,0,0,0,0],#[(-1),0,0,0,0,0],#[1,0,0,0,0,0],#[0,0,0,0,0,0],#[(-1),0,0,0,0,0],#[1,0,0,0,0,0],#[0,0,0,0,0,0],#[(-1),0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0]],#[#[0,0,0,0,0,0],#[1,0,0,0,0,0],#[(-1),0,0,0,0,0],#[0,0,0,0,0,0],#[1,0,0,0,0,0],#[(-1),0,0,0,0,0],#[0,0,0,0,0,0],#[1,0,0,0,0,0],#[(-1),0,0,0,0,0],#[0,0,0,0,0,0],#[1,0,0,0,0,0],#[(-1),0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0]],#[#[1,0,0,0,0,0],#[1,0,0,0,0,0],#[1,0,0,0,0,0],#[1,0,0,0,0,0],#[1,0,0,0,0,0],#[1,0,0,0,0,0],#[1,0,0,0,0,0],#[1,0,0,0,0,0],#[1,0,0,0,0,0],#[1,0,0,0,0,0],#[1,0,0,0,0,0],#[1,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0]],#[#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[1,0,0,0,0,0],#[1,0,0,0,0,0],#[1,0,0,0,0,0],#[1,0,0,0,0,0],#[1,0,0,0,0,0],#[1,0,0,0,0,0],#[1,0,0,0,0,0],#[1,0,0,0,0,0],#[1,0,0,0,0,0],#[1,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0]]]
def Fden : Array Nat := #[1,1,1,1,1,1]
def monExps : Array (Array Nat) := #[#[0,0],#[1,0],#[2,0],#[3,0],#[4,0],#[5,0],#[6,0],#[7,0],#[8,0],#[9,0],#[10,0],#[11,0],#[0,1],#[1,1],#[2,1],#[3,1],#[4,1],#[5,1],#[6,1],#[7,1],#[8,1],#[9,1],#[0,2],#[1,2],#[2,2],#[3,2],#[4,2],#[5,2],#[6,2],#[7,2]]
def N : Nat := 30
def M : Nat := 6
def sparseSel : Array (List (Nat×Nat)) := #[[(1,0),(3,0),(4,0)],[(2,0),(3,0),(5,0)],[(6,0)],[(1,0),(7,0)],[(2,0),(8,0)],[(3,0),(9,0)],[(1,0),(3,0),(10,0)],[(2,0),(3,0),(11,0)],[(12,0),(14,0)],[(13,0),(15,0)],[(12,0),(16,0)],[(13,0),(17,0)],[(12,0),(18,0)],[(13,0),(19,0)],[(12,0),(20,0)],[(13,0),(21,0)],[(22,0)],[(23,0)],[(24,0)],[(25,0)],[(26,0)],[(27,0)],[(28,0)],[(29,0)]]
def get {a:Type}[Inhabited a](x:Array a)(i:Nat):a := x[i]?.getD default
def t (j c h:Nat):Int := get (get (get T j) c) h
def w (j:Nat):Nat := get weights j
def L (c:Nat):Nat := get scales c
def f (r j h:Nat):Int := get (get (get Fnum r) j) h
def den (r:Nat):Nat := get Fden r
def b (j c h:Nat):Rat := (t j c h:Rat)*(w j:Rat)/(L c:Rat)
def ratio (j c h:Nat):Rat := b j c h/(w j:Rat)
def checkWeight : Bool := (List.range N).all fun j =>
  w j == 2^(get (get monExps j) 0)*32^(get (get monExps j) 1) && w j > 0
def checkShape : Bool := T.size == N && scales.size == 24 && weights.size == N &&
  Fnum.size == M && Fden.size == M &&
  (T.toList.all fun row => row.size == 24 && row.toList.all (fun x => x.size == 6)) &&
  (Fnum.toList.all fun row => row.size == N && row.toList.all (fun x => x.size == 6)) &&
  Fden.toList.all (· > 0)
def checkPivot : Bool := piv.size == M && kept.size == 24 &&
  piv.toList.all (· < N-6) &&
  kept.toList.drop 18 == List.range' (N-6) 6 &&
  ((List.range N).all fun j => ((piv.toList.filter (· == j)).length+(kept.toList.filter (· == j)).length)==1)
def checkKept : Bool := (List.range 24).all fun r => (List.range 24).all fun c =>
  (List.range 6).all fun h => (w (get kept r):Int)*t (get kept r) c h ==
    (if r=c && h=0 then (L c:Int) else 0)
def ratioDen (j c h:Nat):Nat := L c / Nat.gcd (L c) (t j c h).natAbs
def checkLCM (c:Nat):Bool := L c > 0 &&
   (List.range N).foldl (fun z j =>
    (List.range 6).foldl (fun q h => Nat.lcm q (ratioDen j c h)) z) 1 == L c
def lane (i j:Nat):Nat := (i%3+j%3)%3+3*((i/3+j/3)%2)
def fac (i j:Nat):Int := (if i%3+j%3>=3 then 2 else 1)*(if i/3+j/3>=2 then -1 else 1)
def rowNonzero (r:Nat):List (Nat×Nat) :=
 ((List.range N).flatMap fun j => (List.range 6).map fun h => (j,h)).filter
   (fun p => f r p.1 p.2 != 0)
def other (i h:Nat):Nat := (h%3+3-i%3)%3+3*((h/3+2-i/3)%2)
theorem lane_unique : (List.range 6).all (fun i => (List.range 6).all fun h =>
  ((List.range 6).filter (fun v => lane i v==h)) == [other i h]) = true := by decide
def kernelInt (r c h:Nat):Int := (rowNonzero r).foldl (fun s p =>
  let j := p.1; let i := p.2; let v := other i h
  s+f r j i*(w j:Int)*t j c v*fac i v) 0
def checkKernelRow (r:Nat):Bool := (List.range 24).all fun c =>
   (List.range 6).all fun h => kernelInt r c h == 0
theorem actual_weights : checkWeight=true := by decide
theorem actual_shapes : checkShape=true := by decide
theorem actual_partition : checkPivot=true := by decide
theorem actual_kept : checkKept=true := by decide

def sparsePairs (c:Nat):List (Nat×Nat):=get sparseSel c
def checkSparse (c:Nat):Bool :=
 (L c>0) && ((sparsePairs c).all (fun p=>decide (p.1<N ∧ p.2<6)) &&
    ((sparsePairs c).foldl (fun a p=>Nat.lcm a (ratioDen p.1 c p.2)) 1 == L c))
theorem lcm_via_sparse (c:Nat)(h:checkSparse c=true):checkLCM c=true := by
  simp only [checkSparse,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  have hs : ∀p∈sparsePairs c,p.1<N ∧ p.2<6 := by
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp h.2.1) p hp)
  have H := D5LcmFinsetBridge.sparse_lcm_sufficient N
    (fun j k=>ratioDen j c k) (L c) (sparsePairs c) hs
    (fun j _ k _=>D5LcmFinsetBridge.ratioDen_dvd (t j c k) (L c)) h.2.2
  simp only [checkLCM,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
  exact ⟨h.1,H⟩
#print axioms lcm_via_sparse
theorem actual_lcm_0 : checkLCM 0=true := lcm_via_sparse 0 (by decide)
theorem actual_lcm_1 : checkLCM 1=true := lcm_via_sparse 1 (by decide)
theorem actual_lcm_2 : checkLCM 2=true := lcm_via_sparse 2 (by decide)
theorem actual_lcm_3 : checkLCM 3=true := lcm_via_sparse 3 (by decide)
theorem actual_lcm_4 : checkLCM 4=true := lcm_via_sparse 4 (by decide)
theorem actual_lcm_5 : checkLCM 5=true := lcm_via_sparse 5 (by decide)
theorem actual_lcm_6 : checkLCM 6=true := lcm_via_sparse 6 (by decide)
theorem actual_lcm_7 : checkLCM 7=true := lcm_via_sparse 7 (by decide)
theorem actual_lcm_8 : checkLCM 8=true := lcm_via_sparse 8 (by decide)
theorem actual_lcm_9 : checkLCM 9=true := lcm_via_sparse 9 (by decide)
theorem actual_lcm_10 : checkLCM 10=true := lcm_via_sparse 10 (by decide)
theorem actual_lcm_11 : checkLCM 11=true := lcm_via_sparse 11 (by decide)
theorem actual_lcm_12 : checkLCM 12=true := lcm_via_sparse 12 (by decide)
theorem actual_lcm_13 : checkLCM 13=true := lcm_via_sparse 13 (by decide)
theorem actual_lcm_14 : checkLCM 14=true := lcm_via_sparse 14 (by decide)
theorem actual_lcm_15 : checkLCM 15=true := lcm_via_sparse 15 (by decide)
theorem actual_lcm_16 : checkLCM 16=true := lcm_via_sparse 16 (by decide)
theorem actual_lcm_17 : checkLCM 17=true := lcm_via_sparse 17 (by decide)
theorem actual_lcm_18 : checkLCM 18=true := lcm_via_sparse 18 (by decide)
theorem actual_lcm_19 : checkLCM 19=true := lcm_via_sparse 19 (by decide)
theorem actual_lcm_20 : checkLCM 20=true := lcm_via_sparse 20 (by decide)
theorem actual_lcm_21 : checkLCM 21=true := lcm_via_sparse 21 (by decide)
theorem actual_lcm_22 : checkLCM 22=true := lcm_via_sparse 22 (by decide)
theorem actual_lcm_23 : checkLCM 23=true := lcm_via_sparse 23 (by decide)
theorem actual_kernel_0 : checkKernelRow 0=true := by decide
theorem actual_kernel_1 : checkKernelRow 1=true := by decide
theorem actual_kernel_2 : checkKernelRow 2=true := by decide
theorem actual_kernel_3 : checkKernelRow 3=true := by decide
theorem actual_kernel_4 : checkKernelRow 4=true := by decide
theorem actual_kernel_5 : checkKernelRow 5=true := by decide
#print axioms lane_unique
#print axioms actual_weights
#print axioms actual_shapes
#print axioms actual_partition
#print axioms actual_kept
#print axioms actual_lcm_0
#print axioms actual_lcm_1
#print axioms actual_lcm_2
#print axioms actual_lcm_3
#print axioms actual_lcm_4
#print axioms actual_lcm_5
#print axioms actual_lcm_6
#print axioms actual_lcm_7
#print axioms actual_lcm_8
#print axioms actual_lcm_9
#print axioms actual_lcm_10
#print axioms actual_lcm_11
#print axioms actual_lcm_12
#print axioms actual_lcm_13
#print axioms actual_lcm_14
#print axioms actual_lcm_15
#print axioms actual_lcm_16
#print axioms actual_lcm_17
#print axioms actual_lcm_18
#print axioms actual_lcm_19
#print axioms actual_lcm_20
#print axioms actual_lcm_21
#print axioms actual_lcm_22
#print axioms actual_lcm_23
open D5FixedCoreBridge
theorem weight_positive (j:Nat)(hj:j<N):w j>0 := by
  have H := (List.all_eq_true.mp actual_weights) j (List.mem_range.mpr hj)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at H
  exact H.2
theorem allLCM (c:Nat)(hc:c<24) : checkLCM c=true := by
  have H : c=0 ∨ c=1 ∨ c=2 ∨ c=3 ∨ c=4 ∨ c=5 ∨ c=6 ∨ c=7 ∨ c=8 ∨ c=9 ∨ c=10 ∨ c=11 ∨ c=12 ∨ c=13 ∨ c=14 ∨ c=15 ∨ c=16 ∨ c=17 ∨ c=18 ∨ c=19 ∨ c=20 ∨ c=21 ∨ c=22 ∨ c=23 := by omega
  rcases H with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact actual_lcm_0
  · exact actual_lcm_1
  · exact actual_lcm_2
  · exact actual_lcm_3
  · exact actual_lcm_4
  · exact actual_lcm_5
  · exact actual_lcm_6
  · exact actual_lcm_7
  · exact actual_lcm_8
  · exact actual_lcm_9
  · exact actual_lcm_10
  · exact actual_lcm_11
  · exact actual_lcm_12
  · exact actual_lcm_13
  · exact actual_lcm_14
  · exact actual_lcm_15
  · exact actual_lcm_16
  · exact actual_lcm_17
  · exact actual_lcm_18
  · exact actual_lcm_19
  · exact actual_lcm_20
  · exact actual_lcm_21
  · exact actual_lcm_22
  · exact actual_lcm_23

theorem scale_positive (c:Nat)(hc:c<24): L c>0 := by
  have H := allLCM c hc
  simp only [checkLCM, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at H
  exact H.1
def lcmRat (c:Nat):Nat :=
  (List.range N).foldl (fun z j =>
    (List.range 6).foldl (fun q h=>Nat.lcm q (ratio j c h).den) z) 1
theorem actual_lcmRat (c:Nat)(hc:c<24):lcmRat c=L c := by
  unfold lcmRat
  rw [foldl_lcm_two_congr (List.range N) (List.range 6)
    (fun j h=>(ratio j c h).den) (fun j h=>ratioDen j c h) 1]
  · have H:=allLCM c hc
    simp only [checkLCM, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at H
    exact H.2
  · intro j hj h hh
    exact ratio_den (t j c h) (w j) (L c) (Nat.ne_of_gt (weight_positive j (List.mem_range.mp hj))) (Nat.ne_of_gt (scale_positive c hc))
theorem actual_sourceT_all (j c h:Nat)(hj:j<N)(hc:c<24):
   (ratio j c h*(lcmRat c:Rat)).num=t j c h := by
   rw [actual_lcmRat c hc]
   exact raw_scale_recovers (t j c h) (w j) (L c)
     (Nat.ne_of_gt (weight_positive j hj)) (Nat.ne_of_gt (scale_positive c hc))
theorem allKernel (r:Nat)(hr:r<M):checkKernelRow r=true := by
  have H : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 := by unfold M at hr; omega
  rcases H with rfl|rfl|rfl|rfl|rfl|rfl
  · exact actual_kernel_0
  · exact actual_kernel_1
  · exact actual_kernel_2
  · exact actual_kernel_3
  · exact actual_kernel_4
  · exact actual_kernel_5
theorem kernelInt_all (r c h:Nat)(hr:r<M)(hc:c<24)(hh:h<6): kernelInt r c h=0 := by
  have H:=allKernel r hr
  unfold checkKernelRow at H
  have J:=(List.all_eq_true.mp H) c (List.mem_range.mpr hc)
  have K:=(List.all_eq_true.mp J) h (List.mem_range.mpr hh)
  simpa only [beq_iff_eq] using K
def kNum (r c h:Nat)(p:Nat×Nat):Int :=
 let j:=p.1; let i:=p.2; let v:=other i h
 f r j i*(w j:Int)*t j c v*fac i v
def kRat (r c h:Nat)(p:Nat×Nat):Rat :=
 let j:=p.1; let i:=p.2; let v:=other i h
 ((f r j i:Rat)/(den r:Rat))*b j c v*(fac i v:Rat)
def densePairs : List (Nat×Nat) :=
 (List.range N).flatMap fun j=>(List.range 6).map fun h=>(j,h)
def kRatDense (r c h:Nat):Rat :=
 densePairs.foldl (fun z p=>z+kRat r c h p) 0
theorem actual_rat_kernel (r c h:Nat)(hr:r<M)(hc:c<24)(hh:h<6):kRatDense r c h=0 := by
  have K : (rowNonzero r).foldl (fun z p=>z+kNum r c h p) 0=0 := kernelInt_all r c h hr hc hh
  have R := foldl_rat_from_int (rowNonzero r) (kNum r c h) (kRat r c h) ((den r*L c:Nat):Rat)
     (fun p => term_eq (f r p.1 p.2) (t p.1 c (other p.2 h)) (fac p.2 (other p.2 h)) (w p.1) (den r) (L c)) K
  unfold kRatDense
  change (densePairs.filter (fun p=>f r p.1 p.2!=0)).foldl (fun z p=>z+kRat r c h p) 0=0 at R
  rw [foldl_rat_filter_zero] at R
  · exact R
  · intro p hp
    have H:f r p.1 p.2=0 := by simpa [bne_iff_ne] using hp
    simp [kRat,H,Rat.div_def]
#print axioms weight_positive
#print axioms allLCM
#print axioms scale_positive
#print axioms actual_lcmRat
#print axioms actual_sourceT_all
#print axioms actual_kernel_0
#print axioms actual_kernel_1
#print axioms actual_kernel_2
#print axioms actual_kernel_3
#print axioms actual_kernel_4
#print axioms actual_kernel_5
#print axioms allKernel
#print axioms kernelInt_all
#print axioms actual_rat_kernel
theorem actual_lcm_minimal (c:Nat)(hc:c<24)(m:Nat) :
  L c∣m ↔ ∀j<N,∀h<6,(ratio j c h).den∣m :=
 D5LcmFinsetBridge.source_lcm_equiv N (fun j h=>(ratio j c h).den) (L c)
   (actual_lcmRat c hc) m
theorem foldl_step_congr {α β:Type}(xs:List α)(f g:β→α→β)(z:β)
   (h:∀x∈xs,∀a,f a x=g a x) : xs.foldl f z=xs.foldl g z := by
  induction xs generalizing z with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [h x (by simp) z]
    apply ih
    intro y hy a
    exact h y (by simp [hy]) a
def fullTerm (r c h j i v:Nat):Rat :=
 if lane i v=h then ((f r j i:Rat)/(den r:Rat))*b j c v*(fac i v:Rat) else 0
theorem inner_lane_sum (r c h j i:Nat)(hh:h<6)(hi:i<6):
  (List.range 6).foldl (fun z v=>z+fullTerm r c h j i v) 0 =
   kRat r c h (j,i) := by
  have H := (List.all_eq_true.mp lane_unique) i (List.mem_range.mpr hi)
  have HH := (List.all_eq_true.mp H) h (List.mem_range.mpr hh)
  have EF : ((List.range 6).filter (fun v=>lane i v==h))=[other i h] := by simpa only [beq_iff_eq] using HH
  have HM : other i h∈(List.range 6).filter (fun v=>lane i v==h) := by rw [EF];simp
  have EL : lane i (other i h)=h := by
    simp only [List.mem_filter,List.mem_range,beq_iff_eq] at HM
    exact HM.2
  have R := D5FixedCoreBridge.foldl_rat_filter_zero (List.range 6)
       (fun v=>lane i v==h) (fullTerm r c h j i) 0 (by
         intro v hv
         have E : lane i v≠h := by simpa using hv
         simp [fullTerm,E])
  rw [EF] at R
  rw [← R]
  simp [fullTerm,EL,kRat,Rat.zero_add]
def actualRawMulLane (r c h:Nat):Rat :=
 densePairs.foldl (fun z p=>z+(List.range 6).foldl
       (fun y v=>y+fullTerm r c h p.1 p.2 v) 0) 0
theorem actual_rawmul_kernel (r c h:Nat)(hr:r<M)(hc:c<24)(hh:h<6):
  actualRawMulLane r c h=0 := by
  unfold actualRawMulLane
  rw [foldl_step_congr densePairs
       (fun z p=>z+(List.range 6).foldl (fun y v=>y+fullTerm r c h p.1 p.2 v) 0)
       (fun z p=>z+kRat r c h p) 0]
  · exact actual_rat_kernel r c h hr hc hh
  · intro p hp a
    rcases p with ⟨j,i⟩
    have HI : i<6 := by
      unfold densePairs at hp
      obtain ⟨j0,hj0,hm⟩ := List.mem_flatMap.mp hp
      obtain ⟨i0,hi0,he⟩ := List.mem_map.mp hm
      have HE : i0=i := congrArg Prod.snd he
      rwa [←HE,←List.mem_range]
    rw [inner_lane_sum r c h j i hh HI]
#print axioms actual_lcm_minimal
#print axioms foldl_step_congr
#print axioms inner_lane_sum
#print axioms actual_rawmul_kernel
end D5FullFixedLabel5
