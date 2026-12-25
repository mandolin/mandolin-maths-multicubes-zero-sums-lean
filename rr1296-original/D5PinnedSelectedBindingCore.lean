import D5PinnedSourceBindingCore
import D5FullFixedLabel3
import D5FullFixedLabel4
import D5FullFixedLabel5
import D5FullFixedLabel81
import D5FullFixedLabel162
namespace D5PinnedSelectedBindingCore
open D5PinnedSourceBindingCore
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000
namespace Group0
def numerators : Array (Array (Array Int)) := #[
#[#[4,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,-2,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,1,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0]],
#[#[0,0,0,0,0,0],#[4,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,-2,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,1,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0]],
#[#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[4,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,-2,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,1,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0]]
]
end Group0
namespace Group1
def numerators : Array (Array (Array Int)) := #[
#[#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[4,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,2,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,1,0,0,0]],
#[#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[4,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,2,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,1,0,0,0],#[0,0,0,0,0,0]],
#[#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[4,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,2,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,1,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0]]
]
end Group1
namespace Group5
def numerators : Array (Array (Array Int)) := #[
#[#[1,0,0,0,0,0],#[0,0,0,0,0,0],#[-1,0,0,0,0,0],#[1,0,0,0,0,0],#[0,0,0,0,0,0],#[-1,0,0,0,0,0],#[1,0,0,0,0,0],#[0,0,0,0,0,0],#[-1,0,0,0,0,0],#[1,0,0,0,0,0],#[0,0,0,0,0,0],#[-1,0,0,0,0,0],#[1,0,0,0,0,0],#[0,0,0,0,0,0],#[-1,0,0,0,0,0],#[1,0,0,0,0,0],#[0,0,0,0,0,0],#[-1,0,0,0,0,0],#[1,0,0,0,0,0],#[0,0,0,0,0,0],#[-1,0,0,0,0,0],#[1,0,0,0,0,0],#[0,0,0,0,0,0],#[-1,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0]],
#[#[0,0,0,0,0,0],#[1,0,0,0,0,0],#[-1,0,0,0,0,0],#[0,0,0,0,0,0],#[1,0,0,0,0,0],#[-1,0,0,0,0,0],#[0,0,0,0,0,0],#[1,0,0,0,0,0],#[-1,0,0,0,0,0],#[0,0,0,0,0,0],#[1,0,0,0,0,0],#[-1,0,0,0,0,0],#[0,0,0,0,0,0],#[1,0,0,0,0,0],#[-1,0,0,0,0,0],#[0,0,0,0,0,0],#[1,0,0,0,0,0],#[-1,0,0,0,0,0],#[0,0,0,0,0,0],#[1,0,0,0,0,0],#[-1,0,0,0,0,0],#[0,0,0,0,0,0],#[1,0,0,0,0,0],#[-1,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0]],
#[#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[1,0,0,0,0,0],#[0,0,0,0,0,0],#[-1,0,0,0,0,0],#[1,0,0,0,0,0],#[0,0,0,0,0,0],#[-1,0,0,0,0,0],#[1,0,0,0,0,0],#[0,0,0,0,0,0],#[-1,0,0,0,0,0],#[1,0,0,0,0,0],#[0,0,0,0,0,0],#[-1,0,0,0,0,0],#[1,0,0,0,0,0],#[0,0,0,0,0,0],#[-1,0,0,0,0,0],#[1,0,0,0,0,0],#[0,0,0,0,0,0],#[-1,0,0,0,0,0],#[1,0,0,0,0,0],#[0,0,0,0,0,0],#[-1,0,0,0,0,0],#[1,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0]],
#[#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[1,0,0,0,0,0],#[-1,0,0,0,0,0],#[0,0,0,0,0,0],#[1,0,0,0,0,0],#[-1,0,0,0,0,0],#[0,0,0,0,0,0],#[1,0,0,0,0,0],#[-1,0,0,0,0,0],#[0,0,0,0,0,0],#[1,0,0,0,0,0],#[-1,0,0,0,0,0],#[0,0,0,0,0,0],#[1,0,0,0,0,0],#[-1,0,0,0,0,0],#[0,0,0,0,0,0],#[1,0,0,0,0,0],#[-1,0,0,0,0,0],#[0,0,0,0,0,0],#[1,0,0,0,0,0],#[-1,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0]]
]
end Group5
def get {α : Type}[Inhabited α](a:Array α)(i:Nat):α := a[i]?.getD default
def rawNumPlus (g h j k:Nat):Int :=
 if g=0 then get (get (get Group0.numerators (h%3)) j) k
 else if g=1 then get (get (get Group1.numerators (h%3)) j) k
 else if g=5 then get (get (get Group5.numerators (h%4)) j) k
 else D5PinnedSourceBindingCore.rawNum g h j k
def rawDenPlus (g h:Nat):Nat :=
 if g=0 ∨ g=1 then get (#[4,4,4]:Array Nat) (h%3)
 else if g=5 then get (#[1,1,1,1]:Array Nat) (h%4)
 else D5PinnedSourceBindingCore.rawDen g h
def srcNum (k:Fin 1296)(r j h:Nat):Int :=
 rawNumPlus (fdesc k r).1 (fdesc k r).2 (srcIndex k r j) h
def srcDen (k:Fin 1296)(r:Nat):Nat := rawDenPlus (fdesc k r).1 (fdesc k r).2
def srcRaw (k:Fin 1296)(r j h:Nat):Rat := (srcNum k r j h:Rat)/(srcDen k r:Rat)

def actualIndices3:Array (Array Nat) := #[#[0,1,2,3,4,5,6,7,8,9,10,24,25,26,27,28,29,30,31,32,46,47,48,49,50,51,52],#[0,1,2,3,4,5,6,7,8,9,10,24,25,26,27,28,29,30,31,32,46,47,48,49,50,51,52],#[0,1,2,3,4,5,6,7,8,9,10,24,25,26,27,28,29,30,31,32,46,47,48,49,50,51,52]]
theorem actual_shape3: pinnedN (labelLinear 3)=10 ∧ fixedDescriptors (labelLinear 3)=[(5,0),(5,1),(8,0)] ∧
 (pinnedMonomials (pinnedN (labelLinear 3))).length=27 := by decide
theorem actual_col_indices3:(List.range 3).all (fun r=>(List.range 27).all fun j=>
 srcIndex 3 r j==get (get actualIndices3 r) j)=true := by decide
theorem actual_Fnum3:(List.range 3).all (fun r=>(List.range 27).all fun j=>(List.range 6).all fun h=>
 srcNum 3 r j h==D5FullFixedLabel3.f r j h)=true := by decide
theorem actual_Fden3:(List.range 3).all (fun r=>srcDen 3 r==D5FullFixedLabel3.den r)=true := by decide
theorem actual_W3:(List.range 27).all (fun j=>srcW 3 j==D5FullFixedLabel3.w j)=true := by decide
theorem srcIndex_eq3 (r j:Nat)(hr:r<3)(hj:j<27):
 srcIndex 3 r j=get (get actualIndices3 r) j := by
 have A:=(List.all_eq_true.mp actual_col_indices3) r (List.mem_range.mpr hr)
 have B:=(List.all_eq_true.mp A) j (List.mem_range.mpr hj)
 simpa only [beq_iff_eq] using B
theorem srcNum_eq3 (r j h:Nat)(hr:r<3)(hj:j<27)(hh:h<6):
 srcNum 3 r j h=D5FullFixedLabel3.f r j h := by
 have A:=(List.all_eq_true.mp actual_Fnum3) r (List.mem_range.mpr hr)
 have B:=(List.all_eq_true.mp A) j (List.mem_range.mpr hj)
 have C:=(List.all_eq_true.mp B) h (List.mem_range.mpr hh)
 simpa only [beq_iff_eq] using C
theorem srcDen_eq3 (r:Nat)(hr:r<3):srcDen 3 r=D5FullFixedLabel3.den r := by
 simpa only [beq_iff_eq] using (List.all_eq_true.mp actual_Fden3) r (List.mem_range.mpr hr)
theorem srcW_eq3 (j:Nat)(hj:j<27):srcW 3 j=D5FullFixedLabel3.w j := by
 simpa only [beq_iff_eq] using (List.all_eq_true.mp actual_W3) j (List.mem_range.mpr hj)
theorem srcRaw_eq3 (r j h:Nat)(hr:r<3)(hj:j<27)(hh:h<6):
 srcRaw 3 r j h=(D5FullFixedLabel3.f r j h:Rat)/(D5FullFixedLabel3.den r:Rat) := by
 unfold srcRaw
 rw [srcNum_eq3 r j h hr hj hh,srcDen_eq3 r hr]
#print axioms actual_shape3
#print axioms actual_col_indices3
#print axioms actual_Fnum3
#print axioms actual_Fden3
#print axioms actual_W3
#print axioms srcIndex_eq3
#print axioms srcNum_eq3
#print axioms srcDen_eq3
#print axioms srcW_eq3
#print axioms srcRaw_eq3

def actualIndices4:Array (Array Nat) := #[#[0,1,2,3,4,5,6,7,8,9,10,24,25,26,27,28,29,30,31,32,46,47,48,49,50,51,52],#[0,1,2,3,4,5,6,7,8,9,10,24,25,26,27,28,29,30,31,32,46,47,48,49,50,51,52],#[0,1,2,3,4,5,6,7,8,9,10,24,25,26,27,28,29,30,31,32,46,47,48,49,50,51,52]]
theorem actual_shape4: pinnedN (labelLinear 4)=10 ∧ fixedDescriptors (labelLinear 4)=[(4,0),(5,0),(5,1)] ∧
 (pinnedMonomials (pinnedN (labelLinear 4))).length=27 := by decide
theorem actual_col_indices4:(List.range 3).all (fun r=>(List.range 27).all fun j=>
 srcIndex 4 r j==get (get actualIndices4 r) j)=true := by decide
theorem actual_Fnum4:(List.range 3).all (fun r=>(List.range 27).all fun j=>(List.range 6).all fun h=>
 srcNum 4 r j h==D5FullFixedLabel4.f r j h)=true := by decide
theorem actual_Fden4:(List.range 3).all (fun r=>srcDen 4 r==D5FullFixedLabel4.den r)=true := by decide
theorem actual_W4:(List.range 27).all (fun j=>srcW 4 j==D5FullFixedLabel4.w j)=true := by decide
theorem srcIndex_eq4 (r j:Nat)(hr:r<3)(hj:j<27):
 srcIndex 4 r j=get (get actualIndices4 r) j := by
 have A:=(List.all_eq_true.mp actual_col_indices4) r (List.mem_range.mpr hr)
 have B:=(List.all_eq_true.mp A) j (List.mem_range.mpr hj)
 simpa only [beq_iff_eq] using B
theorem srcNum_eq4 (r j h:Nat)(hr:r<3)(hj:j<27)(hh:h<6):
 srcNum 4 r j h=D5FullFixedLabel4.f r j h := by
 have A:=(List.all_eq_true.mp actual_Fnum4) r (List.mem_range.mpr hr)
 have B:=(List.all_eq_true.mp A) j (List.mem_range.mpr hj)
 have C:=(List.all_eq_true.mp B) h (List.mem_range.mpr hh)
 simpa only [beq_iff_eq] using C
theorem srcDen_eq4 (r:Nat)(hr:r<3):srcDen 4 r=D5FullFixedLabel4.den r := by
 simpa only [beq_iff_eq] using (List.all_eq_true.mp actual_Fden4) r (List.mem_range.mpr hr)
theorem srcW_eq4 (j:Nat)(hj:j<27):srcW 4 j=D5FullFixedLabel4.w j := by
 simpa only [beq_iff_eq] using (List.all_eq_true.mp actual_W4) j (List.mem_range.mpr hj)
theorem srcRaw_eq4 (r j h:Nat)(hr:r<3)(hj:j<27)(hh:h<6):
 srcRaw 4 r j h=(D5FullFixedLabel4.f r j h:Rat)/(D5FullFixedLabel4.den r:Rat) := by
 unfold srcRaw
 rw [srcNum_eq4 r j h hr hj hh,srcDen_eq4 r hr]
#print axioms actual_shape4
#print axioms actual_col_indices4
#print axioms actual_Fnum4
#print axioms actual_Fden4
#print axioms actual_W4
#print axioms srcIndex_eq4
#print axioms srcNum_eq4
#print axioms srcDen_eq4
#print axioms srcW_eq4
#print axioms srcRaw_eq4

def actualIndices5:Array (Array Nat) := #[#[0,1,2,3,4,5,6,7,8,9,10,11,24,25,26,27,28,29,30,31,32,33,46,47,48,49,50,51,52,53],#[0,1,2,3,4,5,6,7,8,9,10,11,24,25,26,27,28,29,30,31,32,33,46,47,48,49,50,51,52,53],#[0,1,2,3,4,5,6,7,8,9,10,11,24,25,26,27,28,29,30,31,32,33,46,47,48,49,50,51,52,53],#[0,1,2,3,4,5,6,7,8,9,10,11,24,25,26,27,28,29,30,31,32,33,46,47,48,49,50,51,52,53],#[0,1,2,3,4,5,6,7,8,9,10,11,24,25,26,27,28,29,30,31,32,33,46,47,48,49,50,51,52,53],#[0,1,2,3,4,5,6,7,8,9,10,11,24,25,26,27,28,29,30,31,32,33,46,47,48,49,50,51,52,53]]
theorem actual_shape5: pinnedN (labelLinear 5)=11 ∧ fixedDescriptors (labelLinear 5)=[(4,0),(4,1),(5,0),(5,1),(8,0),(8,1)] ∧
 (pinnedMonomials (pinnedN (labelLinear 5))).length=30 := by decide
theorem actual_col_indices5:(List.range 6).all (fun r=>(List.range 30).all fun j=>
 srcIndex 5 r j==get (get actualIndices5 r) j)=true := by decide
theorem actual_Fnum5:(List.range 6).all (fun r=>(List.range 30).all fun j=>(List.range 6).all fun h=>
 srcNum 5 r j h==D5FullFixedLabel5.f r j h)=true := by decide
theorem actual_Fden5:(List.range 6).all (fun r=>srcDen 5 r==D5FullFixedLabel5.den r)=true := by decide
theorem actual_W5:(List.range 30).all (fun j=>srcW 5 j==D5FullFixedLabel5.w j)=true := by decide
theorem srcIndex_eq5 (r j:Nat)(hr:r<6)(hj:j<30):
 srcIndex 5 r j=get (get actualIndices5 r) j := by
 have A:=(List.all_eq_true.mp actual_col_indices5) r (List.mem_range.mpr hr)
 have B:=(List.all_eq_true.mp A) j (List.mem_range.mpr hj)
 simpa only [beq_iff_eq] using B
theorem srcNum_eq5 (r j h:Nat)(hr:r<6)(hj:j<30)(hh:h<6):
 srcNum 5 r j h=D5FullFixedLabel5.f r j h := by
 have A:=(List.all_eq_true.mp actual_Fnum5) r (List.mem_range.mpr hr)
 have B:=(List.all_eq_true.mp A) j (List.mem_range.mpr hj)
 have C:=(List.all_eq_true.mp B) h (List.mem_range.mpr hh)
 simpa only [beq_iff_eq] using C
theorem srcDen_eq5 (r:Nat)(hr:r<6):srcDen 5 r=D5FullFixedLabel5.den r := by
 simpa only [beq_iff_eq] using (List.all_eq_true.mp actual_Fden5) r (List.mem_range.mpr hr)
theorem srcW_eq5 (j:Nat)(hj:j<30):srcW 5 j=D5FullFixedLabel5.w j := by
 simpa only [beq_iff_eq] using (List.all_eq_true.mp actual_W5) j (List.mem_range.mpr hj)
theorem srcRaw_eq5 (r j h:Nat)(hr:r<6)(hj:j<30)(hh:h<6):
 srcRaw 5 r j h=(D5FullFixedLabel5.f r j h:Rat)/(D5FullFixedLabel5.den r:Rat) := by
 unfold srcRaw
 rw [srcNum_eq5 r j h hr hj hh,srcDen_eq5 r hr]
#print axioms actual_shape5
#print axioms actual_col_indices5
#print axioms actual_Fnum5
#print axioms actual_Fden5
#print axioms actual_W5
#print axioms srcIndex_eq5
#print axioms srcNum_eq5
#print axioms srcDen_eq5
#print axioms srcW_eq5
#print axioms srcRaw_eq5

def actualIndices81:Array (Array Nat) := #[#[0,1,2,3,4,5,6,7,8,9,10,24,25,26,27,28,29,30,31,32,46,47,48,49,50,51,52],#[0,1,2,3,4,5,6,7,8,9,10,24,25,26,27,28,29,30,31,32,46,47,48,49,50,51,52],#[0,1,2,3,4,5,6,7,8,9,10,24,25,26,27,28,29,30,31,32,46,47,48,49,50,51,52]]
theorem actual_shape81: pinnedN (labelLinear 81)=10 ∧ fixedDescriptors (labelLinear 81)=[(0,0),(0,1),(0,2)] ∧
 (pinnedMonomials (pinnedN (labelLinear 81))).length=27 := by decide
theorem actual_col_indices81:(List.range 3).all (fun r=>(List.range 27).all fun j=>
 srcIndex 81 r j==get (get actualIndices81 r) j)=true := by decide
theorem actual_Fnum81:(List.range 3).all (fun r=>(List.range 27).all fun j=>(List.range 6).all fun h=>
 srcNum 81 r j h==D5FullFixedLabel81.f r j h)=true := by decide
theorem actual_Fden81:(List.range 3).all (fun r=>srcDen 81 r==D5FullFixedLabel81.den r)=true := by decide
theorem actual_W81:(List.range 27).all (fun j=>srcW 81 j==D5FullFixedLabel81.w j)=true := by decide
theorem srcIndex_eq81 (r j:Nat)(hr:r<3)(hj:j<27):
 srcIndex 81 r j=get (get actualIndices81 r) j := by
 have A:=(List.all_eq_true.mp actual_col_indices81) r (List.mem_range.mpr hr)
 have B:=(List.all_eq_true.mp A) j (List.mem_range.mpr hj)
 simpa only [beq_iff_eq] using B
theorem srcNum_eq81 (r j h:Nat)(hr:r<3)(hj:j<27)(hh:h<6):
 srcNum 81 r j h=D5FullFixedLabel81.f r j h := by
 have A:=(List.all_eq_true.mp actual_Fnum81) r (List.mem_range.mpr hr)
 have B:=(List.all_eq_true.mp A) j (List.mem_range.mpr hj)
 have C:=(List.all_eq_true.mp B) h (List.mem_range.mpr hh)
 simpa only [beq_iff_eq] using C
theorem srcDen_eq81 (r:Nat)(hr:r<3):srcDen 81 r=D5FullFixedLabel81.den r := by
 simpa only [beq_iff_eq] using (List.all_eq_true.mp actual_Fden81) r (List.mem_range.mpr hr)
theorem srcW_eq81 (j:Nat)(hj:j<27):srcW 81 j=D5FullFixedLabel81.w j := by
 simpa only [beq_iff_eq] using (List.all_eq_true.mp actual_W81) j (List.mem_range.mpr hj)
theorem srcRaw_eq81 (r j h:Nat)(hr:r<3)(hj:j<27)(hh:h<6):
 srcRaw 81 r j h=(D5FullFixedLabel81.f r j h:Rat)/(D5FullFixedLabel81.den r:Rat) := by
 unfold srcRaw
 rw [srcNum_eq81 r j h hr hj hh,srcDen_eq81 r hr]
#print axioms actual_shape81
#print axioms actual_col_indices81
#print axioms actual_Fnum81
#print axioms actual_Fden81
#print axioms actual_W81
#print axioms srcIndex_eq81
#print axioms srcNum_eq81
#print axioms srcDen_eq81
#print axioms srcW_eq81
#print axioms srcRaw_eq81

def actualIndices162:Array (Array Nat) := #[#[13,14,15,16,17,18,19,20,21,22,23,37,38,39,40,41,42,43,44,45,59,60,61,62,63,64,65],#[13,14,15,16,17,18,19,20,21,22,23,37,38,39,40,41,42,43,44,45,59,60,61,62,63,64,65],#[13,14,15,16,17,18,19,20,21,22,23,37,38,39,40,41,42,43,44,45,59,60,61,62,63,64,65]]
theorem actual_shape162: pinnedN (labelLinear 162)=10 ∧ fixedDescriptors (labelLinear 162)=[(1,0),(1,1),(1,2)] ∧
 (pinnedMonomials (pinnedN (labelLinear 162))).length=27 := by decide
theorem actual_col_indices162:(List.range 3).all (fun r=>(List.range 27).all fun j=>
 srcIndex 162 r j==get (get actualIndices162 r) j)=true := by decide
theorem actual_Fnum162:(List.range 3).all (fun r=>(List.range 27).all fun j=>(List.range 6).all fun h=>
 srcNum 162 r j h==D5FullFixedLabel162.f r j h)=true := by decide
theorem actual_Fden162:(List.range 3).all (fun r=>srcDen 162 r==D5FullFixedLabel162.den r)=true := by decide
theorem actual_W162:(List.range 27).all (fun j=>srcW 162 j==D5FullFixedLabel162.w j)=true := by decide
theorem srcIndex_eq162 (r j:Nat)(hr:r<3)(hj:j<27):
 srcIndex 162 r j=get (get actualIndices162 r) j := by
 have A:=(List.all_eq_true.mp actual_col_indices162) r (List.mem_range.mpr hr)
 have B:=(List.all_eq_true.mp A) j (List.mem_range.mpr hj)
 simpa only [beq_iff_eq] using B
theorem srcNum_eq162 (r j h:Nat)(hr:r<3)(hj:j<27)(hh:h<6):
 srcNum 162 r j h=D5FullFixedLabel162.f r j h := by
 have A:=(List.all_eq_true.mp actual_Fnum162) r (List.mem_range.mpr hr)
 have B:=(List.all_eq_true.mp A) j (List.mem_range.mpr hj)
 have C:=(List.all_eq_true.mp B) h (List.mem_range.mpr hh)
 simpa only [beq_iff_eq] using C
theorem srcDen_eq162 (r:Nat)(hr:r<3):srcDen 162 r=D5FullFixedLabel162.den r := by
 simpa only [beq_iff_eq] using (List.all_eq_true.mp actual_Fden162) r (List.mem_range.mpr hr)
theorem srcW_eq162 (j:Nat)(hj:j<27):srcW 162 j=D5FullFixedLabel162.w j := by
 simpa only [beq_iff_eq] using (List.all_eq_true.mp actual_W162) j (List.mem_range.mpr hj)
theorem srcRaw_eq162 (r j h:Nat)(hr:r<3)(hj:j<27)(hh:h<6):
 srcRaw 162 r j h=(D5FullFixedLabel162.f r j h:Rat)/(D5FullFixedLabel162.den r:Rat) := by
 unfold srcRaw
 rw [srcNum_eq162 r j h hr hj hh,srcDen_eq162 r hr]
#print axioms actual_shape162
#print axioms actual_col_indices162
#print axioms actual_Fnum162
#print axioms actual_Fden162
#print axioms actual_W162
#print axioms srcIndex_eq162
#print axioms srcNum_eq162
#print axioms srcDen_eq162
#print axioms srcW_eq162
#print axioms srcRaw_eq162
end D5PinnedSelectedBindingCore
