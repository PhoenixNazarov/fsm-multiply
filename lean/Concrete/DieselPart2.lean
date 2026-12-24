import Concrete.Check
import Concrete.Data.DieselGenerator
/-! The first step of `Diesel.lean`: the blocks 9-25 (84 pairs of states).  Two files, so that they can be checked in parallel. -/

namespace Concrete

-- The limit counts memory allocations, also those of the kernel; the check needs more than the default.
set_option maxHeartbeats 0 in
theorem diesel_blocks2 : Below (fun i =>
    block DieselGenerator.sys DieselGenerator.prod 64 DieselGenerator.events DieselGenerator.pairs 5 (9 + i)) 17 := by
  check_blocks

end Concrete
