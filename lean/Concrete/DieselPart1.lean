import Concrete.Check
import Concrete.Data.DieselGenerator
/-! The first step of `Diesel.lean`: the blocks 0-8 (45 pairs of states).  Two files, so that they can be checked in parallel. -/

namespace Concrete

-- The limit counts memory allocations, also those of the kernel; the check needs more than the default.
set_option maxHeartbeats 0 in
theorem diesel_blocks1 : Below
    (block DieselGenerator.sys DieselGenerator.prod 64 DieselGenerator.events DieselGenerator.pairs 5) 9 := by
  check_blocks

end Concrete
