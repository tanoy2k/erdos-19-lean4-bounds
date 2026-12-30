import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Field.Defs

namespace ShiftedProduct19

theorem map_zero_probe {K X : Type*} [Field K] (W : (X → K) →ₗ[K] K) :
    W 0 = 0 := W.map_zero

end ShiftedProduct19
