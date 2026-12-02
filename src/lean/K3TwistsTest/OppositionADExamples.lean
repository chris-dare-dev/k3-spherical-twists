/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.LinearAlgebra.Matrix.Cartan.OppositionAD

/-!
# The matrices `(1 + ι) C⁻¹` of types `A` and `D` in small rank

The closed forms of `LinearAlgebra/Matrix/Cartan/OppositionAD.lean` evaluated: `A₄`, whose
involution reverses the path, and `D₄`, `D₅`, the second with the two leaves exchanged. For `D₄`
and the indicator of the end `0` of the path the vector is `(2, 2, 1, 1)`, as in
`CartanMatrix.D_four_mulVec_leaf`.

Built by `lake test`.
-/

namespace CartanMatrix

open Matrix

example : oppositionMatrixA 4 = !![1, 1, 1, 1; 1, 2, 2, 1; 1, 2, 2, 1; 1, 1, 1, 1] := by decide

example : oppositionD 5 = !![1, 0, 0, 0, 0; 0, 1, 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, 0, 1;
    0, 0, 0, 1, 0] := by decide

example : oppositionMatrixD 5 =
    !![2, 2, 2, 1, 1; 2, 4, 4, 2, 2; 2, 4, 6, 3, 3; 1, 2, 3, 2, 2; 1, 2, 3, 2, 2] := by decide

example : oppositionMatrixD 4 = !![2, 2, 1, 1; 2, 4, 2, 2; 1, 2, 2, 1; 1, 2, 1, 2] := by decide

example : oppositionMatrixD 4 *ᵥ ![1, 0, 0, 0] = ![2, 2, 1, 1] := by decide

end CartanMatrix
