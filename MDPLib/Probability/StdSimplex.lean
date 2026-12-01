import MDPLib.Probability.Convexity

import Mathlib.Geometry.Convex.ConvexSpace.Module -- Convexity.StdSimplex, iConvexComb

/-!
  # Bridge to Mathlib's standard simplex

  This enables access to proofs using `Convexity.StdSimplex W Ω` (`Mathlib/Geometry/Convex/ConvexSpace/Defs.lean:60`)
  which is mathematically the same object as  `Findist W Ω` but is based on
  `Finsupp` rather than a plain function.

  This file is a proof-layer bridge, not a change of representation. `Findist` keeps its
  current definition because it is computable at `ℚ`; `StdSimplex` is not, because it relies on
  `Finsupp`, whose operations are noncomputable (classical choice inside their definitions; see
  the `StdSimplex` NOTE in `MDPLib/Probability/notes.lean`).

  * everything here is `noncomputable`, and
  * **nothing in the computable core may import this file.** 

-/

set_option linter.unusedSectionVars false

open Convexity Finsupp

variable {W : Type} [Field W] [LinearOrder W] [IsStrictOrderedRing W]
         [CharZero W] [Archimedean W]
variable {Ω : Type} [FinEnum Ω] [Nonempty Ω]

namespace Findist

/-- A `Findist` viewed as a point of Mathlib's standard simplex.

`noncomputable` by necessity: `Finsupp.equivFunOnFinite` is noncomputable
(`Mathlib/Data/Finsupp/Defs.lean:205`, inside that file's `noncomputable section`). -/
noncomputable def toStdSimplex (P : Findist W Ω) : StdSimplex W Ω where
  weights := Finsupp.equivFunOnFinite.symm P.p
  nonneg  := by intro i; simpa [Finsupp.coe_equivFunOnFinite_symm] using P.nonneg i
  total   := by rw [Finsupp.sum_fintype _ _ (by simp)]
                simpa [Finsupp.coe_equivFunOnFinite_symm] using P.sum_p_eq_one

@[simp] theorem toStdSimplex_weights (P : Findist W Ω) (ω : Ω) : P.toStdSimplex.weights ω = P.p ω := rfl

-- TODO(naming): the head symbol is `iConvexComb`, so Mathlib order is `iConvexComb_toStdSimplex`.
/-- The bridge: Mathlib's indexed convex combination is this library's expectation. -/
theorem toStdSimplex_iConvexComb (P : Findist W Ω) (X : FinRV Ω W) : (P.toStdSimplex).iConvexComb X = 𝔼[X // P] := by
  rw [iConvexComb_eq_sum, Finsupp.sum_fintype _ _ (by simp)]
  simp [expect, dotProduct, smul_eq_mul]

/-- `dirac` is `StdSimplex.single`. -/
theorem toStdSimplex_dirac (ω₀ : Ω) :
    (Findist.dirac (W := W) ω₀).toStdSimplex = StdSimplex.single ω₀ := by
  ext i
  by_cases h : i = ω₀ <;> simp [Findist.dirac, StdSimplex.single, h]

/-- The bridge is injective: no information is lost passing to the simplex. -/
theorem toStdSimplex_injective : Function.Injective (toStdSimplex (W := W) (Ω := Ω)) := by
  intro P Q h
  have hpq : P.p = Q.p :=
    funext fun ω => by simpa using congrArg (fun s => s.weights ω) h
  cases P
  cases Q
  simp only [Findist.mk.injEq]
  exact hpq

end Findist
