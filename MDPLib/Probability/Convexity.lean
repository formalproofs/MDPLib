import MDPLib.Probability.Basic

import Mathlib.Analysis.Convex.Combination -- Finset.centerMass
import Mathlib.Analysis.Convex.Jensen      -- ConvexOn.map_centerMass_le

/-!
  # Expectation as a convex combination

  Relates expectation to Mathlib's `Finset.centerMass` (`Mathlib/Analysis/Convex/Combination.lean:47`),
  the weighted average `(∑ i ∈ t, w i)⁻¹ • ∑ i ∈ t, w i • z i`. It is Mathlib's home for a weighted
  average, and -- unlike everything under `Mathlib/Probability/` -- it is generic over exactly
  the scalar stack this library uses (`[Field W] [LinearOrder W] [IsStrictOrderedRing W]`,
  see `Combination.lean:42,189`). Identifying `𝔼[X // P]` with it, once, imports results this
  library does not otherwise have:

  - `expect_ge_minQuark` / `expect_le_maxQuark` : `min X ≤ 𝔼[X] ≤ max X`
  - `expect_convexOn_le` / `expect_concaveOn_ge` : Jensen's inequality for an arbitrary convex
    function, generalising `abs_dotProduct_le_dotProduct_abs_uniform` (`Probability/Prelude.lean`), which covers only
    `|·|` on the uniform distribution.

  The definition of `expect` is deliberately not changed: `P.p ⬝ᵥ X` is what makes evaluation
  at `ℚ` cheap and computable. `centerMass` divides by `∑ w`, and `Finset.centerMass_eq_of_sum_1`
  (`Combination.lean:85`) is what removes that `⁻¹` here.
-/

set_option linter.unusedSectionVars false

variable {W : Type} [Field W] [LinearOrder W] [IsStrictOrderedRing W]
         [CharZero W] [Archimedean W]

namespace Findist

section Convexity

variable {Ω : Type} [FinEnum Ω] [Nonempty Ω] {P : Findist W Ω} {X : FinRV Ω W} {f : W → W}

/-- The weights of a `Findist` sum to one, as a `Finset.sum`. -/
theorem sum_p_eq_one (P : Findist W Ω) : ∑ ω, P.p ω = 1 := by
  simpa [dotProduct] using P.sum_eq_one

/-- Expectation is Mathlib's `Finset.centerMass` at weights summing to one. This is the single
bridge lemma; everything below is Mathlib's `centerMass` API read through it. -/
theorem expect_eq_centerMass (P : Findist W Ω) (X : FinRV Ω W) : 𝔼[X // P] = Finset.univ.centerMass P.p X := by
  rw [Finset.centerMass_eq_of_sum_1 _ _ P.sum_p_eq_one]
  simp [expect, dotProduct, smul_eq_mul]

-- TODO(naming): takes no `Findist` argument, so it belongs in `FinRV`
-- (`FinRV.sup'_univ_eq_maxQuark`; its `to_dual` dual follows).
/-- `Finset.univ.sup'` and `FinRV.maxQuark` are the same maximum. -/
@[to_dual]
theorem sup'_univ_eq_maxQuark (X : FinRV Ω W) : Finset.univ.sup' Finset.univ_nonempty X = FinRV.maxQuark X := by
  simp [FinRV.maxQuark, Finset.max'_eq_sup', Finset.sup'_image]

/-- The expectation of a random variable is at most its maximum. -/
theorem expect_le_maxQuark : 𝔼[X // P] ≤ FinRV.maxQuark X := by
  rw [expect_eq_centerMass, ← sup'_univ_eq_maxQuark]
  exact Finset.centerMass_le_sup (fun i _ => P.nonneg i)
    (by rw [P.sum_p_eq_one]; exact zero_lt_one)

-- TODO(naming): the statement is `minQuark X ≤ 𝔼[X // P]`, so Mathlib would name it
-- `minQuark_le_expect` (update the `to_dual existing` link, MDPLibTest and README too).
/-- The expectation of a random variable is at least its minimum. -/
@[to_dual existing expect_le_maxQuark]
theorem expect_ge_minQuark : FinRV.minQuark X ≤ 𝔼[X // P] := by
  rw [expect_eq_centerMass, ← inf'_univ_eq_minQuark]
  exact Finset.inf_le_centerMass (fun i _ => P.nonneg i)
    (by rw [P.sum_p_eq_one]; exact zero_lt_one)

-- TODO(naming): Mathlib names Jensen `ConvexOn.map_centerMass_le` / `ConcaveOn.le_map_centerMass`;
-- the analogues here are `ConvexOn.map_expect_le` / `ConcaveOn.le_map_expect` (this one and the
-- concave form below, whose `ge` also contradicts its `≤` statement). Watch for a future Mathlib
-- clash via `Finset.expect`; fallback `Findist.map_expect_le_of_convexOn`.
/-- **Jensen's inequality**:  convex form`f 𝔼[X] ≤ 𝔼[f ∘ X]` for a convex `f`. -/
theorem expect_convexOn_le (hf : ConvexOn W Set.univ f) : f 𝔼[X // P] ≤ 𝔼[f ∘ X // P] := by
  rw [expect_eq_centerMass, expect_eq_centerMass]
  exact hf.map_centerMass_le (fun i _ => P.nonneg i)
    (by rw [P.sum_p_eq_one]; exact zero_lt_one) (fun i _ => Set.mem_univ (X i))

/-- **Jensen's inequality**, concave form: `𝔼[f ∘ X] ≤ f 𝔼[X]` for a concave `f`. -/
theorem expect_concaveOn_ge (hf : ConcaveOn W Set.univ f) : 𝔼[f ∘ X // P] ≤ f 𝔼[X // P] := by
  rw [expect_eq_centerMass, expect_eq_centerMass]
  exact hf.le_map_centerMass (fun i _ => P.nonneg i)
    (by rw [P.sum_p_eq_one]; exact zero_lt_one) (fun i _ => Set.mem_univ (X i))

end Convexity

end Findist
