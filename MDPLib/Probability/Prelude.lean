import Mathlib.Data.Nat.Basic
import Mathlib.Algebra.Order.Group.Unbundled.Basic
import Mathlib.Tactic

import Mathlib.Logic.Function.Defs

-- The scalar type used throughout the library: any linear ordered field.
-- Instantiate at `ℚ` for computable results and at `ℝ` for the standard theory.
-- The whole class stack is carried uniformly; Lean auto-includes every instance binder
-- whenever `W` appears, so the `unusedSectionVars` linter is off in the numeric files.
set_option linter.unusedSectionVars false



namespace List

variable {V : Type} [DecidableEq V]

def finIdxOf (L : List V) (a : V) (h : a ∈ L) : Fin L.length := 
    ⟨L.idxOf a, List.idxOf_lt_length_of_mem h⟩

@[simp]
theorem getElem_finIdxOf (L : List V) (a : V) (h : a ∈ L) : L[List.finIdxOf L a h] = a := 
    List.getElem_idxOf (List.idxOf_lt_length_of_mem h) 

end List

variable {W : Type} [Field W] [LinearOrder W] [IsStrictOrderedRing W]
         [CharZero W] [Archimedean W]

@[simp]
abbrev IsProb (p : W) : Prop := p ∈ Set.Icc (0:W) 1

----------------- Section: Basic Probability -----------------------------------------------


namespace IsProb

variable {p x y : W}

@[simp]
theorem one_sub ( hp : IsProb p) : IsProb (1-p) :=  Set.Icc.mem_iff_one_sub_mem.mp hp

@[simp]
theorem inv_one_sub_nonneg (hp : IsProb p) : 0 ≤ (1-p)⁻¹ := by simp_all
        
-- NOTE: could use Convex.min_le_combo, ..., but that just comlicates the argument

theorem left_le_combo_of_le (hp : IsProb p) (h : x ≤ y) : x ≤ p * x + (1-p) * y := by
        have h2 := mul_le_mul_of_nonneg_left h hp.one_sub.1
        linarith

theorem right_le_combo_of_ge (hp : IsProb p) (h : y ≤ x) : y ≤ p * x + (1-p) * y := by
        have h2 := mul_le_mul_of_nonneg_left h hp.1
        linarith

theorem combo_le_left_of_ge (hp : IsProb p) (h : y ≤ x) : p * x + (1-p) * y ≤ x := by
        have h2 := mul_le_mul_of_nonneg_left h hp.one_sub.1
        linarith

theorem combo_le_right_of_le (hp : IsProb p) (h : x ≤ y) : p * x + (1-p) * y ≤ y := by
        have h2 : p * x ≤ p * y := mul_le_mul_of_nonneg_left h hp.1
        linarith

end IsProb


section FunctionalAnalysis


end FunctionalAnalysis

section dotProduct
namespace Matrix

variable {Ω : Type*} [Fintype Ω]
variable {x y z : Ω → W} {c : W}


theorem dotProduct_mul_rotate : x ⬝ᵥ (y * z) = z ⬝ᵥ (x * y) := by
  apply Fintype.sum_congr
  intro i
  rewrite [Pi.mul_apply y z i, Pi.mul_apply]
  ring

theorem dotProduct_mul_comm : x ⬝ᵥ (y * z) = x ⬝ᵥ (z * y) := congrArg (x ⬝ᵥ ·) (mul_comm y z)

theorem _root_.const_mul_eq_smul {X : Ω → W} : (fun _ ↦ c) * X = c • X := rfl

-- Helpful: theorem dotProduct_smul' : x ⬝ᵥ (c • y) = c * x ⬝ᵥ y := dotProduct_smul c x y

theorem dotProduct_eq_one_dotProduct_mul : x ⬝ᵥ y = 1 ⬝ᵥ (x * y) := by simp [dotProduct]

theorem mul_eq_zero_of_dotProduct_eq_zero (hx : 0 ≤ x) (hy : 0 ≤ y) : x ⬝ᵥ y = 0 → x * y = 0 := by
  intro h
  rw [dotProduct_eq_one_dotProduct_mul] at h
  have := Left.mul_nonneg hx hy
  simp_all [dotProduct]
  exact (Fintype.sum_eq_zero_iff_of_nonneg this).mp h

theorem _root_.abs_mul_of_nonneg {a b : W} (h : 0 ≤ a) : |a * b| = a * |b| := by 
  rw [abs_mul, abs_of_nonneg h]

theorem abs_dotProduct_le_dotProduct_abs (p x : Ω → W) (hp : ∀ i, 0 ≤ p i) : |p ⬝ᵥ x| ≤ p ⬝ᵥ fun i => |x i| := by
  calc
    |∑ i : Ω, p i * x i| ≤ ∑ i, |p i * x i| := Finset.abs_sum_le_sum_abs (fun i ↦ p i * x i) Finset.univ
    _ = ∑ i, p i * |x i| := Finset.sum_congr rfl (fun i _ => abs_mul_of_nonneg (hp i))
    _ = p ⬝ᵥ fun i => |x i| := rfl

-- TODO: Merge with the other convexity results; need to define convex_on
theorem abs_dotProduct_le_dotProduct_abs_uniform (x : Fin n → W) (hn : 0 < n) :
    |(fun _ : Fin n => (1 : W) / n) ⬝ᵥ x| ≤ (fun _ : Fin n => (1 : W) / n) ⬝ᵥ fun i => |x i| := by
  have hpos : 0 < (n : W) := by exact_mod_cast hn
  have hnonneg : 0 ≤ (1 : W) / n := by
    have := inv_pos.mpr hpos
    simp
  have hp : ∀ i : Fin n, 0 ≤ (1 : W) / n := fun _ => hnonneg
  simpa using
    abs_dotProduct_le_dotProduct_abs
      (p := fun _ : Fin n => (1 : W) / n)
      (x := x)
      (hp := hp)

end Matrix
end dotProduct
