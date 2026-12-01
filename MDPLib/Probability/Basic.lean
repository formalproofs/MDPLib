import MDPLib.Probability.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators

import Mathlib.Data.Fin.Tuple.Sort -- for Equiv.Perm and permutation operations

set_option linter.unusedSectionVars false

variable {W : Type} [Field W] [LinearOrder W] [IsStrictOrderedRing W]
         [CharZero W] [Archimedean W]

-- `to_dual` translates a lemma about `ℙ` only if its `relevant_arg` is translated. By default
-- that is the first ordered type, the probability type `W`. The probability lemmas below set
-- `(relevant_arg := V)` instead, so that proofs tagged `@[to_dual (dont_translate := W)]`
-- (which keep the order on probabilities) still translate them. The linter flags each override.
-- Lemmas about Boolean events set `(dont_translate := Ω)` when needed, so that `to_dual` keeps
-- the Boolean structure of `FinRV Ω Bool` (`ᶜ`, `⊔`, the order on `Bool`) and reverses only `V`.
set_option linter.translate.relevantArg false


/-!
  # Basic properties for probability spaces and expectations

  The main results:
  - expect_comp_eq_sum: The law of the unconscious statistician 
  - The law of total expectations
  - The law of total probabilities
  - Relationship between X < x and X ≤ x for discrete random variables
-/


section General
open Matrix

variable {Ω : Type} [FinEnum Ω] {p x : Ω → W}

-- TODO(naming): state with `≤`/`<` (`0 ≤ p`, `0 < p ⬝ᵥ x`, `0 < x ω`); it is also declared in
-- `_root_` (see the namespace TODO in Prelude.lean).
/-- If a dot product with a nonnegative vector is positive, some coordinate of the
    vector is positive. -/
theorem exists_pos_of_dotProduct_pos (h1 : p ≥ 0) (h : p ⬝ᵥ x > 0) : ∃ ω, x ω > 0 := by
    by_contra! hcon
    have h2 := dotProduct_le_dotProduct_of_nonneg_left hcon h1   
    rw [dotProduct_zero'] at h2
    order 

end General

namespace Findist
open FinRV

variable {Ω : Type} [FinEnum Ω] [Nonempty Ω] {P : Findist W Ω} {B : FinRV Ω Bool}

theorem probability_nonneg : 0 ≤ ℙ[B // P] := 
    by rw [probability_eq_expect_indicator]
       calc 0 = 𝔼[0 //P] := expect_const.symm 
            _ ≤ 𝔼[𝕀 ∘ B//P] := expect_mono indicator_nonneg
       

theorem probability_le_one : ℙ[B // P] ≤ 1 := 
    by grw [probability_eq_expect_indicator, expect_mono indicator_le_one, expect_one]

theorem isProb_probability (P : Findist W Ω) : IsProb ℙ[B // P] := ⟨probability_nonneg, probability_le_one⟩

end Findist


-------- Random variables --------------------------------------------

section RandomVariables
namespace FinRV
open Findist

variable {Ω : Type} [Nonempty Ω] {V : Type} [LinearOrder V] {X Y : FinRV Ω V} {t t₁ t₂ : V}

@[to_dual (dont_translate := W) indicator_geq_mono]
theorem indicator_leq_mono (h1 : X ≤ Y) (h2: t₁ ≤ t₂) : (𝕀 ∘ (Y ≤ᵣ t₁) : FinRV Ω W) ≤ 𝕀 ∘ (X ≤ᵣ t₂) := by 
    intro ω   
    by_cases h3 : Y ω ≤ t₁
    · simp [FinRV.leq, 𝕀, indicator, h3, (le_trans (le_trans (h1 ω) h3) h2)] 
    · by_cases h5 : X ω ≤ t₂
      repeat simp [h3, h5, 𝕀, indicator] 

@[to_dual (dont_translate := W) indicator_gt_mono]
theorem indicator_lt_mono (h1 : X ≤ Y) (h2: t₁ ≤ t₂) : (𝕀 ∘ (Y <ᵣ t₁) : FinRV Ω W) ≤ 𝕀 ∘ (X <ᵣ t₂) := by 
    intro ω   
    by_cases h3 : Y ω < t₁
    · have h4 : X ω < t₂ := 
        calc X ω ≤ Y ω := h1 ω
             _ < t₁ := h3
             _ ≤ t₂ := h2 
      simp [FinRV.lt, 𝕀, indicator, h3, h4] 
    · by_cases h5 : X ω < t₂
      repeat simp [h3, h5, 𝕀, indicator] 

theorem gt_of_lr_of_geq {t₁ t₂ : V} (h : t₁ < t₂) (ω) (hω : (X ≥ᵣ t₂) ω ) : (X >ᵣ t₁) ω :=
    by simp [FinRV.gt, FinRV.geq] at hω ⊢
       order

variable [FinEnum Ω] {P : Findist W Ω} {A B : FinRV Ω Bool}

@[to_dual geq_minQuark]
theorem leq_maxQuark : (X ≤ᵣ X.maxQuark) = 1 :=
    by ext ω; simp [le_maxQuark ω, Bool.one_eq_true]

-- results for discrete probability distributions
section Atomic 

variable (P : Findist W Ω) (X : FinRV Ω V) (t : V)

-- TODO(naming): state the hypothesis as `0 < ℙ[X =ᵣ b // P]`.
theorem _root_.Findist.exists_eq_of_probability_pos {b : V} (h : 0 < ℙ[X =ᵣ b // P]) : ∃ω, X ω = b := by 
    obtain ⟨ω, hω⟩ : ∃ω, (𝕀 ∘ (X=ᵣb)) ω > 0 := exists_pos_of_dotProduct_pos (P.nonneg) h 
    use ω
    by_contra!
    simp_all [𝕀, indicator]


section QuarkSubMax

variable {t y : V} (h : t < X.maxQuark)

/-- Computes the smallest successive potential atom greater than `t`. 
    see also: Finset.exists_next_right -/
@[to_dual] -- predQuark
def succQuark (t : V) (h : t < X.maxQuark) : V := 
     let 𝓨 := X.quarks.filter (fun x ↦ x > t)
     let h_nonempty : 𝓨.Nonempty := Finset.filter_nonempty_iff.mpr ⟨X.maxQuark, ⟨maxQuark_mem_quarks, h⟩⟩
     𝓨.min' h_nonempty

-- TODO(naming): the `succQuark` family (duals follow via `to_dual`):
--  * `succQuark_gt` states `t < X.succQuark t h`, so `lt_succQuark` (keep the explicit dual `predQuark_lt`);
--  * `succQuark_mem_quark` → `succQuark_mem_quarks` (cf. `maxQuark_mem_quarks`, `mem_quarks`);
--  * `nogap`/`ind` don't state the conclusion: `succQuark_nogap` → `succQuark_le_of_mem_of_lt`,
--    `succQuark_nogap'` → `succQuark_le_apply_of_lt`, `succQuark_nogap_ind` → `le_of_mem_of_lt_succQuark`,
--    `succQuark_nogap_ind'` → `apply_le_of_apply_lt_succQuark`; their duals then need explicit
--    `@[to_dual …]` names, since `to_dual` does not translate `le`/`lt` in names;
--  * `succQuark_lt_eq_le` → `lt_succQuark_eq_leq` (LHS is `X <ᵣ succQuark`, and `≤ᵣ` is `leq`).
@[to_dual predQuark_lt]
theorem succQuark_gt : t < X.succQuark t h := (Finset.mem_filter.mp (Finset.min'_mem _ _)).right 

@[to_dual] -- predQuark_mem_quark
theorem succQuark_mem_quark : X.succQuark t h ∈ X.quarks := Finset.mem_of_mem_filter _ (Finset.min'_mem _ _)

/-- `succQuark` is the smallest larger quark -/
@[to_dual]
theorem succQuark_nogap  (hy : y ∈ X.quarks) (hty : t < y) : X.succQuark t h ≤ y := 
  Finset.min'_le _ y (Finset.mem_filter.mpr ⟨hy, hty⟩)

/-- `succQuark` is the smallest larger quark -/
@[to_dual]
theorem succQuark_nogap' (hty : t < X ω) : X.succQuark t h ≤ X ω := succQuark_nogap X h (mem_quarks ω) hty 

@[to_dual]
theorem succQuark_nogap_ind (hy : y ∈ X.quarks) (hty : y < X.succQuark t h) : y ≤ t := 
     Not.imp (not_le_of_gt hty) (succQuark_nogap X h hy) |> le_of_not_gt -- reverse the implication

@[to_dual]
theorem succQuark_nogap_ind' {ω} (hty : X ω < X.succQuark t h) : X ω ≤ t := 
  succQuark_nogap_ind X h (mem_quarks ω) hty

@[to_dual] -- predQuark_gtrv_eq_gerv
theorem succQuark_lt_eq_le {t : V} (h : t < X.maxQuark) : (X <ᵣ X.succQuark t h) = (X ≤ᵣ t) := by
   ext ω; rw [FinRV.leq, FinRV.lt, decide_eq_decide]
   exact ⟨succQuark_nogap_ind' X h, (lt_of_le_of_lt · (succQuark_gt X h))⟩

-- TODO(naming): the generated duals state `t ≤ X.minQuark` / `t < X.minQuark`, so their explicit
-- names should be `geq_eq_one_of_le_minQuark` / `gt_eq_one_of_lt_minQuark` (here and below).
@[to_dual geq_eq_one_of_minQuark_ge]
theorem leq_eq_one_of_maxQuark_le (h : X.maxQuark ≤ t) : (X ≤ᵣ t) = 1 := 
  funext (fun ω => decide_eq_true ((le_maxQuark ω).trans h))

@[to_dual gt_eq_one_of_minQuark_gt]
theorem lt_eq_one_of_maxQuark_lt (h : X.maxQuark < t) : (X <ᵣ t) = 1 := 
  funext (fun ω => decide_eq_true (lt_of_le_of_lt (le_maxQuark ω) h))

/-- Because the distribution is discrete, there exists a value for 
    which the distribution is the same -/
@[to_dual exists_geq_eq_gt]
theorem exists_leq_eq_lt [NoMaxOrder V] : ∃q > t, (X ≤ᵣ t) = (X <ᵣ q) :=
    if h : t < X.maxQuark then ⟨X.succQuark t h, ⟨succQuark_gt X h, (succQuark_lt_eq_le X h).symm⟩⟩ 
    else 
      let ⟨q, hq⟩ := exists_gt t --from NoMaxOrder 
      have hm := le_of_not_gt h
      ⟨q, hq, by rw [leq_eq_one_of_maxQuark_le X hm, lt_eq_one_of_maxQuark_lt X (hm.trans_lt hq)]⟩

end QuarkSubMax

end Atomic

section Transformations

-- Monotone transformation of the random variable 

section Monotone

open Function 

variable {f : V → V} {x : V}  

--- LE

omit [FinEnum Ω] in 
@[to_dual (dont_translate := Ω) geq_le_comp_geq_of_monotone]
theorem leq_le_comp_leq_of_monotone (hm : Monotone f) : (X ≤ᵣ x) ≤ (f ∘ X ≤ᵣ f x) := 
    by intro ω; rw [Bool.le_iff_imp]; simpa using fun a ↦ hm a


omit [FinEnum Ω] in 
@[to_dual (dont_translate := Ω) geq_le_comp_leq_of_antitone]
theorem leq_le_comp_geq_of_antitone (hm : Antitone f) : (X ≤ᵣ x) ≤ (f ∘ X ≥ᵣ f x) := 
    by intro ω; rw [Bool.le_iff_imp]; simpa using fun a ↦ hm a

omit [FinEnum Ω] in 
@[to_dual geq_eq_comp_geq_of_strictMono]
theorem leq_eq_comp_leq_of_strictMono (hm : StrictMono f) : (X ≤ᵣ x) = (f ∘ X ≤ᵣ f x) := 
    by ext ω; rw [Bool.eq_iff_iff]; simpa using hm.le_iff_le.symm

omit [FinEnum Ω] in 
@[to_dual geq_eq_comp_leq_of_strictAnti]
theorem leq_eq_comp_geq_of_strictAnti (hm : StrictAnti f) : (X ≤ᵣ x) = (f ∘ X ≥ᵣ f x) := 
    by ext ω; rw [Bool.eq_iff_iff]; simpa using hm.le_iff_ge.symm

--- LT

omit [FinEnum Ω] in 
@[to_dual gt_eq_comp_gt_of_strictMono]
theorem lt_eq_comp_lt_of_strictMono (hm : StrictMono f) : (X <ᵣ x) = (f ∘ X <ᵣ f x) := 
    by ext ω; rw [Bool.eq_iff_iff]; simpa using hm.lt_iff_lt.symm

omit [FinEnum Ω] in 
@[to_dual gt_eq_comp_lt_of_strictAnti]
theorem lt_eq_comp_gt_of_strictAnti (hm : StrictAnti f) : (X <ᵣ x) = (f ∘ X >ᵣ f x) := 
    by ext ω; rw [Bool.eq_iff_iff]; simpa using hm.lt_iff_gt.symm

--- GE




--- GT



end Monotone

-- TODO: Add similar results for anti-tone functions

section CashInvariance 


-- adds a constant to the values
-- TODO(mathlib): only the `c • 1` in the statements needs `[Field V]` (for `•` and `1`). Stated
-- with Mathlib's constant function, `X + Function.const Ω c`, these lemmas hold for any ordered
-- additive group: `(X ≤ᵣ x) = (X + Function.const Ω c ≤ᵣ x + c)` is `by ext ω; simp` under
-- `[AddCommGroup V] [IsOrderedAddMonoid V]` (verified), and `Function.const Ω c = c • 1` when `V`
-- is a field. Same for the `probability_*_add_const` lemmas below and their uses in Quantile/VaR.
variable (c : V) {X : FinRV Ω V} {x : V} [Field V] [IsStrictOrderedRing V]


omit [FinEnum Ω] in 
@[to_dual geq_add_const]
theorem leq_add_const : (X ≤ᵣ x) = (X + c•1 ≤ᵣ x + c) := by ext ω; simp

omit [FinEnum Ω] in 
@[to_dual gt_add_const]
theorem lt_add_const : (X <ᵣ x) = (X + c•1 <ᵣ x + c) := by ext ω; simp

end CashInvariance

section Negation 

-- negates the values
variable {X : FinRV Ω V} {x : V}
variable [AddCommGroup V] [IsOrderedAddMonoid V]

theorem leq_eq_neg_geq_neg : (X ≤ᵣ x) = (-X ≥ᵣ -x) := by ext ω; simp

@[to_dual existing leq_eq_neg_geq_neg]
theorem geq_eq_neg_leq_neg : (X ≥ᵣ x) = (-X ≤ᵣ -x) := by ext ω; simp

theorem lt_eq_neg_gt_neg : (X <ᵣ x) = (-X >ᵣ -x) := by ext ω; simp

@[to_dual existing lt_eq_neg_gt_neg]
theorem gt_eq_neg_lt_neg : (X >ᵣ x) = (-X <ᵣ -x) := by ext ω; simp

end Negation 


end Transformations

end FinRV

end RandomVariables

------------------------------ Probability ---------------------------

-- TODO(naming): the Boolean events `≤ᵣ`/`≥ᵣ` are named after their defs (`leq`/`geq`) in most
-- lemmas (`probability_leq_maxQuark`, `probability_leq_add_const`, `leq_comp_perm`), but some use
-- `le`/`ge`, which Mathlib reserves for `≤`/`≥`: `probability_le_gt_one`, `probability_lt_ge_one`,
-- `probability_le_eq_one_sub`, `probability_le_mono`, `succQuark_lt_eq_le`,
-- `Monotone.probability_le` (its generated dual is already `Monotone.probability_geq`) and
-- `StrictMono.probability_le`/`_ge`. Use `leq`/`geq` throughout; rename each explicit
-- `@[to_dual …]` name together with its primary, and update README.md rows 80–82.
section Probability 

namespace FinRV

-- V random variable value type; W probability distribution type
variable {Ω : Type} [FinEnum Ω] [Nonempty Ω] {P : Findist W Ω} {A B C : FinRV Ω Bool}
variable {V : Type} [LinearOrder V] {X Y : FinRV Ω V} {t t₁ t₂ : V}

-- TODO(naming): Mathlib keeps the RHS for such identities (`sup_compl_eq_top`):
-- `leq_sup_gt_eq_one`, dual `geq_sup_lt_eq_one`.
@[to_dual (dont_translate := Ω) geq_sup_lt]
theorem _root_.FinRV.leq_sup_gt : (X ≤ᵣ t) ⊔ (X >ᵣ t) = 1 := by
  ext ω; by_cases X ω ≤ t <;> simp_all [FinRV.leq, FinRV.gt, Bool.one_eq_true]


@[to_dual (dont_translate := Ω) lt_eq_compl_geq]
theorem _root_.FinRV.gt_eq_compl_leq : (X >ᵣ t) = (X ≤ᵣ t)ᶜ := by ext ω; simp [← not_le]

end FinRV


namespace Findist
open FinRV

-- V random variable value type; W probability distribution type
variable {Ω : Type} [FinEnum Ω] [Nonempty Ω] {P : Findist W Ω} {A B C : FinRV Ω Bool}
variable {V : Type} [LinearOrder V] {X Y : FinRV Ω V} {t t₁ t₂ : V}


theorem probability_add_probability_compl : ℙ[B // P] + ℙ[Bᶜ // P] = 1 :=
    by rw [probability_eq_expect_indicator, probability_eq_expect_indicator, ←expect_add, indicator_add_indicator_compl_eq_one]
       exact expect_one

theorem probability_compl_eq_one_sub : ℙ[Bᶜ // P] = 1 - ℙ[B // P] :=
    by rw [←probability_add_probability_compl (P:=P) (B:=B)]; ring

-- TODO(naming): cf. `probability_add_probability_compl` above and Mathlib's `prob_add_prob_compl`:
-- `probability_leq_add_probability_gt` (dual `probability_geq_add_probability_lt`) and, for
-- `probability_lt_ge_one` below, `probability_lt_add_probability_geq`.
@[to_dual (relevant_arg := V) (dont_translate := Ω) probability_ge_lt_one]
theorem probability_le_gt_one : ℙ[X ≤ᵣ t // P] + ℙ[X >ᵣ t // P] = 1 := by
  rw [gt_eq_compl_leq]; exact probability_add_probability_compl

theorem probability_lt_ge_one : ℙ[X <ᵣ t // P] + ℙ[X ≥ᵣ t // P] = 1 := 
  (add_comm _ _).trans probability_ge_lt_one

@[to_dual (relevant_arg := V) probability_lt_eq_one_sub]
theorem probability_gt_eq_one_sub : ℙ[X >ᵣ t // P] = 1 -  ℙ[X ≤ᵣ t // P] := by
  rw [←probability_le_gt_one (P := P) (X := X) (t := t)]
  ring

@[to_dual (relevant_arg := V) probability_ge_eq_one_sub]
theorem probability_le_eq_one_sub :  ℙ[X ≤ᵣ t // P] = 1 - ℙ[X >ᵣ t // P] := by
  rw [←probability_le_gt_one (P := P) (X := X) (t := t)]
  ring

theorem probability_mono : A ≤ B → ℙ[A // P] ≤ ℙ[B // P] := fun h => expect_mono (indicator_mono h)

@[to_dual (relevant_arg := V) (dont_translate := W) probability_ge_anti]
theorem probability_le_mono : X ≤ Y → t₁ ≤ t₂ → ℙ[Y ≤ᵣ t₁ // P] ≤ ℙ[X ≤ᵣ t₂ // P] := by 
  intro hxy ht 
  exact expect_mono (indicator_leq_mono hxy ht)

@[to_dual (relevant_arg := V) (dont_translate := W) probability_gt_anti]
theorem probability_lt_mono : X ≤ Y → t₁ ≤ t₂ → ℙ[Y <ᵣ t₁ // P] ≤ ℙ[X <ᵣ t₂ // P] := by 
  intro hxy ht
  exact expect_mono (indicator_lt_mono hxy ht)

-- TODO(naming): the name reads `ℙ[≤ᵣ] ≤ ℙ[<ᵣ]` but the statement uses `≥`/`>`; restate as
-- `(h : t < q) : ℙ[X ≤ᵣ t // P] ≤ ℙ[X <ᵣ q // P]` and name it `…_of_lt`.
theorem probability_leq_le_probability_lt {q : V} (h : q > t) : ℙ[X <ᵣ q // P] ≥ ℙ[X ≤ᵣ t // P] := by 
     unfold probability 
     apply Finset.sum_le_sum
     intro ω hω
     have h2 : (𝕀 ∘ (X ≤ᵣ t) : FinRV Ω W) ω ≤ (𝕀 ∘ (X <ᵣ q) : FinRV Ω W) ω :=
       by by_cases h3 : X ω ≤ t
          · have h4 : X ω < q := lt_of_le_of_lt h3 h
            simp [FinRV.leq, FinRV.lt, 𝕀, indicator, Function.comp, h3, h4]
          · simp [𝕀, indicator, FinRV.leq, FinRV.lt, Function.comp, h3]
            by_cases h5 : X ω < q <;> simp [h5] 
     exact mul_le_mul_of_nonneg_left h2 (P.nonneg ω)

@[to_dual (relevant_arg := V) probability_geq_minQuark]
theorem probability_leq_maxQuark : ℙ[X ≤ᵣ X.maxQuark // P] = 1 := by rw [leq_maxQuark]; exact probability_one P

@[to_dual (relevant_arg := V) probability_gt_maxQuark]
theorem probability_lt_minQuark : ℙ[X <ᵣ X.minQuark // P] = 0 := by
    rw [probability_lt_eq_one_sub, probability_geq_minQuark]; exact sub_self 1

theorem lt_maxQuark_of_probability_leq_lt_one {t : V} (h : ℙ[X ≤ᵣ t // P] < 1) : t < X.maxQuark := by 
       by_contra! hcontra
       have h1 := probability_le_mono (P := P) (le_refl X) hcontra
       rw [probability_leq_maxQuark] at h1
       exact not_le_of_gt h h1

section Rounding ---results for discrete probability distributions

variable (P : Findist W Ω) (X : FinRV Ω V) (t : V)

--TODO: not clear if we need this one. Delete?
theorem exists_probability_leq_eq_probability_lt_of_lt_maxQuark (h: t < X.maxQuark) : 
    ∃q > t, ℙ[X ≤ᵣ t // P] = ℙ[X <ᵣ q // P] ∧ q ∈ X.quarks := 
      ⟨X.succQuark t h, 
        ⟨succQuark_gt X h, probability_congr (succQuark_lt_eq_le X h).symm, succQuark_mem_quark X h⟩⟩
        

--TODO: not clear if we need this one. Delete?
/-- similar to `exists_probability_leq_eq_probability_lt_of_lt_maxQuark` but no precondition -/
theorem exists_probability_leq_eq_probability_lt [NoMaxOrder V] : ∃q > t,  ℙ[X ≤ᵣ t // P] = ℙ[X <ᵣ q // P] :=
      let ⟨q, hq⟩ := exists_leq_eq_lt X (t := t)
      Exists.intro q ⟨hq.1, probability_congr hq.2⟩


end Rounding 

section Transformations

section Monotone

-- TODO: shorten names

open Function 

variable {f : V → V} {x : V}  

--- LE
@[to_dual (relevant_arg := V) (dont_translate := W) Monotone.probability_geq]
theorem _root_.Monotone.probability_le (hm : Monotone f) : ℙ[X ≤ᵣ x // P] ≤ ℙ[f ∘ X ≤ᵣ f x // P] := 
   probability_mono (leq_le_comp_leq_of_monotone hm)

@[to_dual (relevant_arg := V) StrictMono.probability_ge]
theorem _root_.StrictMono.probability_le (hm : StrictMono f) : ℙ[X ≤ᵣ x // P] = ℙ[f ∘ X ≤ᵣ f x // P] := 
  probability_congr (leq_eq_comp_leq_of_strictMono hm) 
  
--- LT: no equivalent of leq for Monotonicity
@[to_dual (relevant_arg := V) StrictMono.probability_gt]
theorem _root_.StrictMono.probability_lt (hm : StrictMono f) : ℙ[X <ᵣ x // P] = ℙ[f ∘ X <ᵣ f x // P] := 
  probability_congr (lt_eq_comp_lt_of_strictMono hm) 

--- GE

--- GT

end Monotone 

section CashInvariance 

-- adds a constant to the values (see the `TODO(mathlib)` on the `FinRV` versions above)
variable (c : V) {X : FinRV Ω V} {x : V} 
variable [Field V] [IsStrictOrderedRing V]

@[to_dual (relevant_arg := V) probability_geq_add_const]
theorem probability_leq_add_const : ℙ[X ≤ᵣ x // P] = ℙ[X + c•1 ≤ᵣ x + c // P] := probability_congr (leq_add_const c)

@[to_dual (relevant_arg := V) probability_gt_add_const]
theorem probability_lt_add_const : ℙ[X <ᵣ x // P] = ℙ[X + c•1 <ᵣ x + c // P] := probability_congr (lt_add_const c)

end CashInvariance

section Negation 

-- negates the values
variable {X : FinRV Ω V} {x : V}
variable [AddCommGroup V] [IsOrderedAddMonoid V]

@[to_dual (relevant_arg := V) probability_geq_eq_neg_leq_neg]
theorem probability_leq_eq_neg_geq_neg :  ℙ[X ≤ᵣ x // P] = ℙ[-X ≥ᵣ -x // P] := by rw [leq_eq_neg_geq_neg]

@[to_dual (relevant_arg := V) probability_gt_eq_neg_lt_neg]
theorem probability_lt_eq_neg_gt_neg : ℙ[X <ᵣ x //P] = ℙ[-X >ᵣ -x // P] := by rw [lt_eq_neg_gt_neg]

end Negation 

end Transformations

end Findist

end Probability 

------------------------------ CDF ---------------------------

section CDF
namespace Findist
open FinRV

variable {Ω : Type} [FinEnum Ω] [Nonempty Ω] {P : Findist W Ω}
variable {V : Type} [LinearOrder V] {X Y : FinRV Ω V} {t t₁ t₂ : V}

/-- shows CDF is non-decreasing -/
theorem cdf_mono : t₁ ≤ t₂ → cdf P X t₁ ≤ cdf P X t₂ := by
  intro ht; unfold cdf
  apply probability_le_mono (le_refl X) ht

-- TODO(naming): uses `≥`, and `anti` names antitonicity rather than this pointwise inequality:
-- `cdf_le_cdf_of_le : X ≤ Y → cdf P Y t ≤ cdf P X t`.
/-- Shows CDF is monotone in random variable  -/
theorem cdf_anti_of_le : X ≤ Y → cdf P X t ≥ cdf P Y t := by
  intro h; unfold cdf
  apply probability_le_mono h (le_refl t)

end Findist

end CDF

------------------------------ Expectation ---------------------------

section Expectation 
namespace Findist
open FinRV

variable {Ω : Type} [FinEnum Ω] [Nonempty Ω] {P : Findist W Ω}
variable {k : ℕ} {X : FinRV Ω W} {B : FinRV Ω Bool} {L : FinRV Ω (Fin k)}
variable (g : Fin k → W)

/-- expect_comp_eq_sum: The law of the unconscious statistician (or similar) -/
theorem expect_comp_eq_sum : 𝔼[g ∘ L // P ] = ∑ i, ℙ[L =ᵣ i // P] * (g i) :=
  by rewrite [expect_eq_sum_mul_indicatorEq (X := g ∘ L) (L := L) ]
     apply Fintype.sum_congr
     intro i
     rewrite [←indicator_comp_eq_indicatorEq, ←expectCond_mul_probability (X := g ∘ L) ]
     by_cases! h : ℙ[L =ᵣ i // P] = 0 
     · rw [h];  simp 
     · rw [expectCond_comp i h ]
       ring

theorem expect_expectCondRV : 𝔼[𝔼[X |ᵣ L // P] // P] = 𝔼[X // P] :=
  let g i := 𝔼[X | L =ᵣ i // P]
  calc
    𝔼[𝔼[X |ᵣ L // P] // P ] = ∑ i , ℙ[ L =ᵣ i // P] * 𝔼[ X | L =ᵣ i // P ] := expect_comp_eq_sum g
    _ =  ∑ i , 𝔼[ X | L =ᵣ i // P ] * ℙ[ L =ᵣ i // P] := by apply Fintype.sum_congr; intro i; ring 
    _ =  ∑ i : Fin k, 𝔼[X * (𝕀 ∘ (L =ᵣ i)) // P] := by apply Fintype.sum_congr; exact fun a  ↦ expectCond_mul_probability
    _ =  ∑ i : Fin k, 𝔼[X * (L =ᵢ i) // P] := by apply Fintype.sum_congr; intro i; apply expect_congr; rw[indicator_comp_eq_indicatorEq] 
    _ = 𝔼[X // P]  := by rw [←expect_eq_sum_mul_indicatorEq]


section RV_Unique_Values

variable {V : Type} [DecidableEq V]

/-- The distinct values of a random variable, as a deduplicated list built from the
    enumeration of the sample space. -/
def _root_.FinRV.imageList (X : FinRV Ω V) : List V := List.dedup ((FinEnum.toList Ω).map X)

/-- The quarks of `X` equal the `toFinset` of its `imageList`. -/
theorem _root_.FinRV.quarks_eq_imageList_toFinset (X : FinRV Ω V) : X.quarks = X.imageList.toFinset := by
    ext y
    simp [FinRV.imageList]

theorem _root_.FinRV.sum_image_univ_eq_sum_imageList (f : W → W) :
    (∑ y ∈ X.quarks, f y) = ((X.imageList).map f).sum := by
      rw [quarks_eq_imageList_toFinset]
      exact List.sum_toFinset f (List.nodup_dedup _)


section Generic 

variable {X : FinRV Ω V}

theorem _root_.FinRV.apply_mem_imageList (ω : Ω) : X ω ∈ X.imageList := by
    simp only [FinRV.imageList, List.mem_dedup, List.mem_map]
    exact ⟨ω, FinEnum.mem_toList ω, rfl⟩

theorem _root_.FinRV.exists_getElem_imageList (ω) : ∃ i : Fin X.imageList.length, X ω = X.imageList[i] := 
  List.exists_mem_iff_get.mp ⟨X ω, ⟨apply_mem_imageList ω, rfl⟩⟩
  
theorem _root_.FinRV.imageList_nodup : X.imageList.Nodup := List.nodup_dedup _

-- TODO(mathlib): `X.imageIdxOf ω` is definitionally
-- `(List.Nodup.getEquiv X.imageList imageList_nodup).symm ⟨X ω, apply_mem_imageList ω⟩`
-- (`Mathlib/Data/List/NodupEquivFin.lean:54`; checked by `rfl`, computable). With the `Equiv`,
-- `getElem_imageIdxOf` / `eq_getElem_iff_imageIdxOf_eq` follow from `Equiv.apply_symm_apply` /
-- `Equiv.symm_apply_eq`, and `MDPLib.List.finIdxOf` (a project def in a `List` namespace) goes away.
def _root_.MDPLib.List.finIdxOf (L : List V) (a : V) (h : a ∈ L) : Fin L.length := 
    ⟨L.idxOf a, List.idxOf_lt_length_of_mem h⟩

@[simp]
theorem _root_.MDPLib.List.getElem_finIdxOf (L : List V) (a : V) (h : a ∈ L) : L[MDPLib.List.finIdxOf L a h] = a := 
    List.getElem_idxOf (List.idxOf_lt_length_of_mem h) 

def _root_.FinRV.imageIdxOf (X : FinRV Ω V) (ω : Ω) : Fin (X.imageList.length) := 
    MDPLib.List.finIdxOf X.imageList (X ω) (apply_mem_imageList ω)

@[simp]
theorem _root_.FinRV.getElem_imageIdxOf (ω : Ω) : X.imageList[X.imageIdxOf ω] = X ω := 
  MDPLib.List.getElem_finIdxOf X.imageList (X ω) (apply_mem_imageList ω)

theorem _root_.FinRV.imageIdxOf_eq_of_eq_getElem {ω i} (h: X ω = X.imageList[i]) : X.imageIdxOf ω = i := by 
  have h1 : X.imageList.Nodup := imageList_nodup 
  rewrite [← getElem_imageIdxOf ω (X := X)] at h 
  exact (List.Nodup.get_inj_iff h1).mp h
  
theorem _root_.FinRV.eq_getElem_iff_imageIdxOf_eq {ω i} : X ω = X.imageList[i] ↔ X.imageIdxOf ω = i := 
  ⟨imageIdxOf_eq_of_eq_getElem, fun h => by rw[←h]; exact Eq.symm (getElem_imageIdxOf ω)⟩


end Generic    

theorem _root_.FinRV.sum_image_univ_eq_sum_fin (f : W → W) : 
    ∑ y ∈ X.quarks, f y = ∑ i : Fin X.imageList.length, f (X.imageList[i]) := by 
      rw [sum_image_univ_eq_sum_imageList, ← List.ofFn_getElem_eq_map, List.sum_ofFn]; rfl
      

/-- Shows that our definition of expectation is correct -/ 
theorem expect_eq_sum_probability_mul : 𝔼[ X // P] = ∑ y ∈ X.quarks, (ℙ[ X =ᵣ y // P] * y) := by
    -- Reduce to expect_comp_eq_sum: L ω is the index of X ω in X.imageList and g maps an
    -- index back to its value, so that g ∘ L = X.
    let L ω := X.imageIdxOf ω
    have hgL : (fun i => X.imageList[i]) ∘ L = X := funext getElem_imageIdxOf
    conv_lhs => rw [← hgL, expect_comp_eq_sum (P := P) (L := L)]
    rw [sum_image_univ_eq_sum_fin]
    refine Fintype.sum_congr _ _ fun i => ?_
    rw [show (X =ᵣ X.imageList[i]) = (L =ᵣ i) by ext ω; simpa [L, FinRV.eq] using eq_getElem_iff_imageIdxOf_eq]


end RV_Unique_Values 

end Findist

end Expectation 

section Probability 
namespace Findist
open FinRV

variable {Ω : Type} [FinEnum Ω] [Nonempty Ω] {k : ℕ}  {L : FinRV Ω (Fin k)}
variable {P : Findist W Ω} {B : FinRV Ω Bool}

/-- The law of total probabilities -/
theorem probability_eq_sum : ℙ[B // P] =  ∑ i, ℙ[B ⊓ (L =ᵣ i) // P]  := by 
    rewrite [probability_eq_expect_indicator, eq_sum_mul_indicatorEq (𝕀∘B : FinRV Ω W) L, expect_sum]
    apply Fintype.sum_congr
    intro i 
    rewrite [probability_eq_expect_indicator] 
    apply expect_congr
    ext ω
    by_cases h1 : L ω = i 
    repeat by_cases h2 : B ω; repeat simp [h1, h2, 𝕀, indicator ]

end Findist

end Probability 

---- Prababilities and permutations 

section Probability_Permutation
namespace Findist
open FinRV

variable {Ω : Type} [FinEnum Ω] [Nonempty Ω] {P : Findist W Ω} {A B : FinRV Ω Bool}
variable {V : Type} [LinearOrder V] {X : FinRV Ω V} {t : V}

def comp (P : Findist W Ω) (σ : Equiv.Perm (Ω)) : Findist W Ω where 
  p :=  P.p ∘ σ
  sum_eq_one := by 
    have h1 : 1 = (1 : Ω → W) ∘ σ := rfl 
    rw [h1, comp_equiv_dotProduct_comp_equiv 1 P.p σ]
    exact P.sum_eq_one
  nonneg := fun ω => P.nonneg (σ ω)

variable (σ : Equiv.Perm (Ω))

theorem expect_comp_perm {X : FinRV Ω W} : 𝔼[X ∘ σ // P.comp σ] = 𝔼[X // P] := by
  unfold expect Findist.comp 
  exact (comp_equiv_dotProduct_comp_equiv P.1 X σ)

theorem probability_comp_perm : ℙ[A ∘ σ // P.comp σ] = ℙ[A // P] := by 
  have h1 : (𝕀 ∘ A ∘ σ : FinRV Ω W) = (𝕀 ∘ A) ∘ σ := by rfl 
  rw [probability_eq_expect_indicator, h1, expect_comp_perm, ←probability_eq_expect_indicator] 
  
@[to_dual geq_comp_perm]
theorem _root_.FinRV.leq_comp_perm : (X ∘ σ ≤ᵣ t) = (X ≤ᵣ t) ∘ σ := by unfold FinRV.leq; grind only 

@[to_dual gt_comp_perm]
theorem _root_.FinRV.lt_comp_perm : (X ∘ σ <ᵣ t) = (X <ᵣ t) ∘ σ := by unfold FinRV.lt; grind only 

@[to_dual (relevant_arg := V) probability_geq_comp_perm]
theorem probability_leq_comp_perm : ℙ[X ∘ σ ≤ᵣ t // P.comp σ] = ℙ[X ≤ᵣ t // P] := by rw [leq_comp_perm, probability_comp_perm]

@[to_dual (relevant_arg := V) probability_gt_comp_perm]
theorem probability_lt_comp_perm : ℙ[X ∘ σ <ᵣ t // P.comp σ] = ℙ[X <ᵣ t // P] := by rw [lt_comp_perm, probability_comp_perm]

end Findist

end Probability_Permutation 
