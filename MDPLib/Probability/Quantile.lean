import MDPLib.Probability.Basic
import Mathlib.Data.Set.Operations
import Mathlib.Data.Fin.VecNotation

set_option linter.unusedSectionVars false

variable {W : Type} [Field W] [LinearOrder W] [IsStrictOrderedRing W]
         [CharZero W] [Archimedean W]


namespace Statistic
open Findist FinRV

-- `V` is the value type of random variables; sections that need algebra on `V` add it locally
variable {Ω : Type} [FinEnum Ω] [Nonempty Ω] {V : Type} [LinearOrder V]

section Definition

variable (P : Findist W Ω) (X : FinRV Ω V) (α : W) (q : V)

--def UnitI := {α : ℚ // 0 ≤ α ∧ α ≤ 1}


/-- Proof the `q` is an `α`-quantile of `X` --/
def IsQuantile  : Prop := α ≤ ℙ[X ≤ᵣ q // P ] ∧ 1 - α ≤  ℙ[X ≥ᵣ q // P] 

/-- Proof that `q` is a lower bound on the `α`-quantile of `X` --/
def IsQuantileLower : Prop := 1 - α ≤ ℙ[X ≥ᵣ q // P] 

/-- Set of quantiles at a level `α`  --/
def quantile : Set V := {q | IsQuantile P X α q}

/-- Set of lower bounds on a quantile at `α` -/
def quantileLower : Set V := {q | IsQuantileLower P X α q}

/-- Value `q` is maximum quantile at `α` of `X` and probability `P`  -/
@[to_dual (dont_translate := W) /-- Value `q` is minimum quantile at `α` of `X` and probability `P`  -/]
def IsGreatestQuantile : Prop := IsGreatest (quantile P X α) q

@[to_dual (dont_translate := W)]
def aboveQuantileSet (α : Set.Ico (0:W) 1) : Finset V :=
  let 𝓧 := X.quarks
  𝓧.filter (fun t ↦ ℙ[X <ᵣ t // P] ≤ α.val)

@[to_dual (dont_translate := W)]
theorem aboveQuantileSet_nonempty (α : Set.Ico (0:W) 1) :
    (aboveQuantileSet (Ω := Ω) P X α).Nonempty := by
    apply Finset.filter_nonempty_iff.mpr
    use X.minQuark
    constructor
    · exact minQuark_mem_quarks
    · have h : ℙ[X <ᵣ X.minQuark // P] = 0 := probability_lt_minQuark
      rewrite [h]
      exact α.2.1 
      
/-- Computes the maximum quantile value -/
@[to_dual (dont_translate := W)]
def maxQuantile (α : Set.Ico (0:W) 1) : V :=
   let 𝓧 := X.quarks
   let 𝓢 := 𝓧.filter (fun t ↦ ℙ[X <ᵣ t // P] ≤ α.val)
   have h : 𝓢.Nonempty := aboveQuantileSet_nonempty P X α
   𝓢.max' h

end Definition

variable {P : Findist W Ω} {X Y : FinRV Ω V} {α : W} {q v : V}

-- TODO(naming): two family-wide issues in this section.
--  * Statements use `≥` (`le_probability_leq_of_mem_quantile`, `probability_geq_of_mem_quantile`,
--    `mem_quantile_iff`, `mem_quantileLower_iff`) although `IsQuantile`/`IsQuantileLower` are now
--    stated with `≤`; Mathlib style is `α ≤ ℙ[...]`, which also removes the `suffices … from this`
--    workarounds in the proofs.
--  * Names drop the relation when a probability is compared with `α`: `probability_lt_of_mem_quantile`
--    (`ℙ[X <ᵣ q] ≤ α`), `probability_geq_of_mem_quantile` (`1 - α ≤ ℙ[X ≥ᵣ q]`),
--    `mem_quantile(Lower)_of_probability_lt`, `mem_quantileLower_iff_probability_lt`. Mathlib-style:
--    `probability_lt_le_of_mem_quantile`, `one_sub_le_probability_geq_of_mem_quantile`,
--    `mem_quantile_of_probability_lt_le`, … -- as `le_probability_leq_of_mem_quantile` already does.
section Basic

theorem le_probability_leq_of_mem_quantile : q ∈ quantile P X α → ℙ[X ≤ᵣ q // P ] ≥ α := by simp_all [quantile, IsQuantile]

theorem probability_geq_of_mem_quantile : q ∈ quantile P X α → ℙ[X ≥ᵣ q // P] ≥ 1 - α := by simp_all [quantile, IsQuantile]

theorem mem_quantile_iff : q ∈ quantile P X α ↔ ℙ[X ≤ᵣ q // P] ≥ α ∧ ℙ[X ≥ᵣ q // P] ≥ 1 - α := by simp_all [quantile, IsQuantile]

theorem notMem_quantile_iff : q ∉ quantile P X α ↔ ℙ[ X ≤ᵣ q // P ] < α ∨ ℙ[ X ≥ᵣ q // P] < 1 - α := by
    constructor; repeat intro h2; grind [mem_quantile_iff]

theorem mem_quantileLower_iff : q ∈ quantileLower P X α ↔ ℙ[X ≥ᵣ q // P] ≥ 1 - α := by simp_all [quantileLower, IsQuantileLower]

theorem mem_quantileLower_iff_probability_lt : q ∈ quantileLower P X α ↔ ℙ[X <ᵣ q // P] ≤ α :=
    by constructor
       · intro h; have := mem_quantileLower_iff.mp h; rw [probability_lt_eq_one_sub]; linarith
       · intro h; rw [probability_lt_eq_one_sub] at h;
         suffices  ℙ[X≥ᵣq // P] ≥ 1-α from this
         linarith

theorem probability_lt_of_mem_quantile (h : q ∈ quantile P X α) : ℙ[ X <ᵣ q // P] ≤ α :=
  by have h1 := probability_geq_of_mem_quantile h
     rewrite [probability_ge_eq_one_sub] at h1
     linarith


theorem mem_quantile_of_probability_lt (h1 : α ≤ ℙ[X ≤ᵣ q // P]) (h2 : ℙ[X <ᵣ q // P] ≤ α) : q ∈ quantile P X α :=
    by have h3 : 1 - α ≤ ℙ[ X ≥ᵣ q // P] := by rw [probability_ge_eq_one_sub]; linarith
       exact mem_quantile_iff.mpr ⟨h1, h3⟩

theorem mem_quantileLower_of_probability_lt (h1 : ℙ[ X <ᵣ q // P] ≤ α) : q ∈ quantileLower P X α :=
    by have h2 : ℙ[X ≥ᵣ q // P] ≥ 1 - α := by rw [probability_ge_eq_one_sub]; linarith
       exact mem_quantileLower_iff.mpr h2

theorem IsQuantile.isQuantileLower : IsQuantile P X α v → IsQuantileLower P X α v :=
    by simp[IsQuantile, IsQuantileLower]

theorem quantile_subset_quantileLower : quantile P X α ⊆ quantileLower P X α := fun _ => IsQuantile.isQuantileLower

/-- Monotonicity in random variable -/
theorem isCofinalFor_quantileLower_of_le (hle : X ≤ Y) : IsCofinalFor (quantileLower P X α) (quantileLower P Y α) := by
  intro q₁ hvar₁
  have hq₁ := le_refl q₁
  exact ⟨q₁, hvar₁.trans (probability_ge_anti hle hq₁), hq₁⟩

end Basic 

section Negation

variable [AddCommGroup V] [IsOrderedAddMonoid V]

theorem isQuantile_neg_iff : (IsQuantile P X α q) ↔ (IsQuantile P (-X) (1-α) (-q)) := by 
  rw [IsQuantile,IsQuantile,probability_geq_eq_neg_leq_neg, probability_leq_eq_neg_geq_neg, sub_sub_cancel] 
  exact and_comm

theorem mem_quantile_neg_iff : q ∈ quantile P X α ↔ (-q) ∈ quantile P (-X) (1-α) := isQuantile_neg_iff

end Negation 

section Bounds 


end Bounds 


-- TODO(naming): Basic.lean puts monotone-transformation lemmas in the hypothesis' namespace
-- (`Monotone.probability_le`, `StrictMono.probability_ge`); this section (and VaR's
-- `finVaR_comp_of_strictMono`) uses an `_of_monotone` suffix. Pick one; the namespace form allows
-- `hm.mem_quantile_comp h`.
section Transformations

variable {f : V → V}

-- the reverse implications of the following results do not hold
theorem mem_quantile_comp_of_monotone (hm : Monotone f) : q ∈ quantile P X α → (f q) ∈ quantile P (f ∘ X) α := by
    intro h; grw [mem_quantile_iff, hm.probability_le, hm.probability_geq] at h; exact h

theorem mem_quantile_comp_iff_of_strictMono (hm : StrictMono f) : q ∈ quantile P X α ↔ (f q) ∈ quantile P (f ∘ X) α := by 
    rw [mem_quantile_iff, mem_quantile_iff, hm.probability_le, hm.probability_ge]

theorem mem_quantileLower_comp_of_monotone (hm : Monotone f) : q ∈ quantileLower P X α → (f q) ∈ quantileLower P (f ∘ X) α := by
    intro h; grw [mem_quantileLower_iff, hm.probability_geq] at h; exact h

theorem mem_quantileLower_comp_iff_of_strictMono (hm : StrictMono f) : q ∈ quantileLower P X α ↔ (f q) ∈ quantileLower P (f ∘ X) α := by 
    rw [mem_quantileLower_iff, mem_quantileLower_iff, hm.probability_ge]

-- set transformations
theorem image_quantile_subset_quantile_comp_of_monotone (hm : Monotone f) : f '' quantile P X α ⊆  quantile P (f∘X) α := by
    intro q ⟨x, hx⟩ 
    rw [←hx.2] 
    exact mem_quantile_comp_of_monotone hm hx.1 

theorem image_quantileLower_subset_quantileLower_comp_of_monotone (hm : Monotone f) : f '' quantileLower P X α ⊆  quantileLower P (f∘X) α := by
    intro q ⟨x, hx⟩ 
    rw [←hx.2] 
    exact mem_quantileLower_comp_of_monotone hm hx.1 

-- this property only holds for a discrete random variable 
theorem isCofinalFor_quantile_comp_image_of_monotone (hm : Monotone f) : IsCofinalFor (quantile P (f∘X) α) (f '' quantile P X α) := by 
    unfold IsCofinalFor
    intro a ha 
    use a 
    rewrite [mem_quantile_iff] at ha 
    constructor
    swap; exact le_rfl
    refine (Set.mem_image f (quantile P X α) a).mpr ?_
    sorry 

-- this property only holds for a discrete random variable 
theorem isCoinitialFor_quantile_comp_image_of_monotone (hm : Monotone f) : IsCoinitialFor (quantile P (f∘X) α) (f '' quantile P X α) := by 
    sorry 

end Transformations

section CashInvariance

-- adds a constant to the values, which needs `+`, `•` and `1` on `V`
variable [Field V] [IsStrictOrderedRing V] {c : V}

theorem mem_quantileLower_add_const_iff : q ∈ quantileLower P X α ↔ (q+c) ∈ quantileLower P (X+c•1) α := by
  constructor
  · intro h; rw [mem_quantileLower_iff, probability_geq_add_const c] at h; exact h
  · intro h; rw [mem_quantileLower_iff, probability_geq_add_const c]; exact h

/-- Adding a constant to a random variable shifts the quantile -/
theorem quantileLower_add_const_eq_image : quantileLower P (X+c•1) α = (fun x ↦ x+c) '' quantileLower P X α := by
  apply Set.eq_of_subset_of_subset
  · unfold Set.image
    intro qc hqc
    use qc-c
    constructor
    · generalize hqcq : qc - c = q
      rw [mem_quantileLower_add_const_iff (c:=c)]
      have hqcq2 : qc = q + c := by rw[←hqcq]; ring
      rw [hqcq2] at hqc
      exact hqc
    · simp
  · unfold Set.image
    intro q hq
    obtain ⟨a, ha⟩ := hq
    rw [mem_quantileLower_add_const_iff (c:=c)] at ha
    rw [←ha.2]
    exact ha.1

end CashInvariance

end Statistic

