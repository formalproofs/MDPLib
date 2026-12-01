import MDPLib

/-!
  # Computability guards

  This file is the checks that the main quantities in this library are actually computable
  when instantiated for ℚ. Two independent guards, both of which fire at *elaboration* time --
  so `lake build MDPLibTest` is the whole test, and it builds `olean`s only. 

  1. Each `ev*` below is a plain `def`. If any definition it touches ever becomes
     noncomputable, the build fails with
     `failed to compile definition, consider marking it as 'noncomputable'`.
  2. Each `#guard` additionally pins the value, so a silent change in meaning is caught too.

  Note: `by decide` fails here in `Fin n`-indexed sum because `Finset.univ` elaborates with 
  the `FinEnum`-derived `Fintype` instance rather than `Fin.fintype`, and `FinEnum.equiv`
  . Use `by decide +kernel`, or `by decide +native`
-/

open Findist FinRV Statistic Risk Matrix

def P3 : Findist ℚ (Fin 3) := dirac 1
def X3 : FinRV (Fin 3) ℚ := ![1, 2, 10]
def a3 : RiskLevel ℚ := ⟨1/2, by unfold IsRiskLevel; norm_num⟩

-- Probability, expectation and their conditional forms
def evExpect  : ℚ := 𝔼[X3 // P3]
def evProb    : ℚ := ℙ[X3 ≤ᵣ (2:ℚ) // P3]
def evProbCnd : ℚ := ℙ[X3 ≤ᵣ (2:ℚ) | X3 ≥ᵣ (1:ℚ) // P3]
def evExpCnd  : ℚ := 𝔼[X3 | X3 ≥ᵣ (1:ℚ) // P3]
def evCdf     : ℚ := cdf P3 X3 2
def evInd     : ℚ := (𝕀 ∘ (X3 ≤ᵣ (2:ℚ))) 1

-- Order statistics, Value at Risk, permutation invariance
def evMax     : ℚ := FinRV.maxQuark X3
def evMin     : ℚ := FinRV.minQuark X3
def evVaR     : ℚ := VaR[X3 // P3, a3]
def evVaRSet  : List ℚ := (finVaRSet P3 X3 a3).sort (· ≤ ·)
def evPerm    : ℚ := 𝔼[X3 // P3.comp (Equiv.refl _)]

-- Values in `ℕ`, probabilities in `ℚ`
def D3 : FinRV (Fin 3) ℕ := ![1, 2, 10]
def evVaRNat  : ℕ := VaR[D3 // P3, a3]
def evAbove   : List ℕ := (aboveQuantileSet P3 D3 ⟨1/2, by norm_num, by norm_num⟩).sort (· ≤ ·)
def evBelow   : List ℕ := (belowQuantileSet P3 D3 ⟨1/2, by norm_num, by norm_num⟩).sort (· ≤ ·)

/-
-- Transition matrices and the Bellman backup
def Pm : ProbabilityMatrix ℚ (Fin 2) where
  toMatrix := !![1/2, 1/2; 0, 1]
  mulVec_one := by decide +kernel
  nonneg := by intro i j; fin_cases i <;> fin_cases j <;> norm_num

def Proc : DiscountedMRP ℚ (Fin 2) where
  r := ![1, 0]
  transition := Pm
  γ := 1/2
  discount_in_range := by norm_num

def evBellman : Fin 2 → ℚ := 𝔹[![2, 4] // Proc]
-/

#guard evExpect  == 2
#guard evProb    == 1
#guard evProbCnd == 1
#guard evExpCnd  == 2
#guard evCdf     == 1
#guard evInd     == 1
#guard evMax     == 10
#guard evMin     == 1
#guard evVaR     == 2
#guard evVaRSet  == [1, 2]
#guard evPerm    == 2
#guard evVaRNat  == 2
#guard evAbove   == [1, 2]
#guard evBelow   == [2, 10]

--#guard evBellman 0 == 1 + (1/2) * 3
--#guard evBellman 1 == 0 + (1/2) * 4

/-! ## The `ℝ` side

At `ℝ` the definitions are `noncomputable` (`Real.instField` is), which is expected and
documented. What must still hold is that every *statement* elaborates and every theorem
applies -- that is the scalar-genericity claim. -/

noncomputable example (P : Findist ℝ (Fin 3)) (X : FinRV (Fin 3) ℝ) (α : RiskLevel ℝ) : ℝ :=
  VaR[X // P, α]

example (P : Findist ℝ (Fin 3)) (X : FinRV (Fin 3) ℝ) (α : RiskLevel ℝ) :
    IsVaR P X α (VaR[X // P, α]) := isVaR_finVaR

example (P : Findist ℝ (Fin 3)) (X : FinRV (Fin 3) ℝ) : FinRV.minQuark X ≤ 𝔼[X // P] := expect_ge_minQuark

example (P : Findist ℝ (Fin 3)) (X Y : FinRV (Fin 3) ℝ) (h : X ≤ Y) :
    𝔼[X // P] ≤ 𝔼[Y // P] := expect_mono h

-- and the proof-layer bridge to Mathlib's simplex (noncomputable by design)
noncomputable example (P : Findist ℚ (Fin 3)) : Convexity.StdSimplex ℚ (Fin 3) := P.toStdSimplex

example (P : Findist ℚ (Fin 3)) (X : FinRV (Fin 3) ℚ) :
    (P.toStdSimplex).iConvexComb X = 𝔼[X // P] := Findist.toStdSimplex_iConvexComb P X
