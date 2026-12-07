module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihyun Kim, Piotr Kokoszka, "Extremal
   correlation coefficient for functional data", arXiv:2405.17318,
   https://arxiv.org/abs/2405.17318. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_17318.MartingaleBernstein
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Moments.Variance

import PaperLib.Probability.Concentration.Bennett
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Disintegration.Integral
import TauCeti.MeasureTheory.Measure.Tail
import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# General Martingale-Difference Bernstein Inequality (Lemma `l:Bern`)

Formalizes Lemma `l:Bern` (`ecc.tex:1181-1199`, following McDiarmid 1998, Theorem 3.8) for
general (possibly dependent) random variables `Z : Fin n → Ω → 𝓏` taking values in any nonempty
`StandardBorelSpace 𝓏` (in particular any Borel measurable subset of Euclidean space, or any
separable Banach/Hilbert space):

- `Papers.arxiv_2405_17318.prefixProj`: projection of `Fin n → 𝓏` onto the first `k` coordinates.
- `Papers.arxiv_2405_17318.condPrefixExp`: regular conditional expectation version
  `E[f(Z) | Z_j = z_j, j < k]` via `ProbabilityTheory.condDistrib`.
- `Papers.arxiv_2405_17318.condDeviationFun`: coordinate martingale-difference deviation `g_i`
  (`eq:gi`) and its pointwise telescoping decomposition `sum_condDeviationFun_eq_sub_integral`.
- `Papers.arxiv_2405_17318.condLawStep`, `Papers.arxiv_2405_17318.condStepVar`: conditional step
  distribution of `Z_i` given `(Z_j)_{j < i}` and conditional variance
  `var[g_i(z_0, ..., z_{i-1}, Z'_i)]` (`eq:v`).
- `Papers.arxiv_2405_17318.condMaxDeviation`, `Papers.arxiv_2405_17318.condSupSumCondVar`:
  supremum upper deviation `b` (`eq:b`) and supremum sum of conditional variances `v̂` (`eq:v`).
- `Papers.arxiv_2405_17318.lemma_bern`, `Papers.arxiv_2405_17318.lemma_bern_two_sided`,
  `Papers.arxiv_2405_17318.lemma_bern_euclidean_subset`: McDiarmid's martingale-difference
  Bernstein inequality for arbitrary dependent `Z`, its two-sided form, and its specialization to a
  measurable subset of `EuclideanSpace ℝ (Fin d)`.
- `Papers.arxiv_2405_17318.exists_dependent_martingale_bernstein_witness`: concrete non-vacuity
  witness with genuinely dependent coordinates (`¬ IndepFun (Z 0) (Z 1) P`) and state-dependent
  conditional step variance.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal

namespace Papers.arxiv_2405_17318

/-! ### 1. Prefix projections and regular conditional expectations -/

section PrefixAndCondExp

section PrefixSigma
variable {Ω 𝓏 : Type*} {n : ℕ}

private lemma prefixSigmaAlgebra_mono [MeasurableSpace 𝓏] (Z : Fin n → Ω → 𝓏) {k l : ℕ}
    (hkl : k ≤ l) : prefixSigmaAlgebra Z k ≤ prefixSigmaAlgebra Z l := by
  rw [prefixSigmaAlgebra_def, prefixSigmaAlgebra_def]
  intro s ⟨S, hS, hs⟩
  rw [← hs]
  let proj : ({j : Fin n // (j : ℕ) < l} → 𝓏) → ({j : Fin n // (j : ℕ) < k} → 𝓏) :=
    fun u j ↦ u ⟨j.1, lt_of_lt_of_le j.2 hkl⟩
  have hproj : Measurable proj := measurable_pi_iff.mpr fun j ↦ measurable_pi_apply _
  exact ⟨proj ⁻¹' S, hproj hS, rfl⟩

end PrefixSigma

variable {Ω 𝓏 : Type*} [MeasurableSpace Ω] {n : ℕ}

/-- Projection of `Fin n → 𝓏` onto the first `k` coordinates `{j : Fin n // (j : ℕ) < k} → 𝓏`. -/
def prefixProj (k : ℕ) (z : Fin n → 𝓏) : {j : Fin n // (j : ℕ) < k} → 𝓏 :=
  fun j ↦ z j.1

theorem prefixProj_def (k : ℕ) (z : Fin n → 𝓏) :
    prefixProj k z = fun j : {j : Fin n // (j : ℕ) < k} ↦ z j.1 := by
  rfl

@[simp, grind =]
theorem prefixProj_apply (k : ℕ) (z : Fin n → 𝓏) (j : {j : Fin n // (j : ℕ) < k}) :
    prefixProj k z j = z j.1 := by
  rfl

private lemma measurable_prefixProj [MeasurableSpace 𝓏] (k : ℕ) :
    Measurable (prefixProj (n := n) (𝓏 := 𝓏) k) :=
  Measurable.of_eval fun j ↦ measurable_pi_apply j.1

private def extendPrefix (i : Fin n) (u : {j : Fin n // (j : ℕ) < (i : ℕ)} → 𝓏) (x : 𝓏) :
    {j : Fin n // (j : ℕ) < (i : ℕ) + 1} → 𝓏 :=
  fun j ↦ if h : (j.1 : ℕ) < (i : ℕ) then u ⟨j.1, h⟩ else x

private lemma measurable_extendPrefix [MeasurableSpace 𝓏] (i : Fin n) :
    Measurable (fun p : ({j : Fin n // (j : ℕ) < (i : ℕ)} → 𝓏) × 𝓏 ↦
      extendPrefix i p.1 p.2) := by
  refine Measurable.of_eval fun j ↦ ?_
  dsimp only [extendPrefix]
  split_ifs
  · exact (measurable_pi_apply _).comp measurable_fst
  · exact measurable_snd

@[simp]
private lemma extendPrefix_prefixProj_update (i : Fin n) (z : Fin n → 𝓏) (x : 𝓏) :
    extendPrefix i (prefixProj (i : ℕ) z) x = prefixProj ((i : ℕ) + 1) (Function.update z i x) := by
  classical
  ext j
  dsimp only [extendPrefix, prefixProj]
  split_ifs with h
  · have hji : j.1 ≠ i := fun heq ↦ by omega
    simp [Function.update_of_ne hji]
  · have hji : j.1 = i := Fin.ext (by have := j.2; omega)
    simp [hji]

private lemma extendPrefix_prefixProj_self (i : Fin n) (z : Fin n → 𝓏) :
    extendPrefix i (prefixProj (i : ℕ) z) (z i) = prefixProj ((i : ℕ) + 1) z := by
  simp

@[simp]
private lemma prefixProj_update_of_le {k : ℕ} {i : Fin n} (hk : k ≤ (i : ℕ)) (z : Fin n → 𝓏)
    (x : 𝓏) : prefixProj k (Function.update z i x) = prefixProj k z := by
  classical
  ext j
  have hji : j.1 ≠ i := fun heq ↦ by have := j.2; omega
  simp [Function.update_of_ne hji]

variable [MeasurableSpace 𝓏] [StandardBorelSpace 𝓏] [Nonempty 𝓏]

/-- Prefix-space function underlying `condPrefixExp`. -/
noncomputable def condPrefixExpOnPrefix (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Fin n → Ω → 𝓏) (f : (Fin n → 𝓏) → ℝ) (k : ℕ) :
    ({j : Fin n // (j : ℕ) < k} → 𝓏) → ℝ :=
  if k = 0 then fun _ ↦ ∫ ω, f (fun j ↦ Z j ω) ∂P
  else if hk : n ≤ k then fun u ↦ f (fun j ↦ u ⟨j, lt_of_lt_of_le j.isLt hk⟩)
  else fun u ↦ ∫ w, f w ∂(condDistrib (fun ω j ↦ Z j ω)
    (fun ω ↦ prefixProj k (fun j ↦ Z j ω)) P u)

theorem condPrefixExpOnPrefix_def (P : Measure Ω) [IsProbabilityMeasure P] (Z : Fin n → Ω → 𝓏)
    (f : (Fin n → 𝓏) → ℝ) (k : ℕ) :
    condPrefixExpOnPrefix P Z f k =
      if k = 0 then fun _ ↦ ∫ ω, f (fun j ↦ Z j ω) ∂P
      else if hk : n ≤ k then fun u ↦ f (fun j ↦ u ⟨j, lt_of_lt_of_le j.isLt hk⟩)
      else fun u ↦ ∫ w, f w ∂(condDistrib (fun ω j ↦ Z j ω)
        (fun ω ↦ prefixProj k (fun j ↦ Z j ω)) P u) := by
  rfl

/-- Regular conditional expectation version of `E[f(Z) | Z_j = z_j, (j : ℕ) < k]`.
Equals `∫ ω, f (fun j ↦ Z j ω) ∂P` at `k = 0`, `f z` for `n ≤ k`, and the `condDistrib`
integral for `0 < k < n`. -/
noncomputable def condPrefixExp (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Fin n → Ω → 𝓏) (f : (Fin n → 𝓏) → ℝ) (k : ℕ) (z : Fin n → 𝓏) : ℝ :=
  condPrefixExpOnPrefix P Z f k (prefixProj k z)

theorem condPrefixExp_def (P : Measure Ω) [IsProbabilityMeasure P] (Z : Fin n → Ω → 𝓏)
    (f : (Fin n → 𝓏) → ℝ) (k : ℕ) (z : Fin n → 𝓏) :
    condPrefixExp P Z f k z = condPrefixExpOnPrefix P Z f k (prefixProj k z) := by
  rfl

@[simp, grind =]
theorem condPrefixExp_zero (P : Measure Ω) [IsProbabilityMeasure P] (Z : Fin n → Ω → 𝓏)
    (f : (Fin n → 𝓏) → ℝ) (z : Fin n → 𝓏) :
    condPrefixExp P Z f 0 z = ∫ ω, f (fun j ↦ Z j ω) ∂P := by
  simp [condPrefixExp, condPrefixExpOnPrefix]

/-- For `n ≤ k`, `condPrefixExp P Z f k z = f z`. -/
theorem condPrefixExp_of_ge (P : Measure Ω) [IsProbabilityMeasure P] (Z : Fin n → Ω → 𝓏)
    (f : (Fin n → 𝓏) → ℝ) {k : ℕ} (hk : n ≤ k) (z : Fin n → 𝓏) :
    condPrefixExp P Z f k z = f z := by
  by_cases hk0 : k = 0
  · subst hk0
    have hn0 : n = 0 := Nat.le_zero.mp hk
    subst hn0
    have hsub : ∀ ω, (fun j : Fin 0 ↦ Z j ω) = z := fun _ ↦ Subsingleton.elim _ _
    simp [condPrefixExp, condPrefixExpOnPrefix, hsub]
  · simp [condPrefixExp, condPrefixExpOnPrefix, hk0, hk]

@[simp, grind =]
theorem condPrefixExp_self (P : Measure Ω) [IsProbabilityMeasure P] (Z : Fin n → Ω → 𝓏)
    (f : (Fin n → 𝓏) → ℝ) (z : Fin n → 𝓏) :
    condPrefixExp P Z f n z = f z :=
  condPrefixExp_of_ge P Z f le_rfl z

@[simp, grind =]
theorem condPrefixExp_update_of_le (P : Measure Ω) [IsProbabilityMeasure P] (Z : Fin n → Ω → 𝓏)
    (f : (Fin n → 𝓏) → ℝ) {k : ℕ} {i : Fin n} (hk : k ≤ (i : ℕ)) (z : Fin n → 𝓏) (x : 𝓏) :
    condPrefixExp P Z f k (Function.update z i x) = condPrefixExp P Z f k z := by
  simp [condPrefixExp, prefixProj_update_of_le hk]

@[simp]
theorem condPrefixExp_neg (P : Measure Ω) [IsProbabilityMeasure P] (Z : Fin n → Ω → 𝓏)
    (f : (Fin n → 𝓏) → ℝ) (k : ℕ) (z : Fin n → 𝓏) :
    condPrefixExp P Z (fun w ↦ -f w) k z = -condPrefixExp P Z f k z := by
  unfold condPrefixExp condPrefixExpOnPrefix
  split_ifs <;> simp [integral_neg]

/-- Coordinate martingale-difference deviation `g_i` (`eq:gi`, `ecc.tex:1185`) for general
(possibly dependent) random variables `Z`. -/
noncomputable def condDeviationFun (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Fin n → Ω → 𝓏) (f : (Fin n → 𝓏) → ℝ) (i : Fin n) (z : Fin n → 𝓏) : ℝ :=
  condPrefixExp P Z f ((i : ℕ) + 1) z - condPrefixExp P Z f (i : ℕ) z

theorem condDeviationFun_def (P : Measure Ω) [IsProbabilityMeasure P] (Z : Fin n → Ω → 𝓏)
    (f : (Fin n → 𝓏) → ℝ) (i : Fin n) (z : Fin n → 𝓏) :
    condDeviationFun P Z f i z =
      condPrefixExp P Z f ((i : ℕ) + 1) z - condPrefixExp P Z f (i : ℕ) z := by
  rfl

@[simp]
theorem condDeviationFun_neg (P : Measure Ω) [IsProbabilityMeasure P] (Z : Fin n → Ω → 𝓏)
    (f : (Fin n → 𝓏) → ℝ) (i : Fin n) (z : Fin n → 𝓏) :
    condDeviationFun P Z (fun w ↦ -f w) i z = -condDeviationFun P Z f i z := by
  simp [condDeviationFun_def]; ring

private noncomputable def condDeviationFunOnPrefix (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Fin n → Ω → 𝓏) (f : (Fin n → 𝓏) → ℝ) (i : Fin n)
    (u : {j : Fin n // (j : ℕ) < (i : ℕ)} → 𝓏) (x : 𝓏) : ℝ :=
  condPrefixExpOnPrefix P Z f ((i : ℕ) + 1) (extendPrefix i u x) -
    condPrefixExpOnPrefix P Z f (i : ℕ) u

private lemma condDeviationFun_update_eq (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Fin n → Ω → 𝓏) (f : (Fin n → 𝓏) → ℝ) (i : Fin n) (z : Fin n → 𝓏) (x : 𝓏) :
    condDeviationFun P Z f i (Function.update z i x) =
      condDeviationFunOnPrefix P Z f i (prefixProj (i : ℕ) z) x := by
  simp [condDeviationFun, condDeviationFunOnPrefix, condPrefixExp]

private lemma condDeviationFun_eq_onPrefix (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Fin n → Ω → 𝓏) (f : (Fin n → 𝓏) → ℝ) (i : Fin n) (z : Fin n → 𝓏) :
    condDeviationFun P Z f i z =
      condDeviationFunOnPrefix P Z f i (prefixProj (i : ℕ) z) (z i) := by
  simpa using condDeviationFun_update_eq P Z f i z (z i)

@[simp, grind =]
theorem condDeviationFun_update_of_lt (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Fin n → Ω → 𝓏) (f : (Fin n → 𝓏) → ℝ) {i j : Fin n} (hij : (i : ℕ) < (j : ℕ))
    (z : Fin n → 𝓏) (x : 𝓏) :
    condDeviationFun P Z f i (Function.update z j x) = condDeviationFun P Z f i z := by
  simp [condDeviationFun_def, condPrefixExp_update_of_le P Z f (Nat.succ_le_of_lt hij),
    condPrefixExp_update_of_le P Z f hij.le]

/-- Pointwise telescoping decomposition of `f z - ∫ ω, f (fun j ↦ Z j ω) ∂P` as the sum of
`condDeviationFun P Z f i z`. -/
theorem sum_condDeviationFun_eq_sub_integral (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Fin n → Ω → 𝓏) (f : (Fin n → 𝓏) → ℝ) (z : Fin n → 𝓏) :
    ∑ i : Fin n, condDeviationFun P Z f i z = f z - ∫ ω, f (fun j ↦ Z j ω) ∂P := by
  have htel := Finset.sum_range_sub (fun k ↦ condPrefixExp P Z f k z) n
  rw [← Fin.sum_univ_eq_sum_range (fun k ↦
    condPrefixExp P Z f (k + 1) z - condPrefixExp P Z f k z) n] at htel
  simpa [condDeviationFun_def] using htel

/-- Regular conditional distribution of `Z i` given `(Z_j)_{(j : ℕ) < (i : ℕ)} = prefixProj i z`. -/
noncomputable def condLawStep (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Fin n → Ω → 𝓏) (i : Fin n) (z : Fin n → 𝓏) : Measure 𝓏 :=
  condDistrib (Z i) (fun ω ↦ prefixProj (i : ℕ) (fun j ↦ Z j ω)) P (prefixProj (i : ℕ) z)

theorem condLawStep_def (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Fin n → Ω → 𝓏) (i : Fin n) (z : Fin n → 𝓏) :
    condLawStep P Z i z =
      condDistrib (Z i) (fun ω ↦ prefixProj (i : ℕ) (fun j ↦ Z j ω)) P (prefixProj (i : ℕ) z) := by
  rfl

instance instIsProbabilityMeasure_condLawStep (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Fin n → Ω → 𝓏) (i : Fin n) (z : Fin n → 𝓏) :
    IsProbabilityMeasure (condLawStep P Z i z) := by
  rw [condLawStep_def]; infer_instance

/-- Conditional variance `var[g_i(z_0, ..., z_{i-1}, Z'_i)]` (`eq:v`, `ecc.tex:1193`). -/
noncomputable def condStepVar (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Fin n → Ω → 𝓏) (f : (Fin n → 𝓏) → ℝ) (i : Fin n) (z : Fin n → 𝓏) : ℝ :=
  variance (fun x ↦ condDeviationFun P Z f i (Function.update z i x)) (condLawStep P Z i z)

theorem condStepVar_def (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Fin n → Ω → 𝓏) (f : (Fin n → 𝓏) → ℝ) (i : Fin n) (z : Fin n → 𝓏) :
    condStepVar P Z f i z =
      variance (fun x ↦ condDeviationFun P Z f i (Function.update z i x))
        (condLawStep P Z i z) := by
  rfl

/-- `condStepVar` is nonnegative everywhere. -/
theorem condStepVar_nonneg (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Fin n → Ω → 𝓏) (f : (Fin n → 𝓏) → ℝ) (i : Fin n) (z : Fin n → 𝓏) :
    0 ≤ condStepVar P Z f i z :=
  variance_nonneg _ _

@[simp]
theorem condStepVar_neg (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Fin n → Ω → 𝓏) (f : (Fin n → 𝓏) → ℝ) (i : Fin n) (z : Fin n → 𝓏) :
    condStepVar P Z (fun w ↦ -f w) i z = condStepVar P Z f i z := by
  simp [condStepVar_def, variance_fun_neg]

private noncomputable def condStepVarOnPrefix (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Fin n → Ω → 𝓏) (f : (Fin n → 𝓏) → ℝ) (i : Fin n)
    (u : {j : Fin n // (j : ℕ) < (i : ℕ)} → 𝓏) : ℝ :=
  variance (fun x ↦ condDeviationFunOnPrefix P Z f i u x)
    (condDistrib (Z i) (fun ω ↦ prefixProj (i : ℕ) (fun j ↦ Z j ω)) P u)

private lemma condStepVar_eq_onPrefix (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Fin n → Ω → 𝓏) (f : (Fin n → 𝓏) → ℝ) (i : Fin n) (z : Fin n → 𝓏) :
    condStepVar P Z f i z = condStepVarOnPrefix P Z f i (prefixProj (i : ℕ) z) := by
  simp only [condStepVar_def, condStepVarOnPrefix, condLawStep_def]
  congr 1; ext x; exact condDeviationFun_update_eq P Z f i z x

@[simp, grind =]
theorem condStepVar_update_of_le (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Fin n → Ω → 𝓏) (f : (Fin n → 𝓏) → ℝ) {i j : Fin n} (hij : (i : ℕ) ≤ (j : ℕ))
    (z : Fin n → 𝓏) (x : 𝓏) :
    condStepVar P Z f i (Function.update z j x) = condStepVar P Z f i z := by
  simp [condStepVar_eq_onPrefix, prefixProj_update_of_le hij]

/-- Supremum upper deviation `b = sup_{(i, z)} condDeviationFun P Z f i z` (`eq:b`, `ecc.tex:1189`).
-/
noncomputable def condMaxDeviation (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Fin n → Ω → 𝓏) (f : (Fin n → 𝓏) → ℝ) : ℝ :=
  sSup (Set.range fun p : Fin n × (Fin n → 𝓏) ↦ condDeviationFun P Z f p.1 p.2)

theorem condMaxDeviation_def (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Fin n → Ω → 𝓏) (f : (Fin n → 𝓏) → ℝ) :
    condMaxDeviation P Z f =
      sSup (Set.range fun p : Fin n × (Fin n → 𝓏) ↦ condDeviationFun P Z f p.1 p.2) := by
  rfl

/-- Every coordinate deviation is bounded above by `condMaxDeviation` when bounded above. -/
theorem condDeviationFun_le_condMaxDeviation {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Fin n → Ω → 𝓏} {f : (Fin n → 𝓏) → ℝ}
    (hb : BddAbove (Set.range fun p : Fin n × (Fin n → 𝓏) ↦ condDeviationFun P Z f p.1 p.2))
    (i : Fin n) (z : Fin n → 𝓏) :
    condDeviationFun P Z f i z ≤ condMaxDeviation P Z f :=
  le_csSup hb ⟨(i, z), rfl⟩

/-- Supremum sum of conditional step variances
`v̂ = sup_z ∑ i : Fin n, condStepVar P Z f i z` (`eq:v`, `ecc.tex:1193`). -/
noncomputable def condSupSumCondVar (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Fin n → Ω → 𝓏) (f : (Fin n → 𝓏) → ℝ) : ℝ :=
  sSup (Set.range fun z : Fin n → 𝓏 ↦ ∑ i : Fin n, condStepVar P Z f i z)

theorem condSupSumCondVar_def (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Fin n → Ω → 𝓏) (f : (Fin n → 𝓏) → ℝ) :
    condSupSumCondVar P Z f =
      sSup (Set.range fun z : Fin n → 𝓏 ↦ ∑ i : Fin n, condStepVar P Z f i z) := by
  rfl

/-- Every coordinate variance sum is bounded above by `condSupSumCondVar` when bounded above. -/
theorem sum_condStepVar_le_condSupSumCondVar {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Fin n → Ω → 𝓏} {f : (Fin n → 𝓏) → ℝ}
    (hv : BddAbove (Set.range fun z : Fin n → 𝓏 ↦ ∑ i : Fin n, condStepVar P Z f i z))
    (z : Fin n → 𝓏) :
    ∑ i : Fin n, condStepVar P Z f i z ≤ condSupSumCondVar P Z f :=
  le_csSup hv ⟨z, rfl⟩

private lemma exists_mem_univ_of_prob_gen (P : Measure Ω) [IsProbabilityMeasure P] :
    Nonempty Ω := by
  by_contra! h
  have h0 : P Set.univ = 0 := by rw [Set.eq_empty_of_isEmpty (Set.univ : Set Ω), measure_empty]
  exact one_ne_zero ((IsProbabilityMeasure.measure_univ (μ := P)).symm.trans h0)

/-- `condSupSumCondVar` is nonnegative whenever it is bounded above. -/
theorem condSupSumCondVar_nonneg {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Fin n → Ω → 𝓏} {f : (Fin n → 𝓏) → ℝ}
    (hv : BddAbove (Set.range fun z : Fin n → 𝓏 ↦ ∑ i : Fin n, condStepVar P Z f i z)) :
    0 ≤ condSupSumCondVar P Z f := by
  obtain ⟨ω₀⟩ := exists_mem_univ_of_prob_gen P
  exact (Finset.sum_nonneg fun i _ ↦ condStepVar_nonneg P Z f i _).trans
    (sum_condStepVar_le_condSupSumCondVar hv (fun j ↦ Z j ω₀))

end PrefixAndCondExp

/-! ### 2. Measurability, L² stability, and martingale-difference properties -/

section ConditionalMartingaleProperties

variable {Ω 𝓏 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓏] [StandardBorelSpace 𝓏]
  [Nonempty 𝓏] {n : ℕ}

private lemma measurable_condPrefixExpOnPrefix (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Fin n → Ω → 𝓏) {f : (Fin n → 𝓏) → ℝ} (hf : Measurable f) (k : ℕ) :
    Measurable (condPrefixExpOnPrefix P Z f k) := by
  unfold condPrefixExpOnPrefix
  split_ifs with hk0 hk
  · exact measurable_const
  · exact hf.comp (Measurable.of_eval fun j ↦ measurable_pi_apply _)
  · exact ((hf.comp measurable_snd).stronglyMeasurable.integral_condDistrib).measurable

private lemma measurable_condPrefixExp (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Fin n → Ω → 𝓏) {f : (Fin n → 𝓏) → ℝ} (hf : Measurable f) (k : ℕ) :
    Measurable (condPrefixExp P Z f k) :=
  (measurable_condPrefixExpOnPrefix P Z hf k).comp (measurable_prefixProj k)

private lemma measurable_condDeviationFunOnPrefix (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Fin n → Ω → 𝓏) {f : (Fin n → 𝓏) → ℝ} (hf : Measurable f) (i : Fin n) :
    Measurable (fun p : ({j : Fin n // (j : ℕ) < (i : ℕ)} → 𝓏) × 𝓏 ↦
      condDeviationFunOnPrefix P Z f i p.1 p.2) := by
  unfold condDeviationFunOnPrefix
  exact ((measurable_condPrefixExpOnPrefix P Z hf ((i : ℕ) + 1)).comp
    (measurable_extendPrefix i)).sub
    ((measurable_condPrefixExpOnPrefix P Z hf (i : ℕ)).comp measurable_fst)

private lemma measurable_condDeviationFun (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Fin n → Ω → 𝓏) {f : (Fin n → 𝓏) → ℝ} (hf : Measurable f) (i : Fin n) :
    Measurable (condDeviationFun P Z f i) :=
  (measurable_condPrefixExp P Z hf ((i : ℕ) + 1)).sub (measurable_condPrefixExp P Z hf (i : ℕ))

private lemma measurable_condStepVarOnPrefix (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Fin n → Ω → 𝓏) {f : (Fin n → 𝓏) → ℝ} (hf : Measurable f) (i : Fin n) :
    Measurable (condStepVarOnPrefix P Z f i) := by
  let G : ({j : Fin n // (j : ℕ) < (i : ℕ)} → 𝓏) × 𝓏 → ℝ :=
    fun p ↦ condDeviationFunOnPrefix P Z f i p.1 p.2
  have hG : StronglyMeasurable G :=
    (measurable_condDeviationFunOnPrefix P Z hf i).stronglyMeasurable
  let m : ({j : Fin n // (j : ℕ) < (i : ℕ)} → 𝓏) → ℝ :=
    fun u ↦ ∫ x, G (u, x) ∂condDistrib (Z i) (fun ω ↦ prefixProj (i : ℕ) (fun j ↦ Z j ω)) P u
  have hm : StronglyMeasurable m := hG.integral_condDistrib
  have hsq : StronglyMeasurable (fun p : ({j : Fin n // (j : ℕ) < (i : ℕ)} → 𝓏) × 𝓏 ↦
      (G p - m p.1) ^ 2) :=
    (hG.sub (hm.comp_measurable measurable_fst)).pow 2
  have heq : condStepVarOnPrefix P Z f i =
      fun u ↦ ∫ x, (G (u, x) - m u) ^ 2
        ∂condDistrib (Z i) (fun ω ↦ prefixProj (i : ℕ) (fun j ↦ Z j ω)) P u := by
    ext u
    exact variance_eq_integral
      (hG.measurable.comp (measurable_const.prodMk measurable_id)).aemeasurable
  rw [heq]
  exact hsq.integral_condDistrib.measurable

private lemma measurable_condStepVar (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Fin n → Ω → 𝓏) {f : (Fin n → 𝓏) → ℝ} (hf : Measurable f) (i : Fin n) :
    Measurable (condStepVar P Z f i) := by
  have heq : condStepVar P Z f i = fun z ↦ condStepVarOnPrefix P Z f i (prefixProj (i : ℕ) z) :=
    funext (condStepVar_eq_onPrefix P Z f i)
  rw [heq]
  exact (measurable_condStepVarOnPrefix P Z hf i).comp (measurable_prefixProj (i : ℕ))

/-- Under general dependence, `condPrefixExp P Z f k (Z ·)` agrees `P`-almost everywhere with the
measure-theoretic conditional expectation `P[fun ω' ↦ f (Z ω') | prefixSigmaAlgebra Z k]`. -/
theorem condPrefixExp_ae_eq_condExp {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Fin n → Ω → 𝓏} (hZ : ∀ j, Measurable (Z j))
    {f : (Fin n → 𝓏) → ℝ} (hf : Measurable f)
    (hf_int : Integrable (fun ω ↦ f (fun j ↦ Z j ω)) P) (k : ℕ) :
    (fun ω ↦ condPrefixExp P Z f k (fun j ↦ Z j ω)) =ᵐ[P]
      P[fun ω' ↦ f (fun j ↦ Z j ω') | prefixSigmaAlgebra Z k] := by
  by_cases hk0 : k = 0
  · subst hk0
    have hbot : prefixSigmaAlgebra Z 0 = ⊥ := by
      rw [prefixSigmaAlgebra_def]
      refine le_antisymm (fun s hs ↦ ?_) bot_le
      rcases hs with ⟨S, _, rfl⟩
      let u₀ : {j : Fin n // (j : ℕ) < 0} → 𝓏 := fun j ↦ False.elim (Nat.not_lt_zero _ j.2)
      have hu : ∀ ω, (fun j : {j : Fin n // (j : ℕ) < 0} ↦ Z j.1 ω) = u₀ :=
        fun ω ↦ funext fun j ↦ False.elim (Nat.not_lt_zero _ j.2)
      by_cases hne : u₀ ∈ S
      · have : (fun ω (j : {j : Fin n // (j : ℕ) < 0}) ↦ Z j.1 ω) ⁻¹' S = Set.univ := by
          ext ω; simp [hu ω, hne]
        rw [this]; exact MeasurableSet.univ
      · have : (fun ω (j : {j : Fin n // (j : ℕ) < 0}) ↦ Z j.1 ω) ⁻¹' S = ∅ := by
          ext ω; simp [hu ω, hne]
        rw [this]; exact @MeasurableSet.empty Ω ⊥
    rw [hbot, condExp_bot]
    exact Filter.Eventually.of_forall fun ω ↦ condPrefixExp_zero P Z f _
  · by_cases hk : n ≤ k
    · have hm : Measurable[prefixSigmaAlgebra Z k] (fun ω ↦ f (fun j ↦ Z j ω)) := by
        rw [prefixSigmaAlgebra_def]
        intro s hs
        let proj : ({j : Fin n // (j : ℕ) < k} → 𝓏) → (Fin n → 𝓏) :=
          fun u j ↦ u ⟨j, lt_of_lt_of_le j.isLt hk⟩
        have hproj : Measurable proj := measurable_pi_iff.mpr fun j ↦ measurable_pi_apply _
        exact ⟨proj ⁻¹' (f ⁻¹' s), (hf.comp hproj) hs, rfl⟩
      rw [condExp_of_stronglyMeasurable (prefixSigmaAlgebra_le hZ k) hm.stronglyMeasurable hf_int]
      exact Filter.Eventually.of_forall fun ω ↦ condPrefixExp_of_ge P Z f hk _
    · have hX : Measurable (fun ω ↦ prefixProj k (fun j ↦ Z j ω)) :=
        (measurable_prefixProj k).comp (Measurable.of_eval hZ)
      have hY : AEMeasurable (fun ω j ↦ Z j ω) P := (Measurable.of_eval hZ).aemeasurable
      have heq : (fun ω ↦ condPrefixExp P Z f k (fun j ↦ Z j ω)) =
          fun ω ↦ ∫ w, f w ∂(condDistrib (fun ω j ↦ Z j ω)
            (fun ω ↦ prefixProj k (fun j ↦ Z j ω)) P (prefixProj k (fun j ↦ Z j ω))) := by
        ext ω; simp [condPrefixExp, condPrefixExpOnPrefix, hk0, hk]
      rw [heq, prefixSigmaAlgebra_def]
      exact (condExp_ae_eq_integral_condDistrib hX hY hf.stronglyMeasurable hf_int).symm

private lemma memLp_condPrefixExp {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Fin n → Ω → 𝓏} (hZ : ∀ j, Measurable (Z j))
    {f : (Fin n → 𝓏) → ℝ} (hf : Measurable f)
    (hf_L2 : MemLp (fun ω ↦ f (fun j ↦ Z j ω)) 2 P) (k : ℕ) :
    MemLp (fun ω ↦ condPrefixExp P Z f k (fun j ↦ Z j ω)) 2 P := by
  by_cases hk0 : k = 0
  · subst hk0
    have heq : (fun ω ↦ condPrefixExp P Z f 0 (fun j ↦ Z j ω)) =
        fun _ ↦ ∫ ω', f (fun j ↦ Z j ω') ∂P := funext fun ω ↦ condPrefixExp_zero P Z f _
    rw [heq]; exact memLp_const _
  · by_cases hk : n ≤ k
    · have heq : (fun ω ↦ condPrefixExp P Z f k (fun j ↦ Z j ω)) =
          fun ω ↦ f (fun j ↦ Z j ω) := funext fun ω ↦ condPrefixExp_of_ge P Z f hk _
      rw [heq]; exact hf_L2
    · let Xk : Ω → {j : Fin n // (j : ℕ) < k} → 𝓏 := fun ω ↦ prefixProj k (fun j ↦ Z j ω)
      let Y : Ω → Fin n → 𝓏 := fun ω j ↦ Z j ω
      have hXk : Measurable Xk := (measurable_prefixProj k).comp (Measurable.of_eval hZ)
      have hY : Measurable Y := Measurable.of_eval hZ
      have hsq_int : Integrable (fun ω ↦ (f (Y ω)) ^ 2) P := hf_L2.integrable_sq
      have hsq_map : Integrable (fun p : ({j : Fin n // (j : ℕ) < k} → 𝓏) × (Fin n → 𝓏) ↦
          (f p.2) ^ 2) (P.map fun ω ↦ (Xk ω, Y ω)) :=
        (integrable_map_measure ((hf.pow_const 2).comp measurable_snd).aestronglyMeasurable
          (hXk.prodMk hY).aemeasurable).mpr hsq_int
      have hae_sq := hsq_map.condDistrib_ae_map hXk.aemeasurable hY.aemeasurable
      have hint_sq := hsq_map.integral_norm_condDistrib_map hXk.aemeasurable hY.aemeasurable
      let g : ({j : Fin n // (j : ℕ) < k} → 𝓏) → ℝ := condPrefixExpOnPrefix P Z f k
      have hg_meas : Measurable g := measurable_condPrefixExpOnPrefix P Z hf k
      have hg_eq : g = fun u ↦ ∫ w, f w ∂(condDistrib Y Xk P u) := by
        ext u; simp [g, condPrefixExpOnPrefix, hk0, hk, Y, Xk]
      have hg_sq_int : Integrable (fun u ↦ (g u) ^ 2) (P.map Xk) := by
        refine hint_sq.mono' (hg_meas.pow_const 2).aestronglyMeasurable ?_
        filter_upwards [hae_sq] with u hu_sq
        have hu_L2 : MemLp f 2 (condDistrib Y Xk P u) :=
          (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr hu_sq
        have hvar := variance_nonneg f (condDistrib Y Xk P u)
        rw [variance_eq_sub hu_L2] at hvar
        rw [Real.norm_of_nonneg (sq_nonneg _), hg_eq]
        have hnorm_eq : ∫ w, ‖(f w) ^ 2‖ ∂(condDistrib Y Xk P u) =
            ∫ w, (f w) ^ 2 ∂(condDistrib Y Xk P u) :=
          integral_congr_ae (Filter.Eventually.of_forall fun w ↦ Real.norm_of_nonneg (sq_nonneg _))
        dsimp only [Pi.pow_apply] at hvar ⊢
        rw [hnorm_eq]
        linarith
      have hcomp_sq : Integrable (fun ω ↦ (g (Xk ω)) ^ 2) P :=
        (integrable_map_measure (hg_meas.pow_const 2).aestronglyMeasurable hXk.aemeasurable).mp
          hg_sq_int
      have hmeas_gX : Measurable (fun ω ↦ g (Xk ω)) := hg_meas.comp hXk
      exact (memLp_two_iff_integrable_sq hmeas_gX.aestronglyMeasurable).mpr hcomp_sq

private lemma condDeviationFunOnPrefix_ae_memLp_and_mean_zero
    {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Fin n → Ω → 𝓏} (hZ : ∀ j, Measurable (Z j))
    {f : (Fin n → 𝓏) → ℝ} (hf : Measurable f)
    (hf_L2 : MemLp (fun ω ↦ f (fun j ↦ Z j ω)) 2 P) (i : Fin n) :
    ∀ᵐ u ∂(P.map fun ω ↦ prefixProj (i : ℕ) (fun j ↦ Z j ω)),
      MemLp (fun x ↦ condDeviationFunOnPrefix P Z f i u x) 2
        (condDistrib (Z i) (fun ω ↦ prefixProj (i : ℕ) (fun j ↦ Z j ω)) P u) ∧
      ∫ x, condDeviationFunOnPrefix P Z f i u x
        ∂(condDistrib (Z i) (fun ω ↦ prefixProj (i : ℕ) (fun j ↦ Z j ω)) P u) = 0 := by
  let Xi : Ω → {j : Fin n // (j : ℕ) < (i : ℕ)} → 𝓏 :=
    fun ω ↦ prefixProj (i : ℕ) (fun j ↦ Z j ω)
  have hXi : Measurable Xi := (measurable_prefixProj (i : ℕ)).comp (Measurable.of_eval hZ)
  have hZi : Measurable (Z i) := hZ i
  have hf_int : Integrable (fun ω ↦ f (fun j ↦ Z j ω)) P := hf_L2.integrable one_le_two
  have hg_L2 : MemLp (fun ω ↦ condDeviationFun P Z f i (fun j ↦ Z j ω)) 2 P :=
    (memLp_condPrefixExp hZ hf hf_L2 ((i : ℕ) + 1)).sub
      (memLp_condPrefixExp hZ hf hf_L2 (i : ℕ))
  have hg_int : Integrable (fun ω ↦ condDeviationFun P Z f i (fun j ↦ Z j ω)) P :=
    hg_L2.integrable one_le_two
  let G : ({j : Fin n // (j : ℕ) < (i : ℕ)} → 𝓏) × 𝓏 → ℝ :=
    fun p ↦ condDeviationFunOnPrefix P Z f i p.1 p.2
  have hG_meas : Measurable G := measurable_condDeviationFunOnPrefix P Z hf i
  have hG_eq : (fun ω ↦ G (Xi ω, Z i ω)) = fun ω ↦ condDeviationFun P Z f i (fun j ↦ Z j ω) :=
    funext fun ω ↦ (condDeviationFun_eq_onPrefix P Z f i (fun j ↦ Z j ω)).symm
  have hG_sq_map : Integrable (fun p ↦ (G p) ^ 2) (P.map fun ω ↦ (Xi ω, Z i ω)) := by
    refine (integrable_map_measure (hG_meas.pow_const 2).aestronglyMeasurable
      (hXi.prodMk hZi).aemeasurable).mpr ?_
    have hG_sq_eq : (fun ω ↦ (G (Xi ω, Z i ω)) ^ 2) =
        fun ω ↦ (condDeviationFun P Z f i (fun j ↦ Z j ω)) ^ 2 :=
      funext fun ω ↦ congrArg (· ^ 2) (congrFun hG_eq ω)
    change Integrable (fun ω ↦ (G (Xi ω, Z i ω)) ^ 2) P
    rw [hG_sq_eq]
    exact hg_L2.integrable_sq
  have hae_L2 := hG_sq_map.condDistrib_ae_map hXi.aemeasurable hZi.aemeasurable
  have hcond_zero :
      P[fun ω ↦ condDeviationFun P Z f i (fun j ↦ Z j ω) | prefixSigmaAlgebra Z (i : ℕ)] =ᵐ[P]
        0 := by
    have h1 := condPrefixExp_ae_eq_condExp hZ hf hf_int ((i : ℕ) + 1)
    have h0 := condPrefixExp_ae_eq_condExp hZ hf hf_int (i : ℕ)
    have hm1 : prefixSigmaAlgebra Z ((i : ℕ) + 1) ≤ ‹MeasurableSpace Ω› :=
      prefixSigmaAlgebra_le hZ ((i : ℕ) + 1)
    have hm0 : prefixSigmaAlgebra Z (i : ℕ) ≤ ‹MeasurableSpace Ω› :=
      prefixSigmaAlgebra_le hZ (i : ℕ)
    have hle : prefixSigmaAlgebra Z (i : ℕ) ≤ prefixSigmaAlgebra Z ((i : ℕ) + 1) :=
      prefixSigmaAlgebra_mono Z (Nat.le_succ _)
    have hdiff : (fun ω ↦ condDeviationFun P Z f i (fun j ↦ Z j ω)) =ᵐ[P]
        P[fun ω' ↦ f (fun j ↦ Z j ω') | prefixSigmaAlgebra Z ((i : ℕ) + 1)] -
          P[fun ω' ↦ f (fun j ↦ Z j ω') | prefixSigmaAlgebra Z (i : ℕ)] := by
      filter_upwards [h1, h0] with ω ha hb
      simp [condDeviationFun_def, Pi.sub_apply, ha, hb]
    have hsub := condExp_sub
      (integrable_condExp (μ := P) (m := prefixSigmaAlgebra Z ((i : ℕ) + 1))
        (f := fun ω' ↦ f (fun j ↦ Z j ω')))
      (integrable_condExp (μ := P) (m := prefixSigmaAlgebra Z (i : ℕ))
        (f := fun ω' ↦ f (fun j ↦ Z j ω')))
      (prefixSigmaAlgebra Z (i : ℕ))
    have ht1 := condExp_condExp_of_le (μ := P) hle hm1 (f := fun ω' ↦ f (fun j ↦ Z j ω'))
    have ht0 := condExp_condExp_of_le (μ := P) le_rfl hm0 (f := fun ω' ↦ f (fun j ↦ Z j ω'))
    refine (condExp_congr_ae hdiff).trans ?_
    filter_upwards [hsub, ht1, ht0] with ω hs hta htb
    simp only [Pi.sub_apply, Pi.zero_apply] at hs hta htb ⊢
    linarith
  have hcond_int : P[fun ω ↦ G (Xi ω, Z i ω) | prefixSigmaAlgebra Z (i : ℕ)] =ᵐ[P]
      fun ω ↦ ∫ x, G (Xi ω, x) ∂condDistrib (Z i) Xi P (Xi ω) := by
    rw [prefixSigmaAlgebra_def]
    exact condExp_prod_ae_eq_integral_condDistrib hXi hZi.aemeasurable hG_meas.stronglyMeasurable
      (by
        change Integrable (fun ω ↦ G (Xi ω, Z i ω)) P
        rw [hG_eq]; exact hg_int)
  have hae_mean_P : ∀ᵐ ω ∂P, ∫ x, G (Xi ω, x) ∂condDistrib (Z i) Xi P (Xi ω) = 0 := by
    filter_upwards [hcond_zero, hcond_int] with ω hcz hci
    have hcz' : P[fun ω ↦ G (Xi ω, Z i ω) | prefixSigmaAlgebra Z (i : ℕ)] ω = 0 := by
      rw [hG_eq]; exact hcz
    exact hci.symm.trans hcz'
  have hae_mean_map : ∀ᵐ u ∂(P.map Xi), ∫ x, G (u, x) ∂condDistrib (Z i) Xi P u = 0 := by
    have hmeas_int : Measurable (fun u ↦ ∫ x, G (u, x) ∂condDistrib (Z i) Xi P u) :=
      hG_meas.stronglyMeasurable.integral_condDistrib.measurable
    rw [ae_map_iff hXi.aemeasurable (measurableSet_eq_fun hmeas_int measurable_const)]
    exact hae_mean_P
  filter_upwards [hae_L2, hae_mean_map] with u hu_sq hu_mean
  refine ⟨(memLp_two_iff_integrable_sq
    (hG_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mpr hu_sq,
    hu_mean⟩

end ConditionalMartingaleProperties

/-! ### 3. General dependent-variable McDiarmid–Bernstein inequality (Lemma `l:Bern`) -/

section DependentBernstein

variable {Ω 𝓏 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓏] [StandardBorelSpace 𝓏]
  [Nonempty 𝓏] {n : ℕ}

private noncomputable def depSupermartingaleExpOnPrefix (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Fin n → Ω → 𝓏) (f : (Fin n → 𝓏) → ℝ) (t b : ℝ) (k : ℕ)
    (v : {j : Fin n // (j : ℕ) < k} → 𝓏) : ℝ :=
  Real.exp (t * (∑ i : {i : Fin n // (i : ℕ) < k},
      condDeviationFunOnPrefix P Z f i.1 (fun j ↦ v ⟨j.1, lt_trans j.2 i.2⟩)
        (v ⟨i.1, i.2⟩)) -
    (bennettPhi (t * b) / b ^ 2) *
      (∑ i : {i : Fin n // (i : ℕ) < k},
        condStepVarOnPrefix P Z f i.1 (fun j ↦ v ⟨j.1, lt_trans j.2 i.2⟩)))

private lemma depSupermartingaleExpOnPrefix_eval (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Fin n → Ω → 𝓏) (f : (Fin n → 𝓏) → ℝ) (t b : ℝ) (k : ℕ) (z : Fin n → 𝓏) :
    depSupermartingaleExpOnPrefix P Z f t b k (prefixProj k z) =
      Real.exp (t * (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k),
          condDeviationFun P Z f i z) -
        (bennettPhi (t * b) / b ^ 2) *
          (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k),
            condStepVar P Z f i z)) := by
  let s : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k)
  let e : {i : Fin n // (i : ℕ) < k} ≃ s :=
    Equiv.subtypeEquivRight (fun i ↦ by simp [s])
  unfold depSupermartingaleExpOnPrefix
  congr 2
  · congr 1
    rw [Fintype.sum_equiv e _ (fun i : s ↦ condDeviationFun P Z f i.1 z) (fun i ↦ ?_)]
    · exact Finset.sum_coe_sort s (fun i ↦ condDeviationFun P Z f i z)
    · exact (condDeviationFun_eq_onPrefix P Z f i.1 z).symm
  · congr 1
    rw [Fintype.sum_equiv e _ (fun i : s ↦ condStepVar P Z f i.1 z) (fun i ↦ ?_)]
    · exact Finset.sum_coe_sort s (fun i ↦ condStepVar P Z f i z)
    · exact (condStepVar_eq_onPrefix P Z f i.1 z).symm

private lemma depSupermartingaleExpOnPrefix_measurable (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Fin n → Ω → 𝓏) {f : (Fin n → 𝓏) → ℝ} (hf : Measurable f) (t b : ℝ) (k : ℕ) :
    Measurable (depSupermartingaleExpOnPrefix P Z f t b k) := by
  unfold depSupermartingaleExpOnPrefix
  have h1 : Measurable (fun v : {j : Fin n // (j : ℕ) < k} → 𝓏 ↦
      ∑ i : {i : Fin n // (i : ℕ) < k},
        condDeviationFunOnPrefix P Z f i.1 (fun j ↦ v ⟨j.1, lt_trans j.2 i.2⟩)
          (v ⟨i.1, i.2⟩)) := by
    refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
    let φ : ({j : Fin n // (j : ℕ) < k} → 𝓏) → ({j : Fin n // (j : ℕ) < (i.1 : ℕ)} → 𝓏) × 𝓏 :=
      fun v ↦ (fun j ↦ v ⟨j.1, lt_trans j.2 i.2⟩, v ⟨i.1, i.2⟩)
    have hφ : Measurable φ :=
      (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply _).prodMk (measurable_pi_apply _)
    exact (measurable_condDeviationFunOnPrefix P Z hf i.1).comp hφ
  have h2 : Measurable (fun v : {j : Fin n // (j : ℕ) < k} → 𝓏 ↦
      ∑ i : {i : Fin n // (i : ℕ) < k},
        condStepVarOnPrefix P Z f i.1 (fun j ↦ v ⟨j.1, lt_trans j.2 i.2⟩)) := by
    refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
    exact (measurable_condStepVarOnPrefix P Z hf i.1).comp
      (measurable_pi_iff.mpr fun j : {j : Fin n // (j : ℕ) < (i.1 : ℕ)} ↦
        measurable_pi_apply (⟨j.1, lt_trans j.2 i.2⟩ : {j : Fin n // (j : ℕ) < k}))
  exact ((h1.const_mul t).sub (h2.const_mul (bennettPhi (t * b) / b ^ 2))).exp

private lemma depSupermartingaleExpOnPrefix_le {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Fin n → Ω → 𝓏} {f : (Fin n → 𝓏) → ℝ} {t b : ℝ}
    (hb : ∀ i z, condDeviationFun P Z f i z ≤ b) (hb_pos : 0 < b) (ht : 0 ≤ t)
    (k : ℕ) (v : {j : Fin n // (j : ℕ) < k} → 𝓏) :
    depSupermartingaleExpOnPrefix P Z f t b k v ≤ Real.exp (t * (n * b)) := by
  unfold depSupermartingaleExpOnPrefix
  refine Real.exp_le_exp.mpr ?_
  let z : Fin n → 𝓏 := fun j ↦ if hj : (j : ℕ) < k then v ⟨j, hj⟩ else Classical.arbitrary 𝓏
  have hsum_g : ∑ i : {i : Fin n // (i : ℕ) < k},
      condDeviationFunOnPrefix P Z f i.1 (fun j ↦ v ⟨j.1, lt_trans j.2 i.2⟩) (v ⟨i.1, i.2⟩) ≤
      n * b := by
    have hterm : ∀ i : {i : Fin n // (i : ℕ) < k},
        condDeviationFunOnPrefix P Z f i.1 (fun j ↦ v ⟨j.1, lt_trans j.2 i.2⟩) (v ⟨i.1, i.2⟩) ≤
          b := fun i ↦ by
      have hid : condDeviationFun P Z f i.1 z =
          condDeviationFunOnPrefix P Z f i.1 (fun j ↦ v ⟨j.1, lt_trans j.2 i.2⟩)
            (v ⟨i.1, i.2⟩) := by
        rw [condDeviationFun_eq_onPrefix]; congr 1
        · ext j; simp [prefixProj, z, lt_trans j.2 i.2]
        · simp [z, i.2]
      rw [← hid]; exact hb i.1 z
    calc ∑ i : {i : Fin n // (i : ℕ) < k},
          condDeviationFunOnPrefix P Z f i.1 (fun j ↦ v ⟨j.1, lt_trans j.2 i.2⟩) (v ⟨i.1, i.2⟩)
        ≤ ∑ _i : {i : Fin n // (i : ℕ) < k}, b := Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (Fintype.card {i : Fin n // (i : ℕ) < k} : ℝ) * b := by simp
      _ ≤ n * b := by
          refine mul_le_mul_of_nonneg_right ?_ hb_pos.le
          exact_mod_cast (Fintype.card_subtype_le (fun i : Fin n ↦ (i : ℕ) < k)).trans_eq
            (Fintype.card_fin n)
  have hsum_v_nn : 0 ≤ ∑ i : {i : Fin n // (i : ℕ) < k},
      condStepVarOnPrefix P Z f i.1 (fun j ↦ v ⟨j.1, lt_trans j.2 i.2⟩) :=
    Finset.sum_nonneg fun i _ ↦ variance_nonneg _ _
  have hv_nn : 0 ≤ (bennettPhi (t * b) / b ^ 2) * ∑ i : {i : Fin n // (i : ℕ) < k},
      condStepVarOnPrefix P Z f i.1 (fun j ↦ v ⟨j.1, lt_trans j.2 i.2⟩) :=
    mul_nonneg (div_nonneg (bennettPhi_nonneg _) (sq_nonneg _)) hsum_v_nn
  linarith [mul_le_mul_of_nonneg_left hsum_g ht]

private lemma integrable_depSupermartingaleExpOnPrefix {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Fin n → Ω → 𝓏} (hZ : ∀ j, Measurable (Z j))
    {f : (Fin n → 𝓏) → ℝ} (hf : Measurable f) {t b : ℝ}
    (hb : ∀ i z, condDeviationFun P Z f i z ≤ b) (hb_pos : 0 < b) (ht : 0 ≤ t) (k : ℕ) :
    Integrable (depSupermartingaleExpOnPrefix P Z f t b k)
      (P.map fun ω ↦ prefixProj k (fun j ↦ Z j ω)) := by
  have hXk : Measurable (fun ω ↦ prefixProj k (fun j ↦ Z j ω)) :=
    (measurable_prefixProj k).comp (Measurable.of_eval hZ)
  have : IsProbabilityMeasure (P.map fun ω ↦ prefixProj k (fun j ↦ Z j ω)) :=
    ⟨by rw [Measure.map_apply hXk MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  refine Integrable.of_bound
    (depSupermartingaleExpOnPrefix_measurable P Z hf t b k).aestronglyMeasurable
    (Real.exp (t * (n * b))) (Filter.Eventually.of_forall fun v ↦ ?_)
  have hnn : 0 ≤ depSupermartingaleExpOnPrefix P Z f t b k v := Real.exp_nonneg _
  rw [Real.norm_of_nonneg hnn]
  exact depSupermartingaleExpOnPrefix_le hb hb_pos ht k v

private lemma depSupermartingaleExpOnPrefix_succ_factor (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Fin n → Ω → 𝓏) (f : (Fin n → 𝓏) → ℝ) (t b : ℝ) {k : ℕ} (hk : k < n)
    (u : {j : Fin n // (j : ℕ) < k} → 𝓏) (x : 𝓏) :
    depSupermartingaleExpOnPrefix P Z f t b (k + 1) (extendPrefix ⟨k, hk⟩ u x) =
      (depSupermartingaleExpOnPrefix P Z f t b k u *
        Real.exp (-(bennettPhi (t * b) / b ^ 2) *
          condStepVarOnPrefix P Z f ⟨k, hk⟩ u)) *
      Real.exp (t * condDeviationFunOnPrefix P Z f ⟨k, hk⟩ u x) := by
  let k₀ : Fin n := ⟨k, hk⟩
  let w : {j : Fin n // (j : ℕ) < k + 1} → 𝓏 := extendPrefix k₀ u x
  have hsplit : ∀ (φ : {i : Fin n // (i : ℕ) < k + 1} → ℝ),
      ∑ i : {i : Fin n // (i : ℕ) < k + 1}, φ i =
        (∑ i : {i : Fin n // (i : ℕ) < k}, φ ⟨i.1, Nat.lt_succ_of_lt i.2⟩) +
          φ ⟨k₀, Nat.lt_succ_self k⟩ := by
    intro φ
    let e : {i : Fin n // (i : ℕ) < k + 1} ≃ Option {i : Fin n // (i : ℕ) < k} :=
      { toFun := fun i ↦ if h : (i.1 : ℕ) < k then some ⟨i.1, h⟩ else none
        invFun := fun o ↦ match o with
          | some i => ⟨i.1, Nat.lt_succ_of_lt i.2⟩
          | none => ⟨k₀, Nat.lt_succ_self k⟩
        left_inv := fun i ↦ by
          dsimp only; split_ifs with h
          · rfl
          · exact Subtype.ext (Fin.ext (by have := i.2; dsimp only [k₀]; omega))
        right_inv := fun o ↦ by
          cases o with
          | none => simp [k₀]
          | some i => simp [i.2] }
    refine (Fintype.sum_equiv e _ (fun o ↦ match o with
      | some i => φ ⟨i.1, Nat.lt_succ_of_lt i.2⟩
      | none => φ ⟨k₀, Nat.lt_succ_self k⟩) (fun i ↦ ?_)).trans ?_
    · change φ i = match (if h : (i.1 : ℕ) < k then
          (some ⟨i.1, h⟩ : Option {i : Fin n // (i : ℕ) < k}) else none) with
        | some i => φ ⟨i.1, Nat.lt_succ_of_lt i.2⟩
        | none => φ ⟨k₀, Nat.lt_succ_self k⟩
      split_ifs with h
      · rfl
      · congr 1; exact Subtype.ext (Fin.ext (by have := i.2; dsimp only [k₀]; omega))
    · rw [Fintype.sum_option, add_comm]
  have hsum_g : ∑ i : {i : Fin n // (i : ℕ) < k + 1},
      condDeviationFunOnPrefix P Z f i.1 (fun j ↦ w ⟨j.1, lt_trans j.2 i.2⟩) (w ⟨i.1, i.2⟩) =
      (∑ i : {i : Fin n // (i : ℕ) < k},
        condDeviationFunOnPrefix P Z f i.1 (fun j ↦ u ⟨j.1, lt_trans j.2 i.2⟩) (u ⟨i.1, i.2⟩)) +
      condDeviationFunOnPrefix P Z f k₀ u x := by
    rw [hsplit]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hw1 : (fun j : {j : Fin n // (j : ℕ) < (i.1 : ℕ)} ↦
            w ⟨j.1, lt_trans j.2 (Nat.lt_succ_of_lt i.2)⟩) =
          fun j ↦ u ⟨j.1, lt_trans j.2 i.2⟩ := by
        ext j; simp [w, extendPrefix, k₀, lt_trans j.2 i.2]
      have hw2 : w ⟨i.1, Nat.lt_succ_of_lt i.2⟩ = u ⟨i.1, i.2⟩ := by
        simp [w, extendPrefix, k₀, i.2]
      rw [hw1, hw2]
    · congr 1
      · ext j; simp [w, extendPrefix, show (j.1 : ℕ) < (k₀ : ℕ) from j.2]
      · simp [w, extendPrefix, k₀]
  have hsum_v : ∑ i : {i : Fin n // (i : ℕ) < k + 1},
      condStepVarOnPrefix P Z f i.1 (fun j ↦ w ⟨j.1, lt_trans j.2 i.2⟩) =
      (∑ i : {i : Fin n // (i : ℕ) < k},
        condStepVarOnPrefix P Z f i.1 (fun j ↦ u ⟨j.1, lt_trans j.2 i.2⟩)) +
      condStepVarOnPrefix P Z f k₀ u := by
    rw [hsplit]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1; ext j; simp [w, extendPrefix, k₀, lt_trans j.2 i.2]
    · congr 1; ext j; simp [w, extendPrefix, show (j.1 : ℕ) < (k₀ : ℕ) from j.2]
  unfold depSupermartingaleExpOnPrefix
  change Real.exp (t * (∑ i : {i : Fin n // (i : ℕ) < k + 1},
      condDeviationFunOnPrefix P Z f i.1 (fun j ↦ w ⟨j.1, lt_trans j.2 i.2⟩) (w ⟨i.1, i.2⟩)) -
    (bennettPhi (t * b) / b ^ 2) * (∑ i : {i : Fin n // (i : ℕ) < k + 1},
      condStepVarOnPrefix P Z f i.1 (fun j ↦ w ⟨j.1, lt_trans j.2 i.2⟩))) = _
  rw [hsum_g, hsum_v, ← Real.exp_add, ← Real.exp_add]
  congr 1; ring

private lemma integral_depSupermartingaleExpOnPrefix_le_one {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Fin n → Ω → 𝓏} (hZ : ∀ j, Measurable (Z j))
    {f : (Fin n → 𝓏) → ℝ} (hf : Measurable f)
    (hf_L2 : MemLp (fun ω ↦ f (fun j ↦ Z j ω)) 2 P)
    {t b : ℝ} (hb : ∀ i z, condDeviationFun P Z f i z ≤ b)
    (hb_pos : 0 < b) (ht : 0 ≤ t) :
    ∀ k ≤ n, ∫ v, depSupermartingaleExpOnPrefix P Z f t b k v
      ∂(P.map fun ω ↦ prefixProj k (fun j ↦ Z j ω)) ≤ 1 := by
  intro k hk
  induction k with
  | zero =>
    have h0 : depSupermartingaleExpOnPrefix P Z f t b 0 = fun _ ↦ 1 := by
      ext v
      unfold depSupermartingaleExpOnPrefix
      have hemp : IsEmpty {i : Fin n // (i : ℕ) < 0} := ⟨fun i ↦ Nat.not_lt_zero _ i.2⟩
      simp
    rw [h0, integral_const]
    have hX0 : Measurable (fun ω ↦ prefixProj 0 (fun j ↦ Z j ω)) :=
      (measurable_prefixProj 0).comp (Measurable.of_eval hZ)
    have : IsProbabilityMeasure (P.map fun ω ↦ prefixProj 0 (fun j ↦ Z j ω)) :=
      ⟨by rw [Measure.map_apply hX0 MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    simp
  | succ k ih =>
    have hk_lt : k < n := hk
    let k₀ : Fin n := ⟨k, hk_lt⟩
    let Xk : Ω → {j : Fin n // (j : ℕ) < k} → 𝓏 := fun ω ↦ prefixProj k (fun j ↦ Z j ω)
    let Xk1 : Ω → {j : Fin n // (j : ℕ) < k + 1} → 𝓏 :=
      fun ω ↦ prefixProj (k + 1) (fun j ↦ Z j ω)
    have hXk : Measurable Xk := (measurable_prefixProj k).comp (Measurable.of_eval hZ)
    have hXk1 : Measurable Xk1 := (measurable_prefixProj (k + 1)).comp (Measurable.of_eval hZ)
    have hZk : Measurable (Z k₀) := hZ k₀
    have hext_eq : (fun ω ↦ extendPrefix k₀ (Xk ω) (Z k₀ ω)) = Xk1 :=
      funext fun ω ↦ extendPrefix_prefixProj_self k₀ (fun j ↦ Z j ω)
    let ν := condDistrib (Z k₀) Xk P
    have hmap_compProd : P.map (fun ω ↦ (Xk ω, Z k₀ ω)) = (P.map Xk) ⊗ₘ ν :=
      (compProd_map_condDistrib hXk.aemeasurable hZk.aemeasurable).symm
    have hM1_meas := depSupermartingaleExpOnPrefix_measurable P Z hf t b (k + 1)
    have hM1_int := integrable_depSupermartingaleExpOnPrefix hZ hf hb hb_pos ht (k + 1)
    have hM0_int := integrable_depSupermartingaleExpOnPrefix hZ hf hb hb_pos ht k
    have hM1_pair_int : Integrable (fun p : ({j : Fin n // (j : ℕ) < k} → 𝓏) × 𝓏 ↦
        depSupermartingaleExpOnPrefix P Z f t b (k + 1) (extendPrefix k₀ p.1 p.2))
        ((P.map Xk) ⊗ₘ ν) := by
      rw [← hmap_compProd]
      refine (integrable_map_measure
        (hM1_meas.comp (measurable_extendPrefix k₀)).aestronglyMeasurable
        (hXk.prodMk hZk).aemeasurable).mpr ?_
      have h_eq : (fun ω ↦ depSupermartingaleExpOnPrefix P Z f t b (k + 1)
            (extendPrefix k₀ (Xk ω) (Z k₀ ω))) =
          fun ω ↦ depSupermartingaleExpOnPrefix P Z f t b (k + 1) (Xk1 ω) :=
        funext fun ω ↦ congrArg _ (congrFun hext_eq ω)
      change Integrable (fun ω ↦ depSupermartingaleExpOnPrefix P Z f t b (k + 1)
        (extendPrefix k₀ (Xk ω) (Z k₀ ω))) P
      rw [h_eq]
      exact (integrable_map_measure hM1_meas.aestronglyMeasurable hXk1.aemeasurable).mp hM1_int
    have hlhs : ∫ v, depSupermartingaleExpOnPrefix P Z f t b (k + 1) v ∂(P.map Xk1) =
        ∫ u, ∫ x, depSupermartingaleExpOnPrefix P Z f t b (k + 1) (extendPrefix k₀ u x) ∂(ν u)
          ∂(P.map Xk) := by
      have h1 : ∫ v, depSupermartingaleExpOnPrefix P Z f t b (k + 1) v ∂(P.map Xk1) =
          ∫ ω, depSupermartingaleExpOnPrefix P Z f t b (k + 1) (Xk1 ω) ∂P :=
        integral_map hXk1.aemeasurable hM1_meas.aestronglyMeasurable
      have h2 : ∫ p : ({j : Fin n // (j : ℕ) < k} → 𝓏) × 𝓏,
            depSupermartingaleExpOnPrefix P Z f t b (k + 1) (extendPrefix k₀ p.1 p.2)
            ∂(P.map fun ω ↦ (Xk ω, Z k₀ ω)) =
          ∫ ω, depSupermartingaleExpOnPrefix P Z f t b (k + 1) (Xk1 ω) ∂P := by
        change ∫ p, (depSupermartingaleExpOnPrefix P Z f t b (k + 1) ∘
            fun p ↦ extendPrefix k₀ p.1 p.2) p ∂(P.map fun ω ↦ (Xk ω, Z k₀ ω)) = _
        rw [integral_map (hXk.prodMk hZk).aemeasurable
          (hM1_meas.comp (measurable_extendPrefix k₀)).aestronglyMeasurable]
        change ∫ ω, depSupermartingaleExpOnPrefix P Z f t b (k + 1)
          (extendPrefix k₀ (Xk ω) (Z k₀ ω)) ∂P = _
        simp_rw [fun ω ↦ congrFun hext_eq ω]
      rw [h1, ← h2, hmap_compProd, Measure.integral_compProd hM1_pair_int]
    have hae_props := condDeviationFunOnPrefix_ae_memLp_and_mean_zero hZ hf hf_L2 k₀
    have hstep_ae : ∀ᵐ u ∂(P.map Xk),
        ∫ x, depSupermartingaleExpOnPrefix P Z f t b (k + 1) (extendPrefix k₀ u x) ∂(ν u) ≤
          depSupermartingaleExpOnPrefix P Z f t b k u := by
      filter_upwards [hae_props] with u ⟨hu_L2, hu_mean⟩
      have hfact : ∀ x : 𝓏,
          depSupermartingaleExpOnPrefix P Z f t b (k + 1) (extendPrefix k₀ u x) =
            (depSupermartingaleExpOnPrefix P Z f t b k u *
              Real.exp (-(bennettPhi (t * b) / b ^ 2) * condStepVarOnPrefix P Z f k₀ u)) *
            Real.exp (t * condDeviationFunOnPrefix P Z f k₀ u x) :=
        depSupermartingaleExpOnPrefix_succ_factor P Z f t b hk_lt u
      simp_rw [hfact]; rw [integral_const_mul]
      have hbd_ae : ∀ᵐ x ∂(ν u), condDeviationFunOnPrefix P Z f k₀ u x ≤ b :=
        Filter.Eventually.of_forall fun x ↦ by
          let z : Fin n → 𝓏 := fun j ↦ if hj : (j : ℕ) < k then u ⟨j, hj⟩ else x
          have hzx : condDeviationFun P Z f k₀ (Function.update z k₀ x) =
              condDeviationFunOnPrefix P Z f k₀ u x := by
            rw [condDeviationFun_update_eq]
            congr 1; ext j
            have hj : (j.1 : ℕ) < k := j.2
            simp [prefixProj, z, hj]
          rw [← hzx]; exact hb k₀ _
      have hmgf := mgf_le_exp_bennettPhi_of_ae_le hu_L2 hu_mean hbd_ae hb_pos ht
      have hvar_eq : ∫ x, condDeviationFunOnPrefix P Z f k₀ u x ^ 2 ∂(ν u) =
          condStepVarOnPrefix P Z f k₀ u :=
        (variance_of_integral_eq_zero hu_L2.aestronglyMeasurable.aemeasurable hu_mean).symm
      rw [hvar_eq] at hmgf
      change (depSupermartingaleExpOnPrefix P Z f t b k u *
          Real.exp (-(bennettPhi (t * b) / b ^ 2) * condStepVarOnPrefix P Z f k₀ u)) *
        mgf (fun x ↦ condDeviationFunOnPrefix P Z f k₀ u x) (ν u) t ≤
        depSupermartingaleExpOnPrefix P Z f t b k u
      calc _ ≤ (depSupermartingaleExpOnPrefix P Z f t b k u *
              Real.exp (-(bennettPhi (t * b) / b ^ 2) * condStepVarOnPrefix P Z f k₀ u)) *
            Real.exp ((bennettPhi (t * b) / b ^ 2) * condStepVarOnPrefix P Z f k₀ u) :=
            mul_le_mul_of_nonneg_left hmgf (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
        _ = depSupermartingaleExpOnPrefix P Z f t b k u := by rw [mul_assoc, ← Real.exp_add]; simp
    rw [hlhs]
    exact (integral_mono_ae hM1_pair_int.integral_compProd hM0_int hstep_ae).trans (ih hk_lt.le)

private lemma mgf_sum_condDeviationFun_le_exp_bennettPhi {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Fin n → Ω → 𝓏} (hZ : ∀ j, Measurable (Z j))
    {f : (Fin n → 𝓏) → ℝ} (hf : Measurable f)
    (hf_L2 : MemLp (fun ω ↦ f (fun j ↦ Z j ω)) 2 P)
    {b v t : ℝ} (hb : ∀ i z, condDeviationFun P Z f i z ≤ b)
    (hv : ∀ z, ∑ i : Fin n, condStepVar P Z f i z ≤ v)
    (hb_pos : 0 < b) (ht : 0 ≤ t) :
    mgf (fun ω ↦ f (fun j ↦ Z j ω) - ∫ ω', f (fun j ↦ Z j ω') ∂P) P t ≤
      Real.exp ((bennettPhi (t * b) / b ^ 2) * v) := by
  let Xn : Ω → {j : Fin n // (j : ℕ) < n} → 𝓏 := fun ω ↦ prefixProj n (fun j ↦ Z j ω)
  have hXn : Measurable Xn := (measurable_prefixProj n).comp (Measurable.of_eval hZ)
  have hMn_int := integrable_depSupermartingaleExpOnPrefix hZ hf hb hb_pos ht n
  have hMn_le := integral_depSupermartingaleExpOnPrefix_le_one hZ hf hf_L2 hb hb_pos ht n le_rfl
  let E_f : ℝ := ∫ ω', f (fun j ↦ Z j ω') ∂P
  have hY_meas : Measurable (fun ω ↦ Real.exp (t * (f (fun j ↦ Z j ω) - E_f))) :=
    (((hf.comp (Measurable.of_eval hZ)).sub measurable_const).const_mul t).exp
  have hY_le : ∀ ω, Real.exp (t * (f (fun j ↦ Z j ω) - E_f)) ≤ Real.exp (t * (n * b)) := fun ω ↦ by
    refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ ht)
    rw [← sum_condDeviationFun_eq_sub_integral P Z f (fun j ↦ Z j ω)]
    exact (Finset.sum_le_sum fun i _ ↦ hb i _).trans_eq (by simp)
  have hY_int : Integrable (fun ω ↦ Real.exp (t * (f (fun j ↦ Z j ω) - E_f))) P :=
    Integrable.of_bound hY_meas.aestronglyMeasurable (Real.exp (t * (n * b)))
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _)]; exact hY_le ω)
  have hMn_pull_int : Integrable (fun ω ↦ depSupermartingaleExpOnPrefix P Z f t b n (Xn ω)) P :=
    (integrable_map_measure
      (depSupermartingaleExpOnPrefix_measurable P Z hf t b n).aestronglyMeasurable
      hXn.aemeasurable).mp hMn_int
  have hMn_pull_le : ∫ ω, depSupermartingaleExpOnPrefix P Z f t b n (Xn ω) ∂P ≤ 1 := by
    rw [← integral_map hXn.aemeasurable
      (depSupermartingaleExpOnPrefix_measurable P Z hf t b n).aestronglyMeasurable]
    exact hMn_le
  have hpt : ∀ ω, Real.exp (t * (f (fun j ↦ Z j ω) - E_f)) *
      Real.exp (-(bennettPhi (t * b) / b ^ 2) * v) ≤
      depSupermartingaleExpOnPrefix P Z f t b n (Xn ω) := fun ω ↦ by
    dsimp only [Xn]
    rw [depSupermartingaleExpOnPrefix_eval]
    have hfilter : Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < n) = Finset.univ := by
      ext i; simp
    rw [hfilter, sum_condDeviationFun_eq_sub_integral P Z f (fun j ↦ Z j ω), ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    linarith [mul_le_mul_of_nonneg_left (hv (fun j ↦ Z j ω))
      (div_nonneg (bennettPhi_nonneg (t * b)) (sq_nonneg b))]
  have hbound : (∫ ω, Real.exp (t * (f (fun j ↦ Z j ω) - E_f)) ∂P) *
      Real.exp (-(bennettPhi (t * b) / b ^ 2) * v) ≤ 1 := by
    rw [← integral_mul_const]
    exact (integral_mono (hY_int.mul_const _) hMn_pull_int hpt).trans hMn_pull_le
  change ∫ ω, Real.exp (t * (f (fun j ↦ Z j ω) - E_f)) ∂P ≤
    Real.exp ((bennettPhi (t * b) / b ^ 2) * v)
  calc ∫ ω, Real.exp (t * (f (fun j ↦ Z j ω) - E_f)) ∂P
      = ((∫ ω, Real.exp (t * (f (fun j ↦ Z j ω) - E_f)) ∂P) *
          Real.exp (-(bennettPhi (t * b) / b ^ 2) * v)) *
        Real.exp ((bennettPhi (t * b) / b ^ 2) * v) := by rw [mul_assoc, ← Real.exp_add]; simp
    _ ≤ 1 * Real.exp ((bennettPhi (t * b) / b ^ 2) * v) :=
        mul_le_mul_of_nonneg_right hbound (Real.exp_nonneg _)
    _ = Real.exp ((bennettPhi (t * b) / b ^ 2) * v) := one_mul _

private lemma ae_sub_integral_eq_zero_of_condStepVar_eq_zero
    {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Fin n → Ω → 𝓏} (hZ : ∀ j, Measurable (Z j))
    {f : (Fin n → 𝓏) → ℝ} (hf : Measurable f)
    (hf_L2 : MemLp (fun ω ↦ f (fun j ↦ Z j ω)) 2 P)
    (hv0 : ∀ (i : Fin n) (z : Fin n → 𝓏), condStepVar P Z f i z = 0) :
    ∀ᵐ ω ∂P, f (fun j ↦ Z j ω) - ∫ ω', f (fun j ↦ Z j ω') ∂P = 0 := by
  have hgi_zero : ∀ i : Fin n, ∀ᵐ ω ∂P, condDeviationFun P Z f i (fun j ↦ Z j ω) = 0 := by
    intro i
    let Xi : Ω → {j : Fin n // (j : ℕ) < (i : ℕ)} → 𝓏 :=
      fun ω ↦ prefixProj (i : ℕ) (fun j ↦ Z j ω)
    have hXi : Measurable Xi := (measurable_prefixProj (i : ℕ)).comp (Measurable.of_eval hZ)
    have hZi : Measurable (Z i) := hZ i
    let ν := condDistrib (Z i) Xi P
    let G : ({j : Fin n // (j : ℕ) < (i : ℕ)} → 𝓏) × 𝓏 → ℝ :=
      fun p ↦ condDeviationFunOnPrefix P Z f i p.1 p.2
    have hG_meas : Measurable G := measurable_condDeviationFunOnPrefix P Z hf i
    have hae_props := condDeviationFunOnPrefix_ae_memLp_and_mean_zero hZ hf hf_L2 i
    have hae_compProd : ∀ᵐ p ∂((P.map Xi) ⊗ₘ ν), G p = 0 := by
      rw [Measure.ae_compProd_iff (measurableSet_eq_fun hG_meas measurable_const)]
      filter_upwards [hae_props] with u ⟨hu_L2, hu_mean⟩
      have hvar0 : variance (fun x ↦ G (u, x)) (ν u) = 0 := by
        let z : Fin n → 𝓏 :=
          fun j ↦ if hj : (j : ℕ) < (i : ℕ) then u ⟨j, hj⟩ else Classical.arbitrary 𝓏
        have hz_eq : prefixProj (i : ℕ) z = u := by
          ext j; rw [prefixProj_apply]; dsimp only [z]
          split_ifs with h
          · rfl
          · exact absurd j.2 h
        have hstep := hv0 i z
        rwa [condStepVar_eq_onPrefix, hz_eq] at hstep
      have hae_sub := ae_eq_integral_of_variance_eq_zero hu_L2 hvar0
      filter_upwards [hae_sub] with x hx
      simpa only [hu_mean] using hx
    have hmap_compProd : P.map (fun ω ↦ (Xi ω, Z i ω)) = (P.map Xi) ⊗ₘ ν :=
      (compProd_map_condDistrib hXi.aemeasurable hZi.aemeasurable).symm
    rw [← hmap_compProd] at hae_compProd
    have hae_P := ae_of_ae_map (hXi.prodMk hZi).aemeasurable hae_compProd
    filter_upwards [hae_P] with ω hω
    have hG_eq : G (Xi ω, Z i ω) = condDeviationFun P Z f i (fun j ↦ Z j ω) :=
      (condDeviationFun_eq_onPrefix P Z f i (fun j ↦ Z j ω)).symm
    exact hG_eq.symm.trans hω
  filter_upwards [Filter.eventually_all.mpr hgi_zero] with ω hω
  rw [← sum_condDeviationFun_eq_sub_integral P Z f (fun j ↦ Z j ω)]
  simp [hω]

private lemma ae_sub_integral_eq_zero_of_condDeviationFun_le_zero {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Fin n → Ω → 𝓏} (hZ : ∀ j, Measurable (Z j))
    {f : (Fin n → 𝓏) → ℝ} (hf : Measurable f)
    (hf_L2 : MemLp (fun ω ↦ f (fun j ↦ Z j ω)) 2 P)
    (hb0 : ∀ (i : Fin n) (z : Fin n → 𝓏), condDeviationFun P Z f i z ≤ 0) :
    ∀ᵐ ω ∂P, f (fun j ↦ Z j ω) - ∫ ω', f (fun j ↦ Z j ω') ∂P = 0 := by
  have hgi_zero : ∀ i : Fin n, ∀ᵐ ω ∂P, condDeviationFun P Z f i (fun j ↦ Z j ω) = 0 := by
    intro i
    let Xi : Ω → {j : Fin n // (j : ℕ) < (i : ℕ)} → 𝓏 :=
      fun ω ↦ prefixProj (i : ℕ) (fun j ↦ Z j ω)
    have hXi : Measurable Xi := (measurable_prefixProj (i : ℕ)).comp (Measurable.of_eval hZ)
    have hZi : Measurable (Z i) := hZ i
    let ν := condDistrib (Z i) Xi P
    let G : ({j : Fin n // (j : ℕ) < (i : ℕ)} → 𝓏) × 𝓏 → ℝ :=
      fun p ↦ condDeviationFunOnPrefix P Z f i p.1 p.2
    have hG_meas : Measurable G := measurable_condDeviationFunOnPrefix P Z hf i
    have hae_props := condDeviationFunOnPrefix_ae_memLp_and_mean_zero hZ hf hf_L2 i
    have hae_compProd : ∀ᵐ p ∂((P.map Xi) ⊗ₘ ν), G p = 0 := by
      rw [Measure.ae_compProd_iff (measurableSet_eq_fun hG_meas measurable_const)]
      filter_upwards [hae_props] with u ⟨hu_L2, hu_mean⟩
      have hle0 : ∀ x, G (u, x) ≤ 0 := fun x ↦ by
        let z : Fin n → 𝓏 := fun j ↦ if hj : (j : ℕ) < (i : ℕ) then u ⟨j, hj⟩ else x
        have hzx : condDeviationFun P Z f i (Function.update z i x) = G (u, x) := by
          rw [condDeviationFun_update_eq]; congr 1; ext j
          rw [prefixProj_apply]; dsimp only [z]
          split_ifs with h
          · rfl
          · exact absurd j.2 h
        rw [← hzx]; exact hb0 i _
      have hneg_zero : (fun x ↦ -G (u, x)) =ᵐ[ν u] 0 := by
        refine (integral_eq_zero_iff_of_nonneg_ae
          (Filter.Eventually.of_forall fun x ↦ neg_nonneg.mpr (hle0 x))
          (hu_L2.integrable one_le_two).neg).mp ?_
        rw [integral_neg]; exact neg_eq_zero.mpr hu_mean
      filter_upwards [hneg_zero] with x hx
      exact neg_eq_zero.mp hx
    have hmap_compProd : P.map (fun ω ↦ (Xi ω, Z i ω)) = (P.map Xi) ⊗ₘ ν :=
      (compProd_map_condDistrib hXi.aemeasurable hZi.aemeasurable).symm
    rw [← hmap_compProd] at hae_compProd
    have hae_P := ae_of_ae_map (hXi.prodMk hZi).aemeasurable hae_compProd
    filter_upwards [hae_P] with ω hω
    have hG_eq : G (Xi ω, Z i ω) = condDeviationFun P Z f i (fun j ↦ Z j ω) :=
      (condDeviationFun_eq_onPrefix P Z f i (fun j ↦ Z j ω)).symm
    exact hG_eq.symm.trans hω
  filter_upwards [Filter.eventually_all.mpr hgi_zero] with ω hω
  rw [← sum_condDeviationFun_eq_sub_integral P Z f (fun j ↦ Z j ω)]
  simp [hω]

private lemma integrable_exp_mul_of_le_gen {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ}
    (t C : ℝ) (ht : 0 ≤ t) (hY_meas : AEMeasurable Y P) (hY_le : ∀ᵐ ω ∂P, Y ω ≤ C) :
    Integrable (fun ω ↦ Real.exp (t * Y ω)) P := by
  have hm : AEStronglyMeasurable (fun ω ↦ Real.exp (t * Y ω)) P :=
    ((measurable_id.const_mul t).exp.comp_aemeasurable hY_meas).aestronglyMeasurable
  refine Integrable.of_bound hm (Real.exp (t * C)) ?_
  filter_upwards [hY_le] with ω hω
  rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω ht)

/-- **One-sided dependent martingale-difference Bernstein inequality (upper-bound parameter form)**:
for arbitrary (possibly dependent) measurable `Z : Fin n → Ω → 𝓏` taking values in a nonempty
`StandardBorelSpace 𝓏`, if `condDeviationFun P Z f i z ≤ b` (`0 ≤ b`),
`∑ i, condStepVar P Z f i z ≤ v` (`0 ≤ v`), `0 ≤ ε`, and `0 < v + b * ε / 3`, then
`P.real {ω | ε ≤ f (fun j ↦ Z j ω) - ∫ ω', f (fun j ↦ Z j ω') ∂P} ≤
  exp (-ε ^ 2 / (2 * (v + b * ε / 3)))`. -/
theorem measureReal_sub_integral_ge_le_exp_bernstein_dependent {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Fin n → Ω → 𝓏} (hZ : ∀ j, Measurable (Z j))
    {f : (Fin n → 𝓏) → ℝ} (hf : Measurable f)
    (hf_L2 : MemLp (fun ω ↦ f (fun j ↦ Z j ω)) 2 P)
    {b v ε : ℝ} (hb : ∀ i z, condDeviationFun P Z f i z ≤ b)
    (hv : ∀ z, ∑ i : Fin n, condStepVar P Z f i z ≤ v)
    (hb_nn : 0 ≤ b) (hv_nn : 0 ≤ v) (hε : 0 ≤ ε) (hden : 0 < v + b * ε / 3) :
    P.real {ω | ε ≤ f (fun j ↦ Z j ω) - ∫ ω', f (fun j ↦ Z j ω') ∂P} ≤
      Real.exp (-ε ^ 2 / (2 * (v + b * ε / 3))) := by
  rcases hε.eq_or_lt with rfl | hε_pos
  · simp [measureReal_le_one]
  rcases hv_nn.eq_or_lt with rfl | hv_pos
  · have hv0 : ∀ (i : Fin n) (z : Fin n → 𝓏), condStepVar P Z f i z = 0 := fun i z ↦
      le_antisymm ((Finset.single_le_sum (fun j _ ↦ condStepVar_nonneg P Z f j z)
        (Finset.mem_univ i)).trans (hv z)) (condStepVar_nonneg P Z f i z)
    have hae := ae_sub_integral_eq_zero_of_condStepVar_eq_zero hZ hf hf_L2 hv0
    have hp0 : P.real {ω | ε ≤ f (fun j ↦ Z j ω) - ∫ ω', f (fun j ↦ Z j ω') ∂P} = 0 := by
      rw [measureReal_eq_zero_iff]
      refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hae)
      simp only [Set.mem_ofPred_eq] at hω ⊢; linarith
    rw [hp0]; exact Real.exp_nonneg _
  rcases hb_nn.eq_or_lt with rfl | hb_pos
  · have hae := ae_sub_integral_eq_zero_of_condDeviationFun_le_zero hZ hf hf_L2 hb
    have hp0 : P.real {ω | ε ≤ f (fun j ↦ Z j ω) - ∫ ω', f (fun j ↦ Z j ω') ∂P} = 0 := by
      rw [measureReal_eq_zero_iff]
      refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hae)
      simp only [Set.mem_ofPred_eq] at hω ⊢; linarith
    rw [hp0]; exact Real.exp_nonneg _
  · let u : ℝ := b * ε / v
    have hu : 0 ≤ u := by positivity
    let t : ℝ := Real.log (1 + u) / b
    have ht : 0 ≤ t := div_nonneg (Real.log_nonneg (by linarith)) hb_pos.le
    let Y : Ω → ℝ := fun ω ↦ f (fun j ↦ Z j ω) - ∫ ω', f (fun j ↦ Z j ω') ∂P
    have hY_meas : AEMeasurable Y P :=
      ((hf.comp (Measurable.of_eval hZ)).sub_const _).aemeasurable
    have hY_le : ∀ᵐ ω ∂P, Y ω ≤ n * b := Filter.Eventually.of_forall fun ω ↦ by
      dsimp only [Y]
      rw [← sum_condDeviationFun_eq_sub_integral P Z f (fun j ↦ Z j ω)]
      exact (Finset.sum_le_sum fun i _ ↦ hb i _).trans_eq (by simp)
    have hbennett : P.real {ω | ε ≤ Y ω} ≤ Real.exp (-(v / b ^ 2) * bennettRate u) := calc
      P.real {ω | ε ≤ Y ω}
        ≤ Real.exp (-t * ε) * mgf Y P t :=
          measure_ge_le_exp_mul_mgf ε ht (integrable_exp_mul_of_le_gen t (n * b) ht hY_meas hY_le)
      _ ≤ Real.exp (-t * ε) * Real.exp ((bennettPhi (t * b) / b ^ 2) * v) :=
          mul_le_mul_of_nonneg_left
            (mgf_sum_condDeviationFun_le_exp_bennettPhi hZ hf hf_L2 hb hv hb_pos ht)
            (Real.exp_nonneg _)
      _ = Real.exp (-(v / b ^ 2) * bennettRate u) := by
          rw [← Real.exp_add]; congr 1
          have htb : t * b = Real.log (1 + u) := div_mul_cancel₀ _ hb_pos.ne'
          have hte : t * ε = (v / b ^ 2) * (Real.log (1 + u) * u) := by
            dsimp only [t, u]; field_simp [hb_pos.ne', hv_pos.ne']
          rw [htb, neg_mul, hte, ← mul_sub_bennettPhi_log_one_add (u := u) (by linarith)]; ring
    exact hbennett.trans (exp_neg_bennettRate_le_exp_neg_bernstein hb_pos hv_pos hε_pos.le)

/-- `condMaxDeviation` is nonnegative whenever it is bounded above. -/
theorem condMaxDeviation_nonneg {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Fin n → Ω → 𝓏} (hZ : ∀ j, Measurable (Z j))
    {f : (Fin n → 𝓏) → ℝ} (hf : Measurable f)
    (hf_L2 : MemLp (fun ω ↦ f (fun j ↦ Z j ω)) 2 P)
    (hb : BddAbove (Set.range fun p : Fin n × (Fin n → 𝓏) ↦ condDeviationFun P Z f p.1 p.2)) :
    0 ≤ condMaxDeviation P Z f := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hempty : (Set.range fun p : Fin 0 × (Fin 0 → 𝓏) ↦
        condDeviationFun P Z f p.1 p.2) = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ ⟨⟨i, _⟩, _⟩ ↦ i.elim0
    simp [condMaxDeviation_def, hempty]
  · let i₀ : Fin n := ⟨0, hn⟩
    have hae := condDeviationFunOnPrefix_ae_memLp_and_mean_zero hZ hf hf_L2 i₀
    let X₀ : Ω → {j : Fin n // (j : ℕ) < (i₀ : ℕ)} → 𝓏 :=
      fun ω ↦ prefixProj (i₀ : ℕ) (fun j ↦ Z j ω)
    have hX₀ : Measurable X₀ := (measurable_prefixProj (i₀ : ℕ)).comp (Measurable.of_eval hZ)
    have : IsProbabilityMeasure (P.map X₀) :=
      ⟨by rw [Measure.map_apply hX₀ MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    obtain ⟨u, hu_L2, hu_mean⟩ := hae.exists
    let z₀ : Fin n → 𝓏 :=
      fun j ↦ if hj : (j : ℕ) < (i₀ : ℕ) then u ⟨j, hj⟩ else Classical.arbitrary 𝓏
    have hle : ∀ x : 𝓏, condDeviationFunOnPrefix P Z f i₀ u x ≤ condMaxDeviation P Z f := fun x ↦ by
      have hzx : condDeviationFun P Z f i₀ (Function.update z₀ i₀ x) =
          condDeviationFunOnPrefix P Z f i₀ u x := by
        rw [condDeviationFun_update_eq]; congr 1; ext j
        rw [prefixProj_apply]; dsimp only [z₀]
        split_ifs with h
        · rfl
        · exact absurd j.2 h
      rw [← hzx]; exact condDeviationFun_le_condMaxDeviation hb i₀ _
    have hint : Integrable (fun x ↦ condDeviationFunOnPrefix P Z f i₀ u x)
        (condDistrib (Z i₀) X₀ P u) := hu_L2.integrable one_le_two
    have hmono := integral_mono hint (integrable_const (condMaxDeviation P Z f)) hle
    rw [integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one, one_mul]
      at hmono
    linarith

/-- **Lemma `l:Bern` (`ecc.tex:1181-1199`, McDiarmid 1998, Theorem 3.8)**: for general (possibly
dependent) measurable random variables `Z : Fin n → Ω → 𝓏` taking values in a nonempty
`StandardBorelSpace 𝓏`, with `b = condMaxDeviation P Z f` and `v̂ = condSupSumCondVar P Z f`
bounded above, `MemLp (fun ω ↦ f (fun j ↦ Z j ω)) 2 P`, `0 ≤ ε`, and `0 < v̂ + b * ε / 3`,
`P.real {ω | ε ≤ f (fun j ↦ Z j ω) - ∫ ω', f (fun j ↦ Z j ω') ∂P} ≤
  exp (-ε ^ 2 / (2 * (v̂ + b * ε / 3)))`. -/
theorem lemma_bern {P : Measure Ω} [IsProbabilityMeasure P] {Z : Fin n → Ω → 𝓏}
    (hZ : ∀ j, Measurable (Z j)) {f : (Fin n → 𝓏) → ℝ} (hf : Measurable f)
    (hf_L2 : MemLp (fun ω ↦ f (fun j ↦ Z j ω)) 2 P)
    (hb_bdd : BddAbove (Set.range fun p : Fin n × (Fin n → 𝓏) ↦ condDeviationFun P Z f p.1 p.2))
    (hv_bdd : BddAbove (Set.range fun z : Fin n → 𝓏 ↦ ∑ i : Fin n, condStepVar P Z f i z))
    {ε : ℝ} (hε : 0 ≤ ε)
    (hden : 0 < condSupSumCondVar P Z f + condMaxDeviation P Z f * ε / 3) :
    P.real {ω | ε ≤ f (fun j ↦ Z j ω) - ∫ ω', f (fun j ↦ Z j ω') ∂P} ≤
      Real.exp (-ε ^ 2 / (2 * (condSupSumCondVar P Z f + condMaxDeviation P Z f * ε / 3))) :=
  measureReal_sub_integral_ge_le_exp_bernstein_dependent hZ hf hf_L2
    (condDeviationFun_le_condMaxDeviation hb_bdd)
    (sum_condStepVar_le_condSupSumCondVar hv_bdd)
    (condMaxDeviation_nonneg hZ hf hf_L2 hb_bdd)
    (condSupSumCondVar_nonneg hv_bdd) hε hden

/-- **Lemma `l:Bern` specialized to a measurable subset `S` of `EuclideanSpace ℝ (Fin d)`**
(`ecc.tex:1182`). -/
theorem lemma_bern_euclidean_subset {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : MeasurableSet S) (hSne : S.Nonempty) :
    let _ : StandardBorelSpace S := hS.standardBorel
    let _ : Nonempty S := hSne.to_subtype
    ∀ {P : Measure Ω} [IsProbabilityMeasure P] {Z : Fin n → Ω → S},
      (∀ j, Measurable (Z j)) →
      ∀ {f : (Fin n → S) → ℝ}, Measurable f →
      MemLp (fun ω ↦ f (fun j ↦ Z j ω)) 2 P →
      BddAbove (Set.range fun p : Fin n × (Fin n → S) ↦ condDeviationFun P Z f p.1 p.2) →
      BddAbove (Set.range fun z : Fin n → S ↦ ∑ i : Fin n, condStepVar P Z f i z) →
      ∀ {ε : ℝ}, 0 ≤ ε →
      0 < condSupSumCondVar P Z f + condMaxDeviation P Z f * ε / 3 →
      P.real {ω | ε ≤ f (fun j ↦ Z j ω) - ∫ ω', f (fun j ↦ Z j ω') ∂P} ≤
        Real.exp (-ε ^ 2 / (2 * (condSupSumCondVar P Z f + condMaxDeviation P Z f * ε / 3))) := by
  intro _ _ P _ Z hZ f hf hf_L2 hb_bdd hv_bdd ε hε hden
  exact lemma_bern hZ hf hf_L2 hb_bdd hv_bdd hε hden

/-- **Two-sided dependent martingale-difference Bernstein inequality**: if
`|condDeviationFun P Z f i z| ≤ b` (`0 ≤ b`), `∑ i, condStepVar P Z f i z ≤ v` (`0 ≤ v`),
`0 ≤ ε`, and `0 < v + b * ε / 3`, then
`P.real {ω | ε ≤ |f (fun j ↦ Z j ω) - ∫ ω', f (fun j ↦ Z j ω') ∂P|} ≤
  2 * exp (-ε ^ 2 / (2 * (v + b * ε / 3)))`. -/
theorem lemma_bern_two_sided {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Fin n → Ω → 𝓏} (hZ : ∀ j, Measurable (Z j))
    {f : (Fin n → 𝓏) → ℝ} (hf : Measurable f)
    (hf_L2 : MemLp (fun ω ↦ f (fun j ↦ Z j ω)) 2 P)
    {b v ε : ℝ} (hb : ∀ i z, |condDeviationFun P Z f i z| ≤ b)
    (hv : ∀ z, ∑ i : Fin n, condStepVar P Z f i z ≤ v)
    (hb_nn : 0 ≤ b) (hv_nn : 0 ≤ v) (hε : 0 ≤ ε) (hden : 0 < v + b * ε / 3) :
    P.real {ω | ε ≤ |f (fun j ↦ Z j ω) - ∫ ω', f (fun j ↦ Z j ω') ∂P|} ≤
      2 * Real.exp (-ε ^ 2 / (2 * (v + b * ε / 3))) := by
  have hupper := measureReal_sub_integral_ge_le_exp_bernstein_dependent hZ hf hf_L2
    (fun i z ↦ (le_abs_self _).trans (hb i z)) hv hb_nn hv_nn hε hden
  have hlower := measureReal_sub_integral_ge_le_exp_bernstein_dependent hZ (f := fun w ↦ -f w)
    hf.neg hf_L2.neg
    (fun i z ↦ by rw [condDeviationFun_neg]; exact (neg_le_abs _).trans (hb i z))
    (fun z ↦ by simpa only [condStepVar_neg] using hv z) hb_nn hv_nn hε hden
  have hneg_event : {ω | ε ≤ (fun w ↦ -f w) (fun j ↦ Z j ω) -
        ∫ ω', (fun w ↦ -f w) (fun j ↦ Z j ω') ∂P} =
      {ω | ε ≤ -(f (fun j ↦ Z j ω) - ∫ ω', f (fun j ↦ Z j ω') ∂P)} := by
    ext ω; simp only [Set.mem_ofPred_eq, integral_neg]; constructor <;> intro h <;> linarith
  rw [hneg_event] at hlower
  calc
    P.real {ω | ε ≤ |f (fun j ↦ Z j ω) - ∫ ω', f (fun j ↦ Z j ω') ∂P|}
      ≤ P.real {ω | ε ≤ f (fun j ↦ Z j ω) - ∫ ω', f (fun j ↦ Z j ω') ∂P} +
          P.real {ω | ε ≤ -(f (fun j ↦ Z j ω) - ∫ ω', f (fun j ↦ Z j ω') ∂P)} :=
        TauCeti.measureReal_le_abs_le_add
    _ ≤ _ := (add_le_add hupper hlower).trans_eq (by ring)

private lemma sum_fin2_bool {M : Type*} [AddCommMonoid M] (g : (Fin 2 → Bool) → M) :
    ∑ ω : Fin 2 → Bool, g ω =
      g ![true, true] + g ![true, false] + g ![false, true] + g ![false, false] := by
  let e : Bool × Bool ≃ (Fin 2 → Bool) :=
    { toFun := fun p ↦ ![p.1, p.2]
      invFun := fun ω ↦ (ω 0, ω 1)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ω ↦ by ext i; fin_cases i <;> rfl }
  rw [← Fintype.sum_equiv e (fun p ↦ g ![p.1, p.2]) g (fun _ ↦ rfl),
    Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  abel

/-- **Concrete non-vacuity witness**: on `Ω := Fin 2 → Bool` with dependent probability measure
`P` having `P({![true, true]}) = 3 / 8`, `P({![true, false]}) = 1 / 8`,
`P({![false, true]}) = P({![false, false]}) = 1 / 4`, coordinate projections `Z i ω = ω i`, and
`f z = if z 1 then 1 else 0`, the coordinates are genuinely dependent (`¬ IndepFun (Z 0) (Z 1) P`),
`condStepVar P Z f 1 z` depends non-constantly on `z 0`, `condMaxDeviation P Z f = 1 / 2`,
`condSupSumCondVar P Z f = 17 / 64`, and `lemma_bern` holds with a strictly positive tail
probability bounded above by a constant strictly less than `1`. -/
theorem exists_dependent_martingale_bernstein_witness :
    ∃ (P : Measure (Fin 2 → Bool)) (_ : IsProbabilityMeasure P)
      (Z : Fin 2 → (Fin 2 → Bool) → Bool) (f : (Fin 2 → Bool) → ℝ)
      (zPos zNeg : Fin 2 → Bool),
      (∀ j, Measurable (Z j)) ∧ ¬ IndepFun (Z 0) (Z 1) P ∧ Measurable f ∧
      condMaxDeviation P Z f = 1 / 2 ∧ condSupSumCondVar P Z f = 17 / 64 ∧
      condStepVar P Z f 1 zPos ≠ condStepVar P Z f 1 zNeg ∧
      0 < P.real {ω | (3 / 8 : ℝ) ≤ f (fun j ↦ Z j ω) - ∫ ω', f (fun j ↦ Z j ω') ∂P} ∧
      P.real {ω | (3 / 8 : ℝ) ≤ f (fun j ↦ Z j ω) - ∫ ω', f (fun j ↦ Z j ω') ∂P} ≤
        Real.exp (-(3 / 8 : ℝ) ^ 2 /
          (2 * (condSupSumCondVar P Z f + condMaxDeviation P Z f * (3 / 8) / 3))) ∧
      Real.exp (-(3 / 8 : ℝ) ^ 2 /
        (2 * (condSupSumCondVar P Z f + condMaxDeviation P Z f * (3 / 8) / 3))) < 1 := by
  classical
  let w : (Fin 2 → Bool) → ℝ≥0 :=
    fun ω ↦ if ω 0 then (if ω 1 then 3 / 8 else 1 / 8) else 1 / 4
  let P : Measure (Fin 2 → Bool) := ∑ ω : Fin 2 → Bool, (w ω : ℝ≥0∞) • Measure.dirac ω
  let Z : Fin 2 → (Fin 2 → Bool) → Bool := fun i ω ↦ ω i
  let f : (Fin 2 → Bool) → ℝ := fun z ↦ if z 1 then 1 else 0
  let zPos : Fin 2 → Bool := ![true, true]
  let zNeg : Fin 2 → Bool := ![false, true]
  have hP_apply (s : Set (Fin 2 → Bool)) :
      P s = ∑ ω : Fin 2 → Bool, if ω ∈ s then (w ω : ℝ≥0∞) else 0 := by
    simp [P, Measure.dirac_apply, Set.indicator_apply]
  have hw_sum : w ![true, true] + w ![true, false] + w ![false, true] + w ![false, false] = 1 := by
    simp [w]; norm_num
  have hP_prob : IsProbabilityMeasure P := ⟨by
    rw [hP_apply Set.univ]; simp_rw [sum_fin2_bool]
    simpa using congrArg ((↑) : ℝ≥0 → ℝ≥0∞) hw_sum⟩
  have hP_real (s : Set (Fin 2 → Bool)) :
      P.real s = ∑ ω : Fin 2 → Bool, if ω ∈ s then (w ω : ℝ) else 0 := by
    rw [measureReal_def, hP_apply, ENNReal.toReal_sum]
    · refine Finset.sum_congr rfl fun ω _ ↦ ?_; split_ifs <;> simp
    · intro ω _; split_ifs <;> simp
  have hZ : ∀ j, Measurable (Z j) := fun j ↦ measurable_pi_apply j
  have hf : Measurable f := Measurable.of_discrete
  have hnot_indep : ¬ IndepFun (Z 0) (Z 1) P := by
    intro hind
    have hmul := congrArg ENNReal.toReal <| hind.measure_inter_preimage_eq_mul
      {true} {true} (MeasurableSet.singleton true) (MeasurableSet.singleton true)
    rw [ENNReal.toReal_mul] at hmul
    simp only [← measureReal_def] at hmul
    have hs : Z 0 ⁻¹' {true} = {![true, true], ![true, false]} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_insert_iff, Z, funext_iff,
        Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
      cases ω 0 <;> cases ω 1 <;> decide
    have ht : Z 1 ⁻¹' {true} = {![true, true], ![false, true]} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_insert_iff, Z, funext_iff,
        Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
      cases ω 0 <;> cases ω 1 <;> decide
    have hst : Z 0 ⁻¹' {true} ∩ Z 1 ⁻¹' {true} = {![true, true]} := by
      ext ω; simp [Z, funext_iff, Fin.forall_fin_two]
    rw [hst, hs, ht, hP_real, hP_real, hP_real] at hmul
    simp_rw [sum_fin2_bool] at hmul
    simp [w] at hmul
    norm_num at hmul
  have hE_f : ∫ ω, f (fun j ↦ Z j ω) ∂P = 5 / 8 := by
    rw [integral_fintype Integrable.of_finite]
    simp_rw [smul_eq_mul, hP_real, sum_fin2_bool]
    simp [w, f, Z]
    norm_num
  let X0 : (Fin 2 → Bool) → {j : Fin 2 // (j : ℕ) < 0} → Bool :=
    fun ω ↦ prefixProj 0 (fun j ↦ Z j ω)
  let X1 : (Fin 2 → Bool) → {j : Fin 2 // (j : ℕ) < 1} → Bool :=
    fun ω ↦ prefixProj 1 (fun j ↦ Z j ω)
  let Zall : (Fin 2 → Bool) → Fin 2 → Bool := fun ω j ↦ Z j ω
  have hX0 : Measurable X0 := (measurable_prefixProj 0).comp (Measurable.of_eval hZ)
  have hX1 : Measurable X1 := (measurable_prefixProj 1).comp (Measurable.of_eval hZ)
  have hZall : Measurable Zall := Measurable.of_eval hZ
  have hX1_eq : ∀ ω z : Fin 2 → Bool, X1 ω = prefixProj 1 z ↔ ω 0 = z 0 := fun ω z ↦ by
    simp [X1, prefixProj, Z, funext_iff]
  have hX1_pre : ∀ z : Fin 2 → Bool, X1 ⁻¹' {prefixProj 1 z} = {![z 0, true], ![z 0, false]} :=
    fun z ↦ by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_insert_iff, hX1_eq,
        funext_iff, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
      cases z 0 <;> cases ω 0 <;> cases ω 1 <;> decide
  have hP_sgl : ∀ z : Fin 2 → Bool, P.real {z} = (w z : ℝ) := fun z ↦ by
    have h0 : ∀ a b : Bool, P.real {![a, b]} = (w ![a, b] : ℝ) := fun a b ↦ by
      rw [hP_real]; simp_rw [sum_fin2_bool]
      cases a <;> cases b <;> simp [funext_iff, Fin.forall_fin_two]
    have hz : z = ![z 0, z 1] := by ext i; fin_cases i <;> rfl
    conv_lhs => rw [hz]
    conv_rhs => rw [hz]
    exact h0 (z 0) (z 1)
  have hP_pair : ∀ a : Bool, P.real {![a, true], ![a, false]} = 1 / 2 := fun a ↦ by
    rw [hP_real]; simp_rw [sum_fin2_bool]; cases a <;> simp [w] <;> norm_num
  have hmap1_ne : ∀ u : {j : Fin 2 // (j : ℕ) < 1} → Bool, P.map X1 {u} ≠ 0 := by
    intro u
    rw [Measure.map_apply hX1 (MeasurableSet.singleton u), hP_apply]; simp_rw [sum_fin2_bool]
    cases hu : u ⟨0, by decide⟩ <;>
      simp [X1, prefixProj, Z, hu, w, funext_iff, Fin.forall_fin_two]
  have hcond1 : ∀ z : Fin 2 → Bool,
      condPrefixExp P Z f 1 z = if z 0 then 3 / 4 else 1 / 2 := fun z ↦ by
    simp only [condPrefixExp_def, condPrefixExpOnPrefix, Nat.one_ne_zero, ↓reduceIte,
      show ¬(2 ≤ 1) by decide]
    change ∫ v, f v ∂(condDistrib Zall X1 P (prefixProj 1 z)) = _
    rw [integral_fintype Integrable.of_finite]; simp_rw [sum_fin2_bool, smul_eq_mul]
    have hterm : ∀ v : Fin 2 → Bool,
        (condDistrib Zall X1 P (prefixProj 1 z)).real {v} * f v =
        (if v 0 = z 0 then if v 1 then (if z 0 then 3 / 4 else 1 / 2) else 0 else 0) := by
      intro v
      rw [measureReal_def, condDistrib_apply_of_ne_zero hX1 hZall (prefixProj 1 z)
        (hmap1_ne (prefixProj 1 z)) {v}, ENNReal.toReal_mul, ENNReal.toReal_inv,
        Measure.map_apply hX1 (MeasurableSet.singleton _), Measure.map_apply (hX1.prodMk hZall)
          ((MeasurableSet.singleton _).prod (MeasurableSet.singleton v))]
      have hpre2 : (fun ω ↦ (X1 ω, Zall ω)) ⁻¹' ({prefixProj 1 z} ×ˢ {v}) =
          if v 0 = z 0 then {v} else ∅ := by
        ext ω; simp only [Set.mem_preimage, Set.mem_prod, Set.mem_singleton_iff, hX1_eq]
        split_ifs with hvz
        · exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h ▸ hvz, h⟩⟩
        · simp only [Set.mem_empty_iff_false, iff_false]
          rintro ⟨h1, h2⟩; exact hvz ((congrFun h2 0).symm.trans h1)
      rw [hX1_pre z, hpre2, ← measureReal_def, ← measureReal_def, hP_pair]
      by_cases hvz : v 0 = z 0
      · simp only [hvz, ↓reduceIte, hP_sgl]
        by_cases hv1 : v 1
        · cases hz0 : z 0 <;>
            simp only [hvz, hv1, hz0, f, w, ↓reduceIte, Bool.false_eq_true, NNReal.coe_div,
              NNReal.coe_ofNat] <;> norm_num
        · simp only [hv1, Bool.false_eq_true, ↓reduceIte, f, mul_zero]
      · simp only [hvz, ↓reduceIte, measureReal_empty, mul_zero, zero_mul]
    simp_rw [hterm]; cases hz0 : z 0 <;> simp
  have hg0 : ∀ z : Fin 2 → Bool,
      condDeviationFun P Z f 0 z = if z 0 then 1 / 8 else -1 / 8 := fun z ↦ by
    rw [condDeviationFun_def]
    change condPrefixExp P Z f 1 z - condPrefixExp P Z f 0 z = _
    rw [condPrefixExp_zero, hE_f, hcond1 z]; cases z 0 <;> simp <;> norm_num
  have hg1 : ∀ z : Fin 2 → Bool, condDeviationFun P Z f 1 z =
      (if z 1 then (1 : ℝ) else 0) - (if z 0 then 3 / 4 else 1 / 2) := fun z ↦ by
    rw [condDeviationFun_def]
    change condPrefixExp P Z f 2 z - condPrefixExp P Z f 1 z = _
    rw [condPrefixExp_self, hcond1 z]
  have hmap0_ne : P.map X0 {prefixProj 0 zPos} ≠ 0 := by
    rw [Measure.map_apply hX0 (MeasurableSet.singleton _)]
    have hpre : X0 ⁻¹' {prefixProj 0 zPos} = Set.univ := by
      ext ω; simp [X0, prefixProj, funext_iff]
    rw [hpre, measure_univ]; exact one_ne_zero
  have hlaw0 : ∀ x : Bool, (condLawStep P Z 0 zPos).real {x} = 1 / 2 := fun x ↦ by
    change (condDistrib (Z 0) X0 P (prefixProj 0 zPos)).real {x} = 1 / 2
    rw [measureReal_def, condDistrib_apply_of_ne_zero hX0 (hZ 0) (prefixProj 0 zPos) hmap0_ne {x},
      ENNReal.toReal_mul, ENNReal.toReal_inv, Measure.map_apply hX0 (MeasurableSet.singleton _),
      Measure.map_apply (hX0.prodMk (hZ 0)) ((MeasurableSet.singleton _).prod
        (MeasurableSet.singleton x))]
    have hpre1 : X0 ⁻¹' {prefixProj 0 zPos} = Set.univ := by
      ext ω; simp [X0, prefixProj, funext_iff]
    have hpre2 : (fun ω ↦ (X0 ω, Z 0 ω)) ⁻¹' ({prefixProj 0 zPos} ×ˢ {x}) = {ω | ω 0 = x} := by
      ext ω; simp [X0, prefixProj, Z, funext_iff]
    rw [hpre1, hpre2, ← measureReal_def, ← measureReal_def, measureReal_def, measure_univ,
      ENNReal.toReal_one, inv_one, one_mul, hP_real]
    simp_rw [sum_fin2_bool]; cases x <;> simp [w] <;> norm_num
  have hlaw0_eq : ∀ z : Fin 2 → Bool, condLawStep P Z 0 z = condLawStep P Z 0 zPos := fun z ↦ by
    simp only [condLawStep_def]; congr 1; ext j; exact False.elim (Nat.not_lt_zero _ j.2)
  have hlaw1 : ∀ (z : Fin 2 → Bool) (x : Bool),
      (condLawStep P Z 1 z).real {x} =
        if z 0 then (if x then 3 / 4 else 1 / 4) else 1 / 2 := fun z x ↦ by
    change (condDistrib (Z 1) X1 P (prefixProj 1 z)).real {x} = _
    rw [measureReal_def, condDistrib_apply_of_ne_zero hX1 (hZ 1) (prefixProj 1 z)
      (hmap1_ne (prefixProj 1 z)) {x}, ENNReal.toReal_mul, ENNReal.toReal_inv,
      Measure.map_apply hX1 (MeasurableSet.singleton _), Measure.map_apply (hX1.prodMk (hZ 1))
        ((MeasurableSet.singleton _).prod (MeasurableSet.singleton x))]
    have hpre2 : (fun ω ↦ (X1 ω, Z 1 ω)) ⁻¹' ({prefixProj 1 z} ×ˢ {x}) = {![z 0, x]} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_singleton_iff, hX1_eq, Z,
        funext_iff, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
    rw [hX1_pre z, hpre2, ← measureReal_def, ← measureReal_def, hP_pair, hP_sgl]
    cases hz0 : z 0 <;> cases x <;>
      simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, ↓reduceIte,
        Bool.false_eq_true, NNReal.coe_div, NNReal.coe_ofNat] <;> norm_num
  have hv0 : ∀ z : Fin 2 → Bool, condStepVar P Z f 0 z = 1 / 64 := fun z ↦ by
    rw [condStepVar_def, hlaw0_eq z, variance_eq_sub ((memLp_two_iff_integrable_sq
        Measurable.of_discrete.aestronglyMeasurable).mpr Integrable.of_finite),
      integral_fintype Integrable.of_finite, integral_fintype Integrable.of_finite]
    simp_rw [Pi.pow_apply, smul_eq_mul, hlaw0, hg0, Function.update_self]
    rw [Fintype.sum_bool, Fintype.sum_bool]; norm_num
  have hv1 : ∀ z : Fin 2 → Bool,
      condStepVar P Z f 1 z = if z 0 then 3 / 16 else 1 / 4 := fun z ↦ by
    rw [condStepVar_def, variance_eq_sub ((memLp_two_iff_integrable_sq
        Measurable.of_discrete.aestronglyMeasurable).mpr Integrable.of_finite),
      integral_fintype Integrable.of_finite, integral_fintype Integrable.of_finite]
    simp_rw [Pi.pow_apply, smul_eq_mul, hlaw1, hg1,
      Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1), Function.update_self]
    rw [Fintype.sum_bool, Fintype.sum_bool]; cases z 0 <;> norm_num
  have hb_le : ∀ (i : Fin 2) (z : Fin 2 → Bool), condDeviationFun P Z f i z ≤ 1 / 2 := by
    intro i z; fin_cases i
    · change condDeviationFun P Z f 0 z ≤ 1 / 2; rw [hg0 z]; cases z 0 <;> norm_num
    · change condDeviationFun P Z f 1 z ≤ 1 / 2; rw [hg1 z]; cases z 0 <;> cases z 1 <;> norm_num
  have hv_le : ∀ z : Fin 2 → Bool, ∑ i : Fin 2, condStepVar P Z f i z ≤ 17 / 64 := fun z ↦ by
    rw [Fin.sum_univ_two, hv0 z, hv1 z]; cases z 0 <;> norm_num
  have hb_bdd : BddAbove (Set.range fun p : Fin 2 × (Fin 2 → Bool) ↦
      condDeviationFun P Z f p.1 p.2) := ⟨1 / 2, by rintro _ ⟨⟨i, z⟩, rfl⟩; exact hb_le i z⟩
  have hv_bdd : BddAbove (Set.range fun z : Fin 2 → Bool ↦
      ∑ i : Fin 2, condStepVar P Z f i z) := ⟨17 / 64, by rintro _ ⟨z, rfl⟩; exact hv_le z⟩
  have hb_eq : condMaxDeviation P Z f = 1 / 2 := le_antisymm
    (csSup_le (Set.range_nonempty _) (by rintro _ ⟨⟨i, z⟩, rfl⟩; exact hb_le i z))
    ((by rw [hg1]; simp [zNeg]; norm_num : condDeviationFun P Z f 1 zNeg = 1 / 2) ▸
      condDeviationFun_le_condMaxDeviation hb_bdd 1 zNeg)
  have hv_eq : condSupSumCondVar P Z f = 17 / 64 := le_antisymm
    (csSup_le (Set.range_nonempty _) (by rintro _ ⟨z, rfl⟩; exact hv_le z))
    ((by rw [Fin.sum_univ_two, hv0, hv1]; simp [zNeg]; norm_num :
        ∑ i : Fin 2, condStepVar P Z f i zNeg = 17 / 64) ▸
      sum_condStepVar_le_condSupSumCondVar hv_bdd zNeg)
  have hv_nonconst : condStepVar P Z f 1 zPos ≠ condStepVar P Z f 1 zNeg := by
    rw [hv1, hv1]; simp [zPos, zNeg]; norm_num
  have htail_pos : 0 < P.real {ω | (3 / 8 : ℝ) ≤ f (fun j ↦ Z j ω) -
      ∫ ω', f (fun j ↦ Z j ω') ∂P} := by
    rw [hE_f, hP_real]; simp_rw [sum_fin2_bool]; simp [f, Z, w]; norm_num
  have hden : 0 < condSupSumCondVar P Z f + condMaxDeviation P Z f * (3 / 8) / 3 := by
    rw [hb_eq, hv_eq]; norm_num
  have hf_L2 : MemLp (fun ω ↦ f (fun j ↦ Z j ω)) 2 P :=
    (memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable).mpr
      Integrable.of_finite
  have hbern := lemma_bern hZ hf hf_L2 hb_bdd hv_bdd (by norm_num : (0 : ℝ) ≤ 3 / 8) hden
  have hexp_lt : Real.exp (-(3 / 8 : ℝ) ^ 2 /
      (2 * (condSupSumCondVar P Z f + condMaxDeviation P Z f * (3 / 8) / 3))) < 1 := by
    rw [hb_eq, hv_eq, Real.exp_lt_one_iff]; norm_num
  exact ⟨P, hP_prob, Z, f, zPos, zNeg, hZ, hnot_indep, hf, hb_eq, hv_eq, hv_nonconst,
    htail_pos, hbern, hexp_lt⟩

end DependentBernstein

end Papers.arxiv_2405_17318
