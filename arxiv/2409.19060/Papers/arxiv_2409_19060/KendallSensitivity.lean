module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Payel Bhattacharjee, Ravi Tandon, "CURATE:
   Scaling-up Differentially Private Causal Graph Discovery", arXiv:2409.19060 (v1),
   https://arxiv.org/abs/2409.19060. Original paper copyright (c) 2024 Payel Bhattacharjee,
   Ravi Tandon, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Asymptotic.UStatistic
public import PaperLib.Statistics.Dependence.Concordance.Kendall
public import Mathlib.Analysis.Calculus.MeanValue
public import Papers.arxiv_2409_19060.AnalyticGaussian

namespace Papers.arxiv_2409_19060

open MeasureTheory ProbabilityTheory InformationTheory
open scoped BigOperators

public section

/-!
# Sensitivity Analysis of Weighted Kendall's `τ`

Formalizes Appendix B (`\label{appB}`, `main.tex:496–544`) of Bhattacharjee and Tandon (2024),
*CURATE: Scaling-up Differentially Private Causal Graph Discovery* (`arXiv:2409.19060v1`):

1. **Gaussian CDF Lipschitz Bound (`main.tex:499–505, 516–521`)**:
   The standard normal CDF `Φ = stdGaussianCDF` is `(2π)⁻¹/²`-Lipschitz on `ℝ`, so composing any
   real-valued statistic of `ℓ₁`-sensitivity `Δτ` with `Φ` yields `p`-value sensitivity at most
   `(2π)⁻¹/² * Δτ`.
2. **Finite-Sample Kendall's `τ` U-Statistic Sensitivity (`main.tex:526`)**:
   Replacing one observation in a sample of size `n ≥ 2` changes `kendallUStat` by at most `4 / n`,
   while inserting one observation into a sample of size `n ≥ 2` changes `kendallUStat` by at most
   `4 / (n + 1)`.
3. **Stratified Weighted Kendall's `τ` and `p`-Value Sensitivity (`main.tex:508–543`)**:
   Defines the inverse-variance bin weights `w_i = 9 n_i (n_i - 1) / (2 (2 n_i + 5))` and
   weighted statistic `τ = (∑_i w_i τ_i) / √(∑_i w_i)`, proves the exact weight-increment and
   denominator lower bounds (`w_i ≥ n_i / 2`, `∑_i w_i ≥ n / 2`), and establishes the rigorous
   sensitivity bound for `τ` and `Φ(τ)` under a single-user bin insertion.
4. **Asymptotic Normality of Kendall's `τ` and Stratified Weighted Sum (`main.tex:508, 516`)**:
   Links `kendallUStat` to `orderedUStatistic kendallKernelVec`, proves Hoeffding's asymptotic
   normality `√n (kendallUStat z - kendallTau π) ⇝ 𝒩(0, 4 Var(g₁))`, and proves that the
   weighted sum of independent `𝒩(0, w_j⁻¹)` bin statistics is standard normal `𝒩(0, 1)`.
-/

section GaussianCDFLipschitz

/-- The standard normal cumulative distribution function `stdGaussianCDF` is differentiable
everywhere on `ℝ` with derivative equal to the standard normal density `gaussianPDFReal 0 1 x`. -/
theorem hasDerivAt_stdGaussianCDF (x : ℝ) :
    HasDerivAt stdGaussianCDF (gaussianPDFReal 0 1 x) x :=
  Real.hasDerivAt_standardNormalCDF x

/-- Nonnegativity of the standard normal density `gaussianPDFReal 0 1 x`. -/
theorem gaussianPDFReal_zero_one_nonneg (x : ℝ) :
    0 ≤ gaussianPDFReal 0 1 x :=
  gaussianPDFReal_nonneg 0 1 x

/-- Uniform upper bound `gaussianPDFReal 0 1 x ≤ (Real.sqrt (2 * Real.pi))⁻¹` on `ℝ`. -/
theorem gaussianPDFReal_zero_one_le (x : ℝ) :
    gaussianPDFReal 0 1 x ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
  simp only [gaussianPDFReal, NNReal.coe_one, sub_zero, mul_one]
  have hexp : Real.exp (-x ^ 2 / 2) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg x])
  calc
    (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2)
      ≤ (Real.sqrt (2 * Real.pi))⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left hexp (inv_nonneg.mpr (Real.sqrt_nonneg _))
    _ = (Real.sqrt (2 * Real.pi))⁻¹ := mul_one _

/-- **Gaussian CDF Lipschitz bound (Appendix B, main.tex:505, 520)**:
`|Φ(x) - Φ(y)| ≤ (2π)⁻¹/² |x - y|` for all `x, y : ℝ`. -/
theorem abs_stdGaussianCDF_sub_le (x y : ℝ) :
    |stdGaussianCDF x - stdGaussianCDF y| ≤ (Real.sqrt (2 * Real.pi))⁻¹ * |x - y| := by
  have hderiv : ∀ z ∈ (Set.univ : Set ℝ),
      HasDerivWithinAt stdGaussianCDF (gaussianPDFReal 0 1 z) Set.univ z :=
    fun z _ ↦ (hasDerivAt_stdGaussianCDF z).hasDerivWithinAt
  have hbound : ∀ z ∈ (Set.univ : Set ℝ),
      ‖gaussianPDFReal 0 1 z‖ ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
    intro z _
    rw [Real.norm_eq_abs, abs_of_nonneg (gaussianPDFReal_zero_one_nonneg z)]
    exact gaussianPDFReal_zero_one_le z
  have hmv := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    hderiv hbound (Set.mem_univ y) (Set.mem_univ x)
  simpa only [Real.norm_eq_abs] using hmv

/-- **`p`-value sensitivity propagation (Appendix B, Equation `\eqref{delta}`, main.tex:516–521)**:
if `τ` has scalar `ℓ₁`-sensitivity `Δτ`, then `D ↦ stdGaussianCDF (τ D)` has scalar
`ℓ₁`-sensitivity `(2π)⁻¹/² * Δτ`. -/
theorem stdGaussianCDF_pValue_sensitivity_le {Z : Type*} {n : ℕ}
    {τ : (Fin n → Z) → ℝ} {Δτ : ℝ} (hτ : HasScalarL1Sensitivity τ Δτ) :
    HasScalarL1Sensitivity (fun D ↦ stdGaussianCDF (τ D))
      ((Real.sqrt (2 * Real.pi))⁻¹ * Δτ) := by
  rw [hasScalarL1Sensitivity_iff] at hτ ⊢
  intro D D' hadj
  calc
    |stdGaussianCDF (τ D) - stdGaussianCDF (τ D')|
      ≤ (Real.sqrt (2 * Real.pi))⁻¹ * |τ D - τ D'| :=
        abs_stdGaussianCDF_sub_le (τ D) (τ D')
    _ ≤ (Real.sqrt (2 * Real.pi))⁻¹ * Δτ :=
        mul_le_mul_of_nonneg_left (hτ D D' hadj) (inv_nonneg.mpr (Real.sqrt_nonneg _))

end GaussianCDFLipschitz

section KendallUStatSensitivity

private lemma offDiagFin_card_real (n : ℕ) :
    (((Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2)).card : ℕ) : ℝ) =
      (n : ℝ) * ((n : ℝ) - 1) := by
  have hdiag : (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 = p.2).card = n := by
    have heq : (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 = p.2) =
        Finset.univ.image (fun i : Fin n ↦ (i, i)) := by
      ext ⟨i, j⟩
      simp [eq_comm]
    rw [heq, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1), Finset.card_fin]
  have htot := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n × Fin n))) (fun p : Fin n × Fin n ↦ p.1 ≠ p.2)
  simp only [not_ne_iff, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at htot
  rw [hdiag] at htot
  have hcast :
      (((Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2)).card : ℕ) : ℝ) + (n : ℝ) =
        (n : ℝ) * (n : ℝ) := by
    exact_mod_cast htot
  linarith

/-- Uniform bound `|kendallUStat z| ≤ 1` for every sample `z` of size `n ≥ 2`. -/
theorem abs_kendallUStat_le_one {n : ℕ} (hn : 2 ≤ n) (z : Fin n → ℝ × ℝ) :
    |kendallUStat z| ≤ 1 := by
  let D : Finset (Fin n × Fin n) := Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2)
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hden_pos : 0 < (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
  rw [kendallUStat_def, abs_mul, abs_of_pos (inv_pos.mpr hden_pos)]
  have hsum : |∑ p ∈ D, concordanceKernel (z p.1) (z p.2)| ≤ (n : ℝ) * ((n : ℝ) - 1) := by
    calc
      |∑ p ∈ D, concordanceKernel (z p.1) (z p.2)|
        ≤ ∑ p ∈ D, |concordanceKernel (z p.1) (z p.2)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p ∈ D, (1 : ℝ) :=
          Finset.sum_le_sum fun p _ ↦ abs_concordanceKernel_le_one (z p.1) (z p.2)
      _ = (D.card : ℝ) := by simp
      _ = (n : ℝ) * ((n : ℝ) - 1) := offDiagFin_card_real n
  calc
    ((n : ℝ) * ((n : ℝ) - 1))⁻¹ * |∑ p ∈ D, concordanceKernel (z p.1) (z p.2)|
      ≤ ((n : ℝ) * ((n : ℝ) - 1))⁻¹ * ((n : ℝ) * ((n : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hden_pos.le)
    _ = 1 := inv_mul_cancel₀ hden_pos.ne'

/-- **Row-replacement sensitivity of finite-sample Kendall's `τ` (`n ≥ 2`)**:
if `z` and `z'` differ in at most one sample (`AdjacentDatasets z z'`), then
`|kendallUStat z - kendallUStat z'| ≤ 4 / n`. -/
theorem abs_kendallUStat_sub_le_four_div {n : ℕ} (hn : 2 ≤ n)
    {z z' : Fin n → ℝ × ℝ} (hadj : AdjacentDatasets z z') :
    |kendallUStat z - kendallUStat z'| ≤ 4 / (n : ℝ) := by
  obtain ⟨i₀, hi₀⟩ := (adjacentDatasets_iff z z').mp hadj
  let D : Finset (Fin n × Fin n) := Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2)
  let A : Finset (Fin n × Fin n) := D.filter (fun p : Fin n × Fin n ↦ p.1 = i₀ ∨ p.2 = i₀)
  let diff : Fin n × Fin n → ℝ := fun p ↦
    concordanceKernel (z p.1) (z p.2) - concordanceKernel (z' p.1) (z' p.2)
  have hsum_eq : ∑ p ∈ D, diff p = ∑ p ∈ A, diff p := by
    rw [← Finset.sum_filter_add_sum_filter_not D (fun p : Fin n × Fin n ↦ p.1 = i₀ ∨ p.2 = i₀)]
    have hzero : ∑ p ∈ D.filter (fun p : Fin n × Fin n ↦ ¬(p.1 = i₀ ∨ p.2 = i₀)), diff p = 0 := by
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      have hnot := (Finset.mem_filter.mp hp).2
      push Not at hnot
      simp [diff, hi₀ p.1 hnot.1, hi₀ p.2 hnot.2]
    rw [hzero, add_zero]
  have hA_sub : A ⊆
      (Finset.univ.erase i₀).image (fun j : Fin n ↦ (i₀, j)) ∪
        (Finset.univ.erase i₀).image (fun j : Fin n ↦ (j, i₀)) := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpD, hp1 | hp2⟩
    · have hne : p.2 ≠ i₀ := by
        intro h
        exact (Finset.mem_filter.mp hpD).2 (hp1.trans h.symm)
      refine Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨p.2, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩, ?_⟩)
      ext <;> simp [hp1]
    · have hne : p.1 ≠ i₀ := by
        intro h
        exact (Finset.mem_filter.mp hpD).2 (h.trans hp2.symm)
      refine Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨p.1, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩, ?_⟩)
      ext <;> simp [hp2]
  have hA_card : A.card ≤ 2 * (n - 1) := by
    calc
      A.card
        ≤ ((Finset.univ.erase i₀).image (fun j : Fin n ↦ (i₀, j)) ∪
            (Finset.univ.erase i₀).image (fun j : Fin n ↦ (j, i₀))).card :=
          Finset.card_le_card hA_sub
      _ ≤ ((Finset.univ.erase i₀).image (fun j : Fin n ↦ (i₀, j))).card +
            ((Finset.univ.erase i₀).image (fun j : Fin n ↦ (j, i₀))).card :=
          Finset.card_union_le _ _
      _ ≤ (Finset.univ.erase i₀).card + (Finset.univ.erase i₀).card :=
          Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = 2 * (n - 1) := by
          simp [Finset.card_erase_of_mem (Finset.mem_univ i₀), two_mul]
  have hA_card_real : (A.card : ℝ) ≤ 2 * ((n : ℝ) - 1) := by
    have hn1 : 1 ≤ n := by omega
    have hcast : (A.card : ℝ) ≤ ((2 * (n - 1) : ℕ) : ℝ) := by exact_mod_cast hA_card
    rwa [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hn1, Nat.cast_one] at hcast
  have hdiff_le : ∀ p, |diff p| ≤ 2 := fun p ↦ by
    calc
      |diff p|
        ≤ |concordanceKernel (z p.1) (z p.2)| + |concordanceKernel (z' p.1) (z' p.2)| :=
          abs_sub _ _
      _ ≤ 1 + 1 :=
          add_le_add (abs_concordanceKernel_le_one _ _) (abs_concordanceKernel_le_one _ _)
      _ = 2 := by norm_num
  have hsum_abs : |∑ p ∈ A, diff p| ≤ 4 * ((n : ℝ) - 1) := by
    calc
      |∑ p ∈ A, diff p|
        ≤ ∑ p ∈ A, |diff p| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p ∈ A, (2 : ℝ) := Finset.sum_le_sum fun p _ ↦ hdiff_le p
      _ = (A.card : ℝ) * 2 := by simp
      _ ≤ (2 * ((n : ℝ) - 1)) * 2 := mul_le_mul_of_nonneg_right hA_card_real (by norm_num)
      _ = 4 * ((n : ℝ) - 1) := by ring
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hden_pos : 0 < (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
  have hsub_eq : kendallUStat z - kendallUStat z' =
      ((n : ℝ) * ((n : ℝ) - 1))⁻¹ * ∑ p ∈ A, diff p := by
    rw [kendallUStat_def, kendallUStat_def, ← mul_sub, ← Finset.sum_sub_distrib]
    exact congrArg (((n : ℝ) * ((n : ℝ) - 1))⁻¹ * ·) hsum_eq
  rw [hsub_eq, abs_mul, abs_of_pos (inv_pos.mpr hden_pos)]
  calc
    ((n : ℝ) * ((n : ℝ) - 1))⁻¹ * |∑ p ∈ A, diff p|
      ≤ ((n : ℝ) * ((n : ℝ) - 1))⁻¹ * (4 * ((n : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_left hsum_abs (inv_nonneg.mpr hden_pos.le)
    _ = 4 / (n : ℝ) := by
        have hn0 : (n : ℝ) ≠ 0 := by linarith
        have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
        field_simp

/-- Scalar `ℓ₁`-sensitivity of `kendallUStat` under dataset replacement for `n ≥ 2`. -/
theorem kendallUStat_hasScalarL1Sensitivity {n : ℕ} (hn : 2 ≤ n) :
    HasScalarL1Sensitivity (kendallUStat (n := n)) (4 / (n : ℝ)) := by
  rw [hasScalarL1Sensitivity_iff]
  intro z z' hadj
  exact abs_kendallUStat_sub_le_four_div hn hadj

private lemma offDiagFin_succ_sum {n : ℕ} (f : Fin (n + 1) × Fin (n + 1) → ℝ) :
    ∑ p ∈ Finset.univ.filter (fun p : Fin (n + 1) × Fin (n + 1) ↦ p.1 ≠ p.2), f p =
      (∑ j : Fin n, f (0, j.succ)) + (∑ j : Fin n, f (j.succ, 0)) +
        ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2), f (p.1.succ, p.2.succ) := by
  let D1 : Finset (Fin (n + 1) × Fin (n + 1)) :=
    Finset.univ.filter (fun p : Fin (n + 1) × Fin (n + 1) ↦ p.1 ≠ p.2)
  let D0 : Finset (Fin n × Fin n) :=
    Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2)
  let S1 : Finset (Fin (n + 1) × Fin (n + 1)) :=
    Finset.univ.image (fun j : Fin n ↦ (0, j.succ))
  let S2 : Finset (Fin (n + 1) × Fin (n + 1)) :=
    Finset.univ.image (fun j : Fin n ↦ (j.succ, 0))
  let S3 : Finset (Fin (n + 1) × Fin (n + 1)) :=
    D0.image (fun p : Fin n × Fin n ↦ (p.1.succ, p.2.succ))
  have hdisj12 : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rcases Finset.mem_image.mp hp1 with ⟨j1, _, rfl⟩
    rcases Finset.mem_image.mp hp2 with ⟨j2, _, h⟩
    exact Fin.succ_ne_zero j2 (Prod.mk.inj h).1
  have hdisj13 : Disjoint S1 S3 := by
    rw [Finset.disjoint_left]
    intro p hp1 hp3
    rcases Finset.mem_image.mp hp1 with ⟨j1, _, rfl⟩
    rcases Finset.mem_image.mp hp3 with ⟨q, _, h⟩
    exact Fin.succ_ne_zero q.1 (Prod.mk.inj h).1
  have hdisj23 : Disjoint S2 S3 := by
    rw [Finset.disjoint_left]
    intro p hp2 hp3
    rcases Finset.mem_image.mp hp2 with ⟨j2, _, rfl⟩
    rcases Finset.mem_image.mp hp3 with ⟨q, _, h⟩
    exact Fin.succ_ne_zero q.2 (Prod.mk.inj h).2
  have hunion : D1 = S1 ∪ S2 ∪ S3 := by
    ext ⟨a, b⟩
    simp only [D1, D0, S1, S2, S3, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_image]
    refine ⟨fun hab ↦ ?_, fun h ↦ ?_⟩
    · cases a using Fin.cases with
      | zero =>
        cases b using Fin.cases with
        | zero => exact False.elim (hab rfl)
        | succ b' => exact Or.inl (Or.inl ⟨b', rfl⟩)
      | succ a' =>
        cases b using Fin.cases with
        | zero => exact Or.inl (Or.inr ⟨a', rfl⟩)
        | succ b' =>
          refine Or.inr ⟨(a', b'), ?_, rfl⟩
          intro hq
          exact hab (congrArg Fin.succ hq)
    · rcases h with (⟨j, h⟩ | ⟨j, h⟩) | ⟨⟨a', b'⟩, hq, h⟩
      · cases h; exact (Fin.succ_ne_zero j).symm
      · cases h; exact Fin.succ_ne_zero j
      · cases h; exact fun hs ↦ hq (Fin.succ_inj.mp hs)
  have hsum1 : ∑ p ∈ S1, f p = ∑ j : Fin n, f (0, j.succ) :=
    Finset.sum_image fun _ _ _ _ h ↦ Fin.succ_inj.mp (Prod.mk.inj h).2
  have hsum2 : ∑ p ∈ S2, f p = ∑ j : Fin n, f (j.succ, 0) :=
    Finset.sum_image fun _ _ _ _ h ↦ Fin.succ_inj.mp (Prod.mk.inj h).1
  have hsum3 : ∑ p ∈ S3, f p = ∑ p ∈ D0, f (p.1.succ, p.2.succ) :=
    Finset.sum_image fun _ _ _ _ h ↦ Prod.ext
      (Fin.succ_inj.mp (Prod.mk.inj h).1) (Fin.succ_inj.mp (Prod.mk.inj h).2)
  change ∑ p ∈ D1, f p = _
  rw [hunion, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdisj13, hdisj23⟩),
    Finset.sum_union hdisj12, hsum1, hsum2, hsum3]

/-- Exact recursion expressing `kendallUStat (Fin.cons w z)` in terms of `kendallUStat z` and
the concordance scores of `w` against `z`. -/
theorem kendallUStat_cons_eq {n : ℕ} (hn : 2 ≤ n) (z : Fin n → ℝ × ℝ) (w : ℝ × ℝ) :
    kendallUStat (Fin.cons w z) =
      (((n : ℝ) - 1) / ((n : ℝ) + 1)) * kendallUStat z +
        (2 / (((n : ℝ) + 1) * (n : ℝ))) * ∑ j : Fin n, concordanceKernel w (z j) := by
  let D0 : Finset (Fin n × Fin n) :=
    Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2)
  have hsum_rec :
      ∑ p ∈ Finset.univ.filter (fun p : Fin (n + 1) × Fin (n + 1) ↦ p.1 ≠ p.2),
        concordanceKernel ((Fin.cons w z : Fin (n + 1) → ℝ × ℝ) p.1)
          ((Fin.cons w z : Fin (n + 1) → ℝ × ℝ) p.2) =
      (∑ p ∈ D0, concordanceKernel (z p.1) (z p.2)) +
        2 * ∑ j : Fin n, concordanceKernel w (z j) := by
    let wz : Fin (n + 1) → ℝ × ℝ := Fin.cons w z
    have hrec := offDiagFin_succ_sum
      (fun p : Fin (n + 1) × Fin (n + 1) ↦ concordanceKernel (wz p.1) (wz p.2))
    change ∑ p ∈ Finset.univ.filter (fun p : Fin (n + 1) × Fin (n + 1) ↦ p.1 ≠ p.2),
        concordanceKernel (wz p.1) (wz p.2) = _
    rw [hrec]
    simp only [wz, Fin.cons_zero, Fin.cons_succ]
    have hcomm : ∑ j : Fin n, concordanceKernel (z j) w =
        ∑ j : Fin n, concordanceKernel w (z j) :=
      Finset.sum_congr rfl fun j _ ↦ concordanceKernel_comm (z j) w
    rw [hcomm]
    ring
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have hnp1 : (n : ℝ) + 1 ≠ 0 := by linarith
  have hS0 : ∑ p ∈ D0, concordanceKernel (z p.1) (z p.2) =
      ((n : ℝ) * ((n : ℝ) - 1)) * kendallUStat z := by
    rw [kendallUStat_def, mul_inv_cancel_left₀ (mul_ne_zero hn0 hn1)]
  rw [kendallUStat_def, hsum_rec, hS0]
  push_cast
  rw [add_sub_cancel_right]
  field_simp

/-- **One-element insertion sensitivity of finite-sample Kendall's `τ` (`n ≥ 2`)**:
inserting a single observation `w` into a dataset `z` of size `n ≥ 2` changes `kendallUStat` by
at most `4 / (n + 1)`. -/
theorem abs_kendallUStat_insert_sub_le {n : ℕ} (hn : 2 ≤ n)
    (z : Fin n → ℝ × ℝ) (w : ℝ × ℝ) :
    |kendallUStat (Fin.cons w z) - kendallUStat z| ≤ 4 / ((n : ℝ) + 1) := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : 0 < (n : ℝ) := by linarith
  have hnp1_pos : 0 < (n : ℝ) + 1 := by linarith
  have hc1 : 0 < 2 / ((n : ℝ) + 1) := by positivity
  have hc2 : 0 < 2 / (((n : ℝ) + 1) * (n : ℝ)) := by positivity
  have hdiff : kendallUStat (Fin.cons w z) - kendallUStat z =
      -(2 / ((n : ℝ) + 1)) * kendallUStat z +
        (2 / (((n : ℝ) + 1) * (n : ℝ))) * ∑ j : Fin n, concordanceKernel w (z j) := by
    rw [kendallUStat_cons_eq hn z w]
    field_simp
    ring
  have hC : |∑ j : Fin n, concordanceKernel w (z j)| ≤ (n : ℝ) := by
    calc
      |∑ j : Fin n, concordanceKernel w (z j)|
        ≤ ∑ j : Fin n, |concordanceKernel w (z j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin n, (1 : ℝ) :=
          Finset.sum_le_sum fun j _ ↦ abs_concordanceKernel_le_one w (z j)
      _ = (n : ℝ) := by simp
  rw [hdiff]
  calc
    |-(2 / ((n : ℝ) + 1)) * kendallUStat z +
        (2 / (((n : ℝ) + 1) * (n : ℝ))) * ∑ j : Fin n, concordanceKernel w (z j)|
      ≤ |-(2 / ((n : ℝ) + 1)) * kendallUStat z| +
          |(2 / (((n : ℝ) + 1) * (n : ℝ))) * ∑ j : Fin n, concordanceKernel w (z j)| :=
        abs_add_le _ _
    _ = (2 / ((n : ℝ) + 1)) * |kendallUStat z| +
          (2 / (((n : ℝ) + 1) * (n : ℝ))) * |∑ j : Fin n, concordanceKernel w (z j)| := by
        rw [abs_mul, abs_neg, abs_of_pos hc1, abs_mul, abs_of_pos hc2]
    _ ≤ (2 / ((n : ℝ) + 1)) * 1 + (2 / (((n : ℝ) + 1) * (n : ℝ))) * (n : ℝ) :=
        add_le_add
          (mul_le_mul_of_nonneg_left (abs_kendallUStat_le_one hn z) hc1.le)
          (mul_le_mul_of_nonneg_left hC hc2.le)
    _ = 4 / ((n : ℝ) + 1) := by
        field_simp
        ring

end KendallUStatSensitivity

section WeightedKendallSensitivity

/-- Inverse-variance bin weight `w_i = 9 n_i (n_i - 1) / (2 (2 n_i + 5))` for a bin of size `m`
(Appendix B, `main.tex:512`). -/
noncomputable def kendallBinWeight (m : ℕ) : ℝ :=
  (9 * (m : ℝ) * ((m : ℝ) - 1)) / (2 * (2 * (m : ℝ) + 5))

lemma kendallBinWeight_def (m : ℕ) :
    kendallBinWeight m = (9 * (m : ℝ) * ((m : ℝ) - 1)) / (2 * (2 * (m : ℝ) + 5)) := by rfl

/-- Stratified weighted Kendall's `τ` across `k` conditioning bins
`τ = (∑_i w_i τ_i) / √(∑_i w_i)` (Appendix B, `main.tex:510`). -/
noncomputable def weightedKendallTau {k : ℕ} (m : Fin k → ℕ) (τ : Fin k → ℝ) : ℝ :=
  (∑ j : Fin k, kendallBinWeight (m j) * τ j) / Real.sqrt (∑ j : Fin k, kendallBinWeight (m j))

lemma weightedKendallTau_def {k : ℕ} (m : Fin k → ℕ) (τ : Fin k → ℝ) :
    weightedKendallTau m τ =
      (∑ j : Fin k, kendallBinWeight (m j) * τ j) /
        Real.sqrt (∑ j : Fin k, kendallBinWeight (m j)) := by rfl

/-- Gaussian-calibrated `p`-value functional `Φ(τ)` of the stratified weighted Kendall's `τ`
statistic (Appendix B, `main.tex:514–521`). -/
noncomputable def weightedKendallTauPValue {k : ℕ} (m : Fin k → ℕ) (τ : Fin k → ℝ) : ℝ :=
  stdGaussianCDF (weightedKendallTau m τ)

lemma weightedKendallTauPValue_def {k : ℕ} (m : Fin k → ℕ) (τ : Fin k → ℝ) :
    weightedKendallTauPValue m τ = stdGaussianCDF (weightedKendallTau m τ) := by rfl

/-- Exact algebraic increment of `kendallBinWeight` when bin count increases from `m` to `m + 1`. -/
theorem kendallBinWeight_succ_sub (m : ℕ) :
    kendallBinWeight (m + 1) - kendallBinWeight m =
      9 * (m : ℝ) * ((m : ℝ) + 6) / ((2 * (m : ℝ) + 7) * (2 * (m : ℝ) + 5)) := by
  rw [kendallBinWeight_def, kendallBinWeight_def]
  push_cast
  field_simp
  ring

/-- Exact algebraic difference in the numerator of Appendix B, Equation `\eqref{delwi}` and
`main.tex:535–542`, isolating the algebraic mismatch between `w_i' - w_i` and the paper's
written difference in the Appendix B erratum diagnostic. -/
theorem paperWeightNumerator_eq (m : ℕ) :
    (9 * (m : ℝ) * ((m : ℝ) + 1)) / (2 * (2 * (m : ℝ) + 7)) -
        (9 * (m : ℝ) ^ 2) / (2 * (2 * (m : ℝ) + 5)) =
      45 * (m : ℝ) / (2 * (2 * (m : ℝ) + 7) * (2 * (m : ℝ) + 5)) := by
  field_simp
  ring

/-- `kendallBinWeight m` is nonnegative for every `m : ℕ`. -/
theorem kendallBinWeight_nonneg (m : ℕ) : 0 ≤ kendallBinWeight m := by
  rcases m with _ | m
  · simp [kendallBinWeight_def]
  · rw [kendallBinWeight_def]
    have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
    refine div_nonneg ?_ (by positivity)
    nlinarith

/-- Monotonicity of `kendallBinWeight` in the bin sample count `m`. -/
theorem kendallBinWeight_mono : Monotone kendallBinWeight := by
  refine monotone_nat_of_le_succ fun m ↦ ?_
  rw [← sub_nonneg, kendallBinWeight_succ_sub]
  positivity

/-- Lower bound `kendallBinWeight m ≥ m / 2` for every bin of size `m ≥ 2` (with equality at
`m = 2`). -/
theorem kendallBinWeight_ge_half {m : ℕ} (hm : 2 ≤ m) :
    (m : ℝ) / 2 ≤ kendallBinWeight m := by
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  rw [kendallBinWeight_def, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- Strict positivity of `kendallBinWeight m` for `m ≥ 2`. -/
theorem kendallBinWeight_pos {m : ℕ} (hm : 2 ≤ m) :
    0 < kendallBinWeight m := by
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  exact lt_of_lt_of_le (by linarith) (kendallBinWeight_ge_half hm)

/-- Total bin weight lower bound `∑_j w_j ≥ n / 2` when each bin has size `m_j ≥ 2`
(Appendix B, `main.tex:535`). -/
theorem sum_kendallBinWeight_ge_half_sum {k : ℕ} {m : Fin k → ℕ} (hm : ∀ j, 2 ≤ m j) :
    ((∑ j : Fin k, m j : ℕ) : ℝ) / 2 ≤ ∑ j : Fin k, kendallBinWeight (m j) := by
  push_cast
  rw [Finset.sum_div]
  exact Finset.sum_le_sum fun j _ ↦ kendallBinWeight_ge_half (hm j)

/-- Inverse-square-root total weight bound `(∑_j w_j)⁻¹/² ≤ √(2 / n)` (Appendix B,
`main.tex:535`). -/
theorem inv_sqrt_sum_kendallBinWeight_le {k : ℕ} {m : Fin k → ℕ}
    (hm : ∀ j, 2 ≤ m j) (hne : 0 < ∑ j : Fin k, m j) :
    (Real.sqrt (∑ j : Fin k, kendallBinWeight (m j)))⁻¹ ≤
      Real.sqrt (2 / ((∑ j : Fin k, m j : ℕ) : ℝ)) := by
  have hN_pos : 0 < ((∑ j : Fin k, m j : ℕ) : ℝ) := by exact_mod_cast hne
  have hhalf : ((∑ j : Fin k, m j : ℕ) : ℝ) / 2 ≤ ∑ j : Fin k, kendallBinWeight (m j) :=
    sum_kendallBinWeight_ge_half_sum hm
  have hsqrt : Real.sqrt (((∑ j : Fin k, m j : ℕ) : ℝ) / 2) ≤
      Real.sqrt (∑ j : Fin k, kendallBinWeight (m j)) :=
    Real.sqrt_le_sqrt hhalf
  calc
    (Real.sqrt (∑ j : Fin k, kendallBinWeight (m j)))⁻¹
      ≤ (Real.sqrt (((∑ j : Fin k, m j : ℕ) : ℝ) / 2))⁻¹ :=
        inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) hsqrt
    _ = Real.sqrt ((((∑ j : Fin k, m j : ℕ) : ℝ) / 2)⁻¹) := (Real.sqrt_inv _).symm
    _ = Real.sqrt (2 / ((∑ j : Fin k, m j : ℕ) : ℝ)) := by
        congr 1
        field_simp

/-- **Rigorous single-user insertion sensitivity for stratified weighted Kendall's `τ`**:
when one user is added to bin `i₀` (`m' = Function.update m i₀ (m i₀ + 1)`), with all bin
statistics bounded (`|τ j| ≤ 1`) and `|τ' i₀ - τ i₀| ≤ δτ` (`τ' j = τ j` for `j ≠ i₀`),
`|weightedKendallTau m' τ' - weightedKendallTau m τ|` is bounded by
`(kendallBinWeight (m i₀ + 1) * δτ + 2 * (kendallBinWeight (m i₀ + 1) - kendallBinWeight (m i₀)))
  * Real.sqrt (2 / n)`. -/
theorem weightedKendallTau_insert_sensitivity_le {k : ℕ} {m : Fin k → ℕ}
    (hm : ∀ j, 2 ≤ m j) (i₀ : Fin k) {τ τ' : Fin k → ℝ} {δτ : ℝ}
    (hτ_le : ∀ j, |τ j| ≤ 1)
    (hτ_eq : ∀ j, j ≠ i₀ → τ' j = τ j)
    (hτ_diff : |τ' i₀ - τ i₀| ≤ δτ) :
    |weightedKendallTau (Function.update m i₀ (m i₀ + 1)) τ' - weightedKendallTau m τ| ≤
      (kendallBinWeight (m i₀ + 1) * δτ +
        2 * (kendallBinWeight (m i₀ + 1) - kendallBinWeight (m i₀))) *
        Real.sqrt (2 / ((∑ j : Fin k, m j : ℕ) : ℝ)) := by
  let m' : Fin k → ℕ := Function.update m i₀ (m i₀ + 1)
  let W : ℝ := ∑ j : Fin k, kendallBinWeight (m j)
  let W' : ℝ := ∑ j : Fin k, kendallBinWeight (m' j)
  let A : ℝ := ∑ j : Fin k, kendallBinWeight (m j) * τ j
  let A' : ℝ := ∑ j : Fin k, kendallBinWeight (m' j) * τ' j
  let dw : ℝ := kendallBinWeight (m i₀ + 1) - kendallBinWeight (m i₀)
  have hdw_nonneg : 0 ≤ dw := sub_nonneg.mpr (kendallBinWeight_mono (Nat.le_succ (m i₀)))
  have hm'_ge : ∀ j, 2 ≤ m' j := fun j ↦ by
    by_cases hj : j = i₀
    · subst hj
      simp only [m', Function.update_self]
      exact le_trans (hm j) (Nat.le_succ _)
    · simp only [m', Function.update_of_ne hj]
      exact hm j
  have hW'_sub : W' - W = dw := by
    dsimp only [W', W, dw]
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i₀]
    · simp [m']
    · intro j _ hj
      simp [m', hj]
    · intro hi
      exact False.elim (hi (Finset.mem_univ i₀))
  have hne_sum : 0 < ∑ j : Fin k, m j := by
    calc
      0 < m i₀ := lt_of_lt_of_le (by decide) (hm i₀)
      _ ≤ ∑ j : Fin k, m j :=
          Finset.single_le_sum (fun j _ ↦ Nat.zero_le (m j)) (Finset.mem_univ i₀)
  have hne_sum' : 0 < ∑ j : Fin k, m' j := by
    calc
      0 < m' i₀ := lt_of_lt_of_le (by decide) (hm'_ge i₀)
      _ ≤ ∑ j : Fin k, m' j :=
          Finset.single_le_sum (fun j _ ↦ Nat.zero_le (m' j)) (Finset.mem_univ i₀)
  have hW_pos : 0 < W := by
    have hN : 0 < ((∑ j : Fin k, m j : ℕ) : ℝ) := by exact_mod_cast hne_sum
    exact lt_of_lt_of_le (by positivity) (sum_kendallBinWeight_ge_half_sum hm)
  have hW'_pos : 0 < W' := by linarith
  have hW_le_W' : W ≤ W' := by linarith
  have hA'_sub : A' - A = kendallBinWeight (m i₀ + 1) * (τ' i₀ - τ i₀) + dw * τ i₀ := by
    dsimp only [A', A, dw]
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i₀]
    · simp only [m', Function.update_self]
      ring
    · intro j _ hj
      simp [m', hj, hτ_eq j hj]
    · intro hi
      exact False.elim (hi (Finset.mem_univ i₀))
  have hA'_abs : |A' - A| ≤ kendallBinWeight (m i₀ + 1) * δτ + dw := by
    rw [hA'_sub]
    calc
      |kendallBinWeight (m i₀ + 1) * (τ' i₀ - τ i₀) + dw * τ i₀|
        ≤ |kendallBinWeight (m i₀ + 1) * (τ' i₀ - τ i₀)| + |dw * τ i₀| := abs_add_le _ _
      _ = kendallBinWeight (m i₀ + 1) * |τ' i₀ - τ i₀| + dw * |τ i₀| := by
          rw [abs_mul, abs_of_nonneg (kendallBinWeight_nonneg _), abs_mul, abs_of_nonneg hdw_nonneg]
      _ ≤ kendallBinWeight (m i₀ + 1) * δτ + dw * 1 :=
          add_le_add
            (mul_le_mul_of_nonneg_left hτ_diff (kendallBinWeight_nonneg _))
            (mul_le_mul_of_nonneg_left (hτ_le i₀) hdw_nonneg)
      _ = kendallBinWeight (m i₀ + 1) * δτ + dw := by ring
  have hA_abs : |A| ≤ W := by
    calc
      |A| ≤ ∑ j : Fin k, |kendallBinWeight (m j) * τ j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin k, kendallBinWeight (m j) * |τ j| :=
          Finset.sum_congr rfl fun j _ ↦ by
            rw [abs_mul, abs_of_nonneg (kendallBinWeight_nonneg _)]
      _ ≤ ∑ j : Fin k, kendallBinWeight (m j) * 1 :=
          Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (hτ_le j) (kendallBinWeight_nonneg _)
      _ = W := by simp [W]
  have hsqrtW_pos : 0 < Real.sqrt W := Real.sqrt_pos.mpr hW_pos
  have hsqrtW'_pos : 0 < Real.sqrt W' := Real.sqrt_pos.mpr hW'_pos
  have hsqrt_le : Real.sqrt W ≤ Real.sqrt W' := Real.sqrt_le_sqrt hW_le_W'
  have hinv_diff : |(Real.sqrt W')⁻¹ - (Real.sqrt W)⁻¹| = (Real.sqrt W)⁻¹ - (Real.sqrt W')⁻¹ := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (inv_anti₀ hsqrtW_pos hsqrt_le))]
  have hW_inv_diff : W * ((Real.sqrt W)⁻¹ - (Real.sqrt W')⁻¹) ≤ dw / Real.sqrt W' := by
    have hW_sq : W = Real.sqrt W * Real.sqrt W := (Real.mul_self_sqrt hW_pos.le).symm
    have hprod : Real.sqrt W * Real.sqrt W' ≤ W' :=
      (mul_le_mul_of_nonneg_right hsqrt_le hsqrtW'_pos.le).trans_eq (Real.mul_self_sqrt hW'_pos.le)
    have halg :
        W * ((Real.sqrt W)⁻¹ - (Real.sqrt W')⁻¹) =
          (Real.sqrt W * Real.sqrt W' - W) / Real.sqrt W' := by
      have hne1 : Real.sqrt W ≠ 0 := hsqrtW_pos.ne'
      have hne2 : Real.sqrt W' ≠ 0 := hsqrtW'_pos.ne'
      nth_rw 1 [hW_sq]
      field_simp
      linarith [mul_sub (Real.sqrt W) (Real.sqrt W') (Real.sqrt W)]
    calc
      W * ((Real.sqrt W)⁻¹ - (Real.sqrt W')⁻¹)
        = (Real.sqrt W * Real.sqrt W' - W) / Real.sqrt W' := halg
      _ ≤ (W' - W) / Real.sqrt W' :=
            div_le_div_of_nonneg_right (by linarith) hsqrtW'_pos.le
      _ = dw / Real.sqrt W' := by rw [hW'_sub]
  have hdecomp : weightedKendallTau m' τ' - weightedKendallTau m τ =
      (A' - A) / Real.sqrt W' + A * ((Real.sqrt W')⁻¹ - (Real.sqrt W)⁻¹) := by
    rw [weightedKendallTau_def, weightedKendallTau_def]
    change A' / Real.sqrt W' - A / Real.sqrt W = _
    rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
    ring
  have hsum_mono : ((∑ j : Fin k, m j : ℕ) : ℝ) ≤ ((∑ j : Fin k, m' j : ℕ) : ℝ) := by
    have hnat : ∑ j : Fin k, m j ≤ ∑ j : Fin k, m' j := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      by_cases hj : j = i₀
      · subst hj; simp [m']
      · simp [m', hj]
    exact_mod_cast hnat
  have hinv_sqrt_bound :
      (Real.sqrt W')⁻¹ ≤ Real.sqrt (2 / ((∑ j : Fin k, m j : ℕ) : ℝ)) := by
    calc
      (Real.sqrt W')⁻¹
        ≤ Real.sqrt (2 / ((∑ j : Fin k, m' j : ℕ) : ℝ)) :=
          inv_sqrt_sum_kendallBinWeight_le hm'_ge hne_sum'
      _ ≤ Real.sqrt (2 / ((∑ j : Fin k, m j : ℕ) : ℝ)) := by
          refine Real.sqrt_le_sqrt ?_
          have hN_pos : 0 < ((∑ j : Fin k, m j : ℕ) : ℝ) := by exact_mod_cast hne_sum
          exact div_le_div_of_nonneg_left (by norm_num) hN_pos hsum_mono
  have hnum_nonneg : 0 ≤ kendallBinWeight (m i₀ + 1) * δτ + 2 * dw := by
    have hδ_nonneg : 0 ≤ δτ := le_trans (abs_nonneg _) hτ_diff
    exact add_nonneg (mul_nonneg (kendallBinWeight_nonneg _) hδ_nonneg)
      (mul_nonneg (by norm_num) hdw_nonneg)
  rw [hdecomp]
  calc
    |(A' - A) / Real.sqrt W' + A * ((Real.sqrt W')⁻¹ - (Real.sqrt W)⁻¹)|
      ≤ |(A' - A) / Real.sqrt W'| + |A * ((Real.sqrt W')⁻¹ - (Real.sqrt W)⁻¹)| :=
        abs_add_le _ _
    _ = |A' - A| / Real.sqrt W' + |A| * |(Real.sqrt W')⁻¹ - (Real.sqrt W)⁻¹| := by
        rw [abs_div, abs_of_pos hsqrtW'_pos, abs_mul]
    _ = |A' - A| / Real.sqrt W' + |A| * ((Real.sqrt W)⁻¹ - (Real.sqrt W')⁻¹) := by
        rw [hinv_diff]
    _ ≤ (kendallBinWeight (m i₀ + 1) * δτ + dw) / Real.sqrt W' +
          W * ((Real.sqrt W)⁻¹ - (Real.sqrt W')⁻¹) :=
        add_le_add
          (div_le_div_of_nonneg_right hA'_abs hsqrtW'_pos.le)
          (mul_le_mul_of_nonneg_right hA_abs (sub_nonneg.mpr (inv_anti₀ hsqrtW_pos hsqrt_le)))
    _ ≤ (kendallBinWeight (m i₀ + 1) * δτ + dw) / Real.sqrt W' + dw / Real.sqrt W' :=
        add_le_add_right hW_inv_diff _
    _ = (kendallBinWeight (m i₀ + 1) * δτ + 2 * dw) * (Real.sqrt W')⁻¹ := by
        rw [← add_div, div_eq_mul_inv]
        ring
    _ ≤ (kendallBinWeight (m i₀ + 1) * δτ + 2 * dw) *
          Real.sqrt (2 / ((∑ j : Fin k, m j : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hinv_sqrt_bound hnum_nonneg

/-- **`p`-value insertion sensitivity for stratified weighted Kendall's `τ` (Appendix B,
`main.tex:537–543`)**:
composing `weightedKendallTau_insert_sensitivity_le` with the Gaussian CDF Lipschitz bound
`abs_stdGaussianCDF_sub_le`. -/
theorem weightedKendallTauPValue_insert_sensitivity_le {k : ℕ} {m : Fin k → ℕ}
    (hm : ∀ j, 2 ≤ m j) (i₀ : Fin k) {τ τ' : Fin k → ℝ} {δτ : ℝ}
    (hτ_le : ∀ j, |τ j| ≤ 1)
    (hτ_eq : ∀ j, j ≠ i₀ → τ' j = τ j)
    (hτ_diff : |τ' i₀ - τ i₀| ≤ δτ) :
    |weightedKendallTauPValue (Function.update m i₀ (m i₀ + 1)) τ' -
        weightedKendallTauPValue m τ| ≤
      (Real.sqrt (2 * Real.pi))⁻¹ *
        ((kendallBinWeight (m i₀ + 1) * δτ +
          2 * (kendallBinWeight (m i₀ + 1) - kendallBinWeight (m i₀))) *
          Real.sqrt (2 / ((∑ j : Fin k, m j : ℕ) : ℝ))) := by
  rw [weightedKendallTauPValue_def, weightedKendallTauPValue_def]
  calc
    |stdGaussianCDF (weightedKendallTau (Function.update m i₀ (m i₀ + 1)) τ') -
        stdGaussianCDF (weightedKendallTau m τ)|
      ≤ (Real.sqrt (2 * Real.pi))⁻¹ *
          |weightedKendallTau (Function.update m i₀ (m i₀ + 1)) τ' - weightedKendallTau m τ| :=
        abs_stdGaussianCDF_sub_le _ _
    _ ≤ (Real.sqrt (2 * Real.pi))⁻¹ *
          ((kendallBinWeight (m i₀ + 1) * δτ +
            2 * (kendallBinWeight (m i₀ + 1) - kendallBinWeight (m i₀))) *
            Real.sqrt (2 / ((∑ j : Fin k, m j : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left
          (weightedKendallTau_insert_sensitivity_le hm i₀ hτ_le hτ_eq hτ_diff)
          (inv_nonneg.mpr (Real.sqrt_nonneg _))

/-- **Explicit `C / √n` single-user insertion sensitivity for stratified weighted Kendall's `τ`
`p`-value (`main.tex:216` and Appendix B, `main.tex:538–543`)**:
specializing `weightedKendallTauPValue_insert_sensitivity_le` to `δτ = 4 / (m i₀ + 1)` yields the
explicit `O(n⁻¹/²)` bound `(27 / (2 √π)) / √n`. -/
theorem weightedKendallTauPValue_insert_sensitivity_le_div_sqrt {k : ℕ} {m : Fin k → ℕ}
    (hm : ∀ j, 2 ≤ m j) (i₀ : Fin k) {τ τ' : Fin k → ℝ}
    (hτ_le : ∀ j, |τ j| ≤ 1) (hτ_eq : ∀ j, j ≠ i₀ → τ' j = τ j)
    (hτ_diff : |τ' i₀ - τ i₀| ≤ 4 / ((m i₀ : ℝ) + 1)) :
    |weightedKendallTauPValue (Function.update m i₀ (m i₀ + 1)) τ' -
        weightedKendallTauPValue m τ| ≤
      (27 / (2 * Real.sqrt Real.pi)) / Real.sqrt ((∑ j : Fin k, m j : ℕ) : ℝ) := by
  have h1 : kendallBinWeight (m i₀ + 1) * (4 / ((m i₀ : ℝ) + 1)) ≤ 9 := by
    rw [kendallBinWeight_def]; push_cast
    rw [div_mul_div_comm, div_le_iff₀ (by positivity)]
    nlinarith
  have h2 : kendallBinWeight (m i₀ + 1) - kendallBinWeight (m i₀) ≤ 9 / 4 := by
    rw [kendallBinWeight_succ_sub, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hN_pos : 0 < ((∑ j : Fin k, m j : ℕ) : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (lt_of_lt_of_le (by decide) (hm i₀))
      (Finset.single_le_sum (fun j _ ↦ Nat.zero_le (m j)) (Finset.mem_univ i₀))
  refine (weightedKendallTauPValue_insert_sensitivity_le hm i₀ hτ_le hτ_eq hτ_diff).trans ?_
  calc
    (Real.sqrt (2 * Real.pi))⁻¹ * ((kendallBinWeight (m i₀ + 1) * (4 / ((m i₀ : ℝ) + 1)) +
        2 * (kendallBinWeight (m i₀ + 1) - kendallBinWeight (m i₀))) *
        Real.sqrt (2 / ((∑ j : Fin k, m j : ℕ) : ℝ)))
      ≤ (Real.sqrt (2 * Real.pi))⁻¹ * ((27 / 2) * Real.sqrt (2 / ((∑ j : Fin k, m j : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
          (inv_nonneg.mpr (Real.sqrt_nonneg _))
    _ = (27 / (2 * Real.sqrt Real.pi)) / Real.sqrt ((∑ j : Fin k, m j : ℕ) : ℝ) := by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_div (by norm_num)]
        field_simp

end WeightedKendallSensitivity

section KendallAsymptoticNormality

open Filter

/-- Vector-indexed pairwise concordance kernel `y ↦ concordanceKernel (y 0) (y 1)` on
`Fin 2 → ℝ × ℝ`, matching the signature of `ProbabilityTheory.orderedUStatistic`. -/
noncomputable def kendallKernelVec (y : Fin 2 → ℝ × ℝ) : ℝ :=
  concordanceKernel (y 0) (y 1)

lemma kendallKernelVec_def (y : Fin 2 → ℝ × ℝ) :
    kendallKernelVec y = concordanceKernel (y 0) (y 1) := by rfl

/-- `kendallKernelVec` is symmetric under coordinate permutations of `Fin 2`. -/
theorem isSymmetricKernel_kendallKernelVec : IsSymmetricKernel kendallKernelVec := by
  intro e y
  rw [kendallKernelVec_def, kendallKernelVec_def]
  have hne : e 0 ≠ e 1 := e.injective.ne (by decide)
  have h2 (x : Fin 2) : x = 0 ∨ x = 1 := by fin_cases x <;> simp
  rcases h2 (e 0) with h0 | h0 <;> rcases h2 (e 1) with h1 | h1
  · exact False.elim (hne (h0.trans h1.symm))
  · simp [h0, h1]
  · simp [h0, h1, concordanceKernel_comm]
  · exact False.elim (hne (h0.trans h1.symm))

/-- Joint Borel measurability of `kendallKernelVec` on `Fin 2 → ℝ × ℝ`. -/
theorem measurable_kendallKernelVec : Measurable kendallKernelVec := by
  rw [funext kendallKernelVec_def]
  exact measurable_concordanceKernel.comp (f := fun y : Fin 2 → ℝ × ℝ ↦ (y 0, y 1))
    ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1))

/-- `kendallKernelVec` belongs to `L²(π^{\otimes 2})` for any probability measure `π` on
`ℝ × ℝ`. -/
theorem memLp_two_kendallKernelVec (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π] :
    MemLp kendallKernelVec 2 (Measure.pi fun _ : Fin 2 ↦ π) :=
  MemLp.of_bound measurable_kendallKernelVec.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun y ↦
      (Real.norm_eq_abs _).trans_le (abs_concordanceKernel_le_one (y 0) (y 1)))

/-- For every `n : ℕ`, `kendallUStat z` coincides with `orderedUStatistic kendallKernelVec z`. -/
theorem kendallUStat_eq_orderedUStatistic {n : ℕ} (z : Fin n → ℝ × ℝ) :
    kendallUStat z = orderedUStatistic kendallKernelVec z := by
  rcases n with _ | _ | n
  · simp [kendallUStat_def]
  · simp [kendallUStat_def]
  · let m := n + 2
    let D : Finset (Fin m × Fin m) :=
      Finset.univ.filter (fun p : Fin m × Fin m ↦ p.1 ≠ p.2)
    let eEquiv : (Fin 2 ↪ Fin m) ≃ D :=
      { toFun := fun e ↦
          ⟨(e 0, e 1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.injective.ne (by decide)⟩⟩
        invFun := fun p ↦
          ⟨fun i ↦ if i = 0 then p.1.1 else p.1.2, fun i j hij ↦ by
            have hp : p.1.1 ≠ p.1.2 := (Finset.mem_filter.mp p.2).2
            fin_cases i <;> fin_cases j <;> simp_all [hp.symm]⟩
        left_inv := fun e ↦ by
          ext i
          fin_cases i <;> rfl
        right_inv := fun p ↦ by
          ext <;> rfl }
    have hcard :
        (Fintype.card (Fin 2 ↪ Fin m) : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := by
      rw [Fintype.card_congr eEquiv, Fintype.card_coe]
      exact offDiagFin_card_real m
    have hsum :
        ∑ e : Fin 2 ↪ Fin m, kendallKernelVec (z ∘ e) =
          ∑ p ∈ D, concordanceKernel (z p.1) (z p.2) := by
      have hcongr :
          ∑ e : Fin 2 ↪ Fin m, kendallKernelVec (z ∘ e) =
            ∑ e : Fin 2 ↪ Fin m, concordanceKernel (z (eEquiv e).1.1) (z (eEquiv e).1.2) :=
        Fintype.sum_congr _ _ fun e ↦ by simp [kendallKernelVec_def, eEquiv]
      rw [hcongr, Fintype.sum_equiv eEquiv _
        (fun p : D ↦ concordanceKernel (z p.1.1) (z p.1.2)) (fun _ ↦ rfl)]
      exact Finset.sum_coe_sort D (fun p : Fin m × Fin m ↦ concordanceKernel (z p.1) (z p.2))
    rw [kendallUStat_def, orderedUStatistic_def, smul_eq_mul, hcard, hsum]

/-- The U-statistic expectation `uStatMean π kendallKernelVec` equals population `kendallTau π`. -/
theorem uStatMean_kendallKernelVec (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π] :
    uStatMean π kendallKernelVec = kendallTau π := by
  rw [uStatMean_def, kendallTau_eq_integral]
  exact (measurePreserving_finTwoArrow π).integral_comp'
    (g := fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ concordanceKernel p.1 p.2)

/-- **Hoeffding Asymptotic Normality of Kendall's `τ` (Appendix B, `main.tex:508`)**:
for any planar probability measure `π` on `ℝ × ℝ`, `√n (kendallUStat z - kendallTau π)` converges
in distribution under `π^{\otimes n}` to `𝒩(0, 4 Var_π(g₁))`. -/
theorem tendstoInDistribution_kendallUStat (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π] :
    TendstoInDistribution
      (fun (n : ℕ) (z : Fin n → ℝ × ℝ) ↦ √(n : ℝ) * (kendallUStat z - kendallTau π))
      atTop (id : ℝ → ℝ) (fun n ↦ Measure.pi fun _ : Fin n ↦ π)
      (gaussianReal 0 (NNReal.mk (4 * Var[uStatProj1 π kendallKernelVec; π])
        (mul_nonneg (by norm_num) (variance_nonneg _ _)))) := by
  have hclt := tendstoInDistribution_orderedUStatistic (μ := π) (r := 1)
    isSymmetricKernel_kendallKernelVec (memLp_two_kendallKernelVec π)
  simp only [Nat.cast_one] at hclt
  have hfun :
      (fun (n : ℕ) (z : Fin n → ℝ × ℝ) ↦ √(n : ℝ) * (kendallUStat z - kendallTau π)) =
        fun (n : ℕ) (z : Fin n → ℝ × ℝ) ↦
          √(n : ℝ) * (orderedUStatistic kendallKernelVec z - uStatMean π kendallKernelVec) := by
    funext n z
    rw [kendallUStat_eq_orderedUStatistic z, uStatMean_kendallKernelVec π]
  have hvar :
      NNReal.mk (((1 + 1 : ℝ) ^ 2) * Var[uStatProj1 π kendallKernelVec; π])
          (mul_nonneg (sq_nonneg _) (variance_nonneg _ _)) =
        NNReal.mk (4 * Var[uStatProj1 π kendallKernelVec; π])
          (mul_nonneg (by norm_num) (variance_nonneg _ _)) :=
    NNReal.coe_injective (by simp only [NNReal.coe_mk]; ring)
  rw [hfun, ← hvar]
  exact hclt

private lemma hasLaw_finset_sum_gaussianReal_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k : ℕ} {v : Fin k → NNReal} {Y : Fin k → Ω → ℝ}
    (hind : iIndepFun Y P) (hlaw : ∀ j : Fin k, HasLaw (Y j) (gaussianReal 0 (v j)) P)
    (s : Finset (Fin k)) :
    HasLaw (fun ω ↦ ∑ j ∈ s, Y j ω) (gaussianReal 0 (∑ j ∈ s, v j)) P := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨aemeasurable_const, ?_⟩
    simp [gaussianReal_zero_var]
  | insert i s hi ih =>
    have hsum_fn : (∑ j ∈ s, Y j) = fun ω ↦ ∑ j ∈ s, Y j ω := by
      ext ω
      exact Finset.sum_apply ω s Y
    have hind_is : IndepFun (Y i) (fun ω ↦ ∑ j ∈ s, Y j ω) P :=
      hsum_fn ▸ (iIndepFun.indepFun_finsetSum_of_notMem₀ hind
        (fun j ↦ (hlaw j).aemeasurable) hi).symm
    have hsum := gaussianReal_add_gaussianReal_of_indepFun hind_is (hlaw i) ih
    have hfun : (fun ω ↦ ∑ j ∈ insert i s, Y j ω) = fun ω ↦ Y i ω + ∑ j ∈ s, Y j ω := by
      ext ω
      exact Finset.sum_insert hi
    refine ⟨?_, ?_⟩
    · rw [hfun]
      exact (hlaw i).aemeasurable.add ih.aemeasurable
    · rw [hfun, Finset.sum_insert hi, ← zero_add (0 : ℝ)]
      exact hsum

/-- **Stratified Weighted Sum of Independent Gaussians (`main.tex:516`)**:
for `k > 0` independent bin statistics `T_j ~ 𝒩(0, (w j)⁻¹)` with `w j > 0`, the weighted sum
`(∑ j, w j * T j) / √(∑ j, w j)` follows the standard normal distribution `gaussianReal 0 1`. -/
theorem hasLaw_weightedSum_gaussianReal
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k : ℕ} (hk : 0 < k) {w : Fin k → ℝ} (hw : ∀ j, 0 < w j)
    {T : Fin k → Ω → ℝ} (hind : iIndepFun T P)
    (hT : ∀ j, HasLaw (T j) (gaussianReal 0 (NNReal.mk (w j)⁻¹ (inv_nonneg.mpr (hw j).le))) P) :
    HasLaw (fun ω ↦ (∑ j : Fin k, w j * T j ω) / Real.sqrt (∑ j : Fin k, w j))
      (gaussianReal 0 1) P := by
  let v : Fin k → NNReal := fun j ↦ NNReal.mk (w j) (hw j).le
  let Y : Fin k → Ω → ℝ := fun j ω ↦ w j * T j ω
  have hY_law : ∀ j : Fin k, HasLaw (Y j) (gaussianReal 0 (v j)) P := by
    intro j
    have hmul := gaussianReal_const_mul (hT j) (w j)
    have hmean : w j * 0 = 0 := mul_zero _
    have hvar :
        NNReal.mk ((w j) ^ 2) (sq_nonneg _) *
            NNReal.mk (w j)⁻¹ (inv_nonneg.mpr (hw j).le) = v j :=
      NNReal.coe_injective (by simp [v, sq, mul_assoc, mul_inv_cancel₀ (hw j).ne'])
    simpa only [Y, hmean, hvar] using hmul
  have hindY : iIndepFun Y P :=
    hind.comp (fun j x ↦ w j * x) (fun j ↦ measurable_const.mul measurable_id)
  have hsum_law := hasLaw_finset_sum_gaussianReal_zero hindY hY_law Finset.univ
  have hW_pos : 0 < ∑ j : Fin k, w j :=
    lt_of_lt_of_le (hw (⟨0, hk⟩ : Fin k))
      (Finset.single_le_sum (fun j _ ↦ (hw j).le) (Finset.mem_univ (⟨0, hk⟩ : Fin k)))
  have hdiv := gaussianReal_div_const hsum_law (Real.sqrt (∑ j : Fin k, w j))
  have hvar_one :
      (∑ j : Fin k, v j) / NNReal.mk (Real.sqrt (∑ j : Fin k, w j) ^ 2) (sq_nonneg _) = 1 :=
    NNReal.coe_injective <| by
      simp [v, Real.sq_sqrt hW_pos.le, div_self hW_pos.ne']
  simpa only [Y, zero_div, hvar_one] using hdiv

/-- Product-space (`Measure.pi`) version of `hasLaw_weightedSum_gaussianReal` (`main.tex:516`). -/
theorem hasLaw_weightedSum_pi_gaussianReal
    {k : ℕ} (hk : 0 < k) {w : Fin k → ℝ} (hw : ∀ j, 0 < w j) :
    HasLaw (fun x : Fin k → ℝ ↦ (∑ j : Fin k, w j * x j) / Real.sqrt (∑ j : Fin k, w j))
      (gaussianReal 0 1)
      (Measure.pi fun j : Fin k ↦
        gaussianReal 0 (NNReal.mk (w j)⁻¹ (inv_nonneg.mpr (hw j).le))) :=
  hasLaw_weightedSum_gaussianReal hk hw (iIndepFun_pi (fun _ ↦ aemeasurable_id))
    (fun j ↦ by
      simpa [Function.eval] using
        (measurePreserving_eval
          (fun i : Fin k ↦ gaussianReal 0 (NNReal.mk (w i)⁻¹ (inv_nonneg.mpr (hw i).le))) j).hasLaw)

/-- **Stratified Weighted Kendall's `τ` Standard Normal Distribution (Appendix B, `main.tex:516`)**:
when `k > 0` bins of sizes `m j ≥ 2` yield independent bin statistics
`T j ~ 𝒩(0, (kendallBinWeight (m j))⁻¹)`, the stratified statistic
`weightedKendallTau m (fun j ↦ T j ω)` has standard normal law `gaussianReal 0 1`. -/
theorem hasLaw_weightedKendallTau_gaussianReal
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k : ℕ} (hk : 0 < k) {m : Fin k → ℕ} (hm : ∀ j, 2 ≤ m j)
    {T : Fin k → Ω → ℝ} (hind : iIndepFun T P)
    (hT : ∀ j, HasLaw (T j)
      (gaussianReal 0 (NNReal.mk (kendallBinWeight (m j))⁻¹
        (inv_nonneg.mpr (kendallBinWeight_pos (hm j)).le))) P) :
    HasLaw (fun ω ↦ weightedKendallTau m (fun j ↦ T j ω)) (gaussianReal 0 1) P := by
  simpa only [weightedKendallTau_def] using
    hasLaw_weightedSum_gaussianReal hk (fun j ↦ kendallBinWeight_pos (hm j)) hind hT

end KendallAsymptoticNormality

end

end Papers.arxiv_2409_19060
