module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Unique Subedi, Ambuj Tewari, "Controlling
   Statistical, Discretization, and Truncation Errors in Learning Fourier Linear Operators",
   arXiv:2408.09004 (v2), https://arxiv.org/abs/2408.09004v2. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_09004.TechnicalLemmas

import PaperLib.Analysis.BanachLocalTheory.Khintchine
import PaperLib.Probability.EmpiricalProcess.Basic
import PaperLib.Probability.EmpiricalProcess.Symmetrization
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Truncation-Free Rademacher Symmetrization and Statistical Error Bounds

Appendix D.3 of `arXiv:2408.09004v2`: Borel integrability and truncation-free $O(n^{-1/2})$ upper
bounds for empirical supremum statistical errors over the full Fourier operator class $\mathcal{T}$
(`fourierOpClass d C`) and the truncated class $\mathcal{T}_K$ (`truncatedFourierOpClass d K C`),
via countable rational-mode approximation, Gini--Vapnik--Chervonenkis Rademacher symmetrization,
Parseval modewise expansion, Khintchine's inequality, and the repaired lattice sum bound.

## Main declarations

* `Papers.arxiv_2408_09004.statSupFull`, `Papers.arxiv_2408_09004.statSupFull_def`,
  `Papers.arxiv_2408_09004.statSupTrunc`, `Papers.arxiv_2408_09004.statSupTrunc_def`:
  full-class and $K$-truncated empirical risk supremum discrepancies.
* `Papers.arxiv_2408_09004.abs_popRisk_sub_empRisk_le_statSupFull`,
  `Papers.arxiv_2408_09004.abs_popRisk_sub_empRisk_le_statSupTrunc`,
  `Papers.arxiv_2408_09004.statSupTrunc_le_statSupFull`: pointwise bounds and monotonicity.
* `Papers.arxiv_2408_09004.statRademacherSup`, `Papers.arxiv_2408_09004.statRademacherSup_def`,
  `Papers.arxiv_2408_09004.stat_lattice_ratio_le_one_third`,
  `Papers.arxiv_2408_09004.expect_statRademacherSup_le`: empirical Rademacher supremum over
  $\mathcal{T}$ and its deterministic $O(n^{-1/2})$ bound on the Sobolev $B$-ball.
* `Papers.arxiv_2408_09004.integrable_statSupTrunc`,
  `Papers.arxiv_2408_09004.integrable_statSupFull`,
  `Papers.arxiv_2408_09004.integral_statSupFull_le`,
  `Papers.arxiv_2408_09004.statistical_error_full_sup_le`,
  `Papers.arxiv_2408_09004.statistical_error_sup_le`: product-measure integrability and the
  $K$-free bound $3 \mathbb{E}[\sup |r(T) - \widehat{r}(T)|] \le 8 B^2 (C + 1)^2 / \sqrt{n}$.

## Source correspondence

* `main.tex` (`arXiv:2408.09004v2`), Appendix D.3 (`1011-1086`).

## Formalization Notes

In `arXiv:2408.09004v2`, Appendix D.3 (`main.tex:1066-1085`), substituting the repaired lattice
sum bound $(3^d - 1)\pi^2 / 6$ from `lemma7_lattice_sum_repaired` in place of $\pi^2 \cdot 3^{d-2}$
yields $(3^d - 1)\pi^2 / (6 (2\pi)^{2s}) \le \pi / 12 < 1 / 3$ for all $d, s \in \mathbb{N}$ with
$d / 2 < s$ (`stat_lattice_ratio_le_one_third`). Since $3 \cdot 2 \cdot (1 + 1 / 3) = 8$, the
stated statistical error bound $8 B^2 (C + 1)^2 / \sqrt{n}$ (`main.tex:1085`) holds unchanged.
-/

public section
noncomputable section
namespace Papers.arxiv_2408_09004

open Complex Filter Finset MeasureTheory ProbabilityTheory Set Topology UnitAddTorus
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace Real

/-! ### 1. Statistical Supremum Functionals and Clamped Sobolev-Ball Losses -/

private abbrev SobPair (d s : ℕ) : Type := SobolevTorus d s × SobolevTorus d s

/-- Full-class statistical supremum discrepancy $\sup_{T \in \mathcal{T}} |r(T) - \widehat{r}(T)|$
(`main.tex:1012`). -/
def statSupFull (d s n : ℕ) (C : ℝ) (μ : Measure (SobolevTorus d s × SobolevTorus d s))
    (S : Fin n → SobolevTorus d s × SobolevTorus d s) : ℝ :=
  sSup ((fun T : FourierOp d ↦ |popRisk μ T - empRisk S T|) '' fourierOpClass d C)

/-- Definitional expansion of `statSupFull`. -/
theorem statSupFull_def (d s n : ℕ) (C : ℝ) (μ : Measure (SobolevTorus d s × SobolevTorus d s))
    (S : Fin n → SobolevTorus d s × SobolevTorus d s) : statSupFull d s n C μ S =
    sSup ((fun T : FourierOp d ↦ |popRisk μ T - empRisk S T|) '' fourierOpClass d C) := by rfl

/-- Truncated-class statistical supremum discrepancy
$\sup_{T \in \mathcal{T}_K} |r(T) - \widehat{r}(T)|$ (`main.tex:1011`). -/
def statSupTrunc (d s n K : ℕ) (C : ℝ) (μ : Measure (SobolevTorus d s × SobolevTorus d s))
    (S : Fin n → SobolevTorus d s × SobolevTorus d s) : ℝ :=
  sSup ((fun T : FourierOp d ↦ |popRisk μ T - empRisk S T|) '' truncatedFourierOpClass d K C)

/-- Definitional expansion of `statSupTrunc`. -/
theorem statSupTrunc_def (d s n K : ℕ) (C : ℝ) (μ : Measure (SobolevTorus d s × SobolevTorus d s))
    (S : Fin n → SobolevTorus d s × SobolevTorus d s) : statSupTrunc d s n K C μ S =
    sSup ((fun T : FourierOp d ↦ |popRisk μ T - empRisk S T|) ''
      truncatedFourierOpClass d K C) := by rfl

/-- Nonnegativity of `statSupFull`. -/
theorem statSupFull_nonneg (d s n : ℕ) (C : ℝ) (μ : Measure (SobolevTorus d s × SobolevTorus d s))
    (S : Fin n → SobolevTorus d s × SobolevTorus d s) : 0 ≤ statSupFull d s n C μ S :=
  Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ abs_nonneg _

/-- Nonnegativity of `statSupTrunc`. -/
theorem statSupTrunc_nonneg (d s n K : ℕ) (C : ℝ)
    (μ : Measure (SobolevTorus d s × SobolevTorus d s))
    (S : Fin n → SobolevTorus d s × SobolevTorus d s) : 0 ≤ statSupTrunc d s n K C μ S :=
  Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ abs_nonneg _

private def sobolevBallPair (d s : ℕ) (B : ℝ) : Set (SobPair d s) := {p | ‖p.1‖ ≤ B ∧ ‖p.2‖ ≤ B}
private def singleLoss {d s : ℕ} (T : FourierOp d) (q : SobPair d s) : ℝ :=
  ‖T q.1.toL2 - realToComplexL2 q.2.toL2‖ ^ 2
private def clampedLoss (d s : ℕ) (B : ℝ) (T : FourierOp d) (p : SobPair d s) : ℝ :=
  (sobolevBallPair d s B).indicator (singleLoss T) p

private theorem measurable_clampedLoss {d s : ℕ} (B : ℝ) (T : FourierOp d) :
    Measurable (clampedLoss d s B T) := by
  have hball : MeasurableSet (sobolevBallPair d s B) :=
    ((isClosed_le continuous_norm continuous_const).measurableSet.preimage measurable_fst).inter
      ((isClosed_le continuous_norm continuous_const).measurableSet.preimage measurable_snd)
  have h1 : Continuous fun q : SobPair d s ↦ T q.1.toL2 := by
    rw [show (fun q : SobPair d s ↦ T q.1.toL2) = fun q ↦ T (SobolevTorus.toL2CLM q.1) by
      ext q; simp]
    exact T.continuous.comp (SobolevTorus.toL2CLM.continuous.comp continuous_fst)
  have h2 : Continuous fun q : SobPair d s ↦ realToComplexL2 q.2.toL2 := by
    rw [show (fun q : SobPair d s ↦ realToComplexL2 q.2.toL2) =
      fun q ↦ realToComplexCLM (SobolevTorus.toL2CLM q.2) by ext q; simp]
    exact realToComplexCLM.continuous.comp (SobolevTorus.toL2CLM.continuous.comp continuous_snd)
  exact ((h1.sub h2).norm.pow 2).measurable.indicator hball

private theorem norm_fourierOpClass_le {d : ℕ} {C : ℝ} (hC : 0 ≤ C) {T : FourierOp d}
    (hT : T ∈ fourierOpClass d C) : ‖T‖ ≤ C := by
  rcases mem_fourierOpClass_iff.1 hT with ⟨lam, hlam, hbound, rfl⟩
  exact norm_fourierLinearOp_le lam hlam hC hbound
private theorem norm_residual_le {d s : ℕ} {C : ℝ} (hC : 0 ≤ C) {T : FourierOp d} (hT : ‖T‖ ≤ C)
    (q : SobPair d s) : ‖T q.1.toL2 - realToComplexL2 q.2.toL2‖ ≤ C * ‖q.1‖ + ‖q.2‖ := by
  refine (norm_sub_le _ _).trans ?_; rw [realToComplexL2.norm_map]
  exact add_le_add ((T.le_opNorm _).trans (mul_le_mul hT q.1.norm_toL2_le (norm_nonneg _) hC))
    q.2.norm_toL2_le
private theorem abs_clampedLoss_le {d s : ℕ} {C : ℝ} (B : ℝ) (hC : 0 ≤ C) {T : FourierOp d}
    (hT : T ∈ fourierOpClass d C) (p : SobPair d s) :
    |clampedLoss d s B T p| ≤ ((C + 1) * B) ^ 2 := by
  unfold clampedLoss; by_cases hp : p ∈ sobolevBallPair d s B
  · rw [Set.indicator_of_mem hp, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_residual_le hC (norm_fourierOpClass_le hC hT)
      p).trans (by linarith [mul_le_mul_of_nonneg_left hp.1 hC, hp.2])) 2
  · rw [Set.indicator_of_notMem hp, abs_zero]; exact sq_nonneg _
private theorem integrable_clampedLoss {d s : ℕ} {C B : ℝ} {μ : Measure (SobPair d s)}
    [IsProbabilityMeasure μ] (hC : 0 ≤ C) {T : FourierOp d} (hT : T ∈ fourierOpClass d C) :
    Integrable (clampedLoss d s B T) μ :=
  Integrable.of_bound (measurable_clampedLoss B T).aestronglyMeasurable (((C + 1) * B) ^ 2)
    (ae_of_all μ fun p ↦ (Real.norm_eq_abs _).trans_le (abs_clampedLoss_le B hC hT p))
private theorem integral_clampedLoss_eq_popRisk {d s : ℕ} {B : ℝ} {μ : Measure (SobPair d s)}
    (hμ : ∀ᵐ p ∂μ, ‖p.1‖ ≤ B ∧ ‖p.2‖ ≤ B) (T : FourierOp d) :
    ∫ p, clampedLoss d s B T p ∂μ = popRisk μ T := by
  rw [popRisk_def]; exact integral_congr_ae (hμ.mono fun p hp ↦ Set.indicator_of_mem hp _)
private theorem ae_pi_mem_sobolevBallPair {d s n : ℕ} {B : ℝ} {μ : Measure (SobPair d s)}
    [IsProbabilityMeasure μ] (hμ : ∀ᵐ p ∂μ, ‖p.1‖ ≤ B ∧ ‖p.2‖ ≤ B) :
    ∀ᵐ S ∂Measure.pi (fun _ : Fin n ↦ μ), ∀ i : Fin n, S i ∈ sobolevBallPair d s B := by
  rw [ae_all_iff]; exact fun i ↦ ae_of_ae_map (measurable_pi_apply i).aemeasurable
    ((measurePreserving_eval (fun _ : Fin n ↦ μ) i).map_eq.symm ▸ hμ)

/-- Boundedness above of `|popRisk μ T - empRisk S T|` over `fourierOpClass d C`. -/
theorem bddAbove_statSupFull {d s n : ℕ} {C B : ℝ}
    {μ : Measure (SobolevTorus d s × SobolevTorus d s)} [IsProbabilityMeasure μ] (hC : 0 ≤ C)
    (hμ : ∀ᵐ p ∂μ, ‖p.1‖ ≤ B ∧ ‖p.2‖ ≤ B) (S : Fin n → SobolevTorus d s × SobolevTorus d s) :
    BddAbove ((fun T : FourierOp d ↦ |popRisk μ T - empRisk S T|) '' fourierOpClass d C) := by
  refine ⟨((C + 1) * B) ^ 2 + (n : ℝ)⁻¹ * ∑ i : Fin n, (C * ‖(S i).1‖ + ‖(S i).2‖) ^ 2, ?_⟩
  rintro _ ⟨T, hT, rfl⟩
  have hpB : popRisk μ T ≤ ((C + 1) * B) ^ 2 := by
    rw [← integral_clampedLoss_eq_popRisk hμ T]
    exact (integral_mono (integrable_clampedLoss hC hT) (integrable_const _) fun p ↦
      (le_abs_self _).trans (abs_clampedLoss_le B hC hT p)).trans_eq (by simp)
  have he0 : 0 ≤ empRisk S T := by
    rw [empRisk_def]; exact mul_nonneg (by positivity) (sum_nonneg fun _ _ ↦ sq_nonneg _)
  have heB : empRisk S T ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, (C * ‖(S i).1‖ + ‖(S i).2‖) ^ 2 := by
    rw [empRisk_def]; exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ ↦ pow_le_pow_left₀
      (norm_nonneg _) (norm_residual_le hC (norm_fourierOpClass_le hC hT) (S i)) 2) (by positivity)
  exact abs_sub_le_iff.2 ⟨by linarith [popRisk_nonneg μ T], by linarith [popRisk_nonneg μ T]⟩

/-- Boundedness above of `|popRisk μ T - empRisk S T|` over `truncatedFourierOpClass d K C`. -/
theorem bddAbove_statSupTrunc {d s n K : ℕ} {C B : ℝ}
    {μ : Measure (SobolevTorus d s × SobolevTorus d s)} [IsProbabilityMeasure μ] (hC : 0 ≤ C)
    (hμ : ∀ᵐ p ∂μ, ‖p.1‖ ≤ B ∧ ‖p.2‖ ≤ B) (S : Fin n → SobolevTorus d s × SobolevTorus d s) :
    BddAbove
      ((fun T : FourierOp d ↦ |popRisk μ T - empRisk S T|) '' truncatedFourierOpClass d K C) :=
  (bddAbove_statSupFull hC hμ S).mono
    (image_mono (truncatedFourierOpClass_subset_fourierOpClass hC))

/-- Pointwise bound `|popRisk μ T - empRisk S T| ≤ statSupFull d s n C μ S` for `T ∈ 𝒯`. -/
theorem abs_popRisk_sub_empRisk_le_statSupFull {d s n : ℕ} {C B : ℝ}
    {μ : Measure (SobolevTorus d s × SobolevTorus d s)} [IsProbabilityMeasure μ] (hC : 0 ≤ C)
    (hμ : ∀ᵐ p ∂μ, ‖p.1‖ ≤ B ∧ ‖p.2‖ ≤ B) (S : Fin n → SobolevTorus d s × SobolevTorus d s)
    {T : FourierOp d} (hT : T ∈ fourierOpClass d C) :
    |popRisk μ T - empRisk S T| ≤ statSupFull d s n C μ S :=
  le_csSup (bddAbove_statSupFull hC hμ S) ⟨T, hT, rfl⟩

/-- Pointwise bound `|popRisk μ T - empRisk S T| ≤ statSupTrunc d s n K C μ S` for `T ∈ 𝒯_K`. -/
theorem abs_popRisk_sub_empRisk_le_statSupTrunc {d s n K : ℕ} {C B : ℝ}
    {μ : Measure (SobolevTorus d s × SobolevTorus d s)} [IsProbabilityMeasure μ] (hC : 0 ≤ C)
    (hμ : ∀ᵐ p ∂μ, ‖p.1‖ ≤ B ∧ ‖p.2‖ ≤ B) (S : Fin n → SobolevTorus d s × SobolevTorus d s)
    {T : FourierOp d} (hT : T ∈ truncatedFourierOpClass d K C) :
    |popRisk μ T - empRisk S T| ≤ statSupTrunc d s n K C μ S :=
  le_csSup (bddAbove_statSupTrunc hC hμ S) ⟨T, hT, rfl⟩

/-- Monotonicity `statSupTrunc d s n K C μ S ≤ statSupFull d s n C μ S` from $\mathcal{T}_K
\subseteq \mathcal{T}$. -/
theorem statSupTrunc_le_statSupFull {d s n : ℕ} (K : ℕ) {C B : ℝ}
    {μ : Measure (SobolevTorus d s × SobolevTorus d s)} [IsProbabilityMeasure μ] (hC : 0 ≤ C)
    (hμ : ∀ᵐ p ∂μ, ‖p.1‖ ≤ B ∧ ‖p.2‖ ≤ B) (S : Fin n → SobolevTorus d s × SobolevTorus d s) :
    statSupTrunc d s n K C μ S ≤ statSupFull d s n C μ S :=
  csSup_le_csSup (bddAbove_statSupFull hC hμ S) (.image _ ⟨0, zero_mem_truncatedFourierOpClass hC⟩)
    (image_mono (truncatedFourierOpClass_subset_fourierOpClass hC))

/-! ### 2. Countable Dense Multiplier Approximation, Integrability, and Symmetrization -/

private abbrev RatModeParam (d M : ℕ) : Type := {m : Fin d → ℤ // m ∈ modesLe d M} → ℚ × ℚ
private abbrev RatFullParam (d : ℕ) : Type := Σ M : ℕ, RatModeParam d M
private def ratModeLam {d M : ℕ} (C : ℝ) (q : RatModeParam d M) (m : Fin d → ℤ) : ℂ :=
  if hm : m ∈ modesLe d M then projDisk C (((q ⟨m, hm⟩).1 : ℝ) + ((q ⟨m, hm⟩).2 : ℝ) * I) else 0
private def ratTruncOp {d M : ℕ} (C : ℝ) (q : RatModeParam d M) : FourierOp d :=
  truncatedFourierOp M (ratModeLam C q)
private def lossRange (d s : ℕ) (B : ℝ) {ι : Type*} (op : ι → FourierOp d) :
    Set (SobPair d s → ℝ) := Set.range fun i ↦ clampedLoss d s B (op i)
private theorem ratTruncOp_mem_truncated {d M : ℕ} {C : ℝ} (hC : 0 ≤ C) (q : RatModeParam d M) :
    ratTruncOp C q ∈ truncatedFourierOpClass d M C :=
  mem_truncatedFourierOpClass_iff.2 ⟨ratModeLam C q, fun m hm ↦ by
    simp only [ratModeLam, hm, ↓reduceDIte]; exact norm_projDisk_le hC _, rfl⟩
private theorem ratTruncOp_mem_full {d M : ℕ} {C : ℝ} (hC : 0 ≤ C) (q : RatModeParam d M) :
    ratTruncOp C q ∈ fourierOpClass d C :=
  truncatedFourierOpClass_subset_fourierOpClass hC (ratTruncOp_mem_truncated hC q)

private theorem exists_ratPair_projDisk_near {C : ℝ} (hC : 0 ≤ C) {w : ℂ} (hw : ‖w‖ ≤ C) {δ : ℝ}
    (hδ : 0 < δ) : ∃ r : ℚ × ℚ, ‖projDisk C (((r.1 : ℝ) : ℂ) + ((r.2 : ℝ) : ℂ) * I) - w‖ ≤ δ := by
  obtain ⟨r₁, hr₁⟩ := Metric.denseRange_iff.1 (Rat.denseRange_cast (𝕜 := ℝ)) w.re _ (half_pos hδ)
  obtain ⟨r₂, hr₂⟩ := Metric.denseRange_iff.1 (Rat.denseRange_cast (𝕜 := ℝ)) w.im _ (half_pos hδ)
  have hre {r : ℚ} {x : ℝ} (h : dist x (r : ℝ) < δ / 2) : ‖(((r : ℝ) - x : ℝ) : ℂ)‖ < δ / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]; simpa [Real.dist_eq] using h
  set z : ℂ := ((r₁ : ℝ) : ℂ) + ((r₂ : ℝ) : ℂ) * I
  have hz : ‖z - w‖ ≤ δ := by
    rw [show z - w = (((r₁ : ℝ) - w.re : ℝ) : ℂ) + (((r₂ : ℝ) - w.im : ℝ) : ℂ) * I by
      dsimp [z]; apply Complex.ext <;> simp]
    have h2 : ‖(((r₂ : ℝ) - w.im : ℝ) : ℂ) * I‖ < δ / 2 := by
      rw [norm_mul, norm_I, mul_one]; exact hre hr₂
    linarith [norm_add_le (((r₁ : ℝ) - w.re : ℝ) : ℂ) ((((r₂ : ℝ) - w.im : ℝ) : ℂ) * I), hre hr₁]
  have hsq : ‖projDisk C z - w‖ ^ 2 ≤ ‖z - w‖ ^ 2 := by
    rw [norm_sub_rev (projDisk C z) w, norm_sub_rev z w]
    linarith [norm_sub_projDisk_sq_add_le hC z hw, sq_nonneg ‖projDisk C z - z‖]
  exact ⟨(r₁, r₂), (by nlinarith [norm_nonneg (projDisk C z - w), norm_nonneg (z - w)] :
    ‖projDisk C z - w‖ ≤ ‖z - w‖).trans hz⟩

private theorem abs_singleLoss_sub_le {d s : ℕ} {C B : ℝ} (hC : 0 ≤ C) {T₁ T₂ : FourierOp d}
    (h₁ : T₁ ∈ fourierOpClass d C) (h₂ : T₂ ∈ fourierOpClass d C) {q : SobPair d s}
    (hq : q ∈ sobolevBallPair d s B) :
    |singleLoss T₁ q - singleLoss T₂ q| ≤ 2 * (C + 1) * B * ‖T₁ q.1.toL2 - T₂ q.1.toL2‖ := by
  have hqB : C * ‖q.1‖ + ‖q.2‖ ≤ (C + 1) * B := by
    linarith [mul_le_mul_of_nonneg_left hq.1 hC, hq.2]
  have hu {T} (hT : T ∈ fourierOpClass d C) :
      ‖T q.1.toL2 - realToComplexL2 q.2.toL2‖ ≤ (C + 1) * B :=
    (norm_residual_le hC (norm_fourierOpClass_le hC hT) q).trans hqB
  set u₁ := T₁ q.1.toL2 - realToComplexL2 q.2.toL2
  set u₂ := T₂ q.1.toL2 - realToComplexL2 q.2.toL2
  have habs : |‖u₁‖ - ‖u₂‖| ≤ ‖T₁ q.1.toL2 - T₂ q.1.toL2‖ :=
    (abs_norm_sub_norm_le u₁ u₂).trans_eq (by simp [u₁, u₂, sub_sub_sub_cancel_right])
  change |‖u₁‖ ^ 2 - ‖u₂‖ ^ 2| ≤ _
  rw [show ‖u₁‖ ^ 2 - ‖u₂‖ ^ 2 = (‖u₁‖ - ‖u₂‖) * (‖u₁‖ + ‖u₂‖) by ring, abs_mul,
    abs_of_nonneg (add_nonneg (norm_nonneg u₁) (norm_nonneg u₂))]
  refine (mul_le_mul habs (show ‖u₁‖ + ‖u₂‖ ≤ 2 * (C + 1) * B by linarith [hu h₁, hu h₂])
    (add_nonneg (norm_nonneg u₁) (norm_nonneg u₂)) (norm_nonneg _)).trans_eq ?_; ring

private theorem abs_risk_diff_le_of_ball_bound {d s n : ℕ} {C B E : ℝ} {μ : Measure (SobPair d s)}
    [IsProbabilityMeasure μ] (hn : 0 < n) (hC : 0 ≤ C) (hμ : ∀ᵐ p ∂μ, ‖p.1‖ ≤ B ∧ ‖p.2‖ ≤ B)
    {S : Fin n → SobPair d s} (hS : ∀ i, S i ∈ sobolevBallPair d s B) {T₁ T₂ : FourierOp d}
    (hT₁ : T₁ ∈ fourierOpClass d C) (hT₂ : T₂ ∈ fourierOpClass d C)
    (hpt : ∀ q ∈ sobolevBallPair d s B, |singleLoss T₁ q - singleLoss T₂ q| ≤ E) :
    |(|popRisk μ T₁ - empRisk S T₁| - |popRisk μ T₂ - empRisk S T₂|)| ≤ 2 * E := by
  have hi {T} (hT : T ∈ fourierOpClass d C) : Integrable (singleLoss (s := s) T) μ :=
    (integrable_clampedLoss hC hT).congr (hμ.mono fun p hp ↦ Set.indicator_of_mem hp _)
  have hpop : |popRisk μ T₁ - popRisk μ T₂| ≤ E := by
    rw [popRisk_def, popRisk_def]; change |(∫ p, singleLoss T₁ p ∂μ) - ∫ p, singleLoss T₂ p ∂μ| ≤ E
    rw [← integral_sub (hi hT₁) (hi hT₂)]; simpa [Real.norm_eq_abs] using
      norm_integral_le_of_norm_le_const
        (hμ.mono fun q hq ↦ (Real.norm_eq_abs _).trans_le (hpt q hq))
  have hemp : |empRisk S T₁ - empRisk S T₂| ≤ E := by
    rw [empRisk_def, empRisk_def, ← mul_sub, ← sum_sub_distrib, abs_mul,
      abs_of_nonneg (by positivity)]
    refine ((mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)).trans
      (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ ↦ hpt (S i) (hS i)) (by positivity))).trans_eq
      (by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 hn.ne')])
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [show (popRisk μ T₁ - empRisk S T₁) - (popRisk μ T₂ - empRisk S T₂) =
    (popRisk μ T₁ - popRisk μ T₂) - (empRisk S T₁ - empRisk S T₂) by ring]
  exact (abs_sub _ _).trans (by linarith)

private theorem exists_ratTruncOp_approx {d s n M : ℕ} {C B : ℝ} {μ : Measure (SobPair d s)}
    [IsProbabilityMeasure μ] (hn : 0 < n) (hC : 0 ≤ C) (hμ : ∀ᵐ p ∂μ, ‖p.1‖ ≤ B ∧ ‖p.2‖ ≤ B)
    {S : Fin n → SobPair d s} (hS : ∀ i, S i ∈ sobolevBallPair d s B) {lam : (Fin d → ℤ) → ℂ}
    (hlam : ∀ m ∈ modesLe d M, ‖lam m‖ ≤ C) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : RatModeParam d M,
      |popRisk μ (truncatedFourierOp M lam) - empRisk S (truncatedFourierOp M lam)| ≤
        |popRisk μ (ratTruncOp C q) - empRisk S (ratTruncOp C q)| + ε := by
  set Kcard : ℝ := ((modesLe d M).card : ℝ) + 1; set D : ℝ := 4 * (C + 1) * B ^ 2 * Kcard + 1
  have hD_pos : 0 < D := by positivity
  have hex (m : {m : Fin d → ℤ // m ∈ modesLe d M}) :=
    exists_ratPair_projDisk_near hC (hlam m.1 m.2) (div_pos hε hD_pos)
  let q : RatModeParam d M := fun m ↦ (hex m).choose
  have hsum_le : (∑ m ∈ modesLe d M, ‖lam m - ratModeLam C q m‖) ≤ Kcard * (ε / D) := by
    refine (sum_le_sum (g := fun _ ↦ ε / D) fun m hm ↦ ?_).trans ?_
    · rw [norm_sub_rev]; simp only [ratModeLam, hm, ↓reduceDIte]; exact (hex ⟨m, hm⟩).choose_spec
    · rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by dsimp [Kcard]; linarith) (div_pos hε hD_pos).le
  set E : ℝ := 2 * (C + 1) * B ^ 2 * ∑ m ∈ modesLe d M, ‖lam m - ratModeLam C q m‖
  have hE_le : 2 * E ≤ ε :=
    calc 2 * E ≤ (4 * (C + 1) * B ^ 2) * (Kcard * (ε / D)) := by
          dsimp [E]; linarith [mul_le_mul_of_nonneg_left hsum_le
            (by positivity : 0 ≤ 4 * (C + 1) * B ^ 2)]
      _ = (4 * (C + 1) * B ^ 2 * Kcard) / D * ε := by ring
      _ ≤ 1 * ε := mul_le_mul_of_nonneg_right ((div_le_one hD_pos).2 (by dsimp [D]; linarith)) hε.le
      _ = ε := one_mul ε
  have hT_M := truncatedFourierOpClass_subset_fourierOpClass hC
    (mem_truncatedFourierOpClass_iff.2 ⟨_, hlam, rfl⟩)
  have hdiff := abs_risk_diff_le_of_ball_bound (E := E) hn hC hμ hS hT_M (ratTruncOp_mem_full hC q)
    fun p hp ↦ (abs_singleLoss_sub_le hC hT_M (ratTruncOp_mem_full hC q) hp).trans <| by
      have hop : ‖truncatedFourierOp M lam p.1.toL2 - ratTruncOp C q p.1.toL2‖ ≤
          (∑ m ∈ modesLe d M, ‖lam m - ratModeLam C q m‖) * B := by
        rw [ratTruncOp, truncatedFourierOp_apply, truncatedFourierOp_apply, ← sum_sub_distrib]
        refine ((norm_sum_le _ _).trans (sum_le_sum fun m _ ↦ ?_)).trans_eq (sum_mul _ _ B).symm
        rw [← sub_smul, ← sub_mul, norm_smul, norm_fourierModeL2, mul_one, norm_mul]
        exact mul_le_mul_of_nonneg_left ((norm_realFourierCoeff_le p.1.toL2 m).trans
          (p.1.norm_toL2_le.trans hp.1)) (norm_nonneg _)
      have hB0 : 0 ≤ B := (norm_nonneg p.1).trans hp.1
      refine (mul_le_mul_of_nonneg_left hop (by positivity)).trans_eq ?_
      dsimp [E]; ring
  exact ⟨q, by linarith [(abs_sub_le_iff.1 hdiff).1, hE_le]⟩

private theorem abs_singleLoss_tail_le {d s M : ℕ} (hM : 0 < M) {C B : ℝ} (hC : 0 ≤ C)
    {lam : (Fin d → ℤ) → ℂ} {hlam : ∃ A : ℝ, ∀ m, ‖lam m‖ ≤ A} (hbound : ∀ m, ‖lam m‖ ≤ C)
    {q : SobPair d s} (hq : q ∈ sobolevBallPair d s B) :
    |singleLoss (fourierLinearOp lam hlam) q - singleLoss (truncatedFourierOp M lam) q| ≤
      (C ^ 2 + 2 * C) * B ^ 2 / (M : ℝ) ^ (2 * s) := by
  have hs1 := hasSum_fourierLinearOp_sub_sq lam hlam q.1.toL2 q.2.toL2
  have hs2 : HasSum (fun m ↦ ‖(if m ∈ modesLe d M then lam m else 0) * realFourierCoeff q.1.toL2 m -
      realFourierCoeff q.2.toL2 m‖ ^ 2) (singleLoss (truncatedFourierOp M lam) q) := by
    dsimp [singleLoss]; rw [truncatedFourierOp_eq_fourierLinearOp M lam]
    exact hasSum_fourierLinearOp_sub_sq _ _ q.1.toL2 q.2.toL2
  let tailU (u : SobolevTorus d s) (m : Fin d → ℤ) : ℝ :=
    if m ∈ modesLe d M then 0 else ‖realFourierCoeff u.toL2 m‖ ^ 2
  have hsum_tail (u : SobolevTorus d s) : Summable (tailU u) :=
    Summable.of_nonneg_of_le (fun m ↦ by dsimp [tailU]; split_ifs <;> positivity)
      (fun m ↦ by dsimp [tailU]; split_ifs <;> simp)
      (hasSum_norm_sq_realFourierCoeff u.toL2).summable
  let maj (m : Fin d → ℤ) : ℝ := (C ^ 2 + C) * tailU q.1 m + C * tailU q.2 m
  have hsum_maj : Summable maj :=
    ((hsum_tail q.1).mul_left (C ^ 2 + C)).add ((hsum_tail q.2).mul_left C)
  have hterm (m : Fin d → ℤ) :
      ‖‖lam m * realFourierCoeff q.1.toL2 m - realFourierCoeff q.2.toL2 m‖ ^ 2 -
        ‖(if m ∈ modesLe d M then lam m else 0) * realFourierCoeff q.1.toL2 m -
          realFourierCoeff q.2.toL2 m‖ ^ 2‖ ≤ maj m := by
    rw [Real.norm_eq_abs]; by_cases hm : m ∈ modesLe d M
    · simp only [maj, tailU, hm, ↓reduceIte, sub_self, abs_zero, mul_zero, add_zero, le_rfl]
    · simp only [maj, tailU, hm, ↓reduceIte, zero_mul, zero_sub, norm_neg]
      set v := realFourierCoeff q.1.toL2 m; set w := realFourierCoeff q.2.toL2 m
      rw [show ‖lam m * v - w‖ ^ 2 - ‖w‖ ^ 2 = ‖lam m‖ ^ 2 * ‖v‖ ^ 2 - 2 * (lam m * (v * conj w)).re
        by simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re,
          Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring]
      have hre : |2 * (lam m * (v * conj w)).re| ≤ 2 * C * (‖v‖ * ‖w‖) := by
        rw [abs_mul, abs_of_nonneg zero_le_two]
        have h1 : |(lam m * (v * conj w)).re| ≤ C * (‖v‖ * ‖w‖) := by
          refine ((Complex.abs_re_le_norm _).trans_eq ?_).trans
            (mul_le_mul_of_nonneg_right (hbound m) (by positivity))
          rw [norm_mul, norm_mul, RCLike.norm_conj]
        linarith
      have hsq : ‖lam m‖ ^ 2 * ‖v‖ ^ 2 ≤ C ^ 2 * ‖v‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hbound m) 2) (sq_nonneg _)
      have hid : (C ^ 2 + C) * ‖v‖ ^ 2 + C * ‖w‖ ^ 2 - (C ^ 2 * ‖v‖ ^ 2 + 2 * C * (‖v‖ * ‖w‖)) =
          C * (‖v‖ - ‖w‖) ^ 2 := by ring
      linarith [abs_sub (‖lam m‖ ^ 2 * ‖v‖ ^ 2) (2 * (lam m * (v * conj w)).re),
        abs_of_nonneg (mul_nonneg (sq_nonneg ‖lam m‖) (sq_nonneg ‖v‖)),
        mul_nonneg hC (sq_nonneg (‖v‖ - ‖w‖))]
  refine ((Real.norm_eq_abs _).symm.trans_le
    ((hs1.sub hs2).norm_le_of_bounded hsum_maj.hasSum hterm)).trans ?_
  rw [((hsum_tail q.1).mul_left _).tsum_add ((hsum_tail q.2).mul_left _), tsum_mul_left,
    tsum_mul_left]
  refine (add_le_add
    (mul_le_mul_of_nonneg_left (lemma3_high_freq_l2_tail_le hq.1 hM).1 (by positivity))
    (mul_le_mul_of_nonneg_left (lemma3_high_freq_l2_tail_le hq.2 hM).1 hC)).trans_eq ?_; ring

private theorem supRisk_eq_and_integrable {d s n : ℕ} {C B : ℝ} {μ : Measure (SobPair d s)}
    [IsProbabilityMeasure μ] {ι : Type*} [Countable ι] [Nonempty ι] {OpClass : Set (FourierOp d)}
    (h0 : 0 ∈ OpClass) (hsub : OpClass ⊆ fourierOpClass d C) (op : ι → FourierOp d)
    (hop : ∀ i, op i ∈ OpClass) (hn : 0 < n) (hC : 0 ≤ C)
    (hμ : ∀ᵐ p ∂μ, ‖p.1‖ ≤ B ∧ ‖p.2‖ ≤ B)
    (happrox : ∀ S : Fin n → SobPair d s, (∀ j, S j ∈ sobolevBallPair d s B) →
      ∀ T ∈ OpClass, ∀ ε > 0, ∃ i : ι,
        |popRisk μ T - empRisk S T| ≤ |popRisk μ (op i) - empRisk S (op i)| + ε) :
    (∀ S : Fin n → SobPair d s, (∀ j, S j ∈ sobolevBallPair d s B) →
      sSup ((fun T ↦ |popRisk μ T - empRisk S T|) '' OpClass) =
        empiricalSupDiscrepancy μ (lossRange d s B op) S) ∧
      Integrable (fun S : Fin n → SobPair d s ↦
        sSup ((fun T ↦ |popRisk μ T - empRisk S T|) '' OpClass))
        (Measure.pi fun _ : Fin n ↦ μ) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hdisc {S : Fin n → SobPair d s} (hS : ∀ j, S j ∈ sobolevBallPair d s B) (T : FourierOp d) :
      |empiricalExpectation S (clampedLoss d s B T) - ∫ p, clampedLoss d s B T p ∂μ| =
        |popRisk μ T - empRisk S T| := by
    have hemp : empiricalExpectation S (clampedLoss d s B T) = empRisk S T := by
      rw [empiricalExpectation_def, empRisk_def, Fintype.card_fin]
      exact congrArg ((n : ℝ)⁻¹ * ·) (sum_congr rfl fun j _ ↦ Set.indicator_of_mem (hS j) _)
    rw [hemp, integral_clampedLoss_eq_popRisk hμ, abs_sub_comm]
  have heq : ∀ S : Fin n → SobPair d s, (∀ j, S j ∈ sobolevBallPair d s B) →
      sSup ((fun T ↦ |popRisk μ T - empRisk S T|) '' OpClass) =
        empiricalSupDiscrepancy μ (lossRange d s B op) S := fun S hS ↦ by
    have hbdd : BddAbove ((fun f ↦ |empiricalExpectation S f - ∫ a, f a ∂μ|) ''
        lossRange d s B op) := by
      refine bddAbove_empiricalSupDiscrepancy_of_osc μ
        (by rintro _ ⟨i, rfl⟩; exact integrable_clampedLoss hC (hsub (hop i)))
        (B := 2 * ((C + 1) * B) ^ 2) (fun f hf a b ↦ ?_) S
      rcases hf with ⟨i, rfl⟩
      linarith [abs_sub (clampedLoss d s B (op i) a) (clampedLoss d s B (op i) b),
        abs_clampedLoss_le B hC (hsub (hop i)) a, abs_clampedLoss_le B hC (hsub (hop i)) b]
    apply le_antisymm
    · refine csSup_le (.image _ ⟨0, h0⟩) ?_; rintro _ ⟨T, hT, rfl⟩
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨i, hi⟩ := happrox S hS T hT ε hε
      have hcs : |empiricalExpectation S (clampedLoss d s B (op i)) -
          ∫ p, clampedLoss d s B (op i) p ∂μ| ≤
          empiricalSupDiscrepancy μ (lossRange d s B op) S := le_csSup hbdd ⟨_, ⟨i, rfl⟩, rfl⟩
      rw [hdisc hS] at hcs; linarith [hi, hcs]
    · rw [empiricalSupDiscrepancy_def]; refine csSup_le (.image _ ⟨_, ⟨i₀, rfl⟩⟩) ?_
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩; dsimp only; rw [hdisc hS]
      exact le_csSup ((bddAbove_statSupFull hC hμ S).mono (image_mono hsub)) ⟨op i, hop i, rfl⟩
  refine ⟨heq, (integrable_empiricalSupDiscrepancy_of_bdd (κ := Fin n) μ
    (ℱ := lossRange d s B op) (Set.countable_range _)
    (by rintro _ ⟨i, rfl⟩; exact measurable_clampedLoss B _) (sq_nonneg ((C + 1) * B))
    (by rintro _ ⟨i, rfl⟩ p; exact abs_clampedLoss_le B hC (hsub (hop i)) p)).congr ?_⟩
  exact (ae_pi_mem_sobolevBallPair hμ).mono fun S hS ↦ (heq S hS).symm

private theorem statSupFull_countable_and_integrable {d s n : ℕ} {C B : ℝ}
    {μ : Measure (SobPair d s)} [IsProbabilityMeasure μ] (hs : (d : ℝ) / 2 < (s : ℝ)) (hn : 0 < n)
    (hC : 0 ≤ C) (hμ : ∀ᵐ p ∂μ, ‖p.1‖ ≤ B ∧ ‖p.2‖ ≤ B) :
    (∀ S : Fin n → SobPair d s, (∀ j, S j ∈ sobolevBallPair d s B) → statSupFull d s n C μ S =
      empiricalSupDiscrepancy μ (lossRange d s B fun p : RatFullParam d ↦ ratTruncOp C p.2) S) ∧
      Integrable (statSupFull d s n C μ) (Measure.pi fun _ : Fin n ↦ μ) := by
  have : Nonempty (RatFullParam d) := ⟨⟨0, 0⟩⟩
  have hds : d < 2 * s := by exact_mod_cast (show (d : ℝ) < 2 * (s : ℝ) by linarith)
  refine supRisk_eq_and_integrable (zero_mem_fourierOpClass hC) Subset.rfl
    (fun p : RatFullParam d ↦ ratTruncOp C p.2) (fun p ↦ ratTruncOp_mem_full hC p.2) hn hC hμ
    fun S hS T hT ε hε ↦ ?_
  rcases mem_fourierOpClass_iff.1 hT with ⟨lam, hlam, hbound, rfl⟩
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (4 * ((C ^ 2 + 2 * C) * B ^ 2) / ε)
  set M : ℕ := M₀ + 1
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast Nat.succ_pos M₀
  have hM_one : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.succ_pos M₀
  have hM_gt : 4 * ((C ^ 2 + 2 * C) * B ^ 2) / ε < (M : ℝ) :=
    hM₀.trans_le (by exact_mod_cast Nat.le_succ M₀)
  have hdiv1 : (C ^ 2 + 2 * C) * B ^ 2 / (M : ℝ) ^ (2 * s) ≤ (C ^ 2 + 2 * C) * B ^ 2 / (M : ℝ) :=
    div_le_div_of_nonneg_left (by positivity) hM_pos
      (by simpa using pow_le_pow_right₀ hM_one (by omega : 1 ≤ 2 * s))
  have hdiv2 : 2 * ((C ^ 2 + 2 * C) * B ^ 2 / (M : ℝ)) ≤ ε / 2 := by
    rw [mul_div_assoc', div_le_iff₀ hM_pos]; linarith [(div_lt_iff₀ hε).1 hM_gt]
  have hTM := truncatedFourierOpClass_subset_fourierOpClass (K := M) hC
    (mem_truncatedFourierOpClass_iff.2 ⟨lam, fun m _ ↦ hbound m, rfl⟩)
  have htail_diff := abs_risk_diff_le_of_ball_bound hn hC hμ hS hT hTM
    fun q hq ↦ abs_singleLoss_tail_le (Nat.succ_pos M₀) hC hbound hq
  obtain ⟨q, hq⟩ :=
    exists_ratTruncOp_approx (M := M) hn hC hμ hS (fun m _ ↦ hbound m) (half_pos hε)
  exact ⟨⟨M, q⟩, by linarith [(abs_sub_le_iff.1 htail_diff).1, hdiv1, hdiv2, hq]⟩

/-- Product-measure Borel integrability of `statSupTrunc d s n K C μ`. -/
theorem integrable_statSupTrunc {d s n : ℕ} (K : ℕ) {C B : ℝ}
    {μ : Measure (SobolevTorus d s × SobolevTorus d s)} [IsProbabilityMeasure μ]
    (hn : 0 < n) (hC : 0 ≤ C) (hμ : ∀ᵐ p ∂μ, ‖p.1‖ ≤ B ∧ ‖p.2‖ ≤ B) :
    Integrable (statSupTrunc d s n K C μ) (Measure.pi fun _ : Fin n ↦ μ) :=
  (supRisk_eq_and_integrable (zero_mem_truncatedFourierOpClass hC)
    (truncatedFourierOpClass_subset_fourierOpClass hC) (ratTruncOp (M := K) C)
    (ratTruncOp_mem_truncated hC) hn hC hμ fun _ hS _ hT _ hε ↦ by
      rcases mem_truncatedFourierOpClass_iff.1 hT with ⟨lam, hlam, rfl⟩
      exact exists_ratTruncOp_approx hn hC hμ hS hlam hε).2

/-- Product-measure Borel integrability of `statSupFull d s n C μ` when `d / 2 < s`. -/
theorem integrable_statSupFull {d s n : ℕ} {C B : ℝ}
    {μ : Measure (SobolevTorus d s × SobolevTorus d s)} [IsProbabilityMeasure μ]
    (hs : (d : ℝ) / 2 < (s : ℝ)) (hn : 0 < n) (hC : 0 ≤ C)
    (hμ : ∀ᵐ p ∂μ, ‖p.1‖ ≤ B ∧ ‖p.2‖ ≤ B) :
    Integrable (statSupFull d s n C μ) (Measure.pi fun _ : Fin n ↦ μ) :=
  (statSupFull_countable_and_integrable hs hn hC hμ).2

/-! ### 3. Deterministic Rademacher Bound via Parseval, Khintchine, and Repaired Lattice Sum -/

/-- Sign-vector Rademacher supremum over $\mathcal{T}$ of
$\left|\frac{1}{n} \sum_{i=1}^n \varepsilon_i \|T v_i - w_i\|_{L^2}^2\right|$ (`main.tex:1015`). -/
def statRademacherSup (d s n : ℕ) (C : ℝ) (S : Fin n → SobolevTorus d s × SobolevTorus d s)
    (ε : Fin n → ℤˣ) : ℝ :=
  sSup ((fun T : FourierOp d ↦
    |(n : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) *
      ‖T (S i).1.toL2 - realToComplexL2 (S i).2.toL2‖ ^ 2|) '' fourierOpClass d C)

/-- Definitional expansion of `statRademacherSup`. -/
theorem statRademacherSup_def (d s n : ℕ) (C : ℝ) (S : Fin n → SobolevTorus d s × SobolevTorus d s)
    (ε : Fin n → ℤˣ) : statRademacherSup d s n C S ε = sSup ((fun T : FourierOp d ↦
      |(n : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) *
        ‖T (S i).1.toL2 - realToComplexL2 (S i).2.toL2‖ ^ 2|) '' fourierOpClass d C) := by rfl

private theorem norm_units_smul {E : Type*} [SeminormedAddCommGroup E] (u : ℤˣ) (x : E) :
    ‖u • x‖ = ‖x‖ := by rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private theorem complex_norm_mul_sub_sq (z a b : ℂ) :
    ‖z * a - b‖ ^ 2 = ‖z‖ ^ 2 * ‖a‖ ^ 2 - 2 * (z * (a * conj b)).re + ‖b‖ ^ 2 := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring

private theorem expect_norm_rademacher_le {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (y : Fin n → 𝕜)
    {M : ℝ} (hM : 0 ≤ M) (hy : ∀ i : Fin n, ‖y i‖ ≤ M) :
    (𝔼 ε : Fin n → ℤˣ, ‖∑ i : Fin n, ε i • y i‖) ≤ Real.sqrt (n : ℝ) * M := by
  have h1 : (𝔼 ε : Fin n → ℤˣ, ‖∑ i : Fin n, ε i • y i‖) =
      TauCeti.rademacherMomentKhintchine 1 y := by
    simp [TauCeti.rademacherMoment_def_khintchine]
  have h2 := (TauCeti.rademacherMoment_one_le_rademacherSecondMoment y).trans_eq
    (TauCeti.rademacherSecondMoment_eq_norm_toLp_two 𝕜 y)
  have hsq : ‖WithLp.toLp 2 y‖ ^ 2 ≤ (Real.sqrt (n : ℝ) * M) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    exact (sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hy i) 2).trans_eq
      (by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul])
  exact (h1.trans_le h2).trans <| by
    nlinarith [norm_nonneg (WithLp.toLp 2 y), mul_nonneg (Real.sqrt_nonneg (n : ℝ)) hM]

private def modeBound (d s : ℕ) (B : ℝ) (m : Fin d → ℤ) : ℝ :=
  if m = 0 then B ^ 2 else B ^ 2 / ((2 * Real.pi) ^ (2 * s) * (maxNormInt m : ℝ) ^ (2 * s))
private theorem modeBound_nonneg {d s : ℕ} (B : ℝ) (m : Fin d → ℤ) : 0 ≤ modeBound d s B m := by
  unfold modeBound; split_ifs <;> positivity
private theorem norm_fourier_prod_le_modeBound {d s : ℕ} {B : ℝ} {u v : SobolevTorus d s}
    (hu : ‖u‖ ≤ B) (hv : ‖v‖ ≤ B) (m : Fin d → ℤ) :
    ‖realFourierCoeff u.toL2 m‖ * ‖realFourierCoeff v.toL2 m‖ ≤ modeBound d s B m := by
  unfold modeBound; by_cases hm : m = 0
  · simp only [hm, ↓reduceIte, sq]
    exact mul_le_mul ((norm_realFourierCoeff_le u.toL2 0).trans (u.norm_toL2_le.trans hu))
      ((norm_realFourierCoeff_le v.toL2 0).trans (v.norm_toL2_le.trans hv))
      (norm_nonneg _) ((norm_nonneg u).trans hu)
  · simp only [hm, ↓reduceIte]; have hB_nn : 0 ≤ B := (norm_nonneg u).trans hu
    refine (mul_le_mul (lemma1_fourierCoeff_decay hu hm) (lemma1_fourierCoeff_decay hv hm)
      (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [div_mul_div_comm, ← sq]; congr 1; ring

private theorem summable_and_tsum_modeBound_le {d s : ℕ} (hs : (d : ℝ) / 2 < (s : ℝ)) (B : ℝ) :
    Summable (modeBound d s B) ∧ (∑' m : Fin d → ℤ, modeBound d s B m) ≤
      B ^ 2 * (1 + Real.pi ^ 2 * ((3 : ℝ) ^ d - 1) / (6 * (2 * Real.pi) ^ (2 * s))) := by
  obtain ⟨hsum_ne, htsum_ne⟩ := lemma7_lattice_sum_repaired hs
  let c : ℝ := B ^ 2 / (2 * Real.pi) ^ (2 * s); let S_ne : Set (Fin d → ℤ) := {k | k ≠ 0}
  let g : (Fin d → ℤ) → ℝ := S_ne.indicator fun m ↦ c * (1 / (maxNormInt m : ℝ) ^ (2 * s))
  have hg_sum : Summable g := summable_subtype_iff_indicator.1 (hsum_ne.mul_left c)
  have heq : modeBound d s B = fun m ↦ (if m = 0 then B ^ 2 else 0) + g m := by
    ext m; unfold modeBound; by_cases hm : m = 0
    · simp [g, S_ne, hm]
    · have hm_mem : m ∈ S_ne := hm
      simp only [hm, ↓reduceIte, zero_add, g, Set.indicator_of_mem hm_mem, c]
      rw [mul_one_div, div_div]
  have hhas : HasSum (modeBound d s B) (B ^ 2 + ∑' m, g m) :=
    heq ▸ (hasSum_ite_eq 0 (B ^ 2)).add hg_sum.hasSum
  refine ⟨hhas.summable, hhas.tsum_eq.trans_le ?_⟩
  rw [(tsum_subtype S_ne (fun m ↦ c * (1 / (maxNormInt m : ℝ) ^ (2 * s)))).symm.trans tsum_mul_left]
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left htsum_ne (by dsimp [c]; positivity))).trans_eq
    (by dsimp [c]; ring)

/-- Repaired Appendix D.3 lattice ratio inequality (`main.tex:1083`): for all `d, s : ℕ` with
`d / 2 < s`, `π^2 (3^d - 1) / (6 (2π)^{2s}) ≤ π / 12 ≤ 1 / 3`. -/
theorem stat_lattice_ratio_le_one_third {d s : ℕ} (hs : (d : ℝ) / 2 < (s : ℝ)) :
    Real.pi ^ 2 * ((3 : ℝ) ^ d - 1) / (6 * (2 * Real.pi) ^ (2 * s)) ≤ Real.pi / 12 ∧
      Real.pi / 12 ≤ 1 / 3 := by
  have hds : d < 2 * s := by exact_mod_cast (show (d : ℝ) < 2 * (s : ℝ) by linarith)
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have h3_le : (3 : ℝ) ^ d - 1 ≤ (2 * Real.pi) ^ d :=
    (sub_le_self _ zero_le_one).trans (pow_le_pow_left₀ (by norm_num) (by linarith) d)
  have hpow_le : (2 * Real.pi) ^ (d + 1) ≤ (2 * Real.pi) ^ (2 * s) :=
    pow_le_pow_right₀ (by linarith) (by omega)
  refine ⟨?_, by linarith [Real.pi_lt_four]⟩
  calc Real.pi ^ 2 * ((3 : ℝ) ^ d - 1) / (6 * (2 * Real.pi) ^ (2 * s))
      ≤ Real.pi ^ 2 * (2 * Real.pi) ^ d / (6 * (2 * Real.pi) ^ (2 * s)) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h3_le (by positivity)) (by positivity)
    _ ≤ Real.pi ^ 2 * (2 * Real.pi) ^ d / (6 * (2 * Real.pi) ^ (d + 1)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left hpow_le (by positivity))
    _ = Real.pi / 12 := by rw [pow_succ]; field_simp [Real.pi_pos.ne']; ring

private abbrev vCoeff {d s n : ℕ} (S : Fin n → SobPair d s) (i : Fin n) (m : Fin d → ℤ) : ℂ :=
  realFourierCoeff (S i).1.toL2 m
private abbrev wCoeff {d s n : ℕ} (S : Fin n → SobPair d s) (i : Fin n) (m : Fin d → ℤ) : ℂ :=
  realFourierCoeff (S i).2.toL2 m
private def radModeMajorant {d s n : ℕ} (C : ℝ) (S : Fin n → SobPair d s)
    (ε : Fin n → ℤˣ) (m : Fin d → ℤ) : ℝ :=
  C ^ 2 * ‖∑ i : Fin n, ε i • (‖vCoeff S i m‖ ^ 2 : ℝ)‖ +
    2 * C * ‖∑ i : Fin n, ε i • (vCoeff S i m * conj (wCoeff S i m))‖ +
    ‖∑ i : Fin n, ε i • (‖wCoeff S i m‖ ^ 2 : ℝ)‖

private theorem summable_and_rad_term_le {d s n : ℕ} (C : ℝ) (S : Fin n → SobPair d s)
    (ε : Fin n → ℤˣ) : Summable (radModeMajorant C S ε) ∧ ∀ T ∈ fourierOpClass d C,
      |(n : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * singleLoss T (S i)| ≤
        (n : ℝ)⁻¹ * ∑' m : Fin d → ℤ, radModeMajorant C S ε m := by
  have hsq_sum (sel : SobPair d s → SobolevTorus d s) :
      Summable fun m ↦ ‖∑ i : Fin n, ε i • (‖realFourierCoeff (sel (S i)).toL2 m‖ ^ 2 : ℝ)‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun m ↦ (norm_sum_le _ _).trans_eq (sum_congr rfl fun i _ ↦ by
        rw [norm_units_smul, Real.norm_of_nonneg (sq_nonneg _)]))
      (summable_sum fun i _ ↦ (hasSum_norm_sq_realFourierCoeff (sel (S i)).toL2).summable)
  have hAvw : Summable fun m ↦ ‖∑ i : Fin n, ε i • (vCoeff S i m * conj (wCoeff S i m))‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun m ↦ (norm_sum_le _ _).trans <| sum_le_sum fun i _ ↦ by
        rw [norm_units_smul, norm_mul, RCLike.norm_conj]
        nlinarith [sq_nonneg (‖vCoeff S i m‖ - ‖wCoeff S i m‖)])
      (summable_sum fun i _ ↦ (hasSum_norm_sq_realFourierCoeff (S i).1.toL2).summable.add
        (hasSum_norm_sq_realFourierCoeff (S i).2.toL2).summable)
  have hsum_H : Summable (radModeMajorant C S ε) :=
    (((hsq_sum Prod.fst).mul_left (C ^ 2)).add (hAvw.mul_left (2 * C))).add (hsq_sum Prod.snd)
  refine ⟨hsum_H, fun T hT ↦ ?_⟩
  rcases mem_fourierOpClass_iff.1 hT with ⟨lam, hlam, hbound, rfl⟩
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ)⁻¹)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hparseval := hasSum_sum fun i (_ : i ∈ Finset.univ) ↦
    (hasSum_fourierLinearOp_sub_sq lam hlam (S i).1.toL2 (S i).2.toL2).mul_left ((ε i : ℤ) : ℝ)
  refine (Real.norm_eq_abs _).symm.trans_le (hparseval.norm_le_of_bounded hsum_H.hasSum fun m ↦ ?_)
  have hterm (i : Fin n) : ((ε i : ℤ) : ℝ) * ‖lam m * vCoeff S i m - wCoeff S i m‖ ^ 2 =
      ‖lam m‖ ^ 2 * (ε i • (‖vCoeff S i m‖ ^ 2 : ℝ)) -
        2 * (lam m * (ε i • (vCoeff S i m * conj (wCoeff S i m)))).re +
        (ε i • (‖wCoeff S i m‖ ^ 2 : ℝ)) := by
    rw [complex_norm_mul_sub_sq]; rcases Int.units_eq_one_or (ε i) with h | h
    · simp [h]
    · simp [h]; ring
  have hexp : (∑ i : Fin n, ((ε i : ℤ) : ℝ) * ‖lam m * vCoeff S i m - wCoeff S i m‖ ^ 2) =
      ‖lam m‖ ^ 2 * (∑ i : Fin n, ε i • (‖vCoeff S i m‖ ^ 2 : ℝ)) -
        2 * (lam m * ∑ i : Fin n, ε i • (vCoeff S i m * conj (wCoeff S i m))).re +
        (∑ i : Fin n, ε i • (‖wCoeff S i m‖ ^ 2 : ℝ)) := by
    simp_rw [hterm, sum_add_distrib, sum_sub_distrib]; rw [← mul_sum, ← mul_sum]; congr 2; congr 1
    rw [mul_sum]; exact (map_sum Complex.reCLM _ _).symm
  rw [Real.norm_eq_abs, hexp]
  have ht1 : |‖lam m‖ ^ 2 * ∑ i : Fin n, ε i • (‖vCoeff S i m‖ ^ 2 : ℝ)| ≤
      C ^ 2 * ‖∑ i : Fin n, ε i • (‖vCoeff S i m‖ ^ 2 : ℝ)‖ := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg _), ← Real.norm_eq_abs]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hbound m) 2) le_rfl (norm_nonneg _)
      (sq_nonneg C)
  have ht2 : |2 * (lam m * ∑ i : Fin n, ε i • (vCoeff S i m * conj (wCoeff S i m))).re| ≤
      2 * C * ‖∑ i : Fin n, ε i • (vCoeff S i m * conj (wCoeff S i m))‖ := by
    rw [abs_mul, abs_of_nonneg zero_le_two]
    refine (mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans_eq (norm_mul _ _))
      zero_le_two).trans ?_
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hbound m) (norm_nonneg _)) zero_le_two
  exact (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ht1 ht2))
    (Real.norm_eq_abs _).le)

private theorem expect_radModeMajorant_tsum_le {d s n : ℕ} {C B : ℝ} (hs : (d : ℝ) / 2 < (s : ℝ))
    (hn : 0 < n) (hC : 0 ≤ C) {S : Fin n → SobPair d s}
    (hS : ∀ i : Fin n, ‖(S i).1‖ ≤ B ∧ ‖(S i).2‖ ≤ B) :
    (𝔼 ε : Fin n → ℤˣ, (n : ℝ)⁻¹ * ∑' m : Fin d → ℤ, radModeMajorant C S ε m) ≤
      B ^ 2 * (C + 1) ^ 2 / Real.sqrt (n : ℝ) *
        (1 + Real.pi ^ 2 * ((3 : ℝ) ^ d - 1) / (6 * (2 * Real.pi) ^ (2 * s))) := by
  have hsum_H (ε : Fin n → ℤˣ) := (summable_and_rad_term_le C S ε).1
  have hexp_eq : (𝔼 ε : Fin n → ℤˣ, (n : ℝ)⁻¹ * ∑' m : Fin d → ℤ, radModeMajorant C S ε m) =
      (n : ℝ)⁻¹ * ∑' m : Fin d → ℤ, 𝔼 ε : Fin n → ℤˣ, radModeMajorant C S ε m := by
    rw [← mul_expect, Fintype.expect_eq_sum_div_card]; congr 1
    rw [← (hasSum_sum fun ε (_ : ε ∈ Finset.univ) ↦ (hsum_H ε).hasSum).tsum_eq, div_eq_mul_inv,
      ← tsum_mul_right]
    exact tsum_congr fun m ↦ by rw [← div_eq_mul_inv, Fintype.expect_eq_sum_div_card]
  obtain ⟨hmb_sum, hmb_tsum⟩ := summable_and_tsum_modeBound_le hs B
  have hmode_exp (m : Fin d → ℤ) : (𝔼 ε : Fin n → ℤˣ, radModeMajorant C S ε m) ≤
      (C + 1) ^ 2 * Real.sqrt (n : ℝ) * modeBound d s B m := by
    have hM_nn := modeBound_nonneg (d := d) (s := s) B m
    have h1 := expect_norm_rademacher_le (fun i : Fin n ↦ (‖vCoeff S i m‖ ^ 2 : ℝ)) hM_nn fun i ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _), sq]
      exact norm_fourier_prod_le_modeBound (hS i).1 (hS i).1 m
    have h2 := expect_norm_rademacher_le (fun i : Fin n ↦ vCoeff S i m * conj (wCoeff S i m)) hM_nn
      fun i ↦ by
        rw [norm_mul, RCLike.norm_conj]; exact norm_fourier_prod_le_modeBound (hS i).1 (hS i).2 m
    have h3 := expect_norm_rademacher_le (fun i : Fin n ↦ (‖wCoeff S i m‖ ^ 2 : ℝ)) hM_nn fun i ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _), sq]
      exact norm_fourier_prod_le_modeBound (hS i).2 (hS i).2 m
    dsimp only [radModeMajorant]
    rw [expect_add_distrib, expect_add_distrib, ← mul_expect, ← mul_expect]
    exact (add_le_add (add_le_add (mul_le_mul_of_nonneg_left h1 (sq_nonneg C))
      (mul_le_mul_of_nonneg_left h2 (by positivity))) h3).trans_eq (by ring)
  have hsum_expH : Summable (fun m : Fin d → ℤ ↦ 𝔼 ε : Fin n → ℤˣ, radModeMajorant C S ε m) := by
    rw [funext fun m ↦ Fintype.expect_eq_sum_div_card (fun ε ↦ radModeMajorant C S ε m)]
    exact (summable_sum fun ε _ ↦ hsum_H ε).div_const _
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  have hsqrt_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.2 hn_pos).ne'
  have htsum_le := (hsum_expH.tsum_le_tsum hmode_exp
    (hmb_sum.mul_left ((C + 1) ^ 2 * Real.sqrt (n : ℝ)))).trans
    (tsum_mul_left.trans_le (mul_le_mul_of_nonneg_left hmb_tsum (by positivity)))
  rw [hexp_eq]; refine (mul_le_mul_of_nonneg_left htsum_le (by positivity)).trans_eq ?_
  have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
  field_simp [hn_pos.ne', hsqrt_ne]; rw [hsq]

/-- Deterministic empirical Rademacher bound over $\mathcal{T}$ on the Sobolev $B$-ball
(`main.tex:1015-1079`). -/
theorem expect_statRademacherSup_le {d s n : ℕ} {C B : ℝ} (hs : (d : ℝ) / 2 < (s : ℝ))
    (hn : 0 < n) (hC : 0 ≤ C) {S : Fin n → SobolevTorus d s × SobolevTorus d s}
    (hS : ∀ i : Fin n, ‖(S i).1‖ ≤ B ∧ ‖(S i).2‖ ≤ B) :
    (𝔼 ε : Fin n → ℤˣ, statRademacherSup d s n C S ε) ≤
        B ^ 2 * (C + 1) ^ 2 / Real.sqrt (n : ℝ) *
          (1 + Real.pi ^ 2 * ((3 : ℝ) ^ d - 1) / (6 * (2 * Real.pi) ^ (2 * s))) ∧
      (𝔼 ε : Fin n → ℤˣ, statRademacherSup d s n C S ε) ≤
        4 / 3 * (B ^ 2 * (C + 1) ^ 2 / Real.sqrt (n : ℝ)) := by
  have hmain : (𝔼 ε : Fin n → ℤˣ, statRademacherSup d s n C S ε) ≤
      B ^ 2 * (C + 1) ^ 2 / Real.sqrt (n : ℝ) *
        (1 + Real.pi ^ 2 * ((3 : ℝ) ^ d - 1) / (6 * (2 * Real.pi) ^ (2 * s))) := by
    refine (expect_le_expect fun ε _ ↦ ?_).trans (expect_radModeMajorant_tsum_le hs hn hC hS)
    rw [statRademacherSup_def]; refine csSup_le (.image _ ⟨0, zero_mem_fourierOpClass hC⟩) ?_
    rintro _ ⟨T, hT, rfl⟩; exact (summable_and_rad_term_le C S ε).2 T hT
  refine ⟨hmain, hmain.trans ?_⟩
  have hrat := (stat_lattice_ratio_le_one_third hs).1.trans (stat_lattice_ratio_le_one_third hs).2
  nlinarith [show 0 ≤ B ^ 2 * (C + 1) ^ 2 / Real.sqrt (n : ℝ) by positivity]

/-- Expected supremum discrepancy bound
$\mathbb{E}[\sup_{T \in \mathcal{T}} |r(T) - \widehat{r}(T)|] \le
\frac{8}{3} \frac{B^2(C+1)^2}{\sqrt{n}}$ over the full operator class $\mathcal{T}$
(`main.tex:1075-1079`). -/
theorem integral_statSupFull_le {d s n : ℕ} {C B : ℝ}
    {μ : Measure (SobolevTorus d s × SobolevTorus d s)} [IsProbabilityMeasure μ]
    (hs : (d : ℝ) / 2 < (s : ℝ)) (hn : 0 < n) (hC : 0 ≤ C)
    (hμ : ∀ᵐ p ∂μ, ‖p.1‖ ≤ B ∧ ‖p.2‖ ≤ B) :
    ∫ S, statSupFull d s n C μ S ∂Measure.pi (fun _ : Fin n ↦ μ) ≤
      8 / 3 * (B ^ 2 * (C + 1) ^ 2 / Real.sqrt (n : ℝ)) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let ℱ := lossRange d s B fun p : RatFullParam d ↦ ratTruncOp C p.2
  have hcount : ℱ.Countable := Set.countable_range _
  have hm : ∀ f ∈ ℱ, Measurable f := by rintro _ ⟨p, rfl⟩; exact measurable_clampedLoss B _
  have hbdd : ∀ f ∈ ℱ, ∀ a, |f a| ≤ ((C + 1) * B) ^ 2 := by
    rintro _ ⟨p, rfl⟩ a; exact abs_clampedLoss_le B hC (ratTruncOp_mem_full hC p.2) a
  have hae := (ae_pi_mem_sobolevBallPair hμ).mono fun S hS ↦
    (statSupFull_countable_and_integrable hs hn hC hμ).1 S hS
  have hsym := integral_empiricalSupDiscrepancy_le_two_mul_of_bdd (κ := Fin n) μ hcount hm
    (sq_nonneg ((C + 1) * B)) hbdd
  have hrad_int := integrable_absEmpiricalRademacherComplexity_of_bdd (κ := Fin n) μ hcount hm
    (sq_nonneg ((C + 1) * B)) hbdd
  set R : ℝ := 4 / 3 * (B ^ 2 * (C + 1) ^ 2 / Real.sqrt (n : ℝ))
  have hpop_rad : absPopulationRademacherComplexity (Fin n) μ ℱ ≤ R := by
    rw [absPopulationRademacherComplexity_def]
    refine (integral_mono_ae hrad_int (integrable_const R) ?_).trans_eq (by simp)
    refine (ae_pi_mem_sobolevBallPair hμ).mono fun S hS ↦ ?_
    have hpt (ε : Fin n → ℤˣ) : sSup ((fun f : SobPair d s → ℝ ↦
        |(Fintype.card (Fin n) : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * f (S i)|) '' ℱ) ≤
        statRademacherSup d s n C S ε := by
      rw [Fintype.card_fin]; refine csSup_le (.image _ ⟨_, ⟨⟨0, 0⟩, rfl⟩⟩) ?_
      rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩
      have heq : (∑ i : Fin n, ((ε i : ℤ) : ℝ) * clampedLoss d s B (ratTruncOp C p.2) (S i)) =
          ∑ i : Fin n, ((ε i : ℤ) : ℝ) * singleLoss (ratTruncOp C p.2) (S i) :=
        sum_congr rfl fun i _ ↦
          congrArg (((ε i : ℤ) : ℝ) * ·) (Set.indicator_of_mem (hS i) _)
      dsimp only; rw [heq, statRademacherSup_def]
      exact le_csSup ⟨(n : ℝ)⁻¹ * ∑' m, radModeMajorant C S ε m, by
        rintro _ ⟨T, hT, rfl⟩; exact (summable_and_rad_term_le C S ε).2 T hT⟩
        ⟨_, ratTruncOp_mem_full hC p.2, rfl⟩
    rw [absEmpiricalRademacherComplexity_def]
    have hcongr : @Finset.univ (Fin n → ℤˣ) (@Pi.instFintype (Fin n) (fun _ ↦ ℤˣ)
        (Classical.decEq (Fin n)) _ _) = Finset.univ := by ext; simp
    rw [hcongr]; exact (Finset.expect_le_expect fun ε _ ↦ hpt ε).trans
      (expect_statRademacherSup_le hs hn hC hS).2
  rw [integral_congr_ae hae]; dsimp [R] at hpop_rad; linarith

/-- **$K$-Free Full-Class Statistical Error Upper Bound** (`main.tex:1085`):
$3 \mathbb{E}_{S_n \sim \mu^n}[\sup_{T \in \mathcal{T}} |r(T) - \widehat{r}(T)|] \le
\frac{8 B^2 (C + 1)^2}{\sqrt{n}}$. -/
theorem statistical_error_full_sup_le {d s n : ℕ} {C B : ℝ}
    {μ : Measure (SobolevTorus d s × SobolevTorus d s)} [IsProbabilityMeasure μ]
    (hs : (d : ℝ) / 2 < (s : ℝ)) (hn : 0 < n) (hC : 0 ≤ C)
    (hμ : ∀ᵐ p ∂μ, ‖p.1‖ ≤ B ∧ ‖p.2‖ ≤ B) :
    3 * ∫ S, statSupFull d s n C μ S ∂Measure.pi (fun _ : Fin n ↦ μ) ≤
      8 * B ^ 2 * (C + 1) ^ 2 / Real.sqrt (n : ℝ) := by
  have h := integral_statSupFull_le hs hn hC hμ
  linarith [show 3 * (8 / 3 * (B ^ 2 * (C + 1) ^ 2 / Real.sqrt (n : ℝ))) =
    8 * B ^ 2 * (C + 1) ^ 2 / Real.sqrt (n : ℝ) by ring]

/-- **$K$-Free Truncated-Class Statistical Error Upper Bound** (`main.tex:1011`, `1085`):
$3 \mathbb{E}_{S_n \sim \mu^n}[\sup_{T \in \mathcal{T}_K} |r(T) - \widehat{r}(T)|] \le
\frac{8 B^2 (C + 1)^2}{\sqrt{n}}$. -/
theorem statistical_error_sup_le {d s n : ℕ} (K : ℕ) {C B : ℝ}
    {μ : Measure (SobolevTorus d s × SobolevTorus d s)} [IsProbabilityMeasure μ]
    (hs : (d : ℝ) / 2 < (s : ℝ)) (hn : 0 < n) (hC : 0 ≤ C)
    (hμ : ∀ᵐ p ∂μ, ‖p.1‖ ≤ B ∧ ‖p.2‖ ≤ B) :
    3 * ∫ S, statSupTrunc d s n K C μ S ∂Measure.pi (fun _ : Fin n ↦ μ) ≤
      8 * B ^ 2 * (C + 1) ^ 2 / Real.sqrt (n : ℝ) := by
  have hmono : ∫ S, statSupTrunc d s n K C μ S ∂Measure.pi (fun _ : Fin n ↦ μ) ≤
      ∫ S, statSupFull d s n C μ S ∂Measure.pi (fun _ : Fin n ↦ μ) :=
    integral_mono (integrable_statSupTrunc K hn hC hμ) (integrable_statSupFull hs hn hC hμ)
      (statSupTrunc_le_statSupFull K hC hμ)
  linarith [statistical_error_full_sup_le hs hn hC hμ]

end Papers.arxiv_2408_09004
