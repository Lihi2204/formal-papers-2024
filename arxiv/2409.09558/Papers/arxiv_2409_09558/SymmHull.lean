module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weijie J. Su, "A Statistical Viewpoint on
   Differential Privacy: Hypothesis Testing, Representation and Blackwell's Theorem",
   arXiv:2409.09558 (v2), https://arxiv.org/abs/2409.09558. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_09558.ApproxDPLink
public import Papers.arxiv_2409_09558.Composition

import Mathlib.Analysis.Convex.Slope
import TauCeti.Probability.Distributions.Gaussian.Quantile

/-!
# Gradient Clipping, Subsampling, and Symmetrized Convex Hulls for DP-SGD

This module formalizes the structural privacy operators of Section 4.1 of Weijie J. Su (2024),
*A Statistical Viewpoint on Differential Privacy: Hypothesis Testing, Representation and Blackwell's
Theorem* (`arXiv:2409.09558v2`), under standard Lean axioms:

1. **Empirical risk, gradient clipping, and mini-batch sensitivity (Section 4.1)**:
   - Empirical risk $L(\theta) = \frac{1}{n} \sum_{i=1}^n \ell(\theta, x_i)$ (`empiricalRisk`),
     per-example $\ell_2$ gradient clipping `clipGrad R v`, mini-batch average clipped gradient
     `avgClippedGrad`, sensitivity bound $2 R / B$ (`norm_avgClippedGrad_sub_le_of_replace`),
     and single-step Euclidean Gaussian privacy (`isGaussianDiffPrivate_dpSgdStep`).
2. **Subsampling trade-off operator (Section 4.1)**:
   - Subsampling operator `subsampleTradeOff p f` ($p f + (1 - p)\mathrm{id}$), closure of
     `IsTradeOffFun` (`isTradeOffFun_subsampleTradeOff`), and exact mixture realization
     $T(P, (1 - p) P + p Q) = p T(P, Q) + (1 - p)\mathrm{id}$
     (`tradeOff_subsample_mixture`).
3. **Symmetrized double Fenchel conjugate and $T$-step DP-SGD privacy (Section 4.1)**:
   - Symmetrized lower envelope `tradeOffSymmHull f` ($\min\{f, f^{-1}\}^{**}$), proof that it is
     a symmetric trade-off function below both $f$ and $f^{-1}$ (`isTradeOffFun_tradeOffSymmHull`,
     `tradeOffInv_tradeOffSymmHull`), symmetrization to `fun s s' ↦ Adj s s' ∨ Adj s' s`
     (`IsFDiffPrivate.symmHull`), Gaussian fixed-point identity
     $\min\{G_\mu, G_\mu^{-1}\}^{**} = G_\mu$ (`tradeOffSymmHull_gaussianTradeOff`), and the
     $T$-step DP-SGD privacy guarantee (`isFDiffPrivate_dpSgd`).

## Main declarations

- `Papers.«arxiv-2409.09558».empiricalRisk`, `Papers.«arxiv-2409.09558».clipGrad`,
  `Papers.«arxiv-2409.09558».avgClippedGrad`,
  `Papers.«arxiv-2409.09558».isGaussianDiffPrivate_dpSgdStep`.
- `Papers.«arxiv-2409.09558».subsampleTradeOff`,
  `Papers.«arxiv-2409.09558».isTradeOffFun_subsampleTradeOff`,
  `Papers.«arxiv-2409.09558».tradeOff_subsample_mixture`.
- `Papers.«arxiv-2409.09558».tradeOffSymmHull`,
  `Papers.«arxiv-2409.09558».isTradeOffFun_tradeOffSymmHull`,
  `Papers.«arxiv-2409.09558».tradeOffInv_tradeOffSymmHull`,
  `Papers.«arxiv-2409.09558».tradeOffSymmHull_gaussianTradeOff`,
  `Papers.«arxiv-2409.09558».dpSgdTradeOff`,
  `Papers.«arxiv-2409.09558».isFDiffPrivate_dpSgd`.
-/

open MeasureTheory ProbabilityTheory TauCeti.Probability Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2409_09558

public section

/-! ### Empirical Risk, Gradient Clipping, and Subsampling -/

section ClippingAndSubsampling

/-- Empirical risk $L(\theta) = \frac{1}{n} \sum_{i=1}^n \ell(\theta, x_i)$ (Section 4.1). -/
noncomputable def empiricalRisk {E D : Type*} (ℓ : E → D → ℝ) {n : ℕ} (S : Fin n → D)
    (θ : E) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, ℓ θ (S i)

/-- Definitional unfolding of `empiricalRisk`. -/
lemma empiricalRisk_def {E D : Type*} (ℓ : E → D → ℝ) {n : ℕ} (S : Fin n → D) (θ : E) :
    empiricalRisk ℓ S θ = (n : ℝ)⁻¹ * ∑ i : Fin n, ℓ θ (S i) := by rfl

/-- Per-example $\ell_2$ gradient clipping at radius $R$: returns $v$ if $\|v\| \le R$ and
$(R / \|v\|) v$ otherwise (Section 4.1). -/
noncomputable def clipGrad {E : Type*} [NormedAddCommGroup E] [Module ℝ E] (R : ℝ) (v : E) : E :=
  if ‖v‖ ≤ R then v else (R / ‖v‖) • v

/-- Definitional unfolding of `clipGrad`. -/
lemma clipGrad_def {E : Type*} [NormedAddCommGroup E] [Module ℝ E] (R : ℝ) (v : E) :
    clipGrad R v = if ‖v‖ ≤ R then v else (R / ‖v‖) • v := by rfl

/-- Clipping leaves vectors with norm at most $R$ unchanged. -/
lemma clipGrad_eq_self {E : Type*} [NormedAddCommGroup E] [Module ℝ E] {R : ℝ} {v : E}
    (hv : ‖v‖ ≤ R) : clipGrad R v = v := by
  simp [clipGrad_def, hv]

/-- For $R \ge 0$, every clipped gradient satisfies $\|\mathrm{clip}_R(v)\| \le R$. -/
theorem norm_clipGrad_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} (hR : 0 ≤ R) (v : E) :
    ‖clipGrad R v‖ ≤ R := by
  rw [clipGrad_def]
  split_ifs with hv
  · exact hv
  · have hpos : 0 < ‖v‖ := lt_of_le_of_lt hR (not_le.mp hv)
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR hpos.le), div_mul_cancel₀ _ hpos.ne']

/-- Pairwise sensitivity bound: $\|\mathrm{clip}_R(v_1) - \mathrm{clip}_R(v_2)\| \le 2 R$ for
$R \ge 0$. -/
theorem norm_clipGrad_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} (hR : 0 ≤ R) (v₁ v₂ : E) :
    ‖clipGrad R v₁ - clipGrad R v₂‖ ≤ 2 * R := by
  calc ‖clipGrad R v₁ - clipGrad R v₂‖
    _ ≤ ‖clipGrad R v₁‖ + ‖clipGrad R v₂‖ := norm_sub_le _ _
    _ ≤ R + R := add_le_add (norm_clipGrad_le hR v₁) (norm_clipGrad_le hR v₂)
    _ = 2 * R := by ring

/-- Mini-batch average clipped gradient $\frac{1}{B} \sum_{j=1}^B \mathrm{clip}_R(g(\theta,
x_j))$. -/
noncomputable def avgClippedGrad {E D : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (g : E → D → E) (R : ℝ) {B : ℕ} (batch : Fin B → D) (θ : E) : E :=
  (B : ℝ)⁻¹ • ∑ j : Fin B, clipGrad R (g θ (batch j))

/-- Definitional unfolding of `avgClippedGrad`. -/
lemma avgClippedGrad_def {E D : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (g : E → D → E) (R : ℝ) {B : ℕ} (batch : Fin B → D) (θ : E) :
    avgClippedGrad g R batch θ = (B : ℝ)⁻¹ • ∑ j : Fin B, clipGrad R (g θ (batch j)) := by rfl

/-- If two mini-batches of size $B \ge 1$ differ in at most one slot $j_0$, the average clipped
gradient has $\ell_2$ sensitivity at most $2 R / B$. -/
theorem norm_avgClippedGrad_sub_le_of_replace {E D : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (g : E → D → E) {R : ℝ} (hR : 0 ≤ R) {B : ℕ} (hB : 0 < B)
    {batch batch' : Fin B → D} {j₀ : Fin B}
    (hadj : ∀ j : Fin B, j ≠ j₀ → batch j = batch' j) (θ : E) :
    ‖avgClippedGrad g R batch θ - avgClippedGrad g R batch' θ‖ ≤ 2 * R / (B : ℝ) := by
  have hB_pos : (0 : ℝ) < B := Nat.cast_pos.mpr hB
  rw [avgClippedGrad_def, avgClippedGrad_def, ← smul_sub, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single j₀, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hB_pos.le),
    inv_mul_eq_div]
  · exact div_le_div_of_nonneg_right (norm_clipGrad_sub_le hR _ _) hB_pos.le
  · intro j _ hj
    rw [hadj j hj, sub_self]
  · intro hj₀
    exact absurd (Finset.mem_univ j₀) hj₀

/-- Single-step Euclidean Gaussian DP-SGD mechanism: adding isotropic Gaussian noise of scale
$\sigma (R / B)$ to a query of $\ell_2$ sensitivity $R / B$ yields $(1 / \sigma)$-Gaussian
differential privacy (Section 4.1). -/
theorem isGaussianDiffPrivate_dpSgdStep {S : Type*} {d : ℕ} {Adj : S → S → Prop}
    {Mbar : S → EuclideanSpace ℝ (Fin d)} {R σ : ℝ} {B : ℕ}
    (hR : 0 < R) (hB : 0 < B) (hσ : 0 < σ)
    (hsens : ∀ ⦃s s' : S⦄, Adj s s' → ‖Mbar s - Mbar s'‖ ≤ R / (B : ℝ)) :
    IsGaussianDiffPrivate Adj
      (fun s ↦ multivariateGaussian (Mbar s)
        (((σ * (R / (B : ℝ))) ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)))
      (1 / σ) := by
  have hΔ : 0 ≤ R / (B : ℝ) := div_nonneg hR.le (Nat.cast_nonneg B)
  have hnoise : 0 < σ * (R / (B : ℝ)) :=
    mul_pos hσ (div_pos hR (Nat.cast_pos.mpr hB))
  have hstep := isGaussianDiffPrivate_euclidean_add_multivariateGaussian hΔ hnoise hsens
  have hparam : (R / (B : ℝ)) / (σ * (R / (B : ℝ))) = 1 / σ := by
    have hne : R / (B : ℝ) ≠ 0 := (div_pos hR (Nat.cast_pos.mpr hB)).ne'
    field_simp [hne, hσ.ne']
  rwa [hparam] at hstep

/-- Subsampling trade-off operator $(p f + (1 - p)\mathrm{id})(\alpha)$ clamped outside $[0, 1]$
(Section 4.1). -/
noncomputable def subsampleTradeOff (p : ℝ) (f : ℝ → ℝ) (α : ℝ) : ℝ :=
  p * f (unitClamp α) + (1 - p) * idTradeOff α

/-- Definitional unfolding of `subsampleTradeOff`. -/
lemma subsampleTradeOff_def (p : ℝ) (f : ℝ → ℝ) (α : ℝ) :
    subsampleTradeOff p f α = p * f (unitClamp α) + (1 - p) * idTradeOff α := by rfl

/-- Evaluation of `subsampleTradeOff` for $\alpha \in [0, 1]$. -/
@[simp] lemma subsampleTradeOff_of_mem_Icc (p : ℝ) (f : ℝ → ℝ) {α : ℝ} (hα : α ∈ Set.Icc 0 1) :
    subsampleTradeOff p f α = p * f α + (1 - p) * (1 - α) := by
  rw [subsampleTradeOff_def, unitClamp_of_mem_Icc hα, idTradeOff_of_mem_Icc hα]

/-- Clamping invariance of `subsampleTradeOff`. -/
lemma subsampleTradeOff_unitClamp (p : ℝ) (f : ℝ → ℝ) (α : ℝ) :
    subsampleTradeOff p f (unitClamp α) = subsampleTradeOff p f α := by
  rw [subsampleTradeOff_def, subsampleTradeOff_def, unitClamp_idem, idTradeOff_def,
    idTradeOff_def, unitClamp_idem]

/-- For $p \in [0, 1]$ and any trade-off function $f$, $p f + (1 - p)\mathrm{id}$ is a valid
trade-off function (`IsTradeOffFun`). -/
theorem isTradeOffFun_subsampleTradeOff {p : ℝ} (hp : p ∈ Set.Icc 0 1) {f : ℝ → ℝ}
    (hf : IsTradeOffFun f) :
    IsTradeOffFun (subsampleTradeOff p f) := by
  refine isTradeOffFun_iff.mpr
    ⟨fun α ↦ (subsampleTradeOff_unitClamp p f α).symm, ?_, ?_, ?_, fun α hα ↦ ⟨?_, ?_⟩⟩
  · have h1 : ConvexOn ℝ (Set.Icc 0 1) (fun α ↦ p * f α) :=
      hf.convexOn.smul hp.1
    have h2 : ConvexOn ℝ (Set.Icc 0 1) (fun α ↦ (1 - p) * (1 - α)) :=
      (isTradeOffFun_idTradeOff.convexOn.congr (fun α hα ↦ idTradeOff_of_mem_Icc hα)).smul
        (sub_nonneg.mpr hp.2)
    exact (h1.add h2).congr fun α hα ↦ by simp [subsampleTradeOff_of_mem_Icc p f hα]
  · refine ContinuousOn.congr ?_ fun α hα ↦ subsampleTradeOff_of_mem_Icc p f hα
    exact ((continuousOn_const.mul hf.continuousOn).add
      (continuousOn_const.mul (continuousOn_const.sub continuousOn_id)))
  · intro α₁ hα₁ α₂ hα₂ hle
    rw [subsampleTradeOff_of_mem_Icc p f hα₁, subsampleTradeOff_of_mem_Icc p f hα₂]
    have h1 := mul_le_mul_of_nonneg_left (hf.antitoneOn hα₁ hα₂ hle) hp.1
    have h2 := mul_le_mul_of_nonneg_left (show 1 - α₂ ≤ 1 - α₁ by linarith) (sub_nonneg.mpr hp.2)
    linarith
  · rw [subsampleTradeOff_of_mem_Icc p f hα]
    exact add_nonneg (mul_nonneg hp.1 (hf.nonneg α))
      (mul_nonneg (sub_nonneg.mpr hp.2) (sub_nonneg.mpr hα.2))
  · rw [subsampleTradeOff_of_mem_Icc p f hα]
    have h1 := mul_le_mul_of_nonneg_left (hf.le_one_sub hα) hp.1
    linarith

/-- **Subsampling Mixture Trade-Off Identity**: testing $P$ against the subsampled mixture
$(1 - p) P + p Q$ yields $T(P, (1 - p) P + p Q) = p T(P, Q) + (1 - p)\mathrm{id}$. -/
theorem tradeOff_subsample_mixture {X : Type*} [MeasurableSpace X] (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    tradeOff P (ENNReal.ofReal (1 - p) • P + ENNReal.ofReal p • Q) =
      subsampleTradeOff p (tradeOff P Q) := by
  let Qmix := ENNReal.ofReal (1 - p) • P + ENNReal.ofReal p • Q
  have : IsProbabilityMeasure Qmix := by
    refine ⟨?_⟩
    simp only [Qmix, FunLike.coe_add, Pi.add_apply, smul_apply, measure_univ, smul_eq_mul,
      mul_one, ← ENNReal.ofReal_add (sub_nonneg.mpr hp.2) hp.1]
    norm_num
  have hpow : ∀ {φ : X → ℝ}, IsRandomizedTest φ →
      testPower φ Qmix = (1 - p) * testPower φ P + p * testPower φ Q := by
    intro φ hφ
    rw [testPower_def]
    dsimp only [Qmix]
    rw [integral_add_measure ((hφ.integrable P).smul_measure ENNReal.ofReal_ne_top)
        ((hφ.integrable Q).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal (sub_nonneg.mpr hp.2),
      ENNReal.toReal_ofReal hp.1, smul_eq_mul, smul_eq_mul, testPower_def, testPower_def]
  ext α
  rw [← (isTradeOffFun_tradeOff P Qmix).apply_unitClamp α, subsampleTradeOff_def, idTradeOff_def]
  set α₀ := unitClamp α
  have hα₀ : α₀ ∈ Set.Icc 0 1 := unitClamp_mem_Icc α
  refine le_antisymm ?_ ?_
  · obtain ⟨φ, hMP, hPφ, hQφ⟩ := exists_isMostPowerfulTest_attains_tradeOff P Q hα₀
    have hφ := (isMostPowerfulTest_iff.mp hMP).1
    have hle := tradeOff_le_one_sub_testPower P Qmix hφ hPφ.le
    rw [hpow hφ, hPφ] at hle
    rw [hQφ]
    linear_combination hle
  · refine (le_tradeOff_iff P Qmix hα₀).mpr fun φ hφ hPφ ↦ ?_
    rw [hpow hφ]
    have h1 : 1 - α₀ ≤ 1 - testPower φ P := by linarith
    have h2 : tradeOff P Q α₀ ≤ 1 - testPower φ Q :=
      tradeOff_le_one_sub_testPower P Q hφ hPφ
    have hm1 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hp.2)
    have hm2 := mul_le_mul_of_nonneg_left h2 hp.1
    linarith

end ClippingAndSubsampling

/-! ### Symmetrized Double Fenchel Conjugate and $T$-Step DP-SGD Privacy -/

section SymmHullAndDPSGD

/-- Symmetrized double Fenchel conjugate $\min\{f, f^{-1}\}^{**}(\alpha) =
\sup_{x \le 0} (x \alpha - (\min\{f, f^{-1}\})^*(x))$ clamped outside $[0, 1]$, yielding the
greatest convex symmetric lower envelope of $\min\{f, f^{-1}\}$ (Section 4.1). -/
noncomputable def tradeOffSymmHull (f : ℝ → ℝ) (α : ℝ) : ℝ :=
  sSup ((fun x ↦ x * unitClamp α -
    tradeOffConj (fun y ↦ min (f y) (tradeOffInv f y)) x) '' Set.Iic 0)

/-- Definitional unfolding of `tradeOffSymmHull`. -/
lemma tradeOffSymmHull_def (f : ℝ → ℝ) (α : ℝ) :
    tradeOffSymmHull f α =
      sSup ((fun x ↦ x * unitClamp α -
        tradeOffConj (fun y ↦ min (f y) (tradeOffInv f y)) x) '' Set.Iic 0) := by rfl

/-- Clamping invariance of `tradeOffSymmHull`. -/
lemma tradeOffSymmHull_unitClamp (f : ℝ → ℝ) (α : ℝ) :
    tradeOffSymmHull f (unitClamp α) = tradeOffSymmHull f α := by
  rw [tradeOffSymmHull_def, tradeOffSymmHull_def, unitClamp_idem]

private lemma bddAbove_tradeOffConj_set (g : ℝ → ℝ) (x : ℝ)
    (hg_bdd : BddBelow (g '' Set.Icc 0 1)) :
    BddAbove ((fun y ↦ x * y - g y) '' Set.Icc 0 1) := by
  obtain ⟨m, hm⟩ := hg_bdd
  refine ⟨|x| - m, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  have hgy : m ≤ g y := hm ⟨y, hy, rfl⟩
  have hxy : x * y ≤ |x| := by
    calc x * y ≤ |x * y| := le_abs_self _
      _ = |x| * |y| := abs_mul x y
      _ ≤ |x| * 1 := mul_le_mul_of_nonneg_left
          (by rw [abs_of_nonneg hy.1]; exact hy.2) (abs_nonneg x)
      _ = |x| := mul_one _
  linarith

private lemma bddAbove_tradeOffSymmHull_set {g : ℝ → ℝ} (hg1 : g 0 ≤ 1)
    (hg_bdd : BddBelow (g '' Set.Icc 0 1)) {α : ℝ} (hα0 : 0 ≤ α) :
    BddAbove ((fun x ↦ x * α - tradeOffConj g x) '' Set.Iic 0) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨x, hx : x ≤ 0, rfl⟩
  dsimp only
  have h0_le : -g 0 ≤ tradeOffConj g x := by
    rw [tradeOffConj_def]
    refine le_csSup (bddAbove_tradeOffConj_set g x hg_bdd) ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    simp
  have hmul : x * α ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hx hα0
  linarith

/-- For every trade-off function $f$, $\min\{f, f^{-1}\}^{**}(\alpha) \le \min\{f(\alpha),
f^{-1}(\alpha)\}$ on $[0, 1]$. -/
theorem tradeOffSymmHull_le_min {f : ℝ → ℝ} (hf : IsTradeOffFun f) {α : ℝ}
    (hα : α ∈ Set.Icc 0 1) :
    tradeOffSymmHull f α ≤ min (f α) (tradeOffInv f α) := by
  let g : ℝ → ℝ := fun y ↦ min (f y) (tradeOffInv f y)
  have hg_bdd : BddBelow (g '' Set.Icc 0 1) :=
    ⟨0, by rintro _ ⟨y, _, rfl⟩; exact le_min (hf.nonneg y) (hf.tradeOffInv.nonneg y)⟩
  rw [tradeOffSymmHull_def, unitClamp_of_mem_Icc hα]
  refine csSup_le ⟨0 * α - tradeOffConj g 0, ⟨0, le_rfl, rfl⟩⟩ ?_
  rintro _ ⟨x, _, rfl⟩
  have hx_le : x * α - g α ≤ tradeOffConj g x := by
    rw [tradeOffConj_def]
    exact le_csSup (bddAbove_tradeOffConj_set g x hg_bdd) ⟨α, hα, rfl⟩
  linarith

/-- For every trade-off function $f$, $\min\{f, f^{-1}\}^{**}(\alpha) \le f(\alpha)$ on $[0, 1]$.
-/
theorem tradeOffSymmHull_le_left {f : ℝ → ℝ} (hf : IsTradeOffFun f) {α : ℝ}
    (hα : α ∈ Set.Icc 0 1) :
    tradeOffSymmHull f α ≤ f α :=
  (tradeOffSymmHull_le_min hf hα).trans (min_le_left _ _)

/-- For every trade-off function $f$, $\min\{f, f^{-1}\}^{**}(\alpha) \le f^{-1}(\alpha)$ on
$[0, 1]$. -/
theorem tradeOffSymmHull_le_right {f : ℝ → ℝ} (hf : IsTradeOffFun f) {α : ℝ}
    (hα : α ∈ Set.Icc 0 1) :
    tradeOffSymmHull f α ≤ tradeOffInv f α :=
  (tradeOffSymmHull_le_min hf hα).trans (min_le_right _ _)

/-- **Symmetrized Double Conjugate is a Valid Trade-Off Function**: if `IsTradeOffFun f`, then
$\min\{f, f^{-1}\}^{**}$ satisfies `IsTradeOffFun`. -/
theorem isTradeOffFun_tradeOffSymmHull {f : ℝ → ℝ} (hf : IsTradeOffFun f) :
    IsTradeOffFun (tradeOffSymmHull f) := by
  let g : ℝ → ℝ := fun y ↦ min (f y) (tradeOffInv f y)
  have hg_cont : ContinuousOn g (Set.Icc 0 1) :=
    (hf.continuous.min hf.tradeOffInv.continuous).continuousOn
  have hg_bdd : BddBelow (g '' Set.Icc 0 1) :=
    ⟨0, by rintro _ ⟨y, _, rfl⟩; exact le_min (hf.nonneg y) (hf.tradeOffInv.nonneg y)⟩
  have hg1 : g 0 ≤ 1 := (min_le_left _ _).trans (hf.le_one 0)
  have hmem0 : ∀ α : ℝ, 0 * α - tradeOffConj g 0 ∈
      (fun x ↦ x * α - tradeOffConj g x) '' Set.Iic 0 := fun α ↦ ⟨0, le_rfl, rfl⟩
  have hb_at : ∀ α ∈ Set.Icc (0 : ℝ) 1,
      BddAbove ((fun x ↦ x * α - tradeOffConj g x) '' Set.Iic 0) :=
    fun _ hα ↦ bddAbove_tradeOffSymmHull_set hg1 hg_bdd hα.1
  have hconv : ConvexOn ℝ (Set.Icc 0 1) (tradeOffSymmHull f) := by
    refine ⟨convex_Icc 0 1, fun α₁ hα₁ α₂ hα₂ a b ha hb hab ↦ ?_⟩
    rw [tradeOffSymmHull_def, tradeOffSymmHull_def, tradeOffSymmHull_def,
      unitClamp_of_mem_Icc hα₁, unitClamp_of_mem_Icc hα₂,
      unitClamp_of_mem_Icc ((convex_Icc (0 : ℝ) 1) hα₁ hα₂ ha hb hab)]
    refine csSup_le ⟨_, hmem0 _⟩ ?_
    rintro _ ⟨x, hx : x ≤ 0, rfl⟩
    have h1 : x * α₁ - tradeOffConj g x ≤
        sSup ((fun z ↦ z * α₁ - tradeOffConj g z) '' Set.Iic 0) :=
      le_csSup (hb_at α₁ hα₁) ⟨x, hx, rfl⟩
    have h2 : x * α₂ - tradeOffConj g x ≤
        sSup ((fun z ↦ z * α₂ - tradeOffConj g z) '' Set.Iic 0) :=
      le_csSup (hb_at α₂ hα₂) ⟨x, hx, rfl⟩
    calc x * (a * α₁ + b * α₂) - tradeOffConj g x
      _ = a * (x * α₁ - tradeOffConj g x) + b * (x * α₂ - tradeOffConj g x) +
            (a + b - 1) * tradeOffConj g x := by ring
      _ = a * (x * α₁ - tradeOffConj g x) + b * (x * α₂ - tradeOffConj g x) := by
          rw [hab, sub_self, zero_mul, add_zero]
      _ ≤ a * sSup ((fun z ↦ z * α₁ - tradeOffConj g z) '' Set.Iic 0) +
            b * sSup ((fun z ↦ z * α₂ - tradeOffConj g z) '' Set.Iic 0) :=
          add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
  have hant : AntitoneOn (tradeOffSymmHull f) (Set.Icc 0 1) := by
    intro α₁ hα₁ α₂ hα₂ hle
    rw [tradeOffSymmHull_def, tradeOffSymmHull_def, unitClamp_of_mem_Icc hα₁,
      unitClamp_of_mem_Icc hα₂]
    refine csSup_le ⟨_, hmem0 α₂⟩ ?_
    rintro _ ⟨x, hx : x ≤ 0, rfl⟩
    calc x * α₂ - tradeOffConj g x
      _ ≤ x * α₁ - tradeOffConj g x := by
          linarith [mul_le_mul_of_nonpos_left hle hx]
      _ ≤ sSup ((fun z ↦ z * α₁ - tradeOffConj g z) '' Set.Iic 0) :=
          le_csSup (hb_at α₁ hα₁) ⟨x, hx, rfl⟩
  have hnonneg : ∀ α ∈ Set.Icc (0 : ℝ) 1, 0 ≤ tradeOffSymmHull f α := by
    intro α hα
    rw [tradeOffSymmHull_def, unitClamp_of_mem_Icc hα]
    have h0_le : tradeOffConj g 0 ≤ 0 := by
      rw [tradeOffConj_def]
      refine csSup_le ⟨0 * 0 - g 0, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩ ?_
      rintro _ ⟨y, _, rfl⟩
      have hgy : 0 ≤ g y := le_min (hf.nonneg y) (hf.tradeOffInv.nonneg y)
      linarith
    calc 0 ≤ 0 * α - tradeOffConj g 0 := by linarith
      _ ≤ sSup ((fun x ↦ x * α - tradeOffConj g x) '' Set.Iic 0) :=
          le_csSup (hb_at α hα) (hmem0 α)
  have hle_sub : ∀ α ∈ Set.Icc (0 : ℝ) 1, tradeOffSymmHull f α ≤ 1 - α := fun α hα ↦
    (tradeOffSymmHull_le_left hf hα).trans (hf.le_one_sub hα)
  have hlower_at_zero : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ α ∈ Set.Icc (0 : ℝ) 1, α < δ → g 0 - ε ≤ tradeOffSymmHull f α := by
    intro ε hε
    have hε2 : 0 < ε / 2 := half_pos hε
    obtain ⟨δ₀, hδ₀, hball⟩ :=
      Metric.continuousWithinAt_iff.mp (hg_cont 0 ⟨le_rfl, zero_le_one⟩) (ε / 2) hε2
    let δ₁ := min δ₀ 1
    have hδ₁ : 0 < δ₁ := lt_min hδ₀ zero_lt_one
    let M : ℝ := 1 / δ₁
    have hM_pos : 0 < M := one_div_pos.mpr hδ₁
    have hconj_bound : tradeOffConj g (-M) ≤ -(g 0 - ε / 2) := by
      rw [tradeOffConj_def]
      refine csSup_le ⟨-M * 0 - g 0, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩ ?_
      rintro _ ⟨y, hy, rfl⟩
      by_cases hy_small : y < δ₁
      · have hy_dist : dist y 0 < δ₀ := by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg hy.1]
          exact lt_of_lt_of_le hy_small (min_le_left _ _)
        have hgy_dist := hball hy hy_dist
        rw [Real.dist_eq, abs_lt] at hgy_dist
        have hmy : -M * y ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hM_pos.le) hy.1
        linarith
      · push Not at hy_small
        have hgy_nonneg : 0 ≤ g y := le_min (hf.nonneg y) (hf.tradeOffInv.nonneg y)
        have hg0_le1 : g 0 ≤ 1 := (min_le_left _ _).trans (hf.le_one 0)
        have hmy : M * δ₁ ≤ M * y := mul_le_mul_of_nonneg_left hy_small hM_pos.le
        have hMδ₁ : M * δ₁ = 1 := one_div_mul_cancel hδ₁.ne'
        linarith
    refine ⟨(ε / 2) / M, div_pos hε2 hM_pos, fun α hα hα_lt ↦ ?_⟩
    rw [tradeOffSymmHull_def, unitClamp_of_mem_Icc hα]
    have hMα : M * α < ε / 2 := (lt_div_iff₀' hM_pos).mp hα_lt
    have hmemM : (-M) * α - tradeOffConj g (-M) ∈
        (fun x ↦ x * α - tradeOffConj g x) '' Set.Iic 0 :=
      ⟨-M, neg_nonpos.mpr hM_pos.le, rfl⟩
    calc g 0 - ε
      _ ≤ (-M) * α - tradeOffConj g (-M) := by linarith
      _ ≤ sSup ((fun x ↦ x * α - tradeOffConj g x) '' Set.Iic 0) :=
          le_csSup (hb_at α hα) hmemM
  have h0_eq : tradeOffSymmHull f 0 = g 0 := by
    refine le_antisymm (tradeOffSymmHull_le_min hf ⟨le_rfl, zero_le_one⟩) ?_
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨δ, hδ, hlow⟩ := hlower_at_zero ε hε
    linarith [hlow 0 ⟨le_rfl, zero_le_one⟩ hδ]
  have h1_eq : tradeOffSymmHull f 1 = 0 := by
    refine le_antisymm ?_ (hnonneg 1 ⟨zero_le_one, le_rfl⟩)
    linarith [hle_sub 1 ⟨zero_le_one, le_rfl⟩]
  have hcont : ContinuousOn (tradeOffSymmHull f) (Set.Icc 0 1) := by
    have hcont0 : ContinuousWithinAt (tradeOffSymmHull f) (Set.Ici 0) 0 := by
      refine Metric.continuousWithinAt_iff.mpr fun ε hε ↦ ?_
      obtain ⟨δ, hδ, hlow⟩ := hlower_at_zero (ε / 2) (half_pos hε)
      refine ⟨min δ 1, lt_min hδ zero_lt_one, fun α (hα0 : 0 ≤ α) hdist ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hα0] at hdist
      have hα : α ∈ Set.Icc (0 : ℝ) 1 := ⟨hα0, (lt_of_lt_of_le hdist (min_le_right _ _)).le⟩
      rw [Real.dist_eq, h0_eq, abs_lt]
      have hup : tradeOffSymmHull f α ≤ g 0 :=
        (tradeOffSymmHull_le_min hf hα).trans
          (min_le_min (hf.antitoneOn ⟨le_rfl, zero_le_one⟩ hα hα.1)
            (hf.tradeOffInv.antitoneOn ⟨le_rfl, zero_le_one⟩ hα hα.1))
      have hlow' := hlow α hα (lt_of_lt_of_le hdist (min_le_left _ _))
      exact ⟨by linarith, by linarith⟩
    have hcont1 : ContinuousWithinAt (tradeOffSymmHull f) (Set.Iic 1) 1 := by
      refine Metric.continuousWithinAt_iff.mpr fun ε hε ↦ ?_
      refine ⟨min ε 1, lt_min hε zero_lt_one, fun α (hα1 : α ≤ 1) hdist ↦ ?_⟩
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hα1)] at hdist
      have hα : α ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [(min_le_right ε 1 : min ε 1 ≤ 1)], hα1⟩
      rw [Real.dist_eq, h1_eq, sub_zero, abs_of_nonneg (hnonneg α hα)]
      linarith [hle_sub α hα, (min_le_left ε 1 : min ε 1 ≤ ε)]
    exact hconv.continuousOn_Icc hcont0 hcont1
  exact isTradeOffFun_iff.mpr
    ⟨fun α ↦ (tradeOffSymmHull_unitClamp f α).symm, hconv, hcont, hant,
      fun α hα ↦ ⟨hnonneg α hα, hle_sub α hα⟩⟩

/-- **Symmetry of `tradeOffSymmHull`**: $\min\{f, f^{-1}\}^{**}$ is invariant under trade-off
inversion whenever `IsTradeOffFun f`. -/
theorem tradeOffInv_tradeOffSymmHull {f : ℝ → ℝ} (hf : IsTradeOffFun f) :
    tradeOffInv (tradeOffSymmHull f) = tradeOffSymmHull f := by
  let g : ℝ → ℝ := fun y ↦ min (f y) (tradeOffInv f y)
  have hg_bdd : BddBelow (g '' Set.Icc 0 1) :=
    ⟨0, by rintro _ ⟨y, _, rfl⟩; exact le_min (hf.nonneg y) (hf.tradeOffInv.nonneg y)⟩
  have hg1 : g 0 ≤ 1 := (min_le_left _ _).trans (hf.le_one 0)
  have hb_at : ∀ α ∈ Set.Icc (0 : ℝ) 1,
      BddAbove ((fun x ↦ x * α - tradeOffConj g x) '' Set.Iic 0) :=
    fun _ hα ↦ bddAbove_tradeOffSymmHull_set hg1 hg_bdd hα.1
  have hg_refl : ∀ {y z : ℝ}, y ∈ Set.Icc 0 1 → z ∈ Set.Icc 0 1 → g y ≤ z → g z ≤ y := by
    intro y z hy hz hle
    have hcases : f y ≤ z ∨ tradeOffInv f y ≤ z := min_le_iff.mp hle
    rcases hcases with h1 | h2
    · exact (min_le_right _ _).trans ((hf.tradeOffInv_le_iff hy hz).mpr h1)
    · have h2' : f z ≤ y := (hf.tradeOffInv_le_iff hz hy).mp h2
      exact (min_le_left _ _).trans h2'
  have hg_inv_le : ∀ z ∈ Set.Icc (0 : ℝ) 1, g (g z) ≤ z := by
    intro z hz
    have hgz_mem : g z ∈ Set.Icc 0 1 :=
      ⟨le_min (hf.nonneg z) (hf.tradeOffInv.nonneg z),
        (min_le_left _ _).trans (hf.le_one z)⟩
    exact hg_refl hz hgz_mem le_rfl
  have hlt_symm : ∀ {α β : ℝ}, α ∈ Set.Icc 0 1 → β ∈ Set.Icc 0 1 →
      β < tradeOffSymmHull f α → α < tradeOffSymmHull f β := by
    intro α β hα hβ hlt
    rw [tradeOffSymmHull_def, unitClamp_of_mem_Icc hα] at hlt
    obtain ⟨_, ⟨x, hx : x ≤ 0, rfl⟩, hx_gt⟩ := (lt_csSup_iff (hb_at α hα) ⟨0 * α - tradeOffConj g 0,
      ⟨0, le_rfl, rfl⟩⟩).mp hlt
    have hx_neg : x < 0 := by
      refine lt_of_le_of_ne hx fun hx0 ↦ ?_
      subst hx0
      have hg1_zero : g 1 = 0 :=
        le_antisymm ((min_le_left _ _).trans_eq hf.apply_one)
          (le_min (hf.nonneg 1) (hf.tradeOffInv.nonneg 1))
      have h0_ge : 0 ≤ tradeOffConj g 0 := by
        rw [tradeOffConj_def]
        refine le_csSup (bddAbove_tradeOffConj_set g 0 hg_bdd) ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
        simp [hg1_zero]
      have hx_gt' : β < -tradeOffConj g 0 := by
        simpa [g] using hx_gt
      have hβ0 : 0 ≤ β := hβ.1
      linarith
    let t : ℝ := -x
    have ht_pos : 0 < t := neg_pos.mpr hx_neg
    have hconj_lt : tradeOffConj g (-t) < (-t) * α - β := by
      have htx : -t = x := neg_neg x
      rw [htx]; linarith
    have hall_y : ∀ y ∈ Set.Icc (0 : ℝ) 1, β + t * α < g y + t * y := by
      intro y hy
      have hy_le : (-t) * y - g y ≤ tradeOffConj g (-t) := by
        rw [tradeOffConj_def]
        exact le_csSup (bddAbove_tradeOffConj_set g (-t) hg_bdd) ⟨y, hy, rfl⟩
      linarith
    let t' : ℝ := t⁻¹
    have ht'_pos : 0 < t' := inv_pos.mpr ht_pos
    have hall_z : ∀ z ∈ Set.Icc (0 : ℝ) 1, α + t' * β < g z + t' * z := by
      intro z hz
      have hgz_mem : g z ∈ Set.Icc 0 1 :=
        ⟨le_min (hf.nonneg z) (hf.tradeOffInv.nonneg z),
          (min_le_left _ _).trans (hf.le_one z)⟩
      have h1 := hall_y (g z) hgz_mem
      have h2 : g (g z) ≤ z := hg_inv_le z hz
      have h3 : β + t * α < z + t * g z := by linarith
      have hmul := mul_lt_mul_of_pos_left h3 ht'_pos
      have hcancel : t' * t = 1 := inv_mul_cancel₀ ht_pos.ne'
      calc α + t' * β
        _ = t' * (β + t * α) := by
            calc α + t' * β = (t' * t) * α + t' * β := by rw [hcancel, one_mul]
              _ = t' * (β + t * α) := by ring
        _ < t' * (z + t * g z) := hmul
        _ = g z + t' * z := by
            calc t' * (z + t * g z) = (t' * t) * g z + t' * z := by ring
              _ = g z + t' * z := by rw [hcancel, one_mul]
    have hg_cont : ContinuousOn g (Set.Icc 0 1) :=
      (hf.continuous.min hf.tradeOffInv.continuous).continuousOn
    have hcont_z : ContinuousOn (fun z ↦ (-t') * z - g z) (Set.Icc 0 1) :=
      (continuousOn_const.mul continuousOn_id).sub hg_cont
    obtain ⟨zStar, hzStar, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, zero_le_one⟩ hcont_z
    have hsup_eq : tradeOffConj g (-t') = (-t') * zStar - g zStar := by
      rw [tradeOffConj_def]
      exact IsGreatest.csSup_eq ⟨⟨zStar, hzStar, rfl⟩, by rintro _ ⟨z, hz, rfl⟩; exact hmax hz⟩
    have hstrict := hall_z zStar hzStar
    rw [tradeOffSymmHull_def, unitClamp_of_mem_Icc hβ]
    calc α
      _ < (-t') * β - tradeOffConj g (-t') := by rw [hsup_eq]; linarith
      _ ≤ sSup ((fun w ↦ w * β - tradeOffConj g w) '' Set.Iic 0) :=
          le_csSup (hb_at β hβ) ⟨-t', neg_nonpos.mpr ht'_pos.le, rfl⟩
  have hle_symm : ∀ {α β : ℝ}, α ∈ Set.Icc 0 1 → β ∈ Set.Icc 0 1 →
      tradeOffSymmHull f α ≤ β → tradeOffSymmHull f β ≤ α := by
    intro α β hα hβ hle
    by_contra hlt
    push Not at hlt
    linarith [hlt_symm hβ hα hlt]
  have hhull := isTradeOffFun_tradeOffSymmHull hf
  refine hhull.tradeOffInv.ext_Icc hhull fun β hβ ↦ ?_
  refine le_antisymm ?_ ?_
  · rw [hhull.tradeOffInv_le_iff (hhull.mem_Icc β) hβ]
    exact hle_symm hβ (hhull.mem_Icc β) le_rfl
  · have hα_mem : tradeOffInv (tradeOffSymmHull f) β ∈ Set.Icc 0 1 := hhull.tradeOffInv.mem_Icc β
    have h2 : tradeOffSymmHull f (tradeOffInv (tradeOffSymmHull f) β) ≤ β :=
      (hhull.tradeOffInv_le_iff hα_mem hβ).mp le_rfl
    exact hle_symm hα_mem hβ h2

/-- If an algorithm $M$ is $f$-differentially private under a (possibly directed) adjacency
relation `Adj`, then it is $\min\{f, f^{-1}\}^{**}$-differentially private under the
symmetrized adjacency relation `fun s s' ↦ Adj s s' ∨ Adj s' s` (Section 4.1). -/
theorem IsFDiffPrivate.symmHull {S Y : Type*} [MeasurableSpace Y] {Adj : S → S → Prop}
    {M : S → Measure Y} [∀ s, IsProbabilityMeasure (M s)]
    {f : ℝ → ℝ} (hf : IsTradeOffFun f) (hM : IsFDiffPrivate Adj M f) :
    IsFDiffPrivate (fun s s' ↦ Adj s s' ∨ Adj s' s) M (tradeOffSymmHull f) := by
  refine isFDiffPrivate_iff.mpr fun s s' hadj α ↦ ?_
  rw [← (isTradeOffFun_tradeOffSymmHull hf).apply_unitClamp,
    ← (isTradeOffFun_tradeOff _ _).apply_unitClamp]
  rcases hadj with h | h
  · exact (tradeOffSymmHull_le_left hf (unitClamp_mem_Icc α)).trans
      (isFDiffPrivate_iff.mp hM h (unitClamp α))
  · have hinv : Papers.arxiv_2409_09558.tradeOffInv f ≤ tradeOff (M s) (M s') := by
      rw [← tradeOffInv_tradeOff (M s') (M s)]
      exact tradeOffInv_mono_of_le hf (isTradeOffFun_tradeOff _ _) (isFDiffPrivate_iff.mp hM h)
    exact (tradeOffSymmHull_le_right hf (unitClamp_mem_Icc α)).trans (hinv (unitClamp α))

/-- **Symmetric Gaussian Fixed-Point Identity (Section 4.1)**: for every $\mu \ge 0$,
$\min\{G_\mu, G_\mu^{-1}\}^{**} = G_\mu$. -/
theorem tradeOffSymmHull_gaussianTradeOff {μ : ℝ} (hμ : 0 ≤ μ) :
    tradeOffSymmHull (gaussianTradeOff μ) = gaussianTradeOff μ := by
  have hg := isTradeOffFun_gaussianTradeOff μ
  have hg_bdd : BddBelow (gaussianTradeOff μ '' Set.Icc 0 1) :=
    ⟨0, by rintro _ ⟨y, _, rfl⟩; exact hg.nonneg y⟩
  have hinv : tradeOffInv (gaussianTradeOff μ) = gaussianTradeOff μ :=
    tradeOffInv_gaussianTradeOff μ
  refine (isTradeOffFun_tradeOffSymmHull hg).ext_Icc hg fun α hα ↦ ?_
  refine le_antisymm (tradeOffSymmHull_le_left hg hα) ?_
  have hmin_eq : (fun y ↦ min (gaussianTradeOff μ y) (tradeOffInv (gaussianTradeOff μ) y)) =
      gaussianTradeOff μ := by
    ext y; rw [hinv, min_self]
  rw [tradeOffSymmHull_def, unitClamp_of_mem_Icc hα, hmin_eq]
  rcases eq_or_lt_of_le hα.1 with rfl | hα_pos
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨δ₀, hδ₀, hball⟩ :=
      Metric.continuousWithinAt_iff.mp (hg.continuousOn 0 ⟨le_rfl, zero_le_one⟩) ε hε
    let δ₁ := min δ₀ 1
    have hδ₁ : 0 < δ₁ := lt_min hδ₀ zero_lt_one
    let M : ℝ := 1 / δ₁
    have hM_pos : 0 < M := one_div_pos.mpr hδ₁
    have hconj_M : tradeOffConj (gaussianTradeOff μ) (-M) ≤ -(gaussianTradeOff μ 0 - ε) := by
      rw [tradeOffConj_def]
      refine csSup_le ⟨-M * 0 - gaussianTradeOff μ 0, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩ ?_
      rintro _ ⟨y, hy, rfl⟩
      dsimp only
      by_cases hy_small : y < δ₁
      · have hy_dist : dist y 0 < δ₀ := by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg hy.1]
          exact lt_of_lt_of_le hy_small (min_le_left _ _)
        have hgy_dist := hball hy hy_dist
        rw [Real.dist_eq, abs_lt] at hgy_dist
        have hmy : -M * y ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hM_pos.le) hy.1
        linarith
      · push Not at hy_small
        have hgy_nonneg : 0 ≤ gaussianTradeOff μ y := hg.nonneg y
        have hg0_le1 : gaussianTradeOff μ 0 ≤ 1 := hg.le_one 0
        have hmy : M * δ₁ ≤ M * y := mul_le_mul_of_nonneg_left hy_small hM_pos.le
        have hMδ₁ : M * δ₁ = 1 := one_div_mul_cancel hδ₁.ne'
        linarith
    calc gaussianTradeOff μ 0
      _ ≤ (-M) * 0 - tradeOffConj (gaussianTradeOff μ) (-M) + ε := by linarith
      _ ≤ sSup ((fun x ↦ x * 0 - tradeOffConj (gaussianTradeOff μ) x) '' Set.Iic 0) + ε :=
          add_le_add_left
            (le_csSup (bddAbove_tradeOffSymmHull_set (hg.le_one 0) hg_bdd le_rfl)
              ⟨-M, neg_nonpos.mpr hM_pos.le, rfl⟩) ε
  · rcases eq_or_lt_of_le hα.2 with rfl | hα_lt1
    · have h1 : gaussianTradeOff μ 1 = 0 := hg.apply_one
      have h0_le : tradeOffConj (gaussianTradeOff μ) 0 ≤ 0 := by
        rw [tradeOffConj_def]
        refine csSup_le ⟨0 * 0 - gaussianTradeOff μ 0, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩ ?_
        rintro _ ⟨y, _, rfl⟩
        dsimp only
        linarith [hg.nonneg y]
      calc gaussianTradeOff μ 1
        _ = 0 := h1
        _ ≤ 0 * 1 - tradeOffConj (gaussianTradeOff μ) 0 := by linarith
        _ ≤ sSup ((fun x ↦ x * 1 - tradeOffConj (gaussianTradeOff μ) x) '' Set.Iic 0) :=
            le_csSup (bddAbove_tradeOffSymmHull_set (hg.le_one 0) hg_bdd zero_le_one)
              ⟨0, le_rfl, rfl⟩
    · let s : ℝ := deriv (gaussianTradeOff μ) α
      have hd : HasDerivAt (gaussianTradeOff μ) s α := by
        have hdiff : DifferentiableAt ℝ (gaussianTradeOff μ) α := by
          have heq : gaussianTradeOff μ =ᶠ[𝓝 α]
              fun z ↦ cdf (gaussianReal 0 1) (√2 * Real.erfInv (1 - 2 * z) - μ) := by
            filter_upwards [Ioo_mem_nhds hα_pos hα_lt1] with z hz
            rw [gaussianTradeOff_apply_of_mem_Ioo hμ hz,
              quantile_gaussianReal_zero_one ⟨sub_pos.mpr hz.2, sub_lt_self 1 hz.1⟩,
              show 2 * (1 - z) - 1 = 1 - 2 * z by ring]
          refine DifferentiableAt.congr_of_eventuallyEq ?_ heq
          have hy_mem : 1 - 2 * α ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
          have hd1 : HasDerivAt (fun z : ℝ ↦ 1 - 2 * z) (-2) α := by
            simpa using ((hasDerivAt_id α).const_mul 2).const_sub 1
          have hd2 := (((Real.hasDerivAt_erfInv hy_mem).comp α hd1).const_mul √2).sub_const μ
          exact ((hasDerivAt_cdf_gaussianReal 0 one_ne_zero _).comp α hd2).differentiableAt
        exact hdiff.hasDerivAt
      have hs_nonpos : s ≤ 0 := by
        dsimp only [s]
        rw [deriv_gaussianTradeOff_of_mem_Ioo hμ ⟨hα_pos, hα_lt1⟩]
        exact neg_nonpos.mpr (Real.exp_nonneg _)
      have hsupp : ∀ y ∈ Set.Icc (0 : ℝ) 1,
          s * y - gaussianTradeOff μ y ≤ s * α - gaussianTradeOff μ α := by
        intro y hy
        rcases lt_trichotomy y α with hlt | rfl | hgt
        · have hsl : slope (gaussianTradeOff μ) y α ≤ s :=
            hg.convexOn.slope_le_of_hasDerivAt ⟨hy.1, hy.2⟩ ⟨hα_pos.le, hα_lt1.le⟩ hlt hd
          rw [slope_def_field] at hsl
          have hsub : 0 < α - y := sub_pos.mpr hlt
          have hmul := (div_le_iff₀ hsub).mp hsl
          linarith
        · exact le_rfl
        · have hsl : s ≤ slope (gaussianTradeOff μ) α y :=
            hg.convexOn.le_slope_of_hasDerivAt ⟨hα_pos.le, hα_lt1.le⟩ ⟨hy.1, hy.2⟩ hgt hd
          rw [slope_def_field] at hsl
          have hsub : 0 < y - α := sub_pos.mpr hgt
          have hmul := (le_div_iff₀ hsub).mp hsl
          linarith
      have hconj_s : tradeOffConj (gaussianTradeOff μ) s = s * α - gaussianTradeOff μ α := by
        rw [tradeOffConj_def]
        exact IsGreatest.csSup_eq
          ⟨⟨α, hα, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact hsupp y hy⟩
      calc gaussianTradeOff μ α
        _ = s * α - tradeOffConj (gaussianTradeOff μ) s := by linarith
        _ ≤ sSup ((fun x ↦ x * α - tradeOffConj (gaussianTradeOff μ) x) '' Set.Iic 0) :=
            le_csSup
              (bddAbove_tradeOffSymmHull_set (hg.le_one 0) hg_bdd hα.1)
              ⟨s, hs_nonpos, rfl⟩

/-- $T$-step DP-SGD trade-off function $\min\{f, f^{-1}\}^{**}$ where
$f = (p G_{1/\sigma} + (1 - p)\mathrm{id})^{\otimes T}$ (Section 4.1). -/
noncomputable def dpSgdTradeOff (p σ : ℝ) (T : ℕ) : ℝ → ℝ :=
  tradeOffSymmHull
    (tradeOffTensorFin fun _ : Fin T ↦ subsampleTradeOff p (gaussianTradeOff (1 / σ)))

/-- Definitional unfolding of `dpSgdTradeOff`. -/
lemma dpSgdTradeOff_def (p σ : ℝ) (T : ℕ) :
    dpSgdTradeOff p σ T =
      tradeOffSymmHull
        (tradeOffTensorFin fun _ : Fin T ↦ subsampleTradeOff p (gaussianTradeOff (1 / σ))) := by
  rfl

/-- **$T$-Step DP-SGD Privacy Theorem (Section 4.1)**: if each iteration of adaptive
DP-SGD satisfies $(p G_{1/\sigma} + (1 - p)\mathrm{id})$-differential privacy under a (possibly
directed) adjacency relation `Adj` with noise scale $\sigma > 0$, then releasing the full $T$-step
transcript satisfies $\min\{f, f^{-1}\}^{**}$-differential privacy under the symmetrized adjacency
relation `fun s s' ↦ Adj s s' ∨ Adj s' s`, with
$f = (p G_{1/\sigma} + (1 - p)\mathrm{id})^{\otimes T}$. -/
theorem isFDiffPrivate_dpSgd.{v, u} {S : Type v} {Y : ℕ → Type u} [∀ t, MeasurableSpace (Y t)]
    {Adj : S → S → Prop} (step : ∀ t : ℕ, S → Kernel (History Y t) (Y t))
    [∀ t s, IsMarkovKernel (step t s)] {p σ : ℝ} (hp : p ∈ Set.Icc 0 1) (hσ : 0 < σ) (T : ℕ)
    (hstep : ∀ (t : Fin T) (h : History Y t.val),
      IsFDiffPrivate Adj (fun s ↦ step t.val s h)
        (subsampleTradeOff p (gaussianTradeOff (1 / σ)))) :
    IsFDiffPrivate (fun s s' ↦ Adj s s' ∨ Adj s' s) (adaptiveTranscript step T)
      (dpSgdTradeOff p σ T) := by
  let _ := hσ
  have hsub : IsTradeOffFun (subsampleTradeOff p (gaussianTradeOff (1 / σ))) :=
    isTradeOffFun_subsampleTradeOff hp (isTradeOffFun_gaussianTradeOff (1 / σ))
  have hcomp := isFDiffPrivate_adaptiveTranscript step (fun _ ↦ hsub) hstep
  exact hcomp.symmHull (isTradeOffFun_tradeOffTensorFin _)

end SymmHullAndDPSGD

end

end Papers.arxiv_2409_09558
