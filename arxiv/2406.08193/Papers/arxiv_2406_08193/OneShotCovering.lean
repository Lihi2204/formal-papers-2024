module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milad Sefidgaran, Abdellatif Zaidi, Piotr
   Krasnowski, "Minimal Communication-Cost Statistical Learning", arXiv:2406.08193 (v1),
   https://arxiv.org/abs/2406.08193v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Papers.arxiv_2406_08193.Setup

/-!
# One-Shot Vector Quantizer Encoder and Non-Asymptotic Covering Bounds

This module formalizes the one-shot Vector Quantizer encoder $\mathcal{E}_{\mathrm{VQ}}$,
Verdú's non-asymptotic covering lemma (Eq. (18)), the multi-block covering bound (Eq. (19)),
and the one-shot distortion failure probability $\tau_\epsilon$ from Section III
(Theorem 2, lines 190–218) and Section V (Proof of Theorem 2, lines 331–355) of
`arXiv:2406.08193v1`:

* **Distortion ball and VQ encoder**: `distortionBall` ($\mathcal{F}_\epsilon$), `vqEncoder`
  ($\mathcal{E}_{\mathrm{VQ}}$), `norm_sub_vqEncoder_le`, `lt_norm_sub_vqEncoder_iff`,
  `norm_sub_vqEncoder_le_iff`, `codebookMeasure_real_forall_not_mem_distortionBall`,
  `codebookMeasure_real_lt_norm_sub_vqEncoder`.
* **Information density sublevel sets and Verdú's covering lemma**: `infoSublevelSet`
  ($\mathcal{I}_{N_1,\gamma}$, line 210), `logInfoSublevelSet` (Verdú 2015, Lemma 4),
  `infoSublevelSet_subset_logInfoSublevelSet`, `verdu_covering_logInfoSublevelSet`,
  `verdu_covering_infoSublevelSet` (Eq. (18)), `verdu_covering_infoSublevelSet_neg_exp`.
* **Multi-block covering and one-shot failure probability $\tau_\epsilon$**:
  `add_pow_le_pow_add_mul`, `one_le_pow_add_mul_one_sub` (line 351), `oneShotPointwiseBound`,
  `multiBlock_covering_infoSublevelSet` (Eq. (19)), `oneShotFailureTerm`,
  `IsAdmissibleOneShotParam`, `oneShotFailureProb` ($\tau_\epsilon$),
  `prob_vqEncoder_gt_le_oneShotFailureTerm`, `prob_vqEncoder_gt_le_oneShotFailureProb`.

## Main declarations

* `Papers.arxiv_2406_08193.distortionBall`
* `Papers.arxiv_2406_08193.vqEncoder`
* `Papers.arxiv_2406_08193.infoSublevelSet`
* `Papers.arxiv_2406_08193.logInfoSublevelSet`
* `Papers.arxiv_2406_08193.verdu_covering_logInfoSublevelSet`
* `Papers.arxiv_2406_08193.verdu_covering_infoSublevelSet`
* `Papers.arxiv_2406_08193.add_pow_le_pow_add_mul`
* `Papers.arxiv_2406_08193.multiBlock_covering_infoSublevelSet`
* `Papers.arxiv_2406_08193.IsAdmissibleOneShotParam`
* `Papers.arxiv_2406_08193.oneShotFailureProb`
* `Papers.arxiv_2406_08193.prob_vqEncoder_gt_le_oneShotFailureProb`

## Source correspondence

* `main.tex`, Section III (lines 190–218) and Section V
  (Proof of Theorem 2, lines 331–355, Eqs. (18)–(19)).

## Formalization notes

* For $\gamma \ge 0$, Verdú's covering bound gives the sharper $e^{-e^{\gamma}}$ in
  `verdu_covering_infoSublevelSet`, which implies the printed $e^{-e^{-\gamma}}$ in Eq. (18) via
  `verdu_covering_infoSublevelSet_neg_exp`.
-/

public section

noncomputable section

namespace Papers.arxiv_2406_08193

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Papers.arxiv_2406_08193

private theorem measureReal_le_one {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (s : Set α) : μ.real s ≤ 1 :=
  (measureReal_mono (subset_univ s)).trans_eq probReal_univ

/-! ### 1. Distortion Ball and Vector Quantizer Encoder -/

section VQEncoder

variable {W : Type*} [NormedAddCommGroup W]

/-- The $\epsilon$-distortion ball $\mathcal{F}_\epsilon \coloneqq \{(w, \hat{w}) \colon \|w -
\hat{w}\| \le \epsilon\}$ (`main.tex`, Section III, line 211). -/
def distortionBall (ε : ℝ) : Set (W × W) := {p : W × W | ‖p.1 - p.2‖ ≤ ε}

/-- Definitional unfolding of `distortionBall`. -/
theorem distortionBall_def (ε : ℝ) : distortionBall (W := W) ε = {p : W × W | ‖p.1 - p.2‖ ≤ ε} := by
  rfl

/-- Membership characterization for `distortionBall`. -/
@[simp, grind =]
theorem mem_distortionBall_iff {ε : ℝ} {p : W × W} : p ∈ distortionBall ε ↔ ‖p.1 - p.2‖ ≤ ε := by
  rfl

/-- For fixed $w$, $\{\hat{w} \mid (w, \hat{w}) \in \mathcal{F}_\epsilon\}$ is measurable. -/
theorem measurableSet_distortionBall_slice [MeasurableSpace W] [OpensMeasurableSpace W]
    (w : W) (ε : ℝ) : MeasurableSet {w' : W | (w, w') ∈ distortionBall ε} :=
  (isClosed_le (continuous_const.sub continuous_id).norm continuous_const).measurableSet

/-- On a second-countable space with `OpensMeasurableSpace`, `distortionBall ε` is measurable. -/
theorem measurableSet_distortionBall [SecondCountableTopology W] [MeasurableSpace W]
    [OpensMeasurableSpace W] (ε : ℝ) : MeasurableSet (distortionBall (W := W) ε) :=
  (isClosed_le (continuous_fst.sub continuous_snd).norm continuous_const).measurableSet

/-- The one-shot minimum-distance VQ encoder $\mathcal{E}_{\mathrm{VQ}}(S, W) =
\mathrm{argmin}_{n \in [N]} \|W - \tilde{W}_{\mathbf{U}}[n]\|$ (`main.tex`, line 193). -/
def vqEncoder {N : ℕ} [NeZero N] (w : W) (c : Fin N → W) : Fin N := Classical.choose
    (Finset.exists_min_image Finset.univ (fun i : Fin N ↦ ‖w - c i‖) Finset.univ_nonempty)

/-- Definitional unfolding of `vqEncoder`. -/
theorem vqEncoder_def {N : ℕ} [NeZero N] (w : W) (c : Fin N → W) :
    vqEncoder w c = Classical.choose
      (Finset.exists_min_image Finset.univ (fun i : Fin N ↦ ‖w - c i‖) Finset.univ_nonempty) := by
  rfl

/-- The codeword index selected by `vqEncoder` minimizes $\|w - c_i\|$ over $i \in [N]$. -/
theorem norm_sub_vqEncoder_le {N : ℕ} [NeZero N] (w : W) (c : Fin N → W) (i : Fin N) :
    ‖w - c (vqEncoder w c)‖ ≤ ‖w - c i‖ :=
  (Classical.choose_spec
    (Finset.exists_min_image Finset.univ (fun j : Fin N ↦ ‖w - c j‖) Finset.univ_nonempty)).2
    i (Finset.mem_univ i)

/-- Exact characterization of the one-shot distortion failure event (`main.tex`, line 335). -/
theorem lt_norm_sub_vqEncoder_iff {N : ℕ} [NeZero N] (w : W) (c : Fin N → W) (ε : ℝ) :
    ε < ‖w - c (vqEncoder w c)‖ ↔ ∀ i : Fin N, (w, c i) ∉ distortionBall ε := by
  simp only [mem_distortionBall_iff, not_le]
  exact ⟨fun h i ↦ h.trans_le (norm_sub_vqEncoder_le w c i), fun h ↦ h (vqEncoder w c)⟩

/-- Complementary characterization of the one-shot distortion success event. -/
theorem norm_sub_vqEncoder_le_iff {N : ℕ} [NeZero N] (w : W) (c : Fin N → W) (ε : ℝ) :
    ‖w - c (vqEncoder w c)‖ ≤ ε ↔ ∃ i : Fin N, (w, c i) ∈ distortionBall ε := by
  rw [← not_iff_not, not_le, not_exists]; exact lt_norm_sub_vqEncoder_iff w c ε

/-- Under $Q^{\otimes N}$, the probability that all $N$ codewords miss $\mathcal{F}_\epsilon$ around
$w$ equals $(1 - Q(\{\hat{w} \mid (w, \hat{w}) \in \mathcal{F}_\epsilon\}))^N$. -/
theorem codebookMeasure_real_forall_not_mem_distortionBall
    [MeasurableSpace W] [OpensMeasurableSpace W]
    (Q : Measure W) [IsProbabilityMeasure Q] (N : ℕ) (w : W) (ε : ℝ) :
    (codebookMeasure Q N).real {c : Fin N → W | ∀ i : Fin N, (w, c i) ∉ distortionBall ε} =
      (1 - Q.real {w' : W | (w, w') ∈ distortionBall ε}) ^ N := by
  have hset : {c : Fin N → W | ∀ i : Fin N, (w, c i) ∉ distortionBall ε} =
      Set.pi Set.univ (fun _ : Fin N ↦ {w' : W | (w, w') ∈ distortionBall ε}ᶜ) := by ext c; simp
  rw [hset, measureReal_def, codebookMeasure_def, Measure.pi_pi]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow]
  rw [← measureReal_def, probReal_compl_eq_one_sub (measurableSet_distortionBall_slice w ε)]

/-- Under $Q^{\otimes N}$ with $N \ge 1$, the conditional distortion failure probability at $w$
equals $(1 - Q(\{\hat{w} \mid (w, \hat{w}) \in \mathcal{F}_\epsilon\}))^N$ (`main.tex`, l. 335). -/
theorem codebookMeasure_real_lt_norm_sub_vqEncoder [MeasurableSpace W] [OpensMeasurableSpace W]
    (Q : Measure W) [IsProbabilityMeasure Q] (N : ℕ) [NeZero N] (w : W) (ε : ℝ) :
    (codebookMeasure Q N).real {c : Fin N → W | ε < ‖w - c (vqEncoder w c)‖} =
      (1 - Q.real {w' : W | (w, w') ∈ distortionBall ε}) ^ N := by
  simp_rw [lt_norm_sub_vqEncoder_iff]
  exact codebookMeasure_real_forall_not_mem_distortionBall Q N w ε

end VQEncoder

/-! ### 2. Information Density Sublevel Sets and Verdú's Non-Asymptotic Covering Lemma -/

section VerduCovering

variable {W : Type*}

/-- The Radon–Nikodym sublevel set printed in Theorem 2 (`main.tex`, Section III, line 210):
$\mathcal{I}_{N_1, \gamma} \coloneqq \{(w, \hat{w}) \colon
\frac{\mathrm{d}P_{\hat{W}|W=w}}{\mathrm{d}Q}(\hat{w}) \le \log(N_1) - \gamma\}$. -/
def infoSublevelSet [MeasurableSpace W] (P_W_hat : Kernel W W) (Q : Measure W) (N₁ : ℕ) (γ : ℝ) :
    Set (W × W) := {p : W × W | ((P_W_hat p.1).rnDeriv Q p.2).toReal ≤ Real.log (N₁ : ℝ) - γ}

/-- Definitional unfolding of `infoSublevelSet`. -/
theorem infoSublevelSet_def [MeasurableSpace W] (P_W_hat : Kernel W W) (Q : Measure W) (N₁ : ℕ)
    (γ : ℝ) : infoSublevelSet P_W_hat Q N₁ γ =
      {p : W × W | ((P_W_hat p.1).rnDeriv Q p.2).toReal ≤ Real.log (N₁ : ℝ) - γ} := by rfl

/-- Membership characterization for `infoSublevelSet`. -/
@[simp, grind =] theorem mem_infoSublevelSet_iff [MeasurableSpace W] {P_W_hat : Kernel W W}
    {Q : Measure W} {N₁ : ℕ} {γ : ℝ} {p : W × W} : p ∈ infoSublevelSet P_W_hat Q N₁ γ ↔
      ((P_W_hat p.1).rnDeriv Q p.2).toReal ≤ Real.log (N₁ : ℝ) - γ := by rfl

/-- For fixed $w$, $\{\hat{w} \mid (w, \hat{w}) \in \mathcal{I}_{N_1, \gamma}\}$ is measurable. -/
theorem measurableSet_infoSublevelSet_slice [MeasurableSpace W] (P_W_hat : Kernel W W)
    (Q : Measure W) (N₁ : ℕ) (γ : ℝ) (w : W) :
    MeasurableSet {w' : W | (w, w') ∈ infoSublevelSet P_W_hat Q N₁ γ} :=
  (Measure.measurable_rnDeriv (P_W_hat w) Q).ennreal_toReal measurableSet_Iic

/-- The log-density sublevel set from Verdú's non-asymptotic covering lemma (Verdú 2015, Lemma 4,
cited at `main.tex`, line 338). -/
def logInfoSublevelSet [MeasurableSpace W] (P_W_hat : Kernel W W) (Q : Measure W) (N₁ : ℕ)
    (γ : ℝ) : Set (W × W) :=
  {p : W × W | ((P_W_hat p.1).rnDeriv Q p.2).toReal ≤ (N₁ : ℝ) * Real.exp (-γ)}

/-- Definitional unfolding of `logInfoSublevelSet`. -/
theorem logInfoSublevelSet_def [MeasurableSpace W] (P_W_hat : Kernel W W) (Q : Measure W) (N₁ : ℕ)
    (γ : ℝ) : logInfoSublevelSet P_W_hat Q N₁ γ =
      {p : W × W | ((P_W_hat p.1).rnDeriv Q p.2).toReal ≤ (N₁ : ℝ) * Real.exp (-γ)} := by rfl

/-- Membership characterization for `logInfoSublevelSet`. -/
@[simp, grind =] theorem mem_logInfoSublevelSet_iff [MeasurableSpace W] {P_W_hat : Kernel W W}
    {Q : Measure W} {N₁ : ℕ} {γ : ℝ} {p : W × W} : p ∈ logInfoSublevelSet P_W_hat Q N₁ γ ↔
      ((P_W_hat p.1).rnDeriv Q p.2).toReal ≤ (N₁ : ℝ) * Real.exp (-γ) := by rfl

/-- For fixed $w$, the slice of `logInfoSublevelSet` is measurable. -/
theorem measurableSet_logInfoSublevelSet_slice [MeasurableSpace W] (P_W_hat : Kernel W W)
    (Q : Measure W) (N₁ : ℕ) (γ : ℝ) (w : W) :
    MeasurableSet {w' : W | (w, w') ∈ logInfoSublevelSet P_W_hat Q N₁ γ} :=
  (Measure.measurable_rnDeriv (P_W_hat w) Q).ennreal_toReal measurableSet_Iic

/-- For $N_1 \ge 1$ and any $\gamma \in \mathbb{R}$, $\log(N_1) - \gamma \le N_1 e^{-\gamma}$. -/
theorem log_sub_le_mul_exp_neg {N₁ : ℕ} (hN₁ : 1 ≤ N₁) (γ : ℝ) :
    Real.log (N₁ : ℝ) - γ ≤ (N₁ : ℝ) * Real.exp (-γ) := by
  have h1 := Real.add_one_le_exp (Real.log (N₁ : ℝ) - γ)
  rw [sub_eq_add_neg, Real.exp_add, Real.exp_log (Nat.cast_pos.mpr hN₁)] at h1; linarith

/-- For $N_1 \ge 1$, `infoSublevelSet` is contained in `logInfoSublevelSet`. -/
theorem infoSublevelSet_subset_logInfoSublevelSet [MeasurableSpace W] (P_W_hat : Kernel W W)
    (Q : Measure W) {N₁ : ℕ} (hN₁ : 1 ≤ N₁) (γ : ℝ) :
    infoSublevelSet P_W_hat Q N₁ γ ⊆ logInfoSublevelSet P_W_hat Q N₁ γ :=
  fun _ hp ↦ le_trans hp (log_sub_le_mul_exp_neg hN₁ γ)

/-- Elementary exponential bound $(1 - q)^N \le \exp(-N q)$ for $q \in [0, 1]$. -/
theorem one_sub_pow_le_exp_neg_mul {q : ℝ} (hq₁ : q ≤ 1) (N : ℕ) :
    (1 - q) ^ N ≤ Real.exp (-(N : ℝ) * q) := by
  have h1 : 1 - q ≤ Real.exp (-q) := by linarith [Real.add_one_le_exp (-q)]
  exact (pow_le_pow_left₀ (sub_nonneg.mpr hq₁) h1 N).trans_eq (by rw [← Real.exp_nat_mul]; ring_nf)

/-- Elementary convexity bound $\exp(-c u) \le (1 - u) + \exp(-c)$ for $u \in [0, 1]$. -/
theorem exp_neg_mul_le_one_sub_add_exp_neg {u : ℝ} (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1) (c : ℝ) :
    Real.exp (-c * u) ≤ (1 - u) + Real.exp (-c) := by
  have hconv := convexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ (-c))
    (sub_nonneg.mpr hu₁) hu₀ (sub_add_cancel 1 u)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
  rw [show u * (-c) = -c * u by ring] at hconv
  linarith [mul_le_mul_of_nonneg_right hu₁ (Real.exp_nonneg (-c))]

variable [NormedAddCommGroup W] [MeasurableSpace W] [OpensMeasurableSpace W]

/-- Change-of-measure inequality on $\mathcal{F}_\epsilon \cap \mathcal{I}_{N_1, \gamma}^{\log}$. -/
theorem measureReal_inter_logInfoSublevelSet_le (P_W_hat : Kernel W W) (Q : Measure W)
    [IsProbabilityMeasure Q] (w : W) [IsProbabilityMeasure (P_W_hat w)] (h_ac : P_W_hat w ≪ Q)
    (ε : ℝ) (N₁ : ℕ) (γ : ℝ) : Real.exp γ * (P_W_hat w).real
      {w' : W | (w, w') ∈ distortionBall ε ∩ logInfoSublevelSet P_W_hat Q N₁ γ} ≤
      (N₁ : ℝ) * Q.real {w' : W | (w, w') ∈ distortionBall ε} := by
  set A : Set W := {w' : W | (w, w') ∈ distortionBall ε ∩ logInfoSublevelSet P_W_hat Q N₁ γ}
  have hA_meas : MeasurableSet A := (measurableSet_distortionBall_slice w ε).inter
    (measurableSet_logInfoSublevelSet_slice P_W_hat Q N₁ γ w)
  have h_rn : (P_W_hat w).real A ≤ (N₁ : ℝ) * Real.exp (-γ) * Q.real A := by
    rw [← Measure.setIntegral_toReal_rnDeriv h_ac A]
    exact (setIntegral_mono_on (Measure.integrableOn_toReal_rnDeriv (measure_ne_top _ _))
      (integrableOn_const (measure_ne_top _ _)) hA_meas fun _ hw' ↦ hw'.2).trans_eq
      (by rw [setIntegral_const, smul_eq_mul, mul_comm])
  have h_le : (P_W_hat w).real A ≤
      (N₁ : ℝ) * Real.exp (-γ) * Q.real {w' : W | (w, w') ∈ distortionBall ε} :=
    h_rn.trans (mul_le_mul_of_nonneg_left (measureReal_mono fun _ hw' ↦ hw'.1) (by positivity))
  calc Real.exp γ * (P_W_hat w).real A
      ≤ Real.exp γ * ((N₁ : ℝ) * Real.exp (-γ) * Q.real {w' : W | (w, w') ∈ distortionBall ε}) :=
        mul_le_mul_of_nonneg_left h_le (Real.exp_nonneg γ)
    _ = (N₁ : ℝ) * (Real.exp γ * Real.exp (-γ)) * Q.real {w' : W | (w, w') ∈ distortionBall ε} := by
        ring
    _ = (N₁ : ℝ) * Q.real {w' : W | (w, w') ∈ distortionBall ε} := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

/-- Verdú's non-asymptotic covering lemma for `logInfoSublevelSet` (`main.tex`, lines 338–341). -/
theorem verdu_covering_logInfoSublevelSet (P_W_hat : Kernel W W) (Q : Measure W)
    [IsProbabilityMeasure Q] (w : W) [IsProbabilityMeasure (P_W_hat w)] (h_ac : P_W_hat w ≪ Q)
    (ε : ℝ) (N₁ : ℕ) (γ : ℝ) :
    (codebookMeasure Q N₁).real {c : Fin N₁ → W | ∀ i : Fin N₁, (w, c i) ∉ distortionBall ε} ≤
      (P_W_hat w).real {w' : W | (w, w') ∉ distortionBall ε ∩ logInfoSublevelSet P_W_hat Q N₁ γ} +
        Real.exp (-Real.exp γ) := by
  set A : Set W := {w' : W | (w, w') ∈ distortionBall ε ∩ logInfoSublevelSet P_W_hat Q N₁ γ}
  have hA_meas : MeasurableSet A := (measurableSet_distortionBall_slice w ε).inter
    (measurableSet_logInfoSublevelSet_slice P_W_hat Q N₁ γ w)
  rw [codebookMeasure_real_forall_not_mem_distortionBall Q N₁ w ε]
  have h1 := one_sub_pow_le_exp_neg_mul
    (measureReal_le_one Q {w' : W | (w, w') ∈ distortionBall ε}) N₁
  have h2 := measureReal_inter_logInfoSublevelSet_le P_W_hat Q w h_ac ε N₁ γ
  have h3 : Real.exp (-(N₁ : ℝ) * Q.real {w' : W | (w, w') ∈ distortionBall ε}) ≤
      Real.exp (-Real.exp γ * (P_W_hat w).real A) := Real.exp_le_exp.mpr (by linarith)
  have h4 := exp_neg_mul_le_one_sub_add_exp_neg
    (measureReal_nonneg : 0 ≤ (P_W_hat w).real A) (measureReal_le_one (P_W_hat w) A) (Real.exp γ)
  have hcompl : 1 - (P_W_hat w).real A = (P_W_hat w).real
      {w' : W | (w, w') ∉ distortionBall ε ∩ logInfoSublevelSet P_W_hat Q N₁ γ} := by
    rw [← probReal_compl_eq_one_sub hA_meas]; rfl
  linarith

/-- Verdú's non-asymptotic covering lemma for `infoSublevelSet` (`main.tex`, Eq. (18)). -/
theorem verdu_covering_infoSublevelSet (P_W_hat : Kernel W W) (Q : Measure W)
    [IsProbabilityMeasure Q] (w : W) [IsProbabilityMeasure (P_W_hat w)] (h_ac : P_W_hat w ≪ Q)
    (ε : ℝ) {N₁ : ℕ} (hN₁ : 1 ≤ N₁) (γ : ℝ) :
    (codebookMeasure Q N₁).real {c : Fin N₁ → W | ∀ i : Fin N₁, (w, c i) ∉ distortionBall ε} ≤
      (P_W_hat w).real {w' : W | (w, w') ∉ distortionBall ε ∩ infoSublevelSet P_W_hat Q N₁ γ} +
        Real.exp (-Real.exp γ) := by
  refine (verdu_covering_logInfoSublevelSet P_W_hat Q w h_ac ε N₁ γ).trans (add_le_add_left ?_ _)
  exact measureReal_mono fun _ hw' hmem ↦
    hw' ⟨hmem.1, infoSublevelSet_subset_logInfoSublevelSet P_W_hat Q hN₁ γ hmem.2⟩

/-- For $\gamma \ge 0$, Verdú's covering bound also implies the form printed in Eq. (18)
(`main.tex`, line 340). -/
theorem verdu_covering_infoSublevelSet_neg_exp (P_W_hat : Kernel W W) (Q : Measure W)
    [IsProbabilityMeasure Q] (w : W) [IsProbabilityMeasure (P_W_hat w)] (h_ac : P_W_hat w ≪ Q)
    (ε : ℝ) {N₁ : ℕ} (hN₁ : 1 ≤ N₁) {γ : ℝ} (hγ : 0 ≤ γ) :
    (codebookMeasure Q N₁).real {c : Fin N₁ → W | ∀ i : Fin N₁, (w, c i) ∉ distortionBall ε} ≤
      (P_W_hat w).real {w' : W | (w, w') ∉ distortionBall ε ∩ infoSublevelSet P_W_hat Q N₁ γ} +
        Real.exp (-Real.exp (-γ)) := by
  refine (verdu_covering_infoSublevelSet P_W_hat Q w h_ac ε hN₁ γ).trans (add_le_add_right ?_ _)
  exact Real.exp_le_exp.mpr (by linarith [Real.exp_le_exp.mpr (by linarith : -γ ≤ γ)])

end VerduCovering

/-! ### 3. Polynomial Inequality, Multi-Block Covering, and Failure Probability $\tau_\epsilon$ -/

section MultiBlockAndFailureProb

/-- The polynomial inequality $(x + y)^n \le x^n + n y$ for $x, y \ge 0$ with $x + y \le 1$ and $n
\in \mathbb{N}$ (`main.tex`, Section V, line 351). -/
theorem add_pow_le_pow_add_mul {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x + y ≤ 1) (n : ℕ) :
    (x + y) ^ n ≤ x ^ n + (n : ℝ) * y := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hxm : x ^ m ≤ 1 := pow_le_one₀ hx (by linarith)
    calc (x + y) ^ (m + 1) = (x + y) ^ m * (x + y) := pow_succ (x + y) m
      _ ≤ (x ^ m + (m : ℝ) * y) * (x + y) := mul_le_mul_of_nonneg_right ih (by linarith)
      _ = x ^ (m + 1) + x ^ m * y + (m : ℝ) * ((x + y) * y) := by rw [pow_succ]; ring
      _ ≤ x ^ (m + 1) + 1 * y + (m : ℝ) * (1 * y) := by
          have h1 : x ^ m * y ≤ 1 * y := mul_le_mul_of_nonneg_right hxm hy
          have h2 : (m : ℝ) * ((x + y) * y) ≤ (m : ℝ) * (1 * y) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hxy hy) (Nat.cast_nonneg m)
          linarith
      _ = x ^ (m + 1) + ((m + 1 : ℕ) : ℝ) * y := by push_cast; ring

/-- Bernoulli-type companion inequality $1 \le x^n + n(1 - x)$ for $x \in [0, 1]$ and $n \in
\mathbb{N}$ (`main.tex`, Section V, line 351). -/
theorem one_le_pow_add_mul_one_sub {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (n : ℕ) :
    1 ≤ x ^ n + (n : ℝ) * (1 - x) := by
  simpa using add_pow_le_pow_add_mul hx₀ (sub_nonneg.mpr hx₁) (by linarith) n

variable {W : Type*} [NormedAddCommGroup W] [MeasurableSpace W]

/-- The pointwise multi-block failure probability bound at $w \in \mathcal{W}$ (`main.tex`, Section
V, Eq. (19), lines 343–350). -/
def oneShotPointwiseBound (P_W_hat : Kernel W W) (Q : Measure W) (ε : ℝ)
    (N₁ N₂ : ℕ) (γ : ℝ) (w : W) : ℝ :=
  ((P_W_hat w).real {w' : W | (w, w') ∉ distortionBall ε}) ^ N₂ +
    (N₂ : ℝ) * Real.exp (-Real.exp γ) +
    (N₂ : ℝ) * (P_W_hat w).real {w' : W | (w, w') ∉ infoSublevelSet P_W_hat Q N₁ γ}

/-- Definitional unfolding of `oneShotPointwiseBound`. -/
theorem oneShotPointwiseBound_def (P_W_hat : Kernel W W) (Q : Measure W) (ε : ℝ)
    (N₁ N₂ : ℕ) (γ : ℝ) (w : W) :
    oneShotPointwiseBound P_W_hat Q ε N₁ N₂ γ w =
      ((P_W_hat w).real {w' : W | (w, w') ∉ distortionBall ε}) ^ N₂ +
        (N₂ : ℝ) * Real.exp (-Real.exp γ) +
        (N₂ : ℝ) * (P_W_hat w).real {w' : W | (w, w') ∉ infoSublevelSet P_W_hat Q N₁ γ} := by rfl

/-- Proof of the multi-block failure bound (Eq. (19), `main.tex`, lines
343–350). -/
theorem multiBlock_covering_infoSublevelSet [OpensMeasurableSpace W]
    (P_W_hat : Kernel W W) (Q : Measure W) [IsProbabilityMeasure Q]
    (w : W) [IsProbabilityMeasure (P_W_hat w)] (h_ac : P_W_hat w ≪ Q) (ε : ℝ)
    {N N₁ N₂ : ℕ} (hN₁ : 1 ≤ N₁) (hN_prod : N₁ * N₂ ≤ N) {γ : ℝ} (hγ : 0 ≤ γ)
    (h_cond_c : (P_W_hat w).real
        {w' : W | (w, w') ∉ distortionBall ε ∩ infoSublevelSet P_W_hat Q N₁ γ} +
        Real.exp (-Real.exp (-γ)) ≤ 1) :
    (codebookMeasure Q N).real {c : Fin N → W | ∀ i : Fin N, (w, c i) ∉ distortionBall ε} ≤
      oneShotPointwiseBound P_W_hat Q ε N₁ N₂ γ w := by
  set q := Q.real {w' : W | (w, w') ∈ distortionBall ε}
  set F_c : Set W := {w' : W | (w, w') ∉ distortionBall ε}
  set I_c : Set W := {w' : W | (w, w') ∉ infoSublevelSet P_W_hat Q N₁ γ}
  set FI_c : Set W := {w' : W | (w, w') ∉ distortionBall ε ∩ infoSublevelSet P_W_hat Q N₁ γ}
  have h1 : (codebookMeasure Q N).real
      {c : Fin N → W | ∀ i : Fin N, (w, c i) ∉ distortionBall ε} = (1 - q) ^ N :=
    codebookMeasure_real_forall_not_mem_distortionBall Q N w ε
  have h2 : (1 - q) ^ N ≤ ((1 - q) ^ N₁) ^ N₂ := by
    rw [← pow_mul]; exact pow_le_pow_of_le_one (sub_nonneg.mpr (measureReal_le_one Q _))
      (sub_le_self 1 measureReal_nonneg) hN_prod
  have h_verdu : (1 - q) ^ N₁ ≤ (P_W_hat w).real FI_c + Real.exp (-Real.exp γ) := by
    rw [← codebookMeasure_real_forall_not_mem_distortionBall Q N₁ w ε]
    exact verdu_covering_infoSublevelSet P_W_hat Q w h_ac ε hN₁ γ
  have h3 : ((1 - q) ^ N₁) ^ N₂ ≤ ((P_W_hat w).real FI_c + Real.exp (-Real.exp γ)) ^ N₂ :=
    pow_le_pow_left₀ (pow_nonneg (sub_nonneg.mpr (measureReal_le_one Q _)) N₁) h_verdu N₂
  have hexp_le : Real.exp (-Real.exp γ) ≤ Real.exp (-Real.exp (-γ)) :=
    Real.exp_le_exp.mpr (by linarith [Real.exp_le_exp.mpr (by linarith : -γ ≤ γ)])
  have hFI_eq : (P_W_hat w).real F_c + (P_W_hat w).real (F_cᶜ ∩ I_c) = (P_W_hat w).real FI_c := by
    have hF_meas : MeasurableSet F_c := (measurableSet_distortionBall_slice w ε).compl
    have hI_meas : MeasurableSet I_c := (measurableSet_infoSublevelSet_slice P_W_hat Q N₁ γ w).compl
    have hdisj : Disjoint F_c (F_cᶜ ∩ I_c) := disjoint_compl_right.mono_right inter_subset_left
    have hunion : F_c ∪ (F_cᶜ ∩ I_c) = FI_c := by
      ext x; exact ⟨fun h ↦ h.elim (fun hF hFI ↦ hF hFI.1) (fun hI hFI ↦ hI.2 hFI.2), fun hFI ↦ by
        by_cases hF : (w, x) ∈ distortionBall ε
        · exact Or.inr ⟨fun hFc ↦ hFc hF, fun hI ↦ hFI ⟨hF, hI⟩⟩
        · exact Or.inl hF⟩
    rw [← measureReal_union hdisj (hF_meas.compl.inter hI_meas), hunion]
  set x := (P_W_hat w).real F_c; set y := (P_W_hat w).real (F_cᶜ ∩ I_c) + Real.exp (-Real.exp γ)
  have hxy_eq : (P_W_hat w).real FI_c + Real.exp (-Real.exp γ) = x + y := by
    dsimp [x, y]; linarith [hFI_eq]
  have h4 : ((P_W_hat w).real FI_c + Real.exp (-Real.exp γ)) ^ N₂ ≤ x ^ N₂ + (N₂ : ℝ) * y := by
    rw [hxy_eq]; exact add_pow_le_pow_add_mul measureReal_nonneg (by positivity)
      (by linarith [h_cond_c, hexp_le, hxy_eq]) N₂
  have h_sub_I : (P_W_hat w).real (F_cᶜ ∩ I_c) ≤ (P_W_hat w).real I_c :=
    measureReal_mono inter_subset_right
  have h5 : x ^ N₂ + (N₂ : ℝ) * y ≤ oneShotPointwiseBound P_W_hat Q ε N₁ N₂ γ w := by
    dsimp [x, y, oneShotPointwiseBound]
    linarith [mul_le_mul_of_nonneg_left h_sub_I (Nat.cast_nonneg N₂)]
  linarith

/-- The expected one-shot failure bound inside the infimum defining $\tau_\epsilon$ (`main.tex`,
Theorem 2, lines 205–207). -/
def oneShotFailureTerm (P_W Q : Measure W) (ε : ℝ) (P_W_hat : Kernel W W) (N₁ N₂ : ℕ) (γ : ℝ) : ℝ :=
  (∫ w, ((P_W_hat w).real {w' : W | (w, w') ∉ distortionBall ε}) ^ N₂ ∂P_W) +
    (N₂ : ℝ) * Real.exp (-Real.exp γ) + (N₂ : ℝ) * ∫ w, (P_W_hat w).real
      {w' : W | (w, w') ∉ infoSublevelSet P_W_hat Q N₁ γ} ∂P_W

/-- Definitional unfolding of `oneShotFailureTerm`. -/
theorem oneShotFailureTerm_def (P_W Q : Measure W) (ε : ℝ) (P_W_hat : Kernel W W)
    (N₁ N₂ : ℕ) (γ : ℝ) : oneShotFailureTerm P_W Q ε P_W_hat N₁ N₂ γ =
      (∫ w, ((P_W_hat w).real {w' : W | (w, w') ∉ distortionBall ε}) ^ N₂ ∂P_W) +
        (N₂ : ℝ) * Real.exp (-Real.exp γ) + (N₂ : ℝ) * ∫ w, (P_W_hat w).real
          {w' : W | (w, w') ∉ infoSublevelSet P_W_hat Q N₁ γ} ∂P_W := by rfl

/-- Admissibility predicate for $(P_{\hat{W}|W}, N_1, N_2, \gamma)$ (`main.tex`, lines 213–218). -/
structure IsAdmissibleOneShotParam (P_W Q : Measure W) (N : ℕ) (ε : ℝ)
    (P_W_hat : Kernel W W) (N₁ N₂ : ℕ) (γ : ℝ) : Prop where
  isMarkovKernel : IsMarkovKernel P_W_hat
  absCont : ∀ᵐ w ∂P_W, P_W_hat w ≪ Q
  one_le_N₁ : 1 ≤ N₁
  one_le_N₂ : 1 ≤ N₂
  gamma_pos : 0 < γ
  cond_a : N₁ * N₂ ≤ N
  cond_b : ∀ᵐ w ∂P_W, 1 < ((P_W_hat w).real {w' : W | (w, w') ∉ distortionBall ε}) ^ N₂ +
      (N₂ : ℝ) * (1 - (P_W_hat w).real {w' : W | (w, w') ∉ distortionBall ε})
  cond_c : ∀ᵐ w ∂P_W, (P_W_hat w).real
      {w' : W | (w, w') ∉ distortionBall ε ∩ infoSublevelSet P_W_hat Q N₁ γ} +
      Real.exp (-Real.exp (-γ)) ≤ 1
  integrable_distortion :
    Integrable (fun w ↦ ((P_W_hat w).real {w' : W | (w, w') ∉ distortionBall ε}) ^ N₂) P_W
  integrable_info : Integrable (fun w ↦ (P_W_hat w).real
      {w' : W | (w, w') ∉ infoSublevelSet P_W_hat Q N₁ γ}) P_W

/-- The one-shot failure probability $\tau_\epsilon$ (`main.tex`, Theorem 2, lines 204–218). -/
def oneShotFailureProb (P_W Q : Measure W) (N : ℕ) (ε : ℝ) : ℝ :=
  sInf {t : ℝ | ∃ (P_W_hat : Kernel W W) (N₁ N₂ : ℕ) (γ : ℝ),
    IsAdmissibleOneShotParam P_W Q N ε P_W_hat N₁ N₂ γ ∧
    t = oneShotFailureTerm P_W Q ε P_W_hat N₁ N₂ γ}

/-- Definitional unfolding of `oneShotFailureProb`. -/
theorem oneShotFailureProb_def (P_W Q : Measure W) (N : ℕ) (ε : ℝ) :
    oneShotFailureProb P_W Q N ε =
      sInf {t : ℝ | ∃ (P_W_hat : Kernel W W) (N₁ N₂ : ℕ) (γ : ℝ),
        IsAdmissibleOneShotParam P_W Q N ε P_W_hat N₁ N₂ γ ∧
        t = oneShotFailureTerm P_W Q ε P_W_hat N₁ N₂ γ} := by rfl

/-- Every `oneShotFailureTerm` is nonnegative. -/
theorem oneShotFailureTerm_nonneg (P_W Q : Measure W) (ε : ℝ)
    (P_W_hat : Kernel W W) (N₁ N₂ : ℕ) (γ : ℝ) :
    0 ≤ oneShotFailureTerm P_W Q ε P_W_hat N₁ N₂ γ := by
  unfold oneShotFailureTerm
  refine add_nonneg (add_nonneg (integral_nonneg fun _ ↦ pow_nonneg measureReal_nonneg N₂)
    (by positivity)) (mul_nonneg (Nat.cast_nonneg N₂) (integral_nonneg fun _ ↦ measureReal_nonneg))

/-- The infimum failure probability $\tau_\epsilon$ is nonnegative. -/
theorem oneShotFailureProb_nonneg (P_W Q : Measure W) (N : ℕ) (ε : ℝ) :
    0 ≤ oneShotFailureProb P_W Q N ε := by
  refine Real.sInf_nonneg ?_
  rintro t ⟨P_W_hat, N₁, N₂, γ, _, rfl⟩; exact oneShotFailureTerm_nonneg P_W Q ε P_W_hat N₁ N₂ γ

variable [SecondCountableTopology W] [OpensMeasurableSpace W]

/-- Measurability of the joint distortion failure event on $W \times W^N$. -/
theorem measurableSet_vqFailureSet (N : ℕ) (ε : ℝ) :
    MeasurableSet {p : W × (Fin N → W) | ∀ i : Fin N, (p.1, p.2 i) ∉ distortionBall ε} := by
  have h_eq : {p : W × (Fin N → W) | ∀ i : Fin N, (p.1, p.2 i) ∉ distortionBall ε} =
      ⋂ i : Fin N, {p : W × (Fin N → W) | (p.1, p.2 i) ∉ distortionBall ε} := by ext p; simp
  rw [h_eq]; refine MeasurableSet.iInter fun i ↦ ?_
  have hm : Measurable (fun p : W × (Fin N → W) ↦ (p.1, p.2 i)) :=
    measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)
  exact hm (measurableSet_distortionBall (W := W) ε).compl

/-- Averaging Eq. (19) over $W \sim P_W$ bounds the distortion failure probability under $P_W
\otimes Q^{\otimes N}$ by `oneShotFailureTerm` (`main.tex`, Section V, line 354). -/
theorem prob_vqEncoder_gt_le_oneShotFailureTerm
    (P_W Q : Measure W) [IsProbabilityMeasure P_W] [IsProbabilityMeasure Q]
    (N : ℕ) [NeZero N] (ε : ℝ) (P_W_hat : Kernel W W) (N₁ N₂ : ℕ) (γ : ℝ)
    (hadm : IsAdmissibleOneShotParam P_W Q N ε P_W_hat N₁ N₂ γ) :
    (P_W.prod (codebookMeasure Q N)).real
        {p : W × (Fin N → W) | ε < ‖p.1 - p.2 (vqEncoder p.1 p.2)‖} ≤
      oneShotFailureTerm P_W Q ε P_W_hat N₁ N₂ γ := by
  have : IsMarkovKernel P_W_hat := hadm.isMarkovKernel
  set E : Set (W × (Fin N → W)) := {p | ∀ i : Fin N, (p.1, p.2 i) ∉ distortionBall ε}
  have hE_eq : {p : W × (Fin N → W) | ε < ‖p.1 - p.2 (vqEncoder p.1 p.2)‖} = E := by
    ext p; exact lt_norm_sub_vqEncoder_iff p.1 p.2 ε
  rw [hE_eq]; have hE_meas : MeasurableSet E := measurableSet_vqFailureSet N ε
  have h_prod : (P_W.prod (codebookMeasure Q N)).real E =
      ∫ w, (codebookMeasure Q N).real (Prod.mk w ⁻¹' E) ∂P_W := by
    rw [measureReal_def, Measure.prod_apply hE_meas,
      ← integral_toReal (measurable_measure_prodMk_left hE_meas).aemeasurable
        (ae_of_all _ fun w ↦ measure_lt_top (codebookMeasure Q N) _)]; rfl
  rw [h_prod]
  have h_int_lhs : Integrable (fun w ↦ (codebookMeasure Q N).real (Prod.mk w ⁻¹' E)) P_W :=
    Integrable.of_mem_Icc 0 1 (measurable_measure_prodMk_left hE_meas).ennreal_toReal.aemeasurable
      (ae_of_all _ fun _ ↦ ⟨measureReal_nonneg, measureReal_le_one (codebookMeasure Q N) _⟩)
  have h_int_d : Integrable (fun w ↦ ((P_W_hat w).real {w' : W | (w, w') ∉ distortionBall ε}) ^ N₂ +
        (N₂ : ℝ) * Real.exp (-Real.exp γ)) P_W :=
    hadm.integrable_distortion.add (integrable_const _)
  have h_int_i : Integrable (fun w ↦ (N₂ : ℝ) * (P_W_hat w).real
      {w' : W | (w, w') ∉ infoSublevelSet P_W_hat Q N₁ γ}) P_W :=
    hadm.integrable_info.const_mul (N₂ : ℝ)
  have h_ae : ∀ᵐ w ∂P_W, (codebookMeasure Q N).real (Prod.mk w ⁻¹' E) ≤
      oneShotPointwiseBound P_W_hat Q ε N₁ N₂ γ w := by
    filter_upwards [hadm.absCont, hadm.cond_c] with w h_ac hc
    exact multiBlock_covering_infoSublevelSet P_W_hat Q w h_ac ε
      hadm.one_le_N₁ hadm.cond_a hadm.gamma_pos.le hc
  calc ∫ w, (codebookMeasure Q N).real (Prod.mk w ⁻¹' E) ∂P_W
      ≤ ∫ w, oneShotPointwiseBound P_W_hat Q ε N₁ N₂ γ w ∂P_W :=
        integral_mono_ae h_int_lhs (h_int_d.add h_int_i) h_ae
    _ = oneShotFailureTerm P_W Q ε P_W_hat N₁ N₂ γ := by
        unfold oneShotPointwiseBound oneShotFailureTerm
        rw [integral_add h_int_d h_int_i,
          integral_add hadm.integrable_distortion (integrable_const _),
          integral_const, probReal_univ, one_smul, integral_const_mul]

/-- Taking the infimum over all admissible parameters yields $\mathbb{P}(\|W -
\tilde{W}_{\mathbf{U}}[\mathcal{E}_{\mathrm{VQ}}(W, \mathbf{U})]\| > \epsilon) \le \tau_\epsilon$
(`main.tex`, Section V, line 333). -/
theorem prob_vqEncoder_gt_le_oneShotFailureProb
    (P_W Q : Measure W) [IsProbabilityMeasure P_W] [IsProbabilityMeasure Q]
    (N : ℕ) [NeZero N] (ε : ℝ)
    (hadm : ∃ P_W_hat N₁ N₂ γ, IsAdmissibleOneShotParam P_W Q N ε P_W_hat N₁ N₂ γ) :
    (P_W.prod (codebookMeasure Q N)).real
        {p : W × (Fin N → W) | ε < ‖p.1 - p.2 (vqEncoder p.1 p.2)‖} ≤
      oneShotFailureProb P_W Q N ε := by
  rcases hadm with ⟨P₀, N₁₀, N₂₀, γ₀, h₀⟩
  refine le_csInf ⟨oneShotFailureTerm P_W Q ε P₀ N₁₀ N₂₀ γ₀, P₀, N₁₀, N₂₀, γ₀, h₀, rfl⟩ ?_
  rintro t ⟨P_W_hat, N₁, N₂, γ, h, rfl⟩
  exact prob_vqEncoder_gt_le_oneShotFailureTerm P_W Q N ε P_W_hat N₁ N₂ γ h

end MultiBlockAndFailureProb

end Papers.arxiv_2406_08193
