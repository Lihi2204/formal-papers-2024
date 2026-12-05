module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Y. V. Semenova, S. G. Solodky, "An optimal
   method for high order mixed derivatives of bivariate functions", arXiv:2407.03327,
   https://arxiv.org/abs/2407.03327. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2407_03327/README.md.
-/

public import Papers.arxiv_2407_03327.TruncationErrorC
public import Papers.arxiv_2407_03327.EstimateL2

import Mathlib.Tactic.Positivity

/-!
# Section 3: Uniform $C(Q)$ Accuracy and Information Complexity of the Hyperbolic-Cross Method

Combines the $C(Q)$ truncation and perturbation error bounds from `TruncationErrorC` and
`TruncationPerturbation` with the logarithmic balancing infrastructure in `EstimateL2` to prove
the main Section 3 estimates in Lean with standard axioms.

## Main declarations

* **Rate and parameter helpers**:
  `Papers.arxiv_2407_03327.hcErrorRateC`,
  `Papers.arxiv_2407_03327.boxOptParamC`.
* **Section 3 theorems**:
  `Papers.arxiv_2407_03327.contToL2_mixedDerivC_eq`,
  `Papers.arxiv_2407_03327.box_truncation_error_C`,
  `Papers.arxiv_2407_03327.hc_truncation_error_C` (Lemma 3.1 / `\label{lemma_BoundErrHCC}`),
  `Papers.arxiv_2407_03327.hc_full_error_C`,
  `Papers.arxiv_2407_03327.hc_accuracy_C` (Theorem 3.1 / `\label{Th2}`),
  `Papers.arxiv_2407_03327.hc_algo_accuracy_and_card_C` (Corollary 3.2 / `\label{Cor2}`),
  `Papers.arxiv_2407_03327.box_accuracy_and_card_C` (Remark 3.6 / `\label{Rem2}`),
  `Papers.arxiv_2407_03327.hc_vs_box_exponents_C`.

## Source correspondence

* `Cmam_Ver4_ForArxiv.tex` (`arXiv:2407.03327v1`), Section 3:
  - Lemma 3.1: `hc_truncation_error_C`.
  - Remark 3.2 (p. 11): `contToL2_mixedDerivC_eq`.
  - Theorem 3.1: `hc_accuracy_C`.
  - Corollary 3.2: `hc_algo_accuracy_and_card_C`.
  - Remark 3.6: `box_truncation_error_C`, `box_accuracy_and_card_C`,
    `hc_vs_box_exponents_C`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace Papers.arxiv_2407_03327

/-! ### 1. Uniform $C(Q)$ Error Rate and Box Discretization Parameter -/

/-- Optimal $C(Q)$ accuracy rate
$\bigl(\delta \ln^{1/s - 1/p}(1/\delta)\bigr)^{(\mu - 2r + 1/s - 3/2)/(\mu - 1/p + 1/s)}
\ln^{2 - 1/s}(1/\delta)$. -/
@[expose] def hcErrorRateC (r : ℕ) (s μ : ℝ) (p : ℝ≥0∞) (δ : ℝ) : ℝ :=
  (δ * Real.log (1 / δ) ^ (1 / s - invExp p)) ^
      ((μ - 2 * (r : ℝ) + 1 / s - 3 / 2) / (μ - invExp p + 1 / s)) *
    Real.log (1 / δ) ^ (2 - 1 / s)

/-- Definitional unfolding of `hcErrorRateC`. -/
theorem hcErrorRateC_def (r : ℕ) (s μ : ℝ) (p : ℝ≥0∞) (δ : ℝ) :
    hcErrorRateC r s μ p δ =
      (δ * Real.log (1 / δ) ^ (1 / s - invExp p)) ^
          ((μ - 2 * (r : ℝ) + 1 / s - 3 / 2) / (μ - invExp p + 1 / s)) *
        Real.log (1 / δ) ^ (2 - 1 / s) := rfl

/-- Strict positivity of `hcErrorRateC r s μ p δ` for $0 < \delta < 1$. -/
theorem hcErrorRateC_pos (r : ℕ) {s μ : ℝ} (p : ℝ≥0∞) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    0 < hcErrorRateC r s μ p δ := by
  rw [hcErrorRateC_def]
  have hlog : 0 < Real.log (1 / δ) := Real.log_pos (one_lt_one_div hδ0 hδ1)
  exact mul_pos
    (Real.rpow_pos_of_pos (mul_pos hδ0 (Real.rpow_pos_of_pos hlog _)) _)
    (Real.rpow_pos_of_pos hlog _)

/-- Optimal square-box discretization parameter in the $C(Q)$ metric:
$\delta^{-1 / (\mu + 2r - 2/p + 1/s + 3/2)}$. -/
@[expose] def boxOptParamC (r : ℕ) (s μ : ℝ) (p : ℝ≥0∞) (δ : ℝ) : ℝ :=
  δ ^ (-(1 / (μ + 2 * (r : ℝ) - 2 * invExp p + 1 / s + 3 / 2)))

/-- Definitional unfolding of `boxOptParamC`. -/
theorem boxOptParamC_def (r : ℕ) (s μ : ℝ) (p : ℝ≥0∞) (δ : ℝ) :
    boxOptParamC r s μ p δ =
      δ ^ (-(1 / (μ + 2 * (r : ℝ) - 2 * invExp p + 1 / s + 3 / 2))) := rfl

/-- Strict positivity of `boxOptParamC r s μ p δ` for $0 < \delta$. -/
theorem boxOptParamC_pos (r : ℕ) (s μ : ℝ) (p : ℝ≥0∞) {δ : ℝ} (hδ0 : 0 < δ) :
    0 < boxOptParamC r s μ p δ := by
  rw [boxOptParamC_def]
  exact Real.rpow_pos_of_pos hδ0 _

/-! ### 2. $C(Q)$–$L_2(Q)$ Consistency and Full Truncation Error Bounds -/

/-- Under $r \ge 1$, $1 \le s$, and $\mu > 2r - 1/s + 3/2$, the uniform mixed derivative
`mixedDerivC r f` embeds via `contToL2` to `mixedDerivL2 r f`. -/
theorem contToL2_mixedDerivC_eq {r : ℕ} (hr : 1 ≤ r) {s μ : ℝ} (hs : 1 ≤ s)
    (hμ : 2 * (r : ℝ) - 1 / s + 3 / 2 < μ) {f : L2Square}
    (hf : MemSmoothnessSpace s μ f) :
    contToL2 (mixedDerivC r f) = mixedDerivL2 r f :=
  contToL2_mixedDerivC_of_summable r (summable_mixedDerivC_term hr hs hμ hf)

private lemma fourierLegendreCoeff_eq_zero_of_smoothnessNorm_zero {s μ : ℝ} (hs : 1 ≤ s)
    {f : L2Square} (hf : MemSmoothnessSpace s μ f) (h0 : smoothnessNorm s μ f = 0)
    (k j : ℕ) : fourierLegendreCoeff f k j = 0 := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hsum0 : ∑' p : ℕ × ℕ,
      barNat (p.1 * p.2) ^ (s * μ) * |fourierLegendreCoeff f p.1 p.2| ^ s = 0 := by
    rw [← smoothnessNorm_rpow_s hs0 μ f, h0, Real.zero_rpow hs0.ne']
  have hnn : ∀ p : ℕ × ℕ,
      0 ≤ barNat (p.1 * p.2) ^ (s * μ) * |fourierLegendreCoeff f p.1 p.2| ^ s := fun p ↦
    mul_nonneg (Real.rpow_nonneg (barNat_pos _).le _) (by positivity)
  have hterm0 : barNat (k * j) ^ (s * μ) * |fourierLegendreCoeff f k j| ^ s = 0 :=
    le_antisymm ((hf.le_tsum (k, j) fun p _ ↦ hnn p).trans_eq hsum0) (hnn (k, j))
  have habs0 : |fourierLegendreCoeff f k j| ^ s = 0 :=
    (mul_eq_zero.mp hterm0).resolve_left (Real.rpow_pos_of_pos (barNat_pos _) _).ne'
  exact abs_eq_zero.mp ((Real.rpow_eq_zero (abs_nonneg _) hs0.ne').mp habs0)

private lemma scale_truncation_error_C {r : ℕ} (hr : 1 ≤ r) {s μ : ℝ} (hs : 1 ≤ s)
    (hμ : 2 * (r : ℝ) - 1 / s + 3 / 2 < μ) {f : L2Square} (hf : MemSmoothnessSpace s μ f)
    (Ω : Finset (ℕ × ℕ)) {B : ℝ}
    (hunit : ∀ {g : L2Square}, InSmoothnessUnitBall s μ g →
      ‖mixedDerivC r g - truncationMethodC r Ω (coeffSeq g)‖ ≤ B) :
    ‖mixedDerivC r f - truncationMethodC r Ω (coeffSeq f)‖ ≤ smoothnessNorm s μ f * B := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  rcases eq_or_lt_of_le (smoothnessNorm_nonneg s μ f) with h0 | hpos
  · rw [← h0, zero_mul]
    have hcoeff0 := fourierLegendreCoeff_eq_zero_of_smoothnessNorm_zero hs hf h0.symm
    have hmd0 : mixedDerivC r f = 0 := by rw [mixedDerivC_def]; simp [hcoeff0]
    have htr0 : truncationMethodC r Ω (coeffSeq f) = 0 := by
      ext q; simp [truncationMethodC_apply, hcoeff0]
    rw [hmd0, htr0, sub_zero, norm_zero]
  · let Nf := smoothnessNorm s μ f
    obtain ⟨g, hg_eq, hg⟩ : ∃ g : L2Square, g = Nf⁻¹ • f ∧ InSmoothnessUnitBall s μ g := by
      refine ⟨Nf⁻¹ • f, rfl, memSmoothnessSpace_smul s μ Nf⁻¹ hf, ?_⟩
      rw [smoothnessNorm_smul hs0 μ Nf⁻¹ f, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
    have hf_eq : f = Nf • g := by rw [hg_eq, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
    have hsum_f := summable_mixedDerivC_term hr hs hμ hf
    have hsum_g := summable_mixedDerivC_term hr hs hμ hg.1
    have hmd_eq : mixedDerivC r f = Nf • mixedDerivC r g := by
      ext q
      rw [mixedDerivC_def, mixedDerivC_def, ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul,
        ← ContinuousMap.tsum_apply hsum_f q, ← ContinuousMap.tsum_apply hsum_g q,
        ← tsum_mul_left]
      refine tsum_congr fun kj ↦ ?_
      simp only [hf_eq, fourierLegendreCoeff_smul, ContinuousMap.coe_smul, Pi.smul_apply,
        smul_eq_mul]
      ring
    have htr_eq : truncationMethodC r Ω (coeffSeq f) =
        Nf • truncationMethodC r Ω (coeffSeq g) := by
      ext q
      simp only [truncationMethodC_apply, ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul,
        coeffSeq_apply, hf_eq, fourierLegendreCoeff_smul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun kj _ ↦ by ring
    rw [hmd_eq, htr_eq, ← smul_sub, norm_smul, Real.norm_of_nonneg hpos.le]
    exact mul_le_mul_of_nonneg_left (hunit hg) hpos.le

/-- **Remark 3.6 truncation bound**: for $r \ge 1$, $n \ge 2$, $1 \le s < \infty$,
$\mu > 2r - 1/s + 3/2$, and $f \in L^\mu_{s,2}(Q)$,
$$\|f^{(r,r)} - \mathcal{D}_{\square_n}^{(r,r)} f\|_C \le
  C_\square(r, s, \mu)\,\|f\|_{s,\mu}\, n^{-\mu + 2r - 1/s + 3/2}.$$ -/
theorem box_truncation_error_C {r n : ℕ} (hr : 1 ≤ r) (hn : 2 ≤ n) {s μ : ℝ} (hs : 1 ≤ s)
    (hμ : 2 * (r : ℝ) - 1 / s + 3 / 2 < μ) {f : L2Square} (hf : MemSmoothnessSpace s μ f) :
    ‖mixedDerivC r f - truncationMethodC r (boxDomain r n) (coeffSeq f)‖ ≤
      boxTruncationErrorConstC r s μ * smoothnessNorm s μ f *
        (n : ℝ) ^ (-μ + 2 * (r : ℝ) - 1 / s + 3 / 2) := by
  refine (scale_truncation_error_C hr hs hμ hf (boxDomain r n)
    (B := boxTruncationErrorConstC r s μ * (n : ℝ) ^ (-μ + 2 * (r : ℝ) - 1 / s + 3 / 2))
    fun {g} hg ↦ ?_).trans_eq (by ring)
  exact norm_mixedDerivC_sub_truncation_le (n := n) hr hs hμ hg.1 fun _ _ ↦
    sum_boxDiff_le_of_unitBall hr hn hs hμ hg

/-- **Lemma 3.1**: Uniform $C(Q)$ truncation error bound for the
hyperbolic-cross method $\mathcal{D}_n^{(r,r)}$: for $r \ge 1$, $n \ge 2$, $1 \le s < \infty$,
$\mu > 2r - 1/s + 3/2$, and $f \in L^\mu_{s,2}(Q)$,
$$\|f^{(r,r)} - \mathcal{D}_n^{(r,r)} f\|_C \le
  C(r, s, \mu)\,\|f\|_{s,\mu}\, n^{-\mu + 2r - 1/s + 3/2} \ln^{2 - 1/s} n.$$ -/
theorem hc_truncation_error_C {r n : ℕ} (hr : 1 ≤ r) (hn : 2 ≤ n) {s μ : ℝ} (hs : 1 ≤ s)
    (hμ : 2 * (r : ℝ) - 1 / s + 3 / 2 < μ) {f : L2Square} (hf : MemSmoothnessSpace s μ f) :
    ‖mixedDerivC r f - hcTruncationC r n (coeffSeq f)‖ ≤
      hcTruncationErrorConstC r s μ * smoothnessNorm s μ f *
        (n : ℝ) ^ (-μ + 2 * (r : ℝ) - 1 / s + 3 / 2) * Real.log (n : ℝ) ^ (2 - 1 / s) := by
  rw [hcTruncationC_def]
  refine (scale_truncation_error_C hr hs hμ hf (hyperbolicCross r n)
    (B := hcTruncationErrorConstC r s μ * (n : ℝ) ^ (-μ + 2 * (r : ℝ) - 1 / s + 3 / 2) *
      Real.log (n : ℝ) ^ (2 - 1 / s)) fun {g} hg ↦ ?_).trans_eq (by ring)
  exact norm_mixedDerivC_sub_truncation_le (n := n) hr hs hμ hg.1 fun _ _ ↦
    sum_hcDiff_le_of_unitBall hr hn hs hμ hg

/-! ### 3. Section 3 Full Error Decomposition, `Th2`, `Cor2`, and `Rem2` -/

/-- Full uniform $C(Q)$ error decomposition combining Lemma 3.1 (`hc_truncation_error_C`) and
Lemma 3.2 (`hc_perturbation_error_C`) for any $n \ge 2$. -/
theorem hc_full_error_C {r n : ℕ} (hr : 1 ≤ r) (hn : 2 ≤ n) {s μ : ℝ} (hs : 1 ≤ s)
    (hμ : 2 * (r : ℝ) - 1 / s + 3 / 2 < μ) {p : ℝ≥0∞} (hp : 1 ≤ p) {δ : ℝ}
    {f : L2Square} (hf : MemSmoothnessSpace s μ f) {fDelta : ℕ × ℕ → ℝ}
    (hpert : IsDeltaPerturbation p δ f fDelta) :
    ‖mixedDerivC r f - hcTruncationC r n fDelta‖ ≤
      hcTruncationErrorConstC r s μ * smoothnessNorm s μ f *
          (n : ℝ) ^ (-μ + 2 * (r : ℝ) - 1 / s + 3 / 2) * Real.log (n : ℝ) ^ (2 - 1 / s) +
        ((4 : ℝ) ^ (r + 1) * 9 * (r : ℝ) ^ (2 * (r : ℝ) + 3 / 2)) *
          δ * (n : ℝ) ^ (2 * (r : ℝ) + 3 / 2 - invExp p) *
          Real.log (n : ℝ) ^ (2 - invExp p) := by
  have htri : ‖mixedDerivC r f - hcTruncationC r n fDelta‖ ≤
      ‖mixedDerivC r f - hcTruncationC r n (coeffSeq f)‖ +
        ‖hcTruncationC r n (coeffSeq f) - hcTruncationC r n fDelta‖ := by
    simpa only [sub_add_sub_cancel] using
      norm_add_le (mixedDerivC r f - hcTruncationC r n (coeffSeq f))
        (hcTruncationC r n (coeffSeq f) - hcTruncationC r n fDelta)
  have h1 := hc_truncation_error_C hr hn hs hμ hf
  have h2 := hc_perturbation_error_C hr hn hp f fDelta hpert
  simp only [← invExp_def] at h2
  exact htri.trans (add_le_add h1 h2)

/-- **Theorem 3.1**: Uniform $C(Q)$ accuracy estimate for the hyperbolic-cross
truncation method $\mathcal{D}_n^{(r,r)}$ under the optimal parameter rule
$n \asymp \bigl(\delta^{-1} \ln^{1/p - 1/s}(1/\delta)\bigr)^{1/(\mu - 1/p + 1/s)}$. -/
theorem hc_accuracy_C {r : ℕ} (hr : 1 ≤ r) {s μ c₁ c₂ : ℝ} (hs : 1 ≤ s)
    (hμ : 2 * (r : ℝ) - 1 / s + 3 / 2 < μ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) :
    ∃ C > 0, ∀ {δ : ℝ}, 0 < δ → δ ≤ Real.exp (-2) →
      ∀ {n : ℕ}, 2 ≤ n → c₁ * hcOptParam s μ p δ ≤ (n : ℝ) →
        (n : ℝ) ≤ c₂ * hcOptParam s μ p δ →
        ∀ {f : L2Square}, InSmoothnessUnitBall s μ f →
          ∀ {fDelta : ℕ × ℕ → ℝ}, IsDeltaPerturbation p δ f fDelta →
            ‖mixedDerivC r f - hcTruncationC r n fDelta‖ ≤ C * hcErrorRateC r s μ p δ := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr
  have h1s_le : 1 / s ≤ 1 := div_le_one_of_le₀ hs hs0.le
  set E₁ : ℝ := μ - 2 * (r : ℝ) + 1 / s - 3 / 2
  set E₂ : ℝ := 2 * (r : ℝ) + 3 / 2 - invExp p
  set L₁ : ℝ := 2 - 1 / s
  set L₂ : ℝ := 2 - invExp p
  set C₁ : ℝ := hcTruncationErrorConstC r s μ
  set C₂ : ℝ := (4 : ℝ) ^ (r + 1) * 9 * (r : ℝ) ^ (2 * (r : ℝ) + 3 / 2)
  have hC₁ : 0 ≤ C₁ := (hcTruncationErrorConstC_pos hr hs hμ).le
  have hC₂ : 0 ≤ C₂ := by dsimp [C₂]; positivity
  have hE₁_pos : 0 < E₁ := by dsimp [E₁]; linarith
  have hE₂_pos : 0 < E₂ := by dsimp [E₂]; linarith [invExp_le_one hp]
  have hsumE : E₁ + E₂ = μ - invExp p + 1 / s := by dsimp [E₁, E₂]; ring
  have hL₁_nn : 0 ≤ L₁ := by dsimp [L₁]; linarith
  have hL₂_nn : 0 ≤ L₂ := by dsimp [L₂]; linarith [invExp_le_one hp]
  have hsumL : L₂ + (invExp p - 1 / s) = L₁ := by dsimp [L₁, L₂]; ring
  obtain ⟨C, hCpos, hbound⟩ := hc_balance_bound (μ := μ) (p := p) hs hp hE₁_pos hE₂_pos hsumE
    hL₁_nn hL₂_nn hsumL hc₁ hc₂ hC₁ hC₂
  refine ⟨C, hCpos, fun {δ} hδ0 hδe {n} hn2 hnc₁ hnc₂ {f} hf {fDelta} hpert ↦ ?_⟩
  have hfull := hc_full_error_C hr hn2 hs hμ hp hf.1 hpert
  have hball : C₁ * smoothnessNorm s μ f * (n : ℝ) ^ (-E₁) * Real.log (n : ℝ) ^ L₁ ≤
      C₁ * (n : ℝ) ^ (-E₁) * Real.log (n : ℝ) ^ L₁ := by
    have hsm : C₁ * smoothnessNorm s μ f ≤ C₁ := by nlinarith [hf.2]
    have hmul := mul_le_mul_of_nonneg_right hsm
      (Real.rpow_nonneg (Nat.cast_nonneg n) (-E₁))
    exact mul_le_mul_of_nonneg_right hmul
      (Real.rpow_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) L₁)
  have hE₁_eq : -μ + 2 * (r : ℝ) - 1 / s + 3 / 2 = -E₁ := by dsimp [E₁]; ring
  rw [hE₁_eq] at hfull
  have hcomb : ‖mixedDerivC r f - hcTruncationC r n fDelta‖ ≤
      C₁ * (n : ℝ) ^ (-E₁) * Real.log (n : ℝ) ^ L₁ +
        C₂ * δ * (n : ℝ) ^ E₂ * Real.log (n : ℝ) ^ L₂ := by
    linarith [hfull, hball]
  exact hcomb.trans ((hbound hδ0 hδe hn2 hnc₁ hnc₂).trans_eq (by
    rw [hcErrorRateC_def]; dsimp [E₁, L₁]; ring))

/-- **Corollary 3.2**: For $r \ge 1$, $s \ge 1$, $1 \le p \le \infty$, and
$\mu > 2r - 1/s + 3/2$, for all sufficiently small $\delta > 0$ there exists a parameter
$n \ge 4 r^2$ such that the hyperbolic-cross truncation method $\mathcal{D}_n^{(r,r)}$
simultaneously achieves $O\bigl(\mathrm{hcErrorRateC}\; r\; s\; \mu\; p\; \delta\bigr)$ accuracy
in $C(Q)$ and satisfies $\mathrm{card}(\Gamma_n) \asymp n \ln n \asymp N_*(\delta)$. -/
theorem hc_algo_accuracy_and_card_C {r : ℕ} (hr : 1 ≤ r) {s μ : ℝ} (hs : 1 ≤ s)
    (hμ : 2 * (r : ℝ) - 1 / s + 3 / 2 < μ) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    ∃ δ₀ ∈ Set.Ioc 0 (Real.exp (-2)), ∃ C K₁ K₂ M₁ M₂ : ℝ,
      0 < C ∧ 0 < K₁ ∧ K₁ ≤ K₂ ∧ 0 < M₁ ∧ M₁ ≤ M₂ ∧
      ∀ {δ : ℝ}, 0 < δ → δ ≤ δ₀ →
        ∃ n : ℕ, 4 * r ^ 2 ≤ n ∧
          (∀ {f : L2Square}, InSmoothnessUnitBall s μ f →
            ∀ {fDelta : ℕ × ℕ → ℝ}, IsDeltaPerturbation p δ f fDelta →
              ‖mixedDerivC r f - hcTruncationC r n fDelta‖ ≤
                C * hcErrorRateC r s μ p δ) ∧
          K₁ * ((n : ℝ) * Real.log (n : ℝ)) ≤ ((hyperbolicCross r n).card : ℝ) ∧
          ((hyperbolicCross r n).card : ℝ) ≤ K₂ * ((n : ℝ) * Real.log (n : ℝ)) ∧
          M₁ * hcInfoParam s μ p δ ≤ ((hyperbolicCross r n).card : ℝ) ∧
          ((hyperbolicCross r n).card : ℝ) ≤ M₂ * hcInfoParam s μ p δ := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr
  have h1s_le : 1 / s ≤ 1 := div_le_one_of_le₀ hs hs0.le
  have hΔ : 0 < μ - invExp p + 1 / s := by linarith [invExp_le_one hp]
  have hμL2 : 2 * (r : ℝ) - 1 / s + 1 / 2 < μ := by linarith
  obtain ⟨δ₁, hδ₁, hw⟩ := exists_hc_param_in_window (4 * r ^ 2) hs p hΔ
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)
  obtain ⟨C, hC, hacc⟩ := hc_accuracy_C hr hs hμ hp (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (1 : ℝ) ≤ 2)
  obtain ⟨δ₂, hδ₂, K₁, K₂, M₁, M₂, hK₁, hK₁₂, hM₁, hM₁₂, hcard⟩ :=
    hc_card_asymp_of_param hr hs hμL2 hp (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) ≤ 2)
  refine ⟨min δ₁ δ₂, ⟨lt_min hδ₁.1 hδ₂.1, (min_le_left _ _).trans hδ₁.2⟩,
    C, K₁, K₂, M₁, M₂, hC, hK₁, hK₁₂, hM₁, hM₁₂, fun {δ} hδ0 hδle ↦ ?_⟩
  obtain ⟨n, hn4r, hnc₁, hnc₂⟩ := hw hδ0 (hδle.trans (min_le_left _ _))
  have hn2 : 2 ≤ n := by nlinarith [Nat.one_le_pow 2 r hr]
  have hδe : δ ≤ Real.exp (-2) := hδle.trans ((min_le_left _ _).trans hδ₁.2)
  obtain ⟨hc1, hc2, hc3, hc4⟩ := hcard hδ0 (hδle.trans (min_le_right _ _)) hn4r hnc₁ hnc₂
  exact ⟨n, hn4r, fun {f} hf {fDelta} hpert ↦ hacc hδ0 hδe hn2 hnc₁ hnc₂ hf hpert,
    hc1, hc2, hc3, hc4⟩

/-- **Remark 3.6**: Standard square-box truncation
$\mathcal{D}_{\square_n}^{(r,r)}$ with $n \asymp \delta^{-1 / (\mu + 2r - 2/p + 1/s + 3/2)}$
achieves $C(Q)$ accuracy $O\bigl(\delta^{(\mu - 2r + 1/s - 3/2)/(\mu + 2r - 2/p + 1/s + 3/2)}\bigr)$
using $\mathrm{card}(\square_n) \asymp n^2 \asymp \delta^{-2/(\mu + 2r - 2/p + 1/s + 3/2)}$
coefficients. -/
theorem box_accuracy_and_card_C {r : ℕ} (hr : 1 ≤ r) {s μ c₁ c₂ : ℝ} (hs : 1 ≤ s)
    (hμ : 2 * (r : ℝ) - 1 / s + 3 / 2 < μ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) :
    ∃ C K₁ K₂ M₁ M₂ : ℝ, 0 < C ∧ 0 < K₁ ∧ K₁ ≤ K₂ ∧ 0 < M₁ ∧ M₁ ≤ M₂ ∧
      ∀ {δ : ℝ}, 0 < δ → δ < 1 → ∀ {n : ℕ}, 2 * r ≤ n →
        c₁ * boxOptParamC r s μ p δ ≤ (n : ℝ) → (n : ℝ) ≤ c₂ * boxOptParamC r s μ p δ →
        (∀ {f : L2Square}, InSmoothnessUnitBall s μ f →
          ∀ {fDelta : ℕ × ℕ → ℝ}, IsDeltaPerturbation p δ f fDelta →
            ‖mixedDerivC r f - truncationMethodC r (boxDomain r n) fDelta‖ ≤
              C * δ ^ ((μ - 2 * (r : ℝ) + 1 / s - 3 / 2) /
                (μ + 2 * (r : ℝ) - 2 * invExp p + 1 / s + 3 / 2))) ∧
          K₁ * (n : ℝ) ^ 2 ≤ ((boxDomain r n).card : ℝ) ∧
          ((boxDomain r n).card : ℝ) ≤ K₂ * (n : ℝ) ^ 2 ∧
          M₁ * δ ^ (-(2 / (μ + 2 * (r : ℝ) - 2 * invExp p + 1 / s + 3 / 2))) ≤
            ((boxDomain r n).card : ℝ) ∧
          ((boxDomain r n).card : ℝ) ≤
            M₂ * δ ^ (-(2 / (μ + 2 * (r : ℝ) - 2 * invExp p + 1 / s + 3 / 2))) := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr
  have h1s_le : 1 / s ≤ 1 := div_le_one_of_le₀ hs hs0.le
  set E₁ : ℝ := μ - 2 * (r : ℝ) + 1 / s - 3 / 2
  set E₂ : ℝ := 4 * (r : ℝ) + 3 - 2 * invExp p
  set Δb : ℝ := μ + 2 * (r : ℝ) - 2 * invExp p + 1 / s + 3 / 2
  have hE₁ : 0 < E₁ := by dsimp [E₁]; linarith
  have hE₂ : 0 < E₂ := by dsimp [E₂]; linarith [invExp_le_one hp]
  have hΔb : 0 < Δb := by dsimp [Δb]; linarith [invExp_le_one hp]
  have hsumE : E₁ + E₂ = Δb := by dsimp [E₁, E₂, Δb]; ring
  set C₁ : ℝ := boxTruncationErrorConstC r s μ
  set C₂ : ℝ := (4 : ℝ) ^ (r + 3)
  have hC₁ : 0 < C₁ := boxTruncationErrorConstC_pos r hs hμ
  have hc₂_pos : 0 < c₂ := hc₁.trans_le hc₂
  set C : ℝ := C₁ * c₁ ^ (-E₁) + C₂ * c₂ ^ E₂
  have hC_pos : 0 < C := by positivity
  refine ⟨C, 1 / 4, 1, c₁ ^ 2 / 4, c₂ ^ 2, hC_pos, by norm_num, by norm_num,
    by positivity, ?_, fun {δ} hδ0 _hδ1 {n} hn2r hnc₁ hnc₂ ↦ ?_⟩
  · nlinarith [mul_self_nonneg c₁, show c₁ ^ 2 ≤ c₂ ^ 2 by nlinarith]
  · have hn2 : 2 ≤ n := by omega
    have hn1 : 1 ≤ n := by omega
    have hopt_pos : 0 < boxOptParamC r s μ p δ := boxOptParamC_pos r s μ p hδ0
    have hcard_cast : ((boxDomain r n).card : ℝ) = ((n + 1 - r : ℕ) : ℝ) ^ 2 := by
      rw [card_boxDomain r n, Nat.cast_pow]
    have hcard_lo : (1 / 4 : ℝ) * (n : ℝ) ^ 2 ≤ ((boxDomain r n).card : ℝ) := by
      have hlo : (n : ℝ) / 2 ≤ ((n + 1 - r : ℕ) : ℝ) := by
        have hcast : (n : ℝ) ≤ 2 * ((n + 1 - r : ℕ) : ℝ) := by
          exact_mod_cast (by omega : n ≤ 2 * (n + 1 - r))
        linarith
      rw [hcard_cast]; nlinarith [pow_le_pow_left₀ (by positivity) hlo 2]
    have hcard_hi : ((boxDomain r n).card : ℝ) ≤ 1 * (n : ℝ) ^ 2 := by
      have hhi : ((n + 1 - r : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : n + 1 - r ≤ n)
      rw [hcard_cast, one_mul]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) hhi 2
    have hopt_sq : boxOptParamC r s μ p δ ^ 2 = δ ^ (-(2 / Δb)) := by
      rw [boxOptParamC_def, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hδ0.le]
      congr 1; push_cast; dsimp [Δb]; ring
    have hM₁_le : (c₁ ^ 2 / 4) * δ ^ (-(2 / Δb)) ≤ ((boxDomain r n).card : ℝ) := by
      have hnsq := pow_le_pow_left₀ (by positivity) hnc₁ 2
      rw [mul_pow, hopt_sq] at hnsq
      calc (c₁ ^ 2 / 4) * δ ^ (-(2 / Δb)) = (1 / 4) * (c₁ ^ 2 * δ ^ (-(2 / Δb))) := by ring
        _ ≤ (1 / 4) * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hnsq (by norm_num)
        _ ≤ ((boxDomain r n).card : ℝ) := hcard_lo
    have hM₂_ge : ((boxDomain r n).card : ℝ) ≤ c₂ ^ 2 * δ ^ (-(2 / Δb)) := by
      have hnsq := pow_le_pow_left₀ (Nat.cast_nonneg n) hnc₂ 2
      rw [mul_pow, hopt_sq] at hnsq
      exact hcard_hi.trans ((one_mul ((n : ℝ) ^ 2)).symm ▸ hnsq)
    refine ⟨fun {f} hf {fDelta} hpert ↦ ?_, hcard_lo, hcard_hi, hM₁_le, hM₂_ge⟩
    have htri : ‖mixedDerivC r f - truncationMethodC r (boxDomain r n) fDelta‖ ≤
        ‖mixedDerivC r f - truncationMethodC r (boxDomain r n) (coeffSeq f)‖ +
          ‖truncationMethodC r (boxDomain r n) (coeffSeq f) -
            truncationMethodC r (boxDomain r n) fDelta‖ := by
      simpa only [sub_add_sub_cancel] using
        norm_add_le (mixedDerivC r f - truncationMethodC r (boxDomain r n) (coeffSeq f))
          (truncationMethodC r (boxDomain r n) (coeffSeq f) -
            truncationMethodC r (boxDomain r n) fDelta)
    have hbox_err := box_truncation_error_C hr hn2 hs hμ hf.1
    have hbox_pert := box_perturbation_error_C hr hn1 hp f fDelta hpert
    simp only [← invExp_def] at hbox_pert
    have htrunc_b : boxOptParamC r s μ p δ ^ (-E₁) = δ ^ (E₁ / Δb) := by
      rw [boxOptParamC_def, ← Real.rpow_mul hδ0.le]
      congr 1; dsimp [Δb]; ring
    have hpert_b : δ * boxOptParamC r s μ p δ ^ E₂ = δ ^ (E₁ / Δb) := by
      rw [boxOptParamC_def, ← Real.rpow_mul hδ0.le]
      conv_lhs => lhs; rw [← Real.rpow_one δ]
      rw [← Real.rpow_add hδ0]
      congr 1
      have hΔb_eq : μ + 2 * (r : ℝ) - 2 * invExp p + 1 / s + 3 / 2 = Δb := rfl
      have hsum0 : E₁ + E₂ ≠ 0 := by rw [hsumE]; exact hΔb.ne'
      rw [hΔb_eq, ← hsumE]
      field_simp [hsum0]; ring
    have ht1 : C₁ * smoothnessNorm s μ f * (n : ℝ) ^ (-E₁) ≤
        (C₁ * c₁ ^ (-E₁)) * δ ^ (E₁ / Δb) := by
      have hn_rpow : (n : ℝ) ^ (-E₁) ≤ (c₁ * boxOptParamC r s μ p δ) ^ (-E₁) :=
        Real.rpow_le_rpow_of_nonpos (mul_pos hc₁ hopt_pos) hnc₁ (by linarith)
      rw [Real.mul_rpow hc₁.le hopt_pos.le, htrunc_b] at hn_rpow
      have hsm : C₁ * smoothnessNorm s μ f ≤ C₁ := by nlinarith [hf.2]
      calc C₁ * smoothnessNorm s μ f * (n : ℝ) ^ (-E₁)
          ≤ C₁ * (c₁ ^ (-E₁) * δ ^ (E₁ / Δb)) :=
            mul_le_mul hsm hn_rpow (by positivity) hC₁.le
        _ = (C₁ * c₁ ^ (-E₁)) * δ ^ (E₁ / Δb) := by ring
    have ht2 : C₂ * δ * (n : ℝ) ^ E₂ ≤ (C₂ * c₂ ^ E₂) * δ ^ (E₁ / Δb) := by
      have hn_rpow : (n : ℝ) ^ E₂ ≤ (c₂ * boxOptParamC r s μ p δ) ^ E₂ :=
        Real.rpow_le_rpow (Nat.cast_nonneg n) hnc₂ hE₂.le
      rw [Real.mul_rpow hc₂_pos.le hopt_pos.le] at hn_rpow
      calc C₂ * δ * (n : ℝ) ^ E₂
          ≤ C₂ * δ * (c₂ ^ E₂ * boxOptParamC r s μ p δ ^ E₂) :=
            mul_le_mul_of_nonneg_left hn_rpow (by positivity)
        _ = (C₂ * c₂ ^ E₂) * (δ * boxOptParamC r s μ p δ ^ E₂) := by ring
        _ = (C₂ * c₂ ^ E₂) * δ ^ (E₁ / Δb) := by rw [hpert_b]
    have hbox_err' : ‖mixedDerivC r f - truncationMethodC r (boxDomain r n) (coeffSeq f)‖ ≤
        (C₁ * c₁ ^ (-E₁)) * δ ^ (E₁ / Δb) :=
      (hbox_err.trans_eq (by rw [show -μ + 2 * (r : ℝ) - 1 / s + 3 / 2 = -E₁ by
        dsimp [E₁]; ring])).trans ht1
    have hbox_pert' : ‖truncationMethodC r (boxDomain r n) (coeffSeq f) -
        truncationMethodC r (boxDomain r n) fDelta‖ ≤ (C₂ * c₂ ^ E₂) * δ ^ (E₁ / Δb) :=
      (hbox_pert.trans_eq (by rfl)).trans ht2
    calc ‖mixedDerivC r f - truncationMethodC r (boxDomain r n) fDelta‖
        ≤ ‖mixedDerivC r f - truncationMethodC r (boxDomain r n) (coeffSeq f)‖ +
            ‖truncationMethodC r (boxDomain r n) (coeffSeq f) -
              truncationMethodC r (boxDomain r n) fDelta‖ := htri
      _ ≤ (C₁ * c₁ ^ (-E₁)) * δ ^ (E₁ / Δb) + (C₂ * c₂ ^ E₂) * δ ^ (E₁ / Δb) :=
          add_le_add hbox_err' hbox_pert'
      _ = C * δ ^ (E₁ / Δb) := by rw [show C = C₁ * c₁ ^ (-E₁) + C₂ * c₂ ^ E₂ from rfl]; ring

/-- **Remark 3.6, comparison of exponents**: for $r \ge 1$, $s \ge 1$,
$1 \le p \le \infty$, and $\mu > 2r - 1/s + 3/2$, the hyperbolic-cross method achieves a strictly
larger $\delta$-convergence exponent and a strictly smaller cardinality exponent in $C(Q)$ than
standard square-box truncation. -/
theorem hc_vs_box_exponents_C {r : ℕ} (hr : 1 ≤ r) {s μ : ℝ} (hs : 1 ≤ s)
    (hμ : 2 * (r : ℝ) - 1 / s + 3 / 2 < μ) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    (μ - 2 * (r : ℝ) + 1 / s - 3 / 2) / (μ + 2 * (r : ℝ) - 2 * invExp p + 1 / s + 3 / 2) <
        (μ - 2 * (r : ℝ) + 1 / s - 3 / 2) / (μ - invExp p + 1 / s) ∧
      1 / (μ - invExp p + 1 / s) < 2 / (μ + 2 * (r : ℝ) - 2 * invExp p + 1 / s + 3 / 2) := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr
  have h1s_le : 1 / s ≤ 1 := div_le_one_of_le₀ hs hs0.le
  have hp1 : invExp p ≤ 1 := invExp_le_one hp
  have hnum : 0 < μ - 2 * (r : ℝ) + 1 / s - 3 / 2 := by linarith
  have hΔhc : 0 < μ - invExp p + 1 / s := by linarith
  have hΔbox : 0 < μ + 2 * (r : ℝ) - 2 * invExp p + 1 / s + 3 / 2 := by linarith
  refine ⟨?_, ?_⟩
  · rw [div_lt_div_iff₀ hΔbox hΔhc]
    nlinarith
  · rw [div_lt_div_iff₀ hΔhc hΔbox]
    linarith

end Papers.arxiv_2407_03327
