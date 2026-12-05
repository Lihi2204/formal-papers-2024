module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adel Javanmard, Lin Chen, Vahab Mirrokni,
   Ashwinkumar Badanidiyuru, Gang Fu, "Learning from Aggregate responses: Instance Level versus
   Bag Level Loss Functions", arXiv:2401.11081 (v1), https://arxiv.org/abs/2401.11081. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.DifferentialPrivacy.LaplaceMechanism
public import Papers.arxiv_2401_11081.Defs

/-!
# Label Differential Privacy and Bag-Mean Sensitivity Guarantees

This module formalizes Section 4.1 (`\label{lem:privacy}`, Algorithm 1, and label-DP
post-processing) of `arXiv:2401.11081v1` under standard Lean axioms:

1. **Clipping bounds and bag-mean $\ell_1$-sensitivity**: pointwise bounds on `clipResponse`,
   positive truncation level and Laplace scale lemmas, and $\ell_1$-sensitivity bounds
   `sum_abs_clippedBagMean_sub_le` (symmetric clipping sensitivity $2 C \sqrt{\log n} / k$) and
   `sum_abs_clippedBagMean_sub_le_of_nonneg` (nonnegative-label sensitivity $C \sqrt{\log n} / k$).
2. **Lemma 4.2 (`\label{lem:privacy}`) and post-processing**: equivalence between `IsLabelDP` and
   pairwise $(\varepsilon, 0)$-indistinguishability, preservation under measurable and
   feature-dependent post-processing (`IsLabelDP.postProcess`, `IsLabelDP.postProcess_of_features`),
   exact $\varepsilon$-label DP of `calibratedLabelDPMechanism`, tight $2\varepsilon$-label DP of
   Algorithm 1's `labelDPMechanism` on $\mathbb{R}^n$, $\varepsilon$-label DP for nonnegative
   labels, and privacy of `dpInterpolatingEstimator`.

## Source correspondence

* `ICLR.tex` (`arXiv:2401.11081v1`):
  Definition 4.1 (`ICLR.tex:304-311`), Algorithm 1 (`\label{alg:label-DP}`,
  `ICLR.tex:317-331`), and Lemma 4.2 (`\label{lem:privacy}`, `ICLR.tex:341-343, 445-455`).
-/

public section

namespace Papers.arxiv_2401_11081

open Filter Function InformationTheory MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators InnerProductSpace Matrix ENNReal NNReal

/-! ### 1. Clipping properties and bag-mean $\ell_1$-sensitivity -/

section ClippingAndSensitivity

/-- If $|u| \le L$, `clipResponse L u = u`. -/
theorem clipResponse_eq_self {L u : ℝ} (hu : |u| ≤ L) : clipResponse L u = u := by
  rw [clipResponse_apply, min_eq_left (abs_le.mp hu).2, max_eq_left (abs_le.mp hu).1]

/-- For $0 \le L$, $|\mathrm{clipResponse}(L, u)| \le L$. -/
theorem abs_clipResponse_le {L : ℝ} (hL : 0 ≤ L) (u : ℝ) : |clipResponse L u| ≤ L := by
  rw [clipResponse_apply, abs_le]; exact ⟨le_max_right _ _, max_le (min_le_right u L) (by linarith)⟩

/-- For $0 \le L$, `clipResponse L u` lies in $[-L, L]$. -/
theorem clipResponse_mem_Icc {L : ℝ} (hL : 0 ≤ L) (u : ℝ) :
    clipResponse L u ∈ Set.Icc (-L) L := abs_le.mp (abs_clipResponse_le hL u)

/-- For $0 \le L$ and $0 \le u$, `clipResponse L u` is nonnegative. -/
theorem clipResponse_nonneg_of_nonneg {L u : ℝ} (hL : 0 ≤ L) (hu : 0 ≤ u) :
    0 ≤ clipResponse L u := by rw [clipResponse_apply]; exact le_max_of_le_left (le_min hu hL)

/-- For $0 \le L$, any two clipped values differ by at most $2 L$. -/
theorem abs_clipResponse_sub_le {L : ℝ} (hL : 0 ≤ L) (u v : ℝ) :
    |clipResponse L u - clipResponse L v| ≤ 2 * L :=
  (abs_sub _ _).trans (by linarith [abs_clipResponse_le hL u, abs_clipResponse_le hL v])

/-- For $0 \le L$ and $u, v \ge 0$, clipped values differ by at most $L$. -/
theorem abs_clipResponse_sub_le_of_nonneg {L u v : ℝ} (hL : 0 ≤ L) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |clipResponse L u - clipResponse L v| ≤ L := by
  have hcu := clipResponse_nonneg_of_nonneg hL hu; have hcv := clipResponse_nonneg_of_nonneg hL hv
  exact abs_le.mpr ⟨by linarith [(abs_le.mp (abs_clipResponse_le hL v)).2],
    by linarith [(abs_le.mp (abs_clipResponse_le hL u)).2]⟩

/-- For $C \ge 0$, `dpTruncationLevel C n` is nonnegative. -/
theorem dpTruncationLevel_nonneg {C : ℝ} (hC : 0 ≤ C) (n : ℕ) : 0 ≤ dpTruncationLevel C n := by
  rw [dpTruncationLevel_apply]; positivity

/-- For $C > 0$ and $n > 1$, `dpTruncationLevel C n > 0`. -/
theorem dpTruncationLevel_pos {C : ℝ} (hC : 0 < C) {n : ℕ} (hn : 1 < n) :
    0 < dpTruncationLevel C n := by
  rw [dpTruncationLevel_apply]
  exact mul_pos hC (Real.sqrt_pos.mpr (Real.log_pos (by exact_mod_cast hn)))

/-- For $C > 0$, $n > 1$, $k > 0$, and $\varepsilon > 0$, `dpLaplaceScale C n k ε > 0`. -/
theorem dpLaplaceScale_pos {C ε : ℝ} (hC : 0 < C) {n k : ℕ} (hn : 1 < n) (hk : 0 < k)
    (hε : 0 < ε) : 0 < dpLaplaceScale C n k ε := by
  rw [dpLaplaceScale_apply]; exact div_pos (dpTruncationLevel_pos hC hn) (by positivity)

private lemma sum_abs_clippedBagMean_sub_le_aux {m n k : ℕ} {B : Fin m → Finset (Fin n)}
    (hB : IsBagPartition B k) (hk : 0 < k) (C Δ : ℝ) (y y' : Fin n → ℝ)
    (hAdj : AdjacentDatasets y y')
    (hΔ : ∀ i₀ : Fin n, |clipResponse (dpTruncationLevel C n) (y i₀) -
        clipResponse (dpTruncationLevel C n) (y' i₀)| ≤ Δ) :
    ∑ a : Fin m, |clippedBagMean B k C y a - clippedBagMean B k C y' a| ≤ Δ / (k : ℝ) := by
  rcases (adjacentDatasets_iff y y').mp hAdj with ⟨i₀, hi₀⟩
  obtain ⟨a₀, ha₀_mem, ha₀_uniq⟩ := hB.existsUnique_mem i₀
  have hother : ∀ a ≠ a₀, clippedBagMean B k C y a = clippedBagMean B k C y' a := fun a ha ↦ by
    simp only [clippedBagMean_apply, bagMean_apply]; congr 1
    exact Finset.sum_congr rfl fun i hi ↦ by rw [hi₀ i (by rintro rfl; exact ha (ha₀_uniq a hi))]
  rw [Finset.sum_eq_single a₀ (fun a _ ha ↦ by rw [hother a ha, sub_self, abs_zero])
    (fun h ↦ absurd (Finset.mem_univ a₀) h), clippedBagMean_apply, clippedBagMean_apply,
    bagMean_apply, bagMean_apply, ← mul_sub, ← Finset.sum_sub_distrib, Finset.sum_eq_single i₀
      (fun i _ hi ↦ by rw [hi₀ i hi, sub_self]) (fun h ↦ absurd ha₀_mem h)]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  rw [abs_mul, abs_of_pos (inv_pos.mpr hk_pos), inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (hΔ i₀) hk_pos.le

/-- Global $\ell_1$-sensitivity of symmetric clipped bag means: $\sum_{a=1}^m |\bar{y}_a^c -
(\bar{y}'_a)^c| \le \frac{2 C \sqrt{\log n}}{k}$. -/
theorem sum_abs_clippedBagMean_sub_le {m n k : ℕ} {B : Fin m → Finset (Fin n)}
    (hB : IsBagPartition B k) (hk : 0 < k) {C : ℝ} (hC : 0 ≤ C) (y y' : Fin n → ℝ)
    (hAdj : AdjacentDatasets y y') :
    ∑ a : Fin m, |clippedBagMean B k C y a - clippedBagMean B k C y' a| ≤
      2 * dpTruncationLevel C n / (k : ℝ) :=
  sum_abs_clippedBagMean_sub_le_aux hB hk C (2 * dpTruncationLevel C n) y y' hAdj
    fun i₀ ↦ abs_clipResponse_sub_le (dpTruncationLevel_nonneg hC n) (y i₀) (y' i₀)

/-- Nonnegative-label $\ell_1$-sensitivity of clipped bag means: $\sum_{a=1}^m |\bar{y}_a^c -
(\bar{y}'_a)^c| \le \frac{C \sqrt{\log n}}{k}$. -/
theorem sum_abs_clippedBagMean_sub_le_of_nonneg {m n k : ℕ} {B : Fin m → Finset (Fin n)}
    (hB : IsBagPartition B k) (hk : 0 < k) {C : ℝ} (hC : 0 ≤ C) (y y' : Fin n → ℝ)
    (hy : ∀ i, 0 ≤ y i) (hy' : ∀ i, 0 ≤ y' i) (hAdj : AdjacentDatasets y y') :
    ∑ a : Fin m, |clippedBagMean B k C y a - clippedBagMean B k C y' a| ≤
      dpTruncationLevel C n / (k : ℝ) :=
  sum_abs_clippedBagMean_sub_le_aux hB hk C (dpTruncationLevel C n) y y' hAdj
    fun i₀ ↦ abs_clipResponse_sub_le_of_nonneg (dpTruncationLevel_nonneg hC n) (hy i₀) (hy' i₀)

end ClippingAndSensitivity

/-! ### 2. Lemma 4.2 (`\label{lem:privacy}`) and post-processing -/

section LabelPrivacyGuarantees

/-- Symmetry of `LabelAdjacent`. -/
theorem LabelAdjacent.symm {X Y : Type*} {n : ℕ} {D D' : Fin n → X × Y}
    (h : LabelAdjacent D D') : LabelAdjacent D' D := by
  rw [labelAdjacent_iff] at h ⊢; exact ⟨fun i ↦ (h.1 i).symm, h.2.symm⟩

/-- Pairwise $(\varepsilon, 0)$-indistinguishability on label-adjacent datasets yields
`IsLabelDP`. -/
theorem isLabelDP_of_isApproxIndistinguishable {X Y O : Type*} [MeasurableSpace O] {n : ℕ}
    {M : (Fin n → X × Y) → Measure O} {ε : ℝ} (hFin : ∀ D, IsFiniteMeasure (M D))
    (hInd : ∀ D D' : Fin n → X × Y, LabelAdjacent D D' →
      IsApproxIndistinguishable ε 0 (M D) (M D')) : IsLabelDP M ε := by
  rw [isLabelDP_iff]; refine ⟨hFin, fun D D' hAdj S ↦ ?_⟩; have _ := hFin D'
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (measure_ne_top (M D') S)) (by simpa [smul_apply, smul_eq_mul] using (hInd D D' hAdj).le_smul S)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg ε), ← measureReal_def,
    ← measureReal_def] at hreal

/-- An $\varepsilon$-label DP mechanism produces $(\varepsilon, 0)$-indistinguishable output
laws. -/
theorem isApproxIndistinguishable_of_isLabelDP {X Y O : Type*} [MeasurableSpace O] {n : ℕ}
    {M : (Fin n → X × Y) → Measure O} {ε : ℝ} (hM : IsLabelDP M ε)
    {D D' : Fin n → X × Y} (hAdj : LabelAdjacent D D') :
    IsApproxIndistinguishable ε 0 (M D) (M D') := by
  rw [isLabelDP_iff] at hM; have _ := hM.1 D; have _ := hM.1 D'
  rw [isApproxIndistinguishable_iff_forall]; intro E _
  rw [approxIndistinguishableReal_iff, add_zero, add_zero]
  exact ⟨hM.2 D D' hAdj E, hM.2 D' D hAdj.symm E⟩

/-- Equivalence between `IsLabelDP` and pairwise $(\varepsilon, 0)$-indistinguishability. -/
theorem isLabelDP_iff_isApproxIndistinguishable {X Y O : Type*} [MeasurableSpace O] {n : ℕ}
    (M : (Fin n → X × Y) → Measure O) (ε : ℝ) :
    IsLabelDP M ε ↔ (∀ D, IsFiniteMeasure (M D)) ∧
      ∀ D D' : Fin n → X × Y, LabelAdjacent D D' → IsApproxIndistinguishable ε 0 (M D) (M D') :=
  ⟨fun h ↦ ⟨((isLabelDP_iff M ε).mp h).1, fun _ _ ↦ isApproxIndistinguishable_of_isLabelDP h⟩,
   fun h ↦ isLabelDP_of_isApproxIndistinguishable h.1 h.2⟩

/-- Monotonicity of `IsLabelDP` in $\varepsilon$. -/
theorem IsLabelDP.mono {X Y O : Type*} [MeasurableSpace O] {n : ℕ}
    {M : (Fin n → X × Y) → Measure O} {ε₁ ε₂ : ℝ} (hM : IsLabelDP M ε₁) (hε : ε₁ ≤ ε₂) :
    IsLabelDP M ε₂ := by
  rw [isLabelDP_iff] at hM ⊢; exact ⟨hM.1, fun D D' hAdj S ↦ (hM.2 D D' hAdj S).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hε) measureReal_nonneg)⟩

/-- Post-processing property of label DP (`ICLR.tex:346`) under measurable maps. -/
theorem IsLabelDP.postProcess {X Y O O' : Type*} [MeasurableSpace O] [MeasurableSpace O']
    {n : ℕ} {M : (Fin n → X × Y) → Measure O} {ε : ℝ} (hM : IsLabelDP M ε)
    {f : O → O'} (hf : Measurable f) : IsLabelDP (fun D ↦ (M D).map f) ε :=
  isLabelDP_of_isApproxIndistinguishable
    (fun D ↦ have _ := ((isLabelDP_iff M ε).mp hM).1 D; inferInstance)
    fun _ _ hAdj ↦ (isApproxIndistinguishable_of_isLabelDP hM hAdj).map hf

/-- Feature-dependent post-processing of label differential privacy. -/
theorem IsLabelDP.postProcess_of_features {X Y O O' : Type*} [MeasurableSpace O]
    [MeasurableSpace O'] {n : ℕ} {M : (Fin n → X × Y) → Measure O} {ε : ℝ}
    (hM : IsLabelDP M ε) (post : (Fin n → X) → O → O')
    (hpost : ∀ x : Fin n → X, Measurable (post x)) :
    IsLabelDP (fun D ↦ (M D).map (post (fun i ↦ (D i).1))) ε := by
  refine isLabelDP_of_isApproxIndistinguishable (fun D ↦ have _ := ((isLabelDP_iff M ε).mp hM).1 D;
    inferInstance) fun D D' hAdj ↦ ?_
  rw [← funext ((labelAdjacent_iff D D').mp hAdj).1]
  exact (isApproxIndistinguishable_of_isLabelDP hM hAdj).map (hpost (fun i ↦ (D i).1))

/-- `labelDPMechanism` outputs probability measures. -/
theorem isProbabilityMeasure_labelDPMechanism {X : Type*} {m n : ℕ}
    (B : Fin m → Finset (Fin n)) {k : ℕ} {C ε : ℝ} (hC : 0 < C) (hn : 1 < n) (hk : 0 < k)
    (hε : 0 < ε) (D : Fin n → X × ℝ) : IsProbabilityMeasure (labelDPMechanism B k C ε D) := by
  rw [labelDPMechanism_def]
  exact isProbabilityMeasure_laplacePiMeasure (dpLaplaceScale_pos hC hn hk hε) _

/-- `calibratedLabelDPMechanism` outputs probability measures. -/
theorem isProbabilityMeasure_calibratedLabelDPMechanism {X : Type*} {m n : ℕ}
    (B : Fin m → Finset (Fin n)) {k : ℕ} {C ε : ℝ} (hC : 0 < C) (hn : 1 < n) (hk : 0 < k)
    (hε : 0 < ε) (D : Fin n → X × ℝ) :
    IsProbabilityMeasure (calibratedLabelDPMechanism B k C ε D) := by
  rw [calibratedLabelDPMechanism_def]
  exact isProbabilityMeasure_laplacePiMeasure (by linarith [dpLaplaceScale_pos hC hn hk hε]) _

private lemma isLabelDP_laplacePi_clippedBagMean {X Y : Type*} {m n k : ℕ}
    (B : Fin m → Finset (Fin n)) (C b ε : ℝ) (f : Y → ℝ) (hb : 0 < b)
    (hsens : ∀ D D' : Fin n → X × Y, LabelAdjacent D D' →
      (∑ a : Fin m, |clippedBagMean B k C (fun i ↦ f (D i).2) a -
        clippedBagMean B k C (fun i ↦ f (D' i).2) a|) / b ≤ ε) :
    IsLabelDP (fun D : Fin n → X × Y ↦
      laplacePiMeasure (clippedBagMean B k C (fun i ↦ f (D i).2)) b) ε :=
  isLabelDP_of_isApproxIndistinguishable (fun D ↦ by
      have _ := isProbabilityMeasure_laplacePiMeasure hb (clippedBagMean B k C (fun i ↦ f (D i).2))
      infer_instance) fun D D' hAdj ↦
    (isApproxIndistinguishable_laplacePiMeasure hb _ _).mono (hsens D D' hAdj) le_rfl

/-- **Lemma 4.2 (`\label{lem:privacy}`, calibrated)**: `calibratedLabelDPMechanism` is
$\varepsilon$-label DP. -/
theorem isLabelDP_calibratedLabelDPMechanism {X : Type*} {m n : ℕ}
    {B : Fin m → Finset (Fin n)} {k : ℕ} {C ε : ℝ}
    (hB : IsBagPartition B k) (hk : 0 < k) (hn : 1 < n) (hC : 0 < C) (hε : 0 < ε) :
    IsLabelDP (calibratedLabelDPMechanism (X := X) B k C ε) ε := by
  rw [show calibratedLabelDPMechanism (X := X) B k C ε = fun D ↦
      laplacePiMeasure (clippedBagMean B k C (fun i ↦ (D i).2)) (2 * dpLaplaceScale C n k ε)
    from funext (calibratedLabelDPMechanism_def B k C ε)]
  have hb : 0 < 2 * dpLaplaceScale C n k ε := by linarith [dpLaplaceScale_pos hC hn hk hε]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  refine isLabelDP_laplacePi_clippedBagMean B C _ ε id hb fun D D' hAdj ↦
    (div_le_iff₀ hb).mpr ((sum_abs_clippedBagMean_sub_le hB hk hC.le _ _
      ((labelAdjacent_iff D D').mp hAdj).2).trans_eq ?_)
  rw [dpLaplaceScale_apply]; field_simp [hk_pos.ne', hε.ne']

/-- **Lemma 4.2 (`\label{lem:privacy}`, Algorithm 1 sharp rate)**: `labelDPMechanism` is
$2\varepsilon$-label DP on $\mathbb{R}^n$. -/
theorem isLabelDP_labelDPMechanism_two_mul {X : Type*} {m n : ℕ}
    {B : Fin m → Finset (Fin n)} {k : ℕ} {C ε : ℝ}
    (hB : IsBagPartition B k) (hk : 0 < k) (hn : 1 < n) (hC : 0 < C) (hε : 0 < ε) :
    IsLabelDP (labelDPMechanism (X := X) B k C ε) (2 * ε) := by
  have heq : labelDPMechanism (X := X) B k C ε = calibratedLabelDPMechanism B k C (2 * ε) := by
    funext D; rw [labelDPMechanism_def, calibratedLabelDPMechanism_def]; congr 1
    rw [dpLaplaceScale_apply, dpLaplaceScale_apply]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    field_simp [hk_pos.ne', hε.ne']
  rw [heq]; exact isLabelDP_calibratedLabelDPMechanism hB hk hn hC (by positivity)

/-- **Lemma 4.2 (`\label{lem:privacy}`, nonnegative labels)**: on $\mathbb{R}_{\ge 0}^n$,
`labelDPMechanism` is $\varepsilon$-label DP. -/
theorem isLabelDP_labelDPMechanism_of_nonneg {X : Type*} {m n : ℕ}
    {B : Fin m → Finset (Fin n)} {k : ℕ} {C ε : ℝ}
    (hB : IsBagPartition B k) (hk : 0 < k) (hn : 1 < n) (hC : 0 < C) (hε : 0 < ε) :
    IsLabelDP (fun D : Fin n → X × ℝ≥0 ↦
      labelDPMechanism B k C ε (fun i ↦ ((D i).1, ((D i).2 : ℝ)))) ε := by
  simp_rw [labelDPMechanism_def]
  have hb := dpLaplaceScale_pos hC hn hk hε; have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  refine isLabelDP_laplacePi_clippedBagMean B C _ ε NNReal.toReal hb fun D D' hAdj ↦
    (div_le_iff₀ hb).mpr ?_
  rcases (adjacentDatasets_iff _ _).mp ((labelAdjacent_iff D D').mp hAdj).2 with ⟨i₀, hi₀⟩
  refine (sum_abs_clippedBagMean_sub_le_of_nonneg hB hk hC.le _ _ (fun i ↦ (D i).2.coe_nonneg)
    (fun i ↦ (D' i).2.coe_nonneg) ((adjacentDatasets_iff _ _).mpr ⟨i₀, fun i hi ↦
      congrArg NNReal.toReal (hi₀ i hi)⟩)).trans_eq ?_
  rw [dpLaplaceScale_apply]; field_simp [hk_pos.ne', hε.ne']

/-- Measurability of `dpInterpolatingEstimator` in the privatized bag-mean vector. -/
theorem measurable_dpInterpolatingEstimator {m n d : ℕ}
    (B : Fin m → Finset (Fin n)) (k : ℕ) (ρ : ℝ) (X₀ : Matrix (Fin n) (Fin d) ℝ) :
    Measurable (dpInterpolatingEstimator B k ρ X₀) := by
  rw [funext (dpInterpolatingEstimator_def B k ρ X₀)]
  refine (WithLp.measurable_toLp 2 (Fin d → ℝ)).comp (continuous_pi fun j ↦ ?_).measurable
  change Continuous fun yTilde : Fin m → ℝ ↦ ∑ a : Fin m,
    (interpGainMatrix B k ρ X₀ * (baggingMatrix B k)ᵀ) j a * (Real.sqrt (k : ℝ) * yTilde a)
  fun_prop

/-- Post-processing privacy guarantee for `dpInterpolatingEstimator` using
`calibratedLabelDPMechanism` ($\varepsilon$-label DP). -/
theorem isLabelDP_calibrated_dpInterpolatingEstimator {m n d k : ℕ}
    {B : Fin m → Finset (Fin n)} {ρ C ε : ℝ}
    (hB : IsBagPartition B k) (hk : 0 < k) (hn : 1 < n) (hC : 0 < C) (hε : 0 < ε) :
    IsLabelDP (fun D : Fin n → EuclideanSpace ℝ (Fin d) × ℝ ↦
      (calibratedLabelDPMechanism B k C ε D).map
        (dpInterpolatingEstimator B k ρ (Matrix.of fun i j ↦ (D i).1 j))) ε :=
  (isLabelDP_calibratedLabelDPMechanism hB hk hn hC hε).postProcess_of_features
    (fun (x : Fin n → EuclideanSpace ℝ (Fin d)) ↦
      dpInterpolatingEstimator B k ρ (Matrix.of fun i j ↦ x i j))
    fun x ↦ measurable_dpInterpolatingEstimator B k ρ (Matrix.of fun i j ↦ x i j)

/-- Post-processing privacy guarantee for `dpInterpolatingEstimator` using Algorithm 1
($2\varepsilon$-label DP on $\mathbb{R}^n$). -/
theorem isLabelDP_dpInterpolatingEstimator {m n d k : ℕ}
    {B : Fin m → Finset (Fin n)} {ρ C ε : ℝ}
    (hB : IsBagPartition B k) (hk : 0 < k) (hn : 1 < n) (hC : 0 < C) (hε : 0 < ε) :
    IsLabelDP (fun D : Fin n → EuclideanSpace ℝ (Fin d) × ℝ ↦
      (labelDPMechanism B k C ε D).map
        (dpInterpolatingEstimator B k ρ (Matrix.of fun i j ↦ (D i).1 j))) (2 * ε) :=
  (isLabelDP_labelDPMechanism_two_mul hB hk hn hC hε).postProcess_of_features
    (fun (x : Fin n → EuclideanSpace ℝ (Fin d)) ↦
      dpInterpolatingEstimator B k ρ (Matrix.of fun i j ↦ x i j))
    fun x ↦ measurable_dpInterpolatingEstimator B k ρ (Matrix.of fun i j ↦ x i j)

end LabelPrivacyGuarantees

end Papers.arxiv_2401_11081
