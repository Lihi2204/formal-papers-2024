module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingcong Li, Yixiao Huang, M. Emrullah
   Ildiz, Ankit Singh Rawat, Samet Oymak, "Mechanics of Next Token Prediction with
   Self-Attention", arXiv:2403.08081 (v1), https://arxiv.org/abs/2403.08081. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_2403_08081.CyclicDecomposition
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Sqrt

/-!
# Implicit Bias of the Self-Attention Regularization Path
Directional convergence of the Frobenius-norm-constrained empirical risk regularization path on
general cyclic datasets and on acyclic datasets with relaxed strict-argmax prediction heads
(`arXiv:2403.08081v1`, Section 4, `sec/reg_path.tex` and Appendix C, `supp/reg_path_proof.tex`),
proved under standard Lean axioms.
## Main declarations
- `IsOrthRegPathSol`, `exists_isOrthRegPathSol`, `orthRegPathSol`,
  `orthRegPathSol_isOrthRegPathSol`, `exists_norm_inv_smul_orthRegPathSol_sub_lt`,
  `tendsto_orthRegPath_div_atTop`, `tendsto_orthRegPathSol_div_atTop`
- `nonempty_and_isBounded_cyclicSolSet`, `isCompact_cyclicSolSet`,
  `tendsto_cyclicErmRisk_starProjection_of_isRegPathSol`,
  `tendsto_infDist_starProjection_cyclicSolSet_of_isRegPathSol`,
  `tendsto_starProjection_of_isRegPathSol_of_eq_singleton`, `tendsto_regPath_div_atTop`,
  `tendsto_regPathSol_div_atTop`, `tendsto_infDist_starProjection_regPathSol_cyclicSolSet`,
  `tendsto_starProjection_regPathSol_of_eq_singleton`
- `acycOptRisk`, `acycOptRisk_le_ermRisk`, `acycOptRisk_lt_ermRisk`,
  `tendsto_attnOut_smul_of_isAcycSVMFeasible`, `tendsto_ermRisk_smul_of_isAcycSVMFeasible`,
  `tendsto_regPath_div_atTop_of_isAcyclicDataset`,
  `tendsto_regPathSol_div_atTop_of_isAcyclicDataset`
## Source correspondence
- `arXiv:2403.08081v1`, App. C.1 (`supp/reg_path_proof.tex`):
  `IsOrthRegPathSol` through `tendsto_orthRegPathSol_div_atTop`.
- `arXiv:2403.08081v1`, Sec. 4 & App. C.1 (`sec/reg_path.tex`;
  `supp/reg_path_proof.tex`, lines 217–250): `nonempty_and_isBounded_cyclicSolSet` through
  `tendsto_starProjection_regPathSol_of_eq_singleton`.
- `arXiv:2403.08081v1`, Sec. 4.1 & App. C.2–C.3 (`sec/reg_path.tex`; `supp/reg_path_proof.tex`,
  lines 375–517): `acycOptRisk` through
  `tendsto_regPathSol_div_atTop_of_isAcyclicDataset`.
## Formalization Notes
1. Lemma 16, Theorem 3, and Theorem 4 invoke a positive lower bound $c_{\mathrm{dn}} > 0$ on
$-\ell'$ over
   compact score intervals (`supp/reg_path_proof.tex`, lines 162, 491); if $\ell'(1) = 0$, SVM
   directional convergence can fail, so we assume `ContDiff ℝ 1 ℓ` and `∀ u, deriv ℓ u < 0`.
2. In Theorem 3, boundedness of $\mathcal{W}^{\mathrm{fin}}$ alone
   does not preclude asymptotic suboptimality at infinity on `cyclicSubspace E D`; we state the
   asymptotic coercivity gap outside a bounded ball and formalize set convergence via
   `Metric.infDist` tending to `0` (plus pointwise convergence when `cyclicSolSet = {Wfin}`).
3. In Lemma 3 and Theorem 4, strict risk
   suboptimality requires at least one TPG edge (`∃ k i j, (tpg D k).Adj i j`), and unit-norm
   directional convergence requires `acycSVMSol E D ≠ 0`.
-/
@[expose] public section
namespace Papers.arxiv_2403_08081
open Filter Finset Function Matrix Metric Relation Set Topology WithLp
open scoped BigOperators InnerProductSpace Matrix.Norms.Frobenius NNReal

/-! ### 1. Calculus, compactness, and scaling helpers -/
section Helpers
private lemma continuous_sum_finset {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical induction s using Finset.induction with
  | empty => simpa using continuous_const
  | insert a u ha ih => simp_rw [Finset.sum_insert ha]; exact
    (hf a (mem_insert_self a u)).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))
private lemma tendsto_sum_finset {α ι : Type*} {l : Filter α} (s : Finset ι) (f : ι → α → ℝ)
    (g : ι → ℝ) (hf : ∀ i ∈ s, Tendsto (f i) l (nhds (g i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (nhds (∑ i ∈ s, g i)) := by
  classical induction s using Finset.induction with
  | empty => simpa using tendsto_const_nhds
  | insert a u ha ih => simp_rw [Finset.sum_insert ha]; exact
    (hf a (mem_insert_self a u)).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))
private lemma continuous_inf'_finset {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    (hs : s.Nonempty) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ s.inf' hs (fun i ↦ f i x)) := by
  classical induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (mem_singleton_self a)
  | cons a u ha hu ih => simp_rw [Finset.inf'_cons hu]; exact
    (hf a (mem_cons_self a u)).min (ih fun i hi ↦ hf i (mem_cons_of_mem hi))
private lemma tendsto_matrix_atTop_of_forall_pos {d : ℕ} {f : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {u : Matrix (Fin d) (Fin d) ℝ} (h : ∀ δ > 0, ∃ R₀ : ℝ, ∀ R ≥ R₀, ‖f R - u‖ < δ) :
    Tendsto f Filter.atTop (nhds u) := by
  refine tendsto_iff_dist_tendsto_zero.mpr (Metric.tendsto_atTop.mpr fun δ hδ ↦ ?_)
  obtain ⟨R₀, hR₀⟩ := h δ hδ; refine ⟨R₀, fun R hR ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, dist_eq_norm]; exact hR₀ R hR
private lemma card_le_maxSeqLen_real {n K : ℕ} (D : Dataset n K) (i : Fin n)
    (s : Finset (Fin (D i).len)) : (s.card : ℝ) ≤ (maxSeqLen D : ℝ) := by
  exact_mod_cast (s.card_le_univ.trans_eq (Fintype.card_fin _)).trans (len_le_maxSeqLen D i)
private lemma attnLogits_smul_sub_label {K d : ℕ} (E : Matrix (Fin K) (Fin d) ℝ)
    (W : Matrix (Fin d) (Fin d) ℝ) (α : ℝ) (s : Sample K) (t : Fin s.len) :
    attnLogits E (α • W) s t - dotProduct (E s.label) ((α • W).mulVec (E s.lastToken)) =
      -α * dotProduct (E s.label - E (s.tokens t)) (W.mulVec (E s.lastToken)) := by
  simp only [attnLogits_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, sub_dotProduct]
  ring
private lemma div_two_mul_le_div_add {e d D E : ℝ} (he : 0 < e) (hd : 0 < d) (hdD : d ≤ D)
    (heD : e ≤ D) (heE : e ≤ E) : e / (2 * D) ≤ E / (d + E) :=
  (div_le_div_of_nonneg_left he.le (add_pos hd he) (by linarith)).trans
    ((div_le_div_iff₀ (add_pos hd he) (add_pos hd (he.trans_le heE))).mpr (by nlinarith))
private lemma ermRisk_sub_avg_le {n K d : ℕ} {E : Matrix (Fin K) (Fin d) ℝ}
    {c : Fin K → Fin d → ℝ} {ℓ : ℝ → ℝ} {D : Dataset n K} (hn : 0 < n)
    {U : Matrix (Fin d) (Fin d) ℝ} {g : Fin n → ℝ} {B : ℝ}
    (h : ∀ i, ℓ (sampleScore E c U (D i)) - ℓ (g i) ≤ B) :
    ermRisk E c ℓ D U - (n : ℝ)⁻¹ * ∑ i, ℓ (g i) ≤ B := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [ermRisk_def, ← mul_sub, ← Finset.sum_sub_distrib]
  exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ h i) (by positivity)).trans_eq
    (by simp [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hn'.ne'])
private lemma avg_le_ermRisk_sub_avg {n K d : ℕ} {E : Matrix (Fin K) (Fin d) ℝ}
    {c : Fin K → Fin d → ℝ} {ℓ : ℝ → ℝ} {D : Dataset n K}
    {U : Matrix (Fin d) (Fin d) ℝ} {g : Fin n → ℝ} (m : Fin n) {B : ℝ}
    (h0 : ∀ i, 0 ≤ ℓ (sampleScore E c U (D i)) - ℓ (g i))
    (hm : B ≤ ℓ (sampleScore E c U (D m)) - ℓ (g m)) :
    (n : ℝ)⁻¹ * B ≤ ermRisk E c ℓ D U - (n : ℝ)⁻¹ * ∑ i, ℓ (g i) := by
  rw [ermRisk_def, ← mul_sub, ← Finset.sum_sub_distrib]
  exact mul_le_mul_of_nonneg_left
    (hm.trans (Finset.single_le_sum (fun i _ ↦ h0 i) (Finset.mem_univ m))) (by positivity)
private lemma c1_neg_deriv_slope_bounds {ℓ : ℝ → ℝ} (hℓ_c1 : ContDiff ℝ 1 ℓ)
    (hℓ_neg : ∀ u, deriv ℓ u < 0) {A B : ℝ} (hAB : A ≤ B) :
    ∃ c_dn > 0, ∃ c_up > 0, ∀ u ∈ Set.Icc A B, ∀ v ∈ Set.Icc A B, u ≤ v →
      c_dn * (v - u) ≤ ℓ u - ℓ v ∧ ℓ u - ℓ v ≤ c_up * (v - u) := by
  obtain ⟨u_dn, _, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hAB)
    hℓ_c1.continuous_deriv_one.neg.continuousOn
  obtain ⟨u_up, _, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hAB)
    hℓ_c1.continuous_deriv_one.neg.continuousOn
  have hdiff : Differentiable ℝ ℓ := fun u ↦ differentiableAt_of_deriv_ne_zero (hℓ_neg u).ne
  refine ⟨-deriv ℓ u_dn, neg_pos.mpr (hℓ_neg u_dn), -deriv ℓ u_up, neg_pos.mpr (hℓ_neg u_up),
    fun u hu v hv huv ↦ ?_⟩
  rcases eq_or_lt_of_le huv with rfl | hlt
  · simp
  · obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope ℓ hlt hℓ_c1.continuous.continuousOn
      hdiff.differentiableOn
    have hξ_mem : ξ ∈ Set.Icc A B := ⟨hu.1.trans hξ.1.le, hξ.2.le.trans hv.2⟩
    have hsub : 0 < v - u := sub_pos.mpr hlt
    have heq : ℓ u - ℓ v = (-deriv ℓ ξ) * (v - u) := by
      have h1 := (div_eq_iff hsub.ne').mp hslope.symm; linarith
    rw [heq]; exact ⟨mul_le_mul_of_nonneg_right (hmin hξ_mem) hsub.le,
      mul_le_mul_of_nonneg_right (hmax hξ_mem) hsub.le⟩
private lemma exists_margin_gap_on_collar {n K d : ℕ} {E : Matrix (Fin K) (Fin d) ℝ}
    {D : Dataset n K} {S : Set (Matrix (Fin d) (Fin d) ℝ)} (hS : IsClosed S)
    {Wmm : Matrix (Fin d) (Fin d) ℝ} (hWmm_pos : 0 < ‖Wmm‖)
    (hsp_ex : ∃ k i j : Fin K, StrictPriority D k i j)
    (hviol : ∀ W' ∈ S, ‖W'‖ ≤ ‖Wmm‖ → W' ≠ Wmm →
      ∃ k i j : Fin K, StrictPriority D k i j ∧ dotProduct (E i - E j) (W'.mulVec (E k)) < 1)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ 0 < 1 - ε ∧ ∀ W' ∈ S, ‖W'‖ ≤ ‖Wmm‖ → δ * ‖Wmm‖ ≤ ‖W' - Wmm‖ →
      ∃ k i j : Fin K, StrictPriority D k i j ∧
        dotProduct (E i - E j) (W'.mulVec (E k)) ≤ 1 - ε := by
  classical
  set Kset : Set (Matrix (Fin d) (Fin d) ℝ) :=
    (S ∩ Metric.closedBall 0 ‖Wmm‖) ∩ {W' | δ * ‖Wmm‖ ≤ ‖W' - Wmm‖}
  by_cases hK : Kset.Nonempty
  · set SP : Finset (Fin K × Fin K × Fin K) :=
      Finset.univ.filter fun p ↦ StrictPriority D p.1 p.2.1 p.2.2
    obtain ⟨k₀, i₀, j₀, hsp₀⟩ := hsp_ex
    have hSP : SP.Nonempty := ⟨(k₀, i₀, j₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsp₀⟩⟩
    let φ : Matrix (Fin d) (Fin d) ℝ → ℝ :=
      fun W' ↦ SP.inf' hSP fun p ↦ dotProduct (E p.2.1 - E p.2.2) (W'.mulVec (E p.1))
    have hφ_cont : Continuous φ := continuous_inf'_finset SP hSP _ fun p _ ↦ by
      simp_rw [← inner_tokenPairMat_left]; exact continuous_const.inner continuous_id
    have hK_comp : IsCompact Kset :=
      ((isCompact_closedBall (0 : Matrix (Fin d) (Fin d) ℝ) ‖Wmm‖).inter_left hS).inter_right
        (isClosed_le continuous_const (continuous_norm.comp (continuous_id.sub continuous_const)))
    obtain ⟨W₀, hW₀_mem, hW₀_max⟩ := hK_comp.exists_isMaxOn hK hφ_cont.continuousOn
    have hφ_lt : φ W₀ < 1 := by
      have hne₀ : W₀ ≠ Wmm := fun heq ↦ by
        have h1 : δ * ‖Wmm‖ ≤ 0 := by simpa [heq] using hW₀_mem.2
        linarith [mul_pos hδ hWmm_pos]
      obtain ⟨k, y, x, hsp, hlt⟩ := hviol W₀ hW₀_mem.1.1 (by simpa using hW₀_mem.1.2) hne₀
      exact (Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ (k, y, x), hsp⟩)).trans_lt hlt
    refine ⟨min 2⁻¹ (1 - φ W₀), lt_min (by positivity) (sub_pos.mpr hφ_lt),
      by linarith [min_le_left (2⁻¹ : ℝ) (1 - φ W₀)], fun W' hWS hWnorm hWdiff ↦ ?_⟩
    have hmax : φ W' ≤ φ W₀ := hW₀_max ⟨⟨hWS, by simpa using hWnorm⟩, hWdiff⟩
    have hle : φ W' ≤ 1 - min 2⁻¹ (1 - φ W₀) := by linarith [min_le_right (2⁻¹ : ℝ) (1 - φ W₀)]
    have hnot_all : ¬ ∀ p ∈ SP, 1 - min 2⁻¹ (1 - φ W₀) <
        dotProduct (E p.2.1 - E p.2.2) (W'.mulVec (E p.1)) :=
      fun hall ↦ not_lt_of_ge hle ((Finset.lt_inf'_iff hSP).mpr hall)
    push Not at hnot_all; obtain ⟨⟨k, y, x⟩, hp_mem, hp_le⟩ := hnot_all
    exact ⟨k, y, x, (Finset.mem_filter.mp hp_mem).2, hp_le⟩
  · exact ⟨2⁻¹, by positivity, by norm_num, fun W' hWS hWnorm hWdiff ↦
      (hK ⟨W', ⟨hWS, by simpa using hWnorm⟩, hWdiff⟩).elim⟩
private lemma rescale_norm_and_diff {d : ℕ} {W Wmm : Matrix (Fin d) (Fin d) ℝ} {R δ : ℝ}
    (hR : 0 < R) (hWmm : 0 < ‖Wmm‖) (hW : ‖W‖ ≤ R) (hdiff : δ ≤ ‖R⁻¹ • W - (‖Wmm‖)⁻¹ • Wmm‖) :
    ‖(R * (‖Wmm‖)⁻¹)⁻¹ • W‖ ≤ ‖Wmm‖ ∧ δ * ‖Wmm‖ ≤ ‖(R * (‖Wmm‖)⁻¹)⁻¹ • W - Wmm‖ ∧
      W = (R * (‖Wmm‖)⁻¹) • ((R * (‖Wmm‖)⁻¹)⁻¹ • W) := by
  have hRΘ : 0 < R * (‖Wmm‖)⁻¹ := mul_pos hR (inv_pos.mpr hWmm)
  have hscal : (R * (‖Wmm‖)⁻¹)⁻¹ = ‖Wmm‖ * R⁻¹ := by rw [_root_.mul_inv_rev, inv_inv]
  refine ⟨?_, ?_, by rw [smul_smul, mul_inv_cancel₀ hRΘ.ne', one_smul]⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hRΘ), hscal]
    exact (mul_le_mul_of_nonneg_left hW (by positivity)).trans_eq (by field_simp [hR.ne'])
  · have heq : (R * (‖Wmm‖)⁻¹)⁻¹ • W - Wmm = ‖Wmm‖ • (R⁻¹ • W - (‖Wmm‖)⁻¹ • Wmm) := by
      rw [hscal, smul_sub, smul_smul, smul_smul, mul_inv_cancel₀ hWmm.ne', one_smul]
    rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos hWmm, mul_comm δ ‖Wmm‖]
    exact mul_le_mul_of_nonneg_left hdiff hWmm.le
private lemma exp_rate_lt {C₁ C₂ ε Θ R : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hε : 0 < ε)
    (hΘ : 0 < Θ) (hR : (Real.log (C₁ / C₂) + 1) / (ε * Θ) ≤ R) :
    C₁ * Real.exp (-(R * Θ)) < C₂ * Real.exp (-(1 - ε) * (R * Θ)) := by
  have hlog_lt : Real.log (C₁ / C₂) < ε * Θ * R := by
    linarith [(div_le_iff₀ (mul_pos hε hΘ)).mp hR]
  have hexp_lt : C₁ / C₂ < Real.exp (ε * Θ * R) := by
    rw [← Real.exp_log (div_pos hC₁ hC₂)]; exact Real.exp_lt_exp.mpr hlog_lt
  have hmul := mul_lt_mul_of_pos_right ((div_lt_iff₀ hC₂).mp hexp_lt) (Real.exp_pos (-(R * Θ)))
  have hrw : Real.exp (ε * Θ * R) * C₂ * Real.exp (-(R * Θ)) =
      C₂ * Real.exp (-(1 - ε) * (R * Θ)) := by
    rw [mul_right_comm, ← Real.exp_add,
      show ε * Θ * R + -(R * Θ) = -(1 - ε) * (R * Θ) by ring, mul_comm]
  rwa [hrw] at hmul
private lemma exists_strictPriority_of_graphSVMSol_ne_zero {n K d : ℕ}
    {E : Matrix (Fin K) (Fin d) ℝ} {D : Dataset n K} (hWmm : graphSVMSol E D ≠ 0) :
    ∃ k i j : Fin K, StrictPriority D k i j := by
  by_contra hno; push Not at hno
  exact hWmm (eq_graphSVMSol_of_isGraphSVMSol
    ⟨⟨fun _ _ _ _ ↦ by simp, fun k i j hsp ↦ (hno k i j hsp).elim⟩, fun _ _ ↦ by simp⟩).symm
private lemma exists_strictPriority_of_acycSVMSol_ne_zero {n K d : ℕ}
    {E : Matrix (Fin K) (Fin d) ℝ} {D : Dataset n K} (hWmm : acycSVMSol E D ≠ 0) :
    ∃ k i j : Fin K, StrictPriority D k i j := by
  by_contra hno; push Not at hno
  exact hWmm (eq_acycSVMSol_of_isAcycSVMSol
    ⟨fun k i j hsp ↦ (hno k i j hsp).elim, fun _ _ ↦ by simp⟩).symm
private lemma dataset_len_pos_of_strictPriority {n K : ℕ} {D : Dataset n K}
    (hsp : ∃ k i j : Fin K, StrictPriority D k i j) : 0 < n :=
  let ⟨i₀, _⟩ := exists_strictPosSet_nonempty_iff.mpr hsp; i₀.pos
private lemma eventually_isRegPathSol_regPathSol {n K d : ℕ} (E : Matrix (Fin K) (Fin d) ℝ)
    (c : Fin K → Fin d → ℝ) {ℓ : ℝ → ℝ} (hℓ : Continuous ℓ) (D : Dataset n K) :
    ∀ᶠ R in Filter.atTop, IsRegPathSol E c ℓ D R (regPathSol E c ℓ D R) :=
  (Filter.eventually_ge_atTop (0 : ℝ)).mono fun _ hR ↦ regPathSol_isRegPathSol E c hℓ D hR
end Helpers

/-! ### 2. Orthogonal-subspace regularization path -/
section OrthRegPath
variable {n K d : ℕ}
/-- Optimality predicate for the orthogonal-subspace regularization-path subproblem
$\min_{W \in \mathcal{S}_{\mathrm{fin}}^\perp, \|W\|_F \le R} \mathcal{L}(W + W^{\parallel})$. -/
def IsOrthRegPathSol (E : Matrix (Fin K) (Fin d) ℝ) (c : Fin K → Fin d → ℝ) (ℓ : ℝ → ℝ)
    (D : Dataset n K) (Wpar : Matrix (Fin d) (Fin d) ℝ) (R : ℝ)
    (Wperp : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  Wperp ∈ (cyclicSubspace E D)ᗮ ∧ ‖Wperp‖ ≤ R ∧
    ∀ W' ∈ (cyclicSubspace E D)ᗮ, ‖W'‖ ≤ R →
      ermRisk E c ℓ D (Wperp + Wpar) ≤ ermRisk E c ℓ D (W' + Wpar)
lemma isOrthRegPathSol_def (E : Matrix (Fin K) (Fin d) ℝ) (c : Fin K → Fin d → ℝ) (ℓ : ℝ → ℝ)
    (D : Dataset n K) (Wpar : Matrix (Fin d) (Fin d) ℝ) (R : ℝ)
    (Wperp : Matrix (Fin d) (Fin d) ℝ) :
    IsOrthRegPathSol E c ℓ D Wpar R Wperp = (Wperp ∈ (cyclicSubspace E D)ᗮ ∧ ‖Wperp‖ ≤ R ∧
      ∀ W' ∈ (cyclicSubspace E D)ᗮ, ‖W'‖ ≤ R →
        ermRisk E c ℓ D (Wperp + Wpar) ≤ ermRisk E c ℓ D (W' + Wpar)) := rfl
@[simp, grind =] lemma isOrthRegPathSol_iff {E : Matrix (Fin K) (Fin d) ℝ}
    {c : Fin K → Fin d → ℝ} {ℓ : ℝ → ℝ} {D : Dataset n K}
    {Wpar Wperp : Matrix (Fin d) (Fin d) ℝ} {R : ℝ} :
    IsOrthRegPathSol E c ℓ D Wpar R Wperp ↔ Wperp ∈ (cyclicSubspace E D)ᗮ ∧ ‖Wperp‖ ≤ R ∧
      ∀ W' ∈ (cyclicSubspace E D)ᗮ, ‖W'‖ ≤ R →
        ermRisk E c ℓ D (Wperp + Wpar) ≤ ermRisk E c ℓ D (W' + Wpar) := Iff.rfl
/-- Existence of an orthogonal-subspace regularization-path minimizer for `Continuous ℓ` and
`0 ≤ R`. -/
theorem exists_isOrthRegPathSol (E : Matrix (Fin K) (Fin d) ℝ) (c : Fin K → Fin d → ℝ)
    {ℓ : ℝ → ℝ} (hℓ : Continuous ℓ) (D : Dataset n K) (Wpar : Matrix (Fin d) (Fin d) ℝ)
    {R : ℝ} (hR : 0 ≤ R) : ∃ Wperp, IsOrthRegPathSol E c ℓ D Wpar R Wperp := by
  have hcomp :
      IsCompact (((cyclicSubspace E D)ᗮ : Set (Matrix (Fin d) (Fin d) ℝ)) ∩
        Metric.closedBall 0 R) :=
    (isCompact_closedBall (0 : Matrix (Fin d) (Fin d) ℝ) R).inter_left
      (cyclicSubspace E D)ᗮ.isClosed_of_finiteDimensional
  obtain ⟨Wperp, ⟨hmem, hball⟩, hmin⟩ := hcomp.exists_isMinOn
    ⟨0, Submodule.zero_mem _, Metric.mem_closedBall_self hR⟩
    ((continuous_ermRisk E c hℓ D).comp (continuous_id.add continuous_const)).continuousOn
  exact ⟨Wperp, hmem, by simpa using hball, fun W' hW' hnorm ↦ hmin ⟨hW', by simpa using hnorm⟩⟩
/-- Selected minimizer $\bar{W}_R^\perp(W^{\parallel})$ of `ermRisk E c ℓ D (· + Wpar)` over
`{W ∈ (cyclicSubspace E D)ᗮ | ‖W‖ ≤ R}`, returning `0` when none exists. -/
noncomputable def orthRegPathSol (E : Matrix (Fin K) (Fin d) ℝ) (c : Fin K → Fin d → ℝ)
    (ℓ : ℝ → ℝ) (D : Dataset n K) (Wpar : Matrix (Fin d) (Fin d) ℝ) (R : ℝ) :
    Matrix (Fin d) (Fin d) ℝ := by
  classical exact if h : ∃ Wperp, IsOrthRegPathSol E c ℓ D Wpar R Wperp then h.choose else 0
lemma orthRegPathSol_def (E : Matrix (Fin K) (Fin d) ℝ) (c : Fin K → Fin d → ℝ)
    (ℓ : ℝ → ℝ) (D : Dataset n K) (Wpar : Matrix (Fin d) (Fin d) ℝ) (R : ℝ) :
    orthRegPathSol E c ℓ D Wpar R = by
      classical exact if h : ∃ Wperp, IsOrthRegPathSol E c ℓ D Wpar R Wperp then h.choose
        else 0 := rfl
lemma orthRegPathSol_spec {E : Matrix (Fin K) (Fin d) ℝ} {c : Fin K → Fin d → ℝ} {ℓ : ℝ → ℝ}
    {D : Dataset n K} {Wpar : Matrix (Fin d) (Fin d) ℝ} {R : ℝ}
    (h : ∃ Wperp, IsOrthRegPathSol E c ℓ D Wpar R Wperp) :
    IsOrthRegPathSol E c ℓ D Wpar R (orthRegPathSol E c ℓ D Wpar R) := by
  classical simp only [orthRegPathSol]; split_ifs; exact h.choose_spec
/-- `orthRegPathSol` satisfies `IsOrthRegPathSol` whenever `Continuous ℓ` and `0 ≤ R`. -/
theorem orthRegPathSol_isOrthRegPathSol (E : Matrix (Fin K) (Fin d) ℝ) (c : Fin K → Fin d → ℝ)
    {ℓ : ℝ → ℝ} (hℓ : Continuous ℓ) (D : Dataset n K) (Wpar : Matrix (Fin d) (Fin d) ℝ)
    {R : ℝ} (hR : 0 ≤ R) :
    IsOrthRegPathSol E c ℓ D Wpar R (orthRegPathSol E c ℓ D Wpar R) :=
  orthRegPathSol_spec (exists_isOrthRegPathSol E c hℓ D Wpar hR)

private noncomputable abbrev orthStrictExpSum (E : Matrix (Fin K) (Fin d) ℝ) (D : Dataset n K)
    (U Wpar : Matrix (Fin d) (Fin d) ℝ) (i : Fin n) : ℝ :=
  ∑ t ∈ strictPosSet D i, Real.exp (attnLogits E Wpar (D i) t +
    (attnLogits E U (D i) t - dotProduct (E (D i).label) (U.mulVec (E (D i).lastToken))))
private lemma cyclicSampleScore_sub_sampleScore_orth_add {E : Matrix (Fin K) (Fin d) ℝ}
    {c : Fin K → Fin d → ℝ} {D : Dataset n K} (hc : IsAlignedHead E c) (hD : IsRealizable D)
    {U : Matrix (Fin d) (Fin d) ℝ} (hU : U ∈ (cyclicSubspace E D)ᗮ)
    (Wpar : Matrix (Fin d) (Fin d) ℝ) (i : Fin n) :
    cyclicSampleScore E c D Wpar i - sampleScore E c (U + Wpar) (D i) =
      ((∑ t ∈ labelPosSet (D i), Real.exp (attnLogits E Wpar (D i) t)) /
        ∑ t ∈ sccPosSet D i, Real.exp (attnLogits E Wpar (D i) t)) *
      (orthStrictExpSum E D U Wpar i /
        ((∑ t ∈ sccPosSet D i, Real.exp (attnLogits E Wpar (D i) t)) +
          orthStrictExpSum E D U Wpar i)) := by
  set a : ℝ := dotProduct (E (D i).label) (U.mulVec (E (D i).lastToken))
  set ci : ℝ := ∑ t ∈ labelPosSet (D i), Real.exp (attnLogits E Wpar (D i) t)
  set di : ℝ := ∑ t ∈ sccPosSet D i, Real.exp (attnLogits E Wpar (D i) t)
  set Ei : ℝ := orthStrictExpSum E D U Wpar i
  have hscc_eq {t : Fin (D i).len} (ht : t ∈ sccPosSet D i) : attnLogits E U (D i) t = a :=
    (mem_orthogonal_cyclicSubspace_iff_toSCC_eq.mp hU)
      (D i).lastToken ((D i).tokens t) (D i).label (mem_sccPosSet.mp ht)
  have hadd (t : Fin (D i).len) :
      attnLogits E (U + Wpar) (D i) t = attnLogits E U (D i) t + attnLogits E Wpar (D i) t := by
    simp [attnLogits_def, Matrix.add_mulVec, dotProduct_add]
  have hscore : sampleScore E c (U + Wpar) (D i) = ci / (di + Ei) := by
    rw [hc.sampleScore_eq_div_sum_exp, ← mul_div_mul_right _ _ (Real.exp_pos (-a)).ne']
    have hnum : (∑ t ∈ labelPosSet (D i), Real.exp (attnLogits E (U + Wpar) (D i) t)) *
        Real.exp (-a) = ci := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun t ht ↦ ?_
      rw [← Real.exp_add, hadd t, hscc_eq (labelPosSet_subset_sccPosSet D i ht)]; ring_nf
    have hden : (∑ t : Fin (D i).len, Real.exp (attnLogits E (U + Wpar) (D i) t)) *
        Real.exp (-a) = di + Ei := by
      rw [← sccPosSet_union_strictPosSet D i,
        Finset.sum_union (disjoint_sccPosSet_strictPosSet D i), add_mul, Finset.sum_mul,
        Finset.sum_mul]
      congr 1
      · refine Finset.sum_congr rfl fun t ht ↦ ?_
        rw [← Real.exp_add, hadd t, hscc_eq ht]; ring_nf
      · refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [← Real.exp_add, hadd t]; dsimp only [a]; ring_nf
    rw [hnum, hden]
  have hdi : 0 < di := Finset.sum_exp_pos (hD.sccPosSet_nonempty i) _
  have hden_pos : 0 < di + Ei :=
    add_pos_of_pos_of_nonneg hdi (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)
  rw [hc.cyclicSampleScore_eq_div_sum_exp, hscore]
  change ci / di - ci / (di + Ei) = (ci / di) * (Ei / (di + Ei))
  field_simp [hdi.ne', hden_pos.ne']; ring

/-- Uniform directional convergence of orthogonal-subspace regularization-path solutions over
bounded parallel shifts `‖Wpar‖ ≤ B`. -/
theorem exists_norm_inv_smul_orthRegPathSol_sub_lt {E : Matrix (Fin K) (Fin d) ℝ}
    {c : Fin K → Fin d → ℝ} {ℓ : ℝ → ℝ} {D : Dataset n K} (hc : IsAlignedHead E c)
    (hD : IsRealizable D) (hℓ_c1 : ContDiff ℝ 1 ℓ) (hℓ_neg : ∀ u, deriv ℓ u < 0)
    (hWmm : graphSVMSol E D ≠ 0) {B δ : ℝ} (hB : 0 ≤ B) (hδ : 0 < δ) :
    ∃ R₀ > 0, ∀ R ≥ R₀, ∀ Wpar : Matrix (Fin d) (Fin d) ℝ, ‖Wpar‖ ≤ B →
      ∀ Wperp : Matrix (Fin d) (Fin d) ℝ, IsOrthRegPathSol E c ℓ D Wpar R Wperp →
        ‖R⁻¹ • Wperp - (‖graphSVMSol E D‖)⁻¹ • graphSVMSol E D‖ < δ := by
  set Wmm : Matrix (Fin d) (Fin d) ℝ := graphSVMSol E D
  have hWmm_pos : 0 < ‖Wmm‖ := norm_pos_iff.mpr hWmm
  set Θ : ℝ := (‖Wmm‖)⁻¹; have hΘ_pos : 0 < Θ := inv_pos.mpr hWmm_pos
  have hsp_ex := exists_strictPriority_of_graphSVMSol_ne_zero hWmm
  have hn : 0 < n := dataset_len_pos_of_strictPriority hsp_ex
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hfeasWmm : IsGraphSVMFeasible E D Wmm :=
    isGraphSVMFeasible_graphSVMSol (hc.exists_isGraphSVMFeasible D)
  obtain ⟨ε, hε_pos, h1mε_pos, hviol⟩ := exists_margin_gap_on_collar
    (cyclicSubspace E D)ᗮ.isClosed_of_finiteDimensional hWmm_pos hsp_ex
    (fun _ hWo hWn hWne ↦ exists_strictPriority_lt_one_of_norm_le hWo hWn hWne) hδ
  obtain ⟨c_dn, hc_dn, c_up, hc_up, hslope⟩ :=
    c1_neg_deriv_slope_bounds hℓ_c1 hℓ_neg (zero_le_one : (0 : ℝ) ≤ 1)
  set bbar : ℝ := maxEmbedNorm E ^ 2 * B; have hbbar_nonneg : 0 ≤ bbar := by positivity
  let Tmax : ℝ := (maxSeqLen D : ℝ)
  have hTmax_one : 1 ≤ Tmax := Nat.one_le_cast.mpr (maxSeqLen_pos hn D)
  set Dmax : ℝ := Tmax * Real.exp bbar
  have hDmax_ge_one : 1 ≤ Dmax := by nlinarith [Real.one_le_exp hbbar_nonneg]
  have hDmax_pos : 0 < Dmax := zero_lt_one.trans_le hDmax_ge_one
  set C₁ : ℝ := c_up * Tmax * Real.exp (2 * bbar)
  set C₂ : ℝ := c_dn * Real.exp (-2 * bbar) / (2 * n * Dmax ^ 2)
  have hC₁_pos : 0 < C₁ := mul_pos (mul_pos hc_up (zero_lt_one.trans_le hTmax_one)) (Real.exp_pos _)
  have hC₂_pos : 0 < C₂ := div_pos (mul_pos hc_dn (Real.exp_pos _)) (by positivity)
  refine ⟨max 1 ((Real.log (C₁ / C₂) + 1) / (ε * Θ)), zero_lt_one.trans_le (le_max_left _ _),
    fun R hR Wpar hWpar Wperp hsol ↦ ?_⟩
  have hR_pos : 0 < R := zero_lt_one.trans_le ((le_max_left _ _).trans hR)
  have hRΘ_pos : 0 < R * Θ := mul_pos hR_pos hΘ_pos
  by_contra hnot_lt; push Not at hnot_lt
  obtain ⟨hW'_norm, hW'_diff, hWperp_eq⟩ := rescale_norm_and_diff hR_pos hWmm_pos hsol.2.1 hnot_lt
  set W' : Matrix (Fin d) (Fin d) ℝ := (R * Θ)⁻¹ • Wperp
  obtain ⟨k, y, x, hsp_kyx, hp_le⟩ := hviol W' (Submodule.smul_mem _ _ hsol.1) hW'_norm hW'_diff
  obtain ⟨_, m, hm_last, hm_lbl, t₀, ht₀_tok⟩ := hsp_kyx.1
  have ht₀_strict : t₀ ∈ strictPosSet D m :=
    mem_strictPosSet_iff_strictPriority.mpr (by simpa [hm_last, hm_lbl, ht₀_tok] using hsp_kyx)
  have hb_abs (i : Fin n) (t : Fin (D i).len) : |attnLogits E Wpar (D i) t| ≤ bbar :=
    (abs_dotProduct_mulVec_le E Wpar _ _).trans (mul_le_mul_of_nonneg_left hWpar (by positivity))
  have hterm_bounds (U : Matrix (Fin d) (Fin d) ℝ) (hU : U ∈ (cyclicSubspace E D)ᗮ) (i : Fin n) :
      c_dn * (cyclicSampleScore E c D Wpar i - sampleScore E c (U + Wpar) (D i)) ≤
        ℓ (sampleScore E c (U + Wpar) (D i)) - ℓ (cyclicSampleScore E c D Wpar i) ∧
      ℓ (sampleScore E c (U + Wpar) (D i)) - ℓ (cyclicSampleScore E c D Wpar i) ≤
        c_up * (cyclicSampleScore E c D Wpar i - sampleScore E c (U + Wpar) (D i)) := by
    have hu := sampleScore_mem_Ioc hc hD (U + Wpar) i
    have hv := cyclicSampleScore_mem_Ioc hc hD Wpar i
    have huv := sampleScore_le_cyclicSampleScore hc hD (U + Wpar) i
    rw [add_comm U Wpar, cyclicSampleScore_add_orthogonal Wpar hU i, add_comm Wpar U] at huv
    exact hslope _ ⟨hu.1.le, hu.2⟩ _ ⟨hv.1.le, hv.2⟩ huv
  have hgood_upper : ermRisk E c ℓ D ((R * Θ) • Wmm + Wpar) -
      (n : ℝ)⁻¹ * ∑ i, ℓ (cyclicSampleScore E c D Wpar i) ≤ C₁ * Real.exp (-(R * Θ)) := by
    have hWmm_orth : (R * Θ) • Wmm ∈ (cyclicSubspace E D)ᗮ :=
      Submodule.smul_mem _ _ hfeasWmm.mem_orthogonal_cyclicSubspace
    refine ermRisk_sub_avg_le hn fun i ↦ (hterm_bounds _ hWmm_orth i).2.trans ?_
    rw [cyclicSampleScore_sub_sampleScore_orth_add hc hD hWmm_orth Wpar i]
    set ci := ∑ t ∈ labelPosSet (D i), Real.exp (attnLogits E Wpar (D i) t)
    set di := ∑ t ∈ sccPosSet D i, Real.exp (attnLogits E Wpar (D i) t)
    set Ei := orthStrictExpSum E D ((R * Θ) • Wmm) Wpar i
    have hci_le_di : ci ≤ di := Finset.sum_le_sum_of_subset_of_nonneg
      (labelPosSet_subset_sccPosSet D i) fun _ _ _ ↦ (Real.exp_pos _).le
    obtain ⟨t₁, ht₁⟩ := hD.sccPosSet_nonempty i
    have hdi_ge : Real.exp (-bbar) ≤ di :=
      (Real.exp_le_exp.mpr (neg_le_of_abs_le (hb_abs i t₁))).trans
        (Finset.single_le_sum (fun _ _ ↦ (Real.exp_pos _).le) ht₁)
    have hdi_pos : 0 < di := (Real.exp_pos _).trans_le hdi_ge
    have hEi_nonneg : 0 ≤ Ei := Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le
    have hEi_le : Ei ≤ Tmax * Real.exp (bbar - R * Θ) := by
      calc Ei ≤ ∑ _t ∈ strictPosSet D i, Real.exp (bbar - R * Θ) := by
            refine Finset.sum_le_sum fun t ht ↦ Real.exp_le_exp.mpr ?_
            have hm_t := hfeasWmm.2 _ _ _ (mem_strictPosSet_iff_strictPriority.mp ht)
            rw [attnLogits_smul_sub_label]
            linarith [le_of_abs_le (hb_abs i t), mul_le_mul_of_nonneg_left hm_t hRΘ_pos.le]
        _ = ((strictPosSet D i).card : ℝ) * Real.exp (bbar - R * Θ) := by simp
        _ ≤ Tmax * Real.exp (bbar - R * Θ) :=
            mul_le_mul_of_nonneg_right (card_le_maxSeqLen_real D i _) (Real.exp_pos _).le
    have hprod_le : (ci / di) * (Ei / (di + Ei)) ≤ Ei / di := by
      simpa using mul_le_mul ((div_le_one hdi_pos).mpr hci_le_di)
        (div_le_div_of_nonneg_left hEi_nonneg hdi_pos (by linarith))
        (div_nonneg hEi_nonneg (by linarith)) zero_le_one
    have hquot_le : Ei / di ≤ Tmax * Real.exp (2 * bbar) * Real.exp (-(R * Θ)) :=
      (div_le_div₀ (mul_nonneg (zero_le_one.trans hTmax_one) (Real.exp_pos _).le)
        hEi_le (Real.exp_pos _) hdi_ge).trans_eq (by
          rw [div_eq_mul_inv, ← Real.exp_neg, neg_neg, mul_assoc, ← Real.exp_add,
            show bbar - R * Θ + bbar = 2 * bbar + -(R * Θ) by ring, Real.exp_add]; ring)
    exact (mul_le_mul_of_nonneg_left hprod_le hc_up.le).trans
      (by simpa [C₁, mul_assoc] using mul_le_mul_of_nonneg_left hquot_le hc_up.le)
  have hbad_lower : C₂ * Real.exp (-(1 - ε) * (R * Θ)) ≤
      ermRisk E c ℓ D (Wperp + Wpar) - (n : ℝ)⁻¹ * ∑ i, ℓ (cyclicSampleScore E c D Wpar i) := by
    have hnonneg (i : Fin n) : 0 ≤ ℓ (sampleScore E c (Wperp + Wpar) (D i)) -
        ℓ (cyclicSampleScore E c D Wpar i) := by
      have hle := sampleScore_le_cyclicSampleScore hc hD (Wperp + Wpar) i
      rw [add_comm Wperp Wpar, cyclicSampleScore_add_orthogonal Wpar hsol.1 i,
        add_comm Wpar Wperp] at hle
      exact (mul_nonneg hc_dn.le (sub_nonneg.mpr hle)).trans (hterm_bounds Wperp hsol.1 i).1
    have hm_lower : c_dn * Real.exp (-2 * bbar) / (2 * Dmax ^ 2) *
        Real.exp (-(1 - ε) * (R * Θ)) ≤
          ℓ (sampleScore E c (Wperp + Wpar) (D m)) - ℓ (cyclicSampleScore E c D Wpar m) := by
      refine le_trans ?_ (hterm_bounds Wperp hsol.1 m).1
      rw [cyclicSampleScore_sub_sampleScore_orth_add hc hD hsol.1 Wpar m]
      set cm := ∑ t ∈ labelPosSet (D m), Real.exp (attnLogits E Wpar (D m) t)
      set dm := ∑ t ∈ sccPosSet D m, Real.exp (attnLogits E Wpar (D m) t)
      set Em := orthStrictExpSum E D Wperp Wpar m
      set e₀ : ℝ := Real.exp (-bbar - (1 - ε) * (R * Θ))
      obtain ⟨t₁, ht₁⟩ := hD.labelPosSet_nonempty m
      have hcm_ge : Real.exp (-bbar) ≤ cm :=
        (Real.exp_le_exp.mpr (neg_le_of_abs_le (hb_abs m t₁))).trans
          (Finset.single_le_sum (fun _ _ ↦ (Real.exp_pos _).le) ht₁)
      have hdm_pos : 0 < dm := Finset.sum_exp_pos (hD.sccPosSet_nonempty m) _
      have hdm_le : dm ≤ Dmax := by
        calc dm ≤ ∑ _t ∈ sccPosSet D m, Real.exp bbar :=
              Finset.sum_le_sum fun t _ ↦ Real.exp_le_exp.mpr (le_of_abs_le (hb_abs m t))
          _ = ((sccPosSet D m).card : ℝ) * Real.exp bbar := by simp
          _ ≤ Dmax :=
              mul_le_mul_of_nonneg_right (card_le_maxSeqLen_real D m _) (Real.exp_pos _).le
      have he₀_le_Dmax : e₀ ≤ Dmax :=
        (Real.exp_le_one_iff.mpr (by nlinarith [mul_pos h1mε_pos hRΘ_pos])).trans hDmax_ge_one
      have hEm_ge : e₀ ≤ Em := by
        refine le_trans (Real.exp_le_exp.mpr ?_)
          (Finset.single_le_sum (fun _ _ ↦ (Real.exp_pos _).le) ht₀_strict)
        have hlog_eq : attnLogits E Wperp (D m) t₀ -
            dotProduct (E (D m).label) (Wperp.mulVec (E (D m).lastToken)) =
            -(R * Θ) * dotProduct (E y - E x) (W'.mulVec (E k)) := by
          conv_lhs => rw [hWperp_eq]
          rw [attnLogits_smul_sub_label, ht₀_tok, hm_last, hm_lbl]
        rw [hlog_eq]
        nlinarith [neg_le_of_abs_le (hb_abs m t₀), mul_le_mul_of_nonneg_left hp_le hRΘ_pos.le]
      have halg : c_dn * ((Real.exp (-bbar) / Dmax) * (e₀ / (2 * Dmax))) =
          c_dn * Real.exp (-2 * bbar) / (2 * Dmax ^ 2) * Real.exp (-(1 - ε) * (R * Θ)) := by
        dsimp [e₀]
        rw [show -bbar - (1 - ε) * (R * Θ) = -bbar + -(1 - ε) * (R * Θ) by ring, Real.exp_add,
          show (-2 : ℝ) * bbar = -bbar + -bbar by ring, Real.exp_add]
        field_simp [hDmax_pos.ne']
      rw [← halg]; exact mul_le_mul_of_nonneg_left
        (mul_le_mul (div_le_div₀ ((Real.exp_pos _).le.trans hcm_ge) hcm_ge hdm_pos hdm_le)
          (div_two_mul_le_div_add (Real.exp_pos _) hdm_pos hdm_le he₀_le_Dmax hEm_ge)
          (div_nonneg (Real.exp_pos _).le (by positivity))
          (div_nonneg ((Real.exp_pos _).le.trans hcm_ge) hdm_pos.le)) hc_dn.le
    exact (le_of_eq (by dsimp [C₂]; field_simp [hn_pos.ne', hDmax_pos.ne'])).trans
      (avg_le_ermRisk_sub_avg m hnonneg hm_lower)
  have hexp := exp_rate_lt hC₁_pos hC₂_pos hε_pos hΘ_pos ((le_max_right _ _).trans hR)
  have hcomp_norm : ‖(R * Θ) • Wmm‖ ≤ R := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hRΘ_pos]
    dsimp [Θ]; rw [mul_assoc, inv_mul_cancel₀ hWmm_pos.ne', mul_one]
  linarith [hsol.2.2 _ (Submodule.smul_mem _ _ hfeasWmm.mem_orthogonal_cyclicSubspace) hcomp_norm]

/-- Directional convergence of any eventually optimal orthogonal-subspace regularization-path
family `Wperp` at fixed parallel shift `Wpar` to `(‖graphSVMSol E D‖)⁻¹ • graphSVMSol E D`. -/
theorem tendsto_orthRegPath_div_atTop {E : Matrix (Fin K) (Fin d) ℝ} {c : Fin K → Fin d → ℝ}
    {ℓ : ℝ → ℝ} {D : Dataset n K} (hc : IsAlignedHead E c) (hD : IsRealizable D)
    (hℓ_c1 : ContDiff ℝ 1 ℓ) (hℓ_neg : ∀ u, deriv ℓ u < 0) (hWmm : graphSVMSol E D ≠ 0)
    (Wpar : Matrix (Fin d) (Fin d) ℝ) {Wperp : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hWperp : ∀ᶠ R in Filter.atTop, IsOrthRegPathSol E c ℓ D Wpar R (Wperp R)) :
    Tendsto (fun R : ℝ ↦ R⁻¹ • Wperp R) Filter.atTop
      (nhds ((‖graphSVMSol E D‖)⁻¹ • graphSVMSol E D)) := by
  refine tendsto_matrix_atTop_of_forall_pos fun δ hδ ↦ ?_
  obtain ⟨R₀, _, hR₀⟩ := exists_norm_inv_smul_orthRegPathSol_sub_lt hc hD hℓ_c1 hℓ_neg hWmm
    (norm_nonneg Wpar) hδ
  obtain ⟨R₁, hR₁⟩ := Filter.eventually_atTop.mp hWperp
  exact ⟨max R₀ R₁, fun R hR ↦ hR₀ R ((le_max_left _ _).trans hR) Wpar le_rfl (Wperp R)
    (hR₁ R ((le_max_right _ _).trans hR))⟩
/-- Directional convergence of `orthRegPathSol E c ℓ D Wpar` to
`(‖graphSVMSol E D‖)⁻¹ • graphSVMSol E D` as `R → ∞`. -/
theorem tendsto_orthRegPathSol_div_atTop {E : Matrix (Fin K) (Fin d) ℝ} {c : Fin K → Fin d → ℝ}
    {ℓ : ℝ → ℝ} {D : Dataset n K} (hc : IsAlignedHead E c) (hD : IsRealizable D)
    (hℓ_c1 : ContDiff ℝ 1 ℓ) (hℓ_neg : ∀ u, deriv ℓ u < 0) (hWmm : graphSVMSol E D ≠ 0)
    (Wpar : Matrix (Fin d) (Fin d) ℝ) :
    Tendsto (fun R : ℝ ↦ R⁻¹ • orthRegPathSol E c ℓ D Wpar R) Filter.atTop
      (nhds ((‖graphSVMSol E D‖)⁻¹ • graphSVMSol E D)) :=
  tendsto_orthRegPath_div_atTop hc hD hℓ_c1 hℓ_neg hWmm Wpar
    ((Filter.eventually_ge_atTop (0 : ℝ)).mono fun _ hR ↦
      orthRegPathSol_isOrthRegPathSol E c hℓ_c1.continuous D Wpar hR)
end OrthRegPath

/-! ### 3. General regularization-path implicit bias -/
section GeneralRegPath
variable {n K d : ℕ} {E : Matrix (Fin K) (Fin d) ℝ} {c : Fin K → Fin d → ℝ} {ℓ : ℝ → ℝ}
  {D : Dataset n K}
/-- Under aligned heads, realizability, and continuity of `ℓ` on `(0, 1]`, `cyclicSolSet E c ℓ D`
coincides with the set of minimizers of `asympErmRisk E c ℓ D` over `cyclicSubspace E D`. -/
theorem mem_cyclicSolSet_iff_forall_asympErmRisk_le (hc : IsAlignedHead E c) (hD : IsRealizable D)
    (hℓ : ContinuousOn ℓ (Set.Ioc 0 1)) (W : Matrix (Fin d) (Fin d) ℝ) :
    W ∈ cyclicSolSet E c ℓ D ↔ W ∈ cyclicSubspace E D ∧
      ∀ W' ∈ cyclicSubspace E D, asympErmRisk E c ℓ D W ≤ asympErmRisk E c ℓ D W' := by
  simp only [mem_cyclicSolSet, asympErmRisk_eq hc hD hℓ, add_le_add_iff_left]
private lemma exists_mem_cyclicSolSet_and_subset_closedBall (hℓ : Continuous ℓ) {M δ : ℝ}
    (hM : 0 ≤ M) (hδ : 0 < δ)
    (hgap : ∀ W ∈ cyclicSubspace E D, M < ‖W‖ →
      sInf (cyclicErmRisk E c ℓ D '' (cyclicSubspace E D : Set _)) + δ ≤ cyclicErmRisk E c ℓ D W) :
    (∃ Wstar ∈ cyclicSolSet E c ℓ D, cyclicErmRisk E c ℓ D Wstar =
      sInf (cyclicErmRisk E c ℓ D '' (cyclicSubspace E D : Set _))) ∧
      cyclicSolSet E c ℓ D ⊆ Metric.closedBall 0 M := by
  set S_img : Set ℝ := cyclicErmRisk E c ℓ D '' (cyclicSubspace E D : Set _)
  have hKM_comp :
      IsCompact ((cyclicSubspace E D : Set (Matrix (Fin d) (Fin d) ℝ)) ∩
        Metric.closedBall 0 M) :=
    (isCompact_closedBall (0 : Matrix (Fin d) (Fin d) ℝ) M).inter_left
      (cyclicSubspace E D).isClosed_of_finiteDimensional
  obtain ⟨Wstar, ⟨hWstar_mem, _⟩, hWstar_min⟩ := hKM_comp.exists_isMinOn
    ⟨0, Submodule.zero_mem _, Metric.mem_closedBall_self hM⟩
    (continuous_cyclicErmRisk E c hℓ D).continuousOn
  have hbdd : BddBelow S_img := ⟨min (cyclicErmRisk E c ℓ D Wstar) (sInf S_img + δ), by
    rintro _ ⟨W, hW, rfl⟩; by_cases hle : ‖W‖ ≤ M
    exacts [(min_le_left _ _).trans (hWstar_min ⟨hW, by simpa using hle⟩),
      (min_le_right _ _).trans (hgap W hW (lt_of_not_ge hle))]⟩
  have hle_inf : cyclicErmRisk E c ℓ D Wstar ≤ sInf S_img := by
    by_contra hlt; push Not at hlt
    have hη : 0 < min δ (cyclicErmRisk E c ℓ D Wstar - sInf S_img) := lt_min hδ (sub_pos.mpr hlt)
    obtain ⟨_, ⟨W, hW, rfl⟩, hW_lt⟩ := (csInf_lt_iff hbdd ⟨_, 0, Submodule.zero_mem _, rfl⟩).mp
      (lt_add_of_pos_right _ hη)
    by_cases hnorm : ‖W‖ ≤ M
    · have h1 : cyclicErmRisk E c ℓ D Wstar ≤ cyclicErmRisk E c ℓ D W :=
        hWstar_min ⟨hW, by simpa using hnorm⟩
      linarith [min_le_right δ (cyclicErmRisk E c ℓ D Wstar - sInf S_img)]
    · linarith [hgap W hW (lt_of_not_ge hnorm),
        min_le_left δ (cyclicErmRisk E c ℓ D Wstar - sInf S_img)]
  have heq_inf : cyclicErmRisk E c ℓ D Wstar = sInf S_img :=
    le_antisymm hle_inf (csInf_le hbdd ⟨Wstar, hWstar_mem, rfl⟩)
  refine ⟨⟨Wstar, ⟨hWstar_mem, fun W' hW' ↦ heq_inf.le.trans (csInf_le hbdd ⟨W', hW', rfl⟩)⟩,
    heq_inf⟩, fun W hW ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]; by_contra hgt; push Not at hgt
  linarith [hgap W hW.1 hgt, hW.2 Wstar hWstar_mem]

/-- Under an asymptotic coercivity gap on `cyclicSubspace E D` and continuity of `ℓ`,
`cyclicSolSet E c ℓ D` is nonempty and bounded. -/
theorem nonempty_and_isBounded_cyclicSolSet (hℓ : Continuous ℓ)
    (hcoer : ∃ M ≥ 0, ∃ δ > 0, ∀ W ∈ cyclicSubspace E D, M < ‖W‖ →
      sInf (cyclicErmRisk E c ℓ D '' (cyclicSubspace E D : Set _)) + δ ≤ cyclicErmRisk E c ℓ D W) :
    (cyclicSolSet E c ℓ D).Nonempty ∧ Bornology.IsBounded (cyclicSolSet E c ℓ D) := by
  obtain ⟨M, hM, δ, hδ, hgap⟩ := hcoer
  obtain ⟨⟨Wstar, hWstar, _⟩, hsub⟩ := exists_mem_cyclicSolSet_and_subset_closedBall hℓ hM hδ hgap
  exact ⟨⟨Wstar, hWstar⟩, Metric.isBounded_closedBall.subset hsub⟩
/-- Under an asymptotic coercivity gap on `cyclicSubspace E D` and continuity of `ℓ`,
`cyclicSolSet E c ℓ D` is compact. -/
theorem isCompact_cyclicSolSet (hℓ : Continuous ℓ)
    (hcoer : ∃ M ≥ 0, ∃ δ > 0, ∀ W ∈ cyclicSubspace E D, M < ‖W‖ →
      sInf (cyclicErmRisk E c ℓ D '' (cyclicSubspace E D : Set _)) + δ ≤ cyclicErmRisk E c ℓ D W) :
    IsCompact (cyclicSolSet E c ℓ D) := by
  obtain ⟨M, hM, δ, hδ, hgap⟩ := hcoer
  obtain ⟨_, hsub⟩ := exists_mem_cyclicSolSet_and_subset_closedBall hℓ hM hδ hgap
  have hclosed : IsClosed (cyclicSolSet E c ℓ D) := by
    have heq : cyclicSolSet E c ℓ D = (cyclicSubspace E D : Set _) ∩
        ⋂ W' ∈ (cyclicSubspace E D : Set _),
          {W | cyclicErmRisk E c ℓ D W ≤ cyclicErmRisk E c ℓ D W'} := by ext W; simp
    rw [heq]; exact (cyclicSubspace E D).isClosed_of_finiteDimensional.inter
      (isClosed_biInter fun _ _ ↦ isClosed_le (continuous_cyclicErmRisk E c hℓ D) continuous_const)
  rw [(Set.inter_eq_right.mpr hsub).symm]
  exact (isCompact_closedBall (0 : Matrix (Fin d) (Fin d) ℝ) M).inter_right hclosed

/-- Along any eventually optimal regularization-path family `W_R`, `cyclicErmRisk` of the
orthogonal projection onto `cyclicSubspace E D` converges to the infimum over `cyclicSubspace`. -/
theorem tendsto_cyclicErmRisk_starProjection_of_isRegPathSol (hc : IsAlignedHead E c)
    (hD : IsRealizable D) (hℓ_c1 : ContDiff ℝ 1 ℓ) (hℓ_neg : ∀ u, deriv ℓ u < 0)
    (hWmm : graphSVMSol E D ≠ 0)
    (hcoer : ∃ M ≥ 0, ∃ δ > 0, ∀ W ∈ cyclicSubspace E D, M < ‖W‖ →
      sInf (cyclicErmRisk E c ℓ D '' (cyclicSubspace E D : Set _)) + δ ≤ cyclicErmRisk E c ℓ D W)
    {W_R : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hWR : ∀ᶠ R in Filter.atTop, IsRegPathSol E c ℓ D R (W_R R)) :
    Tendsto (fun R : ℝ ↦ cyclicErmRisk E c ℓ D ((cyclicSubspace E D).starProjection (W_R R)))
      Filter.atTop (nhds (sInf (cyclicErmRisk E c ℓ D '' (cyclicSubspace E D : Set _)))) := by
  obtain ⟨M, hM, δ, hδ, hgap⟩ := hcoer
  obtain ⟨⟨Wstar, hWstar_sol, hWstar_eq⟩, _⟩ :=
    exists_mem_cyclicSolSet_and_subset_closedBall hℓ_c1.continuous hM hδ hgap
  set Wmm : Matrix (Fin d) (Fin d) ℝ := graphSVMSol E D
  have hWmm_pos : 0 < ‖Wmm‖ := norm_pos_iff.mpr hWmm
  have hanti : Antitone ℓ := (strictAnti_of_deriv_neg hℓ_neg).antitone
  set c_nc : ℝ := (n : ℝ)⁻¹ * ((nonCyclicSampleSet D).card : ℝ) * ℓ 1
  set s : ℝ → ℝ := fun R ↦ Real.sqrt (R ^ 2 - ‖Wstar‖ ^ 2) / ‖Wmm‖
  have hs_atTop : Tendsto s Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop]; intro A
    refine Filter.eventually_atTop.mpr ⟨max (‖Wstar‖ + 1) (|A * ‖Wmm‖| + ‖Wstar‖ + 1),
      fun R hR ↦ ?_⟩
    by_cases hA : A ≤ 0
    · exact hA.trans (by positivity)
    · push Not at hA
      have hR_ge : A * ‖Wmm‖ + ‖Wstar‖ ≤ R := by
        linarith [(le_max_right _ _).trans hR, le_abs_self (A * ‖Wmm‖)]
      exact (le_div_iff₀ hWmm_pos).mpr ((Real.sqrt_sq (mul_pos hA hWmm_pos).le).symm.trans_le
        (Real.sqrt_le_sqrt (by nlinarith [mul_pos hA hWmm_pos, norm_nonneg Wstar])))
  have hupper_lim : Tendsto (fun R : ℝ ↦ ermRisk E c ℓ D (Wstar + s R • Wmm) - c_nc)
      Filter.atTop (nhds (cyclicErmRisk E c ℓ D Wstar)) := by
    simpa [c_nc] using ((tendsto_ermRisk_add_smul_graphSVMSol_of_continuous hc hD
      hℓ_c1.continuous Wstar).comp hs_atTop).sub_const c_nc
  rw [← hWstar_eq]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_lim
    (Filter.Eventually.of_forall fun R ↦
      hWstar_sol.2 _ (Submodule.starProjection_apply_mem _ (W_R R))) ?_
  refine (hWR.and (Filter.eventually_ge_atTop ‖Wstar‖)).mono fun R ⟨hsol, hR⟩ ↦ ?_
  have hlow : c_nc + cyclicErmRisk E c ℓ D ((cyclicSubspace E D).starProjection (W_R R)) ≤
      ermRisk E c ℓ D (W_R R) := by
    rw [← cyclicErmRisk_eq_starProjection E c ℓ D (W_R R)]
    simpa [c_nc, div_eq_inv_mul] using ermRisk_ge_cyclicErmRisk hc hD hanti (W_R R)
  have horth : ⟪Wstar, s R • Wmm⟫_ℝ = 0 := by
    rw [inner_smul_right, inner_graphSVMSol_eq_zero_of_mem_cyclicSubspace hWstar_sol.1, mul_zero]
  have hU_norm : Wstar + s R • Wmm ∈ Metric.closedBall 0 R := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsub_nonneg : 0 ≤ R ^ 2 - ‖Wstar‖ ^ 2 :=
      sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg Wstar) hR 2)
    have hsq : ‖Wstar + s R • Wmm‖ ^ 2 = R ^ 2 := by
      rw [norm_add_sq_real, horth, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) hWmm_pos.le), mul_pow,
        show s R ^ 2 * ‖Wmm‖ ^ 2 = Real.sqrt (R ^ 2 - ‖Wstar‖ ^ 2) ^ 2 by
          dsimp [s]; field_simp [hWmm_pos.ne'], Real.sq_sqrt hsub_nonneg]; ring
    nlinarith [norm_nonneg (Wstar + s R • Wmm), (norm_nonneg Wstar).trans hR]
  linarith [hsol.2 _ hU_norm]

private lemma eventually_norm_starProjection_le {M δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ W ∈ cyclicSubspace E D, M < ‖W‖ →
      sInf (cyclicErmRisk E c ℓ D '' (cyclicSubspace E D : Set _)) + δ ≤ cyclicErmRisk E c ℓ D W)
    {W_R : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hlim : Tendsto (fun R ↦ cyclicErmRisk E c ℓ D ((cyclicSubspace E D).starProjection (W_R R)))
      Filter.atTop (nhds (sInf (cyclicErmRisk E c ℓ D '' (cyclicSubspace E D : Set _))))) :
    ∀ᶠ R in Filter.atTop, ‖((cyclicSubspace E D).starProjection (W_R R) :
      Matrix (Fin d) (Fin d) ℝ)‖ ≤ M := by
  refine ((tendsto_order.mp hlim).2 _ (lt_add_of_pos_right _ hδ)).mono fun R hlt ↦ ?_
  by_contra hgt; push Not at hgt
  linarith [hgap _ (Submodule.starProjection_apply_mem _ (W_R R)) hgt]

/-- Along any eventually optimal regularization-path family `W_R`, the distance from
`(cyclicSubspace E D).starProjection (W_R R)` to `cyclicSolSet E c ℓ D` converges to `0`. -/
theorem tendsto_infDist_starProjection_cyclicSolSet_of_isRegPathSol (hc : IsAlignedHead E c)
    (hD : IsRealizable D) (hℓ_c1 : ContDiff ℝ 1 ℓ) (hℓ_neg : ∀ u, deriv ℓ u < 0)
    (hWmm : graphSVMSol E D ≠ 0)
    (hcoer : ∃ M ≥ 0, ∃ δ > 0, ∀ W ∈ cyclicSubspace E D, M < ‖W‖ →
      sInf (cyclicErmRisk E c ℓ D '' (cyclicSubspace E D : Set _)) + δ ≤ cyclicErmRisk E c ℓ D W)
    {W_R : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hWR : ∀ᶠ R in Filter.atTop, IsRegPathSol E c ℓ D R (W_R R)) :
    Tendsto (fun R : ℝ ↦ Metric.infDist ((cyclicSubspace E D).starProjection (W_R R))
      (cyclicSolSet E c ℓ D)) Filter.atTop (nhds 0) := by
  have hlim := tendsto_cyclicErmRisk_starProjection_of_isRegPathSol hc hD hℓ_c1 hℓ_neg hWmm
    hcoer hWR
  obtain ⟨M, hM, δ, hδ, hgap⟩ := hcoer
  obtain ⟨⟨Wstar, hWstar_sol, hWstar_eq⟩, _⟩ :=
    exists_mem_cyclicSolSet_and_subset_closedBall hℓ_c1.continuous hM hδ hgap
  have hev_norm := eventually_norm_starProjection_le hδ hgap hlim
  rw [Metric.tendsto_atTop]; intro ε hε
  set Cε : Set (Matrix (Fin d) (Fin d) ℝ) :=
    ((cyclicSubspace E D : Set _) ∩ Metric.closedBall 0 M) ∩
      {W | ε ≤ Metric.infDist W (cyclicSolSet E c ℓ D)}
  by_cases hCε : Cε.Nonempty
  · have hCε_comp : IsCompact Cε :=
      ((isCompact_closedBall (0 : Matrix (Fin d) (Fin d) ℝ) M).inter_left
        (cyclicSubspace E D).isClosed_of_finiteDimensional).inter_right
        (isClosed_le continuous_const (Metric.continuous_infDist_pt _))
    obtain ⟨W₁, hW₁_mem, hW₁_min⟩ :=
      hCε_comp.exists_isMinOn hCε (continuous_cyclicErmRisk E c hℓ_c1.continuous D).continuousOn
    have hW₁_gt : sInf (cyclicErmRisk E c ℓ D '' (cyclicSubspace E D : Set _)) <
        cyclicErmRisk E c ℓ D W₁ := by
      refine lt_of_le_of_ne (by rw [← hWstar_eq]; exact hWstar_sol.2 W₁ hW₁_mem.1.1) fun heq ↦ ?_
      have hsol₁ : W₁ ∈ cyclicSolSet E c ℓ D :=
        ⟨hW₁_mem.1.1, fun W' hW' ↦ by rw [← heq, ← hWstar_eq]; exact hWstar_sol.2 W' hW'⟩
      have h0 : Metric.infDist W₁ (cyclicSolSet E c ℓ D) = 0 := Metric.infDist_zero_of_mem hsol₁
      have hge_ε : ε ≤ Metric.infDist W₁ (cyclicSolSet E c ℓ D) := hW₁_mem.2; linarith
    obtain ⟨R₁, hR₁⟩ := Filter.eventually_atTop.mp (hev_norm.and ((tendsto_order.mp hlim).2 _
      hW₁_gt))
    refine ⟨R₁, fun R hR ↦ ?_⟩; obtain ⟨hnormR, hltR⟩ := hR₁ R hR
    rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg]; by_contra hge; push Not at hge
    have hminR : cyclicErmRisk E c ℓ D W₁ ≤
        cyclicErmRisk E c ℓ D ((cyclicSubspace E D).starProjection (W_R R)) :=
      hW₁_min ⟨⟨Submodule.starProjection_apply_mem _ _, by simpa using hnormR⟩, hge⟩
    linarith
  · obtain ⟨R₁, hR₁⟩ := Filter.eventually_atTop.mp hev_norm
    refine ⟨R₁, fun R hR ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg]; by_contra hge; push Not at hge
    exact hCε ⟨_, ⟨Submodule.starProjection_apply_mem _ _, by simpa using hR₁ R hR⟩, hge⟩

/-- When `cyclicSolSet E c ℓ D = {Wfin}`, the cyclic-subspace projection of any eventually optimal
regularization-path family `W_R` converges to `Wfin`. -/
theorem tendsto_starProjection_of_isRegPathSol_of_eq_singleton (hc : IsAlignedHead E c)
    (hD : IsRealizable D) (hℓ_c1 : ContDiff ℝ 1 ℓ) (hℓ_neg : ∀ u, deriv ℓ u < 0)
    (hWmm : graphSVMSol E D ≠ 0)
    (hcoer : ∃ M ≥ 0, ∃ δ > 0, ∀ W ∈ cyclicSubspace E D, M < ‖W‖ →
      sInf (cyclicErmRisk E c ℓ D '' (cyclicSubspace E D : Set _)) + δ ≤ cyclicErmRisk E c ℓ D W)
    {Wfin : Matrix (Fin d) (Fin d) ℝ} (huniq : cyclicSolSet E c ℓ D = {Wfin})
    {W_R : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hWR : ∀ᶠ R in Filter.atTop, IsRegPathSol E c ℓ D R (W_R R)) :
    Tendsto (fun R : ℝ ↦ ((cyclicSubspace E D).starProjection (W_R R) : Matrix (Fin d) (Fin d) ℝ))
      Filter.atTop (nhds Wfin) := by
  have h := tendsto_infDist_starProjection_cyclicSolSet_of_isRegPathSol hc hD hℓ_c1 hℓ_neg hWmm
    hcoer hWR
  rw [huniq] at h; simp_rw [Metric.infDist_singleton] at h
  exact tendsto_iff_dist_tendsto_zero.mpr h

/-- Directional convergence `R⁻¹ • W_R R → (‖graphSVMSol E D‖)⁻¹ • graphSVMSol E D` along any
eventually optimal regularization-path family `W_R`. -/
theorem tendsto_regPath_div_atTop (hc : IsAlignedHead E c) (hD : IsRealizable D)
    (hℓ_c1 : ContDiff ℝ 1 ℓ) (hℓ_neg : ∀ u, deriv ℓ u < 0) (hWmm : graphSVMSol E D ≠ 0)
    (hcoer : ∃ M ≥ 0, ∃ δ > 0, ∀ W ∈ cyclicSubspace E D, M < ‖W‖ →
      sInf (cyclicErmRisk E c ℓ D '' (cyclicSubspace E D : Set _)) + δ ≤ cyclicErmRisk E c ℓ D W)
    {W_R : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hWR : ∀ᶠ R in Filter.atTop, IsRegPathSol E c ℓ D R (W_R R)) :
    Tendsto (fun R : ℝ ↦ R⁻¹ • W_R R) Filter.atTop
      (nhds ((‖graphSVMSol E D‖)⁻¹ • graphSVMSol E D)) := by
  have hlim := tendsto_cyclicErmRisk_starProjection_of_isRegPathSol hc hD hℓ_c1 hℓ_neg hWmm
    hcoer hWR
  obtain ⟨M, hM, δc, hδc, hgap⟩ := hcoer
  have hev_norm := eventually_norm_starProjection_le hδc hgap hlim
  set Wmm : Matrix (Fin d) (Fin d) ℝ := graphSVMSol E D
  have hWmm_pos : 0 < ‖Wmm‖ := norm_pos_iff.mpr hWmm
  set umm : Matrix (Fin d) (Fin d) ℝ := (‖Wmm‖)⁻¹ • Wmm
  have humm_norm : ‖umm‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hWmm_pos),
      inv_mul_cancel₀ hWmm_pos.ne']
  refine tendsto_matrix_atTop_of_forall_pos fun ε hε ↦ ?_
  obtain ⟨R₀, hR₀_pos, hR₀⟩ := exists_norm_inv_smul_orthRegPathSol_sub_lt hc hD hℓ_c1 hℓ_neg
    hWmm hM (by positivity : 0 < ε / 3)
  obtain ⟨R₁, hR₁⟩ := Filter.eventually_atTop.mp (hWR.and hev_norm)
  refine ⟨max (max R₁ (R₀ + M + 1)) (3 * (M + 1) ^ 2 / ε + 1), fun R hR ↦ ?_⟩
  have hR_ge_R₁ : R₁ ≤ R := ((le_max_left _ _).trans (le_max_left _ _)).trans hR
  have hR_ge_R₀M : R₀ + M + 1 ≤ R := ((le_max_right _ _).trans (le_max_left _ _)).trans hR
  have hR_ge_eps : 3 * (M + 1) ^ 2 / ε + 1 ≤ R := (le_max_right _ _).trans hR
  have hR_pos : 0 < R := by linarith
  obtain ⟨hsolR, hpar_le⟩ := hR₁ R hR_ge_R₁
  set Wpar : Matrix (Fin d) (Fin d) ℝ := (cyclicSubspace E D).starProjection (W_R R)
  set Wperp : Matrix (Fin d) (Fin d) ℝ := W_R R - Wpar
  have hWperp_orth : Wperp ∈ (cyclicSubspace E D)ᗮ := Submodule.sub_starProjection_mem_orthogonal _
  have hWpar_mem : Wpar ∈ cyclicSubspace E D := Submodule.starProjection_apply_mem _ (W_R R)
  have hdecomp : W_R R = Wperp + Wpar := (sub_add_cancel (W_R R) Wpar).symm
  set R' : ℝ := Real.sqrt (R ^ 2 - ‖Wpar‖ ^ 2)
  have hsub_ge : R₀ ^ 2 ≤ R ^ 2 - ‖Wpar‖ ^ 2 := by
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) hpar_le 2]
  have hR'_ge_R₀ : R₀ ≤ R' := (Real.sqrt_sq hR₀_pos.le).symm.trans_le (Real.sqrt_le_sqrt hsub_ge)
  have hR'_pos : 0 < R' := hR₀_pos.trans_le hR'_ge_R₀
  have hR'_le_R : R' ≤ R :=
    (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖Wpar‖])).trans_eq (Real.sqrt_sq hR_pos.le)
  have horth_sol : IsOrthRegPathSol E c ℓ D Wpar R' Wperp := by
    have hWR_norm : ‖W_R R‖ ≤ R := by simpa using hsolR.1
    have horth1 : ⟪Wperp, Wpar⟫_ℝ = 0 := by
      rw [real_inner_comm]; exact (Submodule.mem_orthogonal _ _).mp hWperp_orth Wpar hWpar_mem
    have hpyth_WR : ‖W_R R‖ ^ 2 = ‖Wperp‖ ^ 2 + ‖Wpar‖ ^ 2 := by
      conv_lhs => rw [hdecomp]
      rw [norm_add_sq_real, horth1]; ring
    have hWperp_norm : ‖Wperp‖ ≤ R' := (Real.sqrt_sq (norm_nonneg Wperp)).symm.trans_le
      (Real.sqrt_le_sqrt (by nlinarith [pow_le_pow_left₀ (norm_nonneg (W_R R)) hWR_norm 2]))
    refine ⟨hWperp_orth, hWperp_norm, fun W' hW'_orth hW'_norm ↦ ?_⟩
    have horth2 : ⟪W', Wpar⟫_ℝ = 0 := by
      rw [real_inner_comm]; exact (Submodule.mem_orthogonal _ _).mp hW'_orth Wpar hWpar_mem
    have hpyth_W' : ‖W' + Wpar‖ ^ 2 ≤ R ^ 2 := by
      rw [norm_add_sq_real, horth2]
      have hsq' : ‖W'‖ ^ 2 ≤ R ^ 2 - ‖Wpar‖ ^ 2 :=
        (pow_le_pow_left₀ (norm_nonneg _) hW'_norm 2).trans_eq
          (Real.sq_sqrt (by linarith [sq_nonneg R₀]))
      linarith
    rw [← hdecomp]; exact hsolR.2 _ (by
      rw [Metric.mem_closedBall, dist_zero_right]; nlinarith [norm_nonneg (W' + Wpar)])
  have hdir_lt := hR₀ R' hR'_ge_R₀ Wpar hpar_le Wperp horth_sol
  have hsplit : R⁻¹ • W_R R - umm =
      (R' / R) • (R'⁻¹ • Wperp - umm) + (R' / R - 1) • umm + R⁻¹ • Wpar := by
    have hr : (R' / R) • (R'⁻¹ • Wperp) = R⁻¹ • Wperp := by
      rw [smul_smul]; congr 1; field_simp [hR'_pos.ne']
    conv_lhs => rw [hdecomp, smul_add]
    conv_rhs => rw [smul_sub, hr, sub_smul, one_smul]
    abel
  have hratio_nonneg : 0 ≤ R' / R := div_nonneg hR'_pos.le hR_pos.le
  have hratio_le_one : R' / R ≤ 1 := (div_le_one hR_pos).mpr hR'_le_R
  have hterm1 : ‖(R' / R) • (R'⁻¹ • Wperp - umm)‖ < ε / 3 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hratio_nonneg]
    exact (mul_le_mul_of_nonneg_right hratio_le_one (norm_nonneg _)).trans_lt
      (by simpa using hdir_lt)
  have hsmall : (M + 1) ^ 2 / R < ε / 3 := by
    have hlt_R : 3 * (M + 1) ^ 2 / ε < R := by linarith
    have hmul_ε : 3 * (M + 1) ^ 2 < R * ε := (div_lt_iff₀ hε).mp hlt_R
    exact (div_lt_iff₀ hR_pos).mpr (by linarith)
  have hterm2 : ‖(R' / R - 1) • umm‖ < ε / 3 := by
    rw [norm_smul, humm_norm, mul_one, Real.norm_eq_abs,
      abs_of_nonpos (sub_nonpos.mpr hratio_le_one), neg_sub]
    have h1 : 1 - R' / R ≤ 1 - (R' / R) ^ 2 := by
      nlinarith [mul_nonneg hratio_nonneg (sub_nonneg.mpr hratio_le_one)]
    have h2 : 1 - (R' / R) ^ 2 = ‖Wpar‖ ^ 2 / R ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by linarith [sq_nonneg R₀])]; field_simp [hR_pos.ne']; ring
    have h3 : ‖Wpar‖ ^ 2 / R ^ 2 ≤ (M + 1) ^ 2 / R :=
      div_le_div₀ (by positivity) (pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2)
        hR_pos (by nlinarith)
    linarith
  have hterm3 : ‖R⁻¹ • Wpar‖ < ε / 3 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR_pos), inv_mul_eq_div]
    exact (div_le_div_of_nonneg_right (by nlinarith) hR_pos.le).trans_lt hsmall
  rw [hsplit]
  linarith [norm_add_le ((R' / R) • (R'⁻¹ • Wperp - umm) + (R' / R - 1) • umm) (R⁻¹ • Wpar),
    norm_add_le ((R' / R) • (R'⁻¹ • Wperp - umm)) ((R' / R - 1) • umm)]

/-- Directional convergence of `regPathSol E c ℓ D` to
`(‖graphSVMSol E D‖)⁻¹ • graphSVMSol E D` as `R → ∞`. -/
theorem tendsto_regPathSol_div_atTop (hc : IsAlignedHead E c) (hD : IsRealizable D)
    (hℓ_c1 : ContDiff ℝ 1 ℓ) (hℓ_neg : ∀ u, deriv ℓ u < 0) (hWmm : graphSVMSol E D ≠ 0)
    (hcoer : ∃ M ≥ 0, ∃ δ > 0, ∀ W ∈ cyclicSubspace E D, M < ‖W‖ →
      sInf (cyclicErmRisk E c ℓ D '' (cyclicSubspace E D : Set _)) + δ ≤ cyclicErmRisk E c ℓ D W) :
    Tendsto (fun R : ℝ ↦ R⁻¹ • regPathSol E c ℓ D R) Filter.atTop
      (nhds ((‖graphSVMSol E D‖)⁻¹ • graphSVMSol E D)) :=
  tendsto_regPath_div_atTop hc hD hℓ_c1 hℓ_neg hWmm hcoer
    (eventually_isRegPathSol_regPathSol E c hℓ_c1.continuous D)
/-- Cluster convergence of `(cyclicSubspace E D).starProjection (regPathSol E c ℓ D R)` to
`cyclicSolSet E c ℓ D` as `R → ∞`. -/
theorem tendsto_infDist_starProjection_regPathSol_cyclicSolSet (hc : IsAlignedHead E c)
    (hD : IsRealizable D) (hℓ_c1 : ContDiff ℝ 1 ℓ) (hℓ_neg : ∀ u, deriv ℓ u < 0)
    (hWmm : graphSVMSol E D ≠ 0)
    (hcoer : ∃ M ≥ 0, ∃ δ > 0, ∀ W ∈ cyclicSubspace E D, M < ‖W‖ →
      sInf (cyclicErmRisk E c ℓ D '' (cyclicSubspace E D : Set _)) + δ ≤ cyclicErmRisk E c ℓ D W) :
    Tendsto (fun R : ℝ ↦ Metric.infDist ((cyclicSubspace E D).starProjection
      (regPathSol E c ℓ D R)) (cyclicSolSet E c ℓ D)) Filter.atTop (nhds 0) :=
  tendsto_infDist_starProjection_cyclicSolSet_of_isRegPathSol hc hD hℓ_c1 hℓ_neg hWmm hcoer
    (eventually_isRegPathSol_regPathSol E c hℓ_c1.continuous D)
/-- When `cyclicSolSet E c ℓ D = {Wfin}`, `(cyclicSubspace E D).starProjection
(regPathSol E c ℓ D R)` converges to `Wfin` as `R → ∞`. -/
theorem tendsto_starProjection_regPathSol_of_eq_singleton (hc : IsAlignedHead E c)
    (hD : IsRealizable D) (hℓ_c1 : ContDiff ℝ 1 ℓ) (hℓ_neg : ∀ u, deriv ℓ u < 0)
    (hWmm : graphSVMSol E D ≠ 0)
    (hcoer : ∃ M ≥ 0, ∃ δ > 0, ∀ W ∈ cyclicSubspace E D, M < ‖W‖ →
      sInf (cyclicErmRisk E c ℓ D '' (cyclicSubspace E D : Set _)) + δ ≤ cyclicErmRisk E c ℓ D W)
    {Wfin : Matrix (Fin d) (Fin d) ℝ} (huniq : cyclicSolSet E c ℓ D = {Wfin}) :
    Tendsto (fun R : ℝ ↦ ((cyclicSubspace E D).starProjection (regPathSol E c ℓ D R) :
      Matrix (Fin d) (Fin d) ℝ)) Filter.atTop (nhds Wfin) :=
  tendsto_starProjection_of_isRegPathSol_of_eq_singleton hc hD hℓ_c1 hℓ_neg hWmm hcoer huniq
    (eventually_isRegPathSol_regPathSol E c hℓ_c1.continuous D)
end GeneralRegPath

/-! ### 4. Acyclic dataset optimal risk and implicit bias -/
section AcyclicRegPath
variable {n K d : ℕ}
/-- Optimal asymptotic empirical risk $\mathcal{L}_\star = \frac{1}{n} \sum_{i=1}^n
\ell(c_{y_i}^\top e_{y_i})$. -/
noncomputable def acycOptRisk (E : Matrix (Fin K) (Fin d) ℝ) (c : Fin K → Fin d → ℝ)
    (ℓ : ℝ → ℝ) (D : Dataset n K) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, ℓ (dotProduct (c (D i).label) (E (D i).label))
lemma acycOptRisk_def (E : Matrix (Fin K) (Fin d) ℝ) (c : Fin K → Fin d → ℝ) (ℓ : ℝ → ℝ)
    (D : Dataset n K) : acycOptRisk E c ℓ D =
      (n : ℝ)⁻¹ * ∑ i : Fin n, ℓ (dotProduct (c (D i).label) (E (D i).label)) := rfl

private abbrev lblScore (E : Matrix (Fin K) (Fin d) ℝ) (c : Fin K → Fin d → ℝ)
    (s : Sample K) : ℝ := dotProduct (c s.label) (E s.label)
private noncomputable abbrev nonLblExpSum (E : Matrix (Fin K) (Fin d) ℝ)
    (U : Matrix (Fin d) (Fin d) ℝ) (s : Sample K) : ℝ :=
  ∑ t ∈ nonLabelPosSet s,
    Real.exp (attnLogits E U s t - dotProduct (E s.label) (U.mulVec (E s.lastToken)))
private lemma dotProduct_label_sub_sampleScore_eq {E : Matrix (Fin K) (Fin d) ℝ}
    {c : Fin K → Fin d → ℝ} (W : Matrix (Fin d) (Fin d) ℝ) (s : Sample K) :
    lblScore E c s - sampleScore E c W s = ∑ t ∈ nonLabelPosSet s, attnProb E W s t *
      (lblScore E c s - dotProduct (c s.label) (E (s.tokens t))) := by
  have h1 : lblScore E c s = ∑ t : Fin s.len, attnProb E W s t * lblScore E c s := by
    rw [← Finset.sum_mul, sum_attnProb, one_mul]
  conv_lhs =>
    rw [h1, sampleScore_eq_sum, ← Finset.sum_sub_distrib, ← labelPosSet_union_nonLabelPosSet s,
      Finset.sum_union (disjoint_labelPosSet_nonLabelPosSet s)]
  have hzero : (∑ t ∈ labelPosSet s, (attnProb E W s t * lblScore E c s -
      attnProb E W s t * dotProduct (c s.label) (E (s.tokens t)))) = 0 :=
    Finset.sum_eq_zero fun t ht ↦ by dsimp [lblScore]; rw [mem_labelPosSet.mp ht, sub_self]
  rw [hzero, zero_add]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma sampleScore_le_dotProduct_label {E : Matrix (Fin K) (Fin d) ℝ}
    {c : Fin K → Fin d → ℝ} (hc : IsStrictMaxHead E c) (W : Matrix (Fin d) (Fin d) ℝ)
    (s : Sample K) : sampleScore E c W s ≤ lblScore E c s := by
  have hnonneg : 0 ≤ lblScore E c s - sampleScore E c W s := by
    rw [dotProduct_label_sub_sampleScore_eq]
    exact Finset.sum_nonneg fun t ht ↦ mul_nonneg (attnProb_nonneg E W s t)
      (sub_nonneg.mpr (hc s.label (s.tokens t) (mem_nonLabelPosSet.mp ht)).le)
  linarith
private lemma sum_exp_mul_exp_neg_label (E : Matrix (Fin K) (Fin d) ℝ)
    (U : Matrix (Fin d) (Fin d) ℝ) (s : Sample K) :
    (∑ t' : Fin s.len, Real.exp (attnLogits E U s t')) *
      Real.exp (-dotProduct (E s.label) (U.mulVec (E s.lastToken))) =
    ((labelPosSet s).card : ℝ) + nonLblExpSum E U s := by
  rw [← labelPosSet_union_nonLabelPosSet s,
    Finset.sum_union (disjoint_labelPosSet_nonLabelPosSet s), add_mul, Finset.sum_mul,
    Finset.sum_mul]
  congr 1
  · rw [Finset.sum_congr rfl fun t ht ↦ by
      rw [← Real.exp_add, attnLogits_def, mem_labelPosSet.mp ht, add_neg_cancel, Real.exp_zero]]
    simp
  · exact Finset.sum_congr rfl fun _ _ ↦ by rw [← Real.exp_add, sub_eq_add_neg]

/-- Under a strict-argmax prediction head and antitone loss `ℓ`, `acycOptRisk` lower-bounds
`ermRisk` on every weight matrix `W`. -/
theorem acycOptRisk_le_ermRisk {E : Matrix (Fin K) (Fin d) ℝ} {c : Fin K → Fin d → ℝ}
    {ℓ : ℝ → ℝ} {D : Dataset n K} (hc : IsStrictMaxHead E c) (hℓ : Antitone ℓ)
    (W : Matrix (Fin d) (Fin d) ℝ) : acycOptRisk E c ℓ D ≤ ermRisk E c ℓ D W := by
  rw [acycOptRisk_def, ermRisk_def]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i _ ↦ hℓ (sampleScore_le_dotProduct_label hc W (D i))) (by positivity)
/-- Under a strict-argmax prediction head and strictly decreasing loss `ℓ`, `acycOptRisk` is
strictly smaller than `ermRisk E c ℓ D W` for every finite `W` whenever some token-priority graph
contains an edge. -/
theorem acycOptRisk_lt_ermRisk {E : Matrix (Fin K) (Fin d) ℝ} {c : Fin K → Fin d → ℝ}
    {ℓ : ℝ → ℝ} {D : Dataset n K} (hc : IsStrictMaxHead E c) (hℓ : StrictAnti ℓ)
    (hedges : ∃ k i j : Fin K, (tpg D k).Adj i j) (W : Matrix (Fin d) (Fin d) ℝ) :
    acycOptRisk E c ℓ D < ermRisk E c ℓ D W := by
  obtain ⟨k, y, x, hyx, i₀, _, hlbl, t₀, htok⟩ := hedges
  have ht₀_non : t₀ ∈ nonLabelPosSet (D i₀) :=
    mem_nonLabelPosSet.mpr (by rw [htok, hlbl]; exact hyx.symm)
  have hlt_i₀ : sampleScore E c W (D i₀) < lblScore E c (D i₀) := by
    have hpos : 0 < lblScore E c (D i₀) - sampleScore E c W (D i₀) := by
      rw [dotProduct_label_sub_sampleScore_eq]
      refine lt_of_lt_of_le (mul_pos (attnProb_pos E W (D i₀) t₀)
        (sub_pos.mpr (hc (D i₀).label ((D i₀).tokens t₀) (mem_nonLabelPosSet.mp ht₀_non))))
        (Finset.single_le_sum (fun t ht ↦ mul_nonneg (attnProb_nonneg E W (D i₀) t)
          (sub_nonneg.mpr (hc (D i₀).label ((D i₀).tokens t) (mem_nonLabelPosSet.mp ht)).le))
          ht₀_non)
    linarith
  rw [acycOptRisk_def, ermRisk_def]
  exact mul_lt_mul_of_pos_left
    (Finset.sum_lt_sum (fun i _ ↦ hℓ.antitone (sampleScore_le_dotProduct_label hc W (D i)))
      ⟨i₀, Finset.mem_univ i₀, hℓ hlt_i₀⟩) (inv_pos.mpr (Nat.cast_pos.mpr i₀.pos))

/-- Along rays `R • W` for any Acyc-SVM feasible `W` on an acyclic realizable dataset, the
per-sample attention output converges to the ground-truth label embedding `E (D i).label`. -/
theorem tendsto_attnOut_smul_of_isAcycSVMFeasible {E : Matrix (Fin K) (Fin d) ℝ}
    {D : Dataset n K} {W : Matrix (Fin d) (Fin d) ℝ} (hacyc : IsAcyclicDataset D)
    (hD : IsRealizable D) (hW : IsAcycSVMFeasible E D W) (i : Fin n) :
    Tendsto (fun R : ℝ ↦ attnOut E (R • W) (D i)) Filter.atTop (nhds (E (D i).label)) := by
  set Lcard : ℝ := ((labelPosSet (D i)).card : ℝ)
  have hLcard_pos : 0 < Lcard := Nat.cast_pos.mpr (hD.labelPosSet_nonempty i).card_pos
  have hexp_non {t : Fin (D i).len} (ht : t ∈ nonLabelPosSet (D i)) :
      Tendsto (fun R : ℝ ↦ Real.exp (attnLogits E (R • W) (D i) t -
        dotProduct (E (D i).label) ((R • W).mulVec (E (D i).lastToken))))
        Filter.atTop (nhds 0) := by
    have hm := hW _ _ _ ((strictPriority_iff_adj_of_isAcyclicDataset hacyc _ _ _).mpr
      ⟨(mem_nonLabelPosSet.mp ht).symm, i, rfl, rfl, t, rfl⟩)
    simp_rw [attnLogits_smul_sub_label, neg_mul, ← mul_neg]
    exact Real.tendsto_exp_atBot.comp (tendsto_id.atTop_mul_const_of_neg (by linarith))
  have hnon_tendsto : Tendsto (fun R : ℝ ↦ nonLblExpSum E (R • W) (D i)) Filter.atTop (nhds 0) := by
    simpa using tendsto_sum_finset (nonLabelPosSet (D i)) _ (fun _ ↦ 0) fun t ht ↦ hexp_non ht
  have hprob_lbl {t : Fin (D i).len} (ht : t ∈ labelPosSet (D i)) :
      Tendsto (fun R : ℝ ↦ attnProb E (R • W) (D i) t) Filter.atTop (nhds (1 / Lcard)) := by
    have heq (R : ℝ) : attnProb E (R • W) (D i) t = 1 / (Lcard + nonLblExpSum E (R • W) (D i)) := by
      set a := dotProduct (E (D i).label) ((R • W).mulVec (E (D i).lastToken))
      rw [attnProb_apply, ← mul_div_mul_right _ _ (Real.exp_pos (-a)).ne',
        sum_exp_mul_exp_neg_label, ← Real.exp_add, attnLogits_def, mem_labelPosSet.mp ht,
        add_neg_cancel, Real.exp_zero]
    simp_rw [heq]
    have hdiv := Tendsto.div (f := fun _ : ℝ ↦ (1 : ℝ)) tendsto_const_nhds
      (tendsto_const_nhds.add hnon_tendsto) (by linarith)
    rwa [add_zero] at hdiv
  have hprob_non {t : Fin (D i).len} (ht : t ∈ nonLabelPosSet (D i)) :
      Tendsto (fun R : ℝ ↦ attnProb E (R • W) (D i) t) Filter.atTop (nhds 0) := by
    have heq (R : ℝ) : attnProb E (R • W) (D i) t =
        Real.exp (attnLogits E (R • W) (D i) t -
          dotProduct (E (D i).label) ((R • W).mulVec (E (D i).lastToken))) /
        (Lcard + nonLblExpSum E (R • W) (D i)) := by
      set a := dotProduct (E (D i).label) ((R • W).mulVec (E (D i).lastToken))
      rw [attnProb_apply, ← mul_div_mul_right _ _ (Real.exp_pos (-a)).ne',
        sum_exp_mul_exp_neg_label, ← Real.exp_add, sub_eq_add_neg]
    simp_rw [heq]
    have hdiv := Tendsto.div (hexp_non ht) (tendsto_const_nhds.add hnon_tendsto) (by linarith)
    rwa [add_zero, zero_div] at hdiv
  refine tendsto_pi_nhds.mpr fun a ↦ ?_
  have hout_coord (R : ℝ) : attnOut E (R • W) (D i) a =
      (∑ t ∈ labelPosSet (D i), attnProb E (R • W) (D i) t * E (D i).label a) +
        ∑ t ∈ nonLabelPosSet (D i), attnProb E (R • W) (D i) t * E ((D i).tokens t) a := by
    simp only [attnOut_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [← labelPosSet_union_nonLabelPosSet (D i),
      Finset.sum_union (disjoint_labelPosSet_nonLabelPosSet (D i))]
    congr 1; exact Finset.sum_congr rfl fun t ht ↦ by rw [mem_labelPosSet.mp ht]
  simp_rw [hout_coord]
  have hsum := (tendsto_sum_finset (labelPosSet (D i))
    (fun t R ↦ attnProb E (R • W) (D i) t * E (D i).label a)
    (fun _ ↦ (1 / Lcard) * E (D i).label a) (fun t ht ↦ (hprob_lbl ht).mul_const _)).add
    (tendsto_sum_finset (nonLabelPosSet (D i))
      (fun t R ↦ attnProb E (R • W) (D i) t * E ((D i).tokens t) a) (fun _ ↦ 0)
      (fun t ht ↦ by simpa using (hprob_non ht).mul_const (E ((D i).tokens t) a)))
  have hlim_eq : (∑ _t ∈ labelPosSet (D i), (1 / Lcard) * E (D i).label a) +
      (∑ _t ∈ nonLabelPosSet (D i), (0 : ℝ)) = E (D i).label a := by
    rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_zero, add_zero]
    change Lcard * ((1 / Lcard) * E (D i).label a) = E (D i).label a
    rw [← mul_assoc, mul_one_div_cancel hLcard_pos.ne', one_mul]
  rwa [hlim_eq] at hsum

/-- Along rays `R • W` for any Acyc-SVM feasible `W` on an acyclic realizable dataset, `ermRisk`
converges to `acycOptRisk` as `R → ∞`. -/
theorem tendsto_ermRisk_smul_of_isAcycSVMFeasible {E : Matrix (Fin K) (Fin d) ℝ}
    {c : Fin K → Fin d → ℝ} {ℓ : ℝ → ℝ} {D : Dataset n K} (hacyc : IsAcyclicDataset D)
    (hD : IsRealizable D) (hℓ : Continuous ℓ) {W : Matrix (Fin d) (Fin d) ℝ}
    (hW : IsAcycSVMFeasible E D W) :
    Tendsto (fun R : ℝ ↦ ermRisk E c ℓ D (R • W)) Filter.atTop (nhds (acycOptRisk E c ℓ D)) := by
  rw [acycOptRisk_def]
  refine tendsto_const_nhds.mul (tendsto_sum_finset Finset.univ _ _ fun i _ ↦ ?_)
  have hcont_dot : Continuous (fun v : Fin d → ℝ ↦ dotProduct (c (D i).label) v) := by
    simp_rw [dotProduct]
    exact continuous_sum_finset Finset.univ _ fun a _ ↦ continuous_const.mul (continuous_apply a)
  exact hℓ.tendsto _ |>.comp
    (hcont_dot.tendsto _ |>.comp (tendsto_attnOut_smul_of_isAcycSVMFeasible hacyc hD hW i))

private lemma exists_strictPriority_lt_one_of_acycSVMSol {E : Matrix (Fin K) (Fin d) ℝ}
    {D : Dataset n K} {W' : Matrix (Fin d) (Fin d) ℝ} (hnorm : ‖W'‖ ≤ ‖acycSVMSol E D‖)
    (hne : W' ≠ acycSVMSol E D) :
    ∃ k i j : Fin K, StrictPriority D k i j ∧ dotProduct (E i - E j) (W'.mulVec (E k)) < 1 := by
  by_contra hall; push Not at hall
  have hsolWmm := isAcycSVMSol_acycSVMSol ⟨W', hall⟩
  exact hne <| eq_acycSVMSol_of_isAcycSVMSol ⟨hall, fun _ hW'' ↦ hnorm.trans (hsolWmm.2 _ hW'')⟩

/-- Directional convergence `R⁻¹ • W_R R → (‖acycSVMSol E D‖)⁻¹ • acycSVMSol E D` along any
eventually optimal regularization-path family `W_R` on an acyclic realizable dataset under a
strict-argmax prediction head. -/
theorem tendsto_regPath_div_atTop_of_isAcyclicDataset {E : Matrix (Fin K) (Fin d) ℝ}
    {c : Fin K → Fin d → ℝ} {ℓ : ℝ → ℝ} {D : Dataset n K} (hacyc : IsAcyclicDataset D)
    (hD : IsRealizable D) (hc : IsStrictMaxHead E c) (hℓ_c1 : ContDiff ℝ 1 ℓ)
    (hℓ_neg : ∀ u, deriv ℓ u < 0) (hfeas : ∃ W, IsAcycSVMFeasible E D W)
    (hWmm : acycSVMSol E D ≠ 0) {W_R : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hWR : ∀ᶠ R in Filter.atTop, IsRegPathSol E c ℓ D R (W_R R)) :
    Tendsto (fun R : ℝ ↦ R⁻¹ • W_R R) Filter.atTop
      (nhds ((‖acycSVMSol E D‖)⁻¹ • acycSVMSol E D)) := by
  classical
  set Wmm : Matrix (Fin d) (Fin d) ℝ := acycSVMSol E D
  have hWmm_pos : 0 < ‖Wmm‖ := norm_pos_iff.mpr hWmm
  set Θ : ℝ := (‖Wmm‖)⁻¹; have hΘ_pos : 0 < Θ := inv_pos.mpr hWmm_pos
  have hfeasWmm : IsAcycSVMFeasible E D Wmm := (isAcycSVMSol_acycSVMSol hfeas).1
  have hsp_ex := exists_strictPriority_of_acycSVMSol_ne_zero hWmm
  have hn : 0 < n := dataset_len_pos_of_strictPriority hsp_ex
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  obtain ⟨k₀, y₀, x₀, hsp₀⟩ := hsp_ex
  have hKK : (Finset.univ : Finset (Fin K × Fin K)).Nonempty := ⟨(y₀, x₀), Finset.mem_univ _⟩
  let Pairs : Finset (Fin K × Fin K) := Finset.univ.filter fun p ↦ p.1 ≠ p.2
  have hPairs : Pairs.Nonempty := ⟨(y₀, x₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsp₀.1.1⟩⟩
  let gapFn : Fin K × Fin K → ℝ := fun p ↦ dotProduct (c p.1) (E p.1) - dotProduct (c p.1) (E p.2)
  let c_min : ℝ := Pairs.inf' hPairs gapFn; let c_max : ℝ := Pairs.sup' hPairs gapFn
  have hc_min_pos : 0 < c_min := (Finset.lt_inf'_iff hPairs).mpr fun p hp ↦
    sub_pos.mpr (hc p.1 p.2 (Finset.mem_filter.mp hp).2.symm)
  have hc_max_pos : 0 < c_max := hc_min_pos.trans_le
    ((Finset.inf'_le gapFn hPairs.choose_spec).trans (Finset.le_sup' gapFn hPairs.choose_spec))
  let scoreFn : Fin K × Fin K → ℝ := fun p ↦ dotProduct (c p.1) (E p.2)
  let m_min : ℝ := (Finset.univ : Finset (Fin K × Fin K)).inf' hKK scoreFn
  let m_max : ℝ := (Finset.univ : Finset (Fin K × Fin K)).sup' hKK scoreFn
  obtain ⟨c_dn, hc_dn, c_up, hc_up, hslope⟩ := c1_neg_deriv_slope_bounds hℓ_c1 hℓ_neg
    ((Finset.inf'_le scoreFn hKK.choose_spec).trans (Finset.le_sup' scoreFn hKK.choose_spec))
  have hscore_Icc (U : Matrix (Fin d) (Fin d) ℝ) (s : Sample K) :
      sampleScore E c U s ∈ Set.Icc m_min m_max := by
    rw [sampleScore_eq_sum]; refine ⟨?_, ?_⟩
    · calc m_min = ∑ t : Fin s.len, attnProb E U s t * m_min := by
            rw [← Finset.sum_mul, sum_attnProb, one_mul]
        _ ≤ ∑ t : Fin s.len, attnProb E U s t * dotProduct (c s.label) (E (s.tokens t)) :=
          Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left
            (Finset.inf'_le scoreFn (Finset.mem_univ (s.label, s.tokens t)))
            (attnProb_nonneg E U s t)
    · calc ∑ t : Fin s.len, attnProb E U s t * dotProduct (c s.label) (E (s.tokens t))
          ≤ ∑ t : Fin s.len, attnProb E U s t * m_max :=
            Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left
              (Finset.le_sup' scoreFn (Finset.mem_univ (s.label, s.tokens t)))
              (attnProb_nonneg E U s t)
        _ = m_max := by rw [← Finset.sum_mul, sum_attnProb, one_mul]
  have hlbl_Icc (s : Sample K) : lblScore E c s ∈ Set.Icc m_min m_max :=
    ⟨Finset.inf'_le scoreFn (Finset.mem_univ (s.label, s.label)),
      Finset.le_sup' scoreFn (Finset.mem_univ (s.label, s.label))⟩
  have hnon_sum_eq (U : Matrix (Fin d) (Fin d) ℝ) (i : Fin n) :
      ∑ t ∈ nonLabelPosSet (D i), attnProb E U (D i) t =
        nonLblExpSum E U (D i) / (((labelPosSet (D i)).card : ℝ) + nonLblExpSum E U (D i)) := by
    set a := dotProduct (E (D i).label) (U.mulVec (E (D i).lastToken))
    simp only [attnProb_apply, ← Finset.sum_div]
    rw [← mul_div_mul_right _ _ (Real.exp_pos (-a)).ne', sum_exp_mul_exp_neg_label, Finset.sum_mul]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by rw [← Real.exp_add, sub_eq_add_neg]
  let Tmax : ℝ := (maxSeqLen D : ℝ)
  have hTmax_one : 1 ≤ Tmax := Nat.one_le_cast.mpr (maxSeqLen_pos hn D)
  have hTmax_pos : 0 < Tmax := zero_lt_one.trans_le hTmax_one
  refine tendsto_matrix_atTop_of_forall_pos fun δ hδ ↦ ?_
  obtain ⟨R_ev, hR_ev⟩ := Filter.eventually_atTop.mp hWR
  obtain ⟨ε, hε_pos, h1mε_pos, hviol⟩ := exists_margin_gap_on_collar isClosed_univ hWmm_pos
    ⟨k₀, y₀, x₀, hsp₀⟩ (fun _ _ hWn hWne ↦ exists_strictPriority_lt_one_of_acycSVMSol hWn hWne) hδ
  set C₁ : ℝ := c_up * c_max * Tmax; set C₂ : ℝ := c_dn * c_min / (2 * n * Tmax)
  have hC₁_pos : 0 < C₁ := mul_pos (mul_pos hc_up hc_max_pos) hTmax_pos
  have hC₂_pos : 0 < C₂ := div_pos (mul_pos hc_dn hc_min_pos) (by positivity)
  refine ⟨max (max 1 R_ev) ((Real.log (C₁ / C₂) + 1) / (ε * Θ)), fun R hR ↦ ?_⟩
  have hR_pos : 0 < R := zero_lt_one.trans_le (((le_max_left _ _).trans (le_max_left _ _)).trans hR)
  have hsol := hR_ev R (((le_max_right _ _).trans (le_max_left _ _)).trans hR)
  have hRΘ_pos : 0 < R * Θ := mul_pos hR_pos hΘ_pos
  by_contra hnot_lt; push Not at hnot_lt
  obtain ⟨hW'_norm, hW'_diff, hWR_eq⟩ :=
    rescale_norm_and_diff hR_pos hWmm_pos (by simpa using hsol.1) hnot_lt
  set W' : Matrix (Fin d) (Fin d) ℝ := (R * Θ)⁻¹ • W_R R
  obtain ⟨k, y, x, hsp_kyx, hp_le⟩ := hviol W' trivial hW'_norm hW'_diff
  obtain ⟨hyx, m, hm_last, hm_lbl, t₀, ht₀_tok⟩ := hsp_kyx.1
  have ht₀_non : t₀ ∈ nonLabelPosSet (D m) :=
    mem_nonLabelPosSet.mpr (by rw [ht₀_tok, hm_lbl]; exact hyx.symm)
  have hgood_upper : ermRisk E c ℓ D ((R * Θ) • Wmm) - acycOptRisk E c ℓ D ≤
      C₁ * Real.exp (-(R * Θ)) := by
    rw [acycOptRisk_def]; refine ermRisk_sub_avg_le hn fun i ↦ ?_
    have h1 := (hslope _ (hscore_Icc ((R * Θ) • Wmm) (D i)) _ (hlbl_Icc (D i))
      (sampleScore_le_dotProduct_label hc ((R * Θ) • Wmm) (D i))).2
    have hgap_i : lblScore E c (D i) - sampleScore E c ((R * Θ) • Wmm) (D i) ≤
        c_max * ∑ t ∈ nonLabelPosSet (D i), attnProb E ((R * Θ) • Wmm) (D i) t := by
      rw [dotProduct_label_sub_sampleScore_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun t ht ↦ ?_; rw [mul_comm c_max]
      exact mul_le_mul_of_nonneg_left (Finset.le_sup' gapFn (Finset.mem_filter.mpr
        ⟨Finset.mem_univ ((D i).label, (D i).tokens t), (mem_nonLabelPosSet.mp ht).symm⟩))
        (attnProb_nonneg E ((R * Θ) • Wmm) (D i) t)
    have hprob_le : ∑ t ∈ nonLabelPosSet (D i), attnProb E ((R * Θ) • Wmm) (D i) t ≤
        Tmax * Real.exp (-(R * Θ)) := by
      rw [hnon_sum_eq]
      set Ei := nonLblExpSum E ((R * Θ) • Wmm) (D i)
      have hL_ge : (1 : ℝ) ≤ ((labelPosSet (D i)).card : ℝ) :=
        Nat.one_le_cast.mpr (hD.labelPosSet_nonempty i).card_pos
      have hEi_nonneg : 0 ≤ Ei := Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le
      have hEi_le : Ei ≤ Tmax * Real.exp (-(R * Θ)) := by
        calc Ei ≤ ∑ _t ∈ nonLabelPosSet (D i), Real.exp (-(R * Θ)) := by
              refine Finset.sum_le_sum fun t ht ↦ Real.exp_le_exp.mpr ?_
              have hm_t := hfeasWmm _ _ _ ((strictPriority_iff_adj_of_isAcyclicDataset hacyc
                _ _ _).mpr ⟨(mem_nonLabelPosSet.mp ht).symm, i, rfl, rfl, t, rfl⟩)
              rw [attnLogits_smul_sub_label]
              nlinarith [mul_le_mul_of_nonneg_left hm_t hRΘ_pos.le]
          _ = ((nonLabelPosSet (D i)).card : ℝ) * Real.exp (-(R * Θ)) := by simp
          _ ≤ Tmax * Real.exp (-(R * Θ)) :=
              mul_le_mul_of_nonneg_right (card_le_maxSeqLen_real D i _) (Real.exp_pos _).le
      exact (div_le_div_of_nonneg_left hEi_nonneg zero_lt_one (by linarith)).trans
        (by simpa using hEi_le)
    refine (h1.trans (mul_le_mul_of_nonneg_left hgap_i hc_up.le)).trans ?_
    dsimp [C₁]; rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprob_le hc_max_pos.le) hc_up.le
  have hbad_lower : C₂ * Real.exp (-(1 - ε) * (R * Θ)) ≤
      ermRisk E c ℓ D (W_R R) - acycOptRisk E c ℓ D := by
    have hnonneg (i : Fin n) : 0 ≤ ℓ (sampleScore E c (W_R R) (D i)) - ℓ (lblScore E c (D i)) :=
      sub_nonneg.mpr ((strictAnti_of_deriv_neg hℓ_neg).antitone
        (sampleScore_le_dotProduct_label hc (W_R R) (D i)))
    have hm_lower : c_dn * c_min / (2 * Tmax) * Real.exp (-(1 - ε) * (R * Θ)) ≤
        ℓ (sampleScore E c (W_R R) (D m)) - ℓ (lblScore E c (D m)) := by
      have h1 := (hslope _ (hscore_Icc (W_R R) (D m)) _ (hlbl_Icc (D m))
        (sampleScore_le_dotProduct_label hc (W_R R) (D m))).1
      have hgap_m : c_min * ∑ t ∈ nonLabelPosSet (D m), attnProb E (W_R R) (D m) t ≤
          lblScore E c (D m) - sampleScore E c (W_R R) (D m) := by
        rw [dotProduct_label_sub_sampleScore_eq, Finset.mul_sum]
        refine Finset.sum_le_sum fun t ht ↦ ?_; rw [mul_comm c_min]
        exact mul_le_mul_of_nonneg_left (Finset.inf'_le gapFn (Finset.mem_filter.mpr
          ⟨Finset.mem_univ ((D m).label, (D m).tokens t), (mem_nonLabelPosSet.mp ht).symm⟩))
          (attnProb_nonneg E (W_R R) (D m) t)
      set e₀ : ℝ := Real.exp (-(1 - ε) * (R * Θ))
      have he₀_le_T : e₀ ≤ Tmax :=
        (Real.exp_le_one_iff.mpr (by nlinarith [mul_pos h1mε_pos hRΘ_pos])).trans hTmax_one
      have hprob_ge : e₀ / (2 * Tmax) ≤
          ∑ t ∈ nonLabelPosSet (D m), attnProb E (W_R R) (D m) t := by
        rw [hnon_sum_eq]
        have hEm_ge : e₀ ≤ nonLblExpSum E (W_R R) (D m) := by
          refine le_trans (Real.exp_le_exp.mpr ?_)
            (Finset.single_le_sum (fun _ _ ↦ (Real.exp_pos _).le) ht₀_non)
          have hlog_eq : attnLogits E (W_R R) (D m) t₀ -
              dotProduct (E (D m).label) ((W_R R).mulVec (E (D m).lastToken)) =
              -(R * Θ) * dotProduct (E y - E x) (W'.mulVec (E k)) := by
            conv_lhs => rw [hWR_eq]
            rw [attnLogits_smul_sub_label, ht₀_tok, hm_last, hm_lbl]
          rw [hlog_eq]; nlinarith [mul_le_mul_of_nonneg_left hp_le hRΘ_pos.le]
        exact div_two_mul_le_div_add (Real.exp_pos _)
          (Nat.cast_pos.mpr (hD.labelPosSet_nonempty m).card_pos)
          (card_le_maxSeqLen_real D m _) he₀_le_T hEm_ge
      exact ((show c_dn * c_min / (2 * Tmax) * e₀ = c_dn * (c_min * (e₀ / (2 * Tmax))) by
        ring).le.trans (mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_left hprob_ge hc_min_pos.le).trans hgap_m) hc_dn.le)).trans h1
    rw [acycOptRisk_def]
    exact (le_of_eq (by dsimp [C₂]; field_simp [hn_pos.ne', hTmax_pos.ne'])).trans
      (avg_le_ermRisk_sub_avg m hnonneg hm_lower)
  have hexp := exp_rate_lt hC₁_pos hC₂_pos hε_pos hΘ_pos ((le_max_right _ _).trans hR)
  have hcomp_ball : (R * Θ) • Wmm ∈ Metric.closedBall 0 R := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hRΘ_pos]
    dsimp [Θ]; rw [mul_assoc, inv_mul_cancel₀ hWmm_pos.ne', mul_one]
  linarith [hsol.2 _ hcomp_ball]

/-- Directional convergence of `regPathSol E c ℓ D` to
`(‖acycSVMSol E D‖)⁻¹ • acycSVMSol E D` on an acyclic realizable dataset under a strict-argmax
prediction head. -/
theorem tendsto_regPathSol_div_atTop_of_isAcyclicDataset {E : Matrix (Fin K) (Fin d) ℝ}
    {c : Fin K → Fin d → ℝ} {ℓ : ℝ → ℝ} {D : Dataset n K} (hacyc : IsAcyclicDataset D)
    (hD : IsRealizable D) (hc : IsStrictMaxHead E c) (hℓ_c1 : ContDiff ℝ 1 ℓ)
    (hℓ_neg : ∀ u, deriv ℓ u < 0) (hfeas : ∃ W, IsAcycSVMFeasible E D W)
    (hWmm : acycSVMSol E D ≠ 0) :
    Tendsto (fun R : ℝ ↦ R⁻¹ • regPathSol E c ℓ D R) Filter.atTop
      (nhds ((‖acycSVMSol E D‖)⁻¹ • acycSVMSol E D)) :=
  tendsto_regPath_div_atTop_of_isAcyclicDataset hacyc hD hc hℓ_c1 hℓ_neg hfeas hWmm
    (eventually_isRegPathSol_regPathSol E c hℓ_c1.continuous D)
end AcyclicRegPath
end Papers.arxiv_2403_08081
