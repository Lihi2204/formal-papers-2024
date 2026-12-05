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
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Papers.arxiv_2403_08081.ConvexityAndSmoothness
public import Papers.arxiv_2403_08081.CyclicDecomposition
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Sequences

/-!
# Global Convergence of Gradient Descent for Self-Attention under Logarithmic Loss
Global gradient descent analysis for single-layer self-attention next-token prediction under
logarithmic loss (`arXiv:2403.08081v1`, Sec. 1, Sec. 3, and App. B.3–B.5), proved under standard
Lean axioms.
## Main declarations
- `tendsto_cyclicLogErmRisk_smul_atTop`, `isBounded_setOf_cyclicLogErmRisk_le`,
  `tendsto_cyclicLogErmRisk_cocompact`, `existsUnique_mem_cyclicSolSet_logLoss`, `cyclicLogSol`,
  `cyclicLogSol_mem_cyclicSolSet`, `cyclicLogSol_mem_cyclicSubspace`,
  `cyclicLogErmRisk_cyclicLogSol_le`, `eq_cyclicLogSol_of_mem_cyclicSolSet`,
  `cyclicSolSet_logLoss_eq_singleton`, `csInf_logErmRisk_eq_cyclicLogSol`,
  `mem_cyclicSubspace_forall_asympLogErmRisk_le_iff`,
  `existsUnique_mem_cyclicSubspace_isMinOn_asympLogErmRisk`
- `logErmRisk_gdIter_succ_sub_le`, `antitone_logErmRisk_gdIter`,
  `summable_norm_gradient_gdIter_sq`, `tendsto_norm_gradient_gdIter_sq_zero`,
  `tendsto_norm_gradient_gdIter_zero`
- `inner_gradient_logErmRisk_graphSVMSol_lt_zero`,
  `inner_starProjection_svmSubspace_gradient_graphSVMSol_lt_zero`, `gradient_logErmRisk_ne_zero`,
  `tendsto_norm_starProjection_svmSubspace_gdIter_atTop`,
  `tendsto_norm_starProjection_orthogonal_cyclicSubspace_gdIter_atTop`, `tendsto_norm_gdIter_atTop`
- `exists_radius_logErmRisk_smul_graphSVMSol_le`, `logErmRisk_gdIter_le_add_div`,
  `tendsto_logErmRisk_gdIter`, `tendsto_starProjection_cyclicSubspace_gdIter`,
  `starProjection_orthogonal_cyclicSubspace_gdIter_eq_of_graphSVMSol_eq_zero`,
  `tendsto_gdIter_of_graphSVMSol_eq_zero`,
  `tendsto_dir_starProjection_orthogonal_cyclicSubspace_gdIter`, `tendsto_dir_gdIter`,
  `gd_global_convergence`, `gdIter_hard_soft_decomposition`
## Source correspondence
- App. B.4 (`supp/gd_proof.tex`): coercivity and uniqueness of
  `cyclicLogSol`.
- App. B.3 (`supp/gd_proof.tex`): descent lemma, negative correlation with `graphSVMSol`, and
  divergence.
- App. B.5, Sec. 3 & Sec. 1 (`supp/gd_proof.tex`;
  `sec/global_gd.tex`; `sec/intro.tex`): margin
  dominance and global directional plus soft-composition convergence.
## Formalization Notes
- Gradient summability, gradient convergence to zero, and iterate convergence in
  `\label{lemma des}`, and `\label{thm cyclic gd}` require positive step
  size `0 < η ≤ 1 / lipConst E D` on a nonempty dataset `0 < n`.
- Norm divergence in `\label{thm diverge}` and `\label{thm cyclic gd}` requires
  `graphSVMSol E D ≠ 0` (when `graphSVMSol E D = 0`, iterates converge to a finite matrix).
- Uniform threshold existence `R_π > 0` in `\label{lemma smaller loss}` requires a uniform bound
  `‖(cyclicSubspace E D).starProjection W‖ ≤ B`.
-/
@[expose] public section
namespace Papers.arxiv_2403_08081
open Filter Finset Function Matrix Metric Relation Set Topology WithLp
open scoped BigOperators Gradient InnerProductSpace Matrix.Norms.Frobenius NNReal

private lemma continuous_sum_finset {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | insert a u ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (mem_insert_self a u)).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

private lemma exists_strictMono_subseq {P : ℕ → Prop} (h : ∀ N : ℕ, ∃ k ≥ N, P k) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ m, P (φ m) := by
  choose next hge hP using h
  let φ : ℕ → ℕ := fun m ↦ Nat.rec (next 0) (fun _ prev ↦ next (prev + 1)) m
  refine ⟨φ, strictMono_nat_of_lt_succ fun m ↦ Nat.lt_of_succ_le (hge (φ m + 1)), fun m ↦ ?_⟩
  cases m <;> exact hP _

private lemma inner_starProjection_eq {d : ℕ} {K : Submodule ℝ (Matrix (Fin d) (Fin d) ℝ)}
    (u : Matrix (Fin d) (Fin d) ℝ) {v : Matrix (Fin d) (Fin d) ℝ} (hv : v ∈ K) :
    ⟪(K.starProjection u : Matrix (Fin d) (Fin d) ℝ), v⟫_ℝ = ⟪u, v⟫_ℝ := by
  have h := (Submodule.mem_orthogonal _ _).mp (Submodule.sub_starProjection_mem_orthogonal u) v hv
  rw [real_inner_comm, inner_sub_left, sub_eq_zero] at h; exact h.symm

/-! ### 1. Coercivity, uniqueness, and finiteness of `cyclicLogSol` -/
section CyclicMinimizer
variable {n K d : ℕ} {E : Matrix (Fin K) (Fin d) ℝ} {c : Fin K → Fin d → ℝ} {D : Dataset n K}

private lemma exists_cyclicSample_pos_logit_diff {W : Matrix (Fin d) (Fin d) ℝ}
    (hW : W ∈ cyclicSubspace E D) (hne : W ≠ 0) :
    ∃ i ∈ cyclicSampleSet D, ∃ t₁ ∈ sccPosSet D i,
      0 < dotProduct (E ((D i).tokens t₁) - E (D i).label) (W.mulVec (E (D i).lastToken)) := by
  by_contra hall; push Not at hall
  have horth : W ∈ (cyclicSubspace E D)ᗮ := by
    rw [mem_orthogonal_cyclicSubspace_iff]; intro k y x hscc
    let C : (tpg D k).SCC := (tpg D k).toSCC y
    have hedge {u v : C.carrier} (huv : ((tpg D k).induce C.carrier).Adj u v) :
        0 ≤ ⟪tokenPairMat E u.1 v.1 k, W⟫_ℝ := by
      obtain ⟨huv_ne, i, hlast, hlbl, t₁, ht₁_tok⟩ := Digraph.induce_adj.mp huv
      have ht₁_scc : t₁ ∈ sccPosSet D i := by
        rw [mem_sccPosSet, hlast, ht₁_tok, hlbl]; exact v.2.trans u.2.symm
      have ht₁_nl : t₁ ∉ labelPosSet (D i) := by
        rw [mem_labelPosSet, ht₁_tok, hlbl]; exact huv_ne.symm
      have hle := hall i (mem_cyclicSampleSet.mpr ⟨t₁, Finset.mem_sdiff.mpr ⟨ht₁_scc, ht₁_nl⟩⟩)
        t₁ ht₁_scc
      rw [ht₁_tok, hlbl, hlast, sub_dotProduct] at hle
      rw [inner_tokenPairMat_left, sub_dotProduct]; linarith
    have hwalk {a b : C.carrier} (hpath : ReflTransGen ((tpg D k).induce C.carrier).Adj a b) :
        0 ≤ ⟪tokenPairMat E a.1 b.1 k, W⟫_ℝ := by
      induction hpath with
      | refl => simp
      | @tail u v _ huv ih =>
        rw [← tokenPairMat_add_tokenPairMat E a.1 u.1 v.1 k, inner_add_left]; linarith [hedge huv]
    have h1 := hwalk (Digraph.isStronglyConnected_induce_scc C ⟨y, rfl⟩ ⟨x, hscc.2.symm⟩)
    have h2 := hwalk (Digraph.isStronglyConnected_induce_scc C ⟨x, hscc.2.symm⟩ ⟨y, rfl⟩)
    rw [tokenPairMat_swap E y x k, inner_neg_left] at h2; rw [← inner_tokenPairMat_left]; linarith
  exact hne (inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ _).mp horth W hW))

private lemma logLoss_cyclicSampleScore_nonneg (hc : IsAlignedHead E c) (hD : IsRealizable D)
    (W : Matrix (Fin d) (Fin d) ℝ) (i : Fin n) : 0 ≤ logLoss (cyclicSampleScore E c D W i) := by
  rw [logLoss_def, neg_nonneg]
  exact Real.log_nonpos (cyclicSampleScore_pos hc hD W i).le (cyclicSampleScore_le_one hc hD W i)

private lemma continuous_cyclicLogErmRisk (hc : IsAlignedHead E c) (hD : IsRealizable D) :
    Continuous (cyclicLogErmRisk E c D) := by
  refine continuous_const.mul (continuous_sum_finset _ _ fun i _ ↦ ?_)
  refine continuous_iff_continuousAt.mpr fun W ↦ ContinuousAt.neg ?_
  exact ContinuousAt.comp (g := Real.log) (f := fun W' ↦ cyclicSampleScore E c D W' i)
    (Real.continuousAt_log (cyclicSampleScore_pos hc hD W i).ne')
    (continuous_cyclicSampleScore E c D i).continuousAt

/-- Along any nonzero ray in `cyclicSubspace E D`, `cyclicLogErmRisk E c D (R • W)` diverges to
`+∞` as `R → +∞`. -/
theorem tendsto_cyclicLogErmRisk_smul_atTop (hc : IsAlignedHead E c) (hD : IsRealizable D)
    {W : Matrix (Fin d) (Fin d) ℝ} (hW : W ∈ cyclicSubspace E D) (hne : W ≠ 0) :
    Tendsto (fun R : ℝ ↦ cyclicLogErmRisk E c D (R • W)) atTop atTop := by
  obtain ⟨i₀, hi₀, t₁, ht₁, hδ⟩ := exists_cyclicSample_pos_logit_diff hW hne
  set δ := dotProduct (E ((D i₀).tokens t₁) - E (D i₀).label) (W.mulVec (E (D i₀).lastToken))
  set C₀ := Real.log ((labelPosSet (D i₀)).card : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr i₀.pos)
  have hlin : Tendsto (fun R : ℝ ↦ (n : ℝ)⁻¹ * (R * δ - C₀)) atTop atTop :=
    ((tendsto_id.atTop_mul_const hδ).atTop_add (tendsto_const_nhds (x := -C₀))).const_mul_atTop
      hn_pos
  refine tendsto_atTop_mono (fun R ↦ ?_) hlin
  have hsingle := Finset.single_le_sum
    (fun i _ ↦ logLoss_cyclicSampleScore_nonneg hc hD (R • W) i) hi₀
  have hlse : attnLogits E (R • W) (D i₀) t₁ ≤
      (sccPosSet D i₀).logSumExp (attnLogits E (R • W) (D i₀)) := by
    rw [Finset.logSumExp_def, ← Real.log_exp (attnLogits E (R • W) (D i₀) t₁)]
    exact Real.log_le_log (Real.exp_pos _)
      (Finset.single_le_sum (fun _ _ ↦ (Real.exp_pos _).le) ht₁)
  have hdiff : attnLogits E (R • W) (D i₀) t₁ -
      dotProduct (E (D i₀).label) ((R • W).mulVec (E (D i₀).lastToken)) = R * δ := by
    simp [δ, attnLogits_def, Matrix.smul_mulVec, dotProduct_smul, sub_dotProduct, mul_sub]
  have hterm : R * δ - C₀ ≤ logLoss (cyclicSampleScore E c D (R • W) i₀) := by
    rw [hc.logLoss_cyclicSampleScore_eq_logSumExp hD (R • W) i₀]; linarith
  exact mul_le_mul_of_nonneg_left (hterm.trans hsingle) hn_pos.le

/-- Sublevel sets of `cyclicLogErmRisk E c D` restricted to `cyclicSubspace E D` are bounded. -/
theorem isBounded_setOf_cyclicLogErmRisk_le (hc : IsAlignedHead E c) (hD : IsRealizable D)
    (M : ℝ) : Bornology.IsBounded
      {W : Matrix (Fin d) (Fin d) ℝ | W ∈ cyclicSubspace E D ∧ cyclicLogErmRisk E c D W ≤ M} := by
  rw [Metric.isBounded_iff_subset_closedBall 0]; by_contra hnot
  have hex (k : ℕ) : ∃ W : Matrix (Fin d) (Fin d) ℝ,
      W ∈ cyclicSubspace E D ∧ cyclicLogErmRisk E c D W ≤ M ∧ (k : ℝ) + 1 < ‖W‖ := by
    by_contra hk; push Not at hk
    exact hnot ⟨(k : ℝ) + 1, fun W hW ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hk W hW.1 hW.2⟩
  choose W hW_mem hW_le hW_norm using hex
  let u (k : ℕ) : Matrix (Fin d) (Fin d) ℝ := ‖W k‖⁻¹ • W k
  have hu_mem (k : ℕ) : u k ∈ (cyclicSubspace E D : Set _) ∩ Metric.sphere 0 1 := by
    have hpos : 0 < ‖W k‖ := (by positivity : (0 : ℝ) < (k : ℝ) + 1).trans (hW_norm k)
    refine ⟨Submodule.smul_mem _ _ (hW_mem k), ?_⟩
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
      inv_mul_cancel₀ hpos.ne']
  obtain ⟨uStar, ⟨huStar_cyc, huStar_sph⟩, φ, hφ_mono, hφ_lim⟩ :=
    ((isCompact_sphere (0 : Matrix (Fin d) (Fin d) ℝ) 1).inter_left
      (cyclicSubspace E D).isClosed_of_finiteDimensional).isSeqCompact hu_mem
  have huStar_ne : uStar ≠ 0 := fun h0 ↦ by simp [h0] at huStar_sph
  set M' := max (cyclicLogErmRisk E c D 0) M
  have hray_bdd {R : ℝ} (hR : 0 ≤ R) : cyclicLogErmRisk E c D (R • uStar) ≤ M' := by
    obtain ⟨N, hN⟩ := exists_nat_gt R
    have hev : ∀ m ≥ N, cyclicLogErmRisk E c D (R • u (φ m)) ≤ M' := fun m hm ↦ by
      have hWm_gt : R < ‖W (φ m)‖ := (hN.trans_le (by
        exact_mod_cast (hm.trans (hφ_mono.id_le m)).trans (Nat.le_succ _))).trans (hW_norm (φ m))
      have hWm_pos : 0 < ‖W (φ m)‖ := hR.trans_lt hWm_gt
      set t := R / ‖W (φ m)‖
      have ht0 : 0 ≤ t := div_nonneg hR hWm_pos.le
      have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ((div_le_one hWm_pos).mpr hWm_gt.le)
      have hcvx := (convexOn_cyclicLogErmRisk hc hD).2 trivial trivial ht1 ht0
        (sub_add_cancel 1 t) (x := 0) (y := W (φ m))
      rw [smul_zero, zero_add, show t • W (φ m) = R • u (φ m) by
        dsimp only [t, u]; rw [smul_smul, div_eq_mul_inv]] at hcvx
      simp only [smul_eq_mul] at hcvx
      have h0M : cyclicLogErmRisk E c D 0 ≤ M' := le_max_left _ _
      have hWM : cyclicLogErmRisk E c D (W (φ m)) ≤ M' := (hW_le (φ m)).trans (le_max_right _ _)
      nlinarith
    have hcont := (continuous_cyclicLogErmRisk hc hD).comp (continuous_const_smul R)
    exact le_of_tendsto (hcont.continuousAt.tendsto.comp hφ_lim) (eventually_atTop.mpr ⟨N, hev⟩)
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp
    ((tendsto_cyclicLogErmRisk_smul_atTop hc hD huStar_cyc huStar_ne).eventually_gt_atTop M')
  exact (hR₀ (max R₀ 0) (le_max_left _ _)).not_ge (hray_bdd (le_max_right _ _))

/-- Coercivity of `cyclicLogErmRisk E c D` on `cyclicSubspace E D` with respect to `cocompact`. -/
theorem tendsto_cyclicLogErmRisk_cocompact (hc : IsAlignedHead E c) (hD : IsRealizable D) :
    Tendsto (fun W : cyclicSubspace E D ↦ cyclicLogErmRisk E c D W)
      (cocompact (cyclicSubspace E D)) atTop := by
  rw [Filter.tendsto_atTop]; intro M
  obtain ⟨B, hB⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp
    (isBounded_setOf_cyclicLogErmRisk_le hc hD M)
  refine Filter.mem_of_superset
    (isCompact_closedBall (0 : cyclicSubspace E D) B).compl_mem_cocompact
    fun W hW ↦ le_of_not_gt fun hlt ↦ hW ?_
  have hmem := hB ⟨W.2, hlt.le⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hmem ⊢; exact hmem

/-- Under aligned heads and realizable datasets, `cyclicSolSet E c logLoss D` has a unique
minimizer. -/
theorem existsUnique_mem_cyclicSolSet_logLoss (hc : IsAlignedHead E c) (hD : IsRealizable D) :
    ∃! W : Matrix (Fin d) (Fin d) ℝ, W ∈ cyclicSolSet E c logLoss D := by
  set M₀ := cyclicLogErmRisk E c D 0
  obtain ⟨B, hB⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp
    (isBounded_setOf_cyclicLogErmRisk_le hc hD M₀)
  set S := (cyclicSubspace E D : Set (Matrix (Fin d) (Fin d) ℝ)) ∩ Metric.closedBall 0 B
  have h0S : (0 : Matrix (Fin d) (Fin d) ℝ) ∈ S :=
    ⟨Submodule.zero_mem _, hB ⟨Submodule.zero_mem _, le_rfl⟩⟩
  obtain ⟨W₀, hW₀S, hminS⟩ := ((isCompact_closedBall (0 : Matrix (Fin d) (Fin d) ℝ) B).inter_left
    (cyclicSubspace E D).isClosed_of_finiteDimensional).exists_isMinOn ⟨0, h0S⟩
    (continuous_cyclicLogErmRisk hc hD).continuousOn
  have hsol : W₀ ∈ cyclicSolSet E c logLoss D := ⟨hW₀S.1, fun W' hW' ↦ by
    by_cases hle : cyclicLogErmRisk E c D W' ≤ M₀
    exacts [hminS ⟨hW', hB ⟨hW', hle⟩⟩, (hminS h0S).trans (le_of_not_ge hle)]⟩
  exact ⟨W₀, hsol, fun W' hW' ↦ subsingleton_cyclicSolSet_logLoss hc hD hW' hsol⟩

variable (E c D) in
/-- Canonical finite soft-composition minimizer of `cyclicLogErmRisk E c D` over
`cyclicSubspace E D`, returning `0` when no unique minimizer exists. -/
noncomputable def cyclicLogSol : Matrix (Fin d) (Fin d) ℝ := by
  classical exact if h : ∃! W, W ∈ cyclicSolSet E c logLoss D then h.choose else 0

/-- Under aligned heads and realizability, `cyclicLogSol E c D` lies in `cyclicSolSet`. -/
theorem cyclicLogSol_mem_cyclicSolSet (hc : IsAlignedHead E c) (hD : IsRealizable D) :
    cyclicLogSol E c D ∈ cyclicSolSet E c logLoss D := by
  classical have h := existsUnique_mem_cyclicSolSet_logLoss hc hD
  simp only [cyclicLogSol]; split_ifs; exact h.choose_spec.1

variable (E c D) in
/-- `cyclicLogSol E c D` always lies in `cyclicSubspace E D`. -/
theorem cyclicLogSol_mem_cyclicSubspace : cyclicLogSol E c D ∈ cyclicSubspace E D := by
  classical simp only [cyclicLogSol]; split_ifs with h
  exacts [h.choose_spec.1.1, Submodule.zero_mem _]

/-- Global optimality of `cyclicLogSol E c D` for `cyclicLogErmRisk E c D` across all matrices. -/
theorem cyclicLogErmRisk_cyclicLogSol_le (hc : IsAlignedHead E c) (hD : IsRealizable D)
    (W : Matrix (Fin d) (Fin d) ℝ) :
    cyclicLogErmRisk E c D (cyclicLogSol E c D) ≤ cyclicLogErmRisk E c D W := by
  change cyclicErmRisk E c logLoss D (cyclicLogSol E c D) ≤ cyclicErmRisk E c logLoss D W
  rw [cyclicErmRisk_eq_starProjection E c logLoss D W]
  exact (cyclicLogSol_mem_cyclicSolSet hc hD).2 _ (Submodule.starProjection_apply_mem _ W)

/-- Any element of `cyclicSolSet E c logLoss D` equals `cyclicLogSol E c D`. -/
theorem eq_cyclicLogSol_of_mem_cyclicSolSet (hc : IsAlignedHead E c) (hD : IsRealizable D)
    {W : Matrix (Fin d) (Fin d) ℝ} (hW : W ∈ cyclicSolSet E c logLoss D) :
    W = cyclicLogSol E c D :=
  subsingleton_cyclicSolSet_logLoss hc hD hW (cyclicLogSol_mem_cyclicSolSet hc hD)

/-- Under aligned heads and realizability, `cyclicSolSet E c logLoss D` equals
`{cyclicLogSol E c D}`. -/
theorem cyclicSolSet_logLoss_eq_singleton (hc : IsAlignedHead E c) (hD : IsRealizable D) :
    cyclicSolSet E c logLoss D = {cyclicLogSol E c D} :=
  Set.ext fun _ ↦ ⟨eq_cyclicLogSol_of_mem_cyclicSolSet hc hD,
    fun h ↦ h ▸ cyclicLogSol_mem_cyclicSolSet hc hD⟩

/-- The global infimum of `logErmRisk E c D` equals `cyclicLogErmRisk` at `cyclicLogSol E c D`. -/
theorem csInf_logErmRisk_eq_cyclicLogSol (hc : IsAlignedHead E c) (hD : IsRealizable D) :
    sInf (Set.range (logErmRisk E c D)) = cyclicLogErmRisk E c D (cyclicLogSol E c D) := by
  rw [csInf_logErmRisk_eq hc hD]
  refine le_antisymm (csInf_le ⟨0, by rintro _ ⟨W, rfl⟩; exact cyclicLogErmRisk_nonneg hc hD W⟩
    ⟨cyclicLogSol E c D, rfl⟩) (le_csInf ⟨cyclicLogErmRisk E c D 0, 0, rfl⟩ ?_)
  rintro _ ⟨W, rfl⟩; exact cyclicLogErmRisk_cyclicLogSol_le hc hD W

/-- `cyclicLogSol E c D` uniquely minimizes `asympErmRisk E c logLoss D` over `cyclicSubspace`. -/
theorem mem_cyclicSubspace_forall_asympLogErmRisk_le_iff (hc : IsAlignedHead E c)
    (hD : IsRealizable D) {W : Matrix (Fin d) (Fin d) ℝ} :
    (W ∈ cyclicSubspace E D ∧
      ∀ W' ∈ cyclicSubspace E D, asympErmRisk E c logLoss D W ≤ asympErmRisk E c logLoss D W') ↔
      W = cyclicLogSol E c D := by
  simp_rw [asympLogErmRisk_eq_cyclicLogErmRisk hc hD]
  change W ∈ cyclicSolSet E c logLoss D ↔ W = cyclicLogSol E c D
  rw [cyclicSolSet_logLoss_eq_singleton hc hD, Set.mem_singleton_iff]

/-- Existence and uniqueness of the minimizer of `asympErmRisk E c logLoss D` on
`cyclicSubspace E D`. -/
theorem existsUnique_mem_cyclicSubspace_isMinOn_asympLogErmRisk (hc : IsAlignedHead E c)
    (hD : IsRealizable D) :
    ∃! W : Matrix (Fin d) (Fin d) ℝ, W ∈ cyclicSubspace E D ∧
      ∀ W' ∈ cyclicSubspace E D, asympErmRisk E c logLoss D W ≤ asympErmRisk E c logLoss D W' := by
  simp_rw [mem_cyclicSubspace_forall_asympLogErmRisk_le_iff hc hD]
  exact ⟨cyclicLogSol E c D, rfl, fun _ h ↦ h⟩
end CyclicMinimizer

/-! ### 2. Descent lemma and gradient convergence -/
section DescentLemma
variable {n K d : ℕ} {E : Matrix (Fin K) (Fin d) ℝ} {c : Fin K → Fin d → ℝ} {D : Dataset n K}

private lemma logErmRisk_nonneg (hc : IsAlignedHead E c) (hD : IsRealizable D)
    (W : Matrix (Fin d) (Fin d) ℝ) : 0 ≤ logErmRisk E c D W :=
  (cyclicLogErmRisk_nonneg hc hD W).trans (logErmRisk_ge_cyclicLogErmRisk hc hD W)

private lemma sum_range_sub_left (g : ℕ → ℝ) (N : ℕ) :
    ∑ k ∈ Finset.range N, (g k - g (k + 1)) = g 0 - g N := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ih]; ring

/-- Sufficient decrease inequality for gradient descent on `logErmRisk E c D` with step size
`0 < η ≤ 1 / lipConst E D`. -/
theorem logErmRisk_gdIter_succ_sub_le (hc : IsAlignedHead E c) (hD : IsRealizable D) (hn : 0 < n)
    {η : ℝ} (hη_pos : 0 < η) (hη_le : η ≤ 1 / lipConst E D) (W₀ : Matrix (Fin d) (Fin d) ℝ)
    (τ : ℕ) :
    logErmRisk E c D (gdIter E c logLoss D W₀ η (τ + 1)) -
        logErmRisk E c D (gdIter E c logLoss D W₀ η τ) ≤
      -(η / 2) * ‖gradient (logErmRisk E c D) (gdIter E c logLoss D W₀ η τ)‖ ^ 2 := by
  set Wτ := gdIter E c logLoss D W₀ η τ; set Gτ := gradient (logErmRisk E c D) Wτ
  have hLpos : 0 < lipConst E D := lipConst_pos hc hn
  have hηL : lipConst E D * η ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_left hη_le hLpos.le
    rwa [mul_one_div_cancel hLpos.ne'] at hmul
  have hquad := (hasLipschitzGrad_logErmRisk hc hD).apply_le_add_inner_add_div_norm_sq
    Wτ (gdIter E c logLoss D W₀ η (τ + 1))
  have hdiff : gdIter E c logLoss D W₀ η (τ + 1) - Wτ = -(η • Gτ) := by
    change (Wτ - η • Gτ) - Wτ = -(η • Gτ); abel
  rw [hdiff, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq, norm_neg, norm_smul,
    Real.norm_of_nonneg hη_pos.le, mul_pow] at hquad
  nlinarith [sq_nonneg ‖Gτ‖, mul_le_mul_of_nonneg_right hηL (mul_nonneg hη_pos.le (sq_nonneg ‖Gτ‖))]

/-- Empirical log-loss risk decreases monotonically along gradient descent iterates. -/
theorem antitone_logErmRisk_gdIter (hc : IsAlignedHead E c) (hD : IsRealizable D) (hn : 0 < n)
    {η : ℝ} (hη_pos : 0 < η) (hη_le : η ≤ 1 / lipConst E D) (W₀ : Matrix (Fin d) (Fin d) ℝ) :
    Antitone (fun τ : ℕ ↦ logErmRisk E c D (gdIter E c logLoss D W₀ η τ)) :=
  antitone_nat_of_succ_le fun τ ↦ by
    linarith [logErmRisk_gdIter_succ_sub_le hc hD hn hη_pos hη_le W₀ τ,
      mul_nonneg (by positivity : 0 ≤ η / 2)
        (sq_nonneg ‖gradient (logErmRisk E c D) (gdIter E c logLoss D W₀ η τ)‖)]

/-- Summability of squared gradient norms along gradient descent iterates on `logErmRisk E c D`. -/
theorem summable_norm_gradient_gdIter_sq (hc : IsAlignedHead E c) (hD : IsRealizable D)
    (hn : 0 < n) {η : ℝ} (hη_pos : 0 < η) (hη_le : η ≤ 1 / lipConst E D)
    (W₀ : Matrix (Fin d) (Fin d) ℝ) :
    Summable (fun τ : ℕ ↦ ‖gradient (logErmRisk E c D) (gdIter E c logLoss D W₀ η τ)‖ ^ 2) := by
  refine summable_of_sum_range_le (fun _ ↦ sq_nonneg _)
    (c := 2 / η * logErmRisk E c D W₀) fun N ↦ ?_
  have hsum : (η / 2) * ∑ τ ∈ Finset.range N,
      ‖gradient (logErmRisk E c D) (gdIter E c logLoss D W₀ η τ)‖ ^ 2 ≤
      logErmRisk E c D W₀ := by
    rw [Finset.mul_sum]
    have htele : ∑ τ ∈ Finset.range N,
        (η / 2) * ‖gradient (logErmRisk E c D) (gdIter E c logLoss D W₀ η τ)‖ ^ 2 ≤
        ∑ τ ∈ Finset.range N, (logErmRisk E c D (gdIter E c logLoss D W₀ η τ) -
          logErmRisk E c D (gdIter E c logLoss D W₀ η (τ + 1))) :=
      Finset.sum_le_sum fun τ _ ↦ by
        linarith [logErmRisk_gdIter_succ_sub_le hc hD hn hη_pos hη_le W₀ τ]
    rw [sum_range_sub_left (fun τ ↦ logErmRisk E c D (gdIter E c logLoss D W₀ η τ)) N,
      gdIter_zero] at htele
    linarith [logErmRisk_nonneg hc hD (gdIter E c logLoss D W₀ η N)]
  have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 2 / η)
  have hcancel : 2 / η * (η / 2) = 1 := by field_simp [hη_pos.ne']
  rwa [← mul_assoc, hcancel, one_mul] at hmul

/-- Squared gradient norms along gradient descent iterates converge to zero. -/
theorem tendsto_norm_gradient_gdIter_sq_zero (hc : IsAlignedHead E c) (hD : IsRealizable D)
    (hn : 0 < n) {η : ℝ} (hη_pos : 0 < η) (hη_le : η ≤ 1 / lipConst E D)
    (W₀ : Matrix (Fin d) (Fin d) ℝ) :
    Tendsto (fun τ : ℕ ↦ ‖gradient (logErmRisk E c D) (gdIter E c logLoss D W₀ η τ)‖ ^ 2)
      atTop (nhds 0) :=
  (summable_norm_gradient_gdIter_sq hc hD hn hη_pos hη_le W₀).tendsto_atTop_zero

/-- Gradient norms along gradient descent iterates converge to zero. -/
theorem tendsto_norm_gradient_gdIter_zero (hc : IsAlignedHead E c) (hD : IsRealizable D)
    (hn : 0 < n) {η : ℝ} (hη_pos : 0 < η) (hη_le : η ≤ 1 / lipConst E D)
    (W₀ : Matrix (Fin d) (Fin d) ℝ) :
    Tendsto (fun τ : ℕ ↦ ‖gradient (logErmRisk E c D) (gdIter E c logLoss D W₀ η τ)‖)
      atTop (nhds 0) := by
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp
    (tendsto_norm_gradient_gdIter_sq_zero hc hD hn hη_pos hη_le W₀)
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun τ ↦ Real.sqrt_sq (norm_nonneg _)
end DescentLemma

/-! ### 3. Negative correlation & iterate divergence -/
section Divergence
variable {n K d : ℕ} {E : Matrix (Fin K) (Fin d) ℝ} {c : Fin K → Fin d → ℝ} {D : Dataset n K}

/-- When `graphSVMSol E D ≠ 0`, the empirical log-loss gradient at any finite weight matrix `W`
has strictly negative Frobenius inner product with `graphSVMSol E D`. -/
theorem inner_gradient_logErmRisk_graphSVMSol_lt_zero (hc : IsAlignedHead E c) (hD : IsRealizable D)
    (hn : 0 < n) (hWmm : graphSVMSol E D ≠ 0) (W : Matrix (Fin d) (Fin d) ℝ) :
    ⟪gradient (logErmRisk E c D) W, graphSVMSol E D⟫_ℝ < 0 := by
  set Wmm := graphSVMSol E D
  have hfeas := isGraphSVMFeasible_graphSVMSol (hc.exists_isGraphSVMFeasible D)
  have hex_sp : ∃ k a b : Fin K, StrictPriority D k a b := by
    by_contra hno
    exact hWmm ((graphSVMSol_eq_zero_iff (hc.exists_isGraphSVMFeasible D)).mpr
      fun k a b h ↦ hno ⟨k, a, b, h⟩)
  obtain ⟨i₀, t₀, ht₀_strict⟩ := exists_strictPosSet_nonempty_iff.mpr hex_sp
  have hsp₀ := mem_strictPosSet_iff_strictPriority.mp ht₀_strict
  have hsp_neg {i : Fin n} {t : Fin (D i).len}
      (h : StrictPriority D (D i).lastToken (D i).label ((D i).tokens t)) :
      attnProb E W (D i) t *
        dotProduct (E ((D i).tokens t) - E (D i).label) (Wmm.mulVec (E (D i).lastToken)) < 0 := by
    have h1 := hfeas.2 _ _ _ h; rw [sub_dotProduct] at h1
    have hle : dotProduct (E ((D i).tokens t) - E (D i).label)
        (Wmm.mulVec (E (D i).lastToken)) ≤ -1 := by rw [sub_dotProduct]; linarith
    nlinarith [attnProb_pos E W (D i) t]
  have hterm_nonpos (i : Fin n) (t : Fin (D i).len) (ht : t ∈ nonLabelPosSet (D i)) :
      attnProb E W (D i) t *
        dotProduct (E ((D i).tokens t) - E (D i).label) (Wmm.mulVec (E (D i).lastToken)) ≤ 0 := by
    rcases sameSCC_or_strictPriority_of_adj
        ⟨(mem_nonLabelPosSet.mp ht).symm, i, rfl, rfl, t, rfl⟩ with hscc | hsp
    exacts [by rw [hfeas.1 _ _ _ hscc.symm, mul_zero], (hsp_neg hsp).le]
  have hi₀_neg : ∑ t ∈ nonLabelPosSet (D i₀), attnProb E W (D i₀) t *
      dotProduct (E ((D i₀).tokens t) - E (D i₀).label) (Wmm.mulVec (E (D i₀).lastToken)) < 0 :=
    (Finset.sum_lt_sum (g := fun _ ↦ (0 : ℝ)) (fun t ht ↦ hterm_nonpos i₀ t ht)
      ⟨t₀, mem_nonLabelPosSet.mpr hsp₀.1.1.symm, hsp_neg hsp₀⟩).trans_eq (by simp)
  have hsum_neg : ∑ i : Fin n, ∑ t ∈ nonLabelPosSet (D i), attnProb E W (D i) t *
      dotProduct (E ((D i).tokens t) - E (D i).label) (Wmm.mulVec (E (D i).lastToken)) < 0 :=
    (Finset.sum_lt_sum (g := fun _ ↦ (0 : ℝ))
      (fun i _ ↦ Finset.sum_nonpos fun t ht ↦ hterm_nonpos i t ht)
      ⟨i₀, Finset.mem_univ i₀, hi₀_neg⟩).trans_eq (by simp)
  rw [gradient_logErmRisk hc hD W, real_inner_smul_left]
  simp only [← nonLabelPosSet_def, sum_inner, real_inner_smul_left, inner_tokenPairMat_left]
  exact mul_neg_of_pos_of_neg (inv_pos.mpr (Nat.cast_pos.mpr hn)) hsum_neg

/-- Projecting `gradient (logErmRisk E c D) W` onto `svmSubspace E D` preserves its strictly
negative inner product with `graphSVMSol E D`. -/
theorem inner_starProjection_svmSubspace_gradient_graphSVMSol_lt_zero (hc : IsAlignedHead E c)
    (hD : IsRealizable D) (hn : 0 < n) (hWmm : graphSVMSol E D ≠ 0)
    (W : Matrix (Fin d) (Fin d) ℝ) :
    ⟪(svmSubspace E D).starProjection (gradient (logErmRisk E c D) W), graphSVMSol E D⟫_ℝ < 0 := by
  rw [inner_starProjection_eq _ (graphSVMSol_mem_svmSubspace E D)]
  exact inner_gradient_logErmRisk_graphSVMSol_lt_zero hc hD hn hWmm W

/-- When `graphSVMSol E D ≠ 0`, `logErmRisk E c D` admits no finite stationary point. -/
theorem gradient_logErmRisk_ne_zero (hc : IsAlignedHead E c) (hD : IsRealizable D) (hn : 0 < n)
    (hWmm : graphSVMSol E D ≠ 0) (W : Matrix (Fin d) (Fin d) ℝ) :
    gradient (logErmRisk E c D) W ≠ 0 := fun h0 ↦ by
  have hlt := inner_gradient_logErmRisk_graphSVMSol_lt_zero hc hD hn hWmm W; simp [h0] at hlt

private lemma starProjection_orthogonal_activeSubspace_gdIter (hc : IsAlignedHead E c)
    (W₀ : Matrix (Fin d) (Fin d) ℝ) (η : ℝ) (τ : ℕ) :
    (activeSubspace E D)ᗮ.starProjection (gdIter E c logLoss D W₀ η τ) =
      (activeSubspace E D)ᗮ.starProjection W₀ := by
  induction τ with
  | zero => rfl
  | succ τ ih =>
    rw [gdIter_succ, map_sub, map_smul,
      starProjection_orthogonal_activeSubspace_gradient_logErmRisk hc, smul_zero, sub_zero, ih]

private lemma starProjection_svmSubspace_eq_sub (E : Matrix (Fin K) (Fin d) ℝ) (D : Dataset n K)
    (W : Matrix (Fin d) (Fin d) ℝ) :
    ((svmSubspace E D).starProjection W : Matrix (Fin d) (Fin d) ℝ) =
      (cyclicSubspace E D)ᗮ.starProjection W - (activeSubspace E D)ᗮ.starProjection W := by
  set P := ((cyclicSubspace E D)ᗮ.starProjection W : Matrix (Fin d) (Fin d) ℝ) -
    (activeSubspace E D)ᗮ.starProjection W
  have hP_alt : P =
      (activeSubspace E D).starProjection W - (cyclicSubspace E D).starProjection W := by
    dsimp only [P]
    rw [Submodule.starProjection_orthogonal_val, Submodule.starProjection_orthogonal_val]; abel
  have hP_mem : P ∈ svmSubspace E D := Submodule.mem_inf.mpr ⟨hP_alt ▸ (activeSubspace E D).sub_mem
    (Submodule.starProjection_apply_mem _ W)
    (cyclicSubspace_le_activeSubspace E D (Submodule.starProjection_apply_mem _ W)),
    (cyclicSubspace E D)ᗮ.sub_mem (Submodule.starProjection_apply_mem _ W)
      (Submodule.orthogonal_le (cyclicSubspace_le_activeSubspace E D)
        (Submodule.starProjection_apply_mem _ W))⟩
  have hWP_orth : W - P ∈ (svmSubspace E D)ᗮ := by
    rw [Submodule.mem_orthogonal]; intro z hz; obtain ⟨hz_act, hz_orth⟩ := Submodule.mem_inf.mp hz
    rw [show W - P = (activeSubspace E D)ᗮ.starProjection W + (cyclicSubspace E D).starProjection W
      by dsimp only [P]; rw [Submodule.starProjection_orthogonal_val]; abel, inner_add_right]
    have h1 := (Submodule.mem_orthogonal _ _).mp
      (Submodule.starProjection_apply_mem (activeSubspace E D)ᗮ W) z hz_act
    have h2 := (Submodule.mem_orthogonal _ _).mp hz_orth
      ((cyclicSubspace E D).starProjection W) (Submodule.starProjection_apply_mem _ W)
    rw [real_inner_comm] at h2; rw [h1, h2, add_zero]
  have h0 : ((svmSubspace E D).starProjection W : Matrix (Fin d) (Fin d) ℝ) - P ∈
      svmSubspace E D ⊓ (svmSubspace E D)ᗮ :=
    ⟨(svmSubspace E D).sub_mem (Submodule.starProjection_apply_mem _ W) hP_mem, by
      rw [show ((svmSubspace E D).starProjection W : Matrix (Fin d) (Fin d) ℝ) - P =
        (W - P) - (W - (svmSubspace E D).starProjection W) by abel]
      exact (svmSubspace E D)ᗮ.sub_mem hWP_orth (Submodule.sub_starProjection_mem_orthogonal W)⟩
  rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at h0; exact sub_eq_zero.mp h0

/-- When `graphSVMSol E D ≠ 0`, the norm of the `svmSubspace E D` projection of gradient descent
iterates diverges to `+∞`. -/
theorem tendsto_norm_starProjection_svmSubspace_gdIter_atTop (hc : IsAlignedHead E c)
    (hD : IsRealizable D) (hn : 0 < n) (hWmm : graphSVMSol E D ≠ 0) {η : ℝ} (hη_pos : 0 < η)
    (hη_le : η ≤ 1 / lipConst E D) (W₀ : Matrix (Fin d) (Fin d) ℝ) :
    Tendsto (fun τ : ℕ ↦ ‖(svmSubspace E D).starProjection (gdIter E c logLoss D W₀ η τ)‖)
      atTop atTop := by
  by_contra hnot; rw [Filter.tendsto_atTop] at hnot; push Not at hnot; obtain ⟨R, hfreq⟩ := hnot
  obtain ⟨φ, hφ_mono, hφ_lt⟩ := exists_strictMono_subseq (Filter.frequently_atTop.mp hfreq)
  obtain ⟨B_cyc, hB_cyc⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp
    (isBounded_setOf_cyclicLogErmRisk_le hc hD (logErmRisk E c D W₀))
  set B_tot := B_cyc + max R 0 + ‖(activeSubspace E D)ᗮ.starProjection W₀‖
  have hmem_ball (k : ℕ) :
      gdIter E c logLoss D W₀ η (φ k) ∈ Metric.closedBall (0 : Matrix (Fin d) (Fin d) ℝ) B_tot := by
    set Wk := gdIter E c logLoss D W₀ η (φ k)
    have hcyc_risk := (logErmRisk_ge_cyclicLogErmRisk_starProjection hc hD Wk).trans
      (antitone_logErmRisk_gdIter hc hD hn hη_pos hη_le W₀ (Nat.zero_le _))
    have hcyc_mem := hB_cyc ⟨Submodule.starProjection_apply_mem _ Wk, hcyc_risk⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hcyc_mem ⊢
    have hsvm_norm : ‖((svmSubspace E D).starProjection Wk : Matrix (Fin d) (Fin d) ℝ)‖ ≤
        max R 0 := (le_of_lt (hφ_lt k)).trans (le_max_left R 0)
    have hdecomp : Wk = (cyclicSubspace E D).starProjection Wk +
        ((svmSubspace E D).starProjection Wk + (activeSubspace E D)ᗮ.starProjection W₀) := by
      rw [← starProjection_orthogonal_activeSubspace_gdIter (D := D) hc W₀ η (φ k),
        starProjection_svmSubspace_eq_sub E D Wk, Submodule.starProjection_orthogonal_val]; abel
    have h1 := norm_add_le ((cyclicSubspace E D).starProjection Wk : Matrix (Fin d) (Fin d) ℝ)
      ((svmSubspace E D).starProjection Wk + (activeSubspace E D)ᗮ.starProjection W₀)
    have h2 := norm_add_le ((svmSubspace E D).starProjection Wk : Matrix (Fin d) (Fin d) ℝ)
      ((activeSubspace E D)ᗮ.starProjection W₀)
    rw [← hdecomp] at h1
    change ‖Wk‖ ≤ B_cyc + max R 0 +
      ‖((activeSubspace E D)ᗮ.starProjection W₀ : Matrix (Fin d) (Fin d) ℝ)‖
    linarith
  obtain ⟨WStar, _, ψ, hψ_mono, hψ_lim⟩ :=
    (isCompact_closedBall (0 : Matrix (Fin d) (Fin d) ℝ) B_tot).isSeqCompact hmem_ball
  have hgrad_cont : Continuous (fun W : Matrix (Fin d) (Fin d) ℝ ↦
      ‖gradient (logErmRisk E c D) W‖) :=
    continuous_norm.comp (hasLipschitzGrad_logErmRisk hc hD).continuous_grad
  have hlim1 := hgrad_cont.continuousAt.tendsto.comp hψ_lim
  have hlim0 := (tendsto_norm_gradient_gdIter_zero hc hD hn hη_pos hη_le W₀).comp
    (hφ_mono.tendsto_atTop.comp hψ_mono.tendsto_atTop)
  exact gradient_logErmRisk_ne_zero hc hD hn hWmm WStar
    (norm_eq_zero.mp (tendsto_nhds_unique hlim1 hlim0))

/-- When `graphSVMSol E D ≠ 0`, the norm of the `(cyclicSubspace E D)ᗮ` projection of gradient
descent iterates diverges to `+∞`. -/
theorem tendsto_norm_starProjection_orthogonal_cyclicSubspace_gdIter_atTop (hc : IsAlignedHead E c)
    (hD : IsRealizable D) (hn : 0 < n) (hWmm : graphSVMSol E D ≠ 0) {η : ℝ} (hη_pos : 0 < η)
    (hη_le : η ≤ 1 / lipConst E D) (W₀ : Matrix (Fin d) (Fin d) ℝ) :
    Tendsto (fun τ : ℕ ↦ ‖(cyclicSubspace E D)ᗮ.starProjection (gdIter E c logLoss D W₀ η τ)‖)
      atTop atTop := by
  refine tendsto_atTop_mono (fun τ ↦ ?_) <|
    (tendsto_norm_starProjection_svmSubspace_gdIter_atTop hc hD hn hWmm hη_pos hη_le W₀).atTop_add
      (tendsto_const_nhds (x := -‖(activeSubspace E D)ᗮ.starProjection W₀‖))
  set Wτ := gdIter E c logLoss D W₀ η τ
  have htri : ‖((svmSubspace E D).starProjection Wτ : Matrix (Fin d) (Fin d) ℝ)‖ ≤
      ‖((cyclicSubspace E D)ᗮ.starProjection Wτ : Matrix (Fin d) (Fin d) ℝ)‖ +
      ‖((activeSubspace E D)ᗮ.starProjection W₀ : Matrix (Fin d) (Fin d) ℝ)‖ := by
    rw [starProjection_svmSubspace_eq_sub E D Wτ,
      starProjection_orthogonal_activeSubspace_gdIter (D := D) hc W₀ η τ]
    exact norm_sub_le _ _
  change ‖((svmSubspace E D).starProjection Wτ : Matrix (Fin d) (Fin d) ℝ)‖ +
    -‖((activeSubspace E D)ᗮ.starProjection W₀ : Matrix (Fin d) (Fin d) ℝ)‖ ≤
    ‖((cyclicSubspace E D)ᗮ.starProjection Wτ : Matrix (Fin d) (Fin d) ℝ)‖
  linarith

/-- When `graphSVMSol E D ≠ 0`, the Frobenius norm of gradient descent iterates diverges to
`+∞`. -/
theorem tendsto_norm_gdIter_atTop (hc : IsAlignedHead E c) (hD : IsRealizable D) (hn : 0 < n)
    (hWmm : graphSVMSol E D ≠ 0) {η : ℝ} (hη_pos : 0 < η) (hη_le : η ≤ 1 / lipConst E D)
    (W₀ : Matrix (Fin d) (Fin d) ℝ) :
    Tendsto (fun τ : ℕ ↦ ‖gdIter E c logLoss D W₀ η τ‖) atTop atTop :=
  tendsto_atTop_mono
    (fun τ ↦ Submodule.norm_starProjection_apply_le (K := (cyclicSubspace E D)ᗮ)
      (gdIter E c logLoss D W₀ η τ))
    (tendsto_norm_starProjection_orthogonal_cyclicSubspace_gdIter_atTop
      hc hD hn hWmm hη_pos hη_le W₀)
end Divergence

/-! ### 4. Softmax margin dominance -/
section MarginDominance
variable {n K d : ℕ} {E : Matrix (Fin K) (Fin d) ℝ} {c : Fin K → Fin d → ℝ} {D : Dataset n K}

private lemma half_le_log_one_add {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x / 2 ≤ Real.log (1 + x) := by
  have h1x : 0 < 1 + x := by linarith
  have hexp : Real.exp (x / (1 + x)) ≤ 1 + x := by
    have hneg := Real.add_one_le_exp (-(x / (1 + x)))
    have hlhs : -(x / (1 + x)) + 1 = (1 + x)⁻¹ := by field_simp; ring
    rw [hlhs, Real.exp_neg] at hneg; exact (inv_le_inv₀ h1x (Real.exp_pos _)).mp hneg
  exact (div_le_div_of_nonneg_left hx0 h1x (by linarith)).trans
    ((Real.le_log_iff_exp_le h1x).mpr hexp)

private lemma log_one_add_le {x : ℝ} (hx0 : 0 ≤ x) : Real.log (1 + x) ≤ x := by
  rw [Real.log_le_iff_le_exp (by linarith), add_comm]; exact Real.add_one_le_exp x

private noncomputable def strictExpSum (E : Matrix (Fin K) (Fin d) ℝ) (D : Dataset n K)
    (Mperp Wcyc : Matrix (Fin d) (Fin d) ℝ) (i : Fin n) : ℝ :=
  ∑ t ∈ strictPosSet D i, Real.exp (attnLogits E Wcyc (D i) t +
    dotProduct (E ((D i).tokens t) - E (D i).label) (Mperp.mulVec (E (D i).lastToken)))

private noncomputable def sccExpSum (E : Matrix (Fin K) (Fin d) ℝ) (D : Dataset n K)
    (Wcyc : Matrix (Fin d) (Fin d) ℝ) (i : Fin n) : ℝ :=
  ∑ t ∈ sccPosSet D i, Real.exp (attnLogits E Wcyc (D i) t)

private lemma strictExpSum_nonneg (Mperp Wcyc : Matrix (Fin d) (Fin d) ℝ) (i : Fin n) :
    0 ≤ strictExpSum E D Mperp Wcyc i := Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le

private lemma sccExpSum_pos (hD : IsRealizable D) (Wcyc : Matrix (Fin d) (Fin d) ℝ) (i : Fin n) :
    0 < sccExpSum E D Wcyc i := Finset.sum_exp_pos (hD.sccPosSet_nonempty i) _

private lemma logLoss_sampleScore_orthogonal_add_sub (hc : IsAlignedHead E c) (hD : IsRealizable D)
    {Mperp Wcyc : Matrix (Fin d) (Fin d) ℝ} (hM : Mperp ∈ (cyclicSubspace E D)ᗮ) (i : Fin n) :
    logLoss (sampleScore E c (Mperp + Wcyc) (D i)) - logLoss (cyclicSampleScore E c D Wcyc i) =
      Real.log (1 + strictExpSum E D Mperp Wcyc i / sccExpSum E D Wcyc i) := by
  set a₀ := dotProduct (E (D i).label) (Mperp.mulVec (E (D i).lastToken))
  set ci := ∑ t ∈ labelPosSet (D i), Real.exp (attnLogits E Wcyc (D i) t)
  have hci : 0 < ci := Finset.sum_exp_pos (hD.labelPosSet_nonempty i) _
  have hdi : 0 < sccExpSum E D Wcyc i := sccExpSum_pos hD Wcyc i
  have hsi : 0 ≤ strictExpSum E D Mperp Wcyc i := strictExpSum_nonneg Mperp Wcyc i
  have hscc_eq {t : Fin (D i).len} (ht : t ∈ sccPosSet D i) :
      attnLogits E Mperp (D i) t = a₀ :=
    (mem_orthogonal_cyclicSubspace_iff_toSCC_eq.mp hM)
      (D i).lastToken ((D i).tokens t) (D i).label (mem_sccPosSet.mp ht)
  have hlog_add (t : Fin (D i).len) : attnLogits E (Mperp + Wcyc) (D i) t =
      attnLogits E Mperp (D i) t + attnLogits E Wcyc (D i) t := by
    simp [attnLogits_def, Matrix.add_mulVec, dotProduct_add]
  have hscore : sampleScore E c (Mperp + Wcyc) (D i) =
      ci / (sccExpSum E D Wcyc i + strictExpSum E D Mperp Wcyc i) := by
    rw [hc.sampleScore_eq_div_sum_exp, ← mul_div_mul_right _ _ (Real.exp_pos (-a₀)).ne']
    have hnum : (∑ t ∈ labelPosSet (D i), Real.exp (attnLogits E (Mperp + Wcyc) (D i) t)) *
        Real.exp (-a₀) = ci := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun t ht ↦ ?_
      rw [← Real.exp_add, hlog_add t, hscc_eq (labelPosSet_subset_sccPosSet D i ht)]; ring_nf
    have hden : (∑ t : Fin (D i).len, Real.exp (attnLogits E (Mperp + Wcyc) (D i) t)) *
        Real.exp (-a₀) = sccExpSum E D Wcyc i + strictExpSum E D Mperp Wcyc i := by
      rw [← sccPosSet_union_strictPosSet D i,
        Finset.sum_union (disjoint_sccPosSet_strictPosSet D i), add_mul, Finset.sum_mul,
        Finset.sum_mul]
      congr 1
      · refine Finset.sum_congr rfl fun t ht ↦ ?_
        rw [← Real.exp_add, hlog_add t, hscc_eq ht]; ring_nf
      · refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [← Real.exp_add, hlog_add t]; simp [a₀, attnLogits_def, sub_dotProduct]; ring_nf
    rw [hnum, hden]
  have hcyc : cyclicSampleScore E c D Wcyc i = ci / sccExpSum E D Wcyc i :=
    hc.cyclicSampleScore_eq_div_sum_exp D Wcyc i
  have hdsi : 0 < sccExpSum E D Wcyc i + strictExpSum E D Mperp Wcyc i := by linarith
  rw [logLoss_def, logLoss_def, hscore, hcyc, Real.log_div hci.ne' hdsi.ne',
    Real.log_div hci.ne' hdi.ne']
  have hrat : 1 + strictExpSum E D Mperp Wcyc i / sccExpSum E D Wcyc i =
      (sccExpSum E D Wcyc i + strictExpSum E D Mperp Wcyc i) / sccExpSum E D Wcyc i := by field_simp
  rw [hrat, Real.log_div hdsi.ne' hdi.ne']; ring

private lemma logErmRisk_orthogonal_add_sub_cyclicLogErmRisk (hc : IsAlignedHead E c)
    (hD : IsRealizable D) {Mperp Wcyc : Matrix (Fin d) (Fin d) ℝ}
    (hM : Mperp ∈ (cyclicSubspace E D)ᗮ) :
    logErmRisk E c D (Mperp + Wcyc) - cyclicLogErmRisk E c D Wcyc =
      (n : ℝ)⁻¹ * ∑ i : Fin n,
        Real.log (1 + strictExpSum E D Mperp Wcyc i / sccExpSum E D Wcyc i) := by
  have hcyc := inv_mul_sum_cyclicSampleScore_eq hc hD logLoss Wcyc
  rw [logLoss_one, mul_zero, zero_add] at hcyc
  change (n : ℝ)⁻¹ * ∑ i : Fin n, logLoss (sampleScore E c (Mperp + Wcyc) (D i)) -
    cyclicErmRisk E c logLoss D Wcyc = _
  rw [← hcyc, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ logLoss_sampleScore_orthogonal_add_sub hc hD hM i

/-- Uniform large-radius loss dominance along the `(1 + π)`-rescaled `graphSVMSol E D` ray when
the `cyclicSubspace E D` projection has norm bounded by `B`. -/
theorem exists_radius_logErmRisk_smul_graphSVMSol_le (hc : IsAlignedHead E c)
    (hD : IsRealizable D) (hn : 0 < n) (hWmm : graphSVMSol E D ≠ 0) {π : ℝ} (hπ : 0 < π) (B : ℝ) :
    ∃ R_π > 0, ∀ W : Matrix (Fin d) (Fin d) ℝ,
      ‖(cyclicSubspace E D).starProjection W‖ ≤ B →
      R_π < ‖(cyclicSubspace E D)ᗮ.starProjection W‖ →
      logErmRisk E c D
        (((1 + π) * (‖(cyclicSubspace E D)ᗮ.starProjection W‖ / ‖graphSVMSol E D‖)) •
          graphSVMSol E D + (cyclicSubspace E D).starProjection W) ≤
        logErmRisk E c D W := by
  set Wmm := graphSVMSol E D; have hWmm_pos : 0 < ‖Wmm‖ := norm_pos_iff.mpr hWmm
  set Θ := (‖Wmm‖)⁻¹; have hΘ_pos : 0 < Θ := inv_pos.mpr hWmm_pos
  have hfeas := isGraphSVMFeasible_graphSVMSol (hc.exists_isGraphSVMFeasible D)
  set bBar := maxEmbedNorm E ^ 2 * max B 0; have hbBar_nonneg : 0 ≤ bBar := by positivity
  set T : ℝ := (maxSeqLen D : ℝ)
  have hT_ge_one : 1 ≤ T := Nat.one_le_cast.mpr (maxSeqLen_pos hn D)
  have hT_pos : 0 < T := zero_lt_one.trans_le hT_ge_one
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  set R_π := max 1 ((Real.log (2 * (n : ℝ) * T ^ 2) + 4 * bBar) / (π * Θ))
  refine ⟨R_π, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun W hWcyc_le hR_gt ↦ ?_⟩
  set Wcyc : Matrix (Fin d) (Fin d) ℝ := (cyclicSubspace E D).starProjection W
  set Wperp : Matrix (Fin d) (Fin d) ℝ := (cyclicSubspace E D)ᗮ.starProjection W
  set R : ℝ := ‖Wperp‖
  have hR_pos : 0 < R := (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).trans hR_gt
  have hW_decomp : W = Wperp + Wcyc := by
    rw [add_comm]; exact (Submodule.starProjection_add_starProjection_orthogonal W).symm
  set Mstar : Matrix (Fin d) (Fin d) ℝ := ((1 + π) * (R / ‖Wmm‖)) • Wmm
  have hMstar_orth : Mstar ∈ (cyclicSubspace E D)ᗮ :=
    Submodule.smul_mem _ _ (graphSVMSol_mem_orthogonal_cyclicSubspace E D)
  have hWperp_orth : Wperp ∈ (cyclicSubspace E D)ᗮ := Submodule.starProjection_apply_mem _ W
  rw [hW_decomp]
  have hsub_star := logErmRisk_orthogonal_add_sub_cyclicLogErmRisk hc hD (Wcyc := Wcyc) hMstar_orth
  have hsub_W := logErmRisk_orthogonal_add_sub_cyclicLogErmRisk hc hD (Wcyc := Wcyc) hWperp_orth
  suffices hsum_le :
      (∑ i : Fin n, Real.log (1 + strictExpSum E D Mstar Wcyc i / sccExpSum E D Wcyc i)) ≤
      ∑ i : Fin n, Real.log (1 + strictExpSum E D Wperp Wcyc i / sccExpSum E D Wcyc i) by
    linarith [mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hn_pos.le)]
  by_cases hcol : Wperp = (R / ‖Wmm‖) • Wmm
  · refine Finset.sum_le_sum fun i _ ↦ ?_
    have hdi := sccExpSum_pos (E := E) hD Wcyc i
    have hsi := strictExpSum_nonneg (E := E) (D := D) Mstar Wcyc i
    refine Real.log_le_log (by positivity) (add_le_add_right (div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun t ht ↦ Real.exp_le_exp.mpr ?_) hdi.le) _)
    have h1 := hfeas.2 _ _ _ (mem_strictPosSet_iff_strictPriority.mp ht)
    have hmargin : dotProduct (E ((D i).tokens t) - E (D i).label)
        (Wmm.mulVec (E (D i).lastToken)) ≤ -1 := by rw [sub_dotProduct] at h1 ⊢; linarith
    rw [hcol]; simp only [Mstar, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    nlinarith [mul_pos hπ (div_pos hR_pos hWmm_pos)]
  · have hb_abs (i : Fin n) (t : Fin (D i).len) : |attnLogits E Wcyc (D i) t| ≤ bBar :=
      (abs_dotProduct_mulVec_le E Wcyc ((D i).tokens t) (D i).lastToken).trans
        (mul_le_mul_of_nonneg_left
          ((show ‖Wcyc‖ ≤ B from hWcyc_le).trans (le_max_left B 0)) (by positivity))
    have hcard_le (i : Fin n) (s : Finset (Fin (D i).len)) : (s.card : ℝ) ≤ T :=
      Nat.cast_le.mpr ((Finset.card_le_univ s).trans
        (by rw [Fintype.card_fin]; exact len_le_maxSeqLen D i))
    have hdi_ge (i : Fin n) : Real.exp (-bBar) ≤ sccExpSum E D Wcyc i := by
      obtain ⟨t₀, ht₀⟩ := hD.sccPosSet_nonempty i
      exact (Real.exp_le_exp.mpr (neg_le_of_abs_le (hb_abs i t₀))).trans
        (Finset.single_le_sum (fun _ _ ↦ (Real.exp_pos _).le) ht₀)
    have hdi_le (i : Fin n) : sccExpSum E D Wcyc i ≤ T * Real.exp bBar := by
      have h1 : sccExpSum E D Wcyc i ≤ ∑ _t ∈ sccPosSet D i, Real.exp bBar :=
        Finset.sum_le_sum fun t _ ↦ Real.exp_le_exp.mpr (le_of_abs_le (hb_abs i t))
      rw [Finset.sum_const, nsmul_eq_mul] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (hcard_le i _) (Real.exp_pos _).le)
    have hlhs : (∑ i : Fin n,
          Real.log (1 + strictExpSum E D Mstar Wcyc i / sccExpSum E D Wcyc i)) ≤
        (n : ℝ) * (T * Real.exp (2 * bBar - (1 + π) * (R * Θ))) := by
      refine (Finset.sum_le_sum fun i _ ↦ ?_).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
      have hdi_pos := sccExpSum_pos (E := E) hD Wcyc i
      refine (log_one_add_le (div_nonneg (strictExpSum_nonneg Mstar Wcyc i) hdi_pos.le)).trans ?_
      have hsi_le : strictExpSum E D Mstar Wcyc i ≤ T * Real.exp (bBar - (1 + π) * (R * Θ)) := by
        have h1 : strictExpSum E D Mstar Wcyc i ≤
            ∑ _t ∈ strictPosSet D i, Real.exp (bBar - (1 + π) * (R * Θ)) := by
          refine Finset.sum_le_sum fun t ht ↦ Real.exp_le_exp.mpr ?_
          have hm := hfeas.2 _ _ _ (mem_strictPosSet_iff_strictPriority.mp ht)
          have hmargin : dotProduct (E ((D i).tokens t) - E (D i).label)
              (Wmm.mulVec (E (D i).lastToken)) ≤ -1 := by rw [sub_dotProduct] at hm ⊢; linarith
          have hdot : dotProduct (E ((D i).tokens t) - E (D i).label)
              (Mstar.mulVec (E (D i).lastToken)) ≤ -(1 + π) * (R * Θ) := by
            simp only [Mstar, Θ, div_eq_mul_inv, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
            nlinarith [mul_pos (by linarith : 0 < 1 + π) (mul_pos hR_pos hΘ_pos)]
          linarith [le_of_abs_le (hb_abs i t)]
        rw [Finset.sum_const, nsmul_eq_mul] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right (hcard_le i _) (Real.exp_pos _).le)
      exact (div_le_div₀ (by positivity) hsi_le (Real.exp_pos _) (hdi_ge i)).trans_eq
        (by rw [mul_div_assoc, ← Real.exp_sub]; ring_nf)
    set W' : Matrix (Fin d) (Fin d) ℝ := (‖Wmm‖ / R) • Wperp
    have hW'_norm : ‖W'‖ ≤ ‖Wmm‖ := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hWmm_pos.le hR_pos.le)]
      exact (div_mul_cancel₀ ‖Wmm‖ hR_pos.ne').le
    have hW'_ne : W' ≠ Wmm := fun heq ↦ hcol <| by
      have hcancel : R / ‖Wmm‖ * (‖Wmm‖ / R) = 1 := by field_simp [hR_pos.ne', hWmm_pos.ne']
      calc Wperp = (R / ‖Wmm‖) • W' := by dsimp only [W']; rw [smul_smul, hcancel, one_smul]
        _ = (R / ‖Wmm‖) • Wmm := by rw [heq]
    obtain ⟨k, y, x, ⟨⟨hyx_ne, i₀, hlast, hlbl, t₀, ht₀_tok⟩, hback⟩, hlt1⟩ :=
      exists_strictPriority_lt_one_of_norm_le (Submodule.smul_mem _ _ hWperp_orth) hW'_norm hW'_ne
    have ht₀_strict : t₀ ∈ strictPosSet D i₀ := mem_strictPosSet_iff_strictPriority.mpr <| by
      rw [hlast, hlbl, ht₀_tok]; exact ⟨⟨hyx_ne, i₀, hlast, hlbl, t₀, ht₀_tok⟩, hback⟩
    have hdot_gt : -(R * Θ) < dotProduct (E ((D i₀).tokens t₀) - E (D i₀).label)
        (Wperp.mulVec (E (D i₀).lastToken)) := by
      simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at hlt1
      have hmul := mul_lt_mul_of_pos_left hlt1 (div_pos hR_pos hWmm_pos)
      have hc1 : R / ‖Wmm‖ * (‖Wmm‖ / R) = 1 := by field_simp [hR_pos.ne', hWmm_pos.ne']
      rw [← mul_assoc, hc1, one_mul, mul_one, div_eq_mul_inv] at hmul
      rw [ht₀_tok, hlbl, hlast, sub_dotProduct]; rw [sub_dotProduct] at hmul; linarith
    have hrhs : (2 * T)⁻¹ * Real.exp (-2 * bBar - R * Θ) ≤
        ∑ i : Fin n, Real.log (1 + strictExpSum E D Wperp Wcyc i / sccExpSum E D Wcyc i) := by
      refine le_trans ?_ (Finset.single_le_sum (fun i _ ↦ Real.log_nonneg (by
        linarith [div_nonneg (strictExpSum_nonneg (E := E) (D := D) Wperp Wcyc i)
          (sccExpSum_pos (E := E) hD Wcyc i).le])) (Finset.mem_univ i₀))
      have hsi₀_ge : Real.exp (-bBar - R * Θ) ≤ strictExpSum E D Wperp Wcyc i₀ :=
        (Real.exp_le_exp.mpr (by linarith [neg_le_of_abs_le (hb_abs i₀ t₀)])).trans
          (Finset.single_le_sum (fun _ _ ↦ (Real.exp_pos _).le) ht₀_strict)
      set x₀ := T⁻¹ * Real.exp (-2 * bBar - R * Θ)
      have hx₀_le : x₀ ≤ strictExpSum E D Wperp Wcyc i₀ / sccExpSum E D Wcyc i₀ := by
        have hdiv := div_le_div₀ (strictExpSum_nonneg (E := E) (D := D) Wperp Wcyc i₀) hsi₀_ge
          (sccExpSum_pos (E := E) hD Wcyc i₀) (hdi_le i₀)
        have heq : Real.exp (-bBar - R * Θ) / (T * Real.exp bBar) = x₀ := by
          calc Real.exp (-bBar - R * Θ) / (T * Real.exp bBar)
              = T⁻¹ * (Real.exp (-bBar - R * Θ) / Real.exp bBar) := by ring
            _ = x₀ := by dsimp only [x₀]; rw [← Real.exp_sub]; ring_nf
        rwa [heq] at hdiv
      have hexp_le1 : Real.exp (-2 * bBar - R * Θ) ≤ 1 := by
        rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by nlinarith [mul_pos hR_pos hΘ_pos])
      have hx₀_le_one : x₀ ≤ 1 := (mul_le_mul (inv_le_one_of_one_le₀ hT_ge_one) hexp_le1
        (Real.exp_pos _).le (by positivity)).trans_eq (one_mul 1)
      rw [show (2 * T)⁻¹ * Real.exp (-2 * bBar - R * Θ) = x₀ / 2 by dsimp only [x₀]; ring]
      exact (half_le_log_one_add (by positivity) hx₀_le_one).trans
        (Real.log_le_log (by positivity) (by linarith))
    have hlog_lt : Real.log (2 * (n : ℝ) * T ^ 2) + 4 * bBar < π * (R * Θ) := by
      linarith [(div_lt_iff₀ (mul_pos hπ hΘ_pos)).mp ((le_max_right _ _).trans_lt hR_gt)]
    have hexp_le : 2 * (n : ℝ) * T ^ 2 * Real.exp (4 * bBar) ≤ Real.exp (π * (R * Θ)) := by
      rw [← Real.exp_log (by positivity : 0 < 2 * (n : ℝ) * T ^ 2), ← Real.exp_add]
      exact Real.exp_le_exp.mpr hlog_lt.le
    have hmid : (n : ℝ) * (T * Real.exp (2 * bBar - (1 + π) * (R * Θ))) ≤
        (2 * T)⁻¹ * Real.exp (-2 * bBar - R * Θ) := by
      have hm := mul_le_mul_of_nonneg_right hexp_le
        (by positivity : 0 ≤ (2 * T)⁻¹ * Real.exp (-2 * bBar - (1 + π) * (R * Θ)))
      have h1 : 2 * (n : ℝ) * T ^ 2 * Real.exp (4 * bBar) *
          ((2 * T)⁻¹ * Real.exp (-2 * bBar - (1 + π) * (R * Θ))) =
          (n : ℝ) * (T * Real.exp (2 * bBar - (1 + π) * (R * Θ))) := by
        calc _ = (2 * T * (2 * T)⁻¹) * (n : ℝ) * T *
              (Real.exp (4 * bBar) * Real.exp (-2 * bBar - (1 + π) * (R * Θ))) := by ring
          _ = _ := by rw [mul_inv_cancel₀ (by positivity), ← Real.exp_add]; ring_nf
      have h2 : Real.exp (π * (R * Θ)) *
          ((2 * T)⁻¹ * Real.exp (-2 * bBar - (1 + π) * (R * Θ))) =
          (2 * T)⁻¹ * Real.exp (-2 * bBar - R * Θ) := by
        rw [mul_left_comm, ← Real.exp_add]; ring_nf
      rwa [h1, h2] at hm
    exact hlhs.trans (hmid.trans hrhs)
end MarginDominance

/-! ### 5. Global directional & cyclic convergence -/
section GlobalConvergence
variable {n K d : ℕ} {E : Matrix (Fin K) (Fin d) ℝ} {c : Fin K → Fin d → ℝ} {D : Dataset n K}

private noncomputable abbrev gdCycProj (E : Matrix (Fin K) (Fin d) ℝ) (c : Fin K → Fin d → ℝ)
    (D : Dataset n K) (W₀ : Matrix (Fin d) (Fin d) ℝ) (η : ℝ) (τ : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  (cyclicSubspace E D).starProjection (gdIter E c logLoss D W₀ η τ)

private noncomputable abbrev gdOrthProj (E : Matrix (Fin K) (Fin d) ℝ) (c : Fin K → Fin d → ℝ)
    (D : Dataset n K) (W₀ : Matrix (Fin d) (Fin d) ℝ) (η : ℝ) (τ : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  (cyclicSubspace E D)ᗮ.starProjection (gdIter E c logLoss D W₀ η τ)

private lemma tendsto_matrix_atTop_mpr {f : ℕ → Matrix (Fin d) (Fin d) ℝ}
    {a : Matrix (Fin d) (Fin d) ℝ} (h : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ‖f m - a‖ < ε) :
    Tendsto f atTop (nhds a) :=
  Metric.tendsto_atTop.mpr fun ε hε ↦ by
    obtain ⟨N, hN⟩ := h ε hε; exact ⟨N, fun m hm ↦ (dist_eq_norm _ _).trans_lt (hN m hm)⟩

private lemma norm_add_sub_norm_sub_sq_le_inner {u Δ : Matrix (Fin d) (Fin d) ℝ} (hu : 1 < ‖u‖) :
    ‖u + Δ‖ - ‖u‖ - ‖Δ‖ ^ 2 ≤ ⟪Δ, ‖u‖⁻¹ • u⟫_ℝ := by
  have hpos : 0 < ‖u‖ := zero_lt_one.trans hu
  have hid : ‖u + Δ‖ ^ 2 = ‖u‖ ^ 2 + 2 * ⟪Δ, u⟫_ℝ + ‖Δ‖ ^ 2 := by
    rw [norm_add_sq_real, real_inner_comm]
  rw [inner_smul_right, ← div_eq_inv_mul]
  refine (le_div_iff₀ hpos).mpr ?_
  nlinarith [hid, sq_nonneg (‖u + Δ‖ - ‖u‖),
    mul_nonneg (by linarith : 0 ≤ 2 * ‖u‖ - 1) (sq_nonneg ‖Δ‖)]

/-- Suboptimality bound for gradient descent on convex `lipConst E D`-smooth `logErmRisk E c D`
relative to any reference matrix `Z`. -/
theorem logErmRisk_gdIter_le_add_div (hc : IsAlignedHead E c) (hD : IsRealizable D) (hn : 0 < n)
    {η : ℝ} (hη_pos : 0 < η) (hη_le : η ≤ 1 / lipConst E D) (W₀ Z : Matrix (Fin d) (Fin d) ℝ)
    {T : ℕ} (hT : 1 ≤ T) :
    logErmRisk E c D (gdIter E c logLoss D W₀ η T) ≤
      logErmRisk E c D Z + ‖W₀ - Z‖ ^ 2 / (2 * η * (T : ℝ)) := by
  set f := logErmRisk E c D
  have hstep (τ : ℕ) : 2 * η * (f (gdIter E c logLoss D W₀ η (τ + 1)) - f Z) ≤
      ‖gdIter E c logLoss D W₀ η τ - Z‖ ^ 2 - ‖gdIter E c logLoss D W₀ η (τ + 1) - Z‖ ^ 2 := by
    set Wτ := gdIter E c logLoss D W₀ η τ; set Gτ := gradient f Wτ
    have hsub : gdIter E c logLoss D W₀ η (τ + 1) - Z = (Wτ - Z) - η • Gτ := by
      change (Wτ - η • Gτ) - Z = _; abel
    have hsq : ‖gdIter E c logLoss D W₀ η (τ + 1) - Z‖ ^ 2 =
        ‖Wτ - Z‖ ^ 2 - 2 * η * ⟪Wτ - Z, Gτ⟫_ℝ + η ^ 2 * ‖Gτ‖ ^ 2 := by
      rw [hsub, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg hη_pos.le,
        mul_pow]; ring
    have hcvx := (convexOn_logErmRisk hc hD).add_inner_le_of_hasFDerivAt
      (hasFDerivAt_logErmRisk hc hD Wτ) Z
    have hinn : ⟪Wτ - Z, Gτ⟫_ℝ = -⟪Gτ, Z - Wτ⟫_ℝ := by
      rw [real_inner_comm, ← inner_neg_right, neg_sub]
    have hdes := logErmRisk_gdIter_succ_sub_le hc hD hn hη_pos hη_le W₀ τ
    change f (gdIter E c logLoss D W₀ η (τ + 1)) - f Wτ ≤ -(η / 2) * ‖Gτ‖ ^ 2 at hdes
    nlinarith [mul_le_mul_of_nonneg_left hcvx (by positivity : 0 ≤ 2 * η),
      mul_le_mul_of_nonneg_left hdes (by positivity : 0 ≤ 2 * η)]
  have htele : (T : ℝ) * (2 * η * (f (gdIter E c logLoss D W₀ η T) - f Z)) ≤ ‖W₀ - Z‖ ^ 2 := by
    have h1 : ∑ τ ∈ Finset.range T, 2 * η * (f (gdIter E c logLoss D W₀ η T) - f Z) ≤
        ∑ τ ∈ Finset.range T, 2 * η * (f (gdIter E c logLoss D W₀ η (τ + 1)) - f Z) :=
      Finset.sum_le_sum fun τ hτ ↦ mul_le_mul_of_nonneg_left
        (sub_le_sub_right (antitone_logErmRisk_gdIter hc hD hn hη_pos hη_le W₀
          (Nat.succ_le_of_lt (Finset.mem_range.mp hτ))) _) (by positivity)
    have h2 := Finset.sum_le_sum fun τ (_ : τ ∈ Finset.range T) ↦ hstep τ
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
    rw [sum_range_sub_left (fun τ ↦ ‖gdIter E c logLoss D W₀ η τ - Z‖ ^ 2) T, gdIter_zero] at h2
    linarith [sq_nonneg ‖gdIter E c logLoss D W₀ η T - Z‖]
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  linarith [(le_div_iff₀ (by positivity : 0 < 2 * η * (T : ℝ))).mpr (by linarith :
    (f (gdIter E c logLoss D W₀ η T) - f Z) * (2 * η * (T : ℝ)) ≤ ‖W₀ - Z‖ ^ 2)]

/-- Empirical log-loss risk along gradient descent iterates converges to the optimal cyclic risk
`cyclicLogErmRisk E c D (cyclicLogSol E c D)`. -/
theorem tendsto_logErmRisk_gdIter (hc : IsAlignedHead E c) (hD : IsRealizable D) (hn : 0 < n)
    {η : ℝ} (hη_pos : 0 < η) (hη_le : η ≤ 1 / lipConst E D) (W₀ : Matrix (Fin d) (Fin d) ℝ) :
    Tendsto (fun τ : ℕ ↦ logErmRisk E c D (gdIter E c logLoss D W₀ η τ)) atTop
      (nhds (cyclicLogErmRisk E c D (cyclicLogSol E c D))) := by
  set Lstar := cyclicLogErmRisk E c D (cyclicLogSol E c D)
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  obtain ⟨R, hR⟩ := (Metric.tendsto_atTop.mp
    (tendsto_logErmRisk_add_smul_graphSVMSol hc hD (cyclicLogSol E c D))) (ε / 2) (half_pos hε)
  set Z := cyclicLogSol E c D + R • graphSVMSol E D
  have hZ : logErmRisk E c D Z < Lstar + ε / 2 := by
    have hd := hR R le_rfl; rw [Real.dist_eq] at hd; linarith [(abs_lt.mp hd).2]
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (‖W₀ - Z‖ ^ 2 / (2 * η * (ε / 2)))
  refine ⟨max N₀ 1, fun τ hτ ↦ ?_⟩
  have hτ1 : 1 ≤ τ := (le_max_right _ _).trans hτ
  have hτ_pos : 0 < (τ : ℝ) := by exact_mod_cast hτ1
  have hτ_gt : ‖W₀ - Z‖ ^ 2 / (2 * η * (ε / 2)) < (τ : ℝ) :=
    hN₀.trans_le (by exact_mod_cast (le_max_left _ _).trans hτ)
  have herr : ‖W₀ - Z‖ ^ 2 / (2 * η * (τ : ℝ)) < ε / 2 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith [(div_lt_iff₀ (by positivity : 0 < 2 * η * (ε / 2))).mp hτ_gt]
  have hlow := (cyclicLogErmRisk_cyclicLogSol_le hc hD _).trans
    (logErmRisk_ge_cyclicLogErmRisk hc hD (gdIter E c logLoss D W₀ η τ))
  have hupp := logErmRisk_gdIter_le_add_div hc hD hn hη_pos hη_le W₀ Z hτ1
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

private lemma tendsto_cyclicLogSol_of_tendsto_cyclicLogErmRisk {u : ℕ → Matrix (Fin d) (Fin d) ℝ}
    {M : ℝ} (hc : IsAlignedHead E c) (hD : IsRealizable D)
    (hu_mem : ∀ τ, u τ ∈ cyclicSubspace E D) (hu_le : ∀ τ, cyclicLogErmRisk E c D (u τ) ≤ M)
    (hu_lim : Tendsto (fun τ ↦ cyclicLogErmRisk E c D (u τ)) atTop
      (nhds (cyclicLogErmRisk E c D (cyclicLogSol E c D)))) :
    Tendsto u atTop (nhds (cyclicLogSol E c D)) := by
  set Wfin := cyclicLogSol E c D
  refine tendsto_matrix_atTop_mpr fun ε hε ↦ ?_
  by_contra hnot; push Not at hnot
  obtain ⟨φ, hφ_mono, hφ_dist⟩ := exists_strictMono_subseq hnot
  obtain ⟨B, hB⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp
    (isBounded_setOf_cyclicLogErmRisk_le hc hD M)
  have hmemS (k : ℕ) : u (φ k) ∈
      (cyclicSubspace E D : Set (Matrix (Fin d) (Fin d) ℝ)) ∩ Metric.closedBall 0 B :=
    ⟨hu_mem _, hB ⟨hu_mem _, hu_le _⟩⟩
  obtain ⟨UStar, hUStarS, ψ, hψ_mono, hψ_lim⟩ :=
    ((isCompact_closedBall (0 : Matrix (Fin d) (Fin d) ℝ) B).inter_left
      (cyclicSubspace E D).isClosed_of_finiteDimensional).isSeqCompact hmemS
  have hdist_ge : ε ≤ ‖UStar - Wfin‖ :=
    ge_of_tendsto ((hψ_lim.sub (tendsto_const_nhds (x := Wfin))).norm)
      (Filter.Eventually.of_forall fun m ↦ hφ_dist (ψ m))
  have hU_risk : cyclicLogErmRisk E c D UStar = cyclicLogErmRisk E c D Wfin :=
    tendsto_nhds_unique (((continuous_cyclicLogErmRisk hc hD).continuousAt.tendsto).comp hψ_lim)
      (hu_lim.comp (hφ_mono.tendsto_atTop.comp hψ_mono.tendsto_atTop))
  have hU_eq : UStar = Wfin := eq_cyclicLogSol_of_mem_cyclicSolSet hc hD
    ⟨hUStarS.1, fun W' _ ↦ hU_risk.le.trans (cyclicLogErmRisk_cyclicLogSol_le hc hD W')⟩
  rw [hU_eq, sub_self, norm_zero] at hdist_ge; linarith

/-- The `cyclicSubspace E D` projection of gradient descent iterates converges globally to
`cyclicLogSol E c D` from any initialization `W₀`. -/
theorem tendsto_starProjection_cyclicSubspace_gdIter (hc : IsAlignedHead E c)
    (hD : IsRealizable D) (hn : 0 < n) {η : ℝ} (hη_pos : 0 < η) (hη_le : η ≤ 1 / lipConst E D)
    (W₀ : Matrix (Fin d) (Fin d) ℝ) :
    Tendsto (fun τ : ℕ ↦
      ((cyclicSubspace E D).starProjection (gdIter E c logLoss D W₀ η τ) :
        Matrix (Fin d) (Fin d) ℝ)) atTop (nhds (cyclicLogSol E c D)) :=
  tendsto_cyclicLogSol_of_tendsto_cyclicLogErmRisk hc hD
    (fun _ ↦ Submodule.starProjection_apply_mem _ _)
    (fun τ ↦ (logErmRisk_ge_cyclicLogErmRisk_starProjection hc hD _).trans
      (antitone_logErmRisk_gdIter hc hD hn hη_pos hη_le W₀ (Nat.zero_le τ)))
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_logErmRisk_gdIter hc hD hn hη_pos hη_le W₀)
      (fun _ ↦ cyclicLogErmRisk_cyclicLogSol_le hc hD _)
      (fun _ ↦ logErmRisk_ge_cyclicLogErmRisk_starProjection hc hD _))

/-- When `graphSVMSol E D = 0`, the `(cyclicSubspace E D)ᗮ` projection of gradient descent
iterates remains invariant throughout optimization. -/
theorem starProjection_orthogonal_cyclicSubspace_gdIter_eq_of_graphSVMSol_eq_zero
    (hc : IsAlignedHead E c) (h0 : graphSVMSol E D = 0) (W₀ : Matrix (Fin d) (Fin d) ℝ)
    (η : ℝ) (τ : ℕ) :
    (cyclicSubspace E D)ᗮ.starProjection (gdIter E c logLoss D W₀ η τ) =
      (cyclicSubspace E D)ᗮ.starProjection W₀ := by
  induction τ with
  | zero => rfl
  | succ τ ih =>
    rw [gdIter_succ, map_sub, map_smul,
      starProjection_orthogonal_cyclicSubspace_gradient_logErmRisk_of_graphSVMSol_eq_zero hc h0,
      smul_zero, sub_zero, ih]

/-- When `graphSVMSol E D = 0`, gradient descent iterates converge directly to the finite matrix
`cyclicLogSol E c D + (cyclicSubspace E D)ᗮ.starProjection W₀`. -/
theorem tendsto_gdIter_of_graphSVMSol_eq_zero (hc : IsAlignedHead E c) (hD : IsRealizable D)
    (hn : 0 < n) (h0 : graphSVMSol E D = 0) {η : ℝ} (hη_pos : 0 < η)
    (hη_le : η ≤ 1 / lipConst E D) (W₀ : Matrix (Fin d) (Fin d) ℝ) :
    Tendsto (fun τ : ℕ ↦ gdIter E c logLoss D W₀ η τ) atTop
      (nhds (cyclicLogSol E c D + (cyclicSubspace E D)ᗮ.starProjection W₀)) := by
  refine ((tendsto_starProjection_cyclicSubspace_gdIter hc hD hn hη_pos hη_le W₀).add
    (tendsto_const_nhds (x := ((cyclicSubspace E D)ᗮ.starProjection W₀ :
      Matrix (Fin d) (Fin d) ℝ)))).congr fun τ ↦ ?_
  have h := Submodule.starProjection_add_starProjection_orthogonal (K := cyclicSubspace E D)
    (gdIter E c logLoss D W₀ η τ)
  rwa [starProjection_orthogonal_cyclicSubspace_gdIter_eq_of_graphSVMSol_eq_zero hc h0 W₀ η τ] at h

/-- When `graphSVMSol E D ≠ 0`, the unit-normalized `(cyclicSubspace E D)ᗮ` projection of gradient
descent iterates converges to `(‖graphSVMSol E D‖)⁻¹ • graphSVMSol E D`. -/
theorem tendsto_dir_starProjection_orthogonal_cyclicSubspace_gdIter (hc : IsAlignedHead E c)
    (hD : IsRealizable D) (hn : 0 < n) (hWmm : graphSVMSol E D ≠ 0) {η : ℝ} (hη_pos : 0 < η)
    (hη_le : η ≤ 1 / lipConst E D) (W₀ : Matrix (Fin d) (Fin d) ℝ) :
    Tendsto (fun τ : ℕ ↦
      (‖(cyclicSubspace E D)ᗮ.starProjection (gdIter E c logLoss D W₀ η τ)‖)⁻¹ •
        ((cyclicSubspace E D)ᗮ.starProjection (gdIter E c logLoss D W₀ η τ) :
          Matrix (Fin d) (Fin d) ℝ)) atTop
      (nhds ((‖graphSVMSol E D‖)⁻¹ • graphSVMSol E D)) := by
  set Wmm := graphSVMSol E D; have hWmm_pos : 0 < ‖Wmm‖ := norm_pos_iff.mpr hWmm
  set umm : Matrix (Fin d) (Fin d) ℝ := (‖Wmm‖)⁻¹ • Wmm
  have humm_norm : ‖umm‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hWmm_pos.le), inv_mul_cancel₀ hWmm_pos.ne']
  have humm_orth : umm ∈ (cyclicSubspace E D)ᗮ :=
    Submodule.smul_mem _ _ (graphSVMSol_mem_orthogonal_cyclicSubspace E D)
  set Witer := gdIter E c logLoss D W₀ η
  set Wperp := fun τ : ℕ ↦
    ((cyclicSubspace E D)ᗮ.starProjection (Witer τ) : Matrix (Fin d) (Fin d) ℝ)
  set Wcyc := fun τ : ℕ ↦
    ((cyclicSubspace E D).starProjection (Witer τ) : Matrix (Fin d) (Fin d) ℝ)
  obtain ⟨B, hB⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp
    (isBounded_setOf_cyclicLogErmRisk_le hc hD (logErmRisk E c D W₀))
  have hWcyc_le (τ : ℕ) : ‖Wcyc τ‖ ≤ B := by
    have hr := (logErmRisk_ge_cyclicLogErmRisk_starProjection hc hD (Witer τ)).trans
      (antitone_logErmRisk_gdIter hc hD hn hη_pos hη_le W₀ (Nat.zero_le τ))
    have hm := hB ⟨(cyclicSubspace E D).starProjection_apply_mem (Witer τ), hr⟩
    rwa [Metric.mem_closedBall, dist_zero_right] at hm
  have hdiv : Tendsto (fun τ : ℕ ↦ ‖Wperp τ‖) atTop atTop :=
    tendsto_norm_starProjection_orthogonal_cyclicSubspace_gdIter_atTop
      hc hD hn hWmm hη_pos hη_le W₀
  refine tendsto_matrix_atTop_mpr fun ε hε ↦ ?_
  set π := min 1 (ε ^ 2 / 4); have hπ : 0 < π := lt_min zero_lt_one (by positivity)
  obtain ⟨R_π, _, hR_π⟩ := exists_radius_logErmRisk_smul_graphSVMSol_le hc hD hn hWmm hπ B
  obtain ⟨τ₀, hτ₀⟩ := eventually_atTop.mp (hdiv.eventually_gt_atTop (max R_π 1))
  have hstep {τ : ℕ} (hτ : τ₀ ≤ τ) :
      (1 + π)⁻¹ * (‖Wperp (τ + 1)‖ - ‖Wperp τ‖ +
        2 * η * (logErmRisk E c D (Witer (τ + 1)) - logErmRisk E c D (Witer τ))) ≤
        ⟪Wperp (τ + 1) - Wperp τ, umm⟫_ℝ := by
    have hgt := hτ₀ τ hτ
    have hR_gt_π : R_π < ‖Wperp τ‖ := (le_max_left R_π 1).trans_lt hgt
    have hR_gt_1 : 1 < ‖Wperp τ‖ := (le_max_right R_π 1).trans_lt hgt
    have hR_pos : 0 < ‖Wperp τ‖ := zero_lt_one.trans hR_gt_1
    set Z := ((1 + π) * (‖Wperp τ‖ / ‖Wmm‖)) • Wmm + Wcyc τ
    have hZ_sub : Z - Witer τ = ((1 + π) * ‖Wperp τ‖) • umm - Wperp τ := by
      rw [show Z = ((1 + π) * ‖Wperp τ‖) • umm + Wcyc τ by
          simp [Z, umm, div_eq_mul_inv, smul_smul, mul_assoc],
        show Witer τ = Wcyc τ + Wperp τ from
          (Submodule.starProjection_add_starProjection_orthogonal (Witer τ)).symm]; abel
    have hcvx := (convexOn_logErmRisk hc hD).add_inner_le_of_hasFDerivAt
      (hasFDerivAt_logErmRisk hc hD (Witer τ)) Z
    have hloss_le : logErmRisk E c D Z ≤ logErmRisk E c D (Witer τ) :=
      hR_π (Witer τ) (hWcyc_le τ) hR_gt_π
    have hgrad_inner : ⟪gradient (logErmRisk E c D) (Witer τ),
        ((1 + π) * ‖Wperp τ‖) • umm - Wperp τ⟫_ℝ ≤ 0 := by rw [← hZ_sub]; linarith
    have hΔperp : Wperp (τ + 1) - Wperp τ =
        -(η • ((cyclicSubspace E D)ᗮ.starProjection (gradient (logErmRisk E c D) (Witer τ)) :
          Matrix (Fin d) (Fin d) ℝ)) := by
      dsimp only [Wperp, Witer]; rw [gdIter_succ, map_sub, map_smul]
      change _ - η • ((cyclicSubspace E D)ᗮ.starProjection
        (gradient (logErmRisk E c D) _) : Matrix (Fin d) (Fin d) ℝ) - _ = _; abel
    have hdiff_orth : ((1 + π) * ‖Wperp τ‖) • umm - Wperp τ ∈ (cyclicSubspace E D)ᗮ :=
      (cyclicSubspace E D)ᗮ.sub_mem (Submodule.smul_mem _ _ humm_orth)
        (Submodule.starProjection_apply_mem _ _)
    have hnonneg : 0 ≤ ⟪Wperp (τ + 1) - Wperp τ, ((1 + π) * ‖Wperp τ‖) • umm - Wperp τ⟫_ℝ := by
      rw [hΔperp, inner_neg_left, inner_smul_left, RCLike.conj_to_real,
        inner_starProjection_eq _ hdiff_orth]; nlinarith
    rw [inner_sub_right, inner_smul_right, sub_nonneg] at hnonneg
    have hieq1 : (1 + π)⁻¹ * ⟪Wperp (τ + 1) - Wperp τ, (‖Wperp τ‖)⁻¹ • Wperp τ⟫_ℝ ≤
        ⟪Wperp (τ + 1) - Wperp τ, umm⟫_ℝ := by
      rw [inner_smul_right]
      have hdiv_le := (div_le_iff₀ (mul_pos (by linarith : 0 < 1 + π) hR_pos)).mpr
        (by linarith : ⟪Wperp (τ + 1) - Wperp τ, Wperp τ⟫_ℝ ≤
          ⟪Wperp (τ + 1) - Wperp τ, umm⟫_ℝ * ((1 + π) * ‖Wperp τ‖))
      rwa [show ⟪Wperp (τ + 1) - Wperp τ, Wperp τ⟫_ℝ / ((1 + π) * ‖Wperp τ‖) =
        (1 + π)⁻¹ * (‖Wperp τ‖⁻¹ * ⟪Wperp (τ + 1) - Wperp τ, Wperp τ⟫_ℝ) by field_simp] at hdiv_le
    set Δ := Wperp (τ + 1) - Wperp τ
    have hieq23 : ‖Wperp (τ + 1)‖ - ‖Wperp τ‖ - ‖Δ‖ ^ 2 ≤ ⟪Δ, (‖Wperp τ‖)⁻¹ • Wperp τ⟫_ℝ := by
      rw [show Wperp (τ + 1) = Wperp τ + Δ by dsimp only [Δ]; abel]
      exact norm_add_sub_norm_sub_sq_le_inner hR_gt_1
    have hΔ_le : ‖Δ‖ ^ 2 ≤ ‖Witer (τ + 1) - Witer τ‖ ^ 2 := by
      have hmap : Δ = (cyclicSubspace E D)ᗮ.starProjection (Witer (τ + 1) - Witer τ) := by
        dsimp only [Δ, Wperp]; rw [map_sub]
      rw [hmap]; exact pow_le_pow_left₀ (norm_nonneg _)
        (Submodule.norm_starProjection_apply_le (K := (cyclicSubspace E D)ᗮ) _) 2
    have hWdiff_sq : ‖Witer (τ + 1) - Witer τ‖ ^ 2 ≤
        -2 * η * (logErmRisk E c D (Witer (τ + 1)) - logErmRisk E c D (Witer τ)) := by
      rw [show Witer (τ + 1) - Witer τ = -(η • gradient (logErmRisk E c D) (Witer τ)) by
        dsimp only [Witer]; rw [gdIter_succ]; abel,
        norm_neg, norm_smul, Real.norm_of_nonneg hη_pos.le, mul_pow]
      nlinarith [mul_le_mul_of_nonneg_left
        (logErmRisk_gdIter_succ_sub_le hc hD hn hη_pos hη_le W₀ τ) (by positivity : 0 ≤ 2 * η)]
    exact (mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans hieq1
  have htele (m : ℕ) :
      (1 + π)⁻¹ * (‖Wperp (τ₀ + m)‖ - ‖Wperp τ₀‖ +
        2 * η * (logErmRisk E c D (Witer (τ₀ + m)) - logErmRisk E c D (Witer τ₀))) ≤
        ⟪Wperp (τ₀ + m) - Wperp τ₀, umm⟫_ℝ := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hs := hstep (Nat.le_add_right τ₀ m)
      rw [show Wperp (τ₀ + (m + 1)) - Wperp τ₀ =
        (Wperp (τ₀ + m) - Wperp τ₀) + (Wperp (τ₀ + m + 1) - Wperp (τ₀ + m)) by
        rw [← Nat.add_assoc]; abel, inner_add_left, ← Nat.add_assoc]; linarith
  set C₀ := |(1 + π) * ⟪Wperp τ₀, umm⟫_ℝ - ‖Wperp τ₀‖ - 2 * η * logErmRisk E c D (Witer τ₀)| + 1
  have hC₀_pos : 0 < C₀ := by positivity
  obtain ⟨τ₁, hτ₁⟩ := eventually_atTop.mp (hdiv.eventually_gt_atTop (4 * C₀ / ε ^ 2))
  refine ⟨max τ₀ τ₁, fun τ hτ ↦ ?_⟩
  have hτ_ge_0 : τ₀ ≤ τ := (le_max_left _ _).trans hτ
  have hτ_ge_1 : τ₁ ≤ τ := (le_max_right _ _).trans hτ
  have hR_pos : 0 < ‖Wperp τ‖ := zero_lt_one.trans ((le_max_right R_π 1).trans_lt (hτ₀ τ hτ_ge_0))
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hτ_ge_0
  have ht := htele m; rw [inner_sub_left] at ht
  have h1π_pos : 0 < 1 + π := by linarith
  have hmul_t := mul_le_mul_of_nonneg_left ht h1π_pos.le
  rw [← mul_assoc, mul_inv_cancel₀ h1π_pos.ne', one_mul] at hmul_t
  have hC₀_ge : -C₀ ≤ (1 + π) * ⟪Wperp τ₀, umm⟫_ℝ - ‖Wperp τ₀‖ -
      2 * η * logErmRisk E c D (Witer τ₀) := by
    have ha := neg_le_of_abs_le (le_rfl :
      |(1 + π) * ⟪Wperp τ₀, umm⟫_ℝ - ‖Wperp τ₀‖ - 2 * η * logErmRisk E c D (Witer τ₀)| ≤ _)
    dsimp only [C₀]; linarith
  have hinn_ge : ‖Wperp (τ₀ + m)‖ - C₀ ≤ (1 + π) * ⟪Wperp (τ₀ + m), umm⟫_ℝ := by
    linarith [mul_nonneg (by positivity : 0 ≤ 2 * η) (logErmRisk_nonneg hc hD (Witer (τ₀ + m)))]
  set uτ := (‖Wperp (τ₀ + m)‖)⁻¹ • Wperp (τ₀ + m)
  have huτ_norm : ‖uτ‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le), inv_mul_cancel₀ hR_pos.ne']
  have hu_inner : (1 + π)⁻¹ - C₀ / ‖Wperp (τ₀ + m)‖ ≤ ⟪uτ, umm⟫_ℝ := by
    have hdirect : (1 + π)⁻¹ * (1 - C₀ / ‖Wperp (τ₀ + m)‖) ≤ ⟪uτ, umm⟫_ℝ := by
      rw [show ⟪uτ, umm⟫_ℝ = (‖Wperp (τ₀ + m)‖)⁻¹ * ⟪Wperp (τ₀ + m), umm⟫_ℝ by
        simp [uτ, inner_smul_left]]
      have hm := mul_le_mul_of_nonneg_left hinn_ge (inv_nonneg.mpr hR_pos.le)
      rw [show (‖Wperp (τ₀ + m)‖)⁻¹ * (‖Wperp (τ₀ + m)‖ - C₀) = 1 - C₀ / ‖Wperp (τ₀ + m)‖ by
        field_simp, ← mul_assoc, mul_comm _ (1 + π), mul_assoc] at hm
      have hm2 := mul_le_mul_of_nonneg_left hm (inv_nonneg.mpr h1π_pos.le)
      rwa [← mul_assoc, inv_mul_cancel₀ h1π_pos.ne', one_mul] at hm2
    nlinarith [inv_le_one_of_one_le₀ (by linarith : 1 ≤ 1 + π), div_nonneg hC₀_pos.le hR_pos.le]
  have h1π_inv : 1 - π ≤ (1 + π)⁻¹ := by
    rw [← one_div, le_div_iff₀ h1π_pos]; nlinarith [sq_nonneg π]
  have hC_small : 2 * (C₀ / ‖Wperp (τ₀ + m)‖) < ε ^ 2 / 2 := by
    have hm := (div_lt_iff₀ (by positivity : 0 < ε ^ 2)).mp (hτ₁ (τ₀ + m) hτ_ge_1)
    rw [← mul_div_assoc, div_lt_div_iff₀ hR_pos zero_lt_two]; linarith
  have hdist_sq : ‖uτ - umm‖ ^ 2 < ε ^ 2 := by
    rw [norm_sub_sq_real, huτ_norm, humm_norm]; linarith [min_le_right 1 (ε ^ 2 / 4)]
  change ‖uτ - umm‖ < ε; exact lt_of_pow_lt_pow_left₀ 2 hε.le hdist_sq

/-- When `graphSVMSol E D ≠ 0`, unit-normalized gradient descent iterates converge directionally
to `(‖graphSVMSol E D‖)⁻¹ • graphSVMSol E D` from any initialization `W₀`. -/
theorem tendsto_dir_gdIter (hc : IsAlignedHead E c) (hD : IsRealizable D) (hn : 0 < n)
    (hWmm : graphSVMSol E D ≠ 0) {η : ℝ} (hη_pos : 0 < η) (hη_le : η ≤ 1 / lipConst E D)
    (W₀ : Matrix (Fin d) (Fin d) ℝ) :
    Tendsto (fun τ : ℕ ↦ (‖gdIter E c logLoss D W₀ η τ‖)⁻¹ • gdIter E c logLoss D W₀ η τ)
      atTop (nhds ((‖graphSVMSol E D‖)⁻¹ • graphSVMSol E D)) := by
  let Witer := gdIter E c logLoss D W₀ η
  let Wperp := gdOrthProj E c D W₀ η
  let Wcyc := gdCycProj E c D W₀ η
  have hdivW := tendsto_norm_gdIter_atTop hc hD hn hWmm hη_pos hη_le W₀
  have hdivP := tendsto_norm_starProjection_orthogonal_cyclicSubspace_gdIter_atTop
    hc hD hn hWmm hη_pos hη_le W₀
  have hcyc_lim := tendsto_starProjection_cyclicSubspace_gdIter hc hD hn hη_pos hη_le W₀
  have hinvW : Tendsto (fun τ : ℕ ↦ (‖Witer τ‖)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hdivW
  have hpart1 : Tendsto (fun τ : ℕ ↦ (‖Witer τ‖)⁻¹ • Wcyc τ) atTop (nhds 0) := by
    have h := hinvW.smul hcyc_lim; rwa [zero_smul] at h
  have hratio : Tendsto (fun τ : ℕ ↦ ‖Wperp τ‖ / ‖Witer τ‖) atTop (nhds 1) := by
    have h0 : Tendsto (fun τ : ℕ ↦ (‖Witer τ‖)⁻¹ * ‖Wcyc τ‖) atTop (nhds 0) := by
      have hm := hinvW.mul hcyc_lim.norm; rwa [zero_mul] at hm
    have hdiff_lim : Tendsto (fun τ : ℕ ↦ (‖Witer τ‖)⁻¹ * (‖Witer τ‖ - ‖Wperp τ‖))
        atTop (nhds 0) := by
      refine squeeze_zero_norm (fun τ ↦ ?_) h0
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (norm_nonneg _))
      have hdecomp : Witer τ - Wperp τ = Wcyc τ := by
        dsimp only [Wperp, Wcyc, gdOrthProj, gdCycProj]
        rw [Submodule.starProjection_orthogonal_val]; abel
      exact (abs_norm_sub_norm_le (Witer τ) (Wperp τ)).trans_eq (by rw [hdecomp])
    have h10 := (tendsto_const_nhds (x := (1 : ℝ))).sub hdiff_lim; rw [sub_zero] at h10
    refine h10.congr' ?_
    filter_upwards [hdivW.eventually_gt_atTop 0] with τ hpos
    have hne : ‖Witer τ‖ ≠ 0 := hpos.ne'; field_simp [hne]; ring
  have hpart2 : Tendsto (fun τ : ℕ ↦ (‖Wperp τ‖ / ‖Witer τ‖) • ((‖Wperp τ‖)⁻¹ • Wperp τ))
      atTop (nhds ((‖graphSVMSol E D‖)⁻¹ • graphSVMSol E D)) := by
    have h := hratio.smul (tendsto_dir_starProjection_orthogonal_cyclicSubspace_gdIter
      hc hD hn hWmm hη_pos hη_le W₀)
    rwa [one_smul] at h
  have hsum := hpart1.add hpart2; rw [zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [hdivP.eventually_gt_atTop 0] with τ hPpos
  have hdecomp : Witer τ = Wcyc τ + Wperp τ :=
    (Submodule.starProjection_add_starProjection_orthogonal (Witer τ)).symm
  have hmul : ‖Wperp τ‖ / ‖Witer τ‖ * (‖Wperp τ‖)⁻¹ = (‖Witer τ‖)⁻¹ := by
    have hne : ‖Wperp τ‖ ≠ 0 := hPpos.ne'; field_simp [hne]
  change _ = (‖Witer τ‖)⁻¹ • Witer τ
  rw [smul_smul, hmul, ← smul_add, ← hdecomp]

/-- Global convergence theorem for constant-step-size gradient descent on single-layer
self-attention under logarithmic loss: soft-composition convergence on `cyclicSubspace E D`,
norm divergence and Graph-SVM directional convergence when `graphSVMSol E D ≠ 0`, and invariance
of the `(cyclicSubspace E D)ᗮ` component when `graphSVMSol E D = 0`. -/
theorem gd_global_convergence (hc : IsAlignedHead E c) (hD : IsRealizable D) (hn : 0 < n)
    {η : ℝ} (hη_pos : 0 < η) (hη_le : η ≤ 1 / lipConst E D) (W₀ : Matrix (Fin d) (Fin d) ℝ) :
    Tendsto (fun τ : ℕ ↦
        ((cyclicSubspace E D).starProjection (gdIter E c logLoss D W₀ η τ) :
          Matrix (Fin d) (Fin d) ℝ)) atTop (nhds (cyclicLogSol E c D)) ∧
      (graphSVMSol E D ≠ 0 →
        Tendsto (fun τ : ℕ ↦ ‖gdIter E c logLoss D W₀ η τ‖) atTop atTop ∧
          Tendsto (fun τ : ℕ ↦
              (‖gdIter E c logLoss D W₀ η τ‖)⁻¹ • gdIter E c logLoss D W₀ η τ) atTop
            (nhds ((‖graphSVMSol E D‖)⁻¹ • graphSVMSol E D))) ∧
      (graphSVMSol E D = 0 → ∀ τ : ℕ,
        (cyclicSubspace E D)ᗮ.starProjection (gdIter E c logLoss D W₀ η τ) =
          (cyclicSubspace E D)ᗮ.starProjection W₀) :=
  ⟨tendsto_starProjection_cyclicSubspace_gdIter hc hD hn hη_pos hη_le W₀,
    fun hWmm ↦ ⟨tendsto_norm_gdIter_atTop hc hD hn hWmm hη_pos hη_le W₀,
      tendsto_dir_gdIter hc hD hn hWmm hη_pos hη_le W₀⟩,
    fun h0 τ ↦ starProjection_orthogonal_cyclicSubspace_gdIter_eq_of_graphSVMSol_eq_zero
      hc h0 W₀ η τ⟩

/-- Asymptotic hard-retrieval plus soft-composition decomposition
`gdIter ... τ = C τ • graphSVMSol E D + cyclicLogSol E c D + o(C τ)` with `C τ → +∞` when
`graphSVMSol E D ≠ 0`. -/
theorem gdIter_hard_soft_decomposition (hc : IsAlignedHead E c) (hD : IsRealizable D) (hn : 0 < n)
    (hWmm : graphSVMSol E D ≠ 0) {η : ℝ} (hη_pos : 0 < η) (hη_le : η ≤ 1 / lipConst E D)
    (W₀ : Matrix (Fin d) (Fin d) ℝ) :
    let C : ℕ → ℝ := fun τ ↦
      ‖(cyclicSubspace E D)ᗮ.starProjection (gdIter E c logLoss D W₀ η τ)‖ / ‖graphSVMSol E D‖
    Tendsto C atTop atTop ∧
      Tendsto (fun τ : ℕ ↦
        (C τ)⁻¹ • (gdIter E c logLoss D W₀ η τ -
          (C τ • graphSVMSol E D + cyclicLogSol E c D))) atTop (nhds 0) := by
  intro C; set Wmm := graphSVMSol E D; have hWmm_pos : 0 < ‖Wmm‖ := norm_pos_iff.mpr hWmm
  let Witer := gdIter E c logLoss D W₀ η
  let Wperp := gdOrthProj E c D W₀ η
  let Wcyc := gdCycProj E c D W₀ η
  have hdivP := tendsto_norm_starProjection_orthogonal_cyclicSubspace_gdIter_atTop
    hc hD hn hWmm hη_pos hη_le W₀
  have hC_atTop : Tendsto C atTop atTop :=
    (hdivP.atTop_mul_const (inv_pos.mpr hWmm_pos)).congr fun _ ↦ (div_eq_mul_inv _ _).symm
  refine ⟨hC_atTop, ?_⟩
  have hdir := tendsto_dir_starProjection_orthogonal_cyclicSubspace_gdIter
    hc hD hn hWmm hη_pos hη_le W₀
  have hhard : Tendsto (fun τ : ℕ ↦
      ‖Wmm‖ • ((‖Wperp τ‖)⁻¹ • Wperp τ - (‖Wmm‖)⁻¹ • Wmm)) atTop (nhds 0) := by
    have h := (hdir.sub (tendsto_const_nhds (x := (‖Wmm‖)⁻¹ • Wmm))).const_smul ‖Wmm‖
    rwa [sub_self, smul_zero] at h
  have hsoft : Tendsto (fun τ : ℕ ↦ (C τ)⁻¹ • (Wcyc τ - cyclicLogSol E c D)) atTop (nhds 0) := by
    have h1 := tendsto_inv_atTop_zero.comp hC_atTop
    have h2 := (tendsto_starProjection_cyclicSubspace_gdIter hc hD hn hη_pos hη_le W₀).sub
      (tendsto_const_nhds (x := cyclicLogSol E c D))
    have hm := h1.smul h2; rwa [sub_self, zero_smul] at hm
  have hsum := hhard.add hsoft; rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [hdivP.eventually_gt_atTop 0] with τ hPpos
  have hPne : ‖Wperp τ‖ ≠ 0 := hPpos.ne'
  have hdecomp : Witer τ = Wcyc τ + Wperp τ :=
    (Submodule.starProjection_add_starProjection_orthogonal (Witer τ)).symm
  have hC_eq : C τ = ‖Wperp τ‖ / ‖Wmm‖ := rfl
  have hCinv : (C τ)⁻¹ = ‖Wmm‖ * (‖Wperp τ‖)⁻¹ := by rw [hC_eq, inv_div, div_eq_mul_inv]
  change _ = (C τ)⁻¹ • (Witer τ - (C τ • Wmm + cyclicLogSol E c D))
  rw [hdecomp, show Wcyc τ + Wperp τ - (C τ • Wmm + cyclicLogSol E c D) =
    (Wperp τ - C τ • Wmm) + (Wcyc τ - cyclicLogSol E c D) by abel, smul_add]; congr 1
  rw [hCinv, smul_sub, smul_sub, ← mul_smul, ← mul_smul]; congr 1
  rw [hC_eq, smul_smul]; congr 1; field_simp [hPne, hWmm_pos.ne']
end GlobalConvergence
end Papers.arxiv_2403_08081
