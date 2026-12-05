module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Harold Alcantara, Akiko Takeda,
   "Theoretical Smoothing Frameworks for Nonsmooth Simple Bilevel Problems", arXiv:2401.17852,
   https://arxiv.org/abs/2401.17852, DOI: https://doi.org/10.1287/moor.2024.0405. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_17852.PartialClarke

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Scalar Clarke Chain Rule and Uniform Partial-Gradient Calculus Helpers

Scalar chain rule (`clarkeGradSubdiff_comp_of_hasStrictDerivAt`) for locally Lipschitz functions
composed with strictly differentiable maps, together with compact uniform Clarke subdifferential
bounds and product-gradient error estimates supporting Remark 4.9
(`smoothing_bilevel.tex:1621-1628`).
-/

public section

noncomputable section

open Filter Metric Set
open scoped Topology Pointwise InnerProductSpace

namespace Papers.arxiv_2401_17852

/-- **Scalar Clarke chain rule**: if `p : E → ℝ` is locally Lipschitz at `x` and `h : ℝ → ℝ` has
strict derivative `c` at `p x`, then `∂(h ∘ p)(x) = c • ∂p(x)`. -/
theorem clarkeGradSubdiff_comp_of_hasStrictDerivAt {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {h : ℝ → ℝ} {c : ℝ} {p : E → ℝ} {x : E}
    (hp : VariationalAnalysis.IsLocallyLipschitzAt p x) (hh : HasStrictDerivAt h c (p x)) :
    VariationalAnalysis.clarkeGradSubdiff (h ∘ p) x =
      c • VariationalAnalysis.clarkeGradSubdiff p x := by
  have hdir : ∀ d : E, VariationalAnalysis.clarkeDirDeriv (h ∘ p) x d =
      VariationalAnalysis.clarkeDirDeriv (c • p) x d := fun d ↦ by
    have hp_cont := VariationalAnalysis.IsLocallyLipschitzAt.continuousAt hp
    obtain ⟨K, hK_nn, U, hU, hK_lip⟩ := hp
    have hcp_lip : VariationalAnalysis.IsLocallyLipschitzWithAt (|c| * K) (c • p) x :=
      ⟨by positivity, U, hU, fun z₁ hz₁ z₂ hz₂ ↦ by
        simpa [Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul, mul_assoc] using
          mul_le_mul_of_nonneg_left (hK_lip z₁ hz₁ z₂ hz₂) (abs_nonneg c)⟩
    have hdiff_lim : Tendsto (fun q : E × ℝ ↦
        ((h ∘ p) (q.1 + q.2 • d) - (h ∘ p) q.1) / q.2 -
          ((c • p) (q.1 + q.2 • d) - (c • p) q.1) / q.2) (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 0) := by
      rw [Metric.tendsto_nhds]; intro ε hε
      set η : ℝ := ε / (2 * (K * ‖d‖ + 1)); have hη_pos : 0 < η := by positivity
      have hstep : Tendsto (fun q : E × ℝ ↦ q.1 + q.2 • d) (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 x) := by
        simpa only [zero_smul, add_zero] using (tendsto_fst (f := 𝓝 x) (g := 𝓝[>] (0 : ℝ))).add
          ((tendsto_snd.mono_right nhdsWithin_le_nhds).smul_const d)
      have hp_pair : Tendsto (fun q : E × ℝ ↦ (p (q.1 + q.2 • d), p q.1))
          (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (p x, p x)) := by
        rw [nhds_prod_eq]
        exact (hp_cont.tendsto.comp hstep).prodMk (hp_cont.tendsto.comp tendsto_fst)
      filter_upwards [hstep.eventually hU, tendsto_fst.eventually hU,
        hp_pair.eventually (hh.isLittleO.bound hη_pos),
        prod_mem_prod univ_mem (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))] with q h1 h0 hbd hq
      change ‖h (p (q.1 + q.2 • d)) - h (p q.1) - (ContinuousLinearMap.smulRight
        (1 : ℝ →L[ℝ] ℝ) c) (p (q.1 + q.2 • d) - p q.1)‖ ≤ η * ‖p (q.1 + q.2 • d) - p q.1‖ at hbd
      simp only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, smul_eq_mul,
        Real.norm_eq_abs] at hbd
      have hlip_q : |p (q.1 + q.2 • d) - p q.1| ≤ K * (q.2 * ‖d‖) := (hK_lip _ h1 _ h0).trans_eq
        (by rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hq.2.le])
      rw [Real.dist_eq, sub_zero, show ((h ∘ p) (q.1 + q.2 • d) - (h ∘ p) q.1) / q.2 -
          ((c • p) (q.1 + q.2 • d) - (c • p) q.1) / q.2 =
        (h (p (q.1 + q.2 • d)) - h (p q.1) - (p (q.1 + q.2 • d) - p q.1) * c) / q.2 by
          simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul]; ring,
        abs_div, abs_of_pos hq.2, div_lt_iff₀ hq.2]
      have hη_bd : η * (K * ‖d‖) < ε := by
        dsimp [η]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        have hlt : K * ‖d‖ < 2 * (K * ‖d‖ + 1) := by nlinarith [mul_nonneg hK_nn (norm_nonneg d)]
        exact mul_lt_mul_of_pos_left hlt hε
      exact (hbd.trans (mul_le_mul_of_nonneg_left hlip_q hη_pos.le)).trans_lt <| by
        rw [show η * (K * (q.2 * ‖d‖)) = η * (K * ‖d‖) * q.2 by ring]
        exact mul_lt_mul_of_pos_right hη_bd hq.2
    set M : ℝ := (VariationalAnalysis.clarkeDirDeriv (c • p) x d).toReal
    have hM_eq : VariationalAnalysis.clarkeDirDeriv (c • p) x d = (M : EReal) :=
      (hcp_lip.coe_toReal_clarkeDirDeriv d).symm
    have h_step : ∀ {u v : E × ℝ → ℝ}, Tendsto (fun q ↦ u q - v q) (𝓝 x ×ˢ 𝓝[>] (0 : ℝ))
        (𝓝 0) → ∀ B δ : ℝ, 0 < δ → Filter.limsup (fun q ↦ (u q : EReal))
        (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) < (B : EReal) → Filter.limsup (fun q ↦ (v q : EReal))
        (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) ≤ ((B + δ : ℝ) : EReal) := fun huv B δ hδ hu ↦
      Filter.limsup_le_of_le (by isBoundedDefault) <| by
        filter_upwards [eventually_lt_of_limsup_lt hu, (Metric.tendsto_nhds.1 huv) δ hδ] with
          q hqu hqd
        rw [Real.dist_eq, sub_zero, abs_lt] at hqd; rw [EReal.coe_lt_coe_iff] at hqu
        exact EReal.coe_le_coe_iff.2 (by linarith)
    have hdiff_lim_neg : Tendsto (fun q : E × ℝ ↦ ((c • p) (q.1 + q.2 • d) - (c • p) q.1) / q.2 -
        ((h ∘ p) (q.1 + q.2 • d) - (h ∘ p) q.1) / q.2) (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa only [neg_zero, neg_sub] using hdiff_lim.neg
    refine (le_antisymm ?_ ?_).trans hM_eq.symm
    · by_contra! hlt; obtain ⟨B, hB1, hB2⟩ := EReal.exists_between_coe_real hlt
      have hδ : 0 < (B - M) / 2 := half_pos (sub_pos.2 (EReal.coe_lt_coe_iff.1 hB1))
      have h1 := h_step hdiff_lim_neg (M + (B - M) / 2) ((B - M) / 2) hδ (by
        rw [← VariationalAnalysis.clarkeDirDeriv_def, hM_eq, EReal.coe_lt_coe_iff]
        exact lt_add_of_pos_right M hδ)
      rw [add_assoc, add_halves, add_comm M, sub_add_cancel] at h1
      exact absurd h1 (not_le_of_gt (by simpa [VariationalAnalysis.clarkeDirDeriv_def] using hB2))
    · by_contra! hlt; obtain ⟨B, hB1, hB2⟩ := EReal.exists_between_coe_real hlt
      have hB2' : B < M := EReal.coe_lt_coe_iff.1 hB2
      have h1 := h_step hdiff_lim B ((M - B) / 2) (half_pos (sub_pos.2 hB2'))
        (by simpa [VariationalAnalysis.clarkeDirDeriv_def] using hB1)
      rw [← VariationalAnalysis.clarkeDirDeriv_def, hM_eq, EReal.coe_le_coe_iff] at h1
      exact absurd h1 (not_le_of_gt (by linarith))
  rw [show VariationalAnalysis.clarkeGradSubdiff (h ∘ p) x =
        VariationalAnalysis.clarkeGradSubdiff (c • p) x from by
      ext g; simp only [VariationalAnalysis.mem_clarkeGradSubdiff_iff_forall_inner_le, hdir],
    VariationalAnalysis.clarkeGradSubdiff_smul hp c]

/-- Uniform norm bound on the Clarke generalized gradient over a compact subset `K ⊆ O_X`. -/
theorem uniform_clarkeGradSubdiff_bound {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {O_X K : Set E} (hK_comp : IsCompact K) (hKO : K ⊆ O_X) {φ : E → ℝ}
    (hφ : ∀ x ∈ O_X, VariationalAnalysis.IsLocallyLipschitzAt φ x) :
    ∃ C ≥ 0, ∀ x ∈ K, ∀ ζ ∈ VariationalAnalysis.clarkeGradSubdiff φ x, ‖ζ‖ ≤ C := by
  classical
  have hloc : ∀ z ∈ K, ∃ L ≥ 0, ∃ r > 0, ∀ x₁ ∈ ball z r, ∀ x₂ ∈ ball z r,
      |φ x₁ - φ x₂| ≤ L * ‖x₁ - x₂‖ := fun z hz ↦ by
    obtain ⟨L, hL_nn, U, hU, hLip⟩ := hφ z (hKO hz); obtain ⟨r, hr_pos, hr_sub⟩ :=
      Metric.mem_nhds_iff.1 hU
    exact ⟨L, hL_nn, r, hr_pos, fun x₁ hx₁ x₂ hx₂ ↦ hLip _ (hr_sub hx₁) _ (hr_sub hx₂)⟩
  let lip : E → ℝ := fun z ↦ if hz : z ∈ K then (hloc z hz).choose else 0
  let rad : E → ℝ := fun z ↦ if hz : z ∈ K then (hloc z hz).choose_spec.2.choose else 1
  obtain ⟨t, htK, ht_fin, hcov⟩ := hK_comp.elim_finite_subcover_image
    (fun z _ ↦ isOpen_ball (x := z) (ε := rad z)) fun z hz ↦ mem_biUnion hz <| mem_ball_self
      (by simp only [rad, hz, ↓reduceDIte]; exact (hloc z hz).choose_spec.2.choose_spec.1)
  have hnn : ∀ w, 0 ≤ lip w := fun w ↦ by
    by_cases hw : w ∈ K <;> simp only [lip, hw, ↓reduceDIte]
    exacts [(hloc w hw).choose_spec.1, le_rfl]
  refine ⟨∑ z ∈ ht_fin.toFinset, lip z, Finset.sum_nonneg fun z _ ↦ hnn z, fun x hx ζ hζ ↦ ?_⟩
  obtain ⟨z, hzt, hxz⟩ := mem_iUnion₂.1 (hcov hx); have hzK : z ∈ K := htK hzt
  exact (VariationalAnalysis.IsLocallyLipschitzWithAt.norm_le_of_mem_clarkeGradSubdiff
    ⟨hnn z, ball z (rad z), isOpen_ball.mem_nhds hxz, by
      simp only [lip, rad, hzK, ↓reduceDIte]; exact (hloc z hzK).choose_spec.2.choose_spec.2⟩
    hζ).trans (Finset.single_le_sum (fun w _ ↦ hnn w) (ht_fin.mem_toFinset.2 hzt))

/-- Strict Fréchet differentiability of the `x`-slice `x' ↦ a (x', y)` from continuous partial
gradients on an open set `O_X`. -/
theorem hasStrictFDerivAt_slice_fst {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {O_X : Set E} (hO_X : IsOpen O_X) {Y : Set F} {a : WithLp 2 (E × F) → ℝ}
    {gradAx : E → F → E} (ha_grad : ∀ x ∈ O_X, ∀ y ∈ Y,
      HasGradientAt (fun x' ↦ a (WithLp.toLp 2 (x', y))) (gradAx x y) x)
    (ha_cont : ∀ y ∈ Y, ContinuousOn (fun x' ↦ gradAx x' y) O_X) {x : E} (hx : x ∈ O_X)
    {y : F} (hy : y ∈ Y) :
    HasStrictFDerivAt (fun x' ↦ a (WithLp.toLp 2 (x', y))) (innerSL ℝ (gradAx x y)) x :=
  hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt (Eventually.mono (hO_X.mem_nhds hx)
    fun x' hx' ↦ (ha_grad x' hx' y hy).hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun _ ↦
      by simp [InnerProductSpace.toDual_apply_apply])) ((innerSL ℝ).continuous.continuousAt.comp
    ((ha_cont y hy x hx).continuousAt (hO_X.mem_nhds hx)))

/-- One-dimensional partial derivative of `b : WithLp 2 (ℝ × V) → ℝ` in its first argument. -/
theorem hasDerivAt_b_fst {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] {b : WithLp 2 (ℝ × V) → ℝ} {gradB1 : ℝ → V → ℝ} {gradB2 : ℝ → V → V}
    (hb_grad : ∀ u : ℝ, ∀ v : V,
      HasGradientAt b (WithLp.toLp 2 (gradB1 u v, gradB2 u v)) (WithLp.toLp 2 (u, v)))
    (u : ℝ) (v : V) : HasDerivAt (fun t : ℝ ↦ b (WithLp.toLp 2 (t, v))) (gradB1 u v) u := by
  let lift₁ : ℝ →L[ℝ] WithLp 2 (ℝ × V) := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ
    V).symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ ℝ V)
  have hpath : HasFDerivAt (fun t : ℝ ↦ WithLp.toLp 2 (t, v)) lift₁ u :=
    ((lift₁.hasFDerivAt (x := u)).add_const (WithLp.toLp 2 (0, v))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ WithLp.ofLp_injective 2 (Prod.ext (by simp [lift₁])
        (by simp [lift₁])))
  exact hasDerivAt_iff_hasFDerivAt.2 <| ((hb_grad u v).hasFDerivAt.comp u hpath).congr_fderiv
    (by ext; simp [lift₁, InnerProductSpace.toDual_apply_apply, WithLp.prod_inner_apply])

/-- Uniform norm bound and equicontinuity modulus for `gradB1` on compact neighborhoods of the
image `(p '' K) ×ˢ (q '' Y)`. -/
theorem gradB1_compact_box_bounds {E F U V : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {K : Set E} (hK_comp : IsCompact K) {Y : Set F} (hY_comp : IsCompact Y)
    {p : E → U} {q : F → V} (hp_cont : ContinuousOn p K) (hq_cont : ContinuousOn q Y)
    {gradB1 : U → V → U} (hb1_cont : Continuous (fun w : U × V ↦ gradB1 w.1 w.2))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C_b ≥ 0, ∃ r_b > 0, ∀ x ∈ K, ∀ y ∈ Y, ∀ u : U, ∀ v : V,
      dist u (p x) < 1 → dist v (q y) < 1 → ‖gradB1 u v‖ ≤ C_b ∧
        (dist u (p x) < r_b → dist v (q y) < r_b →
          dist (gradB1 u v) (gradB1 (p x) (q y)) < δ) := by
  obtain ⟨R_p, hRp⟩ := (hK_comp.image_of_continuousOn hp_cont).isBounded.subset_closedBall (0 : U)
  obtain ⟨R_q, hRq⟩ := (hY_comp.image_of_continuousOn hq_cont).isBounded.subset_closedBall (0 : V)
  let Box : Set (U × V) := closedBall 0 (max R_p 0 + 1) ×ˢ closedBall 0 (max R_q 0 + 1)
  have hBox_comp : IsCompact Box := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  obtain ⟨wm, _, hwm⟩ := hBox_comp.exists_isMaxOn ⟨(0, 0),
    mem_closedBall_self (by positivity), mem_closedBall_self (by positivity)⟩
    (continuous_norm.comp_continuousOn hb1_cont.continuousOn)
  obtain ⟨r_b, hrb_pos, hrb⟩ := Metric.uniformContinuousOn_iff.1
    (hBox_comp.uniformContinuousOn_of_continuous hb1_cont.continuousOn) δ hδ
  refine ⟨max ‖gradB1 wm.1 wm.2‖ 0, le_max_right _ _, r_b, hrb_pos, fun x hx y hy u v hu1 hv1 ↦ ?_⟩
  have hpx' : dist (p x) 0 ≤ max R_p 0 :=
    (mem_closedBall.1 (hRp ⟨x, hx, rfl⟩)).trans (le_max_left _ _)
  have hqy' : dist (q y) 0 ≤ max R_q 0 :=
    (mem_closedBall.1 (hRq ⟨y, hy, rfl⟩)).trans (le_max_left _ _)
  have hu : u ∈ closedBall (0 : U) (max R_p 0 + 1) :=
    mem_closedBall.2 (by linarith [dist_triangle u (p x) 0, hu1, hpx'])
  have hv : v ∈ closedBall (0 : V) (max R_q 0 + 1) :=
    mem_closedBall.2 (by linarith [dist_triangle v (q y) 0, hv1, hqy'])
  exact ⟨(hwm (show (u, v) ∈ Box from ⟨hu, hv⟩)).trans (le_max_left _ _),
    fun hur hvr ↦ hrb (u, v) ⟨hu, hv⟩ (p x, q y) ⟨mem_closedBall.2 (by linarith),
      mem_closedBall.2 (by linarith)⟩ (by rw [Prod.dist_eq]; exact max_lt hur hvr)⟩

/-- Positive lower bound for a positive function on a finite index type. -/
theorem finset_univ_inf_pos {ι : Type*} [Finite ι] (f : ι → ℝ) (hf : ∀ i, 0 < f i) :
    ∃ m > 0, ∀ i : ι, m ≤ f i := by
  classical
  have := Fintype.ofFinite ι
  by_cases hne : (Finset.univ : Finset ι).Nonempty
  · exact ⟨_, (Finset.lt_inf'_iff hne).2 fun i _ ↦ hf i,
      fun i ↦ Finset.inf'_le f (Finset.mem_univ i)⟩
  · exact ⟨1, zero_lt_one, fun i ↦ absurd ⟨i, Finset.mem_univ i⟩ hne⟩

/-- Euclidean distance bound from uniform coordinatewise bounds on `EuclideanSpace ℝ ι`. -/
theorem pi_dist_lt_of_comp_le {ι : Type*} [Fintype ι] {u v : EuclideanSpace ℝ ι} {B : ℝ}
    (hB : 0 < B) (h : ∀ i : ι, dist (u i) (v i) ≤ B / ((Fintype.card ι : ℝ) + 1)) :
    dist u v < B := by
  rw [EuclideanSpace.dist_eq]; set N : ℝ := (Fintype.card ι : ℝ) + 1
  have hN : 0 < N := by positivity
  have hsq : ∑ i : ι, dist (u i) (v i) ^ 2 ≤ (Fintype.card ι : ℝ) * (B / N) ^ 2 :=
    (Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ dist_nonneg (h i) 2).trans_eq (by simp)
  have hcard : (Fintype.card ι : ℝ) < N ^ 2 := by
    dsimp [N]; nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card ι)]
  refine (Real.sqrt_le_sqrt hsq).trans_lt ((Real.sqrt_lt' hB).2 ?_)
  rw [show (Fintype.card ι : ℝ) * (B / N) ^ 2 = ((Fintype.card ι : ℝ) / N ^ 2) * B ^ 2 by
    rw [div_pow]; ring]
  exact (mul_lt_mul_of_pos_right ((div_lt_one (sq_pos_of_pos hN)).2 hcard)
    (sq_pos_of_pos hB)).trans_eq (one_mul _)

/-- Bilinear norm estimate for `∑ i, (gμ i • dμ i - g i • ζ i)`. -/
theorem norm_sum_grad_error_lt {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] {ε C_b C_p : ℝ} (hε : 0 < ε) (hCb : 0 ≤ C_b) {C_i : ι → ℝ} (hCi : ∀ i, 0 ≤ C_i i)
    (hCp_eq : ∑ i : ι, C_i i = C_p) {gμ g : ι → ℝ} {dμ ζ : ι → E} (hgμ : ∀ i, |gμ i| ≤ C_b)
    (hd : ∀ i, dist (dμ i) (ζ i) ≤ ε / (2 * ((Fintype.card ι : ℝ) + 1) * (C_b + 1)))
    (hg : ∀ i, |gμ i - g i| ≤ ε / (2 * (((Fintype.card ι : ℝ) + 1) * C_p + 1)))
    (hζ : ∀ i, ‖ζ i‖ ≤ C_i i) : ‖∑ i : ι, (gμ i • dμ i - g i • ζ i)‖ < ε := by
  set N : ℝ := (Fintype.card ι : ℝ) + 1; have hN : 0 < N := by positivity
  have hCp_nn : 0 ≤ C_p := hCp_eq ▸ Finset.sum_nonneg fun i _ ↦ hCi i
  rw [show (∑ i : ι, (gμ i • dμ i - g i • ζ i)) = (∑ i : ι, gμ i • (dμ i - ζ i)) +
      ∑ i : ι, (gμ i - g i) • ζ i by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_sub, sub_smul]; abel]
  have ht1 : ‖∑ i : ι, gμ i • (dμ i - ζ i)‖ < ε / 2 := by
    have hcard : (Fintype.card ι : ℝ) * C_b < N * (C_b + 1) := by
      dsimp [N]; nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card ι)]
    calc ‖∑ i : ι, gμ i • (dμ i - ζ i)‖ ≤ ∑ i : ι, ‖gμ i • (dμ i - ζ i)‖ := norm_sum_le _ _
      _ ≤ ∑ _ : ι, C_b * (ε / (2 * N * (C_b + 1))) := Finset.sum_le_sum fun i _ ↦ by
          rw [norm_smul, Real.norm_eq_abs, ← dist_eq_norm]
          exact mul_le_mul (hgμ i) (hd i) dist_nonneg hCb
      _ = ((Fintype.card ι : ℝ) * C_b) * ε / (2 * (N * (C_b + 1))) := by simp; ring
      _ < (N * (C_b + 1)) * ε / (2 * (N * (C_b + 1))) :=
          div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hcard hε) (by positivity)
      _ = ε / 2 := by field_simp [hN.ne']
  have ht2 : ‖∑ i : ι, (gμ i - g i) • ζ i‖ < ε / 2 :=
    calc ‖∑ i : ι, (gμ i - g i) • ζ i‖ ≤ ∑ i : ι, ‖(gμ i - g i) • ζ i‖ := norm_sum_le _ _
      _ ≤ ∑ i : ι, (ε / (2 * (N * C_p + 1))) * C_i i := Finset.sum_le_sum fun i _ ↦ by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul (hg i) (hζ i) (norm_nonneg _) (by positivity)
      _ = (ε / (2 * (N * C_p + 1))) * C_p := by rw [← Finset.mul_sum, hCp_eq]
      _ < ε / 2 := by
        rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
        dsimp [N]; nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card ι)) hCp_nn, hε]
  linarith [norm_add_le (∑ i : ι, gμ i • (dμ i - ζ i)) (∑ i : ι, (gμ i - g i) • ζ i)]

end Papers.arxiv_2401_17852
