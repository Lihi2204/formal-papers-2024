module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Mushkarov, Nikolai Nikolov, Pascal J.
   Thomas, "Lipschitzness of the width and diameter functions of convex bodies in $\mathbb
   R^n$", arXiv:2406.12537, https://arxiv.org/abs/2406.12537. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_12537.RefinedWidthBounds

/-!
# Polytope Regular-Direction Orthogonal Decomposition Helpers for Diameter Refinement

Provides supporting polytope regular-direction orthogonal decomposition and sphere-avoidance lemmas
used in `RefinedConstants` (`main.tex`, Section 4.2, Proposition 16).

## Main declarations

* `Papers.arxiv_2406_12537.exists_mem_sphere_sdiff_iUnion_close_rc`: density on $S^{n-1}$ away
  from finitely many proper linear subspaces.
* `Papers.arxiv_2406_12537.exists_dirDiam_local_ortho_decomp_of_mem_polytopeDiamRegSet_rc`:
  local orthogonal decomposition of $d_K$ near a regular direction $u \in \mathcal{R}_K$ of a
  convex polytope $K$.

## Source correspondence

* `main.tex` (`arXiv:2406.12537`, Section 4.2, lines 736–747):
  supporting polytope approximation helpers for Proposition 16.

## Formalization Notes

None.
-/

public section

open Filter Metric Set Topology
open scoped Pointwise RealInnerProductSpace

namespace Papers.arxiv_2406_12537

section DiamRefinementHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma exists_mem_sphere_sdiff_iUnion_close_rc {ι : Type*} [Finite ι]
    (M : ι → Submodule ℝ E) (hM : ∀ i, M i ≠ ⊤)
    {u : E} (hu : u ∈ sphere (0 : E) 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ u' ∈ sphere (0 : E) 1 \ ⋃ i, (M i : Set E), ‖u' - u‖ < δ := by
  classical
  cases nonempty_fintype ι
  have hdense : Dense ((⋃ i, (M i : Set E))ᶜ) := by
    rw [Metric.dense_iff]
    intro x r hr
    suffices h : ∀ S : Finset ι, ∀ y : E, ∀ ε > 0,
        ∃ z ∈ Metric.ball y ε, ∀ i ∈ S, z ∉ M i by
      obtain ⟨z, hz_ball, hz_not⟩ := h Finset.univ x r hr
      refine ⟨z, hz_ball, ?_⟩
      simp only [mem_compl_iff, mem_iUnion, SetLike.mem_coe, not_exists]
      exact fun i ↦ hz_not i (Finset.mem_univ i)
    intro S
    induction S using Finset.induction_on with
    | empty => intro y ε hε; exact ⟨y, Metric.mem_ball_self hε, fun _ hi ↦ by simp at hi⟩
    | @insert a S _ ih =>
      intro y ε hε
      obtain ⟨z₁, hz₁_ball, hz₁_not⟩ := ih y (ε / 2) (half_pos hε)
      by_cases hza : z₁ ∈ M a
      · obtain ⟨w, hw⟩ : ∃ w : E, w ∉ M a := by
          by_contra hall; push Not at hall
          exact hM a (eq_top_iff.mpr fun w _ ↦ hall w)
        have hw_ne : w ≠ 0 := fun h0 ↦ hw (h0 ▸ (M a).zero_mem)
        have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
        let r₀ : ℝ := ε / (4 * ‖w‖)
        have hr₀ : 0 < r₀ := div_pos hε (by positivity)
        let bad : ι → Set ℝ := fun i ↦ {s : ℝ | z₁ + s • w ∈ M i}
        have hbad_fin : ∀ i ∈ S, (bad i).Finite := by
          intro i hiS
          refine Set.Subsingleton.finite fun s₁ hs₁ s₂ hs₂ ↦ ?_
          by_contra hne
          have hsw : (s₁ - s₂) • w ∈ M i := by
            have heq : (s₁ - s₂) • w = (z₁ + s₁ • w) - (z₁ + s₂ • w) := by module
            rw [heq]; exact (M i).sub_mem hs₁ hs₂
          have hwM : w ∈ M i := by
            have := (M i).smul_mem (s₁ - s₂)⁻¹ hsw
            rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul] at this
          exact hz₁_not i hiS (by
            simpa [add_sub_cancel_right] using (M i).sub_mem hs₁ ((M i).smul_mem s₁ hwM))
        obtain ⟨t, ht_Ioo, ht_not⟩ :=
          ((Set.Ioo_infinite hr₀).sdiff (S.finite_toSet.biUnion hbad_fin)).nonempty
        simp only [mem_iUnion, exists_prop, not_exists, not_and] at ht_not
        refine ⟨z₁ + t • w, ?_, fun i hi ↦ ?_⟩
        · rw [Metric.mem_ball] at hz₁_ball ⊢
          calc dist (z₁ + t • w) y ≤ dist (z₁ + t • w) z₁ + dist z₁ y := dist_triangle _ _ _
            _ = t * ‖w‖ + dist z₁ y := by
                rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_Ioo.1.le]
            _ < r₀ * ‖w‖ + dist z₁ y := by gcongr; exact ht_Ioo.2
            _ = ε / 4 + dist z₁ y := by dsimp [r₀]; field_simp [hw_pos.ne']
            _ < ε := by linarith
        · rcases Finset.mem_insert.mp hi with hi_eq | hiS
          · rw [hi_eq]
            intro hmem
            have htw : t • w ∈ M a := by
              simpa [add_sub_cancel_left] using (M a).sub_mem hmem hza
            have hw_mem : w ∈ M a := by
              have := (M a).smul_mem t⁻¹ htw
              rwa [smul_smul, inv_mul_cancel₀ ht_Ioo.1.ne', one_smul] at this
            exact hw hw_mem
          · exact ht_not i hiS
      · refine ⟨z₁, ?_, fun i hi ↦ ?_⟩
        · rw [Metric.mem_ball] at hz₁_ball ⊢; linarith
        · rcases Finset.mem_insert.mp hi with rfl | hiS
          · exact hza
          · exact hz₁_not i hiS
  let r : ℝ := min (δ / 3) (1 / 2)
  have hr : 0 < r := lt_min (by positivity) (by norm_num)
  obtain ⟨x, hx_ball, hx_compl⟩ := Metric.dense_iff.mp hdense u r hr
  rw [Metric.mem_ball, dist_eq_norm] at hx_ball
  have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
  have hx_ge : 1 / 2 ≤ ‖x‖ := by
    have htri : ‖u‖ ≤ ‖x - u‖ + ‖x‖ := by
      have h := norm_add_le (u - x) x
      rw [sub_add_cancel, norm_sub_rev u x] at h
      exact h
    linarith [min_le_right (δ / 3) (1 / 2 : ℝ)]
  have hx_pos : 0 < ‖x‖ := by linarith
  let u' : E := ‖x‖⁻¹ • x
  have hu'_norm : ‖u'‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le), inv_mul_cancel₀ hx_pos.ne']
  have hu'_not : u' ∉ ⋃ i, (M i : Set E) := by
    simp only [mem_compl_iff, mem_iUnion, SetLike.mem_coe, not_exists] at hx_compl ⊢
    intro i hmem
    have hx_mem : x ∈ M i := by
      have := (M i).smul_mem ‖x‖ hmem
      rwa [smul_smul, mul_inv_cancel₀ hx_pos.ne', one_smul] at this
    exact hx_compl i hx_mem
  have hnorm_diff : |‖x‖ - 1| ≤ ‖x - u‖ := by simpa [hu_norm] using abs_norm_sub_norm_le x u
  have hu'_dist : ‖u' - u‖ < δ := by
    have hdecomp : u' - u = (x - u) + (‖x‖⁻¹ - 1) • x := by
      dsimp [u']; rw [sub_smul, one_smul]; abel
    have hsmul_norm : ‖(‖x‖⁻¹ - 1) • x‖ = |1 - ‖x‖| := by
      rw [norm_smul, Real.norm_eq_abs]
      calc |‖x‖⁻¹ - 1| * ‖x‖ = |‖x‖⁻¹ - 1| * |‖x‖| := by rw [abs_of_pos hx_pos]
        _ = |(‖x‖⁻¹ - 1) * ‖x‖| := (abs_mul _ _).symm
        _ = |1 - ‖x‖| := by congr 1; field_simp [hx_pos.ne']
    calc ‖u' - u‖ ≤ ‖x - u‖ + ‖(‖x‖⁻¹ - 1) • x‖ := by rw [hdecomp]; exact norm_add_le _ _
      _ = ‖x - u‖ + |‖x‖ - 1| := by rw [hsmul_norm, abs_sub_comm]
      _ ≤ 2 * ‖x - u‖ := by linarith
      _ < 2 * (δ / 3) := by linarith [min_le_left (δ / 3) (1 / 2 : ℝ)]
      _ < δ := by linarith
  exact ⟨u', ⟨mem_sphere_zero_iff_norm.mpr hu'_norm, hu'_not⟩, hu'_dist⟩

lemma exists_dirDiam_local_ortho_decomp_of_mem_polytopeDiamRegSet_rc
    [FiniteDimensional ℝ E] [Nontrivial E]
    {K : ConvexBody E} (hP : Convex.IsPolytope (K : Set E))
    (hK : (interior (K : Set E)).Nonempty) {u : E} (hu : u ∈ polytopeDiamRegSet K) :
    ∃ A B v z : E, ∃ c : ℝ,
      A ∈ K ∧ B ∈ K ∧
      B - A = dirDiam K u • u ∧
      v ∈ sphere (0 : E) 1 ∧
      inner ℝ B v = K.innerSupportFun v ∧
      inner ℝ A (-v) = K.innerSupportFun (-v) ∧
      0 < inner ℝ (B - A) v ∧
      inner ℝ z u = 0 ∧
      let d_tilde := inner ℝ (B - A) v
      let g := fun w : E ↦ dirDiam K w / Real.sqrt (dirDiam K u)
      ContinuousWithinAt g (sphere (0 : E) 1) u ∧
      (∀ w ∈ sphere (0 : E) 1, 0 ≤ g w) ∧
      g u ^ 2 * ‖z‖ =
        (dirDiam K u / d_tilde) * Real.sqrt (dirDiam K u ^ 2 - d_tilde ^ 2) ∧
      g u ^ 2 * ‖z‖ ≤ diamLipConst K ∧
      ∀ᶠ p : E × E in nhdsWithin (u, u) (sphere (0 : E) 1 ×ˢ sphere (0 : E) 1),
        |dirDiam K p.1 - dirDiam K p.2| = g p.1 * g p.2 * |inner ℝ (z + c • u) (p.1 - p.2)| := by
  classical
  have hu_sph : u ∈ sphere (0 : E) 1 := (mem_polytopeDiamRegSet_iff.mp hu).1
  have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu_sph
  have hu_ne : u ≠ 0 := fun h ↦ by simp [h] at hu_norm
  have hd_pos : 0 < dirDiam K u := dirDiam_pos_of_nonempty_interior hK hu_sph
  obtain ⟨A, B, hAK, hBK, hBA, hinf, hu_not_sup, hfin_sup⟩ :=
    exists_good_diametralChord_of_mem_polytopeDiamRegSet hP hK hu
  let F₁ : Set E := Convex.minimalFace (K : Set E) A
  let F₂ : Set E := Convex.minimalFace (K : Set E) B
  let W₁ : Submodule ℝ E := vectorSpan ℝ F₁
  let W₂ : Submodule ℝ E := vectorSpan ℝ F₂
  let φ : W₁ × W₂ × ℝ →ₗ[ℝ] E :=
    { toFun := fun p ↦ p.2.2 • u + (p.1 : E) - (p.2.1 : E)
      map_add' := fun p q ↦ by dsimp; module
      map_smul' := fun r p ↦ by dsimp; module }
  have hφ_inj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨w₁, w₂, t⟩ hp
    rw [LinearMap.mem_ker] at hp
    dsimp [φ] at hp
    have htu : t • u = (w₂ : E) - (w₁ : E) := by
      have h1 := congrArg (· + ((w₂ : E) - (w₁ : E))) hp
      rw [zero_add] at h1
      calc t • u = t • u + (w₁ : E) - (w₂ : E) + ((w₂ : E) - (w₁ : E)) := by module
        _ = (w₂ : E) - (w₁ : E) := h1
    have ht0 : t = 0 := by
      by_contra ht
      apply hu_not_sup
      have hmem : t • u ∈ W₁ ⊔ W₂ :=
        htu ▸ (W₁ ⊔ W₂).sub_mem (Submodule.mem_sup_right w₂.2) (Submodule.mem_sup_left w₁.2)
      simpa [inv_smul_smul₀ ht] using (W₁ ⊔ W₂).smul_mem t⁻¹ hmem
    subst ht0
    rw [zero_smul, zero_add, sub_eq_zero] at hp
    have hw12 : (w₁ : E) ∈ W₁ ⊓ W₂ := Submodule.mem_inf.mpr ⟨w₁.2, hp ▸ w₂.2⟩
    rw [hinf, Submodule.mem_bot] at hw12
    ext
    · exact hw12
    · exact hp.symm.trans hw12
    · rfl
  have hφ_fin : Module.finrank ℝ (W₁ × W₂ × ℝ) = Module.finrank ℝ E := by
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self]
    have hsup_inf := Submodule.finrank_sup_add_finrank_inf_eq W₁ W₂
    rw [hinf, finrank_bot, add_zero] at hsup_inf
    dsimp [W₁, W₂, F₁, F₂] at hsup_inf ⊢
    omega
  let Φ : (W₁ × W₂ × ℝ) ≃ₗ[ℝ] E :=
    LinearEquiv.ofBijective φ
      ⟨hφ_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hφ_fin).mp hφ_inj⟩
  have hΦ_cont : Continuous Φ.symm := Φ.symm.toContinuousLinearEquiv.continuous
  have hΦ_u : Φ.symm u = (0, 0, 1) :=
    Φ.injective (by
      rw [Φ.apply_symm_apply]
      change u = φ (0, 0, 1)
      simp [φ])
  let w₁_of : E → W₁ := fun w ↦ (Φ.symm w).1
  let w₂_of : E → W₂ := fun w ↦ (Φ.symm w).2.1
  let t_of : E → ℝ := fun w ↦ (Φ.symm w).2.2
  have hw_decomp : ∀ w : E, t_of w • u + (w₁_of w : E) - (w₂_of w : E) = w := fun w ↦ by
    have h := Φ.apply_symm_apply w
    change φ (Φ.symm w) = w at h
    exact h
  have hv_ex : ∃ v ∈ sphere (0 : E) 1,
      (∀ w₁ ∈ W₁, inner ℝ w₁ v = 0) ∧
      (∀ w₂ ∈ W₂, inner ℝ w₂ v = 0) ∧
      0 < inner ℝ u v := by
    let W : Submodule ℝ E := (W₁ ⊔ W₂ : Submodule ℝ E)
    have hW_orth_pos : 0 < Module.finrank ℝ Wᗮ := by
      have h1 := Submodule.finrank_add_finrank_orthogonal W
      dsimp [W, W₁, W₂, F₁, F₂] at h1
      linarith [h1, hfin_sup]
    have : Nontrivial Wᗮ := Module.nontrivial_of_finrank_pos hW_orth_pos
    obtain ⟨v₀, hv₀_ne⟩ := exists_ne (0 : Wᗮ)
    have hv₀E_ne : (v₀ : E) ≠ 0 := fun h ↦ hv₀_ne (Subtype.ext h)
    have hv₀_orth : ∀ w ∈ W, inner ℝ w (v₀ : E) = 0 := fun w hw ↦
      (Submodule.mem_orthogonal W (v₀ : E)).mp v₀.2 w hw
    have huv₀_ne : inner ℝ u (v₀ : E) ≠ 0 := by
      intro h0
      apply hu_not_sup
      have hW_eq : W = (ℝ ∙ (v₀ : E))ᗮ := by
        refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
        · intro w hw
          rw [Submodule.mem_orthogonal]
          intro z hz
          obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hz
          rw [real_inner_smul_left, real_inner_comm w (v₀ : E), hv₀_orth w hw, mul_zero]
        · have h1 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ (v₀ : E))
          rw [finrank_span_singleton hv₀E_ne] at h1
          dsimp [W, W₁, W₂, F₁, F₂]
          omega
      have hu_mem_W : u ∈ W := by
        rw [hW_eq, Submodule.mem_orthogonal]
        intro z hz
        obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hz
        rw [real_inner_smul_left, real_inner_comm u (v₀ : E), h0, mul_zero]
      exact hu_mem_W
    let sgn : ℝ := if 0 < inner ℝ u (v₀ : E) then ‖(v₀ : E)‖⁻¹ else -‖(v₀ : E)‖⁻¹
    let v : E := sgn • (v₀ : E)
    have hv₀_norm_pos : 0 < ‖(v₀ : E)‖ := norm_pos_iff.mpr hv₀E_ne
    have hv_sph : v ∈ sphere (0 : E) 1 := by
      rw [mem_sphere_zero_iff_norm]
      dsimp [v, sgn]
      split_ifs
      · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv₀_norm_pos.le),
          inv_mul_cancel₀ hv₀_norm_pos.ne']
      · rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (inv_pos.mpr hv₀_norm_pos),
          inv_mul_cancel₀ hv₀_norm_pos.ne']
    have hv_W : ∀ w ∈ W, inner ℝ w v = 0 := fun w hw ↦ by
      dsimp [v]; rw [real_inner_smul_right, hv₀_orth w hw, mul_zero]
    refine ⟨v, hv_sph,
      fun w₁ hw₁ ↦ hv_W w₁ (Submodule.mem_sup_left hw₁),
      fun w₂ hw₂ ↦ hv_W w₂ (Submodule.mem_sup_right hw₂), ?_⟩
    dsimp [v, sgn]
    split_ifs with hpos
    · rw [real_inner_smul_right]
      exact mul_pos (inv_pos.mpr hv₀_norm_pos) hpos
    · push Not at hpos
      have hneg : inner ℝ u (v₀ : E) < 0 := lt_of_le_of_ne hpos huv₀_ne
      rw [real_inner_smul_right]
      exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr (inv_pos.mpr hv₀_norm_pos)) hneg
  obtain ⟨v, hv_sph, hv_W₁, hv_W₂, huv_pos⟩ := hv_ex
  have hv_norm : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp hv_sph
  let d_tilde : ℝ := inner ℝ (B - A) v
  have hdt_eq_mul : d_tilde = dirDiam K u * inner ℝ u v := by
    dsimp [d_tilde]; rw [hBA, real_inner_smul_left]
  have hd_tilde_pos : 0 < d_tilde := by
    rw [hdt_eq_mul]; exact mul_pos hd_pos huv_pos
  have hvA : inner ℝ A (-v) = K.innerSupportFun (-v) := by
    refine le_antisymm (K.inner_le_innerSupportFun (-v) hAK) ?_
    by_contra hlt
    push Not at hlt
    rw [K.innerSupportFun_def] at hlt
    obtain ⟨_, ⟨x, hxK, rfl⟩, hx_gt⟩ := (lt_csSup_iff
      (K.isCompact.image (continuous_id.inner continuous_const)).bddAbove
      (K.nonempty.image _)).mp hlt
    simp only [inner_neg_right] at hx_gt
    let t : ℝ := t_of (x - A)
    let w₁ : W₁ := w₁_of (x - A)
    let w₂ : W₂ := w₂_of (x - A)
    have hxA_decomp : t • u + (w₁ : E) - (w₂ : E) = x - A := hw_decomp (x - A)
    have ht_neg : t < 0 := by
      have h1 : inner ℝ (x - A) v = t * inner ℝ u v := by
        rw [← hxA_decomp, inner_sub_left, inner_add_left, real_inner_smul_left,
          hv_W₁ _ w₁.2, hv_W₂ _ w₂.2]
        ring
      rw [inner_sub_left] at h1
      nlinarith
    obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.eventually_nhds_iff.mp
      (eventually_add_smul_mem_of_mem_intrinsicInterior
        (Convex.mem_intrinsicInterior_minimalFace hP hAK) (W₁.neg_mem w₁.2))
    obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.eventually_nhds_iff.mp
      (eventually_add_smul_mem_of_mem_intrinsicInterior
        (Convex.mem_intrinsicInterior_minimalFace hP hBK) (W₂.neg_mem w₂.2))
    let ε : ℝ := min (min (δ₁ / 2) (δ₂ / 2)) (1 / 2)
    have hε_pos : 0 < ε := lt_min (lt_min (half_pos hδ₁) (half_pos hδ₂)) (by norm_num)
    have hε_lt1 : ε < 1 := (min_le_right _ _).trans_lt (by norm_num)
    have hA' : A - ε • (w₁ : E) ∈ F₁ := by
      have h1 := hball₁ (y := ε) (by
        rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]
        exact (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ₁)))
      rw [sub_eq_add_neg, ← smul_neg]
      exact h1
    have hB' : B - ε • (w₂ : E) ∈ F₂ := by
      have h1 := hball₂ (y := ε) (by
        rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]
        exact (min_le_left _ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ₂)))
      rw [sub_eq_add_neg, ← smul_neg]
      exact h1
    have hseg : (1 - ε) • A + ε • x ∈ (K : Set E) :=
      K.convex hAK hxK (sub_nonneg.mpr hε_lt1.le) hε_pos.le (sub_add_cancel 1 ε)
    have hP₁ : (1 / 2 : ℝ) • ((1 - ε) • A + ε • x) + (1 / 2 : ℝ) • (A - ε • (w₁ : E)) ∈
        (K : Set E) :=
      K.convex hseg ((Convex.isFace_minimalFace hP hAK).subset hA') (by norm_num) (by norm_num)
        (by norm_num)
    have hP₂ : (1 / 2 : ℝ) • B + (1 / 2 : ℝ) • (B - ε • (w₂ : E)) ∈ (K : Set E) :=
      K.convex hBK ((Convex.isFace_minimalFace hP hBK).subset hB') (by norm_num) (by norm_num)
        (by norm_num)
    have hP_diff :
        ((1 / 2 : ℝ) • B + (1 / 2 : ℝ) • (B - ε • (w₂ : E))) -
        ((1 / 2 : ℝ) • ((1 - ε) • A + ε • x) + (1 / 2 : ℝ) • (A - ε • (w₁ : E))) =
        (dirDiam K u - ε * t / 2) • u := by
      have hx_eq : (1 - ε) • A + ε • x = A + ε • (x - A) := by module
      have hcomb_eq :
          ((1 / 2 : ℝ) • B + (1 / 2 : ℝ) • (B - ε • (w₂ : E))) -
          ((1 / 2 : ℝ) • (A + ε • (t • u + (w₁ : E) - (w₂ : E))) +
            (1 / 2 : ℝ) • (A - ε • (w₁ : E))) =
          (B - A) - (ε * t / 2) • u := by module
      rw [hx_eq, ← hxA_decomp, hcomb_eq, hBA]
      module
    have hle := le_dirDiam_of_mem (t := dirDiam K u - ε * t / 2) hu_ne (by nlinarith) hP₁
      (by
        have hsum :
            ((1 / 2 : ℝ) • ((1 - ε) • A + ε • x) + (1 / 2 : ℝ) • (A - ε • (w₁ : E))) +
            (dirDiam K u - ε * t / 2) • u =
            (1 / 2 : ℝ) • B + (1 / 2 : ℝ) • (B - ε • (w₂ : E)) := by
          rw [← hP_diff]; abel
        rw [hsum]; exact hP₂)
    nlinarith
  have hvB : inner ℝ B v = K.innerSupportFun v := by
    refine le_antisymm (K.inner_le_innerSupportFun v hBK) ?_
    by_contra hlt
    push Not at hlt
    rw [K.innerSupportFun_def] at hlt
    obtain ⟨_, ⟨y, hyK, rfl⟩, hy_gt⟩ := (lt_csSup_iff
      (K.isCompact.image (continuous_id.inner continuous_const)).bddAbove
      (K.nonempty.image _)).mp hlt
    let t : ℝ := t_of (y - B)
    let w₁ : W₁ := w₁_of (y - B)
    let w₂ : W₂ := w₂_of (y - B)
    have hyB_decomp : t • u + (w₁ : E) - (w₂ : E) = y - B := hw_decomp (y - B)
    have ht_pos : 0 < t := by
      have h1 : inner ℝ (y - B) v = t * inner ℝ u v := by
        rw [← hyB_decomp, inner_sub_left, inner_add_left, real_inner_smul_left,
          hv_W₁ _ w₁.2, hv_W₂ _ w₂.2]
        ring
      rw [inner_sub_left] at h1
      nlinarith
    obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.eventually_nhds_iff.mp
      (eventually_add_smul_mem_of_mem_intrinsicInterior
        (Convex.mem_intrinsicInterior_minimalFace hP hAK) w₁.2)
    obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.eventually_nhds_iff.mp
      (eventually_add_smul_mem_of_mem_intrinsicInterior
        (Convex.mem_intrinsicInterior_minimalFace hP hBK) w₂.2)
    let ε : ℝ := min (min (δ₁ / 2) (δ₂ / 2)) (1 / 2)
    have hε_pos : 0 < ε := lt_min (lt_min (half_pos hδ₁) (half_pos hδ₂)) (by norm_num)
    have hε_lt1 : ε < 1 := (min_le_right _ _).trans_lt (by norm_num)
    have hA' : A + ε • (w₁ : E) ∈ F₁ :=
      hball₁ (y := ε) (by
        rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]
        exact (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ₁)))
    have hB' : B + ε • (w₂ : E) ∈ F₂ :=
      hball₂ (y := ε) (by
        rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]
        exact (min_le_left _ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ₂)))
    have hseg : (1 - ε) • B + ε • y ∈ (K : Set E) :=
      K.convex hBK hyK (sub_nonneg.mpr hε_lt1.le) hε_pos.le (sub_add_cancel 1 ε)
    have hQ₁ : (1 / 2 : ℝ) • A + (1 / 2 : ℝ) • (A + ε • (w₁ : E)) ∈ (K : Set E) :=
      K.convex hAK ((Convex.isFace_minimalFace hP hAK).subset hA') (by norm_num) (by norm_num)
        (by norm_num)
    have hQ₂ : (1 / 2 : ℝ) • ((1 - ε) • B + ε • y) + (1 / 2 : ℝ) • (B + ε • (w₂ : E)) ∈
        (K : Set E) :=
      K.convex hseg ((Convex.isFace_minimalFace hP hBK).subset hB') (by norm_num) (by norm_num)
        (by norm_num)
    have hQ_diff :
        ((1 / 2 : ℝ) • ((1 - ε) • B + ε • y) + (1 / 2 : ℝ) • (B + ε • (w₂ : E))) -
        ((1 / 2 : ℝ) • A + (1 / 2 : ℝ) • (A + ε • (w₁ : E))) =
        (dirDiam K u + ε * t / 2) • u := by
      have hy_eq : (1 - ε) • B + ε • y = B + ε • (y - B) := by module
      have hcomb_eq :
          ((1 / 2 : ℝ) • (B + ε • (t • u + (w₁ : E) - (w₂ : E))) +
            (1 / 2 : ℝ) • (B + ε • (w₂ : E))) -
          ((1 / 2 : ℝ) • A + (1 / 2 : ℝ) • (A + ε • (w₁ : E))) =
          (B - A) + (ε * t / 2) • u := by module
      rw [hy_eq, ← hyB_decomp, hcomb_eq, hBA]
      module
    have hle := le_dirDiam_of_mem (t := dirDiam K u + ε * t / 2) hu_ne (by nlinarith) hQ₁
      (by
        have hsum :
            ((1 / 2 : ℝ) • A + (1 / 2 : ℝ) • (A + ε • (w₁ : E))) +
            (dirDiam K u + ε * t / 2) • u =
            (1 / 2 : ℝ) • ((1 - ε) • B + ε • y) + (1 / 2 : ℝ) • (B + ε • (w₂ : E)) := by
          rw [← hQ_diff]; abel
        rw [hsum]; exact hQ₂)
    nlinarith
  have hw_v_eq : dirWidth K v = d_tilde := by
    rw [dirWidth_def, K.innerWidth_def, ← hvB, ← hvA, inner_neg_right]
    dsimp [d_tilde]; rw [inner_sub_left]; ring
  have hthick_le_dt : thickness K ≤ d_tilde := by
    rw [← hw_v_eq]
    exact thickness_le_dirWidth K hv_sph
  have hdt_le_d : d_tilde ≤ dirDiam K u := by
    calc d_tilde = dirDiam K u * inner ℝ u v := hdt_eq_mul
      _ ≤ dirDiam K u * (‖u‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_left (real_inner_le_norm u v) hd_pos.le
      _ = dirDiam K u := by rw [hu_norm, hv_norm, mul_one, mul_one]
  have ht_cont : Continuous t_of := continuous_snd.snd.comp hΦ_cont
  have hw₁_cont : Continuous (fun w : E ↦ (w₁_of w : E)) :=
    continuous_subtype_val.comp (continuous_fst.comp hΦ_cont)
  have hw₂_cont : Continuous (fun w : E ↦ (w₂_of w : E)) :=
    continuous_subtype_val.comp (continuous_snd.fst.comp hΦ_cont)
  have ht_u : t_of u = 1 := by simp [t_of, hΦ_u]
  have hw₁_u : (w₁_of u : E) = 0 := by simp [w₁_of, hΦ_u]
  have hw₂_u : (w₂_of u : E) = 0 := by simp [w₂_of, hΦ_u]
  let A_of : E → E := fun w ↦ A - (dirDiam K u / t_of w) • (w₁_of w : E)
  let B_of : E → E := fun w ↦ B - (dirDiam K u / t_of w) • (w₂_of w : E)
  have ht_pos_nhds : ∀ᶠ w in nhds u, 0 < t_of w :=
    (ht_cont.continuousAt (x := u)).eventually (by rw [ht_u]; exact Ioi_mem_nhds zero_lt_one)
  have hA_contAt : ContinuousAt A_of u := by
    dsimp [A_of]
    refine continuousAt_const.sub ((continuousAt_const.div ht_cont.continuousAt ?_).smul
      hw₁_cont.continuousAt)
    rw [ht_u]; exact one_ne_zero
  have hB_contAt : ContinuousAt B_of u := by
    dsimp [B_of]
    refine continuousAt_const.sub ((continuousAt_const.div ht_cont.continuousAt ?_).smul
      hw₂_cont.continuousAt)
    rw [ht_u]; exact one_ne_zero
  have hA_u : A_of u = A := by simp [A_of, ht_u, hw₁_u]
  have hB_u : B_of u = B := by simp [B_of, ht_u, hw₂_u]
  have hev_F₁ : ∀ᶠ w in nhds u, A_of w ∈ F₁ :=
    eventually_mem_of_continuousAt_of_mem_intrinsicInterior
      (Convex.mem_intrinsicInterior_minimalFace hP hAK) hA_contAt hA_u fun w ↦ by
        rw [show A_of w = (-(dirDiam K u / t_of w)) • (w₁_of w : E) + A by
          dsimp [A_of]; rw [neg_smul, sub_eq_add_neg, add_comm]]
        exact AffineSubspace.vadd_mem_of_mem_direction
          ((direction_affineSpan ℝ F₁).symm ▸ W₁.smul_mem _ (w₁_of w).2)
          (subset_affineSpan ℝ F₁ (Convex.mem_minimalFace (K : Set E) A))
  have hev_F₂ : ∀ᶠ w in nhds u, B_of w ∈ F₂ :=
    eventually_mem_of_continuousAt_of_mem_intrinsicInterior
      (Convex.mem_intrinsicInterior_minimalFace hP hBK) hB_contAt hB_u fun w ↦ by
        rw [show B_of w = (-(dirDiam K u / t_of w)) • (w₂_of w : E) + B by
          dsimp [B_of]; rw [neg_smul, sub_eq_add_neg, add_comm]]
        exact AffineSubspace.vadd_mem_of_mem_direction
          ((direction_affineSpan ℝ F₂).symm ▸ W₂.smul_mem _ (w₂_of w).2)
          (subset_affineSpan ℝ F₂ (Convex.mem_minimalFace (K : Set E) B))
  have hd_near : ∀ᶠ w in nhdsWithin u (sphere (0 : E) 1),
      dirDiam K w * inner ℝ w v = d_tilde := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (ht_pos_nhds.and (hev_F₁.and hev_F₂))] with w hw_sph ⟨ht_w, hAw, hBw⟩
    have hw_norm : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw_sph
    have hw_ne : w ≠ 0 := fun h ↦ by simp [h] at hw_norm
    have hAwK : A_of w ∈ (K : Set E) := (Convex.isFace_minimalFace hP hAK).subset hAw
    have hBwK : B_of w ∈ (K : Set E) := (Convex.isFace_minimalFace hP hBK).subset hBw
    have hBA_w : B_of w - A_of w = (dirDiam K u / t_of w) • w := by
      dsimp [A_of, B_of]
      have h1 : (B - (dirDiam K u / t_of w) • (w₂_of w : E)) -
          (A - (dirDiam K u / t_of w) • (w₁_of w : E)) =
          (B - A) + (dirDiam K u / t_of w) • ((w₁_of w : E) - (w₂_of w : E)) := by module
      rw [h1, hBA]
      have h2 : (dirDiam K u / t_of w) • (t_of w • u) = dirDiam K u • u := by
        rw [smul_smul, div_mul_cancel₀ _ ht_w.ne']
      rw [← h2, ← smul_add]
      congr 1
      have h3 := hw_decomp w
      calc t_of w • u + ((w₁_of w : E) - (w₂_of w : E))
          = t_of w • u + (w₁_of w : E) - (w₂_of w : E) := by module
        _ = w := h3
    have hinner_Aw : inner ℝ (A_of w) v = inner ℝ A v := by
      have h0 : inner ℝ (A_of w - A) v = 0 := by
        rw [show A_of w - A = -(dirDiam K u / t_of w) • (w₁_of w : E) by
          dsimp [A_of]; module, real_inner_smul_left, hv_W₁ _ (w₁_of w).2, mul_zero]
      rw [inner_sub_left] at h0; linarith
    have hinner_Bw : inner ℝ (B_of w) v = inner ℝ B v := by
      have h0 : inner ℝ (B_of w - B) v = 0 := by
        rw [show B_of w - B = -(dirDiam K u / t_of w) • (w₂_of w : E) by
          dsimp [B_of]; module, real_inner_smul_left, hv_W₂ _ (w₂_of w).2, mul_zero]
      rw [inner_sub_left] at h0; linarith
    have hinner_BAw : inner ℝ (B_of w - A_of w) v = d_tilde := by
      rw [inner_sub_left, hinner_Bw, hinner_Aw, ← inner_sub_left]
    have hmul_eq : (dirDiam K u / t_of w) * inner ℝ w v = d_tilde := by
      rw [← hinner_BAw, hBA_w, real_inner_smul_left]
    have hratio_pos : 0 < dirDiam K u / t_of w := div_pos hd_pos ht_w
    have hwv_pos : 0 < inner ℝ w v := pos_of_mul_pos_right (hmul_eq ▸ hd_tilde_pos) hratio_pos.le
    have hd_eq_ratio : dirDiam K w = dirDiam K u / t_of w := by
      refine le_antisymm ?_ ?_
      · rw [dirDiam_def]
        refine csSup_le ⟨0, le_rfl, A_of w, hAwK, by simpa using hAwK⟩ ?_
        rintro r ⟨_, x, hx, hxr⟩
        have h1 : inner ℝ (x + r • w) v ≤ inner ℝ B v :=
          hvB ▸ K.inner_le_innerSupportFun v hxr
        have h2 : inner ℝ x (-v) ≤ inner ℝ A (-v) :=
          hvA ▸ K.inner_le_innerSupportFun (-v) hx
        rw [inner_add_left, real_inner_smul_left] at h1
        simp only [inner_neg_right] at h2
        have h3 : r * inner ℝ w v ≤ d_tilde := by
          dsimp [d_tilde]; rw [inner_sub_left]; linarith
        rw [← hmul_eq] at h3
        exact le_of_mul_le_mul_right h3 hwv_pos
      · refine le_dirDiam_of_mem hw_ne hratio_pos.le hAwK ?_
        have hsum : A_of w + (dirDiam K u / t_of w) • w = B_of w := by
          rw [← hBA_w]; abel
        rwa [hsum]
    rwa [hd_eq_ratio]
  let z : E := (dirDiam K u / d_tilde) • v - u
  have hzu : inner ℝ z u = 0 := by
    dsimp [z]
    rw [inner_sub_left, real_inner_smul_left, real_inner_comm u v,
      real_inner_self_eq_norm_sq, hu_norm, one_pow, hdt_eq_mul]
    have huv_ne : inner ℝ u v ≠ 0 := fun h0 ↦ by
      rw [h0, mul_zero] at hdt_eq_mul; linarith
    field_simp [hd_pos.ne', huv_ne]
    ring
  have hz_norm : ‖z‖ = Real.sqrt (dirDiam K u ^ 2 - d_tilde ^ 2) / d_tilde := by
    have hzu_sum : z + u = (dirDiam K u / d_tilde) • v := sub_add_cancel _ _
    have hpyth : ‖(dirDiam K u / d_tilde) • v‖ ^ 2 = ‖z‖ ^ 2 + 1 := by
      have horth : inner ℝ z u = 0 := hzu
      rw [← hzu_sum, norm_add_sq_real, horth, hu_norm]
      ring
    have hv_len : ‖(dirDiam K u / d_tilde) • v‖ = dirDiam K u / d_tilde := by
      rw [norm_smul, hv_norm, mul_one, Real.norm_of_nonneg (div_nonneg hd_pos.le hd_tilde_pos.le)]
    rw [hv_len] at hpyth
    have hz_sq : ‖z‖ ^ 2 = (dirDiam K u ^ 2 - d_tilde ^ 2) / d_tilde ^ 2 := by
      field_simp [hd_tilde_pos.ne'] at hpyth ⊢; linarith
    calc ‖z‖ = Real.sqrt (‖z‖ ^ 2) := (Real.sqrt_sq (norm_nonneg z)).symm
      _ = Real.sqrt ((dirDiam K u ^ 2 - d_tilde ^ 2) / d_tilde ^ 2) := by rw [hz_sq]
      _ = Real.sqrt (dirDiam K u ^ 2 - d_tilde ^ 2) / Real.sqrt (d_tilde ^ 2) :=
          Real.sqrt_div (by nlinarith) _
      _ = Real.sqrt (dirDiam K u ^ 2 - d_tilde ^ 2) / d_tilde := by
          rw [Real.sqrt_sq hd_tilde_pos.le]
  let g : E → ℝ := fun w ↦ dirDiam K w / Real.sqrt (dirDiam K u)
  have hgu_sq : g u ^ 2 = dirDiam K u := by
    dsimp [g]
    rw [div_pow, Real.sq_sqrt hd_pos.le, sq, mul_div_cancel_right₀ _ hd_pos.ne']
  have hformula : g u ^ 2 * ‖z‖ =
      (dirDiam K u / d_tilde) * Real.sqrt (dirDiam K u ^ 2 - d_tilde ^ 2) := by
    rw [hgu_sq, hz_norm]; ring
  have hbound_N : g u ^ 2 * ‖z‖ ≤ diamLipConst K := by
    rw [hformula, diamLipConst_def]
    have hthick_pos : 0 < thickness K := thickness_pos hK
    have hd_le_max : dirDiam K u ≤ maxDiam K := by
      rw [maxDiam_def]; exact dirDiam_le_diam K hu_sph
    have hmax_nn : 0 ≤ maxDiam K := maxDiam_nonneg K
    have hsq_le :
        ((dirDiam K u / d_tilde) * Real.sqrt (dirDiam K u ^ 2 - d_tilde ^ 2)) ^ 2 ≤
        ((maxDiam K / thickness K) * Real.sqrt (maxDiam K ^ 2 - thickness K ^ 2)) ^ 2 := by
      have hdiff_nn : 0 ≤ dirDiam K u ^ 2 - d_tilde ^ 2 :=
        sub_nonneg.mpr (sq_le_sq.mpr (by
          rw [abs_of_pos hd_tilde_pos, abs_of_pos hd_pos]; exact hdt_le_d))
      have hmax_diff_nn : 0 ≤ maxDiam K ^ 2 - thickness K ^ 2 :=
        sub_nonneg.mpr (sq_le_sq.mpr (by
          rw [abs_of_pos hthick_pos, abs_of_nonneg hmax_nn]
          exact hthick_le_dt.trans (hdt_le_d.trans hd_le_max)))
      rw [mul_pow, mul_pow, Real.sq_sqrt hdiff_nn, Real.sq_sqrt hmax_diff_nn]
      have hdiv_le : dirDiam K u / d_tilde ≤ maxDiam K / thickness K :=
        div_le_div₀ hmax_nn hd_le_max hthick_pos hthick_le_dt
      have hdiv_nn : 0 ≤ dirDiam K u / d_tilde := div_nonneg hd_pos.le hd_tilde_pos.le
      have hdiv_sq : (dirDiam K u / d_tilde) ^ 2 ≤ (maxDiam K / thickness K) ^ 2 :=
        sq_le_sq.mpr (by
          rw [abs_of_nonneg hdiv_nn, abs_of_nonneg (div_nonneg hmax_nn hthick_pos.le)]
          exact hdiv_le)
      have hdiff_le : dirDiam K u ^ 2 - d_tilde ^ 2 ≤ maxDiam K ^ 2 - thickness K ^ 2 :=
        sub_le_sub
          (sq_le_sq.mpr (by rw [abs_of_pos hd_pos, abs_of_nonneg hmax_nn]; exact hd_le_max))
          (sq_le_sq.mpr (by
            rw [abs_of_pos hthick_pos, abs_of_pos hd_tilde_pos]; exact hthick_le_dt))
      exact mul_le_mul hdiv_sq hdiff_le hdiff_nn (sq_nonneg _)
    have hrhs_nn : 0 ≤ (maxDiam K / thickness K) * Real.sqrt (maxDiam K ^ 2 - thickness K ^ 2) :=
      mul_nonneg (div_nonneg hmax_nn hthick_pos.le) (Real.sqrt_nonneg _)
    exact (abs_le_of_sq_le_sq' hsq_le hrhs_nn).2
  refine ⟨A, B, v, z, 1, hAK, hBK, hBA, hv_sph, hvB, hvA, hd_tilde_pos, hzu,
    (continuousOn_sphere_dirDiam hK u hu_sph).div_const _,
    fun w _ ↦ div_nonneg (dirDiam_nonneg K w) (Real.sqrt_nonneg _),
    hformula, hbound_N, ?_⟩
  rw [nhdsWithin_prod_eq]
  filter_upwards [hd_near.prod_mk hd_near] with p hp
  have hd1_ne : dirDiam K p.1 ≠ 0 :=
    (mul_ne_zero_iff.mp (hp.1.symm ▸ hd_tilde_pos.ne')).1
  have hd2_ne : dirDiam K p.2 ≠ 0 :=
    (mul_ne_zero_iff.mp (hp.2.symm ▸ hd_tilde_pos.ne')).1
  have hd1_pos : 0 < dirDiam K p.1 := lt_of_le_of_ne (dirDiam_nonneg K p.1) hd1_ne.symm
  have hd2_pos : 0 < dirDiam K p.2 := lt_of_le_of_ne (dirDiam_nonneg K p.2) hd2_ne.symm
  have h1v : inner ℝ p.1 v = d_tilde / dirDiam K p.1 :=
    eq_div_of_mul_eq hd1_pos.ne' (by linarith [hp.1])
  have h2v : inner ℝ p.2 v = d_tilde / dirDiam K p.2 :=
    eq_div_of_mul_eq hd2_pos.ne' (by linarith [hp.2])
  have hzv : z + (1 : ℝ) • u = (dirDiam K u / d_tilde) • v := by
    dsimp [z]; rw [one_smul, sub_add_cancel]
  have hinner_diff : inner ℝ (z + (1 : ℝ) • u) (p.1 - p.2) =
      (dirDiam K u / (dirDiam K p.1 * dirDiam K p.2)) * (dirDiam K p.2 - dirDiam K p.1) := by
    rw [hzv, real_inner_smul_left, inner_sub_right, real_inner_comm p.1 v,
      real_inner_comm p.2 v, h1v, h2v]
    set dt := d_tilde
    have hdt_ne : dt ≠ 0 := hd_tilde_pos.ne'
    field_simp [hdt_ne, hd1_pos.ne', hd2_pos.ne']
  rw [hinner_diff, abs_mul, abs_of_nonneg (div_nonneg hd_pos.le (mul_pos hd1_pos hd2_pos).le),
    abs_sub_comm]
  have hsq_u : Real.sqrt (dirDiam K u) * Real.sqrt (dirDiam K u) = dirDiam K u :=
    Real.mul_self_sqrt hd_pos.le
  calc |dirDiam K p.2 - dirDiam K p.1|
      = (dirDiam K p.1 * dirDiam K p.2 / (Real.sqrt (dirDiam K u) * Real.sqrt (dirDiam K u))) *
          ((dirDiam K u / (dirDiam K p.1 * dirDiam K p.2)) *
            |dirDiam K p.2 - dirDiam K p.1|) := by
          rw [hsq_u]; field_simp [hd_pos.ne', hd1_pos.ne', hd2_pos.ne']
    _ = dirDiam K p.1 / Real.sqrt (dirDiam K u) * (dirDiam K p.2 / Real.sqrt (dirDiam K u)) *
          (dirDiam K u / (dirDiam K p.1 * dirDiam K p.2) * |dirDiam K p.2 - dirDiam K p.1|) := by
          ring

end DiamRefinementHelpers

end Papers.arxiv_2406_12537
