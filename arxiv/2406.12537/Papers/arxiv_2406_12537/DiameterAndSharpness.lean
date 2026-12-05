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

public import Papers.arxiv_2406_12537.LipschitzBounds
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Upper Derivative of Diameter, Projective Lipschitz Bound, and Sharpness

Formalizes Lemma 4, Theorem 2 Part (2), and Theorem 5 of Section 2
(*Lipschitzness of $w_K$ and $d_K$*, `main.tex`, lines 146–152,
232–344) of Mushkarov, Nikolov, and Thomas (*Lipschitzness of the width and diameter functions of
convex bodies in $\mathbb{R}^n$*, `arXiv:2406.12537`):

* **Upper derivative of directional diameter (Lemma 4)**: for a convex polytope $K$ with nonempty
  interior and $u \in \mathcal{R}_K$, there exists a diametral chord $[AB]$ in direction $u$ and
  parallel supporting hyperplanes at $A$ and $B$ separated by distance $\tilde{d}_K(u) > 0$ such
  that
  $$d_K'(u) = \frac{d_K(u)}{\tilde{d}_K(u)}\sqrt{d_K(u)^2 - \tilde{d}_K(u)^2} \le N_K.$$
* **Projective Lipschitz inequality for directional diameter (Theorem 2, Part (2))**: for every
  convex body $K$ with nonempty interior and all $u, v \in S^{n-1}$,
  $|d_K(u) - d_K(v)| \le N_K\,\rho(u, v)$ and $\Delta d_K(u, v) \le N_K$ ($u \ne \pm v$).
* **Sharpness via slab-truncated Euclidean balls (Theorem 5)**: for $n \ge 2$ and
  $\delta \ge \omega > 0$, the symmetric slab-truncated ball
  $$K_{\delta,\omega} = \overline{B}(0, \delta/2) \cap \{x \in \mathbb{R}^n : |x_0| \le \omega/2\}$$
  has $\delta_{K_{\delta,\omega}} = \delta$, $\omega_{K_{\delta,\omega}} = \omega$, and witnesses
  $$\sup_{K \in \mathcal{K}_{\delta,\omega}} \sup_{u \ne \pm v \in S^{n-1}} \Delta w_K(u, v) =
  \sqrt{\delta^2 - \omega^2}, \qquad
  \sup_{K \in \mathcal{K}_{\delta,\omega}} \sup_{u \ne \pm v \in S^{n-1}} \Delta d_K(u, v) =
  \frac{\delta}{\omega}\sqrt{\delta^2 - \omega^2}.$$

## Main declarations

* `Papers.arxiv_2406_12537.exists_diamUpperDeriv_eq_of_mem_polytopeDiamRegSet`: Lemma 4.
* `Papers.arxiv_2406_12537.abs_dirDiam_sub_le_mul_projSphereDist`,
  `Papers.arxiv_2406_12537.deltaDiam_le_diamLipConst`: Theorem 2, Part (2).
* `Papers.arxiv_2406_12537.truncatedBallBody`,
  `Papers.arxiv_2406_12537.interior_truncatedBallBody_nonempty`,
  `Papers.arxiv_2406_12537.maxDiam_truncatedBallBody`,
  `Papers.arxiv_2406_12537.thickness_truncatedBallBody`: slab-truncated Euclidean ball and its
  diameter and thickness invariants.
* `Papers.arxiv_2406_12537.sSup_deltaWidth_eq_sharp`,
  `Papers.arxiv_2406_12537.sSup_deltaDiam_eq_sharp`: Theorem 5 (sharpness of Theorem 2).

## Source correspondence

* `main.tex` (`arXiv:2406.12537`, Section 2):
  - Lemma 4 (`\label{limd}`, lines 243–251):
    `exists_diamUpperDeriv_eq_of_mem_polytopeDiamRegSet`.
  - Theorem 2 (`\label{main}`, Part (2), lines 146–152, 232–293):
    `abs_dirDiam_sub_le_mul_projSphereDist`, `deltaDiam_le_diamLipConst`.
  - Theorem 5 (lines 306–343): `truncatedBallBody`, `maxDiam_truncatedBallBody`,
    `thickness_truncatedBallBody`, `sSup_deltaWidth_eq_sharp`, `sSup_deltaDiam_eq_sharp`.

## Formalization Notes

None.
-/

public section

open Filter Metric Set Topology
open scoped Pointwise RealInnerProductSpace

namespace Papers.arxiv_2406_12537

/-! ### Part (2b): Lemma 4 and Projective Lipschitz Inequality for Directional Diameter -/

private lemma exists_dirDiam_local_ortho_decomp_of_mem_polytopeDiamRegSet {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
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

/-- **Lemma 4** (`arXiv:2406.12537`, Section 2, Lemma 4): for a convex polytope $K$ with nonempty
interior and $u \in \mathcal{R}_K$, there exists a diametral chord $[AB]$ of $K$ in direction $u$
and parallel supporting hyperplanes at $A$ and $B$ separated by distance
$\tilde{d}_K(u) = \langle B - A, v \rangle > 0$ such that
$$d_K'(u) = \frac{d_K(u)}{\tilde{d}_K(u)}\sqrt{d_K(u)^2 - \tilde{d}_K(u)^2} \le N_K.$$ -/
theorem exists_diamUpperDeriv_eq_of_mem_polytopeDiamRegSet {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    {K : ConvexBody E} (hP : Convex.IsPolytope (K : Set E))
    (hK : (interior (K : Set E)).Nonempty) {u : E} (hu : u ∈ polytopeDiamRegSet K) :
    ∃ A B v : E,
      A ∈ K ∧ B ∈ K ∧
      B - A = dirDiam K u • u ∧
      v ∈ sphere (0 : E) 1 ∧
      inner ℝ B v = K.innerSupportFun v ∧
      inner ℝ A (-v) = K.innerSupportFun (-v) ∧
      0 < inner ℝ (B - A) v ∧
      let d_tilde := inner ℝ (B - A) v
      diamUpperDeriv K u = (dirDiam K u / d_tilde) * Real.sqrt (dirDiam K u ^ 2 - d_tilde ^ 2) ∧
      (dirDiam K u / d_tilde) * Real.sqrt (dirDiam K u ^ 2 - d_tilde ^ 2) ≤ diamLipConst K := by
  obtain ⟨A, B, v, z, c, hAK, hBK, hBA, hv_sph, hvB, hvA, hdt_pos, hzu,
    hg_cont, hg_nn, hform, hbound, heq_near⟩ :=
    exists_dirDiam_local_ortho_decomp_of_mem_polytopeDiamRegSet hP hK hu
  refine ⟨A, B, v, hAK, hBK, hBA, hv_sph, hvB, hvA, hdt_pos, ?_, hform ▸ hbound⟩
  rw [diamUpperDeriv_def, ← hform]
  have hu_sph : u ∈ sphere (0 : E) 1 := (mem_polytopeDiamRegSet_iff.mp hu).1
  have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu_sph
  rcases Nat.lt_trichotomy (Module.finrank ℝ E) 1 with h0 | h1 | h2
  · have := Module.finrank_pos (R := ℝ) (M := E)
    omega
  · have hfilt_bot : nhdsWithin (u, u) (Metric.sphereOffAntipodalPairs E) = ⊥ := by
      have hemp : Metric.sphereOffAntipodalPairs E = ∅ := by
        ext ⟨w₁, w₂⟩
        simp only [Metric.mem_sphereOffAntipodalPairs, mem_empty_iff_false, iff_false, not_and]
        intro hw₁ hw₂ hne hneg
        let b := Module.finBasisOfFinrankEq ℝ E h1
        have hw₁_eq : w₁ = (b.equivFun w₁ 0) • b 0 := by
          conv_lhs => rw [← b.sum_equivFun w₁]; rw [Fin.sum_univ_one]
        have hw₂_eq : w₂ = (b.equivFun w₂ 0) • b 0 := by
          conv_lhs => rw [← b.sum_equivFun w₂]; rw [Fin.sum_univ_one]
        have hb_norm : ‖b 0‖ ≠ 0 := norm_ne_zero_iff.mpr (b.ne_zero 0)
        have ha1 : |b.equivFun w₁ 0| * ‖b 0‖ = 1 := by
          have := mem_sphere_zero_iff_norm.mp hw₁
          rw [hw₁_eq, norm_smul, Real.norm_eq_abs] at this; exact this
        have ha2 : |b.equivFun w₂ 0| * ‖b 0‖ = 1 := by
          have := mem_sphere_zero_iff_norm.mp hw₂
          rw [hw₂_eq, norm_smul, Real.norm_eq_abs] at this; exact this
        have habs_eq : |b.equivFun w₁ 0| = |b.equivFun w₂ 0| :=
          mul_right_cancel₀ hb_norm (ha1.trans ha2.symm)
        rcases abs_eq_abs.mp habs_eq with hpos | hneg_a
        · exact hne (by rw [hw₁_eq, hw₂_eq, hpos])
        · exact hneg (by rw [hw₁_eq, hw₂_eq, hneg_a, neg_smul])
      rw [hemp, nhdsWithin_empty]
    have hz_zero : z = 0 := by
      let b := Module.finBasisOfFinrankEq ℝ E h1
      have hz_eq_b : z = (b.equivFun z 0) • b 0 := by
        conv_lhs => rw [← b.sum_equivFun z]; rw [Fin.sum_univ_one]
      have hu_eq_b : u = (b.equivFun u 0) • b 0 := by
        conv_lhs => rw [← b.sum_equivFun u]; rw [Fin.sum_univ_one]
      have hu0_ne : b.equivFun u 0 ≠ 0 := fun h0 ↦ by
        rw [hu_eq_b, h0, zero_smul, norm_zero] at hu_norm; exact zero_ne_one hu_norm
      have hb0_ne : inner ℝ (b 0) (b 0) ≠ 0 :=
        (real_inner_self_pos.mpr (b.ne_zero 0)).ne'
      have hinner0 : (b.equivFun z 0) * ((b.equivFun u 0) * inner ℝ (b 0) (b 0)) = 0 := by
        have h := hzu
        rw [hz_eq_b, hu_eq_b, real_inner_smul_left, real_inner_smul_right] at h; exact h
      have hz0 : b.equivFun z 0 = 0 := by
        rcases mul_eq_zero.mp hinner0 with h | h
        · exact h
        · rcases mul_eq_zero.mp h with h' | h'
          · exact False.elim (hu0_ne h')
          · exact False.elim (hb0_ne h')
      rw [hz_eq_b, hz0, zero_smul]
    simp only [hfilt_bot, hz_zero, norm_zero, mul_zero]
    exact Real.sInf_univ
  · have hlim := limsup_eq_of_ortho_decomp (f := dirDiam K)
      (g := fun w : E ↦ dirDiam K w / Real.sqrt (dirDiam K u))
      h2 hu_sph hzu hg_cont hg_nn heq_near
    simpa [deltaDiam_def] using hlim

private theorem abs_dirDiam_sub_le_mul_projSphereDist_of_isPolytope {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    {K : ConvexBody E} (hP : Convex.IsPolytope (K : Set E))
    (hK : (interior (K : Set E)).Nonempty)
    {u v : E} (hu : u ∈ sphere (0 : E) 1) (hv : v ∈ sphere (0 : E) 1) :
    |dirDiam K u - dirDiam K v| ≤ diamLipConst K * Metric.projSphereDist u v := by
  classical
  let Vfin : Finset E := hP.extremePoints_finite.toFinset
  let Idx := {D : Finset E // (D : Set E) ⊆ (K : Set E).extremePoints ℝ ∧
    D.card = Module.finrank ℝ E}
  have : Finite Idx := by
    refine Finite.of_injective (fun D : Idx ↦ (⟨D.1, Finset.mem_powerset.mpr fun x hx ↦
      hP.extremePoints_finite.mem_toFinset.mpr (D.2.1 (Finset.mem_coe.mpr hx))⟩ :
      {D : Finset E // D ∈ Vfin.powerset})) fun D₁ D₂ h ↦
      Subtype.ext (congrArg (Subtype.val : {D : Finset E // D ∈ Vfin.powerset} → Finset E) h)
  have hM_proper : ∀ D : Idx, vectorSpan ℝ (D.1 : Set E) ≠ ⊤ := by
    intro D htop
    rcases D.1.eq_empty_or_nonempty with hemp | hDne
    · rw [hemp, Finset.coe_empty, vectorSpan_empty] at htop
      have hpos := Module.finrank_pos (R := ℝ) (M := E)
      have hdim : Module.finrank ℝ (⊥ : Submodule ℝ E) = Module.finrank ℝ (⊤ : Submodule ℝ E) :=
        congrArg (fun S : Submodule ℝ E ↦ Module.finrank ℝ S) htop
      rw [finrank_bot, finrank_top] at hdim
      omega
    · have hle := finrank_vectorSpan_image_finset_le ℝ (id : E → E) D.1
        (Nat.sub_add_cancel hDne.card_pos).symm
      have hcard := D.2.2
      rw [Finset.coe_image, Set.image_id, htop, finrank_top, hcard] at hle
      have hpos : 0 < Module.finrank ℝ E := Module.finrank_pos
      set dE := Module.finrank ℝ E
      omega
  refine abs_sub_le_mul_projSphereDist_of_even_of_sdiff_iUnion_local
    (continuousOn_sphere_dirDiam hK) (fun w _ ↦ dirDiam_neg K w)
    (fun D : Idx ↦ vectorSpan ℝ (D.1 : Set E))
    hM_proper (diamLipConst_nonneg K) ?_ hu hv
  intro w hw ε hε
  have hw_reg : w ∈ polytopeDiamRegSet K := by
    refine mem_polytopeDiamRegSet_iff.mpr ⟨hw.1, fun D hDV hDcard hwD ↦ ?_⟩
    have hmem : w ∈ ⋃ D : Idx, (vectorSpan ℝ (D.1 : Set E) : Set E) :=
      mem_iUnion.mpr ⟨⟨D, hDV, hDcard⟩, hwD⟩
    exact hw.2 hmem
  obtain ⟨A, B, v₀, z, c, _, _, _, _, _, _, _, hzu, hg_cont, hg_nn, _, hbound, heq_near⟩ :=
    exists_dirDiam_local_ortho_decomp_of_mem_polytopeDiamRegSet hP hK hw_reg
  have hdiff : ∀ᶠ p : E × E in nhdsWithin (w, w) (sphere (0 : E) 1 ×ˢ sphere (0 : E) 1),
      |dirDiam K p.1 - dirDiam K p.2| ≤
        (dirDiam K p.1 / Real.sqrt (dirDiam K w)) *
          (dirDiam K p.2 / Real.sqrt (dirDiam K w)) *
          |inner ℝ (z + c • w) (p.1 - p.2)| :=
    heq_near.mono fun _ hp ↦ hp.le
  obtain ⟨δ, hδ, hlip⟩ := local_projSphereDist_bound_of_ortho_decomp
    hg_cont hg_nn hdiff ε hε
  refine ⟨δ, hδ, fun w' hw' w'' hw'' dw' dw'' ↦ ?_⟩
  refine (hlip w' hw' w'' hw'' dw' dw'').trans ?_
  exact mul_le_mul_of_nonneg_right (by linarith) (Metric.projSphereDist_nonneg w' w'')

/-- **Theorem 2, Part (2)** (`arXiv:2406.12537`, Section 2, Theorem 2): for any convex body
$K \subset E$ with nonempty interior and any $u, v \in S^{n-1}$,
$$|d_K(u) - d_K(v)| \le N_K\,\rho(u, v).$$ -/
theorem abs_dirDiam_sub_le_mul_projSphereDist {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    {K : ConvexBody E} (hK : (interior (K : Set E)).Nonempty)
    {u v : E} (hu : u ∈ sphere (0 : E) 1) (hv : v ∈ sphere (0 : E) 1) :
    |dirDiam K u - dirDiam K v| ≤ diamLipConst K * Metric.projSphereDist u v := by
  obtain ⟨K_seq, hP_seq, hsub_seq, hanti_seq, hiInter_seq⟩ :=
    exists_antitone_polytope_iInter_eq hK
  have hK_int_seq : ∀ j, (interior (K_seq j : Set E)).Nonempty := fun j ↦
    hK.mono (interior_mono (by
      cases j with
      | zero => exact (hsub_seq 0).trans (hanti_seq 0)
      | succ k => exact hsub_seq k))
  have hlhs : Tendsto (fun j ↦ |dirDiam (K_seq j) u - dirDiam (K_seq j) v|) atTop
      (nhds |dirDiam K u - dirDiam K v|) :=
    ((tendsto_dirDiam_of_antitone_iInter hsub_seq hanti_seq hiInter_seq u).sub
      (tendsto_dirDiam_of_antitone_iInter hsub_seq hanti_seq hiInter_seq v)).abs
  have hrhs : Tendsto (fun j ↦ diamLipConst (K_seq j) * Metric.projSphereDist u v) atTop
      (nhds (diamLipConst K * Metric.projSphereDist u v)) :=
    (tendsto_diamLipConst_of_antitone_iInter hK hsub_seq hanti_seq hiInter_seq).mul
      tendsto_const_nhds
  exact le_of_tendsto_of_tendsto hlhs hrhs
    (Eventually.of_forall fun j ↦
      abs_dirDiam_sub_le_mul_projSphereDist_of_isPolytope (hP_seq j) (hK_int_seq j) hu hv)

/-- **Theorem 2, Part (2) (quotient form)** (`arXiv:2406.12537`, Section 2, Theorem 2): for any
convex body $K \subset E$ with nonempty interior and any $u, v \in S^{n-1}$ with $u \ne \pm v$,
$$\Delta d_K(u, v) = \frac{|d_K(u) - d_K(v)|}{\rho(u, v)} \le N_K.$$ -/
theorem deltaDiam_le_diamLipConst {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    {K : ConvexBody E} (hK : (interior (K : Set E)).Nonempty)
    {u v : E} (hu : u ∈ sphere (0 : E) 1) (hv : v ∈ sphere (0 : E) 1)
    (hne : u ≠ v) (hneg : u ≠ -v) :
    deltaDiam K u v ≤ diamLipConst K := by
  rw [deltaDiam_def, div_le_iff₀ ((Metric.projSphereDist_pos_iff hu hv).mpr ⟨hne, hneg⟩)]
  exact abs_dirDiam_sub_le_mul_projSphereDist hK hu hv

/-! ### Theorem 5: Sharpness via slab-truncated Euclidean balls -/

/-- The symmetric slab-truncated Euclidean ball
$K_{\delta,\omega} = \overline{B}(0, \delta/2) \cap \{x \in \mathbb{R}^n : |x_0| \le \omega/2\}$
for $n \ge 2$ and $\delta \ge \omega > 0$. -/
noncomputable def truncatedBallBody (n : ℕ) (hn : 2 ≤ n) (δ ω : ℝ) (hω : 0 < ω) (hωδ : ω ≤ δ) :
    ConvexBody (EuclideanSpace ℝ (Fin n)) where
  carrier := Metric.closedBall 0 (δ / 2) ∩ {x | |x ⟨0, by omega⟩| ≤ ω / 2}
  convex' := by
    refine (convex_closedBall (0 : EuclideanSpace ℝ (Fin n)) (δ / 2)).inter ?_
    intro x hx y hy a b ha hb hab
    simp only [mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
    calc |a * x ⟨0, by omega⟩ + b * y ⟨0, by omega⟩|
        ≤ |a * x ⟨0, by omega⟩| + |b * y ⟨0, by omega⟩| := abs_add_le _ _
      _ = a * |x ⟨0, by omega⟩| + b * |y ⟨0, by omega⟩| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * (ω / 2) + b * (ω / 2) := by nlinarith
      _ = ω / 2 := by rw [← add_mul, hab, one_mul]
  isCompact' :=
    (isCompact_closedBall 0 (δ / 2)).inter_right
      (isClosed_le
        (continuous_abs.comp (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) ⟨0, by omega⟩))
        continuous_const)
  nonempty' :=
    ⟨0, by simp [le_of_lt (half_pos hω), le_of_lt (half_pos (hω.trans_le hωδ))]⟩

/-- Membership characterization for `truncatedBallBody`. -/
@[simp]
theorem mem_truncatedBallBody_iff {n : ℕ} {hn : 2 ≤ n} {δ ω : ℝ} {hω : 0 < ω} {hωδ : ω ≤ δ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ truncatedBallBody n hn δ ω hω hωδ ↔
      ‖x‖ ≤ δ / 2 ∧ |x ⟨0, by omega⟩| ≤ ω / 2 := by
  change x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (δ / 2) ∩
    {x : EuclideanSpace ℝ (Fin n) | |x ⟨0, by omega⟩| ≤ ω / 2} ↔ _
  simp [Metric.mem_closedBall, dist_zero_right]

private lemma mem_coe_truncatedBallBody_iff {n : ℕ} {hn : 2 ≤ n} {δ ω : ℝ} {hω : 0 < ω}
    {hωδ : ω ≤ δ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ (truncatedBallBody n hn δ ω hω hωδ : Set (EuclideanSpace ℝ (Fin n))) ↔
      ‖x‖ ≤ δ / 2 ∧ |x ⟨0, by omega⟩| ≤ ω / 2 :=
  mem_truncatedBallBody_iff

/-- The slab-truncated Euclidean ball contains `ball 0 (ω / 2)` and hence has nonempty
interior. -/
theorem interior_truncatedBallBody_nonempty (n : ℕ) (hn : 2 ≤ n) (δ ω : ℝ) (hω : 0 < ω)
    (hωδ : ω ≤ δ) :
    (interior (truncatedBallBody n hn δ ω hω hωδ : Set (EuclideanSpace ℝ (Fin n)))).Nonempty := by
  refine ⟨0, interior_maximal (fun x hx ↦ ?_) Metric.isOpen_ball
    (Metric.mem_ball_self (half_pos hω))⟩
  rw [Metric.mem_ball, dist_zero_right] at hx
  rw [mem_coe_truncatedBallBody_iff]
  refine ⟨by linarith, ?_⟩
  have hcoord : |x ⟨0, by omega⟩| ≤ ‖x‖ := by
    rw [← Real.norm_eq_abs]
    exact PiLp.norm_apply_le x ⟨0, by omega⟩
  linarith

private noncomputable def basisVec0 (n : ℕ) (hn : 2 ≤ n) : EuclideanSpace ℝ (Fin n) :=
  EuclideanSpace.single ⟨0, by omega⟩ 1

private noncomputable def basisVec1 (n : ℕ) (hn : 2 ≤ n) : EuclideanSpace ℝ (Fin n) :=
  EuclideanSpace.single ⟨1, by omega⟩ 1

private lemma norm_basisVec0 (n : ℕ) (hn : 2 ≤ n) : ‖basisVec0 n hn‖ = 1 := by
  simp [basisVec0, PiLp.norm_single]

private lemma norm_basisVec1 (n : ℕ) (hn : 2 ≤ n) : ‖basisVec1 n hn‖ = 1 := by
  simp [basisVec1, PiLp.norm_single]

private lemma inner_basisVec0_right (n : ℕ) (hn : 2 ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    inner ℝ x (basisVec0 n hn) = x ⟨0, by omega⟩ := by
  simp [basisVec0, EuclideanSpace.inner_single_right]

private lemma inner_basisVec0_basisVec1 (n : ℕ) (hn : 2 ≤ n) :
    inner ℝ (basisVec0 n hn) (basisVec1 n hn) = 0 := by
  rw [real_inner_comm, inner_basisVec0_right]
  simp [basisVec1, EuclideanSpace.single]

/-- The maximum diameter of `truncatedBallBody n hn δ ω` equals $\delta$. -/
theorem maxDiam_truncatedBallBody (n : ℕ) (hn : 2 ≤ n) (δ ω : ℝ) (hω : 0 < ω) (hωδ : ω ≤ δ) :
    maxDiam (truncatedBallBody n hn δ ω hω hωδ) = δ := by
  let K := truncatedBallBody n hn δ ω hω hωδ
  have hδ : 0 < δ := hω.trans_le hωδ
  refine le_antisymm ?_ ?_
  · rw [maxDiam_def]
    calc Metric.diam (K : Set (EuclideanSpace ℝ (Fin n)))
        ≤ Metric.diam (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (δ / 2)) :=
          Metric.diam_mono
            (inter_subset_left : (K : Set (EuclideanSpace ℝ (Fin n))) ⊆ Metric.closedBall 0 (δ / 2))
            Metric.isBounded_closedBall
      _ ≤ 2 * (δ / 2) := Metric.diam_closedBall (by positivity)
      _ = δ := by ring
  · let e₁ := basisVec1 n hn
    have he₁ : ‖e₁‖ = 1 := norm_basisVec1 n hn
    have hp : (δ / 2) • e₁ ∈ (K : Set (EuclideanSpace ℝ (Fin n))) := by
      rw [mem_coe_truncatedBallBody_iff, norm_smul, he₁, mul_one,
        Real.norm_of_nonneg (by positivity)]
      refine ⟨le_rfl, ?_⟩
      rw [← inner_basisVec0_right n hn, real_inner_smul_left, real_inner_comm,
        inner_basisVec0_basisVec1, mul_zero, abs_zero]
      exact (half_pos hω).le
    have hq : -((δ / 2) • e₁) ∈ (K : Set (EuclideanSpace ℝ (Fin n))) := by
      rw [mem_coe_truncatedBallBody_iff, norm_neg, norm_smul, he₁, mul_one,
        Real.norm_of_nonneg (by positivity)]
      refine ⟨le_rfl, ?_⟩
      rw [← inner_basisVec0_right n hn, inner_neg_left, real_inner_smul_left, real_inner_comm,
        inner_basisVec0_basisVec1, mul_zero, neg_zero, abs_zero]
      exact (half_pos hω).le
    have hdist : dist ((δ / 2) • e₁) (-((δ / 2) • e₁)) = δ := by
      rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ, smul_smul,
        show (2 : ℝ) * (δ / 2) = δ by ring, norm_smul, he₁, mul_one,
        Real.norm_of_nonneg hδ.le]
    rw [maxDiam_def]
    calc δ = dist ((δ / 2) • e₁) (-((δ / 2) • e₁)) := hdist.symm
      _ ≤ Metric.diam (K : Set (EuclideanSpace ℝ (Fin n))) :=
          Metric.dist_le_diam_of_mem K.isBounded hp hq

/-- The thickness of `truncatedBallBody n hn δ ω` equals $\omega$. -/
theorem thickness_truncatedBallBody (n : ℕ) (hn : 2 ≤ n) (δ ω : ℝ) (hω : 0 < ω) (hωδ : ω ≤ δ) :
    thickness (truncatedBallBody n hn δ ω hω hωδ) = ω := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let K := truncatedBallBody n hn δ ω hω hωδ
  let e₀ := basisVec0 n hn
  have he₀ : ‖e₀‖ = 1 := norm_basisVec0 n hn
  have he₀_sph : e₀ ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    mem_sphere_zero_iff_norm.mpr he₀
  have hdir_e₀ : dirWidth K e₀ = ω := by
    refine le_antisymm ?_ ?_
    · rw [dirWidth_def, K.innerWidth_def, ConvexBody.innerSupportFun_def,
        ConvexBody.innerSupportFun_def]
      have h1 : sSup ((fun x ↦ inner ℝ x e₀) '' (K : Set (EuclideanSpace ℝ (Fin n)))) ≤
          ω / 2 := by
        refine csSup_le (K.nonempty.image _) ?_
        rintro _ ⟨x, hx, rfl⟩
        dsimp only
        rw [inner_basisVec0_right]
        exact (abs_le.mp ((mem_coe_truncatedBallBody_iff.mp hx).2)).2
      have h2 : sSup ((fun x ↦ inner ℝ x (-e₀)) '' (K : Set (EuclideanSpace ℝ (Fin n)))) ≤
          ω / 2 := by
        refine csSup_le (K.nonempty.image _) ?_
        rintro _ ⟨x, hx, rfl⟩
        dsimp only
        rw [inner_neg_right, inner_basisVec0_right]
        have := (abs_le.mp ((mem_coe_truncatedBallBody_iff.mp hx).2)).1
        linarith
      linarith
    · have hp : (ω / 2) • e₀ ∈ (K : Set (EuclideanSpace ℝ (Fin n))) := by
        rw [mem_coe_truncatedBallBody_iff, norm_smul, he₀, mul_one,
          Real.norm_of_nonneg (by positivity)]
        refine ⟨by linarith, ?_⟩
        rw [← inner_basisVec0_right n hn, real_inner_smul_left, real_inner_self_eq_norm_sq,
          he₀, one_pow, mul_one, abs_of_pos (half_pos hω)]
      have hq : -((ω / 2) • e₀) ∈ (K : Set (EuclideanSpace ℝ (Fin n))) := by
        rw [mem_coe_truncatedBallBody_iff, norm_neg, norm_smul, he₀, mul_one,
          Real.norm_of_nonneg (by positivity)]
        refine ⟨by linarith, ?_⟩
        rw [← inner_basisVec0_right n hn, inner_neg_left, real_inner_smul_left,
          real_inner_self_eq_norm_sq, he₀, one_pow, mul_one, abs_neg, abs_of_pos (half_pos hω)]
      have h1 := K.inner_le_innerSupportFun e₀ hp
      have h2 := K.inner_le_innerSupportFun (-e₀) hq
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, he₀] at h1
      rw [inner_neg_right, inner_neg_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, he₀] at h2
      rw [dirWidth_def, K.innerWidth_def]
      linarith
  refine le_antisymm ?_ ?_
  · calc thickness K ≤ dirWidth K e₀ := thickness_le_dirWidth K he₀_sph
      _ = ω := hdir_e₀
  · have hs_ne : (sphere (0 : EuclideanSpace ℝ (Fin n)) 1).Nonempty :=
      NormedSpace.sphere_nonempty.mpr zero_le_one
    rw [thickness_def]
    refine le_csInf (hs_ne.image (dirWidth K)) ?_
    rintro _ ⟨u, hu, rfl⟩
    have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
    have hp : (ω / 2) • u ∈ (K : Set (EuclideanSpace ℝ (Fin n))) := by
      rw [mem_coe_truncatedBallBody_iff, norm_smul, hu_norm, mul_one,
        Real.norm_of_nonneg (by positivity)]
      refine ⟨by linarith, ?_⟩
      have hcoord : |((ω / 2) • u) ⟨0, by omega⟩| ≤ ‖(ω / 2) • u‖ := by
        rw [← Real.norm_eq_abs]
        exact PiLp.norm_apply_le _ _
      rw [norm_smul, hu_norm, mul_one, Real.norm_of_nonneg (by positivity)] at hcoord
      exact hcoord
    have hq : -((ω / 2) • u) ∈ (K : Set (EuclideanSpace ℝ (Fin n))) := by
      rw [mem_coe_truncatedBallBody_iff, norm_neg, norm_smul, hu_norm, mul_one,
        Real.norm_of_nonneg (by positivity)]
      refine ⟨by linarith, ?_⟩
      have hcoord : |(-((ω / 2) • u)) ⟨0, by omega⟩| ≤ ‖-((ω / 2) • u)‖ := by
        rw [← Real.norm_eq_abs]
        exact PiLp.norm_apply_le _ _
      rw [norm_neg, norm_smul, hu_norm, mul_one, Real.norm_of_nonneg (by positivity)] at hcoord
      exact hcoord
    have h1 := K.inner_le_innerSupportFun u hp
    have h2 := K.inner_le_innerSupportFun (-u) hq
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hu_norm] at h1
    rw [inner_neg_right, inner_neg_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hu_norm] at h2
    rw [dirWidth_def, K.innerWidth_def]
    linarith

/-- **Theorem 5 (Part 1 — sharpness of the width bound)** (`arXiv:2406.12537`, Section 2,
Theorem 5): for $n \ge 2$ and $\delta \ge \omega > 0$,
$$\sup_{K \in \mathcal{K}_{\delta,\omega}} \sup_{u \ne \pm v \in S^{n-1}} \Delta w_K(u, v) =
\sqrt{\delta^2 - \omega^2}.$$ -/
theorem sSup_deltaWidth_eq_sharp (n : ℕ) (hn : 2 ≤ n) (δ ω : ℝ) (hω : 0 < ω) (hωδ : ω ≤ δ) :
    sSup {r : ℝ | ∃ (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
      (u v : EuclideanSpace ℝ (Fin n)),
      (interior (K : Set (EuclideanSpace ℝ (Fin n)))).Nonempty ∧
      maxDiam K = δ ∧ thickness K = ω ∧
      u ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ∧
      v ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ∧
      u ≠ v ∧ u ≠ -v ∧ r = deltaWidth K u v} =
    Real.sqrt (δ ^ 2 - ω ^ 2) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let S : Set ℝ := {r : ℝ | ∃ (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (u v : EuclideanSpace ℝ (Fin n)),
    (interior (K : Set (EuclideanSpace ℝ (Fin n)))).Nonempty ∧
    maxDiam K = δ ∧ thickness K = ω ∧
    u ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ∧
    v ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ∧
    u ≠ v ∧ u ≠ -v ∧ r = deltaWidth K u v}
  let K₀ := truncatedBallBody n hn δ ω hω hωδ
  have hK₀_int := interior_truncatedBallBody_nonempty n hn δ ω hω hωδ
  have hK₀_max := maxDiam_truncatedBallBody n hn δ ω hω hωδ
  have hK₀_min := thickness_truncatedBallBody n hn δ ω hω hωδ
  let e₀ := basisVec0 n hn
  let e₁ := basisVec1 n hn
  have he₀ : ‖e₀‖ = 1 := norm_basisVec0 n hn
  have he₁ : ‖e₁‖ = 1 := norm_basisVec1 n hn
  have he₀_sph : e₀ ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := mem_sphere_zero_iff_norm.mpr he₀
  have he₁_sph : e₁ ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := mem_sphere_zero_iff_norm.mpr he₁
  have he₀₁ : inner ℝ e₀ e₁ = 0 := inner_basisVec0_basisVec1 n hn
  have he₁₀ : inner ℝ e₁ e₀ = 0 := by rw [real_inner_comm]; exact he₀₁
  have he₀_ne_e₁ : e₀ ≠ e₁ := fun h ↦ by
    have h1 := congrArg (inner ℝ e₀) h
    rw [he₀₁, real_inner_self_eq_norm_sq, he₀] at h1
    norm_num at h1
  have he₀_ne_neg_e₁ : e₀ ≠ -e₁ := fun h ↦ by
    have h1 := congrArg (inner ℝ e₀) h
    rw [inner_neg_right, he₀₁, real_inner_self_eq_norm_sq, he₀] at h1
    norm_num at h1
  have hSne : S.Nonempty :=
    ⟨deltaWidth K₀ e₀ e₁, K₀, e₀, e₁, hK₀_int, hK₀_max, hK₀_min, he₀_sph, he₁_sph,
      he₀_ne_e₁, he₀_ne_neg_e₁, rfl⟩
  have hSbdd : BddAbove S := by
    refine ⟨Real.sqrt (δ ^ 2 - ω ^ 2), ?_⟩
    rintro r ⟨K, u, v, hK, hmax, hmin, hu, hv, hne, hneg, rfl⟩
    have hle := deltaWidth_le_widthLipConst hK hu hv hne hneg
    rwa [widthLipConst_def, hmax, hmin] at hle
  refine le_antisymm (csSup_le hSne fun r hr ↦ ?_) ?_
  · obtain ⟨K, u, v, hK, hmax, hmin, hu, hv, hne, hneg, rfl⟩ := hr
    have hle := deltaWidth_le_widthLipConst hK hu hv hne hneg
    rwa [widthLipConst_def, hmax, hmin] at hle
  · rcases eq_or_lt_of_le hωδ with rfl | hlt
    · simp only [sub_self, Real.sqrt_zero]
      exact le_csSup_of_le hSbdd ⟨K₀, e₀, e₁, hK₀_int, hK₀_max, hK₀_min,
        he₀_sph, he₁_sph, he₀_ne_e₁, he₀_ne_neg_e₁, rfl⟩
        (by rw [deltaWidth_def]; exact div_nonneg (abs_nonneg _) (Metric.projSphereDist_nonneg _ _))
    · let c : ℝ := Real.sqrt (δ ^ 2 - ω ^ 2)
      have hc_sq : c ^ 2 = δ ^ 2 - ω ^ 2 := Real.sq_sqrt (by nlinarith)
      let p : EuclideanSpace ℝ (Fin n) := (ω / 2) • e₀ + (c / 2) • e₁
      have hp_mem : p ∈ (K₀ : Set (EuclideanSpace ℝ (Fin n))) := by
        rw [mem_coe_truncatedBallBody_iff]
        refine ⟨?_, ?_⟩
        · have hp_sq : ‖p‖ ^ 2 = (δ / 2) ^ 2 := by
            have horth : inner ℝ ((ω / 2) • e₀) ((c / 2) • e₁) = 0 := by
              rw [real_inner_smul_left, real_inner_smul_right, he₀₁, mul_zero, mul_zero]
            dsimp [p]
            rw [norm_add_sq_real, horth, norm_smul, norm_smul, he₀, he₁,
              Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
            nlinarith
          have hδ_pos : 0 < δ := hω.trans hlt
          nlinarith [norm_nonneg p]
        · have hp0 : p ⟨0, by omega⟩ = ω / 2 := by
            rw [← inner_basisVec0_right n hn p]
            dsimp [p, e₀, e₁]
            rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
              real_inner_self_eq_norm_sq, he₀, he₁₀]; ring
          rw [hp0, abs_of_pos (half_pos hω)]
      have hneg_p_mem : -p ∈ (K₀ : Set (EuclideanSpace ℝ (Fin n))) := by
        rw [mem_coe_truncatedBallBody_iff] at hp_mem ⊢
        simpa [norm_neg, abs_neg] using hp_mem
      have hdir_e₀ : dirWidth K₀ e₀ = ω := by
        refine le_antisymm ?_ ?_
        · rw [dirWidth_def, K₀.innerWidth_def, ConvexBody.innerSupportFun_def,
            ConvexBody.innerSupportFun_def]
          have h1 : sSup ((fun x ↦ inner ℝ x e₀) '' (K₀ : Set (EuclideanSpace ℝ (Fin n)))) ≤
              ω / 2 := by
            refine csSup_le (K₀.nonempty.image _) ?_
            rintro _ ⟨x, hx, rfl⟩
            dsimp only
            rw [inner_basisVec0_right]
            exact (abs_le.mp ((mem_coe_truncatedBallBody_iff.mp hx).2)).2
          have h2 : sSup ((fun x ↦ inner ℝ x (-e₀)) '' (K₀ : Set (EuclideanSpace ℝ (Fin n)))) ≤
              ω / 2 := by
            refine csSup_le (K₀.nonempty.image _) ?_
            rintro _ ⟨x, hx, rfl⟩
            dsimp only
            rw [inner_neg_right, inner_basisVec0_right]
            have := (abs_le.mp ((mem_coe_truncatedBallBody_iff.mp hx).2)).1
            linarith
          linarith
        · exact hK₀_min ▸ thickness_le_dirWidth K₀ he₀_sph
      let u : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ Real.cos t • e₀ + Real.sin t • e₁
      have hu_sph : ∀ t : ℝ, u t ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := fun t ↦
        mem_sphere_zero_iff_norm.mpr
          (norm_cos_smul_add_sin_smul_of_norm_eq zero_le_one he₀ he₁ he₀₁ t)
      have hlower : ∀ t ∈ Ioo (0 : ℝ) (Real.pi / 4),
          ω * ((Real.cos t - 1) / t) + c * (Real.sin t / t) ≤ sSup S := by
        intro t ht
        have hpi2 : t < Real.pi / 2 := by linarith [ht.2, Real.pi_pos]
        have hcos_lt : Real.cos t < 1 := by
          rw [← Real.cos_zero]
          exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.pi_pos]) ht.1
        have hcos_pos : 0 < Real.cos t :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], hpi2⟩
        have hinner_e₀ : inner ℝ (u t) e₀ = Real.cos t := by
          dsimp [u]; rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
            real_inner_self_eq_norm_sq, he₀, he₁₀]; ring
        have hut_ne : u t ≠ e₀ := fun heq ↦ by
          have h1 : inner ℝ (u t) e₀ = 1 := by
            rw [heq, real_inner_self_eq_norm_sq, he₀, one_pow]
          linarith
        have hut_neg : u t ≠ -e₀ := fun heq ↦ by
          have h1 : inner ℝ (u t) e₀ = -1 := by
            rw [heq, inner_neg_left, real_inner_self_eq_norm_sq, he₀, one_pow]
          linarith
        have hdist : Metric.projSphereDist (u t) e₀ = t := by
          rw [Metric.projSphereDist_of_inner_nonneg (hinner_e₀ ▸ hcos_pos.le), hinner_e₀,
            Real.arccos_cos ht.1.le (by linarith [ht.2, Real.pi_pos])]
        have hw_ut_ge : ω * Real.cos t + c * Real.sin t ≤ dirWidth K₀ (u t) := by
          have h1 := K₀.inner_le_innerSupportFun (u t) hp_mem
          have h2 := K₀.inner_le_innerSupportFun (-u t) hneg_p_mem
          have hip : inner ℝ p (u t) = (ω / 2) * Real.cos t + (c / 2) * Real.sin t := by
            dsimp [p, u]
            rw [inner_add_left, inner_add_right, inner_add_right,
              real_inner_smul_left, real_inner_smul_right,
              real_inner_smul_left, real_inner_smul_right,
              real_inner_smul_left, real_inner_smul_right,
              real_inner_smul_left, real_inner_smul_right,
              real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
              he₀, he₁, he₀₁, he₁₀]
            ring
          rw [dirWidth_def, K₀.innerWidth_def]
          rw [inner_neg_right, inner_neg_left, neg_neg] at h2
          linarith
        have hquot_le : ω * ((Real.cos t - 1) / t) + c * (Real.sin t / t) ≤
            deltaWidth K₀ (u t) e₀ := by
          rw [deltaWidth_def, hdist, le_div_iff₀ ht.1]
          have hsub : ω * Real.cos t + c * Real.sin t - ω ≤
              |dirWidth K₀ (u t) - dirWidth K₀ e₀| := by
            rw [hdir_e₀]; exact (by linarith : _ ≤ dirWidth K₀ (u t) - ω).trans (le_abs_self _)
          calc (ω * ((Real.cos t - 1) / t) + c * (Real.sin t / t)) * t
              = ω * Real.cos t + c * Real.sin t - ω := by field_simp [ht.1.ne']; ring
            _ ≤ |dirWidth K₀ (u t) - dirWidth K₀ e₀| := hsub
        exact hquot_le.trans (le_csSup hSbdd ⟨K₀, u t, e₀, hK₀_int,
          hK₀_max, hK₀_min, hu_sph t, he₀_sph, hut_ne, hut_neg, rfl⟩)
      have hnhds_le : (𝓝[>] (0 : ℝ)) ≤ 𝓝[≠] (0 : ℝ) :=
        nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx
      have hcos_slope : Tendsto (fun t : ℝ ↦ (Real.cos t - 1) / t) (𝓝[>] (0 : ℝ)) (nhds 0) := by
        have h1 := ((Real.hasDerivAt_cos 0).tendsto_slope_zero).mono_left hnhds_le
        simp only [Real.cos_zero, Real.sin_zero, neg_zero, zero_add, smul_eq_mul] at h1
        refine h1.congr fun t ↦ ?_
        field_simp
      have hsin_slope : Tendsto (fun t : ℝ ↦ Real.sin t / t) (𝓝[>] (0 : ℝ)) (nhds 1) := by
        have h1 := ((Real.hasDerivAt_sin 0).tendsto_slope_zero).mono_left hnhds_le
        simp only [Real.sin_zero, Real.cos_zero, zero_add, sub_zero, smul_eq_mul] at h1
        refine h1.congr fun t ↦ ?_
        field_simp
      have htend : Tendsto (fun t : ℝ ↦ ω * ((Real.cos t - 1) / t) + c * (Real.sin t / t))
          (𝓝[>] (0 : ℝ)) (nhds c) := by
        have h1 : Tendsto (fun t : ℝ ↦ ω * ((Real.cos t - 1) / t) + c * (Real.sin t / t))
            (𝓝[>] (0 : ℝ)) (nhds (ω * 0 + c * 1)) :=
          ((tendsto_const_nhds (x := ω)).mul hcos_slope).add
            ((tendsto_const_nhds (x := c)).mul hsin_slope)
        rwa [mul_zero, mul_one, zero_add] at h1
      have hev_le : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
          ω * ((Real.cos t - 1) / t) + c * (Real.sin t / t) ≤ sSup S := by
        filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < Real.pi / 4)] with t ht
        exact hlower t ht
      exact le_of_tendsto_of_tendsto htend tendsto_const_nhds hev_le

/-- **Theorem 5 (Part 2 — sharpness of the diameter bound)** (`arXiv:2406.12537`, Section 2,
Theorem 5): for $n \ge 2$ and $\delta \ge \omega > 0$,
$$\sup_{K \in \mathcal{K}_{\delta,\omega}} \sup_{u \ne \pm v \in S^{n-1}} \Delta d_K(u, v) =
\frac{\delta}{\omega}\sqrt{\delta^2 - \omega^2}.$$ -/
theorem sSup_deltaDiam_eq_sharp (n : ℕ) (hn : 2 ≤ n) (δ ω : ℝ) (hω : 0 < ω) (hωδ : ω ≤ δ) :
    sSup {r : ℝ | ∃ (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
      (u v : EuclideanSpace ℝ (Fin n)),
      (interior (K : Set (EuclideanSpace ℝ (Fin n)))).Nonempty ∧
      maxDiam K = δ ∧ thickness K = ω ∧
      u ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ∧
      v ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ∧
      u ≠ v ∧ u ≠ -v ∧ r = deltaDiam K u v} =
    (δ / ω) * Real.sqrt (δ ^ 2 - ω ^ 2) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let S : Set ℝ := {r : ℝ | ∃ (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (u v : EuclideanSpace ℝ (Fin n)),
    (interior (K : Set (EuclideanSpace ℝ (Fin n)))).Nonempty ∧
    maxDiam K = δ ∧ thickness K = ω ∧
    u ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ∧
    v ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ∧
    u ≠ v ∧ u ≠ -v ∧ r = deltaDiam K u v}
  let K₀ := truncatedBallBody n hn δ ω hω hωδ
  have hK₀_int := interior_truncatedBallBody_nonempty n hn δ ω hω hωδ
  have hK₀_max := maxDiam_truncatedBallBody n hn δ ω hω hωδ
  have hK₀_min := thickness_truncatedBallBody n hn δ ω hω hωδ
  let e₀ := basisVec0 n hn
  let e₁ := basisVec1 n hn
  have he₀ : ‖e₀‖ = 1 := norm_basisVec0 n hn
  have he₁ : ‖e₁‖ = 1 := norm_basisVec1 n hn
  have he₀_sph : e₀ ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := mem_sphere_zero_iff_norm.mpr he₀
  have he₁_sph : e₁ ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := mem_sphere_zero_iff_norm.mpr he₁
  have he₀₁ : inner ℝ e₀ e₁ = 0 := inner_basisVec0_basisVec1 n hn
  have he₁₀ : inner ℝ e₁ e₀ = 0 := by rw [real_inner_comm]; exact he₀₁
  have he₀_ne_e₁ : e₀ ≠ e₁ := fun h ↦ by
    have h1 := congrArg (inner ℝ e₀) h
    rw [he₀₁, real_inner_self_eq_norm_sq, he₀] at h1
    norm_num at h1
  have he₀_ne_neg_e₁ : e₀ ≠ -e₁ := fun h ↦ by
    have h1 := congrArg (inner ℝ e₀) h
    rw [inner_neg_right, he₀₁, real_inner_self_eq_norm_sq, he₀] at h1
    norm_num at h1
  have hSne : S.Nonempty :=
    ⟨deltaDiam K₀ e₀ e₁, K₀, e₀, e₁, hK₀_int, hK₀_max, hK₀_min, he₀_sph, he₁_sph,
      he₀_ne_e₁, he₀_ne_neg_e₁, rfl⟩
  have hSbdd : BddAbove S := by
    refine ⟨(δ / ω) * Real.sqrt (δ ^ 2 - ω ^ 2), ?_⟩
    rintro r ⟨K, u, v, hK, hmax, hmin, hu, hv, hne, hneg, rfl⟩
    have hle := deltaDiam_le_diamLipConst hK hu hv hne hneg
    rwa [diamLipConst_def, hmax, hmin] at hle
  refine le_antisymm (csSup_le hSne fun r hr ↦ ?_) ?_
  · obtain ⟨K, u, v, hK, hmax, hmin, hu, hv, hne, hneg, rfl⟩ := hr
    have hle := deltaDiam_le_diamLipConst hK hu hv hne hneg
    rwa [diamLipConst_def, hmax, hmin] at hle
  · rcases eq_or_lt_of_le hωδ with rfl | hlt
    · simp only [sub_self, Real.sqrt_zero, mul_zero]
      exact le_csSup_of_le hSbdd ⟨K₀, e₀, e₁, hK₀_int, hK₀_max, hK₀_min,
        he₀_sph, he₁_sph, he₀_ne_e₁, he₀_ne_neg_e₁, rfl⟩
        (by rw [deltaDiam_def]; exact div_nonneg (abs_nonneg _) (Metric.projSphereDist_nonneg _ _))
    · have hδ : 0 < δ := hω.trans hlt
      let α : ℝ := Real.arccos (ω / δ)
      have hratio_lt1 : ω / δ < 1 := (div_lt_one hδ).mpr hlt
      have hratio_pos : 0 < ω / δ := div_pos hω hδ
      have hα_pos : 0 < α := Real.arccos_pos.mpr hratio_lt1
      have hα_lt_pi2 : α < Real.pi / 2 := Real.arccos_lt_pi_div_two.mpr hratio_pos
      have hcos_α : Real.cos α = ω / δ := Real.cos_arccos (by linarith) hratio_lt1.le
      have hsin_α : Real.sin α = Real.sqrt (δ ^ 2 - ω ^ 2) / δ := by
        rw [Real.sin_arccos]
        have h1 : 1 - (ω / δ) ^ 2 = (δ ^ 2 - ω ^ 2) / δ ^ 2 := by field_simp [hδ.ne']
        rw [h1, Real.sqrt_div (by nlinarith), Real.sqrt_sq hδ.le]
      let u : ℝ → EuclideanSpace ℝ (Fin n) := fun θ ↦ Real.cos θ • e₀ + Real.sin θ • e₁
      have hu_sph : ∀ θ : ℝ, u θ ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := fun θ ↦
        mem_sphere_zero_iff_norm.mpr
          (norm_cos_smul_add_sin_smul_of_norm_eq zero_le_one he₀ he₁ he₀₁ θ)
      have hdir_uα : dirDiam K₀ (u α) = δ := by
        refine le_antisymm ?_ ?_
        · rw [← hK₀_max, maxDiam_def]
          exact dirDiam_le_diam K₀ (hu_sph α)
        · let q₀ : EuclideanSpace ℝ (Fin n) := (δ / 2) • u α
          have hq₀_norm : ‖q₀‖ = δ / 2 := by
            dsimp [q₀]
            rw [norm_smul, mem_sphere_zero_iff_norm.mp (hu_sph α), mul_one,
              Real.norm_of_nonneg (by positivity)]
          have hq₀_mem : q₀ ∈ (K₀ : Set (EuclideanSpace ℝ (Fin n))) := by
            rw [mem_coe_truncatedBallBody_iff]
            refine ⟨hq₀_norm.le, ?_⟩
            have h0 : q₀ ⟨0, by omega⟩ = ω / 2 := by
              rw [← inner_basisVec0_right n hn q₀]
              dsimp [q₀, u, e₀, e₁]
              rw [real_inner_smul_left, inner_add_left, real_inner_smul_left,
                real_inner_smul_left, real_inner_self_eq_norm_sq, he₀, he₁₀, hcos_α]
              field_simp [hδ.ne']
              ring
            rw [h0, abs_of_pos (half_pos hω)]
          have hneg_q₀_mem : -q₀ ∈ (K₀ : Set (EuclideanSpace ℝ (Fin n))) := by
            rw [mem_coe_truncatedBallBody_iff] at hq₀_mem ⊢
            simpa [norm_neg, abs_neg] using hq₀_mem
          have huα_ne : u α ≠ 0 := fun h0 ↦ by
            have := mem_sphere_zero_iff_norm.mp (hu_sph α)
            simp [h0] at this
          have hsum : -q₀ + δ • u α = q₀ := by
            dsimp [q₀]; rw [← neg_smul, ← add_smul]; congr 1; ring
          exact le_dirDiam_of_mem (t := δ) huα_ne hδ.le hneg_q₀_mem (by rw [hsum]; exact hq₀_mem)
      let B : ℝ := min α (Real.pi / 4)
      have hB_pos : 0 < B := lt_min hα_pos (by positivity)
      have hlower : ∀ t ∈ Ioo (0 : ℝ) B,
          ((ω / Real.cos α) - (ω / Real.cos (α - t))) / t ≤ sSup S := by
        intro t ht
        have ht_lt_α : t < α := lt_of_lt_of_le ht.2 (min_le_left _ _)
        have ht_lt_pi4 : t < Real.pi / 4 := lt_of_lt_of_le ht.2 (min_le_right _ _)
        let θ : ℝ := α - t
        have hθ_pos : 0 < θ := sub_pos.mpr ht_lt_α
        have hθ_lt_α : θ < α := sub_lt_self α ht.1
        have hcos_θ_gt : Real.cos α < Real.cos θ :=
          Real.cos_lt_cos_of_nonneg_of_le_pi hθ_pos.le (by linarith [hα_lt_pi2, Real.pi_pos])
            hθ_lt_α
        have hcos_θ_pos : 0 < Real.cos θ := by linarith [hcos_α, hratio_pos]
        let r_θ : ℝ := (ω / 2) / Real.cos θ
        have hr_θ_pos : 0 < r_θ := div_pos (half_pos hω) hcos_θ_pos
        have hr_θ_le : r_θ ≤ δ / 2 := by
          dsimp [r_θ]
          rw [div_le_div_iff₀ hcos_θ_pos (by positivity)]
          have h1 : (ω / 2) * 2 ≤ δ * Real.cos α := by
            rw [hcos_α, mul_div_cancel₀ _ hδ.ne']; linarith
          nlinarith
        let q : EuclideanSpace ℝ (Fin n) := r_θ • u θ
        have hq_mem : q ∈ (K₀ : Set (EuclideanSpace ℝ (Fin n))) := by
          rw [mem_coe_truncatedBallBody_iff]
          refine ⟨?_, ?_⟩
          · dsimp [q]
            rw [norm_smul, mem_sphere_zero_iff_norm.mp (hu_sph θ), mul_one,
              Real.norm_of_nonneg hr_θ_pos.le]
            exact hr_θ_le
          · have h0 : q ⟨0, by omega⟩ = ω / 2 := by
              rw [← inner_basisVec0_right n hn q]
              dsimp [q, u, r_θ, e₀, e₁]
              rw [real_inner_smul_left, inner_add_left, real_inner_smul_left,
                real_inner_smul_left, real_inner_self_eq_norm_sq, he₀, he₁₀]
              field_simp [hcos_θ_pos.ne']
              ring
            rw [h0, abs_of_pos (half_pos hω)]
        have hneg_q_mem : -q ∈ (K₀ : Set (EuclideanSpace ℝ (Fin n))) := by
          rw [mem_coe_truncatedBallBody_iff] at hq_mem ⊢
          simpa [norm_neg, abs_neg] using hq_mem
        have hzero_mem : (0 : EuclideanSpace ℝ (Fin n)) ∈ (K₀ : Set (EuclideanSpace ℝ (Fin n))) :=
          mem_coe_truncatedBallBody_iff.mpr
            ⟨by simp [(half_pos (hω.trans_le hωδ)).le], by simp [(half_pos hω).le]⟩
        have hd_uθ_le : dirDiam K₀ (u θ) ≤ ω / Real.cos θ := by
          rw [dirDiam_def]
          refine csSup_le ⟨0, le_rfl, 0, hzero_mem, by simpa using hzero_mem⟩ ?_
          rintro r ⟨_, x, hx, hxr⟩
          have hx0 := abs_le.mp (mem_coe_truncatedBallBody_iff.mp hx).2
          have hxr0 := abs_le.mp (mem_coe_truncatedBallBody_iff.mp hxr).2
          have huθ0 : (u θ) ⟨0, by omega⟩ = Real.cos θ := by
            rw [← inner_basisVec0_right n hn (u θ)]
            dsimp [u, e₀, e₁]
            rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
              real_inner_self_eq_norm_sq, he₀, he₁₀]; ring
          have hstep : (x + r • u θ) ⟨0, by omega⟩ = x ⟨0, by omega⟩ + r * Real.cos θ := by
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, huθ0]
          rw [le_div_iff₀ hcos_θ_pos]
          linarith [hx0.1, hxr0.2]
        have hinner_θ_α : inner ℝ (u θ) (u α) = Real.cos t := by
          dsimp [u, θ]
          rw [inner_add_left, inner_add_right, inner_add_right,
            real_inner_smul_left, real_inner_smul_right,
            real_inner_smul_left, real_inner_smul_right,
            real_inner_smul_left, real_inner_smul_right,
            real_inner_smul_left, real_inner_smul_right,
            real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
            he₀, he₁, he₀₁, he₁₀]
          have hcos_sub := Real.cos_sub (α - t) α
          rw [show (α - t) - α = -t by ring, Real.cos_neg] at hcos_sub
          linarith
        have hcos_t_lt : Real.cos t < 1 := by
          rw [← Real.cos_zero]
          exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.pi_pos]) ht.1
        have hcos_t_pos : 0 < Real.cos t :=
          Real.cos_pos_of_mem_Ioo
            ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht_lt_pi4, Real.pi_pos]⟩
        have huθ_ne_uα : u θ ≠ u α := fun heq ↦ by
          have h1 : inner ℝ (u θ) (u α) = 1 := by
            rw [heq, real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp (hu_sph α), one_pow]
          linarith
        have huθ_neg_uα : u θ ≠ -u α := fun heq ↦ by
          have h1 : inner ℝ (u θ) (u α) = -1 := by
            rw [heq, inner_neg_left, real_inner_self_eq_norm_sq,
              mem_sphere_zero_iff_norm.mp (hu_sph α), one_pow]
          linarith
        have hdist : Metric.projSphereDist (u θ) (u α) = t := by
          rw [Metric.projSphereDist_of_inner_nonneg (hinner_θ_α ▸ hcos_t_pos.le), hinner_θ_α,
            Real.arccos_cos ht.1.le (by linarith [ht_lt_pi4, Real.pi_pos])]
        have hquot_le : ((ω / Real.cos α) - (ω / Real.cos (α - t))) / t ≤
            deltaDiam K₀ (u θ) (u α) := by
          rw [deltaDiam_def, hdist]
          refine div_le_div_of_nonneg_right ?_ ht.1.le
          have hα_val : ω / Real.cos α = δ := by
            rw [hcos_α]; field_simp [hδ.ne']
          have h1 : ω / Real.cos α - ω / Real.cos (α - t) ≤
              dirDiam K₀ (u α) - dirDiam K₀ (u θ) := by
            rw [hα_val, hdir_uα]
            exact sub_le_sub_left hd_uθ_le δ
          rw [abs_sub_comm]
          exact h1.trans (le_abs_self _)
        exact hquot_le.trans (le_csSup hSbdd ⟨K₀, u θ, u α, hK₀_int,
          hK₀_max, hK₀_min, hu_sph θ, hu_sph α, huθ_ne_uα, huθ_neg_uα, rfl⟩)
      let f : ℝ → ℝ := fun s ↦ ω / Real.cos s
      have hcos_α_ne : Real.cos α ≠ 0 := by rw [hcos_α]; exact div_ne_zero hω.ne' hδ.ne'
      have hf_deriv : HasDerivAt f ((δ / ω) * Real.sqrt (δ ^ 2 - ω ^ 2)) α := by
        have h1 : HasDerivAt (fun s ↦ ω * (Real.cos s)⁻¹)
            (ω * (-(-Real.sin α) / Real.cos α ^ 2)) α :=
          ((Real.hasDerivAt_cos α).inv hcos_α_ne).const_mul ω
        have hf_eq : (fun s ↦ ω * (Real.cos s)⁻¹) = f := by
          ext s; simp [f, div_eq_mul_inv]
        rw [hf_eq] at h1
        have hval : ω * (-(-Real.sin α) / Real.cos α ^ 2) =
            (δ / ω) * Real.sqrt (δ ^ 2 - ω ^ 2) := by
          rw [hcos_α, hsin_α]
          field_simp [hω.ne', hδ.ne']
        rwa [hval] at h1
      have htend_neg : Tendsto (fun t : ℝ ↦ α - t) (𝓝[>] (0 : ℝ)) (𝓝[<] α) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (fun t : ℝ ↦ α - t) ?_ ?_
        · have h1 : Tendsto (fun t : ℝ ↦ α - t) (𝓝[>] (0 : ℝ)) (nhds (α - 0)) :=
            ((tendsto_const_nhds (x := α)).sub tendsto_id).mono_left nhdsWithin_le_nhds
          rwa [sub_zero] at h1
        · filter_upwards [self_mem_nhdsWithin] with t ht
          exact sub_lt_self α ht
      have hslope_lt : Tendsto (fun s : ℝ ↦ (f s - f α) / (s - α)) (𝓝[<] α)
          (nhds ((δ / ω) * Real.sqrt (δ ^ 2 - ω ^ 2))) := by
        have h1 : Tendsto (slope f α) (𝓝[<] α) (nhds ((δ / ω) * Real.sqrt (δ ^ 2 - ω ^ 2))) :=
          hf_deriv.tendsto_slope.mono_left (nhdsWithin_mono α fun _ (hx : _ < α) ↦ ne_of_lt hx)
        have hslope_eq : (fun s : ℝ ↦ (f s - f α) / (s - α)) = slope f α := by
          ext s; rw [slope_def_field, div_eq_inv_mul]
        rwa [hslope_eq]
      have htend : Tendsto (fun t : ℝ ↦ ((ω / Real.cos α) - (ω / Real.cos (α - t))) / t)
          (𝓝[>] (0 : ℝ)) (nhds ((δ / ω) * Real.sqrt (δ ^ 2 - ω ^ 2))) := by
        refine (hslope_lt.comp htend_neg).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        dsimp [Function.comp, f]
        have hsub_eq : α - t - α = -t := by ring
        rw [hsub_eq, div_neg]; ring
      have hev_le : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
          ((ω / Real.cos α) - (ω / Real.cos (α - t))) / t ≤ sSup S := by
        filter_upwards [Ioo_mem_nhdsGT hB_pos] with t ht
        exact hlower t ht
      exact le_of_tendsto_of_tendsto htend tendsto_const_nhds hev_le

end Papers.arxiv_2406_12537
