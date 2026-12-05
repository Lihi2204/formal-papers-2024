module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Panna Gehér, Arsenii Sagdeev, Géza Tóth,
   "Canonical theorems in geometric Ramsey theory", arXiv:2404.11454,
   https://arxiv.org/abs/2404.11454, DOI: https://doi.org/10.5070/c65465673. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.GeometricRamsey
public import Papers.arxiv_2404_11454.Triangles

/-!
# Canonical Ramsey Theory for Right Triangles in $\mathbb{R}^3$

Formalization of the right-triangle half of Cheng--Xu's theorem (`\label{th_CX1}`, second part:
$\mathbb{R}^3 \to_{\mathbf{MR}} T$ for every right triangle $T$) cited in Section 1 of Panna Gehér,
Arsenii Sagdeev, and Géza Tóth, *Canonical theorems in geometric Ramsey theory*
(`arXiv:2404.11454`), proved unconditionally under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2404_11454.rightTriangle_canonical_ramsey_finThree`: Cheng--Xu Theorem 1,
  Part 2: for every non-degenerate right triangle $\{p_0, p_1, p_2\} \subset
  \mathbb{R}^3$ satisfying $\mathrm{dist}(p_0, p_1)^2 + \mathrm{dist}(p_0, p_2)^2 =
  \mathrm{dist}(p_1, p_2)^2$, $\mathbb{R}^3 \to_{\mathbf{MR}} \{p_0, p_1, p_2\}$.
* `Papers.arxiv_2404_11454.rightTriangle_canonical_ramsey_finThree_of_inner`: inner-product
  orthogonality formulation of `rightTriangle_canonical_ramsey_finThree`.
* `Papers.arxiv_2404_11454.rightTriangle_canonical_ramsey_finThree_of_dim`,
  `Papers.arxiv_2404_11454.rightTriangle_canonical_ramsey_finThree_of_dim_inner`: ambient
  $\mathbb{R}^d$-embedded right triangle formulations reduced to $\mathbb{R}^3$.
* `Papers.arxiv_2404_11454.rightTriangle_canonical_ramsey_finThree_witness`: concrete
  intended-domain witness instantiating the 3--4--5 right triangle
  `{(0, 0, 0), (3, 0, 0), (0, 4, 0)}` in $\mathbb{R}^3$.

## Source correspondence

Corresponds to Section 1, Theorem `\label{th_CX1}` (second item) of `arXiv:2404.11454`
(`geher_sagdeev_toth_canonical_theorems_in_geometric_ramsey_theory.tex`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2404_11454

open Set
open scoped RealInnerProductSpace

/-! ### 1. Right-Triangle Copy Helpers -/

section CopyHelpers

private lemma rightTriangle_sides_pos {d : ℕ} {p₀ p₁ p₂ : EuclideanSpace ℝ (Fin d)}
    (hp₀₁ : p₀ ≠ p₁) (hp₀₂ : p₀ ≠ p₂)
    (hright : dist p₀ p₁ ^ 2 + dist p₀ p₂ ^ 2 = dist p₁ p₂ ^ 2) :
    0 < dist p₀ p₁ ∧ 0 < dist p₀ p₂ ∧ 0 < dist p₁ p₂ ∧ p₁ ≠ p₂ := by
  have ha : 0 < dist p₀ p₁ := dist_pos.mpr hp₀₁
  have hb : 0 < dist p₀ p₂ := dist_pos.mpr hp₀₂
  have hc2 : 0 < dist p₁ p₂ ^ 2 := by rw [← hright]; positivity
  have hc : 0 < dist p₁ p₂ := by
    nlinarith only [hc2, dist_nonneg (x := p₁) (y := p₂)]
  exact ⟨ha, hb, hc, dist_pos.mp hc⟩

private lemma sphere_dist_sq (O : EuclideanSpace ℝ (Fin 3)) {R : ℝ} (hR : 0 ≤ R)
    {w₁ w₂ : EuclideanSpace ℝ (Fin 3)} (hw₁ : ‖w₁‖ = 1) (hw₂ : ‖w₂‖ = 1) :
    dist (O + R • w₁) (O + R • w₂) ^ 2 = 2 * R ^ 2 * (1 - ⟪w₁, w₂⟫) := by
  rw [dist_eq_norm, show (O + R • w₁) - (O + R • w₂) = R • (w₁ - w₂) by module,
    norm_smul, Real.norm_of_nonneg hR, mul_pow, norm_sub_sq_real, hw₁, hw₂, one_pow]
  ring

private lemma isIsometricCopy_right_perm {p₀ p₁ p₂ : EuclideanSpace ℝ (Fin 3)}
    (hp₀₁ : p₀ ≠ p₁) (hp₀₂ : p₀ ≠ p₂) (hp₁₂ : p₁ ≠ p₂) {ℓ₁ ℓ₂ : ℝ}
    (hperm : (ℓ₁ = dist p₀ p₁ ∧ ℓ₂ = dist p₀ p₂) ∨ (ℓ₁ = dist p₀ p₂ ∧ ℓ₂ = dist p₀ p₁))
    {x y z : EuclideanSpace ℝ (Fin 3)} (hxy : dist x y = ℓ₁) (hxz : dist x z = ℓ₂)
    (hyz : dist y z = dist p₁ p₂) :
    Metric.IsIsometricCopy {p₀, p₁, p₂} {x, y, z} := by
  rcases hperm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Metric.isIsometricCopy_triple_of_dist_eq hp₀₁ hp₀₂ hp₁₂ hxy.symm hxz.symm hyz.symm
  · rw [show ({x, y, z} : Set (EuclideanSpace ℝ (Fin 3))) = {x, z, y} by
      ext w; simp [or_comm]]
    exact Metric.isIsometricCopy_triple_of_dist_eq hp₀₁ hp₀₂ hp₁₂ hxz.symm hxy.symm
      ((dist_comm z y).trans hyz).symm

private lemma not_rainbow_third_of_copy {κ : Type*} {p₀ p₁ p₂ : EuclideanSpace ℝ (Fin 3)}
    {col : EuclideanSpace ℝ (Fin 3) → κ} {r₀ b₀ : κ} (hrb : r₀ ≠ b₀)
    (hno_rain : ∀ T' : Set (EuclideanSpace ℝ (Fin 3)),
      Metric.IsIsometricCopy {p₀, p₁, p₂} T' → ¬ Metric.IsRainbowSet col T')
    {x y z : EuclideanSpace ℝ (Fin 3)}
    (hcopy : Metric.IsIsometricCopy {p₀, p₁, p₂} {x, y, z})
    (hcol_xy : (col x = r₀ ∧ col y = b₀) ∨ (col x = b₀ ∧ col y = r₀)) :
    col z = r₀ ∨ col z = b₀ := by
  by_contra hneither
  push Not at hneither
  apply hno_rain {x, y, z} hcopy
  intro u hu v hv huv
  rcases hcol_xy with ⟨hxr, hyb⟩ | ⟨hxb, hyr⟩
  · rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    · rfl
    · exact absurd (hxr.symm.trans (huv.trans hyb)) hrb
    · exact absurd (huv.symm.trans hxr) hneither.1
    · exact absurd (hxr.symm.trans (huv.symm.trans hyb)) hrb
    · rfl
    · exact absurd (huv.symm.trans hyb) hneither.2
    · exact absurd (huv.trans hxr) hneither.1
    · exact absurd (huv.trans hyb) hneither.2
    · rfl
  · rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    · rfl
    · exact absurd (hxb.symm.trans (huv.trans hyr)) hrb.symm
    · exact absurd (huv.symm.trans hxb) hneither.2
    · exact absurd (hxb.symm.trans (huv.symm.trans hyr)) hrb.symm
    · rfl
    · exact absurd (huv.symm.trans hyr) hneither.1
    · exact absurd (huv.trans hxb) hneither.2
    · exact absurd (huv.trans hyr) hneither.1
    · rfl

private lemma not_mono_of_copy {κ : Type*} {p₀ p₁ p₂ : EuclideanSpace ℝ (Fin 3)}
    {col : EuclideanSpace ℝ (Fin 3) → κ}
    (hno_mono : ∀ T' : Set (EuclideanSpace ℝ (Fin 3)),
      Metric.IsIsometricCopy {p₀, p₁, p₂} T' → ¬ Metric.IsMonoSet col T')
    {x y z : EuclideanSpace ℝ (Fin 3)}
    (hcopy : Metric.IsIsometricCopy {p₀, p₁, p₂} {x, y, z})
    (hxy : col x = col y) (hxz : col x = col z) : False := by
  apply hno_mono {x, y, z} hcopy
  refine ⟨col x, fun w hw ↦ ?_⟩
  rcases hw with rfl | rfl | rfl
  · rfl
  · exact hxy.symm
  · exact hxz.symm

end CopyHelpers

/-! ### 2. Sphere Chaining Along Chord Length $a$ -/

section SphereChaining

private lemma exists_unit_inner_pair_of_ge {s₀ : ℝ} (hs₀_nonneg : 0 ≤ s₀) (hs₀_lt : s₀ < 1)
    {u w : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1)
    (hge : 2 * s₀ ^ 2 - 1 ≤ ⟪u, w⟫) :
    ∃ v : EuclideanSpace ℝ (Fin 3), ‖v‖ = 1 ∧ ⟪u, v⟫ = s₀ ∧ ⟪v, w⟫ = s₀ := by
  by_cases hwu : w = u
  · subst w
    obtain ⟨e₁, _, he₁, _, hue₁, _, _⟩ := exists_orthonormal_frame u hu
    have h1s : 0 ≤ 1 - s₀ ^ 2 := by
      rw [show 1 - s₀ ^ 2 = (1 - s₀) * (1 + s₀) by ring]
      exact mul_nonneg (sub_nonneg.mpr hs₀_lt.le) (by linarith only [hs₀_nonneg])
    set t := Real.sqrt (1 - s₀ ^ 2)
    have ht2 : t ^ 2 = 1 - s₀ ^ 2 := Real.sq_sqrt h1s
    let v : EuclideanSpace ℝ (Fin 3) := s₀ • u + t • e₁
    have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
    have h11 : ⟪e₁, e₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he₁, one_pow]
    have he₁u : ⟪e₁, u⟫ = 0 := by rw [real_inner_comm]; exact hue₁
    have hv_sq : ‖v‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [v, inner_add_left, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, huu, h11, hue₁, he₁u]
      have hring : s₀ * (s₀ * 1) + s₀ * (t * 0) + (t * (s₀ * 0) + t * (t * 1)) =
          s₀ ^ 2 + t ^ 2 := by ring
      rw [hring, ht2]; ring
    have hv_norm : ‖v‖ = 1 := by nlinarith only [hv_sq, norm_nonneg v]
    have huv : ⟪u, v⟫ = s₀ := by
      simp only [v, inner_add_right, real_inner_smul_right, huu, hue₁]
      ring
    exact ⟨v, hv_norm, huv, (real_inner_comm u v).trans huv⟩
  · by_cases hwneg : w = -u
    · subst hwneg
      have hneg1 : ⟪u, -u⟫ = -1 := by
        rw [inner_neg_right, real_inner_self_eq_norm_sq, hu, one_pow]
      rw [hneg1] at hge
      have hs₀_sq : s₀ ^ 2 ≤ 0 := by linarith only [hge]
      have hs₀_zero : s₀ = 0 := sq_eq_zero_iff.mp (le_antisymm hs₀_sq (sq_nonneg s₀))
      obtain ⟨e₁, _, he₁, _, hue₁, _, _⟩ := exists_orthonormal_frame u hu
      refine ⟨e₁, he₁, ?_, ?_⟩
      · rw [hue₁, hs₀_zero]
      · rw [inner_neg_right, real_inner_comm, hue₁, neg_zero, hs₀_zero]
    · set μ : ℝ := ⟪u, w⟫
      have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
      have hww : ⟪w, w⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hw, one_pow]
      have hwu_in : ⟪w, u⟫ = μ := (real_inner_comm w u).symm
      have huw_add_ne : u + w ≠ 0 := fun h ↦ hwneg (eq_neg_of_add_eq_zero_right h)
      have huw_sub_ne : u - w ≠ 0 := fun h ↦ hwu (sub_eq_zero.mp h).symm
      have hadd_sq : ‖u + w‖ ^ 2 = 2 * (1 + μ) := by
        rw [norm_add_sq_real, hu, hw, one_pow]; simp only [μ]; ring
      have hsub_sq : ‖u - w‖ ^ 2 = 2 * (1 - μ) := by
        rw [norm_sub_sq_real, hu, hw, one_pow]; simp only [μ]; ring
      have h1pμ : 0 < 1 + μ := by
        have hpos : 0 < ‖u + w‖ ^ 2 := pow_pos (norm_pos_iff.mpr huw_add_ne) 2
        linarith only [hpos, hadd_sq]
      have h1mμ : 0 < 1 - μ := by
        have hpos : 0 < ‖u - w‖ ^ 2 := pow_pos (norm_pos_iff.mpr huw_sub_ne) 2
        linarith only [hpos, hsub_sq]
      let cperp : EuclideanSpace ℝ (Fin 3) := u.cross w
      have hcperp_sq : ‖cperp‖ ^ 2 = 1 - μ ^ 2 := by
        dsimp [cperp]
        rw [EuclideanSpace.norm_sq_cross, hu, hw]; simp only [μ]; ring
      have hcperp_sq_pos : 0 < ‖cperp‖ ^ 2 := by
        rw [hcperp_sq, show 1 - μ ^ 2 = (1 + μ) * (1 - μ) by ring]
        exact mul_pos h1pμ h1mμ
      have hcperp_pos : 0 < ‖cperp‖ := by nlinarith only [hcperp_sq_pos, norm_nonneg cperp]
      let e₃ : EuclideanSpace ℝ (Fin 3) := ‖cperp‖⁻¹ • cperp
      have he₃ : ‖e₃‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hcperp_pos.le),
          inv_mul_cancel₀ hcperp_pos.ne']
      have hue₃ : ⟪u, e₃⟫ = 0 := by
        dsimp [e₃, cperp]
        rw [real_inner_smul_right, EuclideanSpace.inner_self_cross, mul_zero]
      have hwe₃ : ⟪w, e₃⟫ = 0 := by
        dsimp [e₃, cperp]
        rw [real_inner_smul_right, EuclideanSpace.inner_cross_self, mul_zero]
      have hrad_nonneg : 0 ≤ 1 - 2 * s₀ ^ 2 / (1 + μ) := by
        rw [sub_nonneg, div_le_one h1pμ]
        linarith only [hge]
      set α : ℝ := s₀ / (1 + μ)
      set β : ℝ := Real.sqrt (1 - 2 * s₀ ^ 2 / (1 + μ))
      have hβ2 : β ^ 2 = 1 - 2 * s₀ ^ 2 / (1 + μ) := Real.sq_sqrt hrad_nonneg
      let v : EuclideanSpace ℝ (Fin 3) := α • (u + w) + β • e₃
      have h1pμ_ne : 1 + μ ≠ 0 := h1pμ.ne'
      have hu_v : ⟪u, v⟫ = s₀ := by
        simp only [v, inner_add_right, real_inner_smul_right, hue₃, mul_zero, add_zero, huu]
        change α * (1 + μ) = s₀
        dsimp [α]; exact div_mul_cancel₀ s₀ h1pμ_ne
      have hw_v : ⟪w, v⟫ = s₀ := by
        simp only [v, inner_add_right, real_inner_smul_right, hwe₃, mul_zero, add_zero, hww,
          hwu_in]
        change α * (μ + 1) = s₀
        rw [add_comm μ 1]; dsimp [α]; exact div_mul_cancel₀ s₀ h1pμ_ne
      have hv_sq : ‖v‖ ^ 2 = 1 := by
        have hadd_e3 : ⟪u + w, e₃⟫ = 0 := by rw [inner_add_left, hue₃, hwe₃, add_zero]
        rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          real_inner_smul_left, real_inner_smul_right, hadd_e3, mul_zero, mul_zero, mul_zero,
          add_zero, mul_pow, mul_pow, sq_abs, sq_abs, hadd_sq, he₃, one_pow, mul_one]
        dsimp [α]; rw [hβ2]; field_simp [h1pμ_ne]; ring
      have hv_norm : ‖v‖ = 1 := by nlinarith only [hv_sq, norm_nonneg v]
      exact ⟨v, hv_norm, hu_v, (real_inner_comm w v).trans hw_v⟩

private lemma unit_interp_norm_ge {u w : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1)
    (hwneg : w ≠ -u) (t : ℝ) :
    Real.sqrt ((1 + ⟪u, w⟫) / 2) ≤ ‖(1 - t) • u + t • w‖ := by
  set μ : ℝ := ⟪u, w⟫
  have huw_add_ne : u + w ≠ 0 := fun h ↦ hwneg (eq_neg_of_add_eq_zero_right h)
  have hadd_sq : ‖u + w‖ ^ 2 = 2 * (1 + μ) := by
    rw [norm_add_sq_real, hu, hw, one_pow]; simp only [μ]; ring
  have hsub_sq : ‖u - w‖ ^ 2 = 2 * (1 - μ) := by
    rw [norm_sub_sq_real, hu, hw, one_pow]; simp only [μ]; ring
  have h1pμ : 0 < 1 + μ := by
    have hpos : 0 < ‖u + w‖ ^ 2 := pow_pos (norm_pos_iff.mpr huw_add_ne) 2
    linarith only [hpos, hadd_sq]
  have hμ_le : μ ≤ 1 := by
    have hnn : 0 ≤ ‖u - w‖ ^ 2 := sq_nonneg _
    linarith only [hnn, hsub_sq]
  have ht_half : 2 * t * (1 - t) ≤ 1 / 2 := by nlinarith only [sq_nonneg (t - 1 / 2)]
  have hprod_le : 2 * t * (1 - t) * (1 - μ) ≤ (1 / 2) * (1 - μ) :=
    mul_le_mul_of_nonneg_right ht_half (sub_nonneg.mpr hμ_le)
  have hnorm_sq : ‖(1 - t) • u + t • w‖ ^ 2 = 1 - 2 * t * (1 - t) * (1 - μ) := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      hu, hw, mul_one, mul_one, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]
    simp only [μ]
    ring
  have hge_sq : (1 + μ) / 2 ≤ ‖(1 - t) • u + t • w‖ ^ 2 := by linarith only [hnorm_sq, hprod_le]
  have hsqrt_sq : (Real.sqrt ((1 + μ) / 2)) ^ 2 = (1 + μ) / 2 :=
    Real.sq_sqrt (by linarith only [h1pμ])
  nlinarith only [hge_sq, hsqrt_sq, norm_nonneg ((1 - t) • u + t • w),
    Real.sqrt_nonneg ((1 + μ) / 2)]

private lemma norm_inv_smul_sub_le {m : ℝ} (hm : 0 < m)
    {x y : EuclideanSpace ℝ (Fin 3)} (hx : m ≤ ‖x‖) (hy : m ≤ ‖y‖) :
    ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ ≤ 2 * ‖x - y‖ / m := by
  have hx_pos : 0 < ‖x‖ := hm.trans_le hx
  have hy_pos : 0 < ‖y‖ := hm.trans_le hy
  have hid : ‖x‖⁻¹ • x - ‖y‖⁻¹ • y = ‖x‖⁻¹ • (x - y) + (‖x‖⁻¹ - ‖y‖⁻¹) • y := by
    rw [smul_sub, sub_smul]; abel
  rw [hid]
  have hterm1 : ‖‖x‖⁻¹ • (x - y)‖ ≤ ‖x - y‖ / m := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le), inv_mul_eq_div]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hm hx
  have hterm2 : ‖(‖x‖⁻¹ - ‖y‖⁻¹) • y‖ ≤ ‖x - y‖ / m := by
    rw [norm_smul, Real.norm_eq_abs]
    have hmul : |‖x‖⁻¹ - ‖y‖⁻¹| * ‖y‖ = |‖y‖ - ‖x‖| / ‖x‖ := by
      have hpos_div : |‖y‖| = ‖y‖ := abs_of_nonneg hy_pos.le
      calc |‖x‖⁻¹ - ‖y‖⁻¹| * ‖y‖ = |‖x‖⁻¹ - ‖y‖⁻¹| * |‖y‖| := by rw [hpos_div]
        _ = |(‖x‖⁻¹ - ‖y‖⁻¹) * ‖y‖| := (abs_mul _ _).symm
        _ = |(‖y‖ - ‖x‖) / ‖x‖| := by
            congr 1; field_simp [hx_pos.ne', hy_pos.ne']
        _ = |‖y‖ - ‖x‖| / ‖x‖ := by
            rw [abs_div, abs_of_pos hx_pos]
    rw [hmul]
    calc |‖y‖ - ‖x‖| / ‖x‖ ≤ ‖y - x‖ / ‖x‖ :=
          div_le_div_of_nonneg_right (abs_norm_sub_norm_le y x) hx_pos.le
      _ = ‖x - y‖ / ‖x‖ := by rw [norm_sub_rev]
      _ ≤ ‖x - y‖ / m := div_le_div_of_nonneg_left (norm_nonneg _) hm hx
  calc ‖‖x‖⁻¹ • (x - y) + (‖x‖⁻¹ - ‖y‖⁻¹) • y‖
      ≤ ‖‖x‖⁻¹ • (x - y)‖ + ‖(‖x‖⁻¹ - ‖y‖⁻¹) • y‖ := norm_add_le _ _
    _ ≤ ‖x - y‖ / m + ‖x - y‖ / m := add_le_add hterm1 hterm2
    _ = 2 * ‖x - y‖ / m := by ring

private lemma set_triple_231 {α : Type*} (a b c : α) : ({a, b, c} : Set α) = {c, a, b} := by
  ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

private lemma set_triple_321 {α : Type*} (a b c : α) : ({a, b, c} : Set α) = {c, b, a} := by
  ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

private lemma sphere_chord_sq_sub {a b c : ℝ} (hc : c ≠ 0) (hright : a ^ 2 + b ^ 2 = c ^ 2) :
    2 * (c / 2) ^ 2 * (1 - (b ^ 2 - a ^ 2) / c ^ 2) = a ^ 2 := by
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  field_simp [hc, hc2]
  linarith only [hright]

private lemma sphere_chord_sq_add {a b c : ℝ} (hc : c ≠ 0) (hright : a ^ 2 + b ^ 2 = c ^ 2) :
    2 * (c / 2) ^ 2 * (1 - -((b ^ 2 - a ^ 2) / c ^ 2)) = b ^ 2 := by
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  field_simp [hc, hc2]
  linarith only [hright]

private lemma goodSphere_of_inner_eq {κ : Type*} {p₀ p₁ p₂ : EuclideanSpace ℝ (Fin 3)}
    (hp₀₁ : p₀ ≠ p₁) (hp₀₂ : p₀ ≠ p₂)
    (hright : dist p₀ p₁ ^ 2 + dist p₀ p₂ ^ 2 = dist p₁ p₂ ^ 2)
    {col : EuclideanSpace ℝ (Fin 3) → κ} {r₀ b₀ : κ} (hrb : r₀ ≠ b₀)
    (hno_mono : ∀ T' : Set (EuclideanSpace ℝ (Fin 3)),
      Metric.IsIsometricCopy {p₀, p₁, p₂} T' → ¬ Metric.IsMonoSet col T')
    (hno_rain : ∀ T' : Set (EuclideanSpace ℝ (Fin 3)),
      Metric.IsIsometricCopy {p₀, p₁, p₂} T' → ¬ Metric.IsRainbowSet col T')
    (O : EuclideanSpace ℝ (Fin 3)) {u v : EuclideanSpace ℝ (Fin 3)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : ⟪u, v⟫ = (dist p₀ p₂ ^ 2 - dist p₀ p₁ ^ 2) / dist p₁ p₂ ^ 2)
    (hgood : IsGoodPair col (dist p₁ p₂) r₀ b₀
      (O + (dist p₁ p₂ / 2) • u) (O - (dist p₁ p₂ / 2) • u)) :
    IsGoodPair col (dist p₁ p₂) r₀ b₀
      (O + (dist p₁ p₂ / 2) • v) (O - (dist p₁ p₂ / 2) • v) := by
  obtain ⟨ha_pos, hb_pos, hc_pos, hp₁₂⟩ := rightTriangle_sides_pos hp₀₁ hp₀₂ hright
  let U := O + (dist p₁ p₂ / 2) • u
  let U' := O - (dist p₁ p₂ / 2) • u
  let V := O + (dist p₁ p₂ / 2) • v
  let V' := O - (dist p₁ p₂ / 2) • v
  have hR_nonneg : 0 ≤ dist p₁ p₂ / 2 := by positivity
  have hc_ne : dist p₁ p₂ ≠ 0 := hc_pos.ne'
  have hVV' : dist V V' = dist p₁ p₂ := by
    rw [dist_eq_norm, show V - V' = dist p₁ p₂ • v by simp only [V, V']; module,
      norm_smul, Real.norm_of_nonneg hc_pos.le, hv, mul_one]
  have hUV : dist U V = dist p₀ p₁ := (sq_eq_sq₀ dist_nonneg ha_pos.le).mp (by
    rw [sphere_dist_sq O hR_nonneg hu hv, huv]
    exact sphere_chord_sq_sub hc_ne hright)
  have hU'V : dist U' V = dist p₀ p₂ := (sq_eq_sq₀ dist_nonneg hb_pos.le).mp (by
    have hU'_eq : U' = O + (dist p₁ p₂ / 2) • (-u) := by simp only [U', smul_neg, sub_eq_add_neg]
    rw [hU'_eq, sphere_dist_sq O hR_nonneg (by rw [norm_neg, hu]) hv, inner_neg_left, huv]
    exact sphere_chord_sq_add hc_ne hright)
  have hUV' : dist U V' = dist p₀ p₂ := (sq_eq_sq₀ dist_nonneg hb_pos.le).mp (by
    have hV'_eq : V' = O + (dist p₁ p₂ / 2) • (-v) := by simp only [V', smul_neg, sub_eq_add_neg]
    rw [hV'_eq, sphere_dist_sq O hR_nonneg hu (by rw [norm_neg, hv]), inner_neg_right, huv]
    exact sphere_chord_sq_add hc_ne hright)
  have hU'V' : dist U' V' = dist p₀ p₁ := (sq_eq_sq₀ dist_nonneg ha_pos.le).mp (by
    have hU'_eq : U' = O + (dist p₁ p₂ / 2) • (-u) := by simp only [U', smul_neg, sub_eq_add_neg]
    have hV'_eq : V' = O + (dist p₁ p₂ / 2) • (-v) := by simp only [V', smul_neg, sub_eq_add_neg]
    rw [hU'_eq, hV'_eq, sphere_dist_sq O hR_nonneg (by rw [norm_neg, hu]) (by rw [norm_neg, hv]),
      inner_neg_neg, huv]
    exact sphere_chord_sq_sub hc_ne hright)
  have hperm : (dist p₀ p₁ = dist p₀ p₁ ∧ dist p₀ p₂ = dist p₀ p₂) ∨
      (dist p₀ p₁ = dist p₀ p₂ ∧ dist p₀ p₂ = dist p₀ p₁) := Or.inl ⟨rfl, rfl⟩
  obtain ⟨hgood_dist, hgood_col⟩ := isGoodPair_iff.mp hgood
  have hcopy_VUU' : Metric.IsIsometricCopy {p₀, p₁, p₂} {U, U', V} := by
    rw [set_triple_231 U U' V]
    exact isIsometricCopy_right_perm hp₀₁ hp₀₂ hp₁₂ hperm
      ((dist_comm V U).trans hUV) ((dist_comm V U').trans hU'V) hgood_dist
  have hcopy_V'U'U : Metric.IsIsometricCopy {p₀, p₁, p₂} {U, U', V'} := by
    rw [set_triple_321 U U' V']
    exact isIsometricCopy_right_perm hp₀₁ hp₀₂ hp₁₂ hperm
      ((dist_comm V' U').trans hU'V') ((dist_comm V' U).trans hUV')
      ((dist_comm U' U).trans hgood_dist)
  have hV_mem : col V = r₀ ∨ col V = b₀ :=
    not_rainbow_third_of_copy hrb hno_rain hcopy_VUU' hgood_col
  have hV'_mem : col V' = r₀ ∨ col V' = b₀ :=
    not_rainbow_third_of_copy hrb hno_rain hcopy_V'U'U hgood_col
  have hcopy_UVV' : Metric.IsIsometricCopy {p₀, p₁, p₂} {U, V, V'} :=
    isIsometricCopy_right_perm hp₀₁ hp₀₂ hp₁₂ hperm hUV hUV' hVV'
  have hcopy_U'V'V : Metric.IsIsometricCopy {p₀, p₁, p₂} {U', V', V} :=
    isIsometricCopy_right_perm hp₀₁ hp₀₂ hp₁₂ hperm hU'V' hU'V ((dist_comm V' V).trans hVV')
  have hVV'_ne : col V ≠ col V' := by
    intro hVV'_col
    rcases hgood_col with ⟨hUr, hU'b⟩ | ⟨hUb, hU'r⟩
    · rcases hV_mem with hVr | hVb
      · exact not_mono_of_copy hno_mono hcopy_UVV' (hUr.trans hVr.symm)
          (hUr.trans (hVr.symm.trans hVV'_col))
      · exact not_mono_of_copy hno_mono hcopy_U'V'V (hU'b.trans (hVb.symm.trans hVV'_col))
          (hU'b.trans hVb.symm)
    · rcases hV_mem with hVr | hVb
      · exact not_mono_of_copy hno_mono hcopy_U'V'V (hU'r.trans (hVr.symm.trans hVV'_col))
          (hU'r.trans hVr.symm)
      · exact not_mono_of_copy hno_mono hcopy_UVV' (hUb.trans hVb.symm)
          (hUb.trans (hVb.symm.trans hVV'_col))
  refine isGoodPair_iff.mpr ⟨hVV', ?_⟩
  rcases hV_mem with hVr | hVb
  · exact Or.inl ⟨hVr, hV'_mem.resolve_left (fun hV'r ↦ hVV'_ne (hVr.trans hV'r.symm))⟩
  · exact Or.inr ⟨hVb, hV'_mem.resolve_right (fun hV'b ↦ hVV'_ne (hVb.trans hV'b.symm))⟩

private lemma goodSphere_all {κ : Type*} {p₀ p₁ p₂ : EuclideanSpace ℝ (Fin 3)}
    (hp₀₁ : p₀ ≠ p₁) (hp₀₂ : p₀ ≠ p₂)
    (hle : dist p₀ p₁ ≤ dist p₀ p₂)
    (hright : dist p₀ p₁ ^ 2 + dist p₀ p₂ ^ 2 = dist p₁ p₂ ^ 2)
    {col : EuclideanSpace ℝ (Fin 3) → κ} {r₀ b₀ : κ} (hrb : r₀ ≠ b₀)
    (hno_mono : ∀ T' : Set (EuclideanSpace ℝ (Fin 3)),
      Metric.IsIsometricCopy {p₀, p₁, p₂} T' → ¬ Metric.IsMonoSet col T')
    (hno_rain : ∀ T' : Set (EuclideanSpace ℝ (Fin 3)),
      Metric.IsIsometricCopy {p₀, p₁, p₂} T' → ¬ Metric.IsRainbowSet col T')
    (O : EuclideanSpace ℝ (Fin 3)) {u₀ : EuclideanSpace ℝ (Fin 3)} (hu₀ : ‖u₀‖ = 1)
    (hgood₀ : IsGoodPair col (dist p₁ p₂) r₀ b₀
      (O + (dist p₁ p₂ / 2) • u₀) (O - (dist p₁ p₂ / 2) • u₀)) :
    ∀ w : EuclideanSpace ℝ (Fin 3), ‖w‖ = 1 →
      IsGoodPair col (dist p₁ p₂) r₀ b₀
        (O + (dist p₁ p₂ / 2) • w) (O - (dist p₁ p₂ / 2) • w) := by
  obtain ⟨ha_pos, _, hc_pos, _⟩ := rightTriangle_sides_pos hp₀₁ hp₀₂ hright
  set s₀ : ℝ := (dist p₀ p₂ ^ 2 - dist p₀ p₁ ^ 2) / dist p₁ p₂ ^ 2
  have hs₀_nonneg : 0 ≤ s₀ := by
    have hdiff : 0 ≤ dist p₀ p₂ ^ 2 - dist p₀ p₁ ^ 2 := by
      nlinarith only [hle, dist_nonneg (x := p₀) (y := p₁), dist_nonneg (x := p₀) (y := p₂)]
    exact div_nonneg hdiff (sq_nonneg _)
  have hs₀_lt : s₀ < 1 := by
    rw [div_lt_one (sq_pos_of_pos hc_pos)]
    have ha2 : 0 < dist p₀ p₁ ^ 2 := sq_pos_of_pos ha_pos
    linarith only [hright, ha2]
  have h1s₀ : 0 < 1 - s₀ ^ 2 := by
    rw [show 1 - s₀ ^ 2 = (1 - s₀) * (1 + s₀) by ring]
    exact mul_pos (sub_pos.mpr hs₀_lt) (by linarith only [hs₀_nonneg])
  set δ : ℝ := 2 * Real.sqrt (1 - s₀ ^ 2)
  have hδ_pos : 0 < δ := by positivity
  have hstep : ∀ u w : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 → ‖w‖ = 1 → ‖u - w‖ ≤ δ →
      IsGoodPair col (dist p₁ p₂) r₀ b₀ (O + (dist p₁ p₂ / 2) • u) (O - (dist p₁ p₂ / 2) • u) →
      IsGoodPair col (dist p₁ p₂) r₀ b₀ (O + (dist p₁ p₂ / 2) • w) (O - (dist p₁ p₂ / 2) • w) := by
    intro u w hu hw hdist hgu
    have hsq : ‖u - w‖ ^ 2 ≤ δ ^ 2 := by nlinarith only [hdist, norm_nonneg (u - w)]
    have hδ_sq : δ ^ 2 = 4 * (1 - s₀ ^ 2) := by
      dsimp [δ]; rw [mul_pow, Real.sq_sqrt h1s₀.le]; ring
    have hnorm_sub : ‖u - w‖ ^ 2 = 2 - 2 * ⟪u, w⟫ := by
      rw [norm_sub_sq_real, hu, hw, one_pow]; ring
    have hge : 2 * s₀ ^ 2 - 1 ≤ ⟪u, w⟫ := by linarith only [hsq, hδ_sq, hnorm_sub]
    obtain ⟨v, hv, huv, hvw⟩ := exists_unit_inner_pair_of_ge hs₀_nonneg hs₀_lt hu hw hge
    have hgv := goodSphere_of_inner_eq hp₀₁ hp₀₂ hright hrb hno_mono hno_rain O hu hv huv hgu
    exact goodSphere_of_inner_eq hp₀₁ hp₀₂ hright hrb hno_mono hno_rain O hv hw hvw hgv
  have hne_neg : ∀ w : EuclideanSpace ℝ (Fin 3), ‖w‖ = 1 → w ≠ -u₀ →
      IsGoodPair col (dist p₁ p₂) r₀ b₀ (O + (dist p₁ p₂ / 2) • w) (O - (dist p₁ p₂ / 2) • w) := by
    intro w hw hwneg
    have huw_add_ne : u₀ + w ≠ 0 := fun h ↦ hwneg (eq_neg_of_add_eq_zero_right h)
    have hadd_sq : ‖u₀ + w‖ ^ 2 = 2 * (1 + ⟪u₀, w⟫) := by
      rw [norm_add_sq_real, hu₀, hw, one_pow]; ring
    have h1p : 0 < (1 + ⟪u₀, w⟫) / 2 := by
      have hpos : 0 < ‖u₀ + w‖ ^ 2 := pow_pos (norm_pos_iff.mpr huw_add_ne) 2
      linarith only [hpos, hadd_sq]
    set m : ℝ := Real.sqrt ((1 + ⟪u₀, w⟫) / 2)
    have hm_pos : 0 < m := Real.sqrt_pos.mpr h1p
    obtain ⟨k, hk⟩ := exists_nat_gt (4 / (m * δ))
    let N : ℕ := k + 1
    have hN_pos : (0 : ℝ) < N := by positivity
    let x : ℕ → EuclideanSpace ℝ (Fin 3) := fun i ↦
      (1 - (i : ℝ) / N) • u₀ + ((i : ℝ) / N) • w
    let uhat : ℕ → EuclideanSpace ℝ (Fin 3) := fun i ↦ ‖x i‖⁻¹ • x i
    have hx_norm_ge : ∀ i ≤ N, m ≤ ‖x i‖ := fun i _ ↦
      unit_interp_norm_ge hu₀ hw hwneg ((i : ℝ) / N)
    have huhat_unit : ∀ i ≤ N, ‖uhat i‖ = 1 := fun i hi ↦ by
      have hpos : 0 < ‖x i‖ := hm_pos.trans_le (hx_norm_ge i hi)
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
    have hx0 : uhat 0 = u₀ := by
      have h0 : x 0 = u₀ := by simp [x]
      simp only [uhat, h0, hu₀, inv_one, one_smul]
    have hxN : uhat N = w := by
      have hN : x N = w := by simp [x]
      simp only [uhat, hN, hw, inv_one, one_smul]
    have hchain : ∀ i ≤ N, IsGoodPair col (dist p₁ p₂) r₀ b₀
        (O + (dist p₁ p₂ / 2) • uhat i) (O - (dist p₁ p₂ / 2) • uhat i) := by
      intro i hi
      induction i with
      | zero => rw [hx0]; exact hgood₀
      | succ i ih =>
        have hi_le : i ≤ N := Nat.le_of_succ_le hi
        have hdiff_x : x i - x (i + 1) = ((1 : ℝ) / N) • (u₀ - w) := by
          simp only [x, Nat.cast_add, Nat.cast_one]
          module
        have hnorm_wu : ‖u₀ - w‖ ≤ 2 := by
          calc ‖u₀ - w‖ ≤ ‖u₀‖ + ‖w‖ := norm_sub_le u₀ w
            _ = 2 := by rw [hu₀, hw]; norm_num
        have hnorm_dx : ‖x i - x (i + 1)‖ ≤ 2 / N := by
          rw [hdiff_x, norm_smul, Real.norm_of_nonneg (by positivity)]
          calc (1 / (N : ℝ)) * ‖u₀ - w‖ ≤ (1 / (N : ℝ)) * 2 := by gcongr
            _ = 2 / N := by ring
        have hdist_u : ‖uhat i - uhat (i + 1)‖ ≤ δ := by
          calc ‖uhat i - uhat (i + 1)‖
              ≤ 2 * ‖x i - x (i + 1)‖ / m :=
                norm_inv_smul_sub_le hm_pos (hx_norm_ge i hi_le) (hx_norm_ge (i + 1) hi)
            _ ≤ 2 * (2 / N) / m := by gcongr
            _ = 4 / (m * N) := by ring
            _ ≤ δ := by
                have hlt : 4 < (k : ℝ) * (m * δ) := (div_lt_iff₀ (mul_pos hm_pos hδ_pos)).mp hk
                have hkN : (k : ℝ) < (N : ℝ) := by dsimp [N]; push_cast; linarith
                have hlt2 : 4 < (N : ℝ) * (m * δ) :=
                  lt_trans hlt (mul_lt_mul_of_pos_right hkN (mul_pos hm_pos hδ_pos))
                rw [div_le_iff₀ (mul_pos hm_pos hN_pos)]
                linarith only [hlt2]
        exact hstep (uhat i) (uhat (i + 1)) (huhat_unit i hi_le) (huhat_unit (i + 1) hi) hdist_u
          (ih hi_le)
    rw [← hxN]
    exact hchain N le_rfl
  intro w hw
  by_cases hwneg : w = -u₀
  · subst hwneg
    have h1 : O + (dist p₁ p₂ / 2) • (-u₀) = O - (dist p₁ p₂ / 2) • u₀ := by
      simp [smul_neg, sub_eq_add_neg]
    have h2 : O - (dist p₁ p₂ / 2) • (-u₀) = O + (dist p₁ p₂ / 2) • u₀ := by simp [smul_neg]
    rw [h1, h2]
    exact hgood₀.symm
  · exact hne_neg w hw hwneg

end SphereChaining

/-! ### 3. Perpendicular-Plane Propagation and Global Two-Coloring -/

section PlanePropagation

private lemma goodPair_plane_step {κ : Type*} {p₀ p₁ p₂ : EuclideanSpace ℝ (Fin 3)}
    (hp₀₁ : p₀ ≠ p₁) (hp₀₂ : p₀ ≠ p₂) (hp₁₂ : p₁ ≠ p₂)
    {col : EuclideanSpace ℝ (Fin 3) → κ} {r₀ b₀ : κ} (hrb : r₀ ≠ b₀)
    (hno_mono : ∀ T' : Set (EuclideanSpace ℝ (Fin 3)),
      Metric.IsIsometricCopy {p₀, p₁, p₂} T' → ¬ Metric.IsMonoSet col T')
    (hno_rain : ∀ T' : Set (EuclideanSpace ℝ (Fin 3)),
      Metric.IsIsometricCopy {p₀, p₁, p₂} T' → ¬ Metric.IsRainbowSet col T')
    {ℓ₁ ℓ₂ : ℝ}
    (hperm : (ℓ₁ = dist p₀ p₁ ∧ ℓ₂ = dist p₀ p₂) ∨ (ℓ₁ = dist p₀ p₂ ∧ ℓ₂ = dist p₀ p₁))
    (hℓ_sq : ℓ₁ ^ 2 + ℓ₂ ^ 2 = dist p₁ p₂ ^ 2)
    {X Y Z : EuclideanSpace ℝ (Fin 3)}
    (hXY : IsGoodPair col ℓ₁ r₀ b₀ X Y) (hperp : ⟪Z - X, Y - X⟫ = 0) (hXZ : dist X Z = ℓ₂) :
    IsGoodPair col ℓ₁ r₀ b₀ Z (Z + (Y - X)) := by
  have hc_pos : 0 < dist p₁ p₂ := dist_pos.mpr hp₁₂
  obtain ⟨hXY_dist, hXY_col⟩ := isGoodPair_iff.mp hXY
  let W := Z + (Y - X)
  have hZW : dist Z W = ℓ₁ := by
    rw [dist_eq_norm, show Z - W = -(Y - X) by simp only [W]; module, norm_neg,
      ← dist_eq_norm, dist_comm]
    exact hXY_dist
  have hYW : dist Y W = ℓ₂ := by
    rw [dist_eq_norm, show Y - W = X - Z by simp only [W]; abel, ← dist_eq_norm]
    exact hXZ
  have hYX_sq : ‖Y - X‖ ^ 2 = ℓ₁ ^ 2 := by rw [← dist_eq_norm, dist_comm, hXY_dist]
  have hZX_sq : ‖Z - X‖ ^ 2 = ℓ₂ ^ 2 := by rw [← dist_eq_norm, dist_comm, hXZ]
  have hYZ : dist Y Z = dist p₁ p₂ := (sq_eq_sq₀ dist_nonneg hc_pos.le).mp (by
    rw [dist_eq_norm, show Y - Z = (Y - X) - (Z - X) by abel, norm_sub_sq_real,
      ← real_inner_comm (Y - X) (Z - X), hperp, hYX_sq, hZX_sq]
    linarith only [hℓ_sq])
  have hXW : dist X W = dist p₁ p₂ := (sq_eq_sq₀ dist_nonneg hc_pos.le).mp (by
    rw [dist_eq_norm, show X - W = -((Y - X) + (Z - X)) by simp only [W]; abel, norm_neg,
      norm_add_sq_real, ← real_inner_comm (Y - X) (Z - X), hperp, hYX_sq, hZX_sq]
    linarith only [hℓ_sq])
  have hcopy_XYZ : Metric.IsIsometricCopy {p₀, p₁, p₂} {X, Y, Z} :=
    isIsometricCopy_right_perm hp₀₁ hp₀₂ hp₁₂ hperm hXY_dist hXZ hYZ
  have hcopy_YXW : Metric.IsIsometricCopy {p₀, p₁, p₂} {Y, X, W} :=
    isIsometricCopy_right_perm hp₀₁ hp₀₂ hp₁₂ hperm ((dist_comm Y X).trans hXY_dist) hYW hXW
  have hZ_mem : col Z = r₀ ∨ col Z = b₀ :=
    not_rainbow_third_of_copy hrb hno_rain hcopy_XYZ hXY_col
  have hW_mem : col W = r₀ ∨ col W = b₀ :=
    not_rainbow_third_of_copy hrb hno_rain hcopy_YXW (isGoodPair_iff.mp hXY.symm).2
  have hcopy_ZWX : Metric.IsIsometricCopy {p₀, p₁, p₂} {Z, W, X} :=
    isIsometricCopy_right_perm hp₀₁ hp₀₂ hp₁₂ hperm hZW ((dist_comm Z X).trans hXZ)
      ((dist_comm W X).trans hXW)
  have hcopy_WZY : Metric.IsIsometricCopy {p₀, p₁, p₂} {W, Z, Y} :=
    isIsometricCopy_right_perm hp₀₁ hp₀₂ hp₁₂ hperm ((dist_comm W Z).trans hZW)
      ((dist_comm W Y).trans hYW) ((dist_comm Z Y).trans hYZ)
  have hZW_ne : col Z ≠ col W := by
    intro hZW_col
    rcases hXY_col with ⟨hXr, hYb⟩ | ⟨hXb, hYr⟩
    · rcases hZ_mem with hZr | hZb
      · exact not_mono_of_copy hno_mono hcopy_ZWX hZW_col (hZr.trans hXr.symm)
      · exact not_mono_of_copy hno_mono hcopy_WZY hZW_col.symm
          (hZW_col.symm.trans (hZb.trans hYb.symm))
    · rcases hZ_mem with hZr | hZb
      · exact not_mono_of_copy hno_mono hcopy_WZY hZW_col.symm
          (hZW_col.symm.trans (hZr.trans hYr.symm))
      · exact not_mono_of_copy hno_mono hcopy_ZWX hZW_col (hZb.trans hXb.symm)
  refine isGoodPair_iff.mpr ⟨hZW, ?_⟩
  rcases hZ_mem with hZr | hZb
  · exact Or.inl ⟨hZr, hW_mem.resolve_left (fun hWr ↦ hZW_ne (hZr.trans hWr.symm))⟩
  · exact Or.inr ⟨hZb, hW_mem.resolve_right (fun hWb ↦ hZW_ne (hZb.trans hWb.symm))⟩

private lemma goodPair_plane_all {κ : Type*} {p₀ p₁ p₂ : EuclideanSpace ℝ (Fin 3)}
    (hp₀₁ : p₀ ≠ p₁) (hp₀₂ : p₀ ≠ p₂) (hp₁₂ : p₁ ≠ p₂)
    {col : EuclideanSpace ℝ (Fin 3) → κ} {r₀ b₀ : κ} (hrb : r₀ ≠ b₀)
    (hno_mono : ∀ T' : Set (EuclideanSpace ℝ (Fin 3)),
      Metric.IsIsometricCopy {p₀, p₁, p₂} T' → ¬ Metric.IsMonoSet col T')
    (hno_rain : ∀ T' : Set (EuclideanSpace ℝ (Fin 3)),
      Metric.IsIsometricCopy {p₀, p₁, p₂} T' → ¬ Metric.IsRainbowSet col T')
    {ℓ₁ ℓ₂ : ℝ} (hℓ₁_pos : 0 < ℓ₁) (hℓ₂_pos : 0 < ℓ₂)
    (hperm : (ℓ₁ = dist p₀ p₁ ∧ ℓ₂ = dist p₀ p₂) ∨ (ℓ₁ = dist p₀ p₂ ∧ ℓ₂ = dist p₀ p₁))
    (hℓ_sq : ℓ₁ ^ 2 + ℓ₂ ^ 2 = dist p₁ p₂ ^ 2)
    {U V : EuclideanSpace ℝ (Fin 3)} (hUV : IsGoodPair col ℓ₁ r₀ b₀ U V) :
    ∀ Z : EuclideanSpace ℝ (Fin 3), ⟪Z - U, V - U⟫ = 0 →
      IsGoodPair col ℓ₁ r₀ b₀ Z (Z + (V - U)) := by
  let n : EuclideanSpace ℝ (Fin 3) := ℓ₁⁻¹ • (V - U)
  have hn : ‖n‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hℓ₁_pos.le), ← dist_eq_norm, dist_comm,
      (isGoodPair_iff.mp hUV).1, inv_mul_cancel₀ hℓ₁_pos.ne']
  have hVU_eq : V - U = ℓ₁ • n := by
    simp only [n, smul_smul, mul_inv_cancel₀ hℓ₁_pos.ne', one_smul]
  have hperp_iff : ∀ W : EuclideanSpace ℝ (Fin 3), ⟪W, V - U⟫ = 0 ↔ ⟪W, n⟫ = 0 := fun W ↦ by
    rw [hVU_eq, real_inner_smul_right, mul_eq_zero, or_iff_right hℓ₁_pos.ne']
  have hclose : ∀ X Z : EuclideanSpace ℝ (Fin 3), ⟪X - U, n⟫ = 0 → ⟪Z - U, n⟫ = 0 →
      0 < dist X Z → dist X Z ≤ 2 * ℓ₂ →
      IsGoodPair col ℓ₁ r₀ b₀ X (X + (V - U)) →
      IsGoodPair col ℓ₁ r₀ b₀ Z (Z + (V - U)) := by
    intro X Z hXn hZn hpos hle hX
    set r := dist X Z
    let u₀ : EuclideanSpace ℝ (Fin 3) := r⁻¹ • (Z - X)
    have hu₀ : ‖u₀‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), ← dist_eq_norm, dist_comm,
        inv_mul_cancel₀ hpos.ne']
    have hn_u₀ : ⟪n, u₀⟫ = 0 := by
      have hZX : Z - X = (Z - U) - (X - U) := by abel
      dsimp [u₀]
      rw [hZX, real_inner_smul_right, real_inner_comm, inner_sub_left, hZn, hXn, sub_zero,
        mul_zero]
    let u₁ : EuclideanSpace ℝ (Fin 3) := n.cross u₀
    have hu₁_sq : ‖u₁‖ ^ 2 = 1 := by
      dsimp [u₁]; rw [EuclideanSpace.norm_sq_cross, hn, hu₀, hn_u₀]; ring
    have hu₁ : ‖u₁‖ = 1 := by nlinarith only [hu₁_sq, norm_nonneg u₁]
    have hn_u₁ : ⟪n, u₁⟫ = 0 := EuclideanSpace.inner_self_cross n u₀
    have hu₀₁ : ⟪u₀, u₁⟫ = 0 := EuclideanSpace.inner_cross_self n u₀
    have hrad : 0 ≤ ℓ₂ ^ 2 - (r / 2) ^ 2 := by nlinarith only [hle, hpos, hℓ₂_pos]
    set h := Real.sqrt (ℓ₂ ^ 2 - (r / 2) ^ 2)
    have hh2 : h ^ 2 = ℓ₂ ^ 2 - (r / 2) ^ 2 := Real.sq_sqrt hrad
    let M : EuclideanSpace ℝ (Fin 3) := X + (r / 2) • u₀ + h • u₁
    have hcomb_M := norm_sq_orthonormal_comb hn hu₀ hu₁
      (real_inner_comm u₀ n ▸ hn_u₀) (real_inner_comm u₁ n ▸ hn_u₁) hu₀₁
    have hdXM : dist X M = ℓ₂ := (sq_eq_sq₀ dist_nonneg hℓ₂_pos.le).mp (by
      rw [dist_eq_norm, show X - M = (0 : ℝ) • n + (-(r / 2)) • u₀ + (-h) • u₁ by
        simp only [M]; module, hcomb_M]
      linarith only [hh2])
    have hZX_eq : Z - X = r • u₀ := by
      simp only [u₀, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
    have hdMZ : dist M Z = ℓ₂ := (sq_eq_sq₀ dist_nonneg hℓ₂_pos.le).mp (by
      rw [dist_comm, dist_eq_norm,
        show Z - M = (Z - X) - ((r / 2) • u₀ + h • u₁) by simp only [M]; abel, hZX_eq,
        show r • u₀ - ((r / 2) • u₀ + h • u₁) =
          (0 : ℝ) • n + (r / 2) • u₀ + (-h) • u₁ by module,
        hcomb_M]
      linarith only [hh2])
    have hMX_n : ⟪M - X, n⟫ = 0 := by
      have h1 : ⟪u₀, n⟫ = 0 := by rw [real_inner_comm]; exact hn_u₀
      have h2 : ⟪u₁, n⟫ = 0 := by rw [real_inner_comm]; exact hn_u₁
      have hsub : M - X = (r / 2) • u₀ + h • u₁ := by dsimp [M]; abel
      have h1' : ⟪(r / 2) • u₀, n⟫ = (r / 2) * ⟪u₀, n⟫ := real_inner_smul_left _ _ _
      have h2' : ⟪h • u₁, n⟫ = h * ⟪u₁, n⟫ := real_inner_smul_left _ _ _
      rw [hsub, inner_add_left, h1', h2', h1, h2]; ring
    have hMX_perp : ⟪M - X, (X + (V - U)) - X⟫ = 0 := by
      rw [show (X + (V - U)) - X = V - U by abel, hperp_iff]; exact hMX_n
    have hM_good : IsGoodPair col ℓ₁ r₀ b₀ M (M + (V - U)) := by
      have h := goodPair_plane_step hp₀₁ hp₀₂ hp₁₂ hrb hno_mono hno_rain hperm hℓ_sq hX
        hMX_perp hdXM
      simpa only [add_sub_cancel_left] using h
    have hZM_n : ⟪Z - M, n⟫ = 0 := by
      have hMU_n : ⟪M - U, n⟫ = 0 := by
        rw [show M - U = (M - X) + (X - U) by abel, inner_add_left, hMX_n, hXn, add_zero]
      rw [show Z - M = (Z - U) - (M - U) by abel, inner_sub_left, hZn, hMU_n, sub_zero]
    have hZM_perp : ⟪Z - M, (M + (V - U)) - M⟫ = 0 := by
      rw [show (M + (V - U)) - M = V - U by abel, hperp_iff]; exact hZM_n
    have hZ_good := goodPair_plane_step hp₀₁ hp₀₂ hp₁₂ hrb hno_mono hno_rain hperm hℓ_sq
      hM_good hZM_perp hdMZ
    simpa only [add_sub_cancel_left] using hZ_good
  intro Z hZU_perp
  have hZU_n : ⟪Z - U, n⟫ = 0 := (hperp_iff (Z - U)).mp hZU_perp
  by_cases hZU : Z = U
  · subst hZU; simpa only [add_sub_cancel] using hUV
  obtain ⟨k, hk⟩ := exists_nat_gt (dist U Z / ℓ₂)
  let m : ℕ := k + 1
  have hm_pos : (0 : ℝ) < m := by positivity
  let pts : ℕ → EuclideanSpace ℝ (Fin 3) := fun i ↦ U + ((i : ℝ) / (m : ℝ)) • (Z - U)
  have hpts_n : ∀ i : ℕ, ⟪pts i - U, n⟫ = 0 := fun i ↦ by
    rw [show pts i - U = ((i : ℝ) / (m : ℝ)) • (Z - U) by simp only [pts]; abel,
      real_inner_smul_left, hZU_n, mul_zero]
  have hpts_good : ∀ i ≤ m, IsGoodPair col ℓ₁ r₀ b₀ (pts i) (pts i + (V - U)) := by
    intro i hi
    induction i with
    | zero => simpa [pts] using hUV
    | succ i ih =>
      have hi_le : i ≤ m := Nat.le_of_succ_le hi
      have hstep_dist : dist (pts i) (pts (i + 1)) = dist U Z / (m : ℝ) := by
        have hdiff : pts i - pts (i + 1) = (-(1 / (m : ℝ))) • (Z - U) := by
          simp only [pts, Nat.cast_add, Nat.cast_one]; module
        rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, abs_neg,
          abs_of_nonneg (by positivity), ← dist_eq_norm, dist_comm, one_div]; ring
      have hpos : 0 < dist (pts i) (pts (i + 1)) := by
        rw [hstep_dist]; exact div_pos (dist_pos.mpr (Ne.symm hZU)) hm_pos
      have hle_d : dist (pts i) (pts (i + 1)) ≤ 2 * ℓ₂ := by
        rw [hstep_dist]
        have hlt : dist U Z < (k : ℝ) * ℓ₂ := (div_lt_iff₀ hℓ₂_pos).mp hk
        have h1 : dist U Z / (m : ℝ) ≤ ℓ₂ :=
          (div_le_iff₀ hm_pos).mpr (by dsimp [m]; push_cast; nlinarith only [hlt, hℓ₂_pos])
        linarith only [h1, hℓ₂_pos]
      exact hclose (pts i) (pts (i + 1)) (hpts_n i) (hpts_n (i + 1)) hpos hle_d (ih hi_le)
  have hlast : pts m = Z := by simp [pts]
  rw [← hlast]
  exact hpts_good m le_rfl

private lemma color_mem_everywhere {κ : Type*} {p₀ p₁ p₂ : EuclideanSpace ℝ (Fin 3)}
    (hp₀₁ : p₀ ≠ p₁) (hp₀₂ : p₀ ≠ p₂)
    (hright : dist p₀ p₁ ^ 2 + dist p₀ p₂ ^ 2 = dist p₁ p₂ ^ 2)
    {col : EuclideanSpace ℝ (Fin 3) → κ} {r₀ b₀ : κ} (hrb : r₀ ≠ b₀)
    (hno_mono : ∀ T' : Set (EuclideanSpace ℝ (Fin 3)),
      Metric.IsIsometricCopy {p₀, p₁, p₂} T' → ¬ Metric.IsMonoSet col T')
    (hno_rain : ∀ T' : Set (EuclideanSpace ℝ (Fin 3)),
      Metric.IsIsometricCopy {p₀, p₁, p₂} T' → ¬ Metric.IsRainbowSet col T')
    {ℓ₁ ℓ₂ : ℝ} (hℓ₁_pos : 0 < ℓ₁) (hℓ₂_pos : 0 < ℓ₂)
    (hperm : (ℓ₁ = dist p₀ p₁ ∧ ℓ₂ = dist p₀ p₂) ∨ (ℓ₁ = dist p₀ p₂ ∧ ℓ₂ = dist p₀ p₁))
    (hℓ_sq : ℓ₁ ^ 2 + ℓ₂ ^ 2 = dist p₁ p₂ ^ 2)
    {U₀ V₀ : EuclideanSpace ℝ (Fin 3)} (hU₀V₀ : IsGoodPair col ℓ₁ r₀ b₀ U₀ V₀) :
    ∀ P : EuclideanSpace ℝ (Fin 3), col P = r₀ ∨ col P = b₀ := by
  obtain ⟨ha_pos, hb_pos, hc_pos, hp₁₂⟩ := rightTriangle_sides_pos hp₀₁ hp₀₂ hright
  let n : EuclideanSpace ℝ (Fin 3) := ℓ₁⁻¹ • (V₀ - U₀)
  have hn : ‖n‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hℓ₁_pos.le), ← dist_eq_norm, dist_comm,
      (isGoodPair_iff.mp hU₀V₀).1, inv_mul_cancel₀ hℓ₁_pos.ne']
  obtain ⟨e₁, e₂, he₁, he₂, hne₁, hne₂, he₁₂⟩ := exists_orthonormal_frame n hn
  have hnorm := norm_sq_orthonormal_comb hn he₁ he₂ hne₁ hne₂ he₁₂
  have hnn : ⟪n, n⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn, one_pow]
  have hVU_eq : V₀ - U₀ = ℓ₁ • n := by
    simp only [n, smul_smul, mul_inv_cancel₀ hℓ₁_pos.ne', one_smul]
  have hplane : ∀ X : EuclideanSpace ℝ (Fin 3), ⟪X - U₀, n⟫ = 0 → col X = r₀ ∨ col X = b₀ := by
    intro X hXn
    have hX_perp : ⟪X - U₀, V₀ - U₀⟫ = 0 := by
      rw [hVU_eq, real_inner_smul_right, hXn, mul_zero]
    exact (goodPair_plane_all hp₀₁ hp₀₂ hp₁₂ hrb hno_mono hno_rain hℓ₁_pos hℓ₂_pos hperm hℓ_sq
      hU₀V₀ X hX_perp).col_left_mem
  intro P
  let P₀ : EuclideanSpace ℝ (Fin 3) := P - ⟪P - U₀, n⟫ • n
  let W : EuclideanSpace ℝ (Fin 3) := P₀ + dist p₀ p₁ • e₁
  let Z : EuclideanSpace ℝ (Fin 3) := P₀ + dist p₀ p₂ • e₂
  have hP₀_n : ⟪P₀ - U₀, n⟫ = 0 := by
    rw [show P₀ - U₀ = (P - U₀) - ⟪P - U₀, n⟫ • n by dsimp [P₀]; abel,
      inner_sub_left, real_inner_smul_left, hnn, mul_one, sub_self]
  have hW_n : ⟪W - U₀, n⟫ = 0 := by
    have he₁n : ⟪e₁, n⟫ = 0 := by rw [real_inner_comm]; exact hne₁
    rw [show W - U₀ = (P₀ - U₀) + dist p₀ p₁ • e₁ by dsimp [W]; abel,
      inner_add_left, real_inner_smul_left, hP₀_n, he₁n, mul_zero, add_zero]
  have hZ_n : ⟪Z - U₀, n⟫ = 0 := by
    have he₂n : ⟪e₂, n⟫ = 0 := by rw [real_inner_comm]; exact hne₂
    rw [show Z - U₀ = (P₀ - U₀) + dist p₀ p₂ • e₂ by dsimp [Z]; abel,
      inner_add_left, real_inner_smul_left, hP₀_n, he₂n, mul_zero, add_zero]
  have hP₀_mem : col P₀ = r₀ ∨ col P₀ = b₀ := hplane P₀ hP₀_n
  have hW_mem : col W = r₀ ∨ col W = b₀ := hplane W hW_n
  have hZ_mem : col Z = r₀ ∨ col Z = b₀ := hplane Z hZ_n
  have hdP₀W : dist P₀ W = dist p₀ p₁ := (sq_eq_sq₀ dist_nonneg ha_pos.le).mp (by
    rw [dist_eq_norm, show P₀ - W = (0 : ℝ) • n + (-dist p₀ p₁) • e₁ + (0 : ℝ) • e₂ by
      simp only [W]; module, hnorm]
    ring)
  have hdP₀Z : dist P₀ Z = dist p₀ p₂ := (sq_eq_sq₀ dist_nonneg hb_pos.le).mp (by
    rw [dist_eq_norm, show P₀ - Z = (0 : ℝ) • n + (0 : ℝ) • e₁ + (-dist p₀ p₂) • e₂ by
      simp only [Z]; module, hnorm]
    ring)
  have hdWZ : dist W Z = dist p₁ p₂ := (sq_eq_sq₀ dist_nonneg hc_pos.le).mp (by
    rw [dist_eq_norm, show W - Z = (0 : ℝ) • n + dist p₀ p₁ • e₁ + (-dist p₀ p₂) • e₂ by
      simp only [W, Z]; module, hnorm]
    linarith only [hright])
  have hcopy_PWZ : Metric.IsIsometricCopy {p₀, p₁, p₂} {P₀, W, Z} :=
    Metric.isIsometricCopy_triple_of_dist_eq hp₀₁ hp₀₂ hp₁₂ hdP₀W.symm hdP₀Z.symm hdWZ.symm
  have hnot_both : ¬ (col P₀ = col W ∧ col P₀ = col Z) := fun ⟨hPW, hPZ⟩ ↦
    not_mono_of_copy hno_mono hcopy_PWZ hPW hPZ
  by_cases hPW : col P₀ = col W
  · have hPZ : col P₀ ≠ col Z := fun h ↦ hnot_both ⟨hPW, h⟩
    have hP₀Z_good : IsGoodPair col (dist p₀ p₂) r₀ b₀ P₀ Z := by
      refine isGoodPair_iff.mpr ⟨hdP₀Z, ?_⟩
      rcases hP₀_mem with hPr | hPb
      · exact Or.inl ⟨hPr, hZ_mem.resolve_left (fun hZr ↦ hPZ (hPr.trans hZr.symm))⟩
      · exact Or.inr ⟨hPb, hZ_mem.resolve_right (fun hZb ↦ hPZ (hPb.trans hZb.symm))⟩
    have hPP₀_perp : ⟪P - P₀, Z - P₀⟫ = 0 := by
      have hsub1 : P - P₀ = ⟪P - U₀, n⟫ • n := by dsimp [P₀]; abel
      have hsub2 : Z - P₀ = dist p₀ p₂ • e₂ := by dsimp [Z]; abel
      have hne₂' : ⟪n, dist p₀ p₂ • e₂⟫ = 0 := by rw [real_inner_smul_right, hne₂, mul_zero]
      rw [hsub1, hsub2]
      calc ⟪⟪P - U₀, n⟫ • n, dist p₀ p₂ • e₂⟫
          = ⟪P - U₀, n⟫ * ⟪n, dist p₀ p₂ • e₂⟫ := real_inner_smul_left _ _ _
        _ = 0 := by rw [hne₂', mul_zero]
    exact (goodPair_plane_all hp₀₁ hp₀₂ hp₁₂ hrb hno_mono hno_rain hb_pos ha_pos
      (Or.inr ⟨rfl, rfl⟩) (by linarith only [hright]) hP₀Z_good P hPP₀_perp).col_left_mem
  · have hP₀W_good : IsGoodPair col (dist p₀ p₁) r₀ b₀ P₀ W := by
      refine isGoodPair_iff.mpr ⟨hdP₀W, ?_⟩
      rcases hP₀_mem with hPr | hPb
      · exact Or.inl ⟨hPr, hW_mem.resolve_left (fun hWr ↦ hPW (hPr.trans hWr.symm))⟩
      · exact Or.inr ⟨hPb, hW_mem.resolve_right (fun hWb ↦ hPW (hPb.trans hWb.symm))⟩
    have hPP₀_perp : ⟪P - P₀, W - P₀⟫ = 0 := by
      have hsub1 : P - P₀ = ⟪P - U₀, n⟫ • n := by dsimp [P₀]; abel
      have hsub2 : W - P₀ = dist p₀ p₁ • e₁ := by dsimp [W]; abel
      have hne₁' : ⟪n, dist p₀ p₁ • e₁⟫ = 0 := by rw [real_inner_smul_right, hne₁, mul_zero]
      rw [hsub1, hsub2]
      calc ⟪⟪P - U₀, n⟫ • n, dist p₀ p₁ • e₁⟫
          = ⟪P - U₀, n⟫ * ⟪n, dist p₀ p₁ • e₁⟫ := real_inner_smul_left _ _ _
        _ = 0 := by rw [hne₁', mul_zero]
    exact (goodPair_plane_all hp₀₁ hp₀₂ hp₁₂ hrb hno_mono hno_rain ha_pos hb_pos
      (Or.inl ⟨rfl, rfl⟩) hright hP₀W_good P hPP₀_perp).col_left_mem

end PlanePropagation

/-! ### 4. Main Theorems: Cheng--Xu Theorem 1, Part 2 -/

section MainTheorems

private lemma rightTriangle_canonical_ramsey_finThree_of_le
    {p₀ p₁ p₂ : EuclideanSpace ℝ (Fin 3)} (hp₀₁ : p₀ ≠ p₁) (hp₀₂ : p₀ ≠ p₂)
    (hle : dist p₀ p₁ ≤ dist p₀ p₂)
    (hright : dist p₀ p₁ ^ 2 + dist p₀ p₂ ^ 2 = dist p₁ p₂ ^ 2) :
    Metric.HasCanonicalRamsey (Set.univ : Set (EuclideanSpace ℝ (Fin 3))) {p₀, p₁, p₂} := by
  classical
  rw [Metric.hasCanonicalRamsey_iff, Metric.hasCanonicalRamseyArrow_univ_iff]
  intro κ col
  by_contra hnone
  push Not at hnone
  obtain ⟨hno_mono, hno_rain⟩ := hnone
  obtain ⟨ha_pos, hb_pos, hc_pos, _⟩ := rightTriangle_sides_pos hp₀₁ hp₀₂ hright
  have hex_two : ∃ Y₁ Y₂ : EuclideanSpace ℝ (Fin 3), col Y₁ ≠ col Y₂ := by
    by_contra hconst
    push Not at hconst
    exact hno_mono {p₀, p₁, p₂} (Metric.IsIsometricCopy.refl _) ⟨col p₀, fun x _ ↦ hconst x p₀⟩
  obtain ⟨Y₁, Y₂, hY₁₂⟩ := hex_two
  obtain ⟨A, B, hAB, hcolAB⟩ := exists_diff_color_pair_of_dist hc_pos col hY₁₂
  set r₀ : κ := col A
  set b₀ : κ := col B
  let O : EuclideanSpace ℝ (Fin 3) := (1 / 2 : ℝ) • (A + B)
  set R : ℝ := dist p₁ p₂ / 2
  have hR_pos : 0 < R := by positivity
  let uA : EuclideanSpace ℝ (Fin 3) := R⁻¹ • (A - O)
  have hAO_eq : A - O = (1 / 2 : ℝ) • (A - B) := by
    simp only [O]; module
  have huA : ‖uA‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le), hAO_eq, norm_smul,
      Real.norm_of_nonneg (by norm_num), ← dist_eq_norm, hAB]
    dsimp [R]; field_simp [hc_pos.ne']
  have hA_eq : O + R • uA = A := by
    have hRu : R • uA = A - O := by
      simp only [uA, smul_smul, mul_inv_cancel₀ hR_pos.ne', one_smul]
    rw [hRu]; abel
  have hB_eq : O - R • uA = B := by
    have hRu : R • uA = A - O := by
      simp only [uA, smul_smul, mul_inv_cancel₀ hR_pos.ne', one_smul]
    rw [hRu]
    simp only [O]; module
  have hgood₀ : IsGoodPair col (dist p₁ p₂) r₀ b₀ (O + R • uA) (O - R • uA) := by
    rw [hA_eq, hB_eq]
    exact isGoodPair_iff.mpr ⟨hAB, Or.inl ⟨rfl, rfl⟩⟩
  have hsphere := goodSphere_all hp₀₁ hp₀₂ hle hright hcolAB hno_mono hno_rain O huA hgood₀
  obtain ⟨e, _, he, _, hue, _, _⟩ := exists_orthonormal_frame uA huA
  set s₀ : ℝ := (dist p₀ p₂ ^ 2 - dist p₀ p₁ ^ 2) / dist p₁ p₂ ^ 2
  have hs₀_nonneg : 0 ≤ s₀ := by
    have hdiff : 0 ≤ dist p₀ p₂ ^ 2 - dist p₀ p₁ ^ 2 := by
      nlinarith only [hle, dist_nonneg (x := p₀) (y := p₁), dist_nonneg (x := p₀) (y := p₂)]
    exact div_nonneg hdiff (sq_nonneg _)
  have hs₀_lt : s₀ < 1 := by
    rw [div_lt_one (sq_pos_of_pos hc_pos)]
    have ha2 : 0 < dist p₀ p₁ ^ 2 := sq_pos_of_pos ha_pos
    linarith only [hright, ha2]
  have h1s₀ : 0 ≤ 1 - s₀ ^ 2 := by
    rw [show 1 - s₀ ^ 2 = (1 - s₀) * (1 + s₀) by ring]
    exact mul_nonneg (sub_nonneg.mpr hs₀_lt.le) (by linarith only [hs₀_nonneg])
  set t := Real.sqrt (1 - s₀ ^ 2)
  have ht2 : t ^ 2 = 1 - s₀ ^ 2 := Real.sq_sqrt h1s₀
  let v₀ : EuclideanSpace ℝ (Fin 3) := s₀ • uA + t • e
  have huAuA : ⟪uA, uA⟫ = 1 := by rw [real_inner_self_eq_norm_sq, huA, one_pow]
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  have heu : ⟪e, uA⟫ = 0 := by rw [real_inner_comm]; exact hue
  have hv₀_sq : ‖v₀‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [v₀, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      huAuA, hee, hue, heu]
    have hring : s₀ * (s₀ * 1) + s₀ * (t * 0) + (t * (s₀ * 0) + t * (t * 1)) =
        s₀ ^ 2 + t ^ 2 := by ring
    rw [hring, ht2]; ring
  have hv₀ : ‖v₀‖ = 1 := by nlinarith only [hv₀_sq, norm_nonneg v₀]
  have huv₀ : ⟪uA, v₀⟫ = s₀ := by
    simp only [v₀, inner_add_right, real_inner_smul_right, huAuA, hue]
    ring
  let V₀ := O + R • v₀
  have hdAV₀ : dist A V₀ = dist p₀ p₁ := (sq_eq_sq₀ dist_nonneg ha_pos.le).mp (by
    rw [← hA_eq, sphere_dist_sq O hR_pos.le huA hv₀, huv₀]
    dsimp [R, s₀]; field_simp [hc_pos.ne']; linarith only [hright])
  have hdBV₀ : dist B V₀ = dist p₀ p₂ := (sq_eq_sq₀ dist_nonneg hb_pos.le).mp (by
    have hB_eq' : B = O + R • (-uA) := by rw [← hB_eq]; simp [smul_neg, sub_eq_add_neg]
    rw [hB_eq', sphere_dist_sq O hR_pos.le (by rw [norm_neg, huA]) hv₀, inner_neg_left, huv₀]
    dsimp [R, s₀]; field_simp [hc_pos.ne']; linarith only [hright])
  have hV₀_mem : col V₀ = r₀ ∨ col V₀ = b₀ := (hsphere v₀ hv₀).col_left_mem
  have htwo_col : ∀ P : EuclideanSpace ℝ (Fin 3), col P = r₀ ∨ col P = b₀ := by
    rcases hV₀_mem with hVr | hVb
    · have hBV₀ : IsGoodPair col (dist p₀ p₂) r₀ b₀ B V₀ :=
        isGoodPair_iff.mpr ⟨hdBV₀, Or.inr ⟨rfl, hVr⟩⟩
      exact color_mem_everywhere hp₀₁ hp₀₂ hright hcolAB hno_mono hno_rain hb_pos ha_pos
        (Or.inr ⟨rfl, rfl⟩) (by linarith only [hright]) hBV₀
    · have hAV₀ : IsGoodPair col (dist p₀ p₁) r₀ b₀ A V₀ :=
        isGoodPair_iff.mpr ⟨hdAV₀, Or.inl ⟨rfl, hVb⟩⟩
      exact color_mem_everywhere hp₀₁ hp₀₂ hright hcolAB hno_mono hno_rain ha_pos hb_pos
        (Or.inl ⟨rfl, rfl⟩) hright hAV₀
  let col₂ : EuclideanSpace ℝ (Fin 3) → Fin 2 := fun x ↦ if col x = r₀ then 0 else 1
  obtain ⟨T', hcopy, j, hj⟩ :=
    (Metric.hasRamseyArrow_univ_iff.mp
      (EuclideanSpace.rightTriangle_twoColorRamsey_finThree hp₀₁ hp₀₂ hright)) col₂
  apply hno_mono T' hcopy
  fin_cases j
  · refine ⟨r₀, fun x hx ↦ ?_⟩
    have h0 : col₂ x = 0 := hj x hx
    by_cases hxr : col x = r₀
    · exact hxr
    · simp [col₂, hxr] at h0
  · refine ⟨b₀, fun x hx ↦ ?_⟩
    have h1 : col₂ x = 1 := hj x hx
    by_cases hxr : col x = r₀
    · simp [col₂, hxr] at h1
    · exact (htwo_col x).resolve_left hxr

/-- **Cheng--Xu Theorem 1, Part 2**: for every non-degenerate right triangle
$\{p_0, p_1, p_2\} \subset \mathbb{R}^3$ satisfying
$\mathrm{dist}(p_0, p_1)^2 + \mathrm{dist}(p_0, p_2)^2 = \mathrm{dist}(p_1, p_2)^2$, every coloring
of $\mathbb{R}^3$ (with an arbitrary palette) contains either a monochromatic or a rainbow isometric
copy of $\{p_0, p_1, p_2\}$. -/
theorem rightTriangle_canonical_ramsey_finThree {p₀ p₁ p₂ : EuclideanSpace ℝ (Fin 3)}
    (hp₀₁ : p₀ ≠ p₁) (hp₀₂ : p₀ ≠ p₂)
    (hright : dist p₀ p₁ ^ 2 + dist p₀ p₂ ^ 2 = dist p₁ p₂ ^ 2) :
    Metric.HasCanonicalRamsey (Set.univ : Set (EuclideanSpace ℝ (Fin 3))) {p₀, p₁, p₂} := by
  rcases le_total (dist p₀ p₁) (dist p₀ p₂) with hle | hge
  · exact rightTriangle_canonical_ramsey_finThree_of_le hp₀₁ hp₀₂ hle hright
  · rw [show ({p₀, p₁, p₂} : Set (EuclideanSpace ℝ (Fin 3))) = {p₀, p₂, p₁} by
      ext w; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto]
    exact rightTriangle_canonical_ramsey_finThree_of_le hp₀₂ hp₀₁ hge
      (by rw [dist_comm p₂ p₁]; linarith only [hright])

/-- Inner-product formulation of `rightTriangle_canonical_ramsey_finThree`:
if `p₀ ≠ p₁`, `p₀ ≠ p₂`, and `⟪p₀ - p₁, p₀ - p₂⟫ = 0` in $\mathbb{R}^3$, then
$\mathbb{R}^3 \to_{\mathbf{MR}} \{p_0, p_1, p_2\}$. -/
theorem rightTriangle_canonical_ramsey_finThree_of_inner {p₀ p₁ p₂ : EuclideanSpace ℝ (Fin 3)}
    (hp₀₁ : p₀ ≠ p₁) (hp₀₂ : p₀ ≠ p₂) (hperp : inner ℝ (p₀ - p₁) (p₀ - p₂) = 0) :
    Metric.HasCanonicalRamsey (Set.univ : Set (EuclideanSpace ℝ (Fin 3))) {p₀, p₁, p₂} := by
  have hpol := EuclideanSpace.norm_sub_sq_add_norm_sub_sq_sub_eq_two_mul_inner p₀ p₁ p₂
  rw [hperp, mul_zero] at hpol
  exact rightTriangle_canonical_ramsey_finThree hp₀₁ hp₀₂
    (by simp only [dist_eq_norm]; linarith only [hpol])

private lemma finThree_dist_sq_pts' (a₀ a₁ a₂ b₀ b₁ b₂ : ℝ) :
    dist (!₂[a₀, a₁, a₂] : EuclideanSpace ℝ (Fin 3)) (!₂[b₀, b₁, b₂]) ^ 2 =
      (a₀ - b₀) ^ 2 + (a₁ - b₁) ^ 2 + (a₂ - b₂) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]; simp [Real.dist_eq, sq_abs]

private lemma finThree_dist_eq_of_sq' {a₀ a₁ a₂ b₀ b₁ b₂ r : ℝ} (hr : 0 ≤ r)
    (h : (a₀ - b₀) ^ 2 + (a₁ - b₁) ^ 2 + (a₂ - b₂) ^ 2 = r ^ 2) :
    dist (!₂[a₀, a₁, a₂] : EuclideanSpace ℝ (Fin 3)) (!₂[b₀, b₁, b₂]) = r :=
  (sq_eq_sq₀ dist_nonneg hr).mp ((finThree_dist_sq_pts' a₀ a₁ a₂ b₀ b₁ b₂).trans h)

/-- Ambient-dimension formulation of **Cheng--Xu Theorem 1, Part 2**: for every
right triangle $\{p_0, p_1, p_2\} \subset \mathbb{R}^d$ with
$\mathrm{dist}(p_0, p_1)^2 + \mathrm{dist}(p_0, p_2)^2 = \mathrm{dist}(p_1, p_2)^2$, we have
$\mathbb{R}^3 \to_{\mathbf{MR}} \{p_0, p_1, p_2\}$. -/
theorem rightTriangle_canonical_ramsey_finThree_of_dim {d : ℕ}
    {p₀ p₁ p₂ : EuclideanSpace ℝ (Fin d)} (hp₀₁ : p₀ ≠ p₁) (hp₀₂ : p₀ ≠ p₂)
    (hright : dist p₀ p₁ ^ 2 + dist p₀ p₂ ^ 2 = dist p₁ p₂ ^ 2) :
    Metric.HasCanonicalRamsey (Set.univ : Set (EuclideanSpace ℝ (Fin 3))) {p₀, p₁, p₂} := by
  obtain ⟨ha_pos, hb_pos, hc_pos, _⟩ := rightTriangle_sides_pos hp₀₁ hp₀₂ hright
  let q₀ : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 0]
  let q₁ : EuclideanSpace ℝ (Fin 3) := !₂[dist p₀ p₁, 0, 0]
  let q₂ : EuclideanSpace ℝ (Fin 3) := !₂[0, dist p₀ p₂, 0]
  have hd01 : dist q₀ q₁ = dist p₀ p₁ := finThree_dist_eq_of_sq' ha_pos.le (by ring)
  have hd02 : dist q₀ q₂ = dist p₀ p₂ := finThree_dist_eq_of_sq' hb_pos.le (by ring)
  have hd12 : dist q₁ q₂ = dist p₁ p₂ :=
    finThree_dist_eq_of_sq' hc_pos.le (by linarith only [hright])
  have hq₀₁ : q₀ ≠ q₁ := dist_pos.mp (hd01 ▸ ha_pos)
  have hq₀₂ : q₀ ≠ q₂ := dist_pos.mp (hd02 ▸ hb_pos)
  have hq₁₂ : q₁ ≠ q₂ := dist_pos.mp (hd12 ▸ hc_pos)
  have hqright : dist q₀ q₁ ^ 2 + dist q₀ q₂ ^ 2 = dist q₁ q₂ ^ 2 := by
    rw [hd01, hd02, hd12]; exact hright
  have hcopy : Metric.IsIsometricCopy {q₀, q₁, q₂} {p₀, p₁, p₂} :=
    Metric.isIsometricCopy_triple_of_dist_eq hq₀₁ hq₀₂ hq₁₂ hd01 hd02 hd12
  exact Metric.hasCanonicalRamsey_iff.mpr
    ((Metric.hasCanonicalRamsey_iff.mp (rightTriangle_canonical_ramsey_finThree hq₀₁ hq₀₂ hqright))
      |>.of_isIsometricCopy_right hcopy hcopy)

/-- Ambient-dimension inner-product formulation of **Cheng--Xu Theorem 1, Part 2**: if `p₀ ≠
p₁`, `p₀ ≠ p₂`, and `⟪p₀ - p₁, p₀ - p₂⟫ = 0` in $\mathbb{R}^d$, then
$\mathbb{R}^3 \to_{\mathbf{MR}} \{p_0, p_1, p_2\}$. -/
theorem rightTriangle_canonical_ramsey_finThree_of_dim_inner {d : ℕ}
    {p₀ p₁ p₂ : EuclideanSpace ℝ (Fin d)} (hp₀₁ : p₀ ≠ p₁) (hp₀₂ : p₀ ≠ p₂)
    (hperp : inner ℝ (p₀ - p₁) (p₀ - p₂) = 0) :
    Metric.HasCanonicalRamsey (Set.univ : Set (EuclideanSpace ℝ (Fin 3))) {p₀, p₁, p₂} := by
  have hpol := EuclideanSpace.norm_sub_sq_add_norm_sub_sq_sub_eq_two_mul_inner p₀ p₁ p₂
  rw [hperp, mul_zero] at hpol
  exact rightTriangle_canonical_ramsey_finThree_of_dim hp₀₁ hp₀₂
    (by simp only [dist_eq_norm]; linarith only [hpol])

end MainTheorems

/-! ### 5. Concrete Intended-Domain Witness -/

section Witness

/-- Concrete intended-domain witness: the 3--4--5 right triangle
`{(0, 0, 0), (3, 0, 0), (0, 4, 0)}` in $\mathbb{R}^3$ satisfies
$\mathbb{R}^3 \to_{\mathbf{MR}} T$. -/
theorem rightTriangle_canonical_ramsey_finThree_witness :
    Metric.HasCanonicalRamsey (Set.univ : Set (EuclideanSpace ℝ (Fin 3)))
      {!₂[(0 : ℝ), 0, 0], !₂[3, 0, 0], !₂[0, 4, 0]} := by
  refine rightTriangle_canonical_ramsey_finThree_of_inner ?_ ?_ ?_
  · intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
    norm_num at h0
  · intro h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) h
    norm_num at h1
  · simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three,
      PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      star_trivial]
    norm_num

end Witness

end Papers.arxiv_2404_11454
