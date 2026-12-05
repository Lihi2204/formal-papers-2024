module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Montaldo, Andrea Ratto,
   "Triharmonic curves in the 3-dimensional Sol space", arXiv:2404.01963,
   https://arxiv.org/abs/2404.01963. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_01963.HelixClassification

/-!
# Canonical Helices, Explicit Tritension Evaluation, and Repaired Classification

This module formalizes the two canonical helix parametrizations `\label{parametrizations}` and
`\label{parametrizations-2}` of Montaldo and Ratto, `arXiv:2404.01963` (v1), proves their
isometry-equivalence with the general exponential family `\label{parametrizations-c2}`, computes
their exact tritension fields under `\label{3-harmonicity-curves}`, and proves the sharp
repaired version of Theorem `\ref{Th-main-Existence}`.

## Main declarations

* **Canonical helices (`\label{parametrizations}` and `\label{parametrizations-2}`)**:
  `canonicalHelixPlus`, `canonicalHelixMinus`, `canonicalHelixPlus_eq_expHelix`,
  `canonicalHelixMinus_eq_expHelix`, `xReflIsom_comp_canonicalHelixPlus`, and the full isometry
  equivalence `exists_isom_expHelix_eq`.
* **Exact invariants, tritension evaluation, and Erratum #2 witnesses**:
  `isSolFrenetHelix_canonicalHelixPlus`, `isSolFrenetHelix_canonicalHelixMinus`,
  `curveTritension_canonicalHelixPlus_eq`, `curveTritension_canonicalHelixMinus_eq`,
  `not_isProperTriharmonicCurve_canonicalHelixPlus`, and
  `not_isProperTriharmonicCurve_canonicalHelixMinus`.
* **Repaired Theorem `\ref{Th-main-Existence}`**:
  `curveTritensionWithFlippedCurvatureSignWithin`,
  `IsProperTriharmonicCurveWithFlippedCurvatureSignWithin`,
  `exists_isProperTriharmonicHelixWithFlippedCurvatureSign_iff`,
  `exists_isom_eq_canonicalHelixPlus_of_flipped`, and
  `exists_isom_eq_canonicalHelixMinus_of_flipped`.

## Formalization notes

* In Section 3 (`\label{Th-main-Existence}`, line 318) and Section 4 (lines 470 and 496),
  `arXiv:2404.01963` (v1) asserts that `canonicalHelixPlus` ($a = 1/2, b = 1/2$,
  `\label{parametrizations}`) and `canonicalHelixMinus` ($a = 1/2, b = -1/2$,
  `\label{parametrizations-2}`) are proper triharmonic under `\label{3-harmonicity-curves}`.
  Under `\label{3-harmonicity-curves}`, both satisfy
  $\tau_3(\gamma_\pm)(s) = \frac{1}{4}N(s) \neq 0$ (`curveTritension_canonicalHelixPlus_eq`,
  `curveTritension_canonicalHelixMinus_eq`). Reversing the sign of the torsional curvature term in
  `\label{3-harmonicity-curves}` (via the normal-plane projection $(\nabla_T^2 T)^\perp$) recovers
  Theorem `\ref{Th-main-Existence}` (`exists_isProperTriharmonicHelixWithFlippedCurvatureSign_iff`)
  with both $b = 1/2$ and $b = -1/2$ and uniqueness up to isometries of `Sol`.
-/

public section

open Bundle CovariantDerivative Filter Manifold Real Set TauCeti TauCeti.Manifold TauCeti.Sol
open scoped ContDiff Manifold RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2404_01963

/-! ### 1. Canonical helices `\label{parametrizations}` and `\label{parametrizations-2}` -/

/-- Canonical helix `\label{parametrizations}` with $a = 1/2$ and $b = 1/2$:
$$\gamma_+(s) = \frac{1}{\sqrt{2}}\left(-e^{-s/\sqrt{2}},\, e^{s/\sqrt{2}},\, s\right).$$ -/
@[expose] def canonicalHelixPlus (s : ℝ) : Sol :=
  mk (-1 / √2 * exp (-s / √2)) (1 / √2 * exp (s / √2)) (s / √2)

@[simp, grind =] theorem x_canonicalHelixPlus (s : ℝ) :
    (canonicalHelixPlus s).x = -1 / √2 * exp (-s / √2) := by simp [canonicalHelixPlus]

@[simp, grind =] theorem y_canonicalHelixPlus (s : ℝ) :
    (canonicalHelixPlus s).y = 1 / √2 * exp (s / √2) := by simp [canonicalHelixPlus]

@[simp, grind =] theorem z_canonicalHelixPlus (s : ℝ) :
    (canonicalHelixPlus s).z = s / √2 := by simp [canonicalHelixPlus]

/-- Canonical helix `\label{parametrizations-2}` with $a = 1/2$ and $b = -1/2$:
$$\gamma_-(s) = \frac{1}{\sqrt{2}}\left(e^{-s/\sqrt{2}},\, e^{s/\sqrt{2}},\, s\right).$$ -/
@[expose] def canonicalHelixMinus (s : ℝ) : Sol :=
  mk (1 / √2 * exp (-s / √2)) (1 / √2 * exp (s / √2)) (s / √2)

@[simp, grind =] theorem x_canonicalHelixMinus (s : ℝ) :
    (canonicalHelixMinus s).x = 1 / √2 * exp (-s / √2) := by simp [canonicalHelixMinus]

@[simp, grind =] theorem y_canonicalHelixMinus (s : ℝ) :
    (canonicalHelixMinus s).y = 1 / √2 * exp (s / √2) := by simp [canonicalHelixMinus]

@[simp, grind =] theorem z_canonicalHelixMinus (s : ℝ) :
    (canonicalHelixMinus s).z = s / √2 := by simp [canonicalHelixMinus]

/-- Reflection $(x, y, z) \mapsto (-x, y, z)$ maps `canonicalHelixPlus` onto
`canonicalHelixMinus` (`main.tex`, line 500). -/
theorem xReflIsom_comp_canonicalHelixPlus :
    (xReflIsom : Sol → Sol) ∘ canonicalHelixPlus = canonicalHelixMinus := by
  funext s
  ext <;> simp; ring

private lemma one_sub_inv_sqrt2_sq : 1 - (1 / √2) ^ 2 = 1 / 2 := by
  have hsq : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  rw [div_pow, one_pow, hsq]
  ring

private lemma sqrt_one_sub_inv_sqrt2_sq : √(1 - (1 / √2) ^ 2) = 1 / √2 := by
  rw [one_sub_inv_sqrt2_sq, sqrt_div (by norm_num), sqrt_one]

/-- `canonicalHelixPlus` coincides with `expHelix 1 1 (1 / √2) 1 0 0`. -/
theorem canonicalHelixPlus_eq_expHelix :
    canonicalHelixPlus = expHelix 1 1 (1 / √2) 1 0 0 := by
  have hne : √2 ≠ 0 := sqrt_ne_zero'.2 (by norm_num)
  funext s
  ext
  · simp only [x_canonicalHelixPlus, x_expHelix, mul_one, sqrt_one_sub_inv_sqrt2_sq, add_zero]
    congr 1
    · field_simp [hne]
    · ring_nf
  · simp only [y_canonicalHelixPlus, y_expHelix, mul_one, sqrt_one_sub_inv_sqrt2_sq, add_zero]
    congr 1
    · field_simp [hne]
    · ring_nf
  · simp only [z_canonicalHelixPlus, z_expHelix, log_one, mul_zero, zero_add]
    ring

/-- `canonicalHelixMinus` coincides with `expHelix (-1) 1 (1 / √2) 1 0 0`. -/
theorem canonicalHelixMinus_eq_expHelix :
    canonicalHelixMinus = expHelix (-1) 1 (1 / √2) 1 0 0 := by
  have hne : √2 ≠ 0 := sqrt_ne_zero'.2 (by norm_num)
  funext s
  ext
  · simp only [x_canonicalHelixMinus, x_expHelix, mul_one, sqrt_one_sub_inv_sqrt2_sq, add_zero]
    congr 1
    · field_simp [hne]
    · ring_nf
  · simp only [y_canonicalHelixMinus, y_expHelix, mul_one, sqrt_one_sub_inv_sqrt2_sq, add_zero]
    congr 1
    · field_simp [hne]
    · ring_nf
  · simp only [z_canonicalHelixMinus, z_expHelix, log_one, mul_zero, zero_add]
    ring

/-! ### 2. Isometry equivalence with `\label{parametrizations-c2}` -/

private lemma exp_half_log {c₂ : ℝ} (hc₂ : 0 < c₂) : exp (1 / 2 * log c₂) = √c₂ := by
  rw [mul_comm, exp_mul, exp_log hc₂, ← sqrt_eq_rpow]

private lemma exp_neg_half_log {c₂ : ℝ} (hc₂ : 0 < c₂) :
    exp (-(1 / 2 * log c₂)) = (√c₂)⁻¹ := by
  rw [exp_neg, exp_half_log hc₂]

private lemma sqrt_half_mul_pos (c₂ : ℝ) : √((1 - (1 / √2) ^ 2) * c₂) = 1 / √2 * √c₂ := by
  rw [one_sub_inv_sqrt2_sq, sqrt_mul (by norm_num), sqrt_div (by norm_num), sqrt_one]

private lemma sqrt_half_mul_neg (c₂ : ℝ) : √((1 - (-(1 / √2)) ^ 2) * c₂) = 1 / √2 * √c₂ := by
  rw [neg_sq, sqrt_half_mul_pos]

/-- **Isometry equivalence (`main.tex`, lines 490 & 500)**: Every exponential helix in
`\label{parametrizations-c2}` with $c_1 \in \{1/\sqrt{2}, -1/\sqrt{2}\}$, $\sigma_x, \sigma_y \in
\{-1, 1\}$, $c_2 > 0$, and $c_x, c_y \in \mathbb{R}$ is congruent by a Riemannian isometry of `Sol`
to `canonicalHelixPlus` when $\sigma_x \sigma_y = 1$ ($b = 1/2$) and to `canonicalHelixMinus` when
$\sigma_x \sigma_y = -1$ ($b = -1/2$). -/
theorem exists_isom_expHelix_eq {σx σy c₁ c₂ cx cy : ℝ}
    (hσx : σx ^ 2 = 1) (_hσy : σy ^ 2 = 1)
    (hc₁ : c₁ = 1 / √2 ∨ c₁ = -(1 / √2)) (hc₂ : 0 < c₂) :
    (σx * σy = 1 → ∃ Φ : Isom solModelWithCorners Sol,
      ∀ s : ℝ, expHelix σx σy c₁ c₂ cx cy s = Φ (canonicalHelixPlus s)) ∧
    (σx * σy = -1 → ∃ Φ : Isom solModelWithCorners Sol,
      ∀ s : ℝ, expHelix σx σy c₁ c₂ cx cy s = Φ (canonicalHelixMinus s)) := by
  have hne2 : √2 ≠ 0 := sqrt_ne_zero'.2 (by norm_num)
  have hnec2 : √c₂ ≠ 0 := sqrt_ne_zero'.2 hc₂
  have hexp_p : exp (1 / 2 * log c₂) = √c₂ := exp_half_log hc₂
  have hexp_n : exp (-(1 / 2 * log c₂)) = (√c₂)⁻¹ := exp_neg_half_log hc₂
  have hsqrt_2c2 : √(2 * c₂) = √2 * √c₂ := sqrt_mul (by norm_num) c₂
  have he_neg : ∀ s : ℝ, -(1 / √2) * s = -s / √2 := fun s ↦ by ring
  have he_pos : ∀ s : ℝ, 1 / √2 * s = s / √2 := fun s ↦ by ring
  have he_dneg : ∀ s : ℝ, -(-(1 / √2)) * s = s / √2 := fun s ↦ by ring
  have hbase : ∀ (σ cx₀ : ℝ), σ ^ 2 = 1 →
      ∃ Ψ : Isom solModelWithCorners Sol,
        ∀ s : ℝ, expHelix σ σ c₁ c₂ cx₀ cy s = Ψ (canonicalHelixPlus s) := by
    intro σ cx₀ hσ
    rcases sq_eq_one_iff.1 hσ with rfl | rfl
    · rcases hc₁ with rfl | rfl
      · refine ⟨xTransIsom cx₀ * yTransIsom cy * zDilatIsom (1 / 2 * log c₂), fun s ↦ ?_⟩
        ext
        · simp only [x_expHelix, RiemannianIsometry.mul_apply, x_xTransIsom, x_yTransIsom,
            x_zDilatIsom, x_canonicalHelixPlus, hexp_n, sqrt_one_sub_inv_sqrt2_sq, hsqrt_2c2,
            he_neg]
          field_simp [hne2, hnec2]
        · simp only [y_expHelix, RiemannianIsometry.mul_apply, y_xTransIsom, y_yTransIsom,
            y_zDilatIsom, y_canonicalHelixPlus, hexp_p, sqrt_half_mul_pos, he_pos]
          field_simp [hne2, hnec2]
        · simp only [z_expHelix, RiemannianIsometry.mul_apply, z_xTransIsom, z_yTransIsom,
            z_zDilatIsom, z_canonicalHelixPlus]
          ring
      · refine ⟨xTransIsom cx₀ * yTransIsom cy * zDilatIsom (1 / 2 * log c₂) *
            xyNegIsom * xyNegSwapIsom, fun s ↦ ?_⟩
        have hsqrt1 : √(1 - (-(1 / √2)) ^ 2) = 1 / √2 := by
          rw [neg_sq, sqrt_one_sub_inv_sqrt2_sq]
        ext
        · simp only [x_expHelix, RiemannianIsometry.mul_apply, x_xTransIsom, x_yTransIsom,
            x_zDilatIsom, x_xyNegIsom, x_xyNegSwapIsom, y_canonicalHelixPlus,
            hexp_n, hsqrt1, hsqrt_2c2, he_dneg]
          field_simp [hne2, hnec2]
        · simp only [y_expHelix, RiemannianIsometry.mul_apply, y_xTransIsom, y_yTransIsom,
            y_zDilatIsom, y_xyNegIsom, y_xyNegSwapIsom, x_canonicalHelixPlus,
            hexp_p, sqrt_half_mul_neg, he_neg]
          field_simp [hne2, hnec2]
        · simp only [z_expHelix, RiemannianIsometry.mul_apply, z_xTransIsom, z_yTransIsom,
            z_zDilatIsom, z_xyNegIsom, z_xyNegSwapIsom, z_canonicalHelixPlus]
          ring
    · rcases hc₁ with rfl | rfl
      · refine ⟨xTransIsom cx₀ * yTransIsom cy * zDilatIsom (1 / 2 * log c₂) * xyNegIsom,
            fun s ↦ ?_⟩
        ext
        · simp only [x_expHelix, RiemannianIsometry.mul_apply, x_xTransIsom, x_yTransIsom,
            x_zDilatIsom, x_xyNegIsom, x_canonicalHelixPlus, hexp_n,
            sqrt_one_sub_inv_sqrt2_sq, hsqrt_2c2, he_neg]
          field_simp [hne2, hnec2]
        · simp only [y_expHelix, RiemannianIsometry.mul_apply, y_xTransIsom, y_yTransIsom,
            y_zDilatIsom, y_xyNegIsom, y_canonicalHelixPlus, hexp_p, sqrt_half_mul_pos, he_pos]
          field_simp [hne2, hnec2]
        · simp only [z_expHelix, RiemannianIsometry.mul_apply, z_xTransIsom, z_yTransIsom,
            z_zDilatIsom, z_xyNegIsom, z_canonicalHelixPlus]
          ring
      · refine ⟨xTransIsom cx₀ * yTransIsom cy * zDilatIsom (1 / 2 * log c₂) * xyNegSwapIsom,
            fun s ↦ ?_⟩
        have hsqrt1 : √(1 - (-(1 / √2)) ^ 2) = 1 / √2 := by
          rw [neg_sq, sqrt_one_sub_inv_sqrt2_sq]
        ext
        · simp only [x_expHelix, RiemannianIsometry.mul_apply, x_xTransIsom, x_yTransIsom,
            x_zDilatIsom, x_xyNegSwapIsom, y_canonicalHelixPlus, hexp_n, hsqrt1, hsqrt_2c2,
            he_dneg]
          field_simp [hne2, hnec2]
        · simp only [y_expHelix, RiemannianIsometry.mul_apply, y_xTransIsom, y_yTransIsom,
            y_zDilatIsom, y_xyNegSwapIsom, x_canonicalHelixPlus, hexp_p,
            sqrt_half_mul_neg, he_neg]
          field_simp [hne2, hnec2]
        · simp only [z_expHelix, RiemannianIsometry.mul_apply, z_xTransIsom, z_yTransIsom,
            z_zDilatIsom, z_xyNegSwapIsom, z_canonicalHelixPlus]
          ring
  constructor
  · intro hprod
    have hσy_eq : σy = σx := by
      calc σy = σx * (σx * σy) := by rw [← mul_assoc, ← sq, hσx, one_mul]
        _ = σx := by rw [hprod, mul_one]
    rw [hσy_eq]
    exact hbase σx cx hσx
  · intro hprod
    have hσy_eq : σy = -σx := by
      calc σy = σx * (σx * σy) := by rw [← mul_assoc, ← sq, hσx, one_mul]
        _ = -σx := by rw [hprod, mul_neg, mul_one]
    rw [hσy_eq]
    have hxy : ∀ s : ℝ, expHelix σx (-σx) c₁ c₂ cx cy s =
        xReflIsom (expHelix (-σx) (-σx) c₁ c₂ (-cx) cy s) := fun s ↦ by
      ext <;> simp [x_expHelix, y_expHelix, z_expHelix]; ring
    have hnegσx : (-σx) ^ 2 = 1 := by rw [neg_sq]; exact hσx
    obtain ⟨Ψ, hΨ⟩ := hbase (-σx) (-cx) hnegσx
    refine ⟨xReflIsom * Ψ * xReflIsom, fun s ↦ ?_⟩
    rw [hxy s, RiemannianIsometry.mul_apply, RiemannianIsometry.mul_apply]
    have hxplus : xReflIsom (canonicalHelixMinus s) = canonicalHelixPlus s := by
      ext <;> simp; ring
    rw [hxplus, ← hΨ s]

/-! ### 3. Frenet invariants and exact tritension on `canonicalHelixPlus` / `Minus` -/

/-- `canonicalHelixPlus` (`\label{parametrizations}`) is a global Frenet helix in `Sol` with
geodesic curvature $a = 1/2$ and torsion $b = 1/2$. -/
theorem isSolFrenetHelix_canonicalHelixPlus :
    IsSolFrenetHelix canonicalHelixPlus (1 / 2) (1 / 2) := by
  have hpos : (0 : ℝ) < 1 / √2 := by positivity
  have hne : (1 / √2 : ℝ) ≠ 0 := hpos.ne'
  have hlt : (1 / √2 : ℝ) ^ 2 < 1 := by
    rw [div_pow, one_pow, sq_sqrt (by norm_num)]; norm_num
  obtain ⟨hhel, _⟩ := isSolFrenetHelix_expHelix (cx := 0) (cy := 0)
    (by norm_num : (1 : ℝ) ^ 2 = 1) (by norm_num : (1 : ℝ) ^ 2 = 1) hne hlt zero_lt_one
  have ha : |1 / √2| * √(1 - (1 / √2) ^ 2) = 1 / 2 := by
    rw [abs_of_pos hpos, sqrt_one_sub_inv_sqrt2_sq, div_mul_div_comm, one_mul,
      ← sq, sq_sqrt (by norm_num)]
  have hb : (1 : ℝ) * 1 * (1 - (1 / √2) ^ 2) = 1 / 2 := by
    rw [one_sub_inv_sqrt2_sq]; ring
  rw [canonicalHelixPlus_eq_expHelix]
  convert hhel using 1
  · exact ha.symm
  · exact hb.symm

/-- `canonicalHelixMinus` (`\label{parametrizations-2}`) is a global Frenet helix in `Sol` with
geodesic curvature $a = 1/2$ and torsion $b = -1/2$. -/
theorem isSolFrenetHelix_canonicalHelixMinus :
    IsSolFrenetHelix canonicalHelixMinus (1 / 2) (-(1 / 2)) := by
  have hpos : (0 : ℝ) < 1 / √2 := by positivity
  have hne : (1 / √2 : ℝ) ≠ 0 := hpos.ne'
  have hlt : (1 / √2 : ℝ) ^ 2 < 1 := by
    rw [div_pow, one_pow, sq_sqrt (by norm_num)]; norm_num
  obtain ⟨hhel, _⟩ := isSolFrenetHelix_expHelix (cx := 0) (cy := 0)
    (by norm_num : (-1 : ℝ) ^ 2 = 1) (by norm_num : (1 : ℝ) ^ 2 = 1) hne hlt zero_lt_one
  have ha : |1 / √2| * √(1 - (1 / √2) ^ 2) = 1 / 2 := by
    rw [abs_of_pos hpos, sqrt_one_sub_inv_sqrt2_sq, div_mul_div_comm, one_mul,
      ← sq, sq_sqrt (by norm_num)]
  have hb : (-1 : ℝ) * 1 * (1 - (1 / √2) ^ 2) = -(1 / 2) := by
    rw [one_sub_inv_sqrt2_sq]; ring
  rw [canonicalHelixMinus_eq_expHelix]
  convert hhel using 1
  · exact ha.symm
  · exact hb.symm

private lemma frameCoord3_solPrincipalNormal_canonicalHelixPlus (s : ℝ) :
    frameCoord3 (canonicalHelixPlus s)
      (solPrincipalNormal canonicalHelixPlus Set.univ s) = 0 := by
  have hhelPlus : IsSolFrenetHelixOn canonicalHelixPlus Set.univ (1 / 2) (1 / 2) :=
    isSolFrenetHelix_canonicalHelixPlus
  rw [hhelPlus.frenet.frameCoord3_solPrincipalNormal_eq (mem_univ s)]
  have hx1 : deriv (fun r ↦ (canonicalHelixPlus r).x) =
      fun r ↦ 1 / 2 * exp (-r / √2) := by
    funext r
    have h1 : HasDerivAt (fun t ↦ -1 / √2 * exp (-t / √2))
        (-1 / √2 * (exp (-r / √2) * (-(1 / √2)))) r := by
      have hlin : HasDerivAt (fun t : ℝ ↦ -t / √2) (-(1 / √2)) r := by
        convert ((hasDerivAt_id r).div_const √2).neg using 1
        ext t; simp; ring
      simpa only [mul_assoc] using (hlin.exp).const_mul (-1 / √2)
    have heq : (fun t ↦ (canonicalHelixPlus t).x) =
        fun t ↦ -1 / √2 * exp (-t / √2) := funext x_canonicalHelixPlus
    rw [heq, h1.deriv]
    have hsq : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
    calc -1 / √2 * (exp (-r / √2) * -(1 / √2))
        = 1 / √2 ^ 2 * exp (-r / √2) := by ring
      _ = 1 / 2 * exp (-r / √2) := by rw [hsq]
  have hy1 : deriv (fun r ↦ (canonicalHelixPlus r).y) =
      fun r ↦ 1 / 2 * exp (r / √2) := by
    funext r
    have h1 : HasDerivAt (fun t ↦ 1 / √2 * exp (t / √2))
        (1 / √2 * (exp (r / √2) * (1 / √2))) r := by
      have hlin : HasDerivAt (fun t : ℝ ↦ t / √2) (1 / √2) r := by
        convert (hasDerivAt_id r).div_const √2 using 1
        ext t; simp
      simpa only [mul_assoc] using (hlin.exp).const_mul (1 / √2)
    have heq : (fun t ↦ (canonicalHelixPlus t).y) =
        fun t ↦ 1 / √2 * exp (t / √2) := funext y_canonicalHelixPlus
    rw [heq, h1.deriv]
    have hsq : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
    calc 1 / √2 * (exp (r / √2) * (1 / √2))
        = 1 / √2 ^ 2 * exp (r / √2) := by ring
      _ = 1 / 2 * exp (r / √2) := by rw [hsq]
  have hz1 : deriv (fun r ↦ (canonicalHelixPlus r).z) = fun _ ↦ 1 / √2 := by
    funext r
    have hlin : HasDerivAt (fun t : ℝ ↦ t / √2) (1 / √2) r := by
      convert (hasDerivAt_id r).div_const √2 using 1
      ext t; simp
    have heq : (fun t ↦ (canonicalHelixPlus t).z) = fun t ↦ t / √2 :=
      funext z_canonicalHelixPlus
    rw [heq, hlin.deriv]
  rw [hx1, hy1, hz1, deriv_const', z_canonicalHelixPlus]
  have hexp1 : exp (2 * (s / √2)) * (1 / 2 * exp (-s / √2)) ^ 2 = 1 / 4 := by
    have h1 : exp (2 * (s / √2)) * exp (-s / √2) ^ 2 = 1 := by
      rw [sq, ← exp_add, ← exp_add, ← exp_zero]; congr 1; ring
    calc exp (2 * (s / √2)) * (1 / 2 * exp (-s / √2)) ^ 2
        = 1 / 4 * (exp (2 * (s / √2)) * exp (-s / √2) ^ 2) := by ring
      _ = 1 / 4 := by rw [h1, mul_one]
  have hexp2 : exp (-2 * (s / √2)) * (1 / 2 * exp (s / √2)) ^ 2 = 1 / 4 := by
    have h1 : exp (-2 * (s / √2)) * exp (s / √2) ^ 2 = 1 := by
      rw [sq, ← exp_add, ← exp_add, ← exp_zero]; congr 1; ring
    calc exp (-2 * (s / √2)) * (1 / 2 * exp (s / √2)) ^ 2
        = 1 / 4 * (exp (-2 * (s / √2)) * exp (s / √2) ^ 2) := by ring
      _ = 1 / 4 := by rw [h1, mul_one]
  rw [hexp1, hexp2]
  ring

private lemma frameCoord3_solPrincipalNormal_canonicalHelixMinus (s : ℝ) :
    frameCoord3 (canonicalHelixMinus s)
      (solPrincipalNormal canonicalHelixMinus Set.univ s) = 0 := by
  have hhelMinus : IsSolFrenetHelixOn canonicalHelixMinus Set.univ (1 / 2) (-(1 / 2)) :=
    isSolFrenetHelix_canonicalHelixMinus
  rw [hhelMinus.frenet.frameCoord3_solPrincipalNormal_eq (mem_univ s)]
  have hx1 : deriv (fun r ↦ (canonicalHelixMinus r).x) =
      fun r ↦ -(1 / 2) * exp (-r / √2) := by
    funext r
    have h1 : HasDerivAt (fun t ↦ 1 / √2 * exp (-t / √2))
        (1 / √2 * (exp (-r / √2) * (-(1 / √2)))) r := by
      have hlin : HasDerivAt (fun t : ℝ ↦ -t / √2) (-(1 / √2)) r := by
        convert ((hasDerivAt_id r).div_const √2).neg using 1
        ext t; simp; ring
      simpa only [mul_assoc] using (hlin.exp).const_mul (1 / √2)
    have heq : (fun t ↦ (canonicalHelixMinus t).x) =
        fun t ↦ 1 / √2 * exp (-t / √2) := funext x_canonicalHelixMinus
    rw [heq, h1.deriv]
    have hsq : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
    calc 1 / √2 * (exp (-r / √2) * -(1 / √2))
        = -(1 / √2 ^ 2) * exp (-r / √2) := by ring
      _ = -(1 / 2) * exp (-r / √2) := by rw [hsq]
  have hy1 : deriv (fun r ↦ (canonicalHelixMinus r).y) =
      fun r ↦ 1 / 2 * exp (r / √2) := by
    funext r
    have h1 : HasDerivAt (fun t ↦ 1 / √2 * exp (t / √2))
        (1 / √2 * (exp (r / √2) * (1 / √2))) r := by
      have hlin : HasDerivAt (fun t : ℝ ↦ t / √2) (1 / √2) r := by
        convert (hasDerivAt_id r).div_const √2 using 1
        ext t; simp
      simpa only [mul_assoc] using (hlin.exp).const_mul (1 / √2)
    have heq : (fun t ↦ (canonicalHelixMinus t).y) =
        fun t ↦ 1 / √2 * exp (t / √2) := funext y_canonicalHelixMinus
    rw [heq, h1.deriv]
    have hsq : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
    calc 1 / √2 * (exp (r / √2) * (1 / √2))
        = 1 / √2 ^ 2 * exp (r / √2) := by ring
      _ = 1 / 2 * exp (r / √2) := by rw [hsq]
  have hz1 : deriv (fun r ↦ (canonicalHelixMinus r).z) = fun _ ↦ 1 / √2 := by
    funext r
    have hlin : HasDerivAt (fun t : ℝ ↦ t / √2) (1 / √2) r := by
      convert (hasDerivAt_id r).div_const √2 using 1
      ext t; simp
    have heq : (fun t ↦ (canonicalHelixMinus t).z) = fun t ↦ t / √2 :=
      funext z_canonicalHelixMinus
    rw [heq, hlin.deriv]
  rw [hx1, hy1, hz1, deriv_const', z_canonicalHelixMinus]
  have hexp1 : exp (2 * (s / √2)) * (-(1 / 2) * exp (-s / √2)) ^ 2 = 1 / 4 := by
    have h1 : exp (2 * (s / √2)) * exp (-s / √2) ^ 2 = 1 := by
      rw [sq, ← exp_add, ← exp_add, ← exp_zero]; congr 1; ring
    calc exp (2 * (s / √2)) * (-(1 / 2) * exp (-s / √2)) ^ 2
        = 1 / 4 * (exp (2 * (s / √2)) * exp (-s / √2) ^ 2) := by ring
      _ = 1 / 4 := by rw [h1, mul_one]
  have hexp2 : exp (-2 * (s / √2)) * (1 / 2 * exp (s / √2)) ^ 2 = 1 / 4 := by
    have h1 : exp (-2 * (s / √2)) * exp (s / √2) ^ 2 = 1 := by
      rw [sq, ← exp_add, ← exp_add, ← exp_zero]; congr 1; ring
    calc exp (-2 * (s / √2)) * (1 / 2 * exp (s / √2)) ^ 2
        = 1 / 4 * (exp (-2 * (s / √2)) * exp (s / √2) ^ 2) := by ring
      _ = 1 / 4 := by rw [h1, mul_one]
  rw [hexp1, hexp2]
  ring

private lemma inv_sqrt2_pos_ne_lt :
    (0 : ℝ) < 1 / √2 ∧ (1 / √2 : ℝ) ≠ 0 ∧ (1 / √2 : ℝ) ^ 2 < 1 := by
  have hpos : (0 : ℝ) < 1 / √2 := by positivity
  refine ⟨hpos, hpos.ne', ?_⟩
  rw [div_pow, one_pow, sq_sqrt (by norm_num)]
  norm_num

/-- **Explicit tritension along `canonicalHelixPlus` (`\label{parametrizations}`)**:
Under `\label{3-harmonicity-curves}`, $\tau_3(\gamma_+)(s) = \frac{1}{4} N(s) \neq 0$ for every
$s \in \mathbb{R}$. -/
theorem curveTritension_canonicalHelixPlus_eq (s : ℝ) :
    curveTritension solModelWithCorners solLeviCivita canonicalHelixPlus s =
      (1 / 4 : ℝ) • solPrincipalNormal canonicalHelixPlus Set.univ s := by
  obtain ⟨hpos, hne, hlt⟩ := inv_sqrt2_pos_ne_lt
  obtain ⟨_, hTB₀⟩ := isSolFrenetHelix_expHelix (cx := 0) (cy := 0)
    (by norm_num : (1 : ℝ) ^ 2 = 1) (by norm_num : (1 : ℝ) ^ 2 = 1) hne hlt zero_lt_one
  have hhel : IsSolFrenetHelixOn canonicalHelixPlus Set.univ (1 / 2) (1 / 2) :=
    isSolFrenetHelix_canonicalHelixPlus
  rw [← curveTritensionWithin_univ,
    hhel.frenet.curveTritensionWithin_eq_frenet (mem_univ s),
    hhel.triharmonicEqT_eq_zero (mem_univ s),
    hhel.triharmonicEqB_eq (mem_univ s),
    hhel.triharmonicEqN_eq (mem_univ s),
    frameCoord3_solPrincipalNormal_canonicalHelixPlus s]
  have hT3 : frameCoord3 (canonicalHelixPlus s)
      (solUnitTangent canonicalHelixPlus Set.univ s) = 1 / √2 := by
    rw [canonicalHelixPlus_eq_expHelix]; exact (hTB₀ s).1
  have hB3 : frameCoord3 (canonicalHelixPlus s)
      (solBinormal canonicalHelixPlus Set.univ s) = -(1 / √2) := by
    have hb : -(1 / √2 / |1 / √2|) * 1 * 1 * √(1 - (1 / √2) ^ 2) = -(1 / √2) := by
      rw [abs_of_pos hpos, div_self hne, sqrt_one_sub_inv_sqrt2_sq]
      ring
    rw [canonicalHelixPlus_eq_expHelix]; exact (hTB₀ s).2.trans hb
  rw [hT3, hB3]
  have hinv2 : (√2)⁻¹ ^ 2 = 1 / 2 := by rw [inv_pow, sq_sqrt (by norm_num)]; norm_num
  have hcoeff :
      (1 / 2 : ℝ) * ((1 / 2) ^ 4 - 2 * (1 / 2) * (1 / 2) * (-(1 / √2)) * (1 / √2) +
        (2 * (1 / 2) ^ 2 + (1 / 2) ^ 2) * (1 + (1 / 2) ^ 2 - 2 * (-(1 / √2)) ^ 2)) =
      1 / 4 := by
    simp only [one_div]; ring_nf; rw [hinv2]; ring
  rw [hcoeff]
  simp

/-- **Explicit tritension along `canonicalHelixMinus` (`\label{parametrizations-2}`)**:
Under `\label{3-harmonicity-curves}`, $\tau_3(\gamma_-)(s) = \frac{1}{4} N(s) \neq 0$ for every
$s \in \mathbb{R}$. -/
theorem curveTritension_canonicalHelixMinus_eq (s : ℝ) :
    curveTritension solModelWithCorners solLeviCivita canonicalHelixMinus s =
      (1 / 4 : ℝ) • solPrincipalNormal canonicalHelixMinus Set.univ s := by
  obtain ⟨hpos, hne, hlt⟩ := inv_sqrt2_pos_ne_lt
  obtain ⟨_, hTB₀⟩ := isSolFrenetHelix_expHelix (cx := 0) (cy := 0)
    (by norm_num : (-1 : ℝ) ^ 2 = 1) (by norm_num : (1 : ℝ) ^ 2 = 1) hne hlt zero_lt_one
  have hhel : IsSolFrenetHelixOn canonicalHelixMinus Set.univ (1 / 2) (-(1 / 2)) :=
    isSolFrenetHelix_canonicalHelixMinus
  rw [← curveTritensionWithin_univ,
    hhel.frenet.curveTritensionWithin_eq_frenet (mem_univ s),
    hhel.triharmonicEqT_eq_zero (mem_univ s),
    hhel.triharmonicEqB_eq (mem_univ s),
    hhel.triharmonicEqN_eq (mem_univ s),
    frameCoord3_solPrincipalNormal_canonicalHelixMinus s]
  have hT3 : frameCoord3 (canonicalHelixMinus s)
      (solUnitTangent canonicalHelixMinus Set.univ s) = 1 / √2 := by
    rw [canonicalHelixMinus_eq_expHelix]; exact (hTB₀ s).1
  have hB3 : frameCoord3 (canonicalHelixMinus s)
      (solBinormal canonicalHelixMinus Set.univ s) = 1 / √2 := by
    have hb : -(1 / √2 / |1 / √2|) * (-1) * 1 * √(1 - (1 / √2) ^ 2) = 1 / √2 := by
      rw [abs_of_pos hpos, div_self hne, sqrt_one_sub_inv_sqrt2_sq]
      ring
    rw [canonicalHelixMinus_eq_expHelix]; exact (hTB₀ s).2.trans hb
  rw [hT3, hB3]
  have hinv2 : (√2)⁻¹ ^ 2 = 1 / 2 := by rw [inv_pow, sq_sqrt (by norm_num)]; norm_num
  have hcoeff :
      (1 / 2 : ℝ) * ((1 / 2) ^ 4 - 2 * (1 / 2) * (-(1 / 2)) * (1 / √2) * (1 / √2) +
        (2 * (1 / 2) ^ 2 + (-(1 / 2)) ^ 2) * (1 + (-(1 / 2)) ^ 2 - 2 * (1 / √2) ^ 2)) =
      1 / 4 := by
    simp only [one_div]; ring_nf; rw [hinv2]; ring
  rw [hcoeff]
  simp

/-- Counterexample witness for Erratum #2 (`\label{parametrizations}`): `canonicalHelixPlus` is not
proper triharmonic under `\label{3-harmonicity-curves}`. -/
theorem not_isProperTriharmonicCurve_canonicalHelixPlus :
    ¬ IsProperTriharmonicCurve solModelWithCorners solLeviCivita canonicalHelixPlus :=
  not_isProperTriharmonicHelix isSolFrenetHelix_canonicalHelixPlus

/-- Counterexample witness for Erratum #2 (`\label{parametrizations-2}`): `canonicalHelixMinus`
is not proper triharmonic under `\label{3-harmonicity-curves}`. -/
theorem not_isProperTriharmonicCurve_canonicalHelixMinus :
    ¬ IsProperTriharmonicCurve solModelWithCorners solLeviCivita canonicalHelixMinus :=
  not_isProperTriharmonicHelix isSolFrenetHelix_canonicalHelixMinus

/-! ### 4. Repaired Theorem `\ref{Th-main-Existence}` with flipped torsional curvature sign -/

/-- The curve tritension operator `\label{3-harmonicity-curves}` with the sign of the torsional
curvature term reversed (`+ 2 R((\nabla_T^2 T)^\perp, \nabla_T T) T`, where
$(\nabla_T^2 T)^\perp = \nabla_T^2 T - \langle \nabla_T^2 T, T \rangle T
= \kappa' N + \kappa\tau B$),
matching the sign convention in `\label{Tau3-EqN}`. -/
@[expose] def curveTritensionWithFlippedCurvatureSignWithin (γ : ℝ → Sol) (U : Set ℝ) (s : ℝ) :
    TangentSpace solModelWithCorners (γ s) :=
  let T := curveVelocityWithin solModelWithCorners γ U s
  let D2T :=
    iteratedAlongCurveWithin solLeviCivita γ (curveVelocityWithin solModelWithCorners γ U) U 2 s
  let D2TPerp := D2T - ⟪D2T, T⟫ • T
  curveTritensionWithin solModelWithCorners solLeviCivita γ U s +
    (2 : ℝ) • solLeviCivita.curvatureTensor (γ s) D2TPerp
      (iteratedAlongCurveWithin solLeviCivita γ (curveVelocityWithin solModelWithCorners γ U) U 1 s)
      T

/-- Proper triharmonicity on $U \subseteq \mathbb{R}$ under the repaired tritension operator
`curveTritensionWithFlippedCurvatureSignWithin`. -/
def IsProperTriharmonicCurveWithFlippedCurvatureSignWithin (γ : ℝ → Sol) (U : Set ℝ) : Prop :=
  (∀ s ∈ U, curveTritensionWithFlippedCurvatureSignWithin γ U s = 0) ∧
    ¬ IsHarmonicCurveWithin solModelWithCorners solLeviCivita γ U

/-- Principal-normal component of `curveTritensionWithFlippedCurvatureSignWithin` along a Frenet
curve in `Sol`: differs from `triharmonicEqN` by reversing the sign of the
$2\kappa^2\tau B_3 T_3$ term. -/
@[expose] def triharmonicEqNFlipped (γ : ℝ → Sol) (U : Set ℝ) (s : ℝ) : ℝ :=
  let κ := solGeodesicCurvature γ U
  let τ := solTorsion γ U
  let T3 := frameCoord3 (γ s) (solUnitTangent γ U s)
  let B3 := frameCoord3 (γ s) (solBinormal γ U s)
  triharmonicEqN γ U s + 4 * κ s ^ 2 * τ s * B3 * T3

/-- Binormal component of `curveTritensionWithFlippedCurvatureSignWithin` along a Frenet curve in
`Sol`: shifts `triharmonicEqB` by $-4\kappa^2\tau N_3 T_3$. -/
@[expose] def triharmonicEqBRepaired (γ : ℝ → Sol) (U : Set ℝ) (s : ℝ) : ℝ :=
  let κ := solGeodesicCurvature γ U
  let τ := solTorsion γ U
  let T3 := frameCoord3 (γ s) (solUnitTangent γ U s)
  let N3 := frameCoord3 (γ s) (solPrincipalNormal γ U s)
  triharmonicEqB γ U s - 4 * κ s ^ 2 * τ s * N3 * T3

/-- Explicit Frenet decomposition of `curveTritensionWithFlippedCurvatureSignWithin`. -/
theorem IsSolFrenetCurveOn.curveTritensionWithFlippedCurvatureSignWithin_eq_frenet
    {γ : ℝ → Sol} {U : Set ℝ} (hγ : IsSolFrenetCurveOn γ U) {s : ℝ} (hs : s ∈ U) :
    curveTritensionWithFlippedCurvatureSignWithin γ U s =
      triharmonicEqT γ U s • solUnitTangent γ U s +
        triharmonicEqNFlipped γ U s • solPrincipalNormal γ U s +
        triharmonicEqBRepaired γ U s • solBinormal γ U s := by
  have horth := hγ.orthonormal_solFrenetFrame hs
  set T := solUnitTangent γ U s
  set N := solPrincipalNormal γ U s
  set B := solBinormal γ U s
  set κ := solGeodesicCurvature γ U
  set τ := solTorsion γ U
  have hB_norm : ‖B‖ = 1 := by simpa [B] using horth.1 2
  have hTT : ⟪T, T⟫ = 1 :=
    (real_inner_self_eq_norm_sq _).trans (by rw [hγ.unitSpeed s hs, one_pow])
  have hNN : ⟪N, N⟫ = 1 :=
    (real_inner_self_eq_norm_sq _).trans (by rw [hγ.norm_solPrincipalNormal hs, one_pow])
  have hBB : ⟪B, B⟫ = 1 :=
    (real_inner_self_eq_norm_sq _).trans (by rw [hB_norm, one_pow])
  have hTN : ⟪T, N⟫ = 0 := horth.2 (by decide : (0 : Fin 3) ≠ 1)
  have hNT : ⟪N, T⟫ = 0 := horth.2 (by decide : (1 : Fin 3) ≠ 0)
  have hTB : ⟪T, B⟫ = 0 := horth.2 (by decide : (0 : Fin 3) ≠ 2)
  have hBT : ⟪B, T⟫ = 0 := horth.2 (by decide : (2 : Fin 3) ≠ 0)
  have hNB : ⟪N, B⟫ = 0 := horth.2 (by decide : (1 : Fin 3) ≠ 2)
  have hBN : ⟪B, N⟫ = 0 := horth.2 (by decide : (2 : Fin 3) ≠ 1)
  have hvel : curveVelocityWithin solModelWithCorners γ U = solUnitTangent γ U :=
    funext fun r ↦ (solUnitTangent_def γ U r).symm
  have hdiff : curveTritensionWithFlippedCurvatureSignWithin γ U s -
      curveTritensionWithin solModelWithCorners solLeviCivita γ U s =
      (2 : ℝ) • solLeviCivita.curvatureTensor (γ s)
        ((0 : ℝ) • T + deriv κ s • N + (κ s * τ s) • B) (κ s • N) T := by
    rw [curveTritensionWithFlippedCurvatureSignWithin]
    rw [hvel, hγ.iteratedAlongCurveWithin_one_solUnitTangent hs,
      hγ.iteratedAlongCurveWithin_two_solUnitTangent hs]
    have hinner :
        ⟪(-(κ s ^ 2)) • T + deriv κ s • N + (κ s * τ s) • B, T⟫ = -(κ s ^ 2) := by
      simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real, hTT, hNT, hBT,
        mul_one, mul_zero, add_zero]
    rw [hinner]
    have hperp :
        (-(κ s ^ 2)) • T + deriv κ s • N + (κ s * τ s) • B - (-(κ s ^ 2)) • T =
          (0 : ℝ) • T + deriv κ s • N + (κ s * τ s) • B := by module
    rw [hperp]
    abel
  let b : OrthonormalBasis (Fin 3) ℝ (TangentSpace solModelWithCorners (γ s)) :=
    OrthonormalBasis.mk horth (horth.linearIndependent.span_eq_top_of_card_eq_finrank'
      (by rw [Fintype.card_fin, finrank_tangentSpace_sol (γ s)])).ge
  have hdecomp : ∀ v : TangentSpace solModelWithCorners (γ s),
      v = ⟪v, T⟫ • T + ⟪v, N⟫ • N + ⟪v, B⟫ • B := fun v ↦ by
    have h := b.sum_repr' v
    rw [Fin.sum_univ_three] at h
    simp only [b, OrthonormalBasis.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, real_inner_comm] at h
    exact h.symm
  have hR_BNNT := riemannFour_B_N_N_T (γ s) horth
  have hR_BNBT := riemannFour_B_N_B_T (γ s) horth
  have hR_self : ∀ x y z : TangentSpace solModelWithCorners (γ s),
      riemannFour (γ s) x x y z = 0 := fun x y z ↦ by simp only [riemannFour_sol_eq]; ring
  have hR_pair : ∀ x y z : TangentSpace solModelWithCorners (γ s),
      riemannFour (γ s) x y z z = 0 := fun x y z ↦ by simp only [riemannFour_sol_eq]; ring
  have hlinR : ∀ (c1 c2 c3 : ℝ) (u v w : TangentSpace solModelWithCorners (γ s)),
      ⟪solLeviCivita.curvatureTensor (γ s) (c1 • T + c2 • N + c3 • B) u v, w⟫ =
        c1 * riemannFour (γ s) T u w v + c2 * riemannFour (γ s) N u w v +
          c3 * riemannFour (γ s) B u w v := fun c1 c2 c3 u v w ↦ by
    rw [map_add, map_add, map_smul, map_smul, map_smul]
    simp only [LinearMap.add_apply, LinearMap.smul_apply,
      inner_add_left, inner_smul_left, RCLike.conj_to_real, riemannFour_def]
  have hR_smul : ∀ (a : ℝ) (x u v w : TangentSpace solModelWithCorners (γ s)),
      riemannFour (γ s) x (a • u) v w = a * riemannFour (γ s) x u v w := fun a x u v w ↦ by
    simp only [riemannFour_def, map_smul, LinearMap.smul_apply, inner_smul_left,
      RCLike.conj_to_real]
  set W :=
    (2 : ℝ) • solLeviCivita.curvatureTensor (γ s)
      ((0 : ℝ) • T + deriv κ s • N + (κ s * τ s) • B) (κ s • N) T
  have hW : W = (0 : ℝ) • T + (4 * κ s ^ 2 * τ s * frameCoord3 (γ s) B * frameCoord3 (γ s) T) • N +
      (-(4 * κ s ^ 2 * τ s * frameCoord3 (γ s) N * frameCoord3 (γ s) T)) • B := by
    rw [hdecomp W]
    congr 1
    · congr 1
      · congr 1
        dsimp only [W]
        rw [inner_smul_left, hlinR, hR_smul, hR_smul, hR_smul]
        simp only [RCLike.conj_to_real, hR_self, hR_pair, mul_zero, add_zero]
      · congr 1
        dsimp only [W]
        rw [inner_smul_left, hlinR, hR_smul, hR_smul, hR_smul]
        simp only [RCLike.conj_to_real, hR_self, hR_BNNT, mul_zero]
        ring
    · congr 1
      dsimp only [W]
      rw [inner_smul_left, hlinR, hR_smul, hR_smul, hR_smul]
      simp only [RCLike.conj_to_real, hR_self, hR_BNBT, mul_zero]
      ring
  have htot := sub_eq_iff_eq_add.1 hdiff
  rw [htot, hW, hγ.curveTritensionWithin_eq_frenet hs, triharmonicEqNFlipped,
    triharmonicEqBRepaired]
  module

private lemma subsingleton_of_isPreconnected_finite {S : Set ℝ}
    (hconn : IsPreconnected S) (hfin : S.Finite) : S.Subsingleton := by
  intro x hx y hy
  by_contra hne
  have hclosed : IsClosed (S \ {x}) := hfin.sdiff.isClosed
  have hsub : S ⊆ ({x} : Set ℝ)ᶜ ∪ (S \ {x})ᶜ := by
    intro z hz
    by_cases hzx : z = x
    · right; simp [hzx]
    · left; exact hzx
  rcases hconn ({x} : Set ℝ)ᶜ (S \ {x})ᶜ isOpen_compl_singleton hclosed.isOpen_compl
    hsub ⟨y, hy, show y ∈ ({x} : Set ℝ)ᶜ from Ne.symm hne⟩ ⟨x, hx, by simp⟩ with
    ⟨z, hzS, hzne, hzn⟩
  exact hzn ⟨hzS, hzne⟩

private lemma frame_inner_eq_of_frenet {γ : ℝ → Sol} {U : Set ℝ}
    (hγ : IsSolFrenetCurveOn γ U) {s : ℝ} (hs : s ∈ U) :
    ⟪solUnitTangent γ U s, solUnitTangent γ U s⟫ = 1 ∧
    ⟪solPrincipalNormal γ U s, solPrincipalNormal γ U s⟫ = 1 ∧
    ⟪solBinormal γ U s, solBinormal γ U s⟫ = 1 ∧
    ⟪solUnitTangent γ U s, solPrincipalNormal γ U s⟫ = 0 ∧
    ⟪solPrincipalNormal γ U s, solUnitTangent γ U s⟫ = 0 ∧
    ⟪solUnitTangent γ U s, solBinormal γ U s⟫ = 0 ∧
    ⟪solBinormal γ U s, solUnitTangent γ U s⟫ = 0 ∧
    ⟪solPrincipalNormal γ U s, solBinormal γ U s⟫ = 0 ∧
    ⟪solBinormal γ U s, solPrincipalNormal γ U s⟫ = 0 := by
  have ho := hγ.orthonormal_solFrenetFrame hs
  have hB_norm : ‖solBinormal γ U s‖ = 1 := by simpa using ho.1 2
  refine ⟨?_, ?_, ?_,
    ho.2 (by decide : (0 : Fin 3) ≠ 1), ho.2 (by decide : (1 : Fin 3) ≠ 0),
    ho.2 (by decide : (0 : Fin 3) ≠ 2), ho.2 (by decide : (2 : Fin 3) ≠ 0),
    ho.2 (by decide : (1 : Fin 3) ≠ 2), ho.2 (by decide : (2 : Fin 3) ≠ 1)⟩
  · exact (real_inner_self_eq_norm_sq _).trans (by rw [hγ.unitSpeed s hs, one_pow])
  · exact (real_inner_self_eq_norm_sq _).trans (by rw [hγ.norm_solPrincipalNormal hs, one_pow])
  · exact (real_inner_self_eq_norm_sq _).trans (by rw [hB_norm, one_pow])

private lemma curveTritensionWithFlippedCurvatureSignWithin_eq_zero_iff
    {γ : ℝ → Sol} {U : Set ℝ} (hγ : IsSolFrenetCurveOn γ U) {s : ℝ} (hs : s ∈ U) :
    curveTritensionWithFlippedCurvatureSignWithin γ U s = 0 ↔
      triharmonicEqT γ U s = 0 ∧ triharmonicEqNFlipped γ U s = 0 ∧
        triharmonicEqBRepaired γ U s = 0 := by
  obtain ⟨hTT, hNN, hBB, hTN, hNT, hTB, hBT, hNB, hBN⟩ := frame_inner_eq_of_frenet hγ hs
  rw [hγ.curveTritensionWithFlippedCurvatureSignWithin_eq_frenet hs]
  constructor
  · intro h0
    have h1 := congr_arg (fun v ↦ ⟪v, solUnitTangent γ U s⟫) h0
    have h2 := congr_arg (fun v ↦ ⟪v, solPrincipalNormal γ U s⟫) h0
    have h3 := congr_arg (fun v ↦ ⟪v, solBinormal γ U s⟫) h0
    simp only [inner_add_left, inner_smul_left, inner_zero_left, RCLike.conj_to_real,
      hTT, hNN, hBB, hTN, hNT, hTB, hBT, hNB, hBN, mul_one, mul_zero, add_zero, zero_add]
      at h1 h2 h3
    exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    rw [h1, h2, h3]
    simp

private lemma isProperTriharmonicHelixWithFlippedCurvatureSign_canonicalHelixPlus :
    IsProperTriharmonicCurveWithFlippedCurvatureSignWithin canonicalHelixPlus Set.univ := by
  have hhelPlus : IsSolFrenetHelixOn canonicalHelixPlus Set.univ (1 / 2) (1 / 2) :=
    isSolFrenetHelix_canonicalHelixPlus
  refine ⟨fun s _ ↦ ?_, fun hharm ↦ ?_⟩
  · rw [curveTritensionWithFlippedCurvatureSignWithin_eq_zero_iff hhelPlus.frenet (mem_univ s)]
    obtain ⟨hpos, hne, hlt⟩ := inv_sqrt2_pos_ne_lt
    obtain ⟨_, hTB₀⟩ := isSolFrenetHelix_expHelix (cx := 0) (cy := 0)
      (by norm_num : (1 : ℝ) ^ 2 = 1) (by norm_num : (1 : ℝ) ^ 2 = 1) hne hlt zero_lt_one
    have hT3 : frameCoord3 (canonicalHelixPlus s)
        (solUnitTangent canonicalHelixPlus Set.univ s) = 1 / √2 := by
      rw [canonicalHelixPlus_eq_expHelix]; exact (hTB₀ s).1
    have hB3 : frameCoord3 (canonicalHelixPlus s)
        (solBinormal canonicalHelixPlus Set.univ s) = -(1 / √2) := by
      have hb : -(1 / √2 / |1 / √2|) * 1 * 1 * √(1 - (1 / √2) ^ 2) = -(1 / √2) := by
        rw [abs_of_pos hpos, div_self hne, sqrt_one_sub_inv_sqrt2_sq]; ring
      rw [canonicalHelixPlus_eq_expHelix]; exact (hTB₀ s).2.trans hb
    refine ⟨hhelPlus.triharmonicEqT_eq_zero (mem_univ s), ?_, ?_⟩
    · rw [triharmonicEqNFlipped, hhelPlus.triharmonicEqN_eq (mem_univ s),
        hhelPlus.curvature_eq s (mem_univ s), hhelPlus.torsion_eq s (mem_univ s), hT3, hB3]
      have hinv2 : (√2)⁻¹ ^ 2 = 1 / 2 := by rw [inv_pow, sq_sqrt (by norm_num)]; norm_num
      simp only [one_div]; ring_nf; rw [hinv2]; norm_num
    · rw [triharmonicEqBRepaired, hhelPlus.triharmonicEqB_eq (mem_univ s),
        frameCoord3_solPrincipalNormal_canonicalHelixPlus s]
      ring
  · have h0 : curveTensionWithin solModelWithCorners solLeviCivita
        canonicalHelixPlus Set.univ 0 = 0 :=
      (isHarmonicCurveWithin_iff solModelWithCorners solLeviCivita
        canonicalHelixPlus Set.univ).1 hharm 0 (mem_univ 0)
    have hvel : curveVelocityWithin solModelWithCorners canonicalHelixPlus Set.univ =
        solUnitTangent canonicalHelixPlus Set.univ :=
      funext fun r ↦ (solUnitTangent_def canonicalHelixPlus Set.univ r).symm
    rw [curveTensionWithin_def, accelerationWithin_def, hvel, ← solCovAccel_def] at h0
    have hk : solGeodesicCurvature canonicalHelixPlus Set.univ 0 = 0 := by
      rw [solGeodesicCurvature_def, h0, norm_zero]
    linarith [hhelPlus.frenet.curvature_pos 0 (mem_univ 0)]

private lemma isProperTriharmonicHelixWithFlippedCurvatureSign_canonicalHelixMinus :
    IsProperTriharmonicCurveWithFlippedCurvatureSignWithin canonicalHelixMinus Set.univ := by
  have hhelMinus : IsSolFrenetHelixOn canonicalHelixMinus Set.univ (1 / 2) (-(1 / 2)) :=
    isSolFrenetHelix_canonicalHelixMinus
  refine ⟨fun s _ ↦ ?_, fun hharm ↦ ?_⟩
  · rw [curveTritensionWithFlippedCurvatureSignWithin_eq_zero_iff hhelMinus.frenet (mem_univ s)]
    obtain ⟨hpos, hne, hlt⟩ := inv_sqrt2_pos_ne_lt
    obtain ⟨_, hTB₀⟩ := isSolFrenetHelix_expHelix (cx := 0) (cy := 0)
      (by norm_num : (-1 : ℝ) ^ 2 = 1) (by norm_num : (1 : ℝ) ^ 2 = 1) hne hlt zero_lt_one
    have hT3 : frameCoord3 (canonicalHelixMinus s)
        (solUnitTangent canonicalHelixMinus Set.univ s) = 1 / √2 := by
      rw [canonicalHelixMinus_eq_expHelix]; exact (hTB₀ s).1
    have hB3 : frameCoord3 (canonicalHelixMinus s)
        (solBinormal canonicalHelixMinus Set.univ s) = 1 / √2 := by
      have hb : -(1 / √2 / |1 / √2|) * (-1) * 1 * √(1 - (1 / √2) ^ 2) = 1 / √2 := by
        rw [abs_of_pos hpos, div_self hne, sqrt_one_sub_inv_sqrt2_sq]; ring
      rw [canonicalHelixMinus_eq_expHelix]; exact (hTB₀ s).2.trans hb
    refine ⟨hhelMinus.triharmonicEqT_eq_zero (mem_univ s), ?_, ?_⟩
    · rw [triharmonicEqNFlipped, hhelMinus.triharmonicEqN_eq (mem_univ s),
        hhelMinus.curvature_eq s (mem_univ s), hhelMinus.torsion_eq s (mem_univ s), hT3, hB3]
      have hinv2 : (√2)⁻¹ ^ 2 = 1 / 2 := by rw [inv_pow, sq_sqrt (by norm_num)]; norm_num
      simp only [one_div]; ring_nf; rw [hinv2]; norm_num
    · rw [triharmonicEqBRepaired, hhelMinus.triharmonicEqB_eq (mem_univ s),
        frameCoord3_solPrincipalNormal_canonicalHelixMinus s]
      ring
  · have h0 : curveTensionWithin solModelWithCorners solLeviCivita
        canonicalHelixMinus Set.univ 0 = 0 :=
      (isHarmonicCurveWithin_iff solModelWithCorners solLeviCivita
        canonicalHelixMinus Set.univ).1 hharm 0 (mem_univ 0)
    have hvel : curveVelocityWithin solModelWithCorners canonicalHelixMinus Set.univ =
        solUnitTangent canonicalHelixMinus Set.univ :=
      funext fun r ↦ (solUnitTangent_def canonicalHelixMinus Set.univ r).symm
    rw [curveTensionWithin_def, accelerationWithin_def, hvel, ← solCovAccel_def] at h0
    have hk : solGeodesicCurvature canonicalHelixMinus Set.univ 0 = 0 := by
      rw [solGeodesicCurvature_def, h0, norm_zero]
    linarith [hhelMinus.frenet.curvature_pos 0 (mem_univ 0)]

private lemma flipped_helix_params {γ : ℝ → Sol} {U : Set ℝ} {a b : ℝ}
    (hU : U.Nonempty) (hconn : IsPreconnected U) (hγ : IsSolFrenetHelixOn γ U a b)
    (htri : IsProperTriharmonicCurveWithFlippedCurvatureSignWithin γ U) :
    ∃ σx σy c₁ c₂ cx cy : ℝ,
      σx ^ 2 = 1 ∧ σy ^ 2 = 1 ∧ (c₁ = 1 / √2 ∨ c₁ = -(1 / √2)) ∧ 0 < c₂ ∧
        a = 1 / 2 ∧ b = σx * σy * (1 / 2) ∧ EqOn γ (expHelix σx σy c₁ c₂ cx cy) U := by
  obtain ⟨s₀, hs₀⟩ := hU
  have hN3 : ∀ s ∈ U, frameCoord3 (γ s) (solPrincipalNormal γ U s) = 0 := fun s hs ↦ by
    by_contra hN3s
    obtain ⟨_, _, hB⟩ :=
      (curveTritensionWithFlippedCurvatureSignWithin_eq_zero_iff hγ.frenet hs).1 (htri.1 s hs)
    rw [triharmonicEqBRepaired, hγ.triharmonicEqB_eq hs, hγ.curvature_eq s hs,
      hγ.torsion_eq s hs] at hB
    have ha : 0 < a := hγ.curvature_pos_const
    set T3 := frameCoord3 (γ s) (solUnitTangent γ U s)
    set N3 := frameCoord3 (γ s) (solPrincipalNormal γ U s)
    set B3 := frameCoord3 (γ s) (solBinormal γ U s)
    have hB_fac : 2 * a * N3 * (2 * a ^ 2 * B3 + b ^ 2 * B3 - a * b * T3) = 0 := by
      linear_combination hB
    have hB_lin : 2 * a ^ 2 * B3 + b ^ 2 * B3 - a * b * T3 = 0 := by
      rcases mul_eq_zero.1 hB_fac with h2a | hlin
      · exact absurd h2a (mul_ne_zero (mul_ne_zero (by norm_num) ha.ne') hN3s)
      · exact hlin
    obtain ⟨_, hNf, _⟩ :=
      (curveTritensionWithFlippedCurvatureSignWithin_eq_zero_iff hγ.frenet hs).1 (htri.1 s hs)
    rw [triharmonicEqNFlipped, hγ.triharmonicEqN_eq hs, hγ.curvature_eq s hs,
      hγ.torsion_eq s hs] at hNf
    have hNf_fac :
        a ^ 4 + 2 * a * b * B3 * T3 + (2 * a ^ 2 + b ^ 2) * (1 + b ^ 2 - 2 * B3 ^ 2) = 0 := by
      have h1 : a * (a ^ 4 + 2 * a * b * B3 * T3 +
          (2 * a ^ 2 + b ^ 2) * (1 + b ^ 2 - 2 * B3 ^ 2)) = 0 := by
        linear_combination hNf
      rcases mul_eq_zero.1 h1 with ha0 | hfac
      · exfalso; linarith
      · exact hfac
    have hzero : (2 * a ^ 2 + b ^ 2) * (a ^ 4 + (2 * a ^ 2 + b ^ 2) * (1 + b ^ 2)) = 0 := by
      linear_combination (2 * a ^ 2 + b ^ 2) * hNf_fac + 2 * (2 * a ^ 2 + b ^ 2) * B3 * hB_lin
    have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha
    have ha4 : 0 < a ^ 4 := pow_pos ha 4
    have hb2 : 0 ≤ b ^ 2 := sq_nonneg b
    have h2ab : 0 < 2 * a ^ 2 + b ^ 2 := by nlinarith
    have hpos_sum : 0 < a ^ 4 + (2 * a ^ 2 + b ^ 2) * (1 + b ^ 2) := by
      nlinarith
    nlinarith
  have hT3_const : ∀ s ∈ U, frameCoord3 (γ s) (solUnitTangent γ U s) =
      frameCoord3 (γ s₀) (solUnitTangent γ U s₀) := by
    have hTB_sq : ∀ s ∈ U,
        frameCoord3 (γ s) (solUnitTangent γ U s) ^ 2 +
          frameCoord3 (γ s) (solBinormal γ U s) ^ 2 = 1 := fun s hs ↦ by
      have ho :=
        frameCoord3_sq_sum_of_orthonormal (γ s) (hγ.frenet.orthonormal_solFrenetFrame hs)
      have hn0 := hN3 s hs
      linear_combination ho - (frameCoord3 (γ s) (solPrincipalNormal γ U s) + 0) * hn0
    let P : Polynomial ℝ :=
      Polynomial.C (4 * a ^ 2 * b ^ 2) * Polynomial.X ^ 2 * (Polynomial.X ^ 2 - 1) +
        (Polynomial.C (a ^ 4) + Polynomial.C (2 * a ^ 2 + b ^ 2) *
          (Polynomial.C (1 + b ^ 2) - Polynomial.C 2 * Polynomial.X ^ 2)) ^ 2
    have hP_ne : P ≠ 0 := by
      intro hP0
      have h0 := congr_arg (Polynomial.eval 0) hP0
      simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul, sub_zero,
        zero_add, Polynomial.eval_zero] at h0
      have ha2 : 0 < a ^ 2 := sq_pos_of_pos hγ.curvature_pos_const
      have ha4 : 0 < a ^ 4 := pow_pos hγ.curvature_pos_const 4
      have hb2 : 0 ≤ b ^ 2 := sq_nonneg b
      have hpos : 0 < a ^ 4 + (2 * a ^ 2 + b ^ 2) * (1 + b ^ 2) := by nlinarith
      nlinarith
    have hPB : ∀ s ∈ U, P.eval (frameCoord3 (γ s) (solBinormal γ U s)) = 0 := fun s hs ↦ by
      obtain ⟨_, hNf, _⟩ :=
        (curveTritensionWithFlippedCurvatureSignWithin_eq_zero_iff hγ.frenet hs).1 (htri.1 s hs)
      rw [triharmonicEqNFlipped, hγ.triharmonicEqN_eq hs, hγ.curvature_eq s hs,
        hγ.torsion_eq s hs] at hNf
      set T3 := frameCoord3 (γ s) (solUnitTangent γ U s)
      set B3 := frameCoord3 (γ s) (solBinormal γ U s)
      have hNf_fac :
          a ^ 4 + 2 * a * b * B3 * T3 + (2 * a ^ 2 + b ^ 2) * (1 + b ^ 2 - 2 * B3 ^ 2) = 0 := by
        have h1 : a * (a ^ 4 + 2 * a * b * B3 * T3 +
            (2 * a ^ 2 + b ^ 2) * (1 + b ^ 2 - 2 * B3 ^ 2)) = 0 := by
          linear_combination hNf
        rcases mul_eq_zero.1 h1 with ha0 | hfac
        · exfalso; linarith [hγ.curvature_pos_const]
        · exact hfac
      have hT2 := hTB_sq s hs
      have hsq : 4 * a ^ 2 * b ^ 2 * B3 ^ 2 * (B3 ^ 2 - 1) +
          (a ^ 4 + (2 * a ^ 2 + b ^ 2) * (1 + b ^ 2 - 2 * B3 ^ 2)) ^ 2 = 0 := by
        linear_combination
          (a ^ 4 - 2 * a * b * B3 * T3 + (2 * a ^ 2 + b ^ 2) * (1 + b ^ 2 - 2 * B3 ^ 2)) *
            hNf_fac + 4 * a ^ 2 * b ^ 2 * B3 ^ 2 * hT2
      simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
      exact hsq
    obtain ⟨_, _, _, _, _, _, hB3, _⟩ := hγ.frenet.contDiffOn_frenet_invariants
    have hB_fin : ((fun s ↦ frameCoord3 (γ s) (solBinormal γ U s)) '' U).Finite :=
      (P.roots.toFinset.finite_toSet).subset fun y ⟨s, hs, hsy⟩ ↦ by
        rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot]
        exact hsy ▸ hPB s hs
    have hB_sub :=
      subsingleton_of_isPreconnected_finite (hconn.image _ hB3.continuousOn) hB_fin
    let Q : Polynomial ℝ := Polynomial.X ^ 2 -
      Polynomial.C (frameCoord3 (γ s₀) (solUnitTangent γ U s₀) ^ 2)
    have hQ_ne : Q ≠ 0 := by
      intro hQ0
      have h2 := congr_arg (fun q : Polynomial ℝ ↦ q.coeff 2) hQ0
      simp only [Q, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C,
        Nat.reduceEqDiff, ↓reduceIte, sub_zero, Polynomial.coeff_zero, one_ne_zero] at h2
    have hQT : ∀ s ∈ U, Q.eval (frameCoord3 (γ s) (solUnitTangent γ U s)) = 0 := fun s hs ↦ by
      simp only [Q, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C, sub_eq_zero]
      have h1 := hTB_sq s hs
      have h2 := hTB_sq s₀ hs₀
      have hb_eq : frameCoord3 (γ s) (solBinormal γ U s) =
          frameCoord3 (γ s₀) (solBinormal γ U s₀) :=
        hB_sub ⟨s, hs, rfl⟩ ⟨s₀, hs₀, rfl⟩
      rw [hb_eq] at h1
      linarith
    obtain ⟨_, _, hz⟩ := hγ.frenet.contDiffOn_coords
    have hz1 : ContDiffOn ℝ ∞ (deriv (fun r ↦ (γ r).z)) U := by
      have h1 := (hz.derivWithin hγ.frenet.isOpen.uniqueDiffOn (m := ∞) (by simp)).congr
        fun r hr ↦ (derivWithin_of_mem_nhds (hγ.frenet.isOpen.mem_nhds hr)).symm
      exact h1
    have hT_cont : ContinuousOn (fun s ↦ frameCoord3 (γ s) (solUnitTangent γ U s)) U :=
      hz1.continuousOn.congr fun s hs ↦
        frameCoord3_solUnitTangent hγ.frenet.isOpen hγ.frenet.contMDiffOn hs
    have hT_fin : ((fun s ↦ frameCoord3 (γ s) (solUnitTangent γ U s)) '' U).Finite :=
      (Q.roots.toFinset.finite_toSet).subset fun y ⟨s, hs, hsy⟩ ↦ by
        rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hQ_ne, Polynomial.IsRoot]
        exact hsy ▸ hQT s hs
    have hT_sub := subsingleton_of_isPreconnected_finite (hconn.image _ hT_cont) hT_fin
    intro s hs
    exact hT_sub ⟨s, hs, rfl⟩ ⟨s₀, hs₀, rfl⟩
  set c₁ := frameCoord3 (γ s₀) (solUnitTangent γ U s₀)
  obtain ⟨σx, σy, c₂, cx, cy, hσx, hσy, hc₁0, hc₁1, hc₂, heq⟩ :=
    hγ.eqOn_expHelix_of_frameCoord3_eq hconn ⟨s₀, hs₀⟩ hN3 hT3_const
  set γ₀ := expHelix σx σy c₁ c₂ cx cy
  obtain ⟨hhel₀, hTB₀⟩ :=
    isSolFrenetHelix_expHelix (cx := cx) (cy := cy) hσx hσy hc₁0 hc₁1 hc₂
  have hev : γ =ᶠ[𝓝 s₀] γ₀ := Filter.eventually_of_mem (hγ.frenet.isOpen.mem_nhds hs₀) heq
  have hx_ev : (fun r ↦ (γ r).x) =ᶠ[𝓝 s₀] fun r ↦ (γ₀ r).x :=
    hev.mono fun r hr ↦ congr_arg Sol.x hr
  have hy_ev : (fun r ↦ (γ r).y) =ᶠ[𝓝 s₀] fun r ↦ (γ₀ r).y :=
    hev.mono fun r hr ↦ congr_arg Sol.y hr
  have hz_ev : (fun r ↦ (γ r).z) =ᶠ[𝓝 s₀] fun r ↦ (γ₀ r).z :=
    hev.mono fun r hr ↦ congr_arg Sol.z hr
  have hx1_ev := hx_ev.deriv
  have hy1_ev := hy_ev.deriv
  have hz1_ev := hz_ev.deriv
  have hx2_ev := hx1_ev.deriv
  have hy2_ev := hy1_ev.deriv
  have hz2_ev := hz1_ev.deriv
  have hx3_ev := hx_ev.iteratedDeriv 3
  have hy3_ev := hy_ev.iteratedDeriv 3
  have hz3_ev := hz_ev.iteratedDeriv 3
  dsimp only [γ₀] at hx_ev hy_ev hz_ev hx1_ev hy1_ev hz1_ev hx2_ev hy2_ev hz2_ev
  have ha_eq : a = |c₁| * √(1 - c₁ ^ 2) := by
    have hk1 := hγ.frenet.solGeodesicCurvature_sq_eq hs₀
    have hk2 := hhel₀.frenet.solGeodesicCurvature_sq_eq (mem_univ s₀)
    rw [hγ.curvature_eq s₀ hs₀] at hk1
    rw [hhel₀.curvature_eq s₀ (mem_univ s₀),
      ← hz_ev.eq_of_nhds, ← hx1_ev.eq_of_nhds, ← hy1_ev.eq_of_nhds, ← hz1_ev.eq_of_nhds,
      ← hx2_ev.eq_of_nhds, ← hy2_ev.eq_of_nhds, ← hz2_ev.eq_of_nhds] at hk2
    have hpos2 : 0 < |c₁| * √(1 - c₁ ^ 2) := hhel₀.curvature_pos_const
    nlinarith only [hk1, hk2, hpos2, hγ.curvature_pos_const]
  have hb_eq : b = σx * σy * (1 - c₁ ^ 2) := by
    have hnum : solTorsionNum γ s₀ = solTorsionNum γ₀ s₀ := by
      rw [solTorsionNum_def, solTorsionNum_def]
      simp only [hev.eq_of_nhds, hx1_ev.eq_of_nhds, hy1_ev.eq_of_nhds,
        hz1_ev.eq_of_nhds, hx2_ev.eq_of_nhds, hy2_ev.eq_of_nhds, hz2_ev.eq_of_nhds,
        hx3_ev.eq_of_nhds, hy3_ev.eq_of_nhds, hz3_ev.eq_of_nhds]
      dsimp only [γ₀]
    have hden : solTorsionDenom γ s₀ = solTorsionDenom γ₀ s₀ := by
      rw [solTorsionDenom_def, solTorsionDenom_def]
      simp only [hev.eq_of_nhds, hx1_ev.eq_of_nhds, hy1_ev.eq_of_nhds,
        hz1_ev.eq_of_nhds, hx2_ev.eq_of_nhds, hy2_ev.eq_of_nhds, hz2_ev.eq_of_nhds]
      dsimp only [γ₀]
    have ht1 := hγ.frenet.solTorsion_eq_div hs₀
    rw [hγ.torsion_eq s₀ hs₀, hnum, hden,
      ← hhel₀.frenet.solTorsion_eq_div (mem_univ s₀),
      hhel₀.torsion_eq s₀ (mem_univ s₀)] at ht1
    exact ht1
  have hB_eq : frameCoord3 (γ s₀) (solBinormal γ U s₀) =
      -(c₁ / |c₁|) * σx * σy * √(1 - c₁ ^ 2) := by
    have hb1 := hγ.frenet.frameCoord3_solBinormal_eq hs₀
    have hb2 := hhel₀.frenet.frameCoord3_solBinormal_eq (mem_univ s₀)
    rw [(hTB₀ s₀).2, hhel₀.curvature_eq s₀ (mem_univ s₀), ← hx1_ev.eq_of_nhds,
      ← hy1_ev.eq_of_nhds, ← hz1_ev.eq_of_nhds, ← hx2_ev.eq_of_nhds, ← hy2_ev.eq_of_nhds] at hb2
    rw [hb1, hγ.curvature_eq s₀ hs₀, ha_eq, hb2]
  obtain ⟨_, hNf, _⟩ :=
    (curveTritensionWithFlippedCurvatureSignWithin_eq_zero_iff hγ.frenet hs₀).1 (htri.1 s₀ hs₀)
  have hc1_eq : frameCoord3 (γ s₀) (solUnitTangent γ U s₀) = c₁ := rfl
  rw [triharmonicEqNFlipped, hγ.triharmonicEqN_eq hs₀, hγ.curvature_eq s₀ hs₀,
    hγ.torsion_eq s₀ hs₀, hc1_eq, hB_eq, ha_eq, hb_eq] at hNf
  have h1c : 0 < 1 - c₁ ^ 2 := sub_pos.2 hc₁1
  have hsq_1c : √(1 - c₁ ^ 2) ^ 2 = 1 - c₁ ^ 2 := sq_sqrt h1c.le
  have hsign_c1 : |c₁| * (c₁ / |c₁|) = c₁ := mul_div_cancel₀ _ (abs_ne_zero.2 hc₁0)
  have hsign2 : (c₁ / |c₁|) ^ 2 = 1 := by
    rw [div_pow, sq_abs, div_self (sq_pos_of_ne_zero hc₁0).ne']
  have ha_sq : (|c₁| * √(1 - c₁ ^ 2)) ^ 2 = c₁ ^ 2 * (1 - c₁ ^ 2) := by
    rw [mul_pow, sq_abs, hsq_1c]
  have ha4 : (|c₁| * √(1 - c₁ ^ 2)) ^ 4 = c₁ ^ 4 * (1 - c₁ ^ 2) ^ 2 := by
    calc (|c₁| * √(1 - c₁ ^ 2)) ^ 4 = ((|c₁| * √(1 - c₁ ^ 2)) ^ 2) ^ 2 := by ring
      _ = c₁ ^ 4 * (1 - c₁ ^ 2) ^ 2 := by rw [ha_sq]; ring
  have hB_sq : (-(c₁ / |c₁|) * σx * σy * √(1 - c₁ ^ 2)) ^ 2 = 1 - c₁ ^ 2 := by
    calc (-(c₁ / |c₁|) * σx * σy * √(1 - c₁ ^ 2)) ^ 2
        = (c₁ / |c₁|) ^ 2 * σx ^ 2 * σy ^ 2 * √(1 - c₁ ^ 2) ^ 2 := by ring
      _ = 1 - c₁ ^ 2 := by rw [hsign2, hσx, hσy, hsq_1c]; ring
  have hb_sq : (σx * σy * (1 - c₁ ^ 2)) ^ 2 = (1 - c₁ ^ 2) ^ 2 := by
    calc (σx * σy * (1 - c₁ ^ 2)) ^ 2 = σx ^ 2 * σy ^ 2 * (1 - c₁ ^ 2) ^ 2 := by ring
      _ = (1 - c₁ ^ 2) ^ 2 := by rw [hσx, hσy]; ring
  have hcross : (|c₁| * √(1 - c₁ ^ 2)) * (σx * σy * (1 - c₁ ^ 2)) *
      (-(c₁ / |c₁|) * σx * σy * √(1 - c₁ ^ 2)) * c₁ = -(c₁ ^ 2 * (1 - c₁ ^ 2) ^ 2) := by
    calc (|c₁| * √(1 - c₁ ^ 2)) * (σx * σy * (1 - c₁ ^ 2)) *
          (-(c₁ / |c₁|) * σx * σy * √(1 - c₁ ^ 2)) * c₁
        = -((|c₁| * (c₁ / |c₁|)) * σx ^ 2 * σy ^ 2 *
            √(1 - c₁ ^ 2) ^ 2 * (1 - c₁ ^ 2) * c₁) := by ring
      _ = -(c₁ ^ 2 * (1 - c₁ ^ 2) ^ 2) := by
          rw [hsign_c1, hσx, hσy, hsq_1c]; ring
  have hcross2 : 2 * (|c₁| * √(1 - c₁ ^ 2)) * (σx * σy * (1 - c₁ ^ 2)) *
      (-(c₁ / |c₁|) * σx * σy * √(1 - c₁ ^ 2)) * c₁ =
      -(2 * c₁ ^ 2 * (1 - c₁ ^ 2) ^ 2) := by
    linear_combination 2 * hcross
  have hfac_eq :
      (|c₁| * √(1 - c₁ ^ 2)) *
        ((|c₁| * √(1 - c₁ ^ 2)) ^ 4 -
          2 * (|c₁| * √(1 - c₁ ^ 2)) * (σx * σy * (1 - c₁ ^ 2)) *
            (-(c₁ / |c₁|) * σx * σy * √(1 - c₁ ^ 2)) * c₁ +
          (2 * (|c₁| * √(1 - c₁ ^ 2)) ^ 2 + (σx * σy * (1 - c₁ ^ 2)) ^ 2) *
            (1 + (σx * σy * (1 - c₁ ^ 2)) ^ 2 -
              2 * (-(c₁ / |c₁|) * σx * σy * √(1 - c₁ ^ 2)) ^ 2)) +
      4 * (|c₁| * √(1 - c₁ ^ 2)) ^ 2 * (σx * σy * (1 - c₁ ^ 2)) *
        (-(c₁ / |c₁|) * σx * σy * √(1 - c₁ ^ 2)) * c₁ =
      -(2 * (|c₁| * √(1 - c₁ ^ 2)) * c₁ ^ 2 * (1 - c₁ ^ 2) * (1 - 2 * c₁ ^ 2)) := by
    have hterm2 :
        4 * (|c₁| * √(1 - c₁ ^ 2)) ^ 2 * (σx * σy * (1 - c₁ ^ 2)) *
          (-(c₁ / |c₁|) * σx * σy * √(1 - c₁ ^ 2)) * c₁ =
        (|c₁| * √(1 - c₁ ^ 2)) *
          (4 * ((|c₁| * √(1 - c₁ ^ 2)) * (σx * σy * (1 - c₁ ^ 2)) *
            (-(c₁ / |c₁|) * σx * σy * √(1 - c₁ ^ 2)) * c₁)) := by ring
    rw [hterm2, ← mul_add, ha4, ha_sq, hb_sq, hB_sq, hcross, hcross2]
    ring
  rw [hfac_eq] at hNf
  have hc1_sq : c₁ ^ 2 = 1 / 2 := by
    have hne_pre : 2 * (|c₁| * √(1 - c₁ ^ 2)) * c₁ ^ 2 * (1 - c₁ ^ 2) ≠ 0 := by
      exact (mul_pos (mul_pos (mul_pos (by norm_num) hhel₀.curvature_pos_const)
        (sq_pos_of_ne_zero hc₁0)) h1c).ne'
    have hneg0 : 2 * (|c₁| * √(1 - c₁ ^ 2)) * c₁ ^ 2 * (1 - c₁ ^ 2) * (1 - 2 * c₁ ^ 2) = 0 :=
      neg_eq_zero.1 hNf
    have hzero : 1 - 2 * c₁ ^ 2 = 0 := (mul_eq_zero.1 hneg0).resolve_left hne_pre
    linarith only [hzero]
  have habs_c1 : |c₁| = 1 / √2 := by
    have hsq_abs : |c₁| ^ 2 = (1 / √2) ^ 2 := by
      rw [sq_abs, hc1_sq, div_pow, one_pow, sq_sqrt (by norm_num)]
    have hpos_r : (0 : ℝ) < 1 / √2 := by positivity
    nlinarith only [hsq_abs, hpos_r, abs_nonneg c₁]
  have ha_half : a = 1 / 2 := by
    have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [ha_eq, habs_c1, hc1_sq, hhalf, sqrt_div (by norm_num), sqrt_one,
      div_mul_div_comm, one_mul, ← sq, sq_sqrt (by norm_num)]
  have hc1_pm : c₁ = 1 / √2 ∨ c₁ = -(1 / √2) := by
    rcases abs_cases c₁ with ⟨h, _⟩ | ⟨h, _⟩ <;> [left; right] <;> linarith
  exact ⟨σx, σy, c₁, c₂, cx, cy, hσx, hσy, hc1_pm, hc₂, ha_half,
    by rw [hb_eq, hc1_sq]; ring, heq⟩

/-- **Repaired Theorem `\ref{Th-main-Existence}` (existence & parameter classification)**:
Under the repaired tritension operator `curveTritensionWithFlippedCurvatureSignWithin`, proper
triharmonic Frenet helices in `Sol` exist if and only if $a = 1/2$ and $b = \pm 1/2$, with
explicit global realizations `canonicalHelixPlus` ($b = 1/2$) and `canonicalHelixMinus`
($b = -1/2$). -/
theorem exists_isProperTriharmonicHelixWithFlippedCurvatureSign_iff (a b : ℝ) :
    (∃ (γ : ℝ → Sol) (U : Set ℝ), U.Nonempty ∧ IsPreconnected U ∧
      IsSolFrenetHelixOn γ U a b ∧
      IsProperTriharmonicCurveWithFlippedCurvatureSignWithin γ U) ↔
      a = 1 / 2 ∧ (b = 1 / 2 ∨ b = -(1 / 2)) := by
  constructor
  · rintro ⟨γ, U, hU, hconn, hγ, htri⟩
    obtain ⟨σx, σy, _, _, _, _, hσx, hσy, _, _, ha, hb, _⟩ :=
      flipped_helix_params hU hconn hγ htri
    refine ⟨ha, ?_⟩
    rcases sq_eq_one_iff.1 hσx with h1 | h1 <;> rcases sq_eq_one_iff.1 hσy with h2 | h2 <;>
      rw [hb, h1, h2] <;> [left; right; right; left] <;> ring
  · rintro ⟨rfl, rfl | rfl⟩
    · exact ⟨canonicalHelixPlus, Set.univ, Set.univ_nonempty, isPreconnected_univ,
        isSolFrenetHelix_canonicalHelixPlus,
        isProperTriharmonicHelixWithFlippedCurvatureSign_canonicalHelixPlus⟩
    · exact ⟨canonicalHelixMinus, Set.univ, Set.univ_nonempty, isPreconnected_univ,
        isSolFrenetHelix_canonicalHelixMinus,
        isProperTriharmonicHelixWithFlippedCurvatureSign_canonicalHelixMinus⟩

/-- **Repaired Theorem `\ref{Th-main-Existence}` (uniqueness up to isometries for $b = 1/2$)**:
Every proper triharmonic Frenet helix $\gamma : U \to \mathrm{Sol}$ with $a = 1/2$ and $b = 1/2$
on a nonempty connected open interval $U \subseteq \mathbb{R}$ is congruent on $U$, via a global
Riemannian isometry $\Phi$ of `Sol`, to `canonicalHelixPlus` (`\label{parametrizations}`). -/
theorem exists_isom_eq_canonicalHelixPlus_of_flipped {γ : ℝ → Sol} {U : Set ℝ}
    (hU : U.Nonempty) (hconn : IsPreconnected U)
    (hγ : IsSolFrenetHelixOn γ U (1 / 2) (1 / 2))
    (htri : IsProperTriharmonicCurveWithFlippedCurvatureSignWithin γ U) :
    ∃ Φ : Isom solModelWithCorners Sol, EqOn γ (Φ ∘ canonicalHelixPlus) U := by
  obtain ⟨σx, σy, c₁, c₂, cx, cy, hσx, hσy, hc₁, hc₂, _, hb, heq⟩ :=
    flipped_helix_params hU hconn hγ htri
  have hprod : σx * σy = 1 := by linarith
  obtain ⟨Φ, hΦ⟩ := (exists_isom_expHelix_eq hσx hσy hc₁ hc₂).1 hprod
  exact ⟨Φ, fun s hs ↦ (heq hs).trans (hΦ s)⟩

/-- **Repaired Theorem `\ref{Th-main-Existence}` (uniqueness up to isometries for $b = -1/2$)**:
Every proper triharmonic Frenet helix $\gamma : U \to \mathrm{Sol}$ with $a = 1/2$ and $b = -1/2$
on a nonempty connected open interval $U \subseteq \mathbb{R}$ is congruent on $U$, via a global
Riemannian isometry $\Phi$ of `Sol`, to `canonicalHelixMinus` (`\label{parametrizations-2}`). -/
theorem exists_isom_eq_canonicalHelixMinus_of_flipped {γ : ℝ → Sol} {U : Set ℝ}
    (hU : U.Nonempty) (hconn : IsPreconnected U)
    (hγ : IsSolFrenetHelixOn γ U (1 / 2) (-(1 / 2)))
    (htri : IsProperTriharmonicCurveWithFlippedCurvatureSignWithin γ U) :
    ∃ Φ : Isom solModelWithCorners Sol, EqOn γ (Φ ∘ canonicalHelixMinus) U := by
  obtain ⟨σx, σy, c₁, c₂, cx, cy, hσx, hσy, hc₁, hc₂, _, hb, heq⟩ :=
    flipped_helix_params hU hconn hγ htri
  have hprod : σx * σy = -1 := by linarith
  obtain ⟨Φ, hΦ⟩ := (exists_isom_expHelix_eq hσx hσy hc₁ hc₂).2 hprod
  exact ⟨Φ, fun s hs ↦ (heq hs).trans (hΦ s)⟩

end Papers.arxiv_2404_01963
