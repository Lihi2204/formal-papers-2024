module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Peter Olamide Olanipekun,
"Fractional Integral Estimates of Hermite-Hadamard type in Global Nonpositive Curvature Spaces",
arXiv:2404.09400 (v1), https://arxiv.org/abs/2404.09400v1.
Original paper copyright (c) 2024 Peter Olamide Olanipekun, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
the original author is implied. See README.md. -/

public import PaperLib.Analysis.Convex.HConvex
public import PaperLib.Analysis.FractionalCalculus.Katugampola.Basic
public import PaperLib.Geometry.Metric.GeodesicConvex

/-!
# Fractional Hermite--Hadamard Estimates in Global Nonpositive Curvature Spaces

Formalization of Section 3 (`lines 394--476`) of Peter Olamide Olanipekun,
*"Fractional Integral Estimates of Hermite-Hadamard type in Global Nonpositive Curvature Spaces"*
(`arXiv:2404.09400v1`), paired with `Papers/arxiv_2404_09400/SquaredDistanceEstimates.lean`
(`lines 481--591`):

1. **Restricted segment midpoint & Katugampola change-of-variables bridges**:
   - `restrictedSegment_apply_half` and `restrictedSegment_isGeodesicSegment` for the subsegment
     $\gamma|_{[a^\rho, b^\rho]}(r) = \gamma((1 - r) a^\rho + r b^\rho)$.
   - `unit_rpow_integral_left_eq_katugampola`, `unit_rpow_integral_right_eq_katugampolaRight`, and
     `katugampola_segment_integral_eq` connecting $\int_0^1 t^{\alpha\rho - 1} g(t^\rho a^\rho +
     (1 - t^\rho) b^\rho)\,dt$ and $\int_0^1 t^{\alpha\rho - 1} g(t^\rho b^\rho + (1 - t^\rho)
     a^\rho)\,dt$ to the left- and right-sided Katugampola fractional integrals
     ${}^\rho I_{a^+}^\alpha (g \circ (\cdot)^\rho)(b)$ and
     ${}^\rho I_{b^-}^\alpha (g \circ (\cdot)^\rho)(a)$.
   - `unit_rpow_integral_mul_eq`, `unit_rpow_integral_holder_bound` (`\eqref{hol}`), and
     `unit_rpow_integral_one_sub_eq_katugampola` (`\eqref{jhk}`).
2. **Katugampola fractional Hermite--Hadamard $L^q$-estimate (`\eqref{cb1}`, repaired)**:
   - `katugampola_hermiteHadamard_lower` (lines 416--422),
     `katugampola_hermiteHadamard_intermediate` (`\eqref{cnw}`, lines 430--432),
     `katugampola_hermiteHadamard_Lp` (`\eqref{cb1}`),
     `katugampola_hermiteHadamard_Lp_of_continuousOn`, and the $\rho = 1$ specialization
     `katugampola_hermiteHadamard_Lp_rho_one`.
   - Incorporates the three repairs documented in `Papers/arxiv_2404_09400/Errata.lean`:
     (a) $1 < \alpha q$ so the Hölder conjugate exponent $p = q / (q - 1)$ satisfies
     $(\alpha - 1) p > -1$ (automatically yielding fractional integrability of $h$); (b) $a < b$ so
     $(b^\rho - a^\rho)^\alpha > 0$; and (c) ${}^\rho I_{0^+}^\alpha (u \mapsto h(u^\rho))(1)$ in
     place of ${}^\rho I_{0^+}^\alpha h(1)$.
3. **Refined Katugampola fractional Hermite--Hadamard estimate (Remark & `\eqref{cb2}`, repaired)**:
   - `riemannLiouvilleIntegralRight_zero_one_eq_unit_rpow` (Remark without spurious $\rho$),
     `katugampola_hermiteHadamard_refined` (`\eqref{cb2}` without spurious $\rho$ on
     $J_{1^-}^\alpha h(0)$ and with $u \mapsto h(u^\rho)$ in ${}^\rho I_{0^+}^\alpha$),
     `katugampola_hermiteHadamard_refined_of_continuousOn`, and
     `katugampola_hermiteHadamard_refined_rho_one`.

## Main declarations

* `Papers.arxiv_2404_09400.restrictedSegment`
* `Papers.arxiv_2404_09400.restrictedSegment_apply_half`
* `Papers.arxiv_2404_09400.restrictedSegment_isGeodesicSegment`
* `Papers.arxiv_2404_09400.unit_rpow_integral_left_eq_katugampola`
* `Papers.arxiv_2404_09400.unit_rpow_integral_right_eq_katugampolaRight`
* `Papers.arxiv_2404_09400.katugampola_segment_integral_eq`
* `Papers.arxiv_2404_09400.unit_rpow_integral_mul_eq`
* `Papers.arxiv_2404_09400.unit_rpow_integral_holder_bound`
* `Papers.arxiv_2404_09400.unit_rpow_integral_one_sub_eq_katugampola`
* `Papers.arxiv_2404_09400.katugampola_hermiteHadamard_lower`
* `Papers.arxiv_2404_09400.katugampola_hermiteHadamard_intermediate`
* `Papers.arxiv_2404_09400.katugampola_hermiteHadamard_Lp`
* `Papers.arxiv_2404_09400.katugampola_hermiteHadamard_Lp_of_continuousOn`
* `Papers.arxiv_2404_09400.katugampola_hermiteHadamard_Lp_rho_one`
* `Papers.arxiv_2404_09400.riemannLiouvilleIntegralRight_zero_one_eq_unit_rpow`
* `Papers.arxiv_2404_09400.katugampola_hermiteHadamard_refined`
* `Papers.arxiv_2404_09400.katugampola_hermiteHadamard_refined_of_continuousOn`
* `Papers.arxiv_2404_09400.katugampola_hermiteHadamard_refined_rho_one`

## Source correspondence

Formalizes `main.tex`, Section 3 (lines 394--476):
* Lines 404--413: `restrictedSegment`, `restrictedSegment_apply_half`,
  `restrictedSegment_isGeodesicSegment`.
* Lines 416--422: `unit_rpow_integral_left_eq_katugampola`,
  `unit_rpow_integral_right_eq_katugampolaRight`, `katugampola_segment_integral_eq`,
  `katugampola_hermiteHadamard_lower`.
* Lines 394--461 (`\eqref{cb1}`, `\eqref{cnw}`, `\eqref{hol}`, `\eqref{jhk}`):
  `katugampola_hermiteHadamard_intermediate`, `unit_rpow_integral_mul_eq`,
  `unit_rpow_integral_holder_bound`, `unit_rpow_integral_one_sub_eq_katugampola`,
  `katugampola_hermiteHadamard_Lp`, `katugampola_hermiteHadamard_Lp_of_continuousOn`,
  `katugampola_hermiteHadamard_Lp_rho_one`.
* Lines 463--476 (Remark & `\eqref{cb2}`):
  `riemannLiouvilleIntegralRight_zero_one_eq_unit_rpow`,
  `katugampola_hermiteHadamard_refined`,
  `katugampola_hermiteHadamard_refined_of_continuousOn`,
  `katugampola_hermiteHadamard_refined_rho_one`.

## Formalization Notes

See `Papers/arxiv_2404_09400/Errata.lean` for formal counterexamples to the un-repaired literal
statements of `\eqref{cb1}` and Remark 3.6 / `\eqref{cb2}` in `arXiv:2404.09400v1`.
-/

public section

namespace Papers.arxiv_2404_09400

open Filter MeasureTheory MeasureTheory.Katugampola Metric Real Set
open scoped ENNReal

/-! ### Restricted Geodesic Segments and Katugampola Change-of-Variables Bridges -/

section ChangeOfVariables

/-- The affine reparametrization $\gamma|_{[a^\rho, b^\rho]}(r) = \gamma((1 - r) a^\rho + r b^\rho)$
of a curve $\gamma : \mathbb{R} \to M$ onto the parameter subinterval $[a^\rho, b^\rho]$. -/
noncomputable def restrictedSegment {M : Type*} (γ : ℝ → M) (a b ρ : ℝ) (r : ℝ) : M :=
  γ ((1 - r) * a ^ ρ + r * b ^ ρ)

/-- Unapplied definitional equality for `restrictedSegment`. -/
theorem restrictedSegment_def {M : Type*} (γ : ℝ → M) (a b ρ : ℝ) :
    restrictedSegment γ a b ρ = fun r ↦ γ ((1 - r) * a ^ ρ + r * b ^ ρ) := (rfl)

/-- Pointwise evaluation of `restrictedSegment`. -/
@[simp]
theorem restrictedSegment_apply {M : Type*} (γ : ℝ → M) (a b ρ r : ℝ) :
    restrictedSegment γ a b ρ r = γ ((1 - r) * a ^ ρ + r * b ^ ρ) := (rfl)

/-- At $r = 1/2$, $\gamma|_{[a^\rho, b^\rho]}(1/2) = \gamma((a^\rho + b^\rho) / 2)$. -/
theorem restrictedSegment_apply_half {M : Type*} (γ : ℝ → M) (a b ρ : ℝ) :
    restrictedSegment γ a b ρ (1 / 2) = γ ((a ^ ρ + b ^ ρ) / 2) := by
  simp only [restrictedSegment_apply]
  congr 1
  ring

/-- For $0 \le a \le b \le 1$ and $\rho > 0$, if $\gamma$ is a constant-speed minimizing geodesic
segment, then $\gamma|_{[a^\rho, b^\rho]}$ is a constant-speed minimizing geodesic segment from
$\gamma(a^\rho)$ to $\gamma(b^\rho)$. -/
theorem restrictedSegment_isGeodesicSegment {M : Type*} [PseudoMetricSpace M] {γ : ℝ → M}
    {x₀ x₁ : M} (hγ : TauCeti.IsGeodesicSegment γ x₀ x₁) {a b ρ : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (hρ : 0 < ρ) :
    TauCeti.IsGeodesicSegment (restrictedSegment γ a b ρ) (γ (a ^ ρ)) (γ (b ^ ρ)) := by
  have haI : a ^ ρ ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.rpow_nonneg ha ρ, Real.rpow_le_one ha (hab.trans hb) hρ.le⟩
  have hbI : b ^ ρ ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.rpow_nonneg (ha.trans hab) ρ, Real.rpow_le_one (ha.trans hab) hb hρ.le⟩
  have hline : restrictedSegment γ a b ρ = fun r ↦ γ (AffineMap.lineMap (a ^ ρ) (b ^ ρ) r) := by
    ext r
    simp only [restrictedSegment, AffineMap.lineMap_apply_ring']
    congr 1
    ring
  rw [hline]
  exact hγ.comp_lineMap haI hbI

private lemma rpow_image_Ioo_unit {ρ : ℝ} (hρ : 0 < ρ) :
    (fun t : ℝ ↦ t ^ ρ) '' Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 := by
  ext u
  refine ⟨fun ⟨t, ht, htu⟩ ↦ htu ▸ ⟨Real.rpow_pos_of_pos ht.1 ρ, Real.rpow_lt_one ht.1.le ht.2 hρ⟩,
    fun hu ↦ ?_⟩
  refine ⟨u ^ ρ⁻¹, ⟨Real.rpow_pos_of_pos hu.1 ρ⁻¹, Real.rpow_lt_one hu.1.le hu.2 (inv_pos.mpr hρ)⟩,
    Real.rpow_inv_rpow hu.1.le hρ.ne'⟩

private lemma intervalIntegral_zero_one_eq_Ioo (φ : ℝ → ℝ) :
    ∫ t in (0 : ℝ)..1, φ t = ∫ t in Ioo (0 : ℝ) 1, φ t := by
  rw [intervalIntegral.integral_of_le zero_le_one, Measure.restrict_congr_set Ioo_ae_eq_Ioc]

private lemma intervalIntegral_unit_rpow_subst {α ρ : ℝ} (hρ : 0 < ρ) (φ : ℝ → ℝ) :
    (∫ t in (0 : ℝ)..1, t ^ (α * ρ - 1) * φ (t ^ ρ)) =
      ρ⁻¹ * ∫ u in Ioo (0 : ℝ) 1, u ^ (α - 1) * φ u := by
  rw [intervalIntegral_zero_one_eq_Ioo, ← integral_const_mul]
  conv_rhs =>
    rw [← rpow_image_Ioo_unit hρ,
      integral_image_eq_integral_deriv_smul_of_monotoneOn (s := Ioo (0 : ℝ) 1)
        (f' := fun t : ℝ ↦ ρ * t ^ (ρ - 1)) measurableSet_Ioo
        (fun t ht ↦ (Real.hasDerivAt_rpow_const (Or.inl ht.1.ne')).hasDerivWithinAt)
        (fun _ ht₁ _ _ h12 ↦ Real.rpow_le_rpow ht₁.1.le h12 hρ.le)]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  have ht0 : 0 < t := ht.1
  rw [smul_eq_mul, ← mul_assoc, ← mul_assoc, ← Real.rpow_mul ht0.le,
    show ρ * (α - 1) = α * ρ - ρ by ring]
  have hp : t ^ (ρ - 1) * t ^ (α * ρ - ρ) = t ^ (α * ρ - 1) := by
    rw [← Real.rpow_add ht0]
    congr 1
    ring
  calc t ^ (α * ρ - 1) * φ (t ^ ρ)
      = (ρ * ρ⁻¹) * ((t ^ (ρ - 1) * t ^ (α * ρ - ρ)) * φ (t ^ ρ)) := by
        rw [mul_inv_cancel₀ hρ.ne', one_mul, hp]
    _ = ρ * t ^ (ρ - 1) * ρ⁻¹ * t ^ (α * ρ - ρ) * φ (t ^ ρ) := by ring

private lemma riemannLiouvilleIntegral_eq_unit_Ioo {α A B : ℝ} (hα : 0 < α) (hAB : A < B)
    (g : ℝ → ℝ) :
    riemannLiouvilleIntegral α A g B =
      ((B - A) ^ α / Real.Gamma α) *
        ∫ u in Ioo (0 : ℝ) 1, u ^ (α - 1) * g (u * A + (1 - u) * B) := by
  have hBA : 0 < B - A := sub_pos.mpr hAB
  have him : (fun u : ℝ ↦ B - (B - A) * u) '' Ioo (0 : ℝ) 1 = Ioo A B := by
    ext s
    refine ⟨fun ⟨u, hu, hus⟩ ↦ ?_, fun hs ↦ ?_⟩
    · subst hus
      exact ⟨by nlinarith [hu.2], by nlinarith [hu.1]⟩
    · refine ⟨(B - s) / (B - A), ⟨div_pos (sub_pos.mpr hs.2) hBA,
        (div_lt_one hBA).mpr (by linarith [hs.1])⟩, ?_⟩
      field_simp [hBA.ne']
      ring
  have hderiv : ∀ u ∈ Ioo (0 : ℝ) 1,
      HasDerivWithinAt (fun v : ℝ ↦ B - (B - A) * v) (-(B - A)) (Ioo (0 : ℝ) 1) u := by
    intro u _
    have hd : HasDerivAt (fun v : ℝ ↦ B - (B - A) * v) (0 - (B - A) * 1) u :=
      (hasDerivAt_const u B).sub ((hasDerivAt_id' u).const_mul (B - A))
    simpa using hd.hasDerivWithinAt
  have hanti : AntitoneOn (fun v : ℝ ↦ B - (B - A) * v) (Ioo (0 : ℝ) 1) := by
    intro x _ y _ hxy
    dsimp only
    linarith [mul_le_mul_of_nonneg_left hxy hBA.le]
  rw [riemannLiouvilleIntegral_def, ← him,
    integral_image_eq_integral_deriv_smul_of_antitoneOn (s := Ioo (0 : ℝ) 1)
      (f' := fun _ : ℝ ↦ -(B - A)) measurableSet_Ioo hderiv hanti,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
  have hu0 : 0 < u := hu.1
  have hsub : B - (B - (B - A) * u) = (B - A) * u := by ring
  have hconv : B - (B - A) * u = u * A + (1 - u) * B := by ring
  rw [smul_eq_mul, smul_eq_mul, neg_neg, hsub, hconv, Real.mul_rpow hBA.le hu0.le]
  have hG : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
  have hBA_pow : (B - A) * (B - A) ^ (α - 1) = (B - A) ^ α := by
    conv_lhs => arg 1; rw [← Real.rpow_one (B - A)]
    rw [← Real.rpow_add hBA, add_sub_cancel]
  field_simp [hG]
  rw [hBA_pow]
  ring

private lemma riemannLiouvilleIntegralRight_eq_unit_Ioo {α A B : ℝ} (hα : 0 < α) (hAB : A < B)
    (g : ℝ → ℝ) :
    riemannLiouvilleIntegralRight α B g A =
      ((B - A) ^ α / Real.Gamma α) *
        ∫ u in Ioo (0 : ℝ) 1, u ^ (α - 1) * g (u * B + (1 - u) * A) := by
  have hBA : 0 < B - A := sub_pos.mpr hAB
  have him : (fun u : ℝ ↦ A + (B - A) * u) '' Ioo (0 : ℝ) 1 = Ioo A B := by
    ext s
    refine ⟨fun ⟨u, hu, hus⟩ ↦ ?_, fun hs ↦ ?_⟩
    · subst hus
      exact ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
    · refine ⟨(s - A) / (B - A), ⟨div_pos (sub_pos.mpr hs.1) hBA,
        (div_lt_one hBA).mpr (by linarith [hs.2])⟩, ?_⟩
      field_simp [hBA.ne']
      ring
  have hderiv : ∀ u ∈ Ioo (0 : ℝ) 1,
      HasDerivWithinAt (fun v : ℝ ↦ A + (B - A) * v) (B - A) (Ioo (0 : ℝ) 1) u := by
    intro u _
    have hd : HasDerivAt (fun v : ℝ ↦ A + (B - A) * v) (0 + (B - A) * 1) u :=
      (hasDerivAt_const u A).add ((hasDerivAt_id' u).const_mul (B - A))
    simpa using hd.hasDerivWithinAt
  have hmono : MonotoneOn (fun v : ℝ ↦ A + (B - A) * v) (Ioo (0 : ℝ) 1) := by
    intro x _ y _ hxy
    dsimp only
    linarith [mul_le_mul_of_nonneg_left hxy hBA.le]
  rw [riemannLiouvilleIntegralRight_def, ← him,
    integral_image_eq_integral_deriv_smul_of_monotoneOn (s := Ioo (0 : ℝ) 1)
      (f' := fun _ : ℝ ↦ B - A) measurableSet_Ioo hderiv hmono,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
  have hu0 : 0 < u := hu.1
  have hsub : A + (B - A) * u - A = (B - A) * u := by ring
  have hconv : A + (B - A) * u = B * u + A * (1 - u) := by ring
  have hconv' : u * B + (1 - u) * A = B * u + A * (1 - u) := by ring
  rw [smul_eq_mul, smul_eq_mul, hsub, hconv, hconv', Real.mul_rpow hBA.le hu0.le]
  have hG : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
  have hBA_pow : (B - A) * (B - A) ^ (α - 1) = (B - A) ^ α := by
    conv_lhs => arg 1; rw [← Real.rpow_one (B - A)]
    rw [← Real.rpow_add hBA, add_sub_cancel]
  field_simp [hG]
  rw [hBA_pow]
  ring

/-- Left-sided Katugampola change-of-variables bridge on $[0, 1]$: for $\alpha > 0$, $\rho > 0$,
and $0 \le a < b$,
$\int_0^1 t^{\alpha\rho - 1} g(t^\rho a^\rho + (1 - t^\rho) b^\rho)\,dt =
\frac{\rho^{\alpha - 1} \Gamma(\alpha)}{(b^\rho - a^\rho)^\alpha}
({}^\rho I_{a^+}^\alpha (g \circ (\cdot)^\rho))(b)$. -/
theorem unit_rpow_integral_left_eq_katugampola {α ρ a b : ℝ}
    (hα : 0 < α) (hρ : 0 < ρ) (ha : 0 ≤ a) (hab : a < b) (g : ℝ → ℝ) :
    (∫ t in (0 : ℝ)..1, t ^ (α * ρ - 1) * g (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ)) =
      (ρ ^ (α - 1) * Real.Gamma α / (b ^ ρ - a ^ ρ) ^ α) *
        katugampolaIntegral ρ α a (fun x ↦ g (x ^ ρ)) b := by
  have hAB : a ^ ρ < b ^ ρ := Real.rpow_lt_rpow ha hab hρ
  have hBA_pos : 0 < b ^ ρ - a ^ ρ := sub_pos.mpr hAB
  rw [intervalIntegral_unit_rpow_subst hρ (fun u ↦ g (u * a ^ ρ + (1 - u) * b ^ ρ)),
    katugampolaIntegral_comp_rpow_eq_riemannLiouvilleIntegral hρ ha (ha.trans hab.le) g,
    riemannLiouvilleIntegral_eq_unit_Ioo hα hAB g, smul_eq_mul]
  have hG : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
  have hBA_ne : (b ^ ρ - a ^ ρ) ^ α ≠ 0 := (Real.rpow_pos_of_pos hBA_pos α).ne'
  have hρ_pow : ρ ^ (α - 1) * ρ ^ (-α) = ρ⁻¹ := by
    rw [← Real.rpow_add hρ, show α - 1 + -α = -1 by ring, Real.rpow_neg_one]
  have hg_eq : ∀ u : ℝ, u * a ^ ρ + (1 - u) * b ^ ρ = a ^ ρ * u + b ^ ρ * (1 - u) :=
    fun u ↦ by ring
  simp_rw [hg_eq]
  calc ρ⁻¹ * ∫ u in Ioo (0 : ℝ) 1, u ^ (α - 1) * g (a ^ ρ * u + b ^ ρ * (1 - u))
      = (ρ ^ (α - 1) * ρ ^ (-α)) *
          ∫ u in Ioo (0 : ℝ) 1, u ^ (α - 1) * g (a ^ ρ * u + b ^ ρ * (1 - u)) := by rw [hρ_pow]
    _ = (ρ ^ (α - 1) * Real.Gamma α / (b ^ ρ - a ^ ρ) ^ α) *
          (ρ ^ (-α) * (((b ^ ρ - a ^ ρ) ^ α / Real.Gamma α) *
            ∫ u in Ioo (0 : ℝ) 1, u ^ (α - 1) * g (a ^ ρ * u + b ^ ρ * (1 - u)))) := by
        field_simp [hG, hBA_ne]

/-- Right-sided Katugampola change-of-variables bridge on $[0, 1]$: for $\alpha > 0$, $\rho > 0$,
and $0 \le a < b$,
$\int_0^1 t^{\alpha\rho - 1} g(t^\rho b^\rho + (1 - t^\rho) a^\rho)\,dt =
\frac{\rho^{\alpha - 1} \Gamma(\alpha)}{(b^\rho - a^\rho)^\alpha}
({}^\rho I_{b^-}^\alpha (g \circ (\cdot)^\rho))(a)$. -/
theorem unit_rpow_integral_right_eq_katugampolaRight {α ρ a b : ℝ}
    (hα : 0 < α) (hρ : 0 < ρ) (ha : 0 ≤ a) (hab : a < b) (g : ℝ → ℝ) :
    (∫ t in (0 : ℝ)..1, t ^ (α * ρ - 1) * g (t ^ ρ * b ^ ρ + (1 - t ^ ρ) * a ^ ρ)) =
      (ρ ^ (α - 1) * Real.Gamma α / (b ^ ρ - a ^ ρ) ^ α) *
        katugampolaIntegralRight ρ α b (fun y ↦ g (y ^ ρ)) a := by
  have hAB : a ^ ρ < b ^ ρ := Real.rpow_lt_rpow ha hab hρ
  have hBA_pos : 0 < b ^ ρ - a ^ ρ := sub_pos.mpr hAB
  rw [intervalIntegral_unit_rpow_subst hρ (fun u ↦ g (u * b ^ ρ + (1 - u) * a ^ ρ)),
    katugampolaIntegralRight_comp_rpow_eq_riemannLiouvilleIntegralRight hρ ha (ha.trans hab.le) g,
    riemannLiouvilleIntegralRight_eq_unit_Ioo hα hAB g, smul_eq_mul]
  have hG : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
  have hBA_ne : (b ^ ρ - a ^ ρ) ^ α ≠ 0 := (Real.rpow_pos_of_pos hBA_pos α).ne'
  have hρ_pow : ρ ^ (α - 1) * ρ ^ (-α) = ρ⁻¹ := by
    rw [← Real.rpow_add hρ, show α - 1 + -α = -1 by ring, Real.rpow_neg_one]
  have hg_eq : ∀ u : ℝ, u * b ^ ρ + (1 - u) * a ^ ρ = b ^ ρ * u + a ^ ρ * (1 - u) :=
    fun u ↦ by ring
  simp_rw [hg_eq]
  calc ρ⁻¹ * ∫ u in Ioo (0 : ℝ) 1, u ^ (α - 1) * g (b ^ ρ * u + a ^ ρ * (1 - u))
      = (ρ ^ (α - 1) * ρ ^ (-α)) *
          ∫ u in Ioo (0 : ℝ) 1, u ^ (α - 1) * g (b ^ ρ * u + a ^ ρ * (1 - u)) := by rw [hρ_pow]
    _ = (ρ ^ (α - 1) * Real.Gamma α / (b ^ ρ - a ^ ρ) ^ α) *
          (ρ ^ (-α) * (((b ^ ρ - a ^ ρ) ^ α / Real.Gamma α) *
            ∫ u in Ioo (0 : ℝ) 1, u ^ (α - 1) * g (b ^ ρ * u + a ^ ρ * (1 - u)))) := by
        field_simp [hG, hBA_ne]

/-- Combined Katugampola segment integral identity (lines 418--420 of `main.tex`): for
$\alpha > 0$, $\rho > 0$, $0 \le a < b$, and interval-integrable summands,
$\int_0^1 t^{\alpha\rho - 1} \bigl(f(\gamma(t^\rho a^\rho + (1 - t^\rho) b^\rho)) +
f(\gamma(t^\rho b^\rho + (1 - t^\rho) a^\rho))\bigr)\,dt =
\frac{\rho^{\alpha - 1} \Gamma(\alpha)}{(b^\rho - a^\rho)^\alpha}
\bigl({}^\rho I_{a^+}^\alpha (f \circ \gamma \circ (\cdot)^\rho)(b) +
{}^\rho I_{b^-}^\alpha (f \circ \gamma \circ (\cdot)^\rho)(a)\bigr)$. -/
theorem katugampola_segment_integral_eq {M : Type*} {γ : ℝ → M} {f : M → ℝ}
    {α ρ a b : ℝ} (hα : 0 < α) (hρ : 0 < ρ) (ha : 0 ≤ a) (hab : a < b)
    (hint₁ : IntervalIntegrable
      (fun t : ℝ ↦ t ^ (α * ρ - 1) * f (γ (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ))) volume 0 1)
    (hint₂ : IntervalIntegrable
      (fun t : ℝ ↦ t ^ (α * ρ - 1) * f (γ (t ^ ρ * b ^ ρ + (1 - t ^ ρ) * a ^ ρ))) volume 0 1) :
    (∫ t in (0 : ℝ)..1, t ^ (α * ρ - 1) *
      (f (γ (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ)) +
        f (γ (t ^ ρ * b ^ ρ + (1 - t ^ ρ) * a ^ ρ)))) =
      (ρ ^ (α - 1) * Real.Gamma α / (b ^ ρ - a ^ ρ) ^ α) *
        (katugampolaIntegral ρ α a (fun x ↦ f (γ (x ^ ρ))) b +
          katugampolaIntegralRight ρ α b (fun y ↦ f (γ (y ^ ρ))) a) := by
  have hsplit : ∀ t : ℝ, t ^ (α * ρ - 1) *
      (f (γ (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ)) +
        f (γ (t ^ ρ * b ^ ρ + (1 - t ^ ρ) * a ^ ρ))) =
      t ^ (α * ρ - 1) * f (γ (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ)) +
        t ^ (α * ρ - 1) * f (γ (t ^ ρ * b ^ ρ + (1 - t ^ ρ) * a ^ ρ)) := fun t ↦ by ring
  rw [intervalIntegral.integral_congr (fun t _ ↦ hsplit t),
    intervalIntegral.integral_add hint₁ hint₂,
    unit_rpow_integral_left_eq_katugampola hα hρ ha hab (fun r ↦ f (γ r)),
    unit_rpow_integral_right_eq_katugampolaRight hα hρ ha hab (fun r ↦ f (γ r)), mul_add]

/-- For $\beta > -1$ and any function $g$ continuous on $[0, 1]$, $t \mapsto t^\beta g(t)$ is
interval-integrable on $0..1$. -/
theorem intervalIntegrable_rpow_mul_of_continuousOn {β : ℝ} (hβ : -1 < β) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc (0 : ℝ) 1)) :
    IntervalIntegrable (fun t : ℝ ↦ t ^ β * g t) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  have hpow : IntegrableOn (fun t : ℝ ↦ t ^ β * |M|) (Ioc (0 : ℝ) 1) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact (intervalIntegral.intervalIntegrable_rpow' hβ).mul_const |M|
  refine hpow.mono' ?_ ?_
  · have hcont : ContinuousOn (fun t : ℝ ↦ t ^ β * g t) (Ioo (0 : ℝ) 1) :=
      ((continuousOn_id : ContinuousOn (fun t : ℝ ↦ t) (Ioo 0 1)).rpow_const
        fun _ ht ↦ Or.inl ht.1.ne').mul (hg.mono Ioo_subset_Icc_self)
    change AEStronglyMeasurable (fun t : ℝ ↦ t ^ β * g t) (volume.restrict (Ioc 0 1))
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact hcont.aestronglyMeasurable measurableSet_Ioo
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht.1 β)]
    exact mul_le_mul_of_nonneg_left
      ((hM t (Ioc_subset_Icc_self ht)).trans (le_abs_self M)) (Real.rpow_pos_of_pos ht.1 β).le

/-- Substitution identity $u = t^\rho$ on $[0, 1]$:
$\int_0^1 t^{\alpha\rho - 1} h(t^\rho)\,dt = \rho^{-1} \int_0^1 u^{\alpha - 1} h(u)\,du$. -/
theorem unit_rpow_integral_mul_eq {α ρ : ℝ} (hρ : 0 < ρ) (h : ℝ → ℝ) :
    (∫ t in (0 : ℝ)..1, t ^ (α * ρ - 1) * h (t ^ ρ)) =
      ρ⁻¹ * ∫ u in (0 : ℝ)..1, u ^ (α - 1) * h u := by
  rw [intervalIntegral_unit_rpow_subst hρ h, intervalIntegral_zero_one_eq_Ioo]

/-- Hölder inequality estimate `\eqref{hol}` (line 436 of `main.tex`, requiring $1 < \alpha q$):
for $\alpha > 0$, $\rho > 0$, $q > 1$, $1 < \alpha q$, and nonnegative $h \in L^q([0, 1])$,
$\int_0^1 t^{\alpha\rho - 1} h(t^\rho)\,dt \le \rho^{-1} \left(\frac{q - 1}{\alpha q - 1}\right)^
{(q - 1) / q} \|h\|_{L^q([0, 1])}$. -/
theorem unit_rpow_integral_holder_bound {α ρ q : ℝ} (hα : 0 < α) (hρ : 0 < ρ)
    (hq : 1 < q) (hαq : 1 < α * q) {h : ℝ → ℝ} (hh_nn : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ h u)
    (hh_lp : MemLp h (ENNReal.ofReal q) (volume.restrict (Icc 0 1))) :
    (∫ t in (0 : ℝ)..1, t ^ (α * ρ - 1) * h (t ^ ρ)) ≤
      ρ⁻¹ * ((q - 1) / (α * q - 1)) ^ ((q - 1) / q) *
        (eLpNorm h (ENNReal.ofReal q) (volume.restrict (Icc 0 1))).toReal := by
  let _ := hα
  rw [unit_rpow_integral_mul_eq hρ h, intervalIntegral_zero_one_eq_Ioo, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hρ.le)
  set p : ℝ := q / (q - 1)
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hp1 : 1 < p := (one_lt_div hq1).mpr (by linarith)
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hpq : p.HolderConjugate q := by
    rw [Real.holderConjugate_comm, Real.holderConjugate_iff_eq_conjExponent hq]
  have hβ : -1 < (α - 1) * p := by
    have hnum : 0 < (α * q - 1) / (q - 1) := div_pos (sub_pos.mpr hαq) hq1
    have heq : (α - 1) * p + 1 = (α * q - 1) / (q - 1) := by
      dsimp only [p]
      field_simp [hq1.ne']
      ring
    linarith
  have hp_aes : AEStronglyMeasurable (fun u : ℝ ↦ u ^ (α - 1)) (volume.restrict (Ioo 0 1)) :=
    ((continuousOn_id : ContinuousOn (fun u : ℝ ↦ u) (Ioo 0 1)).rpow_const
      fun _ hu ↦ Or.inl hu.1.ne').aestronglyMeasurable measurableSet_Ioo
  have hp_mem : MemLp (fun u : ℝ ↦ u ^ (α - 1)) (ENNReal.ofReal p) (volume.restrict (Ioo 0 1)) := by
    have hint_p : IntegrableOn (fun u : ℝ ↦ ‖u ^ (α - 1)‖ ^ p) (Ioo (0 : ℝ) 1) := by
      have hcongr : IntegrableOn (fun u : ℝ ↦ u ^ ((α - 1) * p)) (Ioo (0 : ℝ) 1) := by
        change Integrable (fun u : ℝ ↦ u ^ ((α - 1) * p)) (volume.restrict (Ioo 0 1))
        rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
        exact (intervalIntegral.intervalIntegrable_rpow' hβ).1
      refine hcongr.congr_fun (fun u hu ↦ ?_) measurableSet_Ioo
      rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hu.1 (α - 1)), ← Real.rpow_mul hu.1.le]
    rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
      (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top hp_aes]
    have hlin := hint_p.hasFiniteIntegral
    rw [hasFiniteIntegral_iff_eNorm] at hlin
    convert hlin using 1
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (Real.rpow_pos_of_pos hu.1 (α - 1)),
      ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hu.1 (α - 1)),
      ENNReal.toReal_ofReal hp0.le, Real.eNorm_eq_ofReal_abs, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos hu.1 (α - 1)),
      abs_of_pos (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hu.1 (α - 1)) p)]
  have hq_mem : MemLp h (ENNReal.ofReal q) (volume.restrict (Ioo 0 1)) :=
    hh_lp.mono_measure (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
  have hholder := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦ (Real.rpow_pos_of_pos hu.1 (α - 1)).le)
    (ae_restrict_of_forall_mem measurableSet_Ioo hh_nn) hp_mem hq_mem
  have hnorm_p :
      (∫ u in Ioo (0 : ℝ) 1, (u ^ (α - 1)) ^ p) ^ (1 / p) =
        ((q - 1) / (α * q - 1)) ^ ((q - 1) / q) := by
    have hint_eq : (∫ u in Ioo (0 : ℝ) 1, (u ^ (α - 1)) ^ p) = (q - 1) / (α * q - 1) := by
      have hcongr : (∫ u in Ioo (0 : ℝ) 1, (u ^ (α - 1)) ^ p) =
          ∫ u in Ioo (0 : ℝ) 1, u ^ ((α - 1) * p) :=
        setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ (Real.rpow_mul hu.1.le _ _).symm
      rw [hcongr, ← intervalIntegral_zero_one_eq_Ioo, integral_rpow (Or.inl hβ), Real.one_rpow,
        Real.zero_rpow (by linarith), sub_zero]
      have hαq1 : α * q - 1 ≠ 0 := (sub_pos.mpr hαq).ne'
      have hden : (α - 1) * p + 1 = (α * q - 1) / (q - 1) := by
        dsimp only [p]
        field_simp [hq1.ne']
        ring
      rw [hden, one_div_div]
    rw [hint_eq]
    congr 1
    dsimp only [p]
    field_simp [hq.ne']
  have hnorm_q :
      (∫ u in Ioo (0 : ℝ) 1, h u ^ q) ^ (1 / q) =
        (eLpNorm h (ENNReal.ofReal q) (volume.restrict (Icc 0 1))).toReal := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal
      (ENNReal.ofReal_pos.mpr (zero_lt_one.trans hq)).ne' ENNReal.ofReal_ne_top
      hh_lp.aestronglyMeasurable,
      ENNReal.toReal_ofReal (zero_le_one.trans hq.le),
      ← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    have hcongr : (∫⁻ u in Ioo (0 : ℝ) 1, ‖h u‖ₑ ^ q) =
        ∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal (h u ^ q) := by
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hh_nn u hu),
        ENNReal.ofReal_rpow_of_nonneg (hh_nn u hu) (zero_le_one.trans hq.le)]
    have hnn_int : 0 ≤ ∫ u in Ioo (0 : ℝ) 1, h u ^ q :=
      setIntegral_nonneg measurableSet_Ioo fun u hu ↦ Real.rpow_nonneg (hh_nn u hu) q
    rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal]
    · have hpow := ENNReal.ofReal_rpow_of_nonneg hnn_int
        (one_div_nonneg.mpr (zero_le_one.trans hq.le))
      rw [hpow, ENNReal.toReal_ofReal (Real.rpow_nonneg hnn_int _)]
    · have hq_int := hq_mem.integrable_norm_rpow (ENNReal.ofReal_pos.mpr (zero_lt_one.trans hq)).ne'
        ENNReal.ofReal_ne_top
      rw [ENNReal.toReal_ofReal (zero_le_one.trans hq.le)] at hq_int
      have hq_int' : IntegrableOn (fun u : ℝ ↦ ‖h u‖ ^ q) (Ioo (0 : ℝ) 1) := hq_int
      exact hq_int'.congr_fun (fun u hu ↦ by
        dsimp only
        rw [Real.norm_eq_abs, abs_of_nonneg (hh_nn u hu)]) measurableSet_Ioo
    · exact ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦
        Real.rpow_nonneg (hh_nn u hu) q
  rwa [hnorm_p, hnorm_q] at hholder

/-- Change-of-variables identity `\eqref{jhk}` (line 447 of `main.tex`, repaired with
$u \mapsto h(u^\rho)$): for $\alpha > 0$ and $\rho > 0$,
$\int_0^1 t^{\alpha\rho - 1} h(1 - t^\rho)\,dt =
\frac{\Gamma(\alpha)}{\rho^{1 - \alpha}} ({}^\rho I_{0^+}^\alpha (u \mapsto h(u^\rho)))(1)$. -/
theorem unit_rpow_integral_one_sub_eq_katugampola {α ρ : ℝ} (hα : 0 < α) (hρ : 0 < ρ)
    (h : ℝ → ℝ) :
    (∫ t in (0 : ℝ)..1, t ^ (α * ρ - 1) * h (1 - t ^ ρ)) =
      (Real.Gamma α / ρ ^ (1 - α)) * katugampolaIntegral ρ α 0 (fun u ↦ h (u ^ ρ)) 1 := by
  have h01 := unit_rpow_integral_left_eq_katugampola hα hρ le_rfl zero_lt_one h
  rw [Real.zero_rpow hρ.ne', Real.one_rpow, sub_zero, Real.one_rpow, div_one] at h01
  have hsimp : (fun t : ℝ ↦ t ^ (α * ρ - 1) * h (t ^ ρ * 0 + (1 - t ^ ρ) * 1)) =
      fun t : ℝ ↦ t ^ (α * ρ - 1) * h (1 - t ^ ρ) := by
    ext t
    ring_nf
  rw [hsimp] at h01
  have hρ_eq : ρ ^ (α - 1) = (ρ ^ (1 - α))⁻¹ := by
    rw [← Real.rpow_neg hρ.le]
    congr 1
    ring
  rw [h01, hρ_eq, div_eq_mul_inv]
  ring

end ChangeOfVariables

/-! ### Katugampola Fractional Hermite--Hadamard Estimates (`\eqref{cb1}` and `\eqref{cb2}`) -/

section MainEstimates

private lemma rpow_mem_Icc_of_mem_Icc {x ρ : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hρ : 0 < ρ) :
    x ^ ρ ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.rpow_nonneg hx0 ρ, Real.rpow_le_one hx0 hx1 hρ.le⟩

private lemma rpow_prefactor_eq {α ρ a b : ℝ} (hα : 0 < α) (hρ : 0 < ρ) :
    α * ρ * (ρ ^ (α - 1) * Real.Gamma α / (b ^ ρ - a ^ ρ) ^ α) =
      ρ ^ α * Real.Gamma (α + 1) / (b ^ ρ - a ^ ρ) ^ α := by
  have hρ_pow : ρ * ρ ^ (α - 1) = ρ ^ α := by
    calc ρ * ρ ^ (α - 1) = ρ ^ (1 : ℝ) * ρ ^ (α - 1) := by rw [Real.rpow_one]
      _ = ρ ^ (1 + (α - 1)) := (Real.rpow_add hρ _ _).symm
      _ = ρ ^ α := by ring_nf
  rw [Real.Gamma_add_one hα.ne', ← hρ_pow]
  ring

private lemma rpow_inv_one_sub_eq {α ρ : ℝ} (hρ : 0 < ρ) :
    ρ * (ρ ^ (1 - α))⁻¹ = ρ ^ α := by
  calc ρ * (ρ ^ (1 - α))⁻¹ = ρ ^ (1 : ℝ) * ρ ^ (-(1 - α)) := by
        rw [Real.rpow_one, Real.rpow_neg hρ.le]
    _ = ρ ^ (1 + -(1 - α)) := (Real.rpow_add hρ _ _).symm
    _ = ρ ^ α := by ring_nf

private lemma rpow_segment_intervalIntegrables {M : Type*} {γ : ℝ → M} {f : M → ℝ}
    {h : ℝ → ℝ} {α ρ a b : ℝ} (hα : 0 < α) (hρ : 0 < ρ) (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 1) (hfg_cont : ContinuousOn (fun r : ℝ ↦ f (γ r)) (Icc 0 1))
    (hh_cont : ContinuousOn h (Icc 0 1)) :
    IntervalIntegrable
      (fun t : ℝ ↦ t ^ (α * ρ - 1) * f (γ (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ))) volume 0 1 ∧
    IntervalIntegrable
      (fun t : ℝ ↦ t ^ (α * ρ - 1) * f (γ (t ^ ρ * b ^ ρ + (1 - t ^ ρ) * a ^ ρ))) volume 0 1 ∧
    IntervalIntegrable (fun t : ℝ ↦ t ^ (α * ρ - 1) * h (t ^ ρ)) volume 0 1 ∧
    IntervalIntegrable (fun t : ℝ ↦ t ^ (α * ρ - 1) * h (1 - t ^ ρ)) volume 0 1 := by
  have hβ : -1 < α * ρ - 1 := by linarith [mul_pos hα hρ]
  have haI := rpow_mem_Icc_of_mem_Icc ha (hab.trans hb) hρ
  have hbI := rpow_mem_Icc_of_mem_Icc (ha.trans hab) hb hρ
  have hmaps_pow : MapsTo (fun t : ℝ ↦ t ^ ρ) (Icc 0 1) (Icc 0 1) :=
    fun t ht ↦ rpow_mem_Icc_of_mem_Icc ht.1 ht.2 hρ
  have hcont_pow : ContinuousOn (fun t : ℝ ↦ t ^ ρ) (Icc 0 1) :=
    continuousOn_id.rpow_const fun _ _ ↦ Or.inr hρ.le
  have hmaps₁ : MapsTo (fun t : ℝ ↦ t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ) (Icc 0 1) (Icc 0 1) := by
    intro t ht; have hu := hmaps_pow ht
    exact ⟨by nlinarith [hu.1, hu.2, haI.1, hbI.1], by nlinarith [hu.1, hu.2, haI.2, hbI.2]⟩
  have hmaps₂ : MapsTo (fun t : ℝ ↦ t ^ ρ * b ^ ρ + (1 - t ^ ρ) * a ^ ρ) (Icc 0 1) (Icc 0 1) := by
    intro t ht; have hu := hmaps_pow ht
    exact ⟨by nlinarith [hu.1, hu.2, haI.1, hbI.1], by nlinarith [hu.1, hu.2, haI.2, hbI.2]⟩
  exact ⟨intervalIntegrable_rpow_mul_of_continuousOn hβ
      (hfg_cont.comp ((hcont_pow.mul continuousOn_const).add
        ((continuousOn_const.sub hcont_pow).mul continuousOn_const)) hmaps₁),
    intervalIntegrable_rpow_mul_of_continuousOn hβ
      (hfg_cont.comp ((hcont_pow.mul continuousOn_const).add
        ((continuousOn_const.sub hcont_pow).mul continuousOn_const)) hmaps₂),
    intervalIntegrable_rpow_mul_of_continuousOn hβ (hh_cont.comp hcont_pow hmaps_pow),
    intervalIntegrable_rpow_mul_of_continuousOn hβ
      (hh_cont.comp (continuousOn_const.sub hcont_pow) fun t ht ↦
        ⟨sub_nonneg.mpr (hmaps_pow ht).2, sub_le_self 1 (hmaps_pow ht).1⟩)⟩

/-- Lower Katugampola fractional Hermite--Hadamard bound:
$f(\gamma|_{[a^\rho, b^\rho]}(1/2)) \le
\frac{\rho^\alpha \Gamma(\alpha + 1)}{(b^\rho - a^\rho)^\alpha} h(1/2)
\bigl({}^\rho I_{a^+}^\alpha (f \circ \gamma \circ (\cdot)^\rho)(b) +
{}^\rho I_{b^-}^\alpha (f \circ \gamma \circ (\cdot)^\rho)(a)\bigr)$. -/
theorem katugampola_hermiteHadamard_lower {M : Type*} [PseudoMetricSpace M]
    {K : Set M} {f : M → ℝ} {h : ℝ → ℝ} {γ : ℝ → M} {x₀ x₁ : M} {α ρ a b : ℝ}
    (hK : IsGeodesicallyConvex K) (hf : GeodesicallyHConvexOn K h f)
    (hγ : TauCeti.IsGeodesicSegment γ x₀ x₁) (hx₀ : x₀ ∈ K) (hx₁ : x₁ ∈ K)
    (hα : 0 < α) (hρ : 0 < ρ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hint₁ : IntervalIntegrable
      (fun t : ℝ ↦ t ^ (α * ρ - 1) * f (γ (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ))) volume 0 1)
    (hint₂ : IntervalIntegrable
      (fun t : ℝ ↦ t ^ (α * ρ - 1) * f (γ (t ^ ρ * b ^ ρ + (1 - t ^ ρ) * a ^ ρ))) volume 0 1) :
    f (restrictedSegment γ a b ρ (1 / 2)) ≤
      (ρ ^ α * Real.Gamma (α + 1) / (b ^ ρ - a ^ ρ) ^ α) * h (1 / 2) *
        (katugampolaIntegral ρ α a (fun x ↦ f (γ (x ^ ρ))) b +
          katugampolaIntegralRight ρ α b (fun y ↦ f (γ (y ^ ρ))) a) := by
  have hγ_a : γ (a ^ ρ) ∈ K := isGeodesicallyConvex_iff.1 hK hγ hx₀ hx₁ (a ^ ρ)
    (rpow_mem_Icc_of_mem_Icc ha (hab.le.trans hb) hρ)
  have hγ_b : γ (b ^ ρ) ∈ K := isGeodesicallyConvex_iff.1 hK hγ hx₀ hx₁ (b ^ ρ)
    (rpow_mem_Icc_of_mem_Icc (ha.trans hab.le) hb hρ)
  have hsub_seg := restrictedSegment_isGeodesicSegment hγ ha hab.le hb hρ
  have hsub_maps : MapsTo (restrictedSegment γ a b ρ) (Icc 0 1) K :=
    fun r hr ↦ isGeodesicallyConvex_iff.1 hK hsub_seg hγ_a hγ_b r hr
  have hpt_low : ∀ t ∈ Ioo (0 : ℝ) 1,
      t ^ (α * ρ - 1) * f (restrictedSegment γ a b ρ (1 / 2)) ≤
        t ^ (α * ρ - 1) * (h (1 / 2) * (f (γ (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ)) +
          f (γ (t ^ ρ * b ^ ρ + (1 - t ^ ρ) * a ^ ρ)))) := by
    intro t ht
    have htI : t ^ ρ ∈ Icc (0 : ℝ) 1 :=
      ⟨Real.rpow_nonneg ht.1.le ρ, Real.rpow_le_one ht.1.le ht.2.le hρ.le⟩
    have h1tI : 1 - t ^ ρ ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr htI.2, sub_le_self 1 htI.1⟩
    have hmid := (Metric.geodesicallyHConvexOn_iff.1 hf) (hsub_maps h1tI) (hsub_maps htI)
      (hsub_seg.comp_lineMap h1tI htI)
      (fun r hr ↦ hsub_maps ((convex_Icc (0 : ℝ) 1).lineMap_mem h1tI htI hr))
      (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1)
    have hmid_pt :
        restrictedSegment γ a b ρ (AffineMap.lineMap (1 - t ^ ρ) (t ^ ρ) (1 / 2 : ℝ)) =
          restrictedSegment γ a b ρ (1 / 2) := by
      simp only [restrictedSegment, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
      congr 1; ring
    have h1_pt : restrictedSegment γ a b ρ (1 - t ^ ρ) =
        γ (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ) := by
      simp only [restrictedSegment]; congr 1; ring
    have h2_pt : restrictedSegment γ a b ρ (t ^ ρ) =
        γ (t ^ ρ * b ^ ρ + (1 - t ^ ρ) * a ^ ρ) := by
      simp only [restrictedSegment]; congr 1; ring
    rw [hmid_pt, h1_pt, h2_pt] at hmid
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_pos_of_pos ht.1 _).le
    linarith
  have hsum_int : IntervalIntegrable
      (fun t : ℝ ↦ t ^ (α * ρ - 1) * (f (γ (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ)) +
        f (γ (t ^ ρ * b ^ ρ + (1 - t ^ ρ) * a ^ ρ)))) volume 0 1 := by
    have hsp : ∀ t : ℝ, t ^ (α * ρ - 1) * (f (γ (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ)) +
        f (γ (t ^ ρ * b ^ ρ + (1 - t ^ ρ) * a ^ ρ))) =
        t ^ (α * ρ - 1) * f (γ (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ)) +
          t ^ (α * ρ - 1) * f (γ (t ^ ρ * b ^ ρ + (1 - t ^ ρ) * a ^ ρ)) := fun t ↦ by ring
    exact (hint₁.add hint₂).congr (fun t _ ↦ (hsp t).symm)
  have hlhs_int : IntervalIntegrable
      (fun t : ℝ ↦ t ^ (α * ρ - 1) * f (restrictedSegment γ a b ρ (1 / 2))) volume 0 1 :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith [mul_pos hα hρ])).mul_const _
  have hmono : (∫ t in (0 : ℝ)..1, t ^ (α * ρ - 1) * f (restrictedSegment γ a b ρ (1 / 2))) ≤
      h (1 / 2) * ∫ t in (0 : ℝ)..1, t ^ (α * ρ - 1) *
        (f (γ (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ)) +
          f (γ (t ^ ρ * b ^ ρ + (1 - t ^ ρ) * a ^ ρ))) := by
    rw [intervalIntegral_zero_one_eq_Ioo, intervalIntegral_zero_one_eq_Ioo, ← integral_const_mul]
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hlhs_int hsum_int
    change Integrable _ (volume.restrict (Ioc 0 1)) at hlhs_int hsum_int
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hlhs_int hsum_int
    refine setIntegral_mono_on hlhs_int (hsum_int.const_mul _) measurableSet_Ioo fun t ht ↦ ?_
    have hp := hpt_low t ht; linarith
  have hlhs_val :
      (∫ t in (0 : ℝ)..1, t ^ (α * ρ - 1) * f (restrictedSegment γ a b ρ (1 / 2))) =
        (α * ρ)⁻¹ * f (restrictedSegment γ a b ρ (1 / 2)) := by
    rw [intervalIntegral.integral_mul_const, integral_rpow (Or.inl (by linarith [mul_pos hα hρ])),
      Real.one_rpow, sub_add_cancel, Real.zero_rpow (mul_pos hα hρ).ne', sub_zero, one_div]
  rw [hlhs_val, katugampola_segment_integral_eq hα hρ ha hab hint₁ hint₂] at hmono
  have hmul := mul_le_mul_of_nonneg_left hmono (mul_pos hα hρ).le
  calc f (restrictedSegment γ a b ρ (1 / 2))
      = (α * ρ) * ((α * ρ)⁻¹ * f (restrictedSegment γ a b ρ (1 / 2))) := by
        rw [← mul_assoc, mul_inv_cancel₀ (mul_pos hα hρ).ne', one_mul]
    _ ≤ (α * ρ) * (h (1 / 2) * ((ρ ^ (α - 1) * Real.Gamma α / (b ^ ρ - a ^ ρ) ^ α) *
          (katugampolaIntegral ρ α a (fun x ↦ f (γ (x ^ ρ))) b +
            katugampolaIntegralRight ρ α b (fun y ↦ f (γ (y ^ ρ))) a))) := hmul
    _ = (ρ ^ α * Real.Gamma (α + 1) / (b ^ ρ - a ^ ρ) ^ α) * h (1 / 2) *
          (katugampolaIntegral ρ α a (fun x ↦ f (γ (x ^ ρ))) b +
            katugampolaIntegralRight ρ α b (fun y ↦ f (γ (y ^ ρ))) a) := by
        rw [← rpow_prefactor_eq hα hρ]; ring

/-- Intermediate upper Katugampola integral bound: for a geodesically $h$-convex function $f$ on a
geodesically convex set $K$ and a constant-speed minimizing geodesic segment $\gamma$ with
endpoints in $K$, when $0 \le h(1/2)$,
$\frac{\rho^\alpha \Gamma(\alpha + 1)}{(b^\rho - a^\rho)^\alpha} h(1/2)
\bigl({}^\rho I_{a^+}^\alpha (f \circ \gamma \circ (\cdot)^\rho)(b) +
{}^\rho I_{b^-}^\alpha (f \circ \gamma \circ (\cdot)^\rho)(a)\bigr) \le
h(1/2) \alpha \rho \bigl(f(\gamma(a^\rho)) + f(\gamma(b^\rho))\bigr)
\int_0^1 t^{\alpha\rho - 1} \bigl(h(t^\rho) + h(1 - t^\rho)\bigr)\,dt$. -/
theorem katugampola_hermiteHadamard_intermediate {M : Type*} [PseudoMetricSpace M]
    {K : Set M} {f : M → ℝ} {h : ℝ → ℝ} {γ : ℝ → M} {x₀ x₁ : M} {α ρ a b : ℝ}
    (hK : IsGeodesicallyConvex K) (hf : GeodesicallyHConvexOn K h f)
    (hγ : TauCeti.IsGeodesicSegment γ x₀ x₁) (hx₀ : x₀ ∈ K) (hx₁ : x₁ ∈ K)
    (hα : 0 < α) (hρ : 0 < ρ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hh_half : 0 ≤ h (1 / 2))
    (hint₁ : IntervalIntegrable
      (fun t : ℝ ↦ t ^ (α * ρ - 1) * f (γ (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ))) volume 0 1)
    (hint₂ : IntervalIntegrable
      (fun t : ℝ ↦ t ^ (α * ρ - 1) * f (γ (t ^ ρ * b ^ ρ + (1 - t ^ ρ) * a ^ ρ))) volume 0 1)
    (hh_int : IntervalIntegrable
      (fun t : ℝ ↦ t ^ (α * ρ - 1) * (h (t ^ ρ) + h (1 - t ^ ρ))) volume 0 1) :
    (ρ ^ α * Real.Gamma (α + 1) / (b ^ ρ - a ^ ρ) ^ α) * h (1 / 2) *
        (katugampolaIntegral ρ α a (fun x ↦ f (γ (x ^ ρ))) b +
          katugampolaIntegralRight ρ α b (fun y ↦ f (γ (y ^ ρ))) a) ≤
      h (1 / 2) * α * ρ * (f (γ (a ^ ρ)) + f (γ (b ^ ρ))) *
        ∫ t in (0 : ℝ)..1, t ^ (α * ρ - 1) * (h (t ^ ρ) + h (1 - t ^ ρ)) := by
  have hγ_a : γ (a ^ ρ) ∈ K := isGeodesicallyConvex_iff.1 hK hγ hx₀ hx₁ (a ^ ρ)
    (rpow_mem_Icc_of_mem_Icc ha (hab.le.trans hb) hρ)
  have hγ_b : γ (b ^ ρ) ∈ K := isGeodesicallyConvex_iff.1 hK hγ hx₀ hx₁ (b ^ ρ)
    (rpow_mem_Icc_of_mem_Icc (ha.trans hab.le) hb hρ)
  have hsub_seg := restrictedSegment_isGeodesicSegment hγ ha hab.le hb hρ
  have hsub_maps : MapsTo (restrictedSegment γ a b ρ) (Icc 0 1) K :=
    fun r hr ↦ isGeodesicallyConvex_iff.1 hK hsub_seg hγ_a hγ_b r hr
  have hpt : ∀ t ∈ Ioo (0 : ℝ) 1,
      t ^ (α * ρ - 1) * (f (γ (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ)) +
        f (γ (t ^ ρ * b ^ ρ + (1 - t ^ ρ) * a ^ ρ))) ≤
      t ^ (α * ρ - 1) * ((h (t ^ ρ) + h (1 - t ^ ρ)) *
        (f (γ (a ^ ρ)) + f (γ (b ^ ρ)))) := by
    intro t ht
    have htI : t ^ ρ ∈ Icc (0 : ℝ) 1 :=
      ⟨Real.rpow_nonneg ht.1.le ρ, Real.rpow_le_one ht.1.le ht.2.le hρ.le⟩
    have h1tI : 1 - t ^ ρ ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr htI.2, sub_le_self 1 htI.1⟩
    have hle₁ := (Metric.geodesicallyHConvexOn_iff.1 hf) hγ_a hγ_b hsub_seg hsub_maps h1tI
    have hle₂ := (Metric.geodesicallyHConvexOn_iff.1 hf) hγ_a hγ_b hsub_seg hsub_maps htI
    have heq₁ : restrictedSegment γ a b ρ (1 - t ^ ρ) =
        γ (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ) := by
      simp only [restrictedSegment]; congr 1; ring
    have heq₂ : restrictedSegment γ a b ρ (t ^ ρ) =
        γ (t ^ ρ * b ^ ρ + (1 - t ^ ρ) * a ^ ρ) := by
      simp only [restrictedSegment]; congr 1; ring
    rw [heq₁, sub_sub_cancel] at hle₁
    rw [heq₂] at hle₂
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_pos_of_pos ht.1 _).le
    linarith
  have hsum_int : IntervalIntegrable
      (fun t : ℝ ↦ t ^ (α * ρ - 1) * (f (γ (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ)) +
        f (γ (t ^ ρ * b ^ ρ + (1 - t ^ ρ) * a ^ ρ)))) volume 0 1 := by
    have hsp : ∀ t : ℝ, t ^ (α * ρ - 1) * (f (γ (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ)) +
        f (γ (t ^ ρ * b ^ ρ + (1 - t ^ ρ) * a ^ ρ))) =
        t ^ (α * ρ - 1) * f (γ (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ)) +
          t ^ (α * ρ - 1) * f (γ (t ^ ρ * b ^ ρ + (1 - t ^ ρ) * a ^ ρ)) := fun t ↦ by ring
    exact (hint₁.add hint₂).congr (fun t _ ↦ (hsp t).symm)
  have hmono : (∫ t in (0 : ℝ)..1, t ^ (α * ρ - 1) *
      (f (γ (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ)) +
        f (γ (t ^ ρ * b ^ ρ + (1 - t ^ ρ) * a ^ ρ)))) ≤
      (f (γ (a ^ ρ)) + f (γ (b ^ ρ))) *
        ∫ t in (0 : ℝ)..1, t ^ (α * ρ - 1) * (h (t ^ ρ) + h (1 - t ^ ρ)) := by
    rw [intervalIntegral_zero_one_eq_Ioo, intervalIntegral_zero_one_eq_Ioo, ← integral_const_mul]
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hsum_int hh_int
    change Integrable _ (volume.restrict (Ioc 0 1)) at hsum_int hh_int
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hsum_int hh_int
    refine setIntegral_mono_on hsum_int (hh_int.const_mul _) measurableSet_Ioo fun t ht ↦ ?_
    have hp := hpt t ht; linarith
  rw [katugampola_segment_integral_eq hα hρ ha hab hint₁ hint₂] at hmono
  have hmul := mul_le_mul_of_nonneg_left hmono (by positivity : 0 ≤ h (1 / 2) * α * ρ)
  calc (ρ ^ α * Real.Gamma (α + 1) / (b ^ ρ - a ^ ρ) ^ α) * h (1 / 2) *
        (katugampolaIntegral ρ α a (fun x ↦ f (γ (x ^ ρ))) b +
          katugampolaIntegralRight ρ α b (fun y ↦ f (γ (y ^ ρ))) a)
      = (h (1 / 2) * α * ρ) * ((ρ ^ (α - 1) * Real.Gamma α / (b ^ ρ - a ^ ρ) ^ α) *
          (katugampolaIntegral ρ α a (fun x ↦ f (γ (x ^ ρ))) b +
            katugampolaIntegralRight ρ α b (fun y ↦ f (γ (y ^ ρ))) a)) := by
        rw [← rpow_prefactor_eq hα hρ]; ring
    _ ≤ (h (1 / 2) * α * ρ) * ((f (γ (a ^ ρ)) + f (γ (b ^ ρ))) *
          ∫ t in (0 : ℝ)..1, t ^ (α * ρ - 1) * (h (t ^ ρ) + h (1 - t ^ ρ))) := hmul
    _ = h (1 / 2) * α * ρ * (f (γ (a ^ ρ)) + f (γ (b ^ ρ))) *
          ∫ t in (0 : ℝ)..1, t ^ (α * ρ - 1) * (h (t ^ ρ) + h (1 - t ^ ρ)) := by ring

private lemma intervalIntegrable_unit_rpow_subst_iff {α ρ : ℝ} (hρ : 0 < ρ) (φ : ℝ → ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ t ^ (α * ρ - 1) * φ (t ^ ρ)) volume 0 1 ↔
      IntegrableOn (fun u : ℝ ↦ u ^ (α - 1) * φ u) (Ioo (0 : ℝ) 1) := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  symm
  rw [← rpow_image_Ioo_unit hρ,
    integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn measurableSet_Ioo
      (fun t ht ↦ (Real.hasDerivAt_rpow_const (Or.inl ht.1.ne')).hasDerivWithinAt)
      (fun _ ht₁ _ _ h12 ↦ Real.rpow_le_rpow ht₁.1.le h12 hρ.le)]
  have hcongr : IntegrableOn
      (fun t : ℝ ↦ (ρ * t ^ (ρ - 1)) • ((t ^ ρ) ^ (α - 1) * φ (t ^ ρ))) (Ioo (0 : ℝ) 1) ↔
      IntegrableOn (fun t : ℝ ↦ ρ • (t ^ (α * ρ - 1) * φ (t ^ ρ))) (Ioo (0 : ℝ) 1) := by
    refine integrableOn_congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
    have ht0 : 0 < t := ht.1
    rw [smul_eq_mul, smul_eq_mul, ← Real.rpow_mul ht0.le, show ρ * (α - 1) = α * ρ - ρ by ring]
    have hp : t ^ (ρ - 1) * t ^ (α * ρ - ρ) = t ^ (α * ρ - 1) := by
      rw [← Real.rpow_add ht0]
      congr 1
      ring
    calc (ρ * t ^ (ρ - 1)) * (t ^ (α * ρ - ρ) * φ (t ^ ρ))
        = ρ * ((t ^ (ρ - 1) * t ^ (α * ρ - ρ)) * φ (t ^ ρ)) := by ring
      _ = ρ * (t ^ (α * ρ - 1) * φ (t ^ ρ)) := by rw [hp]
  rw [hcongr, rpow_image_Ioo_unit hρ]
  exact integrable_fun_smul_iff hρ.ne' (fun t : ℝ ↦ t ^ (α * ρ - 1) * φ (t ^ ρ))

private lemma intervalIntegrable_unit_rpow_left_iff_katugampola {α ρ a b : ℝ}
    (hα : 0 < α) (hρ : 0 < ρ) (ha : 0 ≤ a) (hab : a < b) (g : ℝ → ℝ) :
    IntervalIntegrable
      (fun t : ℝ ↦ t ^ (α * ρ - 1) * g (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ)) volume 0 1 ↔
      KatugampolaIntegrable ρ α a (fun x ↦ g (x ^ ρ)) b := by
  have hAB : a ^ ρ < b ^ ρ := Real.rpow_lt_rpow ha hab hρ
  have hBA : 0 < b ^ ρ - a ^ ρ := sub_pos.mpr hAB
  have ha_pow : 0 ≤ a ^ ρ := Real.rpow_nonneg ha ρ
  rw [katugampolaIntegrable_iff_riemannLiouvilleIntegrable hρ ha (ha.trans hab.le)]
  have hcongr_rl :
      RiemannLiouvilleIntegrable α (a ^ ρ) (fun u : ℝ ↦ g ((u ^ ρ⁻¹) ^ ρ)) (b ^ ρ) ↔
        RiemannLiouvilleIntegrable α (a ^ ρ) g (b ^ ρ) := by
    rw [riemannLiouvilleIntegrable_iff, riemannLiouvilleIntegrable_iff]
    refine integrableOn_congr_fun (fun u hu ↦ ?_) measurableSet_Ioo
    rw [Real.rpow_inv_rpow (ha_pow.trans hu.1.le) hρ.ne']
  rw [hcongr_rl, riemannLiouvilleIntegrable_iff,
    intervalIntegrable_unit_rpow_subst_iff hρ (fun u ↦ g (u * a ^ ρ + (1 - u) * b ^ ρ))]
  have him : (fun u : ℝ ↦ b ^ ρ - (b ^ ρ - a ^ ρ) * u) '' Ioo (0 : ℝ) 1 = Ioo (a ^ ρ) (b ^ ρ) := by
    ext s
    refine ⟨fun ⟨u, hu, hus⟩ ↦ ?_, fun hs ↦ ?_⟩
    · subst hus; exact ⟨by nlinarith [hu.2], by nlinarith [hu.1]⟩
    · refine ⟨(b ^ ρ - s) / (b ^ ρ - a ^ ρ),
        ⟨div_pos (sub_pos.mpr hs.2) hBA, (div_lt_one hBA).mpr (by linarith [hs.1])⟩, ?_⟩
      field_simp [hBA.ne']; ring
  have hderiv : ∀ u ∈ Ioo (0 : ℝ) 1,
      HasDerivWithinAt (fun v : ℝ ↦ b ^ ρ - (b ^ ρ - a ^ ρ) * v) (-(b ^ ρ - a ^ ρ))
        (Ioo (0 : ℝ) 1) u := by
    intro u _
    have hd : HasDerivAt (fun v : ℝ ↦ b ^ ρ - (b ^ ρ - a ^ ρ) * v) (0 - (b ^ ρ - a ^ ρ) * 1) u :=
      (hasDerivAt_const u (b ^ ρ)).sub ((hasDerivAt_id' u).const_mul (b ^ ρ - a ^ ρ))
    simpa using hd.hasDerivWithinAt
  have hanti : AntitoneOn (fun v : ℝ ↦ b ^ ρ - (b ^ ρ - a ^ ρ) * v) (Ioo (0 : ℝ) 1) := by
    intro x _ y _ hxy; dsimp only; linarith [mul_le_mul_of_nonneg_left hxy hBA.le]
  rw [← him, integrableOn_image_iff_integrableOn_deriv_smul_of_antitoneOn measurableSet_Ioo
    hderiv hanti]
  have hc_ne : (b ^ ρ - a ^ ρ) ^ α / Real.Gamma α ≠ 0 :=
    div_ne_zero (Real.rpow_pos_of_pos hBA α).ne' (Real.Gamma_pos_of_pos hα).ne'
  have hcongr_u :
      IntegrableOn (fun u : ℝ ↦ (- -(b ^ ρ - a ^ ρ)) •
        (((b ^ ρ - (b ^ ρ - (b ^ ρ - a ^ ρ) * u)) ^ (α - 1) / Real.Gamma α) •
          g (b ^ ρ - (b ^ ρ - a ^ ρ) * u))) (Ioo (0 : ℝ) 1) ↔
      IntegrableOn (fun u : ℝ ↦ ((b ^ ρ - a ^ ρ) ^ α / Real.Gamma α) •
        (u ^ (α - 1) * g (u * a ^ ρ + (1 - u) * b ^ ρ))) (Ioo (0 : ℝ) 1) := by
    refine integrableOn_congr_fun (fun u hu ↦ ?_) measurableSet_Ioo
    have hsub : b ^ ρ - (b ^ ρ - (b ^ ρ - a ^ ρ) * u) = (b ^ ρ - a ^ ρ) * u := by ring
    have hconv : b ^ ρ - (b ^ ρ - a ^ ρ) * u = u * a ^ ρ + (1 - u) * b ^ ρ := by ring
    have hBA_pow : (b ^ ρ - a ^ ρ) * (b ^ ρ - a ^ ρ) ^ (α - 1) = (b ^ ρ - a ^ ρ) ^ α := by
      conv_lhs => arg 1; rw [← Real.rpow_one (b ^ ρ - a ^ ρ)]
      rw [← Real.rpow_add hBA, add_sub_cancel]
    rw [neg_neg, hsub, hconv, Real.mul_rpow hBA.le hu.1.le, smul_eq_mul, smul_eq_mul,
      smul_eq_mul]
    calc (b ^ ρ - a ^ ρ) * ((b ^ ρ - a ^ ρ) ^ (α - 1) * u ^ (α - 1) / Real.Gamma α *
          g (u * a ^ ρ + (1 - u) * b ^ ρ))
        = ((b ^ ρ - a ^ ρ) * (b ^ ρ - a ^ ρ) ^ (α - 1)) / Real.Gamma α *
            (u ^ (α - 1) * g (u * a ^ ρ + (1 - u) * b ^ ρ)) := by ring
      _ = ((b ^ ρ - a ^ ρ) ^ α / Real.Gamma α) *
            (u ^ (α - 1) * g (u * a ^ ρ + (1 - u) * b ^ ρ)) := by rw [hBA_pow]
  change IntegrableOn (fun u : ℝ ↦ u ^ (α - 1) * g (u * a ^ ρ + (1 - u) * b ^ ρ))
      (Ioo (0 : ℝ) 1) ↔
      IntegrableOn (fun u : ℝ ↦ (- -(b ^ ρ - a ^ ρ)) •
        (((b ^ ρ - (b ^ ρ - (b ^ ρ - a ^ ρ) * u)) ^ (α - 1) / Real.Gamma α) •
          g (b ^ ρ - (b ^ ρ - a ^ ρ) * u))) (Ioo (0 : ℝ) 1)
  rw [hcongr_u]
  exact (integrable_fun_smul_iff hc_ne
    (fun u : ℝ ↦ u ^ (α - 1) * g (u * a ^ ρ + (1 - u) * b ^ ρ))).symm

private lemma intervalIntegrable_unit_rpow_right_iff_katugampolaRight {α ρ a b : ℝ}
    (hα : 0 < α) (hρ : 0 < ρ) (ha : 0 ≤ a) (hab : a < b) (g : ℝ → ℝ) :
    IntervalIntegrable
      (fun t : ℝ ↦ t ^ (α * ρ - 1) * g (t ^ ρ * b ^ ρ + (1 - t ^ ρ) * a ^ ρ)) volume 0 1 ↔
      KatugampolaIntegrableRight ρ α b (fun y ↦ g (y ^ ρ)) a := by
  have hAB : a ^ ρ < b ^ ρ := Real.rpow_lt_rpow ha hab hρ
  have hBA : 0 < b ^ ρ - a ^ ρ := sub_pos.mpr hAB
  have ha_pow : 0 ≤ a ^ ρ := Real.rpow_nonneg ha ρ
  rw [katugampolaIntegrableRight_iff_riemannLiouvilleIntegrableRight hρ ha (ha.trans hab.le)]
  have hcongr_rl :
      RiemannLiouvilleIntegrableRight α (b ^ ρ) (fun u : ℝ ↦ g ((u ^ ρ⁻¹) ^ ρ)) (a ^ ρ) ↔
        RiemannLiouvilleIntegrableRight α (b ^ ρ) g (a ^ ρ) := by
    rw [riemannLiouvilleIntegrableRight_iff, riemannLiouvilleIntegrableRight_iff]
    refine integrableOn_congr_fun (fun u hu ↦ ?_) measurableSet_Ioo
    rw [Real.rpow_inv_rpow (ha_pow.trans hu.1.le) hρ.ne']
  rw [hcongr_rl, riemannLiouvilleIntegrableRight_iff,
    intervalIntegrable_unit_rpow_subst_iff hρ (fun u ↦ g (u * b ^ ρ + (1 - u) * a ^ ρ))]
  have him : (fun u : ℝ ↦ a ^ ρ + (b ^ ρ - a ^ ρ) * u) '' Ioo (0 : ℝ) 1 = Ioo (a ^ ρ) (b ^ ρ) := by
    ext s
    refine ⟨fun ⟨u, hu, hus⟩ ↦ ?_, fun hs ↦ ?_⟩
    · subst hus; exact ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
    · refine ⟨(s - a ^ ρ) / (b ^ ρ - a ^ ρ),
        ⟨div_pos (sub_pos.mpr hs.1) hBA, (div_lt_one hBA).mpr (by linarith [hs.2])⟩, ?_⟩
      field_simp [hBA.ne']; ring
  have hderiv : ∀ u ∈ Ioo (0 : ℝ) 1,
      HasDerivWithinAt (fun v : ℝ ↦ a ^ ρ + (b ^ ρ - a ^ ρ) * v) (b ^ ρ - a ^ ρ)
        (Ioo (0 : ℝ) 1) u := by
    intro u _
    have hd : HasDerivAt (fun v : ℝ ↦ a ^ ρ + (b ^ ρ - a ^ ρ) * v) (0 + (b ^ ρ - a ^ ρ) * 1) u :=
      (hasDerivAt_const u (a ^ ρ)).add ((hasDerivAt_id' u).const_mul (b ^ ρ - a ^ ρ))
    simpa using hd.hasDerivWithinAt
  have hmono : MonotoneOn (fun v : ℝ ↦ a ^ ρ + (b ^ ρ - a ^ ρ) * v) (Ioo (0 : ℝ) 1) := by
    intro x _ y _ hxy; dsimp only; linarith [mul_le_mul_of_nonneg_left hxy hBA.le]
  rw [← him, integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn measurableSet_Ioo
    hderiv hmono]
  have hc_ne : (b ^ ρ - a ^ ρ) ^ α / Real.Gamma α ≠ 0 :=
    div_ne_zero (Real.rpow_pos_of_pos hBA α).ne' (Real.Gamma_pos_of_pos hα).ne'
  have hcongr_u :
      IntegrableOn (fun u : ℝ ↦ (b ^ ρ - a ^ ρ) •
        (((a ^ ρ + (b ^ ρ - a ^ ρ) * u - a ^ ρ) ^ (α - 1) / Real.Gamma α) •
          g (a ^ ρ + (b ^ ρ - a ^ ρ) * u))) (Ioo (0 : ℝ) 1) ↔
      IntegrableOn (fun u : ℝ ↦ ((b ^ ρ - a ^ ρ) ^ α / Real.Gamma α) •
        (u ^ (α - 1) * g (u * b ^ ρ + (1 - u) * a ^ ρ))) (Ioo (0 : ℝ) 1) := by
    refine integrableOn_congr_fun (fun u hu ↦ ?_) measurableSet_Ioo
    have hsub : a ^ ρ + (b ^ ρ - a ^ ρ) * u - a ^ ρ = (b ^ ρ - a ^ ρ) * u := by ring
    have hconv : a ^ ρ + (b ^ ρ - a ^ ρ) * u = u * b ^ ρ + (1 - u) * a ^ ρ := by ring
    have hBA_pow : (b ^ ρ - a ^ ρ) * (b ^ ρ - a ^ ρ) ^ (α - 1) = (b ^ ρ - a ^ ρ) ^ α := by
      conv_lhs => arg 1; rw [← Real.rpow_one (b ^ ρ - a ^ ρ)]
      rw [← Real.rpow_add hBA, add_sub_cancel]
    rw [hsub, hconv, Real.mul_rpow hBA.le hu.1.le, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    calc (b ^ ρ - a ^ ρ) * ((b ^ ρ - a ^ ρ) ^ (α - 1) * u ^ (α - 1) / Real.Gamma α *
          g (u * b ^ ρ + (1 - u) * a ^ ρ))
        = ((b ^ ρ - a ^ ρ) * (b ^ ρ - a ^ ρ) ^ (α - 1)) / Real.Gamma α *
            (u ^ (α - 1) * g (u * b ^ ρ + (1 - u) * a ^ ρ)) := by ring
      _ = ((b ^ ρ - a ^ ρ) ^ α / Real.Gamma α) *
            (u ^ (α - 1) * g (u * b ^ ρ + (1 - u) * a ^ ρ)) := by rw [hBA_pow]
  change IntegrableOn (fun u : ℝ ↦ u ^ (α - 1) * g (u * b ^ ρ + (1 - u) * a ^ ρ))
      (Ioo (0 : ℝ) 1) ↔
      IntegrableOn (fun u : ℝ ↦ (b ^ ρ - a ^ ρ) •
        (((a ^ ρ + (b ^ ρ - a ^ ρ) * u - a ^ ρ) ^ (α - 1) / Real.Gamma α) •
          g (a ^ ρ + (b ^ ρ - a ^ ρ) * u))) (Ioo (0 : ℝ) 1)
  rw [hcongr_u]
  exact (integrable_fun_smul_iff hc_ne
    (fun u : ℝ ↦ u ^ (α - 1) * g (u * b ^ ρ + (1 - u) * a ^ ρ))).symm

private lemma intervalIntegrable_rpow_h_iff_riemannLiouvilleRight {α ρ : ℝ}
    (hα : 0 < α) (hρ : 0 < ρ) (h : ℝ → ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ t ^ (α * ρ - 1) * h (t ^ ρ)) volume 0 1 ↔
      RiemannLiouvilleIntegrableRight α 1 h 0 := by
  rw [intervalIntegrable_unit_rpow_subst_iff hρ h, riemannLiouvilleIntegrableRight_iff]
  have hG : (Real.Gamma α)⁻¹ ≠ 0 := inv_ne_zero (Real.Gamma_pos_of_pos hα).ne'
  have hcongr : IntegrableOn (fun u : ℝ ↦ ((u - 0) ^ (α - 1) / Real.Gamma α) • h u) (Ioo 0 1) ↔
      IntegrableOn (fun u : ℝ ↦ (Real.Gamma α)⁻¹ • (u ^ (α - 1) * h u)) (Ioo 0 1) := by
    refine integrableOn_congr_fun (fun u _ ↦ ?_) measurableSet_Ioo
    rw [sub_zero, smul_eq_mul, smul_eq_mul, div_eq_mul_inv]
    ring
  rw [hcongr]
  change Integrable (fun u : ℝ ↦ u ^ (α - 1) * h u) (volume.restrict (Ioo 0 1)) ↔
    Integrable (fun u : ℝ ↦ (Real.Gamma α)⁻¹ • (u ^ (α - 1) * h u)) (volume.restrict (Ioo 0 1))
  exact (integrable_fun_smul_iff hG (fun u : ℝ ↦ u ^ (α - 1) * h u)).symm

private lemma intervalIntegrable_rpow_one_sub_h_iff_katugampola {α ρ : ℝ}
    (hα : 0 < α) (hρ : 0 < ρ) (h : ℝ → ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ t ^ (α * ρ - 1) * h (1 - t ^ ρ)) volume 0 1 ↔
      KatugampolaIntegrable ρ α 0 (fun u ↦ h (u ^ ρ)) 1 := by
  have h01 := intervalIntegrable_unit_rpow_left_iff_katugampola hα hρ le_rfl zero_lt_one h
  rw [Real.zero_rpow hρ.ne', Real.one_rpow] at h01
  have harg : (fun t : ℝ ↦ t ^ (α * ρ - 1) * h (t ^ ρ * 0 + (1 - t ^ ρ) * 1)) =
      fun t : ℝ ↦ t ^ (α * ρ - 1) * h (1 - t ^ ρ) := by
    ext t
    ring_nf
  rwa [harg] at h01

private lemma holder_rpow_h_intervalIntegrables {α ρ q : ℝ} (hα : 0 < α) (hρ : 0 < ρ)
    (hq : 1 < q) (hαq : 1 < α * q) {h : ℝ → ℝ}
    (hh_lp : MemLp h (ENNReal.ofReal q) (volume.restrict (Icc 0 1))) :
    IntervalIntegrable (fun t : ℝ ↦ t ^ (α * ρ - 1) * h (t ^ ρ)) volume 0 1 ∧
    IntervalIntegrable (fun t : ℝ ↦ t ^ (α * ρ - 1) * h (1 - t ^ ρ)) volume 0 1 := by
  set p : ℝ := q / (q - 1)
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hp1 : 1 < p := (one_lt_div hq1).mpr (by linarith)
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hβ : -1 < (α - 1) * p := by
    have hnum : 0 < (α * q - 1) / (q - 1) := div_pos (sub_pos.mpr hαq) hq1
    have heq : (α - 1) * p + 1 = (α * q - 1) / (q - 1) := by
      dsimp only [p]; field_simp [hq1.ne']; ring
    linarith
  have hp_mem :
      MemLp (fun u : ℝ ↦ u ^ (α - 1)) (ENNReal.ofReal p) (volume.restrict (Ioo 0 1)) := by
    have hp_aes : AEStronglyMeasurable (fun u : ℝ ↦ u ^ (α - 1)) (volume.restrict (Ioo 0 1)) :=
      ((continuousOn_id : ContinuousOn (fun u : ℝ ↦ u) (Ioo 0 1)).rpow_const
        fun _ hu ↦ Or.inl hu.1.ne').aestronglyMeasurable measurableSet_Ioo
    have hint_p : IntegrableOn (fun u : ℝ ↦ ‖u ^ (α - 1)‖ ^ p) (Ioo (0 : ℝ) 1) := by
      have hcongr : IntegrableOn (fun u : ℝ ↦ u ^ ((α - 1) * p)) (Ioo (0 : ℝ) 1) := by
        change Integrable (fun u : ℝ ↦ u ^ ((α - 1) * p)) (volume.restrict (Ioo 0 1))
        rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
        exact (intervalIntegral.intervalIntegrable_rpow' hβ).1
      refine hcongr.congr_fun (fun u hu ↦ ?_) measurableSet_Ioo
      rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hu.1 (α - 1)), ← Real.rpow_mul hu.1.le]
    rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
      (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top hp_aes]
    have hlin := hint_p.hasFiniteIntegral
    rw [hasFiniteIntegral_iff_eNorm] at hlin
    convert hlin using 1
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (Real.rpow_pos_of_pos hu.1 (α - 1)),
      ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hu.1 (α - 1)),
      ENNReal.toReal_ofReal hp0.le, Real.eNorm_eq_ofReal_abs, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos hu.1 (α - 1)),
      abs_of_pos (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hu.1 (α - 1)) p)]
  have hq_mem : MemLp h (ENNReal.ofReal q) (volume.restrict (Ioo 0 1)) :=
    hh_lp.mono_measure (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
  have hconj : (ENNReal.ofReal p).HolderConjugate (ENNReal.ofReal q) := by
    rw [ENNReal.holderConjugate_iff, ← ENNReal.ofReal_inv_of_pos hp0,
      ← ENNReal.ofReal_inv_of_pos hq0, ← ENNReal.ofReal_add (inv_pos.mpr hp0).le
        (inv_pos.mpr hq0).le]
    have hsum : p⁻¹ + q⁻¹ = 1 := by
      dsimp only [p]; field_simp [hq.ne', hq1.ne']; ring
    rw [hsum, ENNReal.ofReal_one]
  have hint_left : IntegrableOn (fun u : ℝ ↦ u ^ (α - 1) * h u) (Ioo (0 : ℝ) 1) := by
    change Integrable (fun u : ℝ ↦ u ^ (α - 1) * h u) (volume.restrict (Ioo 0 1))
    exact hp_mem.integrable_mul hq_mem
  have hint_right : IntegrableOn (fun u : ℝ ↦ (1 - u) ^ (α - 1) * h u) (Ioo (0 : ℝ) 1) := by
    have hmp : MeasurePreserving (fun u : ℝ ↦ 1 - u)
        (volume.restrict (Ioo (0 : ℝ) 1)) (volume.restrict (Ioo (0 : ℝ) 1)) := by
      have hsub : MeasurePreserving (fun u : ℝ ↦ 1 - u) volume volume :=
        Measure.measurePreserving_sub_left volume 1
      refine ⟨hsub.measurable, ?_⟩
      ext s hs
      rw [Measure.map_apply hsub.measurable hs, Measure.restrict_apply hs,
        Measure.restrict_apply (hsub.measurable hs)]
      have hpre : ((fun u : ℝ ↦ 1 - u) ⁻¹' s) ∩ Ioo (0 : ℝ) 1 =
          (fun u : ℝ ↦ 1 - u) ⁻¹' (s ∩ Ioo (0 : ℝ) 1) := by
        ext u
        simp only [mem_inter_iff, mem_preimage, mem_Ioo]
        constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨h1, ⟨by linarith [h2.2], by linarith [h2.1]⟩⟩
      rw [hpre, ← Measure.map_apply hsub.measurable (hs.inter measurableSet_Ioo),
        hsub.map_eq]
    have hp_sub_mem : MemLp (fun u : ℝ ↦ (1 - u) ^ (α - 1)) (ENNReal.ofReal p)
        (volume.restrict (Ioo (0 : ℝ) 1)) :=
      hp_mem.comp_measurePreserving hmp
    change Integrable (fun u : ℝ ↦ (1 - u) ^ (α - 1) * h u) (volume.restrict (Ioo 0 1))
    exact hp_sub_mem.integrable_mul hq_mem
  have h1 : IntervalIntegrable (fun t : ℝ ↦ t ^ (α * ρ - 1) * h (t ^ ρ)) volume 0 1 :=
    (intervalIntegrable_unit_rpow_subst_iff hρ h).mpr hint_left
  have h2_kat : KatugampolaIntegrable ρ α 0 (fun u ↦ h (u ^ ρ)) 1 := by
    rw [katugampolaIntegrable_iff_riemannLiouvilleIntegrable hρ le_rfl zero_le_one]
    have hcongr_rl :
        RiemannLiouvilleIntegrable α ((0 : ℝ) ^ ρ) (fun u : ℝ ↦ h ((u ^ ρ⁻¹) ^ ρ))
            ((1 : ℝ) ^ ρ) ↔
          RiemannLiouvilleIntegrable α 0 h 1 := by
      rw [Real.zero_rpow hρ.ne', Real.one_rpow, riemannLiouvilleIntegrable_iff,
        riemannLiouvilleIntegrable_iff]
      refine integrableOn_congr_fun (fun u hu ↦ ?_) measurableSet_Ioo
      rw [Real.rpow_inv_rpow hu.1.le hρ.ne']
    rw [hcongr_rl, riemannLiouvilleIntegrable_iff]
    have hG : (Real.Gamma α)⁻¹ ≠ 0 := inv_ne_zero (Real.Gamma_pos_of_pos hα).ne'
    have hcongr : IntegrableOn (fun u : ℝ ↦ ((1 - u) ^ (α - 1) / Real.Gamma α) • h u) (Ioo 0 1) ↔
        IntegrableOn (fun u : ℝ ↦ (Real.Gamma α)⁻¹ • ((1 - u) ^ (α - 1) * h u)) (Ioo 0 1) := by
      refine integrableOn_congr_fun (fun u _ ↦ ?_) measurableSet_Ioo
      rw [smul_eq_mul, smul_eq_mul, div_eq_mul_inv]
      ring
    rw [hcongr]
    change Integrable (fun u : ℝ ↦ (Real.Gamma α)⁻¹ • ((1 - u) ^ (α - 1) * h u))
      (volume.restrict (Ioo 0 1))
    exact (integrable_fun_smul_iff hG (fun u : ℝ ↦ (1 - u) ^ (α - 1) * h u)).mpr hint_right
  exact ⟨h1, (intervalIntegrable_rpow_one_sub_h_iff_katugampola hα hρ h).mpr h2_kat⟩

/-- **Katugampola fractional Hermite--Hadamard $L^q$-estimate**: along a constant-speed minimizing
geodesic segment $\gamma$ in a geodesically convex set $K \subseteq M$, for $\alpha, \rho > 0$,
$q > 1$ with $1 < \alpha q$, $0 \le a < b \le 1$, nonnegative geodesically $h$-convex $f$, and
nonnegative $h \in L^q([0, 1])$, bounds $f(\gamma|_{[a^\rho, b^\rho]}(1/2))$ from above by the
normalized sum of Katugampola integrals and in turn by the Hölder--Katugampola upper bound with
$u \mapsto h(u^\rho)$. -/
theorem katugampola_hermiteHadamard_Lp {M : Type*} [PseudoMetricSpace M]
    {K : Set M} {f : M → ℝ} {h : ℝ → ℝ} {γ : ℝ → M} {x₀ x₁ : M} {α ρ q a b : ℝ}
    (hK : IsGeodesicallyConvex K) (hf : GeodesicallyHConvexOn K h f)
    (hγ : TauCeti.IsGeodesicSegment γ x₀ x₁) (hx₀ : x₀ ∈ K) (hx₁ : x₁ ∈ K)
    (hα : 0 < α) (hρ : 0 < ρ) (hq : 1 < q) (hαq : 1 < α * q)
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hf_nonneg : ∀ x ∈ K, 0 ≤ f x) (hh_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ h t)
    (hh_lp : MemLp h (ENNReal.ofReal q) (volume.restrict (Icc 0 1)))
    (hint₁ : KatugampolaIntegrable ρ α a (fun x ↦ f (γ (x ^ ρ))) b)
    (hint₂ : KatugampolaIntegrableRight ρ α b (fun y ↦ f (γ (y ^ ρ))) a) :
    f (restrictedSegment γ a b ρ (1 / 2)) ≤
      (ρ ^ α * Real.Gamma (α + 1) / (b ^ ρ - a ^ ρ) ^ α) * h (1 / 2) *
        (katugampolaIntegral ρ α a (fun x ↦ f (γ (x ^ ρ))) b +
          katugampolaIntegralRight ρ α b (fun y ↦ f (γ (y ^ ρ))) a) ∧
    (ρ ^ α * Real.Gamma (α + 1) / (b ^ ρ - a ^ ρ) ^ α) * h (1 / 2) *
        (katugampolaIntegral ρ α a (fun x ↦ f (γ (x ^ ρ))) b +
          katugampolaIntegralRight ρ α b (fun y ↦ f (γ (y ^ ρ))) a) ≤
      h (1 / 2) * (f (γ (a ^ ρ)) + f (γ (b ^ ρ))) *
        (α * ((q - 1) / (α * q - 1)) ^ ((q - 1) / q) *
            (eLpNorm h (ENNReal.ofReal q) (volume.restrict (Icc 0 1))).toReal +
          ρ ^ α * Real.Gamma (α + 1) * katugampolaIntegral ρ α 0 (fun u ↦ h (u ^ ρ)) 1) := by
  have hint₁' : IntervalIntegrable
      (fun t : ℝ ↦ t ^ (α * ρ - 1) * f (γ (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ))) volume 0 1 :=
    (intervalIntegrable_unit_rpow_left_iff_katugampola hα hρ ha hab (fun r ↦ f (γ r))).mpr hint₁
  have hint₂' : IntervalIntegrable
      (fun t : ℝ ↦ t ^ (α * ρ - 1) * f (γ (t ^ ρ * b ^ ρ + (1 - t ^ ρ) * a ^ ρ))) volume 0 1 :=
    (intervalIntegrable_unit_rpow_right_iff_katugampolaRight hα hρ ha hab (fun r ↦ f (γ r))).mpr
      hint₂
  obtain ⟨hh_int₁, hh_int₂⟩ := holder_rpow_h_intervalIntegrables hα hρ hq hαq hh_lp
  refine ⟨katugampola_hermiteHadamard_lower hK hf hγ hx₀ hx₁ hα hρ ha hab hb hint₁' hint₂', ?_⟩
  have hγ_a : γ (a ^ ρ) ∈ K := isGeodesicallyConvex_iff.1 hK hγ hx₀ hx₁ (a ^ ρ)
    (rpow_mem_Icc_of_mem_Icc ha (hab.le.trans hb) hρ)
  have hγ_b : γ (b ^ ρ) ∈ K := isGeodesicallyConvex_iff.1 hK hγ hx₀ hx₁ (b ^ ρ)
    (rpow_mem_Icc_of_mem_Icc (ha.trans hab.le) hb hρ)
  have hh_half : 0 ≤ h (1 / 2) := hh_nonneg (1 / 2) ⟨by norm_num, by norm_num⟩
  have hfn : ∀ t : ℝ, t ^ (α * ρ - 1) * (h (t ^ ρ) + h (1 - t ^ ρ)) =
      t ^ (α * ρ - 1) * h (t ^ ρ) + t ^ (α * ρ - 1) * h (1 - t ^ ρ) := fun t ↦ by ring
  have hh_sum_int : IntervalIntegrable
      (fun t : ℝ ↦ t ^ (α * ρ - 1) * (h (t ^ ρ) + h (1 - t ^ ρ))) volume 0 1 :=
    (hh_int₁.add hh_int₂).congr (fun t _ ↦ (hfn t).symm)
  have hcnw := katugampola_hermiteHadamard_intermediate hK hf hγ hx₀ hx₁ hα hρ ha hab hb
    hh_half hint₁' hint₂' hh_sum_int
  have hsp : (∫ t in (0 : ℝ)..1, t ^ (α * ρ - 1) * (h (t ^ ρ) + h (1 - t ^ ρ))) =
      (∫ t in (0 : ℝ)..1, t ^ (α * ρ - 1) * h (t ^ ρ)) +
        ∫ t in (0 : ℝ)..1, t ^ (α * ρ - 1) * h (1 - t ^ ρ) := by
    rw [intervalIntegral.integral_congr (fun t _ ↦ hfn t),
      intervalIntegral.integral_add hh_int₁ hh_int₂]
  rw [hsp] at hcnw
  have hhol := unit_rpow_integral_holder_bound hα hρ hq hαq
    (fun u hu ↦ hh_nonneg u (Ioo_subset_Icc_self hu)) hh_lp
  have hjhk := unit_rpow_integral_one_sub_eq_katugampola hα hρ h
  have hf_ab : 0 ≤ f (γ (a ^ ρ)) + f (γ (b ^ ρ)) :=
    add_nonneg (hf_nonneg _ hγ_a) (hf_nonneg _ hγ_b)
  have hscale : h (1 / 2) * α * ρ * (f (γ (a ^ ρ)) + f (γ (b ^ ρ))) *
        ((∫ t in (0 : ℝ)..1, t ^ (α * ρ - 1) * h (t ^ ρ)) +
          ∫ t in (0 : ℝ)..1, t ^ (α * ρ - 1) * h (1 - t ^ ρ)) ≤
      h (1 / 2) * α * ρ * (f (γ (a ^ ρ)) + f (γ (b ^ ρ))) *
        (ρ⁻¹ * ((q - 1) / (α * q - 1)) ^ ((q - 1) / q) *
            (eLpNorm h (ENNReal.ofReal q) (volume.restrict (Icc 0 1))).toReal +
          (Real.Gamma α / ρ ^ (1 - α)) * katugampolaIntegral ρ α 0 (fun u ↦ h (u ^ ρ)) 1) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith
  have halg : h (1 / 2) * α * ρ * (f (γ (a ^ ρ)) + f (γ (b ^ ρ))) *
        (ρ⁻¹ * ((q - 1) / (α * q - 1)) ^ ((q - 1) / q) *
            (eLpNorm h (ENNReal.ofReal q) (volume.restrict (Icc 0 1))).toReal +
          (Real.Gamma α / ρ ^ (1 - α)) * katugampolaIntegral ρ α 0 (fun u ↦ h (u ^ ρ)) 1) =
      h (1 / 2) * (f (γ (a ^ ρ)) + f (γ (b ^ ρ))) *
        (α * ((q - 1) / (α * q - 1)) ^ ((q - 1) / q) *
            (eLpNorm h (ENNReal.ofReal q) (volume.restrict (Icc 0 1))).toReal +
          ρ ^ α * Real.Gamma (α + 1) * katugampolaIntegral ρ α 0 (fun u ↦ h (u ^ ρ)) 1) := by
    have hρ_id : ρ * ρ⁻¹ = 1 := mul_inv_cancel₀ hρ.ne'
    rw [Real.Gamma_add_one hα.ne']
    calc h (1 / 2) * α * ρ * (f (γ (a ^ ρ)) + f (γ (b ^ ρ))) *
          (ρ⁻¹ * ((q - 1) / (α * q - 1)) ^ ((q - 1) / q) *
              (eLpNorm h (ENNReal.ofReal q) (volume.restrict (Icc 0 1))).toReal +
            (Real.Gamma α / ρ ^ (1 - α)) * katugampolaIntegral ρ α 0 (fun u ↦ h (u ^ ρ)) 1)
        = h (1 / 2) * (f (γ (a ^ ρ)) + f (γ (b ^ ρ))) *
            (α * (ρ * ρ⁻¹) * ((q - 1) / (α * q - 1)) ^ ((q - 1) / q) *
                (eLpNorm h (ENNReal.ofReal q) (volume.restrict (Icc 0 1))).toReal +
              (ρ * (ρ ^ (1 - α))⁻¹) * (α * Real.Gamma α) *
                katugampolaIntegral ρ α 0 (fun u ↦ h (u ^ ρ)) 1) := by ring
      _ = h (1 / 2) * (f (γ (a ^ ρ)) + f (γ (b ^ ρ))) *
            (α * ((q - 1) / (α * q - 1)) ^ ((q - 1) / q) *
                (eLpNorm h (ENNReal.ofReal q) (volume.restrict (Icc 0 1))).toReal +
              ρ ^ α * (α * Real.Gamma α) *
                katugampolaIntegral ρ α 0 (fun u ↦ h (u ^ ρ)) 1) := by
          rw [hρ_id, mul_one, rpow_inv_one_sub_eq hρ]
  exact hcnw.trans (hscale.trans_eq halg)

/-- Continuous-function specialization of `katugampola_hermiteHadamard_Lp`: when $f \circ \gamma$
and $h$ are continuous on $[0, 1]$, all $L^q([0, 1])$ and Katugampola integrability hypotheses hold
automatically. -/
theorem katugampola_hermiteHadamard_Lp_of_continuousOn {M : Type*} [PseudoMetricSpace M]
    {K : Set M} {f : M → ℝ} {h : ℝ → ℝ} {γ : ℝ → M} {x₀ x₁ : M} {α ρ q a b : ℝ}
    (hK : IsGeodesicallyConvex K) (hf : GeodesicallyHConvexOn K h f)
    (hγ : TauCeti.IsGeodesicSegment γ x₀ x₁) (hx₀ : x₀ ∈ K) (hx₁ : x₁ ∈ K)
    (hα : 0 < α) (hρ : 0 < ρ) (hq : 1 < q) (hαq : 1 < α * q)
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hf_nonneg : ∀ x ∈ K, 0 ≤ f x) (hh_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ h t)
    (hfg_cont : ContinuousOn (fun r : ℝ ↦ f (γ r)) (Icc 0 1))
    (hh_cont : ContinuousOn h (Icc 0 1)) :
    f (restrictedSegment γ a b ρ (1 / 2)) ≤
      (ρ ^ α * Real.Gamma (α + 1) / (b ^ ρ - a ^ ρ) ^ α) * h (1 / 2) *
        (katugampolaIntegral ρ α a (fun x ↦ f (γ (x ^ ρ))) b +
          katugampolaIntegralRight ρ α b (fun y ↦ f (γ (y ^ ρ))) a) ∧
    (ρ ^ α * Real.Gamma (α + 1) / (b ^ ρ - a ^ ρ) ^ α) * h (1 / 2) *
        (katugampolaIntegral ρ α a (fun x ↦ f (γ (x ^ ρ))) b +
          katugampolaIntegralRight ρ α b (fun y ↦ f (γ (y ^ ρ))) a) ≤
      h (1 / 2) * (f (γ (a ^ ρ)) + f (γ (b ^ ρ))) *
        (α * ((q - 1) / (α * q - 1)) ^ ((q - 1) / q) *
            (eLpNorm h (ENNReal.ofReal q) (volume.restrict (Icc 0 1))).toReal +
          ρ ^ α * Real.Gamma (α + 1) * katugampolaIntegral ρ α 0 (fun u ↦ h (u ^ ρ)) 1) := by
  obtain ⟨hint₁', hint₂', _, _⟩ :=
    rpow_segment_intervalIntegrables hα hρ ha hab.le hb hfg_cont hh_cont
  have hint₁ : KatugampolaIntegrable ρ α a (fun x ↦ f (γ (x ^ ρ))) b :=
    (intervalIntegrable_unit_rpow_left_iff_katugampola hα hρ ha hab (fun r ↦ f (γ r))).mp hint₁'
  have hint₂ : KatugampolaIntegrableRight ρ α b (fun y ↦ f (γ (y ^ ρ))) a :=
    (intervalIntegrable_unit_rpow_right_iff_katugampolaRight hα hρ ha hab (fun r ↦ f (γ r))).mp
      hint₂'
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hh_cont
  have hh_lp : MemLp h (ENNReal.ofReal q) (volume.restrict (Icc 0 1)) :=
    MemLp.of_bound (hh_cont.aestronglyMeasurable measurableSet_Icc) C
      (ae_restrict_of_forall_mem measurableSet_Icc hC)
  exact katugampola_hermiteHadamard_Lp hK hf hγ hx₀ hx₁ hα hρ hq hαq ha hab hb
    hf_nonneg hh_nonneg hh_lp hint₁ hint₂

/-- Specialization of `katugampola_hermiteHadamard_Lp` at $\rho = 1$, where Katugampola
fractional integrals reduce to Riemann--Liouville fractional integrals. -/
theorem katugampola_hermiteHadamard_Lp_rho_one {M : Type*} [PseudoMetricSpace M]
    {K : Set M} {f : M → ℝ} {h : ℝ → ℝ} {γ : ℝ → M} {x₀ x₁ : M} {α q a b : ℝ}
    (hK : IsGeodesicallyConvex K) (hf : GeodesicallyHConvexOn K h f)
    (hγ : TauCeti.IsGeodesicSegment γ x₀ x₁) (hx₀ : x₀ ∈ K) (hx₁ : x₁ ∈ K)
    (hα : 0 < α) (hq : 1 < q) (hαq : 1 < α * q)
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hf_nonneg : ∀ x ∈ K, 0 ≤ f x) (hh_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ h t)
    (hh_lp : MemLp h (ENNReal.ofReal q) (volume.restrict (Icc 0 1)))
    (hint₁ : RiemannLiouvilleIntegrable α a (fun x ↦ f (γ x)) b)
    (hint₂ : RiemannLiouvilleIntegrableRight α b (fun y ↦ f (γ y)) a) :
    f (γ ((a + b) / 2)) ≤
      (Real.Gamma (α + 1) / (b - a) ^ α) * h (1 / 2) *
        (riemannLiouvilleIntegral α a (fun x ↦ f (γ x)) b +
          riemannLiouvilleIntegralRight α b (fun y ↦ f (γ y)) a) ∧
    (Real.Gamma (α + 1) / (b - a) ^ α) * h (1 / 2) *
        (riemannLiouvilleIntegral α a (fun x ↦ f (γ x)) b +
          riemannLiouvilleIntegralRight α b (fun y ↦ f (γ y)) a) ≤
      h (1 / 2) * (f (γ a) + f (γ b)) *
        (α * ((q - 1) / (α * q - 1)) ^ ((q - 1) / q) *
            (eLpNorm h (ENNReal.ofReal q) (volume.restrict (Icc 0 1))).toReal +
          Real.Gamma (α + 1) * riemannLiouvilleIntegral α 0 h 1) := by
  have hint₁' : KatugampolaIntegrable 1 α a (fun x ↦ f (γ (x ^ (1 : ℝ)))) b := by
    rw [katugampolaIntegrable_one_iff]
    simpa only [Real.rpow_one] using hint₁
  have hint₂' : KatugampolaIntegrableRight 1 α b (fun y ↦ f (γ (y ^ (1 : ℝ)))) a := by
    rw [katugampolaIntegrableRight_one_iff]
    simpa only [Real.rpow_one] using hint₂
  have hmain := katugampola_hermiteHadamard_Lp hK hf hγ hx₀ hx₁ hα zero_lt_one hq hαq ha hab hb
    hf_nonneg hh_nonneg hh_lp hint₁' hint₂'
  simpa only [restrictedSegment_apply_half, Real.rpow_one, Real.one_rpow, one_mul,
    katugampolaIntegral_one_eq_riemannLiouvilleIntegral,
    katugampolaIntegralRight_one_eq_riemannLiouvilleIntegralRight] using hmain

/-- Right-sided Riemann--Liouville representation at $x = 0$ on $[0, 1]$: for $\alpha > 0$ and
$\rho > 0$,
$\Gamma(\alpha) J_{1^-}^\alpha h(0) = \int_0^1 u^{\alpha - 1} h(u)\,du =
\rho \int_0^1 t^{\alpha\rho - 1} h(t^\rho)\,dt$. -/
theorem riemannLiouvilleIntegralRight_zero_one_eq_unit_rpow {α ρ : ℝ}
    (hα : 0 < α) (hρ : 0 < ρ) (h : ℝ → ℝ) :
    Real.Gamma α * riemannLiouvilleIntegralRight α 1 h 0 =
      ∫ u in (0 : ℝ)..1, u ^ (α - 1) * h u ∧
    (∫ u in (0 : ℝ)..1, u ^ (α - 1) * h u) =
      ρ * ∫ t in (0 : ℝ)..1, t ^ (α * ρ - 1) * h (t ^ ρ) := by
  have hrl : Real.Gamma α * riemannLiouvilleIntegralRight α 1 h 0 =
      ∫ u in (0 : ℝ)..1, u ^ (α - 1) * h u := by
    rw [riemannLiouvilleIntegralRight_def, intervalIntegral_zero_one_eq_Ioo,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
    have hG : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
    rw [sub_zero, smul_eq_mul]
    field_simp [hG]
  refine ⟨hrl, ?_⟩
  rw [unit_rpow_integral_mul_eq hρ h, ← mul_assoc, mul_inv_cancel₀ hρ.ne', one_mul]

/-- **Refined Katugampola fractional Hermite--Hadamard estimate**: without an $L^q([0, 1])$
hypothesis on $h$, expresses the upper bound in terms of $J_{1^-}^\alpha h(0)$ and
$\rho^\alpha \, {}^\rho I_{0^+}^\alpha (u \mapsto h(u^\rho))(1)$. -/
theorem katugampola_hermiteHadamard_refined {M : Type*} [PseudoMetricSpace M]
    {K : Set M} {f : M → ℝ} {h : ℝ → ℝ} {γ : ℝ → M} {x₀ x₁ : M} {α ρ a b : ℝ}
    (hK : IsGeodesicallyConvex K) (hf : GeodesicallyHConvexOn K h f)
    (hγ : TauCeti.IsGeodesicSegment γ x₀ x₁) (hx₀ : x₀ ∈ K) (hx₁ : x₁ ∈ K)
    (hα : 0 < α) (hρ : 0 < ρ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hh_half : 0 ≤ h (1 / 2))
    (hint₁ : KatugampolaIntegrable ρ α a (fun x ↦ f (γ (x ^ ρ))) b)
    (hint₂ : KatugampolaIntegrableRight ρ α b (fun y ↦ f (γ (y ^ ρ))) a)
    (hh_int₁ : RiemannLiouvilleIntegrableRight α 1 h 0)
    (hh_int₂ : KatugampolaIntegrable ρ α 0 (fun u ↦ h (u ^ ρ)) 1) :
    f (restrictedSegment γ a b ρ (1 / 2)) ≤
      (ρ ^ α * Real.Gamma (α + 1) / (b ^ ρ - a ^ ρ) ^ α) * h (1 / 2) *
        (katugampolaIntegral ρ α a (fun x ↦ f (γ (x ^ ρ))) b +
          katugampolaIntegralRight ρ α b (fun y ↦ f (γ (y ^ ρ))) a) ∧
    (ρ ^ α * Real.Gamma (α + 1) / (b ^ ρ - a ^ ρ) ^ α) * h (1 / 2) *
        (katugampolaIntegral ρ α a (fun x ↦ f (γ (x ^ ρ))) b +
          katugampolaIntegralRight ρ α b (fun y ↦ f (γ (y ^ ρ))) a) ≤
      h (1 / 2) * (f (γ (a ^ ρ)) + f (γ (b ^ ρ))) * Real.Gamma (α + 1) *
        (riemannLiouvilleIntegralRight α 1 h 0 +
          ρ ^ α * katugampolaIntegral ρ α 0 (fun u ↦ h (u ^ ρ)) 1) := by
  have hint₁' : IntervalIntegrable
      (fun t : ℝ ↦ t ^ (α * ρ - 1) * f (γ (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ))) volume 0 1 :=
    (intervalIntegrable_unit_rpow_left_iff_katugampola hα hρ ha hab (fun r ↦ f (γ r))).mpr hint₁
  have hint₂' : IntervalIntegrable
      (fun t : ℝ ↦ t ^ (α * ρ - 1) * f (γ (t ^ ρ * b ^ ρ + (1 - t ^ ρ) * a ^ ρ))) volume 0 1 :=
    (intervalIntegrable_unit_rpow_right_iff_katugampolaRight hα hρ ha hab (fun r ↦ f (γ r))).mpr
      hint₂
  have hh_int₁' : IntervalIntegrable (fun t : ℝ ↦ t ^ (α * ρ - 1) * h (t ^ ρ)) volume 0 1 :=
    (intervalIntegrable_rpow_h_iff_riemannLiouvilleRight hα hρ h).mpr hh_int₁
  have hh_int₂' : IntervalIntegrable (fun t : ℝ ↦ t ^ (α * ρ - 1) * h (1 - t ^ ρ)) volume 0 1 :=
    (intervalIntegrable_rpow_one_sub_h_iff_katugampola hα hρ h).mpr hh_int₂
  refine ⟨katugampola_hermiteHadamard_lower hK hf hγ hx₀ hx₁ hα hρ ha hab hb hint₁' hint₂', ?_⟩
  have hfn : ∀ t : ℝ, t ^ (α * ρ - 1) * (h (t ^ ρ) + h (1 - t ^ ρ)) =
      t ^ (α * ρ - 1) * h (t ^ ρ) + t ^ (α * ρ - 1) * h (1 - t ^ ρ) := fun t ↦ by ring
  have hh_sum_int : IntervalIntegrable
      (fun t : ℝ ↦ t ^ (α * ρ - 1) * (h (t ^ ρ) + h (1 - t ^ ρ))) volume 0 1 :=
    (hh_int₁'.add hh_int₂').congr (fun t _ ↦ (hfn t).symm)
  have hcnw := katugampola_hermiteHadamard_intermediate hK hf hγ hx₀ hx₁ hα hρ ha hab hb
    hh_half hint₁' hint₂' hh_sum_int
  have hsp : (∫ t in (0 : ℝ)..1, t ^ (α * ρ - 1) * (h (t ^ ρ) + h (1 - t ^ ρ))) =
      (∫ t in (0 : ℝ)..1, t ^ (α * ρ - 1) * h (t ^ ρ)) +
        ∫ t in (0 : ℝ)..1, t ^ (α * ρ - 1) * h (1 - t ^ ρ) := by
    rw [intervalIntegral.integral_congr (fun t _ ↦ hfn t),
      intervalIntegral.integral_add hh_int₁' hh_int₂']
  obtain ⟨hrl₁, hrl₂⟩ := riemannLiouvilleIntegralRight_zero_one_eq_unit_rpow hα hρ h
  have hrl_term : (∫ t in (0 : ℝ)..1, t ^ (α * ρ - 1) * h (t ^ ρ)) =
      (Real.Gamma α / ρ) * riemannLiouvilleIntegralRight α 1 h 0 := by
    have h1 : ρ * ∫ t in (0 : ℝ)..1, t ^ (α * ρ - 1) * h (t ^ ρ) =
        Real.Gamma α * riemannLiouvilleIntegralRight α 1 h 0 := hrl₂.symm.trans hrl₁.symm
    rw [div_mul_eq_mul_div, eq_div_iff hρ.ne', mul_comm]
    exact h1
  have hjhk := unit_rpow_integral_one_sub_eq_katugampola hα hρ h
  rw [hsp, hrl_term, hjhk] at hcnw
  have halg : h (1 / 2) * α * ρ * (f (γ (a ^ ρ)) + f (γ (b ^ ρ))) *
        ((Real.Gamma α / ρ) * riemannLiouvilleIntegralRight α 1 h 0 +
          (Real.Gamma α / ρ ^ (1 - α)) * katugampolaIntegral ρ α 0 (fun u ↦ h (u ^ ρ)) 1) =
      h (1 / 2) * (f (γ (a ^ ρ)) + f (γ (b ^ ρ))) * Real.Gamma (α + 1) *
        (riemannLiouvilleIntegralRight α 1 h 0 +
          ρ ^ α * katugampolaIntegral ρ α 0 (fun u ↦ h (u ^ ρ)) 1) := by
    rw [Real.Gamma_add_one hα.ne']
    calc h (1 / 2) * α * ρ * (f (γ (a ^ ρ)) + f (γ (b ^ ρ))) *
          ((Real.Gamma α / ρ) * riemannLiouvilleIntegralRight α 1 h 0 +
            (Real.Gamma α / ρ ^ (1 - α)) * katugampolaIntegral ρ α 0 (fun u ↦ h (u ^ ρ)) 1)
        = h (1 / 2) * (f (γ (a ^ ρ)) + f (γ (b ^ ρ))) * (α * Real.Gamma α) *
            ((ρ * ρ⁻¹) * riemannLiouvilleIntegralRight α 1 h 0 +
              (ρ * (ρ ^ (1 - α))⁻¹) * katugampolaIntegral ρ α 0 (fun u ↦ h (u ^ ρ)) 1) := by
          ring
      _ = h (1 / 2) * (f (γ (a ^ ρ)) + f (γ (b ^ ρ))) * (α * Real.Gamma α) *
            (riemannLiouvilleIntegralRight α 1 h 0 +
              ρ ^ α * katugampolaIntegral ρ α 0 (fun u ↦ h (u ^ ρ)) 1) := by
          rw [mul_inv_cancel₀ hρ.ne', one_mul, rpow_inv_one_sub_eq hρ]
  rwa [halg] at hcnw

/-- Continuous-function specialization of `katugampola_hermiteHadamard_refined`. -/
theorem katugampola_hermiteHadamard_refined_of_continuousOn {M : Type*} [PseudoMetricSpace M]
    {K : Set M} {f : M → ℝ} {h : ℝ → ℝ} {γ : ℝ → M} {x₀ x₁ : M} {α ρ a b : ℝ}
    (hK : IsGeodesicallyConvex K) (hf : GeodesicallyHConvexOn K h f)
    (hγ : TauCeti.IsGeodesicSegment γ x₀ x₁) (hx₀ : x₀ ∈ K) (hx₁ : x₁ ∈ K)
    (hα : 0 < α) (hρ : 0 < ρ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hh_half : 0 ≤ h (1 / 2))
    (hfg_cont : ContinuousOn (fun r : ℝ ↦ f (γ r)) (Icc 0 1))
    (hh_cont : ContinuousOn h (Icc 0 1)) :
    f (restrictedSegment γ a b ρ (1 / 2)) ≤
      (ρ ^ α * Real.Gamma (α + 1) / (b ^ ρ - a ^ ρ) ^ α) * h (1 / 2) *
        (katugampolaIntegral ρ α a (fun x ↦ f (γ (x ^ ρ))) b +
          katugampolaIntegralRight ρ α b (fun y ↦ f (γ (y ^ ρ))) a) ∧
    (ρ ^ α * Real.Gamma (α + 1) / (b ^ ρ - a ^ ρ) ^ α) * h (1 / 2) *
        (katugampolaIntegral ρ α a (fun x ↦ f (γ (x ^ ρ))) b +
          katugampolaIntegralRight ρ α b (fun y ↦ f (γ (y ^ ρ))) a) ≤
      h (1 / 2) * (f (γ (a ^ ρ)) + f (γ (b ^ ρ))) * Real.Gamma (α + 1) *
        (riemannLiouvilleIntegralRight α 1 h 0 +
          ρ ^ α * katugampolaIntegral ρ α 0 (fun u ↦ h (u ^ ρ)) 1) := by
  obtain ⟨hint₁', hint₂', hh_int₁', hh_int₂'⟩ :=
    rpow_segment_intervalIntegrables hα hρ ha hab.le hb hfg_cont hh_cont
  have hint₁ : KatugampolaIntegrable ρ α a (fun x ↦ f (γ (x ^ ρ))) b :=
    (intervalIntegrable_unit_rpow_left_iff_katugampola hα hρ ha hab (fun r ↦ f (γ r))).mp hint₁'
  have hint₂ : KatugampolaIntegrableRight ρ α b (fun y ↦ f (γ (y ^ ρ))) a :=
    (intervalIntegrable_unit_rpow_right_iff_katugampolaRight hα hρ ha hab (fun r ↦ f (γ r))).mp
      hint₂'
  have hh_int₁ : RiemannLiouvilleIntegrableRight α 1 h 0 :=
    (intervalIntegrable_rpow_h_iff_riemannLiouvilleRight hα hρ h).mp hh_int₁'
  have hh_int₂ : KatugampolaIntegrable ρ α 0 (fun u ↦ h (u ^ ρ)) 1 :=
    (intervalIntegrable_rpow_one_sub_h_iff_katugampola hα hρ h).mp hh_int₂'
  exact katugampola_hermiteHadamard_refined hK hf hγ hx₀ hx₁ hα hρ ha hab hb hh_half
    hint₁ hint₂ hh_int₁ hh_int₂

/-- Specialization of `katugampola_hermiteHadamard_refined` at $\rho = 1$. -/
theorem katugampola_hermiteHadamard_refined_rho_one {M : Type*} [PseudoMetricSpace M]
    {K : Set M} {f : M → ℝ} {h : ℝ → ℝ} {γ : ℝ → M} {x₀ x₁ : M} {α a b : ℝ}
    (hK : IsGeodesicallyConvex K) (hf : GeodesicallyHConvexOn K h f)
    (hγ : TauCeti.IsGeodesicSegment γ x₀ x₁) (hx₀ : x₀ ∈ K) (hx₁ : x₁ ∈ K)
    (hα : 0 < α) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hh_half : 0 ≤ h (1 / 2))
    (hint₁ : RiemannLiouvilleIntegrable α a (fun x ↦ f (γ x)) b)
    (hint₂ : RiemannLiouvilleIntegrableRight α b (fun y ↦ f (γ y)) a)
    (hh_int₁ : RiemannLiouvilleIntegrableRight α 1 h 0)
    (hh_int₂ : RiemannLiouvilleIntegrable α 0 h 1) :
    f (γ ((a + b) / 2)) ≤
      (Real.Gamma (α + 1) / (b - a) ^ α) * h (1 / 2) *
        (riemannLiouvilleIntegral α a (fun x ↦ f (γ x)) b +
          riemannLiouvilleIntegralRight α b (fun y ↦ f (γ y)) a) ∧
    (Real.Gamma (α + 1) / (b - a) ^ α) * h (1 / 2) *
        (riemannLiouvilleIntegral α a (fun x ↦ f (γ x)) b +
          riemannLiouvilleIntegralRight α b (fun y ↦ f (γ y)) a) ≤
      h (1 / 2) * (f (γ a) + f (γ b)) * Real.Gamma (α + 1) *
        (riemannLiouvilleIntegralRight α 1 h 0 + riemannLiouvilleIntegral α 0 h 1) := by
  have hint₁' : KatugampolaIntegrable 1 α a (fun x ↦ f (γ (x ^ (1 : ℝ)))) b := by
    rw [katugampolaIntegrable_one_iff]
    simpa only [Real.rpow_one] using hint₁
  have hint₂' : KatugampolaIntegrableRight 1 α b (fun y ↦ f (γ (y ^ (1 : ℝ)))) a := by
    rw [katugampolaIntegrableRight_one_iff]
    simpa only [Real.rpow_one] using hint₂
  have hh_int₂' : KatugampolaIntegrable 1 α 0 (fun u ↦ h (u ^ (1 : ℝ))) 1 := by
    rw [katugampolaIntegrable_one_iff]
    simpa only [Real.rpow_one] using hh_int₂
  have hmain := katugampola_hermiteHadamard_refined hK hf hγ hx₀ hx₁ hα zero_lt_one ha hab hb
    hh_half hint₁' hint₂' hh_int₁ hh_int₂'
  simpa only [restrictedSegment_apply_half, Real.rpow_one, Real.one_rpow, one_mul,
    katugampolaIntegral_one_eq_riemannLiouvilleIntegral,
    katugampolaIntegralRight_one_eq_riemannLiouvilleIntegralRight] using hmain

end MainEstimates

end Papers.arxiv_2404_09400
