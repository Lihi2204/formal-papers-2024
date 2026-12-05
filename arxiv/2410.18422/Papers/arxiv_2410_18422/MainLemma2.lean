module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emily Casey, "Quantitative control on the
   Carleson $\varepsilon$-function determines regularity", arXiv:2410.18422 (v1),
   https://arxiv.org/abs/2410.18422v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2410_18422.Defs
public import Papers.arxiv_2410_18422.TrappedBoundary

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2410_18422.MainLemma1
import Papers.arxiv_2410_18422.ReifenbergRegularity
import Papers.arxiv_2410_18422.UnitDiskWitness

/-!
# Main Lemma 2, Vanishing Reifenberg-Flatness, and Main Regularity Theorem

Strip containment around good approximating lines, Main Lemma 2 (Jones $\beta$-number Hölder
decay), vanishing Reifenberg-flatness, and the Main Regularity Theorem ($C^{1,\alpha/16}$ boundary
regularity of planar Jordan domains under Hölder Carleson $\varepsilon$-decay) from Section 1 and
Section 4 of Emily Casey, *"Quantitative control on the Carleson $\varepsilon$-function determines
regularity"*, `arXiv:2410.18422v1`.

## Main declarations
- `frontier_infDist_goodApproxLine_le`: uniform $C_0 s_0^{\alpha/16 + 1}$ strip containment around
  every good approximating line.
- `main_lemma_2`: Main Lemma 2, Jones $\beta$-number decay
  $\beta(x_0, r) \le C r^{\alpha / 16}$.
- `isVanishingReifenbergFlat_of_carlesonEpsilon_decay`: vanishing Reifenberg-flatness of
  $\partial\Omega$.
- `main_theorem_explicit`: explicit $C^{1,\alpha/16}$ 1-dimensional submanifold regularity.
- `main_theorem`: Main Theorem.
- `unitBall_main_theorem_nonvacuity`: intended-domain joint non-vacuity on the open unit disk.

## Source correspondence
- `main.tex`, Section 1 (lines 318–324, 381–408) and Section 4
  (lines 1591–2266):
  - `\label{LEM: Main Lemma 2}`: `frontier_infDist_goodApproxLine_le`, `main_lemma_2`.
  - Lines 381–382, 407: `isVanishingReifenbergFlat_of_carlesonEpsilon_decay`,
    `main_theorem_explicit`.
  - `\label{THRM: main theorem}`: `main_theorem`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2410_18422

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

variable {Ω : Set Plane} {α C₀ r₀ : ℝ}

/-! ### 1. Algebraic, orthonormal-frame, and circular-arc geometric helpers -/

private lemma rpow_le_of_le_rpow_inv {t b e : ℝ} (ht : 0 < t) (hb : 0 < b) (he : 0 < e)
    (hle : t ≤ b ^ (1 / e)) : t ^ e ≤ b :=
  calc t ^ e ≤ (b ^ (1 / e)) ^ e := Real.rpow_le_rpow ht.le hle he.le
    _ = b := by rw [← Real.rpow_mul hb.le, one_div_mul_cancel he.ne', Real.rpow_one]

private lemma norm_sq_ortho {e₁ e₂ : Plane} (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1)
    (horth : ⟪e₁, e₂⟫ = 0) (a b : ℝ) : ‖a • e₁ + b • e₂‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [norm_add_pow_two_real, norm_smul, norm_smul, h1, h2, mul_one, mul_one, Real.norm_eq_abs,
    Real.norm_eq_abs, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right, horth]; ring

private lemma inner_ortho {e₁ e₂ : Plane} (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1) (horth : ⟪e₁, e₂⟫ = 0)
    (a₁ a₂ b₁ b₂ : ℝ) : ⟪a₁ • e₁ + a₂ • e₂, b₁ • e₁ + b₂ • e₂⟫ = a₁ * b₁ + a₂ * b₂ := by
  have h21 : ⟪e₂, e₁⟫ = 0 := by rw [real_inner_comm, horth]
  have h11 : ⟪e₁, e₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h1, one_pow]
  have h22 : ⟪e₂, e₂⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h2, one_pow]
  rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_left, real_inner_smul_right, h11, h22, horth, h21]; ring

private lemma frame_from_sphere {u x₀ : Plane} {s : ℝ} (hs : 0 < s) (hx₀ : x₀ ∈ Metric.sphere u s) :
    ∃ θe : ℝ, circlePt u s θe = x₀ ∧
      let e₁ : Plane := complexPlaneEquiv (Circle.exp θe : ℂ)
      let e₂ : Plane := complexPlaneEquiv (Complex.I * (Circle.exp θe : ℂ))
      ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ ⟪e₁, e₂⟫ = 0 ∧ x₀ - u = s • e₁ ∧
      ∀ t φ : ℝ, circlePt u t (θe + φ) = u + (t * Real.cos φ) • e₁ + (t * Real.sin φ) • e₂ := by
  obtain ⟨θe, _, hθe⟩ := circlePt_image_Icc_two_pi u hs.le 0 ▸ hx₀
  refine ⟨θe, hθe, ?_, ?_, ?_, ?_, ?_⟩
  · rw [LinearIsometryEquiv.norm_map, Circle.norm_coe]
  · rw [LinearIsometryEquiv.norm_map, norm_mul, Complex.norm_I, Circle.norm_coe, mul_one]
  · rw [LinearIsometryEquiv.inner_map_map]
    simp only [Complex.inner, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.I_re, Complex.I_im]; ring
  · rw [← hθe, circlePt_def, add_sub_cancel_left]
  · intro t φ
    have hexp : (Circle.exp (θe + φ) : ℂ) =
        (Real.cos φ : ℝ) • (Circle.exp θe : ℂ) +
        (Real.sin φ : ℝ) • (Complex.I * (Circle.exp θe : ℂ)) := by
      rw [Circle.coe_exp, Circle.coe_exp, Complex.ofReal_add, add_mul, Complex.exp_add,
        Complex.exp_mul_I (φ : ℂ), ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [Complex.real_smul]; ring
    rw [circlePt_def, hexp, map_add, map_smul, map_smul, smul_add, smul_smul, smul_smul, add_assoc]

private lemma dist_sq_circlePt_frame {u x₀ e₁ e₂ : Plane} {s t θe φ : ℝ}
    (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1) (horth : ⟪e₁, e₂⟫ = 0) (hx : x₀ - u = s • e₁)
    (hw : circlePt u t (θe + φ) = u + (t * Real.cos φ) • e₁ + (t * Real.sin φ) • e₂) :
    dist (circlePt u t (θe + φ)) x₀ ^ 2 = s ^ 2 + t ^ 2 - 2 * s * t * Real.cos φ := by
  have hsub : circlePt u t (θe + φ) - x₀ = (t * Real.cos φ - s) • e₁ + (t * Real.sin φ) • e₂ := by
    have hxu : x₀ = u + s • e₁ := eq_add_of_sub_eq' hx
    rw [hw, hxu]; module
  rw [dist_eq_norm, hsub, norm_sq_ortho h1 h2 horth]
  nlinarith [Real.cos_sq_add_sin_sq φ]

private lemma lineAngle_circlePt_frame {u x₀ e₁ e₂ : Plane} {s t θe φ : ℝ}
    (hs : 0 < s) (ht : 0 < t) (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1) (horth : ⟪e₁, e₂⟫ = 0)
    (hx : x₀ - u = s • e₁)
    (hw : circlePt u t (θe + φ) = u + (t * Real.cos φ) • e₁ + (t * Real.sin φ) • e₂)
    (hφ : |φ| ≤ Real.pi) :
    lineAngle (lineThrough u (circlePt u t (θe + φ))) (lineThrough x₀ u) =
      min |φ| (Real.pi - |φ|) := by
  have hw_sub : circlePt u t (θe + φ) - u = (t * Real.cos φ) • e₁ + (t * Real.sin φ) • e₂ := by
    rw [hw]; module
  have hnw : ‖circlePt u t (θe + φ) - u‖ = t := by
    rw [← dist_eq_norm, mem_sphere.mp (circlePt_mem_sphere u ht.le (θe + φ))]
  have hnx : ‖x₀ - u‖ = s := by
    rw [hx, norm_smul, h1, mul_one, Real.norm_eq_abs, abs_of_pos hs]
  have hcos : Real.cos (InnerProductGeometry.angle (circlePt u t (θe + φ) - u) (x₀ - u)) =
      Real.cos |φ| := by
    rw [InnerProductGeometry.cos_angle, hnw, hnx, hw_sub,
      show x₀ - u = s • e₁ + (0 : ℝ) • e₂ by rw [hx]; simp,
      inner_ortho h1 h2 horth, Real.cos_abs]
    field_simp [hs.ne', ht.ne']; ring
  have hang : InnerProductGeometry.angle (circlePt u t (θe + φ) - u) (x₀ - u) = |φ| :=
    Real.injOn_cos ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
      ⟨abs_nonneg φ, hφ⟩ hcos
  have hw_ne : circlePt u t (θe + φ) ≠ u := fun h ↦ by rw [h, sub_self, norm_zero] at hnw; linarith
  have hx_ne : x₀ ≠ u := fun h ↦ by rw [h, sub_self, norm_zero] at hnx; linarith
  rw [lineThrough_comm x₀ u, lineAngle_lineThrough hw_ne hx_ne, hang]

private lemma disjoint_Ioo_imp {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (hdisj : Disjoint (Set.Ioo a b) (Set.Ioo c d)) : b ≤ c ∨ d ≤ a := by
  rcases le_or_gt b c with hbc | hbc
  · exact Or.inl hbc
  · rcases le_or_gt d a with hda | hda
    · exact Or.inr hda
    · exfalso
      have hlt : max a c < min b d := lt_min (max_lt hab hbc) (max_lt hda hcd)
      have hm : (max a c + min b d) / 2 ∈ Set.Ioo a b ∩ Set.Ioo c d :=
        ⟨⟨by linarith [le_max_left a c], by linarith [min_le_left b d]⟩,
         ⟨by linarith [le_max_right a c], by linarith [min_le_right b d]⟩⟩
      exact disjoint_left.mp hdisj hm.1 hm.2

private lemma arc_len_le_two_mul_of_avoid_arcs {u : Plane} {t θe δ a b : ℝ}
    (hδ₁ : δ < Real.pi / 2) (hab : a < b)
    (hup : Disjoint (circlePt u t '' Set.Ioo a b)
      ((fun φ ↦ circlePt u t (θe + φ)) '' Set.Ioo δ (Real.pi - δ)))
    (hlo : Disjoint (circlePt u t '' Set.Ioo a b)
      ((fun φ ↦ circlePt u t (θe + φ)) '' Set.Ioo (-Real.pi + δ) (-δ))) :
    b - a ≤ 2 * δ := by
  have havoid : circlePt u t (θe + Real.pi / 2) ∉ circlePt u t '' Set.Ioo a b := fun hmem ↦
    disjoint_left.mp hup hmem ⟨Real.pi / 2, ⟨hδ₁, by linarith⟩, rfl⟩
  obtain ⟨a', b', ha', hab', hb', hdiff, himg⟩ := circlePt_shift_arc hab havoid
  rw [← himg] at hup hlo
  have h1 : Disjoint (Set.Ioo a' b') (Set.Ioo (θe + Real.pi / 2) (θe + Real.pi - δ)) :=
    disjoint_left.mpr fun θ hθ1 hθ2 ↦ disjoint_left.mp hup ⟨θ, hθ1, rfl⟩
      ⟨θ - θe, ⟨by linarith [hθ2.1], by linarith [hθ2.2]⟩, by ring_nf⟩
  have h2 : Disjoint (Set.Ioo a' b') (Set.Ioo (θe + Real.pi + δ) (θe + 2 * Real.pi - δ)) :=
    disjoint_left.mpr fun θ hθ1 hθ2 ↦ disjoint_left.mp hlo ⟨θ, hθ1, rfl⟩
      ⟨θ - θe - 2 * Real.pi, ⟨by linarith [hθ2.1], by linarith [hθ2.2]⟩, by
        simpa [show θe + (θ - θe - 2 * Real.pi) + 2 * Real.pi = θ by ring] using
          (circlePt_add_two_pi u t (θe + (θ - θe - 2 * Real.pi))).symm⟩
  have h3 : Disjoint (Set.Ioo a' b') (Set.Ioo (θe + 2 * Real.pi + δ) (θe + 5 * Real.pi / 2)) :=
    disjoint_left.mpr fun θ hθ1 hθ2 ↦ disjoint_left.mp hup ⟨θ, hθ1, rfl⟩
      ⟨θ - θe - 2 * Real.pi, ⟨by linarith [hθ2.1], by linarith [hθ2.2]⟩, by
        simpa [show θe + (θ - θe - 2 * Real.pi) + 2 * Real.pi = θ by ring] using
          (circlePt_add_two_pi u t (θe + (θ - θe - 2 * Real.pi))).symm⟩
  have ha'_lo : θe + Real.pi - δ ≤ a' :=
    (disjoint_Ioo_imp hab' (by linarith) h1).resolve_left (by linarith)
  have hb'_hi : b' ≤ θe + 2 * Real.pi + δ :=
    (disjoint_Ioo_imp hab' (by linarith) h3).resolve_right (by linarith)
  rcases disjoint_Ioo_imp hab' (by linarith) h2 with hle | hge <;> linarith

private lemma opposite_domains_on_annulus_arcs (hΩ : IsPlanarJordanDomain Ω)
    {u x₀ e₁ e₂ : Plane} {s t c θe δ φLo φHi : ℝ}
    (hs : 0 < s) (ht : 0 < t) (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1) (horth : ⟪e₁, e₂⟫ = 0)
    (hx : x₀ - u = s • e₁)
    (hw : ∀ φ, circlePt u t (θe + φ) = u + (t * Real.cos φ) • e₁ + (t * Real.sin φ) • e₂)
    (hε : carlesonEpsilon Ω u t ≤ c) (hc : c < Real.pi)
    (hfront : (Metric.sphere u t ∩ frontier Ω).Nonempty)
    (hδ₁ : δ < Real.pi / 2) (hδc : 2 * δ < Real.pi - c)
    (hstepB : ∀ p ∈ Metric.sphere u t ∩ frontier Ω,
      lineAngle (lineThrough u p) (lineThrough x₀ u) ≤ δ)
    (hφ_lo : δ < φLo) (hφ_hi : φHi < Real.pi - δ) :
    let w : ℝ → Plane := fun φ ↦ circlePt u t (θe + φ)
    (w '' Set.Icc φLo φHi ⊆ Ω ∧ w '' Set.Icc (-φHi) (-φLo) ⊆ exteriorDomain Ω) ∨
      (w '' Set.Icc φLo φHi ⊆ exteriorDomain Ω ∧ w '' Set.Icc (-φHi) (-φLo) ⊆ Ω) := by
  intro w
  set A_up := w '' Set.Ioo δ (Real.pi - δ); set A_lo := w '' Set.Ioo (-Real.pi + δ) (-δ)
  have hw_cont : Continuous w := (continuous_circlePt u t).comp (continuous_const.add continuous_id)
  have hup_noF : ∀ p ∈ A_up, p ∉ frontier Ω := by
    rintro _ ⟨φ, ⟨hφ1, hφ2⟩, rfl⟩ hpF
    have hδ0 : 0 ≤ δ := (lineAngle_nonneg _ _).trans (hstepB _ hfront.choose_spec)
    have hang := lineAngle_circlePt_frame hs ht h1 h2 horth hx (hw φ)
      (by rw [abs_of_pos (by linarith)]; linarith)
    have hle := hstepB (w φ) ⟨circlePt_mem_sphere u ht.le _, hpF⟩
    rw [hang, abs_of_pos (by linarith)] at hle
    exact (lt_min hφ1 (by linarith)).not_ge hle
  have hlo_noF : ∀ p ∈ A_lo, p ∉ frontier Ω := by
    rintro _ ⟨φ, ⟨hφ1, hφ2⟩, rfl⟩ hpF
    have hδ0 : 0 ≤ δ := (lineAngle_nonneg _ _).trans (hstepB _ hfront.choose_spec)
    have hang := lineAngle_circlePt_frame hs ht h1 h2 horth hx (hw φ)
      (by rw [abs_of_neg (by linarith)]; linarith)
    have hle := hstepB (w φ) ⟨circlePt_mem_sphere u ht.le _, hpF⟩
    rw [hang, abs_of_neg (by linarith)] at hle
    exact (lt_min (by linarith) (by linarith)).not_ge hle
  have side_of_noF {S : Set Plane} (hconn : IsPreconnected S) (hne : S.Nonempty)
      (hnoF : ∀ p ∈ S, p ∉ frontier Ω) : S ⊆ Ω ∨ S ⊆ exteriorDomain Ω := by
    have hsub : S ⊆ Ω ∪ exteriorDomain Ω := fun p hp ↦ hΩ.notMem_frontier_iff.mp (hnoF p hp)
    obtain ⟨p₀, hp₀⟩ := hne
    rcases hsub hp₀ with hp₀Ω | hp₀E
    · exact Or.inl (hconn.subset_left_of_subset_union hΩ.isOpen (isOpen_exteriorDomain Ω)
        (disjoint_exteriorDomain Ω) hsub ⟨p₀, hp₀, hp₀Ω⟩)
    · exact Or.inr (hconn.subset_right_of_subset_union hΩ.isOpen (isOpen_exteriorDomain Ω)
        (disjoint_exteriorDomain Ω) hsub ⟨p₀, hp₀, hp₀E⟩)
  have hup_side : A_up ⊆ Ω ∨ A_up ⊆ exteriorDomain Ω := side_of_noF
    (isPreconnected_Ioo.image w hw_cont.continuousOn) ⟨w (Real.pi / 2), Real.pi / 2,
      ⟨hδ₁, by linarith⟩, rfl⟩ hup_noF
  have hlo_side : A_lo ⊆ Ω ∨ A_lo ⊆ exteriorDomain Ω := side_of_noF
    (isPreconnected_Ioo.image w hw_cont.continuousOn) ⟨w (-(Real.pi / 2)), -(Real.pi / 2),
      ⟨by linarith, by linarith⟩, rfl⟩ hlo_noF
  obtain ⟨a₁, b₁, a₂, b₂, hab₁, _, hab₂, _, hlen₁, hlen₂, hI₁, hI₂⟩ :=
    exists_complementary_domain_arcs hΩ ht hε hc hfront
  have hsub_up : w '' Set.Icc φLo φHi ⊆ A_up :=
    image_mono fun φ hφ ↦ ⟨hφ_lo.trans_le hφ.1, hφ.2.trans_lt hφ_hi⟩
  have hsub_lo : w '' Set.Icc (-φHi) (-φLo) ⊆ A_lo :=
    image_mono fun φ hφ ↦ ⟨by linarith [hφ.1], by linarith [hφ.2]⟩
  rcases hup_side with hupΩ | hupE <;> rcases hlo_side with hloΩ | hloE
  · exfalso
    have hle := arc_len_le_two_mul_of_avoid_arcs hδ₁ hab₂
      ((disjoint_exteriorDomain Ω).symm.mono hI₂ hupΩ)
      ((disjoint_exteriorDomain Ω).symm.mono hI₂ hloΩ)
    linarith
  · exact Or.inl ⟨hsub_up.trans hupΩ, hsub_lo.trans hloE⟩
  · exact Or.inr ⟨hsub_up.trans hupE, hsub_lo.trans hloΩ⟩
  · exfalso
    have hle := arc_len_le_two_mul_of_avoid_arcs hδ₁ hab₁
      ((disjoint_exteriorDomain Ω).mono hI₁ hupE)
      ((disjoint_exteriorDomain Ω).mono hI₁ hloE)
    linarith

private lemma exists_vstar_on_sphere_tstar (hΩ : IsPlanarJordanDomain Ω)
    {u x₀ e₁ e₂ : Plane} {s t tstar θe φ₁ : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hts : t < s / 2) (htstar : 0 < tstar)
    (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1) (horth : ⟪e₁, e₂⟫ = 0) (hx : x₀ - u = s • e₁)
    (hw : ∀ φ, circlePt u t (θe + φ) = u + (t * Real.cos φ) • e₁ + (t * Real.sin φ) • e₂)
    (hφ₁_pos : 0 < φ₁) (hφ₁_pi : φ₁ < Real.pi)
    (hdist1 : dist (circlePt u t (θe + φ₁)) x₀ = tstar)
    (hopp : (circlePt u t (θe + φ₁) ∈ Ω ∧ circlePt u t (θe + (-φ₁)) ∈ exteriorDomain Ω) ∨
      (circlePt u t (θe + φ₁) ∈ exteriorDomain Ω ∧ circlePt u t (θe + (-φ₁)) ∈ Ω)) :
    ∃ vstar ∈ Metric.sphere x₀ tstar ∩ frontier Ω,
      InnerProductGeometry.angle (u - x₀) (vstar - x₀) ≤ (Real.pi / 2) * (t / tstar) := by
  let f₁ : Plane := -e₁; let f₂ : Plane := e₂
  have hf1 : ‖f₁‖ = 1 := by simp [f₁, h1]
  have hf2 : ‖f₂‖ = 1 := h2
  have hforth : ⟪f₁, f₂⟫ = 0 := by simp [f₁, f₂, horth]
  have hux : u - x₀ = s • f₁ := by rw [show u - x₀ = -(x₀ - u) by abel, hx]; simp [f₁]
  let a₀ : ℝ := (s - t * Real.cos φ₁) / tstar
  let b₀ : ℝ := (t * Real.sin φ₁) / tstar
  have hsin_pos : 0 < Real.sin φ₁ := Real.sin_pos_of_pos_of_lt_pi hφ₁_pos hφ₁_pi
  have ha₀_pos : 0 < a₀ := div_pos (by nlinarith [Real.cos_le_one φ₁]) htstar
  have hb₀_pos : 0 < b₀ := div_pos (mul_pos ht hsin_pos) htstar
  have hab_sq : a₀ ^ 2 + b₀ ^ 2 = 1 := by
    have hsq := dist_sq_circlePt_frame h1 h2 horth hx (hw φ₁)
    rw [hdist1] at hsq
    have hcs := Real.cos_sq_add_sin_sq φ₁
    dsimp [a₀, b₀]; field_simp [htstar.ne']; nlinarith
  have ha₀_lt_one : a₀ < 1 := by nlinarith [sq_pos_of_pos hb₀_pos]
  let ψ₀ : ℝ := Real.arccos a₀
  have hψ₀_pos : 0 < ψ₀ := Real.arccos_pos.mpr ha₀_lt_one
  have hψ₀_lt : ψ₀ < Real.pi / 2 := Real.arccos_lt_pi_div_two.mpr ha₀_pos
  have hcos_ψ₀ : Real.cos ψ₀ = a₀ := Real.cos_arccos (by linarith) ha₀_lt_one.le
  have hsin_ψ₀ : Real.sin ψ₀ = b₀ := by
    have hsq : Real.sin ψ₀ ^ 2 = b₀ ^ 2 := by
      have := Real.sin_sq_add_cos_sq ψ₀; rw [hcos_ψ₀] at this; linarith
    exact (sq_eq_sq₀ (Real.sin_nonneg_of_nonneg_of_le_pi hψ₀_pos.le (by linarith [Real.pi_pos]))
      hb₀_pos.le).mp hsq
  let γ : ℝ → Plane := fun ψ ↦ x₀ + (tstar * Real.cos ψ) • f₁ + (tstar * Real.sin ψ) • f₂
  have hγ_cont : Continuous γ := by dsimp [γ]; fun_prop
  have hγ_sphere (ψ : ℝ) : γ ψ ∈ Metric.sphere x₀ tstar := by
    rw [mem_sphere, dist_eq_norm, show γ ψ - x₀ = (tstar * Real.cos ψ) • f₁ +
      (tstar * Real.sin ψ) • f₂ by dsimp [γ]; module,
      ← sq_eq_sq₀ (norm_nonneg _) htstar.le, norm_sq_ortho hf1 hf2 hforth]
    nlinarith [Real.cos_sq_add_sin_sq ψ]
  have hγ_pos : γ ψ₀ = circlePt u t (θe + φ₁) := by
    dsimp [γ]; rw [hcos_ψ₀, hsin_ψ₀, hw φ₁, show u = x₀ - s • e₁ by rw [← hx]; abel]
    have ha_mul : tstar * a₀ = s - t * Real.cos φ₁ := mul_div_cancel₀ _ htstar.ne'
    have hb_mul : tstar * b₀ = t * Real.sin φ₁ := mul_div_cancel₀ _ htstar.ne'
    rw [ha_mul, hb_mul]; dsimp [f₁, f₂]; module
  have hγ_neg : γ (-ψ₀) = circlePt u t (θe + (-φ₁)) := by
    dsimp [γ]; rw [Real.cos_neg, Real.sin_neg, hcos_ψ₀, hsin_ψ₀, hw (-φ₁), Real.cos_neg,
      Real.sin_neg, show u = x₀ - s • e₁ by rw [← hx]; abel]
    have ha_mul : tstar * a₀ = s - t * Real.cos φ₁ := mul_div_cancel₀ _ htstar.ne'
    have hb_mul : tstar * b₀ = t * Real.sin φ₁ := mul_div_cancel₀ _ htstar.ne'
    rw [ha_mul, mul_neg, hb_mul]; dsimp [f₁, f₂]; module
  have hS_conn : IsPreconnected (γ '' Set.Icc (-ψ₀) ψ₀) :=
    isPreconnected_Icc.image γ hγ_cont.continuousOn
  have hmem_pos : circlePt u t (θe + φ₁) ∈ γ '' Set.Icc (-ψ₀) ψ₀ :=
    ⟨ψ₀, ⟨by linarith, le_rfl⟩, hγ_pos⟩
  have hmem_neg : circlePt u t (θe + (-φ₁)) ∈ γ '' Set.Icc (-ψ₀) ψ₀ :=
    ⟨-ψ₀, ⟨le_rfl, by linarith⟩, hγ_neg⟩
  obtain ⟨_, ⟨⟨ψ, hψ, rfl⟩, hF⟩⟩ := hΩ.inter_frontier_nonempty_of_isPreconnected hS_conn
    (hopp.elim (fun h ↦ ⟨_, hmem_pos, h.1⟩) fun h ↦ ⟨_, hmem_neg, h.2⟩)
    (hopp.elim (fun h ↦ ⟨_, hmem_neg, h.2⟩) fun h ↦ ⟨_, hmem_pos, h.1⟩)
  refine ⟨γ ψ, ⟨hγ_sphere ψ, hF⟩, ?_⟩
  have hψ_abs : |ψ| ≤ ψ₀ := abs_le.mpr hψ
  have hcos_ang : Real.cos (InnerProductGeometry.angle (u - x₀) (γ ψ - x₀)) = Real.cos |ψ| := by
    have hnu : ‖u - x₀‖ = s := by rw [hux, norm_smul, hf1, mul_one, Real.norm_eq_abs, abs_of_pos hs]
    have hnv : ‖γ ψ - x₀‖ = tstar := by rw [← dist_eq_norm, mem_sphere.mp (hγ_sphere ψ)]
    rw [InnerProductGeometry.cos_angle, hnu, hnv,
      show u - x₀ = s • f₁ + (0 : ℝ) • f₂ by rw [hux]; simp,
      show γ ψ - x₀ = (tstar * Real.cos ψ) • f₁ + (tstar * Real.sin ψ) • f₂ by dsimp [γ]; module,
      inner_ortho hf1 hf2 hforth, Real.cos_abs]
    field_simp [hs.ne', htstar.ne']; ring
  have hang : InnerProductGeometry.angle (u - x₀) (γ ψ - x₀) = |ψ| :=
    Real.injOn_cos ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
      ⟨abs_nonneg ψ, by linarith [hψ_abs, hψ₀_lt]⟩ hcos_ang
  have hsin_le : Real.sin |ψ| ≤ t / tstar := by
    have hmono := Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith [abs_nonneg ψ, Real.pi_pos], by linarith⟩
      ⟨by linarith [Real.pi_pos], hψ₀_lt.le⟩ hψ_abs
    refine hmono.trans ?_
    rw [hsin_ψ₀]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right ht.le (Real.sin_le_one φ₁)) htstar.le
  have hjord := Real.mul_le_sin (abs_nonneg ψ) (by linarith [hψ_abs, hψ₀_lt])
  have hmul := mul_le_mul_of_nonneg_left (hjord.trans hsin_le) (show 0 ≤ Real.pi / 2 by positivity)
  have hlhs : Real.pi / 2 * (2 / Real.pi * |ψ|) = |ψ| := by field_simp [Real.pi_pos.ne']
  rw [hang]; linarith

private lemma angle_lt_of_dist_lt {x₀ q v : Plane} {s tstar δ : ℝ}
    (hs : 0 < s) (htstar : 0 < tstar) (hq : dist q x₀ = s) (hv : dist v x₀ = tstar)
    (hd : dist q v < δ) (hδs : δ ≤ s) :
    InnerProductGeometry.angle (q - x₀) (v - x₀) < (Real.pi / 2) * (δ / tstar) := by
  have hq_ne : q ≠ x₀ := fun h ↦ by rw [h, dist_self] at hq; linarith
  have hv_ne : v ≠ x₀ := fun h ↦ by rw [h, dist_self] at hv; linarith
  have hinner_pos : 0 < ⟪q - x₀, v - x₀⟫ := by
    have hsq : ‖(q - x₀) - (v - x₀)‖ ^ 2 =
        ‖q - x₀‖ ^ 2 - 2 * ⟪q - x₀, v - x₀⟫ + ‖v - x₀‖ ^ 2 := norm_sub_pow_two_real _ _
    rw [sub_sub_sub_cancel_right, ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm, hq, hv] at hsq
    have hdsq : dist q v ^ 2 < s ^ 2 := sq_lt_sq' (by linarith [dist_nonneg (x := q) (y := v)])
      (hd.trans_le hδs)
    nlinarith [sq_pos_of_pos htstar]
  have hang_lt : InnerProductGeometry.angle (q - x₀) (v - x₀) < Real.pi / 2 := by
    by_contra hge
    have hcos_le := Real.cos_nonpos_of_pi_div_two_le_of_le (not_lt.mp hge)
      (by linarith [InnerProductGeometry.angle_le_pi (q - x₀) (v - x₀), Real.pi_pos])
    have hcos_pos : 0 < Real.cos (InnerProductGeometry.angle (q - x₀) (v - x₀)) := by
      rw [InnerProductGeometry.cos_angle, ← dist_eq_norm, ← dist_eq_norm, hq, hv]; positivity
    linarith
  have hline : lineAngle (lineThrough x₀ v) (lineThrough x₀ q) =
      InnerProductGeometry.angle (q - x₀) (v - x₀) := by
    rw [lineAngle_lineThrough hv_ne hq_ne, InnerProductGeometry.angle_comm,
      min_eq_left (by linarith)]
  have hinf := infDist_eq_dist_mul_sin_lineAngle (isAffineLine_lineThrough hq_ne.symm)
    (left_mem_lineThrough x₀ q) hv_ne
  rw [hv, hline] at hinf
  have hsin_lt : tstar * Real.sin (InnerProductGeometry.angle (q - x₀) (v - x₀)) < δ := by
    rw [← hinf]
    exact (Metric.infDist_le_dist_of_mem (right_mem_lineThrough x₀ q)).trans_lt (by rwa [dist_comm])
  have hjord := Real.mul_le_sin (InnerProductGeometry.angle_nonneg (q - x₀) (v - x₀)) hang_lt.le
  have h1 : tstar * (2 / Real.pi * InnerProductGeometry.angle (q - x₀) (v - x₀)) < δ :=
    (mul_le_mul_of_nonneg_left hjord htstar.le).trans_lt hsin_lt
  have h2 := mul_lt_mul_of_pos_left h1 (show 0 < Real.pi / (2 * tstar) by positivity)
  have hlhs : Real.pi / (2 * tstar) * (tstar * (2 / Real.pi *
      InnerProductGeometry.angle (q - x₀) (v - x₀))) =
      InnerProductGeometry.angle (q - x₀) (v - x₀) := by
    field_simp [Real.pi_pos.ne', htstar.ne']
  have hrhs : Real.pi / (2 * tstar) * δ = (Real.pi / 2) * (δ / tstar) := by ring
  linarith

/-! ### 2. Step B boundary localization and uniform strip containment -/

private lemma stepB_lineAngle_le (hΩ : IsPlanarJordanDomain Ω) (hC₀ : 0 < C₀)
    (hε : ∀ x ∈ frontier Ω, ∀ r, 0 < r → r ≤ r₀ → carlesonEpsilon Ω x r ≤ C₀ * r ^ α)
    {x₀ u v₀ z : Plane} {s₀ t C : ℝ}
    (hu : u ∈ frontier Ω) (hux : u ≠ x₀) (hs₀ : 0 < s₀) (ht : 0 < t) (ht_r₀ : t ≤ r₀)
    (hv₀ : v₀ ∈ (lineThrough x₀ u : Set Plane))
    (hz : z ∈ Metric.sphere u t ∩ frontier Ω) (hv₀z : dist v₀ z < C * s₀ ^ (α / 2 + 1))
    (ht_lo : (1 / 2) * C₀ * s₀ ^ (α / 4 + 1) < t) (hC : 0 < C) :
    ∀ p ∈ Metric.sphere u t ∩ frontier Ω,
      lineAngle (lineThrough u p) (lineThrough x₀ u) ≤
        2 * C₀ * t ^ α + (Real.pi * C / C₀) * s₀ ^ (α / 4) := by
  have hLs : IsAffineLine (lineThrough x₀ u) := isAffineLine_lineThrough hux.symm
  have huLs : u ∈ lineThrough x₀ u := right_mem_lineThrough x₀ u
  have hz_ne : z ≠ u := fun h ↦ by have := mem_sphere.mp hz.1; rw [h, dist_self] at this; linarith
  have hinf_z : t * Real.sin (lineAngle (lineThrough u z) (lineThrough x₀ u)) <
      C * s₀ ^ (α / 2 + 1) := by
    have h1 := infDist_eq_dist_mul_sin_lineAngle hLs huLs hz_ne
    rw [mem_sphere.mp hz.1] at h1; rw [← h1]
    exact (Metric.infDist_le_dist_of_mem hv₀).trans_lt (by rwa [dist_comm])
  have hz_arc : shortestCircleArcMeasureToLine u t z (lineThrough x₀ u) <
      (Real.pi * C / C₀) * s₀ ^ (α / 4) * t := by
    rw [shortestCircleArcMeasureToLine_eq ht hLs huLs hz.1]
    have hjord := Real.mul_le_sin (lineAngle_nonneg (lineThrough u z) (lineThrough x₀ u))
      (lineAngle_le_pi_div_two _ _)
    have h1 : t * (2 / Real.pi * lineAngle (lineThrough u z) (lineThrough x₀ u)) <
        C * s₀ ^ (α / 2 + 1) := (mul_le_mul_of_nonneg_left hjord ht.le).trans_lt hinf_z
    have h2 : t * lineAngle (lineThrough u z) (lineThrough x₀ u) <
        (Real.pi / 2) * C * s₀ ^ (α / 2 + 1) := by
      have hm := mul_lt_mul_of_pos_left h1 (show 0 < Real.pi / 2 by positivity)
      have hlhs : Real.pi / 2 * (t * (2 / Real.pi *
          lineAngle (lineThrough u z) (lineThrough x₀ u))) =
          t * lineAngle (lineThrough u z) (lineThrough x₀ u) := by field_simp [Real.pi_pos.ne']
      linarith
    have hpow : s₀ ^ (α / 2 + 1) = s₀ ^ (α / 4) * s₀ ^ (α / 4 + 1) := by
      rw [← Real.rpow_add hs₀]; congr 1; ring
    have h3 : (Real.pi / 2) * C * s₀ ^ (α / 2 + 1) < (Real.pi * C / C₀) * s₀ ^ (α / 4) * t := by
      have hm := mul_lt_mul_of_pos_left ht_lo (show 0 < (Real.pi * C / C₀) * s₀ ^ (α / 4) by
        positivity)
      have hlhs : (Real.pi * C / C₀) * s₀ ^ (α / 4) * ((1 / 2) * C₀ * s₀ ^ (α / 4 + 1)) =
          (Real.pi / 2) * C * s₀ ^ (α / 2 + 1) := by rw [hpow]; field_simp [hC₀.ne']
      linarith
    linarith
  intro p hp
  have hp_ne : p ≠ u := fun h ↦ by have := mem_sphere.mp hp.1; rw [h, dist_self] at this; linarith
  have hpow_t : t ^ (α + 1) = t ^ α * t := by rw [Real.rpow_add ht, Real.rpow_one]
  have hmeas_le : shortestCircleArcMeasureToLine u t p (lineThrough x₀ u) ≤
      (2 * C₀ * t ^ α + (Real.pi * C / C₀) * s₀ ^ (α / 4)) * t := by
    rcases trapped_boundary hΩ hε hu ht ht_r₀ hp hz with ⟨_, hhi⟩ | ⟨hlo, _⟩
    · have htri := shortestCircleArcMeasureToLine_le_add ht hLs huLs hp.1 hz.1
      rw [hpow_t] at hhi; linarith
    · let z' : Plane := (2 : ℝ) • u - z
      have hz'_S : z' ∈ Metric.sphere u t := by
        rw [mem_sphere, dist_eq_norm, show z' - u = -(z - u) by dsimp [z']; module, norm_neg,
          ← dist_eq_norm, mem_sphere.mp hz.1]
      have hz'_ne : z' ≠ u := fun h ↦ by
        have := mem_sphere.mp hz'_S; rw [h, dist_self] at this; linarith
      have hcomm : (μH[1] (shortestCircleArc u t p z')).toReal =
          (μH[1] (shortestCircleArc u t z' p)).toReal := by
        rw [toReal_hausdorffMeasure_shortestCircleArc ht.le hp_ne hz'_ne,
          toReal_hausdorffMeasure_shortestCircleArc ht.le hz'_ne hp_ne,
          InnerProductGeometry.angle_comm]
      have hcomm2 : (μH[1] (shortestCircleArc u t z p)).toReal =
          (μH[1] (shortestCircleArc u t p z)).toReal := by
        rw [toReal_hausdorffMeasure_shortestCircleArc ht.le hz_ne hp_ne,
          toReal_hausdorffMeasure_shortestCircleArc ht.le hp_ne hz_ne,
          InnerProductGeometry.angle_comm]
      have hant := toReal_hausdorffMeasure_shortestCircleArc_antipodal ht.le hz_ne hp_ne
      have htri := shortestCircleArcMeasureToLine_le_add ht hLs huLs hp.1 hz'_S
      rw [shortestCircleArcMeasureToLine_antipodal ht hLs huLs hz.1] at htri
      rw [hpow_t] at hlo
      have hpos : 0 < C₀ * t ^ α * t := by positivity
      linarith
  rw [shortestCircleArcMeasureToLine_eq ht hLs huLs hp.1] at hmeas_le
  nlinarith

private lemma stepC_opposite_tstar_pts (hΩ : IsPlanarJordanDomain Ω)
    {u x₀ e₁ e₂ : Plane} {s t δ_A δ_B tstar c θe : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hδA_pos : 0 < δ_A) (hδA_lt_s : δ_A < s) (hδA_lt_t : δ_A < t)
    (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1) (horth : ⟪e₁, e₂⟫ = 0) (hx : x₀ - u = s • e₁)
    (hw : ∀ φ, circlePt u t (θe + φ) = u + (t * Real.cos φ) • e₁ + (t * Real.sin φ) • e₂)
    (hε : carlesonEpsilon Ω u t ≤ c) (hc : c < Real.pi / 6)
    (hfront : (Metric.sphere u t ∩ frontier Ω).Nonempty)
    (hδB_lt : δ_B < Real.pi / 6)
    (hstepB : ∀ p ∈ Metric.sphere u t ∩ frontier Ω,
      lineAngle (lineThrough u p) (lineThrough x₀ u) ≤ δ_B)
    (hsum : t / s + δ_A / t < 1 / 2)
    (htstar_lo : s - δ_A < tstar) (htstar_hi : tstar < s + δ_A) :
    ∃ φ₁ ∈ Set.Ioo 0 Real.pi, dist (circlePt u t (θe + φ₁)) x₀ = tstar ∧
      ((circlePt u t (θe + φ₁) ∈ Ω ∧ circlePt u t (θe + (-φ₁)) ∈ exteriorDomain Ω) ∨
       (circlePt u t (θe + φ₁) ∈ exteriorDomain Ω ∧ circlePt u t (θe + (-φ₁)) ∈ Ω)) := by
  set rLo : ℝ := s - δ_A; set rHi : ℝ := s + δ_A
  have hrLo_pos : 0 < rLo := sub_pos.mpr hδA_lt_s
  have hrHi_pos : 0 < rHi := add_pos hs hδA_pos
  set cLo : ℝ := (s ^ 2 + t ^ 2 - rLo ^ 2) / (2 * s * t)
  set cHi : ℝ := (s ^ 2 + t ^ 2 - rHi ^ 2) / (2 * s * t)
  have hc_lt : cHi < cLo := by
    apply div_lt_div_of_pos_right _ (by positivity)
    dsimp [rLo, rHi]; nlinarith only [hs, hδA_pos]
  have hc_abs {ε : ℝ} (hε1 : |ε| = 1) :
      |(s ^ 2 + t ^ 2 - (s + ε * δ_A) ^ 2) / (2 * s * t)| < 1 / 2 := by
    have hnum : |s ^ 2 + t ^ 2 - (s + ε * δ_A) ^ 2| ≤ t ^ 2 + 2 * s * δ_A + δ_A ^ 2 := by
      have hsq : ε ^ 2 = 1 := by nlinarith only [sq_abs ε, hε1]
      rw [show s ^ 2 + t ^ 2 - (s + ε * δ_A) ^ 2 = (t ^ 2 - 2 * ε * s * δ_A) - δ_A ^ 2 by
        linear_combination -δ_A ^ 2 * hsq]
      calc |(t ^ 2 - 2 * ε * s * δ_A) - δ_A ^ 2|
          ≤ |t ^ 2 - 2 * ε * s * δ_A| + |δ_A ^ 2| := abs_sub _ _
        _ ≤ |t ^ 2| + |2 * ε * s * δ_A| + |δ_A ^ 2| := by
            linarith [abs_sub (t ^ 2) (2 * ε * s * δ_A)]
        _ = t ^ 2 + 2 * s * δ_A + δ_A ^ 2 := by
            rw [abs_of_nonneg (sq_nonneg t), abs_of_nonneg (sq_nonneg δ_A), abs_mul, abs_mul,
              abs_mul, abs_of_pos zero_lt_two, hε1, abs_of_pos hs, abs_of_pos hδA_pos]; ring
    have h2st : 0 < 2 * s * t := by positivity
    rw [abs_div, abs_of_pos h2st, div_lt_iff₀ h2st]
    have hsq_lt : δ_A ^ 2 < t ^ 2 := sq_lt_sq' (by linarith) hδA_lt_t
    have hmul : (t / s + δ_A / t) * (2 * s * t) < 1 / 2 * (2 * s * t) :=
      mul_lt_mul_of_pos_right hsum h2st
    have hlhs : (t / s + δ_A / t) * (2 * s * t) = 2 * t ^ 2 + 2 * s * δ_A := by
      field_simp [hs.ne', ht.ne']
    linarith only [hnum, hsq_lt, hmul, hlhs]
  have hcLo_abs : |cLo| < 1 / 2 := by
    simpa [cLo, rLo, sub_eq_add_neg] using hc_abs (ε := -1) (by norm_num)
  have hcHi_abs : |cHi| < 1 / 2 := by
    simpa [cHi, rHi] using hc_abs (ε := 1) (by norm_num)
  have harccos_half : Real.arccos (1 / 2 : ℝ) = Real.pi / 3 := by
    rw [← Real.cos_pi_div_three, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
  set φLo : ℝ := Real.arccos cLo; set φHi : ℝ := Real.arccos cHi
  have hφ_lo : Real.pi / 3 < φLo := by
    rw [← harccos_half]
    exact Real.arccos_lt_arccos (by linarith [(abs_lt.mp hcLo_abs).1]) (abs_lt.mp hcLo_abs).2
      (by norm_num)
  have hφ_le : φLo < φHi :=
    Real.arccos_lt_arccos (by linarith [(abs_lt.mp hcHi_abs).1]) hc_lt
      (by linarith [(abs_lt.mp hcLo_abs).2])
  have hφ_hi : φHi < 2 * Real.pi / 3 := by
    have hneg : Real.arccos (-(1 / 2 : ℝ)) = 2 * Real.pi / 3 := by
      rw [Real.arccos_neg, harccos_half]; ring
    rw [← hneg]
    exact Real.arccos_lt_arccos (by norm_num) (abs_lt.mp hcHi_abs).1
      (by linarith [(abs_lt.mp hcHi_abs).2])
  have hopp_arcs := opposite_domains_on_annulus_arcs (φLo := φLo) (φHi := φHi) hΩ hs ht h1 h2
    horth hx hw hε (by linarith [Real.pi_pos]) hfront (by linarith [Real.pi_pos])
    (by linarith [Real.pi_pos]) hstepB (by linarith) (by linarith)
  have hdist_φLo : dist (circlePt u t (θe + φLo)) x₀ = rLo := by
    rw [← sq_eq_sq₀ dist_nonneg hrLo_pos.le, dist_sq_circlePt_frame h1 h2 horth hx (hw φLo),
      Real.cos_arccos (by linarith [(abs_lt.mp hcLo_abs).1]) (by linarith [(abs_lt.mp hcLo_abs).2])]
    dsimp [cLo]; field_simp [hs.ne', ht.ne']; ring
  have hdist_φHi : dist (circlePt u t (θe + φHi)) x₀ = rHi := by
    rw [← sq_eq_sq₀ dist_nonneg hrHi_pos.le, dist_sq_circlePt_frame h1 h2 horth hx (hw φHi),
      Real.cos_arccos (by linarith [(abs_lt.mp hcHi_abs).1]) (by linarith [(abs_lt.mp hcHi_abs).2])]
    dsimp [cHi]; field_simp [hs.ne', ht.ne']; ring
  have hcont_d : ContinuousOn (fun φ ↦ dist (circlePt u t (θe + φ)) x₀) (Set.Icc φLo φHi) :=
    (((continuous_circlePt u t).comp
      (continuous_const.add continuous_id)).dist continuous_const).continuousOn
  obtain ⟨φ₁, hφ₁_Icc, hφ₁_eq⟩ := intermediate_value_Icc hφ_le.le hcont_d
    ⟨hdist_φLo.symm ▸ htstar_lo.le, hdist_φHi.symm ▸ htstar_hi.le⟩
  have hneg_Icc : -φ₁ ∈ Set.Icc (-φHi) (-φLo) := ⟨by linarith [hφ₁_Icc.2], by linarith [hφ₁_Icc.1]⟩
  exact ⟨φ₁, ⟨by linarith [hφ₁_Icc.1, Real.pi_pos], by linarith [hφ₁_Icc.2, Real.pi_pos]⟩, hφ₁_eq,
    hopp_arcs.elim (fun h ↦ Or.inl ⟨h.1 ⟨φ₁, hφ₁_Icc, rfl⟩, h.2 ⟨-φ₁, hneg_Icc, rfl⟩⟩)
      fun h ↦ Or.inr ⟨h.1 ⟨φ₁, hφ₁_Icc, rfl⟩, h.2 ⟨-φ₁, hneg_Icc, rfl⟩⟩⟩

private lemma stepD_angle_contradiction (hΩ : IsPlanarJordanDomain Ω) (hα₀ : 0 < α) (hC₀ : 0 < C₀)
    (hε : ∀ x ∈ frontier Ω, ∀ r, 0 < r → r ≤ r₀ → carlesonEpsilon Ω x r ≤ C₀ * r ^ α)
    {x₀ u q v vstar : Plane} {s₀ tstar C η : ℝ}
    (hx₀ : x₀ ∈ frontier Ω) (hs₀ : 0 < s₀) (hs₀_r₀ : s₀ ≤ r₀) (hC : 0 < C)
    (hη_pi6 : (2 * C₀ + 2 * Real.pi + Real.pi * C / C₀) * η ≤ Real.pi / 6)
    (hη_C₀ : (2 * C₀ + 2 * Real.pi + Real.pi * C / C₀) * η ≤ C₀)
    (hs₀_pow : ∀ {e : ℝ}, α / 16 ≤ e → s₀ ^ e ≤ η)
    (htstar_pos : 0 < tstar) (htstar_lt_s₀ : tstar < s₀)
    (hv : v ∈ Metric.sphere x₀ tstar ∩ frontier Ω)
    (hvstar : vstar ∈ Metric.sphere x₀ tstar ∩ frontier Ω)
    (hθ0_le : InnerProductGeometry.angle (q - x₀) (u - x₀) ≤ Real.pi / 2)
    (hθ0_gt : C₀ * s₀ ^ (α / 16) < InnerProductGeometry.angle (q - x₀) (u - x₀))
    (hθ1_lt : InnerProductGeometry.angle (u - x₀) (vstar - x₀) < 2 * Real.pi * s₀ ^ (3 * α / 16))
    (hθ2_lt : InnerProductGeometry.angle (q - x₀) (v - x₀) <
      (Real.pi * C / C₀) * s₀ ^ (7 * α / 16)) : False := by
  set θ := InnerProductGeometry.angle (v - x₀) (vstar - x₀)
  have hpiC : 0 < Real.pi * C / C₀ := by positivity
  have htstar_rpow : tstar ^ α < s₀ ^ α := Real.rpow_lt_rpow htstar_pos.le htstar_lt_s₀ hα₀
  have hθ_lt : θ < Real.pi - C₀ * tstar ^ α := by
    have htri : θ ≤ InnerProductGeometry.angle (q - x₀) (v - x₀) +
        InnerProductGeometry.angle (q - x₀) (u - x₀) +
        InnerProductGeometry.angle (u - x₀) (vstar - x₀) := by
      calc θ ≤ InnerProductGeometry.angle (v - x₀) (q - x₀) +
              InnerProductGeometry.angle (q - x₀) (vstar - x₀) :=
            InnerProductGeometry.angle_le_angle_add_angle _ _ _
        _ ≤ InnerProductGeometry.angle (v - x₀) (q - x₀) +
              (InnerProductGeometry.angle (q - x₀) (u - x₀) +
               InnerProductGeometry.angle (u - x₀) (vstar - x₀)) := by
            linarith [InnerProductGeometry.angle_le_angle_add_angle (q - x₀) (u - x₀) (vstar - x₀)]
        _ = _ := by rw [InnerProductGeometry.angle_comm (v - x₀) (q - x₀)]; ring
    have h1' : (Real.pi * C / C₀) * s₀ ^ (7 * α / 16) ≤ (Real.pi * C / C₀) * η :=
      mul_le_mul_of_nonneg_left (hs₀_pow (by linarith)) hpiC.le
    have h2' : 2 * Real.pi * s₀ ^ (3 * α / 16) ≤ 2 * Real.pi * η :=
      mul_le_mul_of_nonneg_left (hs₀_pow (by linarith)) (by positivity)
    have h3' : C₀ * tstar ^ α < C₀ * η :=
      mul_lt_mul_of_pos_left (htstar_rpow.trans_le (hs₀_pow (by linarith))) hC₀
    have h4' : 0 ≤ C₀ * η := mul_nonneg hC₀.le
      ((Real.rpow_pos_of_pos hs₀ (α / 16)).le.trans (hs₀_pow le_rfl))
    linarith [Real.pi_pos]
  have hθ_gt : 2 * C₀ * tstar ^ α < θ := by
    have htri : InnerProductGeometry.angle (q - x₀) (u - x₀) ≤
        InnerProductGeometry.angle (q - x₀) (v - x₀) + θ +
        InnerProductGeometry.angle (u - x₀) (vstar - x₀) := by
      calc InnerProductGeometry.angle (q - x₀) (u - x₀)
          ≤ InnerProductGeometry.angle (q - x₀) (v - x₀) +
              InnerProductGeometry.angle (v - x₀) (u - x₀) :=
            InnerProductGeometry.angle_le_angle_add_angle _ _ _
        _ ≤ InnerProductGeometry.angle (q - x₀) (v - x₀) +
              (θ + InnerProductGeometry.angle (vstar - x₀) (u - x₀)) := by
            linarith [InnerProductGeometry.angle_le_angle_add_angle (v - x₀) (vstar - x₀) (u - x₀)]
        _ = _ := by rw [InnerProductGeometry.angle_comm (vstar - x₀) (u - x₀)]; ring
    have hpos : 0 < s₀ ^ (α / 16) := Real.rpow_pos_of_pos hs₀ (α / 16)
    have h1' : 2 * Real.pi * s₀ ^ (3 * α / 16) ≤ 2 * Real.pi * (η * s₀ ^ (α / 16)) := by
      rw [show (3 * α / 16 : ℝ) = α / 8 + α / 16 by ring, Real.rpow_add hs₀]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hs₀_pow (by linarith)) hpos.le) (by positivity)
    have h2' : (Real.pi * C / C₀) * s₀ ^ (7 * α / 16) ≤
        (Real.pi * C / C₀) * (η * s₀ ^ (α / 16)) := by
      rw [show (7 * α / 16 : ℝ) = 3 * α / 8 + α / 16 by ring, Real.rpow_add hs₀]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hs₀_pow (by linarith)) hpos.le) hpiC.le
    have h3' : 2 * C₀ * tstar ^ α < 2 * C₀ * (η * s₀ ^ (α / 16)) := by
      refine mul_lt_mul_of_pos_left (htstar_rpow.trans_le ?_) (by positivity)
      have hpow : s₀ ^ α = s₀ ^ (15 * α / 16) * s₀ ^ (α / 16) := by
        rw [← Real.rpow_add hs₀]; congr 1; ring
      rw [hpow]
      exact mul_le_mul_of_nonneg_right (hs₀_pow (by linarith)) hpos.le
    have htot := mul_le_mul_of_nonneg_right hη_C₀ hpos.le
    linarith
  have hv_ne : v ≠ x₀ := fun h ↦ by
    have := mem_sphere.mp hv.1; rw [h, dist_self] at this; linarith
  have hvstar_ne : vstar ≠ x₀ := fun h ↦ by
    have := mem_sphere.mp hvstar.1; rw [h, dist_self] at this; linarith
  have htrap := trapped_boundary hΩ hε hx₀ htstar_pos (htstar_lt_s₀.le.trans hs₀_r₀) hv hvstar
  rw [toReal_hausdorffMeasure_shortestCircleArc htstar_pos.le hv_ne hvstar_ne,
    show tstar ^ (α + 1) = tstar ^ α * tstar by rw [Real.rpow_add htstar_pos, Real.rpow_one]]
    at htrap
  rcases htrap with ⟨_, hhi⟩ | ⟨hlo, _⟩
  · exact (mul_lt_mul_of_pos_right hθ_gt htstar_pos).not_ge (by linarith)
  · exact (mul_lt_mul_of_pos_right hθ_lt htstar_pos).not_ge (by linarith)

/-- Under Hölder decay $\varepsilon(x, r) \le C_0 r^\alpha$ ($\alpha > 0$) of Carleson's
$\varepsilon$-function on a planar Jordan domain, there exists $\rho_1 \in (0, r_0]$ such that for
every $x_0 \in \partial\Omega$, $0 < s_0 \le \rho_1$, and
$y \in \partial B(x_0, s_0) \cap \partial\Omega$, every boundary point
$u \in \partial\Omega \cap B(x_0, s_0)$ lies within distance $C_0 s_0^{\alpha/16 + 1}$ of the good
approximating line `lineThrough x₀ y`. -/
theorem frontier_infDist_goodApproxLine_le (hΩ : IsPlanarJordanDomain Ω) (hα₀ : 0 < α)
    (hC₀ : 0 < C₀) (hr₀ : 0 < r₀)
    (hε : ∀ x ∈ frontier Ω, ∀ r, 0 < r → r ≤ r₀ → carlesonEpsilon Ω x r ≤ C₀ * r ^ α) :
    ∃ ρ₁ > 0, ρ₁ ≤ r₀ ∧
      ∀ x₀ ∈ frontier Ω, ∀ s₀, 0 < s₀ → s₀ ≤ ρ₁ →
      ∀ y ∈ Metric.sphere x₀ s₀ ∩ frontier Ω,
      ∀ u ∈ frontier Ω ∩ Metric.ball x₀ s₀,
        Metric.infDist u (lineThrough x₀ y : Set Plane) ≤ C₀ * s₀ ^ (α / 16 + 1) := by
  obtain ⟨C, hC, ρ₀, hρ₀, hρ₀_le, hML1⟩ :=
    exists_frontier_ball_dist_lt_of_goodApproxLine hΩ hα₀ hC₀ hr₀ hε
  let K : ℝ := 2 + 2 * C₀ + 2 * Real.pi + 2 * C / C₀ + Real.pi * C / C₀
  have hK : 0 < K := by dsimp [K]; positivity
  have hpiC : 0 < Real.pi * C / C₀ := by positivity
  have h2C : 0 < 2 * C / C₀ := by positivity
  let m : ℝ := min (1 / 2) (min C₀ (Real.pi / 6))
  have hm : 0 < m := lt_min (by norm_num) (lt_min hC₀ (by positivity))
  let η : ℝ := min (1 / 4) (m / K)
  have hη : 0 < η := lt_min (by norm_num) (div_pos hm hK)
  have hKη : K * η ≤ m :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hK.le).trans_eq (mul_div_cancel₀ m hK.ne')
  let ρ₁ : ℝ := min ρ₀ (min 1 (η ^ (1 / (α / 16))))
  refine ⟨ρ₁, lt_min hρ₀ (lt_min zero_lt_one (Real.rpow_pos_of_pos hη _)),
    (min_le_left _ _).trans hρ₀_le, fun x₀ hx₀ s₀ hs₀ hs₀_le y hy u hu ↦ ?_⟩
  by_contra hfar; replace hfar : C₀ * s₀ ^ (α / 16 + 1) <
      Metric.infDist u (lineThrough x₀ y : Set Plane) := not_le.mp hfar
  have hs₀_ρ₀ : s₀ ≤ ρ₀ := hs₀_le.trans (min_le_left _ _)
  have hs₀_r₀ : s₀ ≤ r₀ := hs₀_ρ₀.trans hρ₀_le
  have hs₀_one : s₀ ≤ 1 := hs₀_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hs₀_pow {e : ℝ} (he : α / 16 ≤ e) : s₀ ^ e ≤ η :=
    (Real.rpow_le_rpow_of_exponent_ge hs₀ hs₀_one he).trans
      (rpow_le_of_le_rpow_inv hs₀ hη (by positivity)
        (hs₀_le.trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hKη_half : K * η ≤ 1 / 2 := hKη.trans (min_le_left _ _)
  have hKη_C₀ : K * η ≤ C₀ := hKη.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hKη_pi6 : K * η ≤ Real.pi / 6 := hKη.trans ((min_le_right _ _).trans (min_le_right _ _))
  -- Step A: radius s, midpoint v₀ on L_s, boundary point z, and radius t
  set s : ℝ := dist u x₀
  have hs_lo : C₀ * s₀ ^ (α / 16 + 1) < s :=
    hfar.trans_le (Metric.infDist_le_dist_of_mem (left_mem_lineThrough x₀ y))
  have hs_lt : s < s₀ := mem_ball.mp hu.2
  have hs_pos : 0 < s := lt_trans (by positivity) hs_lo
  have hux : u ≠ x₀ := fun h ↦ by linarith [show s = 0 by simp [s, h]]
  set r_u : ℝ := C₀ * s₀ ^ (α / 4 + 1)
  have hru_lt : r_u < s / 4 := by
    have h1 : s₀ ^ (α / 4 + 1) = s₀ ^ (3 * α / 16) * s₀ ^ (α / 16 + 1) := by
      rw [← Real.rpow_add hs₀]; congr 1; ring
    have h2 : s₀ ^ (3 * α / 16) ≤ 1 / 4 := (hs₀_pow (by linarith)).trans (min_le_left _ _)
    have hpos : 0 < C₀ * s₀ ^ (α / 16 + 1) := by positivity
    dsimp [r_u]; rw [h1]; nlinarith only [h2, hpos, hs_lo]
  let v₀ : Plane := u + (r_u / s) • (x₀ - u)
  have hv₀_Ls : v₀ ∈ (lineThrough x₀ u : Set Plane) :=
    mem_lineThrough_iff.mpr ⟨1 - r_u / s, by dsimp [v₀]; module⟩
  have hv₀_ball : v₀ ∈ Metric.ball x₀ s := by
    rw [mem_ball, dist_eq_norm, show v₀ - x₀ = (1 - r_u / s) • (u - x₀) by dsimp [v₀]; module,
      norm_smul, Real.norm_eq_abs, ← dist_eq_norm,
      abs_of_pos (sub_pos.mpr ((div_lt_one hs_pos).mpr (by linarith [hru_lt]))),
      sub_mul, one_mul, div_mul_cancel₀ _ hs_pos.ne']
    linarith [show 0 < r_u by positivity]
  obtain ⟨z, hz, hv₀z_s⟩ := hML1 x₀ hx₀ s hs_pos (hs_lt.le.trans hs₀_ρ₀) u
    ⟨mem_sphere.mpr rfl, hu.1⟩ v₀ ⟨hv₀_Ls, hv₀_ball⟩
  set δ_A : ℝ := C * s₀ ^ (α / 2 + 1)
  have hδA_pos : 0 < δ_A := by dsimp [δ_A]; positivity
  have hv₀z : dist v₀ z < δ_A := hv₀z_s.trans (mul_lt_mul_of_pos_left
    (Real.rpow_lt_rpow hs_pos.le hs_lt (by linarith)) hC)
  have hδA_le : δ_A ≤ r_u / 2 := by
    have hpow : s₀ ^ (α / 2 + 1) = s₀ ^ (α / 4) * s₀ ^ (α / 4 + 1) := by
      rw [← Real.rpow_add hs₀]; congr 1; ring
    have hCη : (2 * C / C₀) * η ≤ 1 := by
      have hK_ge : 2 * C / C₀ ≤ K := by dsimp [K]; linarith [Real.pi_pos, hC₀, hpiC]
      nlinarith only [hK_ge, hKη_half, hη]
    have hmul : C * s₀ ^ (α / 4) ≤ C₀ / 2 := by
      have h1 := mul_le_mul_of_nonneg_left (hs₀_pow (by linarith) : s₀ ^ (α / 4) ≤ η) hC.le
      have h2 := mul_le_mul_of_nonneg_left hCη hC₀.le
      field_simp [hC₀.ne'] at h2; linarith
    dsimp [δ_A, r_u]; rw [hpow]; nlinarith only [hmul, Real.rpow_pos_of_pos hs₀ (α / 4 + 1)]
  set t : ℝ := dist u z
  have hdist_uv₀ : dist u v₀ = r_u := by
    rw [dist_comm, dist_eq_norm, show v₀ - u = (r_u / s) • (x₀ - u) by dsimp [v₀]; abel,
      norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < r_u / s), ← dist_eq_norm,
      dist_comm, div_mul_cancel₀ _ hs_pos.ne']
  have ht_lo : (1 / 2) * r_u < t := by
    linarith [dist_triangle u z v₀, dist_comm z v₀, hdist_uv₀, hv₀z, hδA_le]
  have ht_hi : t < 2 * r_u := by
    linarith [dist_triangle u v₀ z, hdist_uv₀, hv₀z, hδA_le]
  have ht_pos : 0 < t := lt_trans (by positivity) ht_lo
  have ht_lt_s₀ : t < s₀ := by linarith
  have hz_S : z ∈ Metric.sphere u t ∩ frontier Ω := ⟨mem_sphere.mpr (dist_comm z u), hz.1⟩
  -- Step B: boundary points on ∂B(u, t) lie within angular distance δ_B of L_s
  set δ_B : ℝ := 2 * C₀ * t ^ α + (Real.pi * C / C₀) * s₀ ^ (α / 4)
  have hstepB := stepB_lineAngle_le hΩ hC₀ hε hu.1 hux hs₀ ht_pos (ht_lt_s₀.le.trans hs₀_r₀)
    hv₀_Ls hz_S hv₀z (by dsimp [r_u] at ht_lo; linarith) hC
  have ht_rpow : t ^ α < η :=
    (Real.rpow_lt_rpow ht_pos.le ht_lt_s₀ hα₀).trans_le (hs₀_pow (by linarith))
  have hδB_lt : δ_B < Real.pi / 6 := by
    have hK_gt : 2 * C₀ + Real.pi * C / C₀ < K := by dsimp [K]; linarith [Real.pi_pos, h2C]
    have h1 : δ_B ≤ (2 * C₀ + Real.pi * C / C₀) * η := by
      dsimp [δ_B]; nlinarith only [ht_rpow, hs₀_pow (by linarith : α / 16 ≤ α / 4), hC₀, hpiC]
    nlinarith only [hK_gt, h1, hKη_pi6, hη]
  have hct_lt : C₀ * t ^ α < Real.pi / 6 := by
    have hK_gt : C₀ < K := by dsimp [K]; linarith [Real.pi_pos, hC₀, h2C, hpiC]
    nlinarith only [hK_gt, ht_rpow, hKη_pi6, hη, hC₀]
  -- Step C+D setup: point q on L₀ ∩ ∂B(x₀, s), nearby v ∈ ∂Ω, radius t* = dist v x₀
  let e_y : Plane := s₀⁻¹ • (y - x₀)
  have hey_norm : ‖e_y‖ = 1 := by
    dsimp [e_y]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hs₀, ← dist_eq_norm,
      mem_sphere.mp hy.1, inv_mul_cancel₀ hs₀.ne']
  let q : Plane := if 0 ≤ ⟪u - x₀, e_y⟫ then x₀ + s • e_y else x₀ - s • e_y
  have hq_dist : dist q x₀ = s := by
    dsimp [q]; split_ifs
    · rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hey_norm, mul_one, Real.norm_eq_abs,
        abs_of_pos hs_pos]
    · rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, hey_norm, mul_one,
        Real.norm_eq_abs, abs_of_pos hs_pos]
  have hq_line : q ∈ (lineThrough x₀ y : Set Plane) := by
    dsimp [q, e_y]; split_ifs
    · exact mem_lineThrough_iff.mpr ⟨s * s₀⁻¹, by rw [smul_smul]⟩
    · exact mem_lineThrough_iff.mpr ⟨-(s * s₀⁻¹), by rw [neg_smul, smul_smul, sub_eq_add_neg]⟩
  have hq_ne : q ≠ x₀ := fun h ↦ by rw [h, dist_self] at hq_dist; linarith
  have hq_inner : 0 ≤ ⟪u - x₀, q - x₀⟫ := by
    dsimp [q]; split_ifs with h
    · rw [add_sub_cancel_left, real_inner_smul_right]; positivity
    · rw [sub_sub_cancel_left, inner_neg_right, real_inner_smul_right]
      nlinarith only [not_le.mp h, hs_pos]
  have hθ0_le : InnerProductGeometry.angle (q - x₀) (u - x₀) ≤ Real.pi / 2 := by
    by_contra hgt
    have hcos_neg := Real.cos_neg_of_pi_div_two_lt_of_lt (not_le.mp hgt)
      (by linarith [InnerProductGeometry.angle_le_pi (q - x₀) (u - x₀), Real.pi_pos])
    have hcos_nn : 0 ≤ Real.cos (InnerProductGeometry.angle (q - x₀) (u - x₀)) := by
      rw [InnerProductGeometry.cos_angle, real_inner_comm]; positivity
    linarith
  have hθ0_gt : C₀ * s₀ ^ (α / 16) < InnerProductGeometry.angle (q - x₀) (u - x₀) := by
    have hxy : x₀ ≠ y := fun h ↦ by
      have := mem_sphere.mp hy.1; rw [← h, dist_self] at this; linarith
    have hLy : IsAffineLine (lineThrough x₀ y) := isAffineLine_lineThrough hxy
    have hinf := infDist_eq_dist_mul_sin_lineAngle hLy (left_mem_lineThrough x₀ y) hux
    have hq_dir : q - x₀ ∈ (lineThrough x₀ y).direction := by
      obtain ⟨c, hc⟩ := mem_lineThrough_iff.mp hq_line
      rw [direction_lineThrough, hc, add_sub_cancel_left]
      exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _)
    have hang_eq : lineAngle (lineThrough x₀ u) (lineThrough x₀ y) =
        InnerProductGeometry.angle (q - x₀) (u - x₀) := by
      rw [lineAngle_eq_of_mem_direction (isAffineLine_lineThrough hux.symm) hLy
        (direction_lineThrough x₀ u ▸ Submodule.mem_span_singleton_self _) (sub_ne_zero.mpr hux)
        hq_dir (sub_ne_zero.mpr hq_ne), InnerProductGeometry.angle_comm, min_eq_left (by linarith)]
    rw [hang_eq] at hinf
    have hsin_nn : 0 ≤ Real.sin (InnerProductGeometry.angle (q - x₀) (u - x₀)) :=
      InnerProductGeometry.sin_angle_nonneg _ _
    have hpow : s₀ ^ (α / 16 + 1) = s₀ ^ (α / 16) * s₀ := by rw [Real.rpow_add hs₀, Real.rpow_one]
    have hsin_gt : C₀ * s₀ ^ (α / 16) <
        Real.sin (InnerProductGeometry.angle (q - x₀) (u - x₀)) := by
      rw [hinf, hpow] at hfar; nlinarith only [hfar, hsin_nn, hs_lt, hs₀]
    exact hsin_gt.trans_le (Real.sin_le (InnerProductGeometry.angle_nonneg _ _))
  obtain ⟨v, hv, hqv⟩ := hML1 x₀ hx₀ s₀ hs₀ hs₀_ρ₀ y hy q
    ⟨hq_line, by rw [mem_ball, hq_dist]; exact hs_lt⟩
  set tstar : ℝ := dist v x₀
  have htstar_lo : s - δ_A < tstar := by
    have htri := dist_triangle q v x₀; rw [hq_dist] at htri; linarith
  have htstar_hi : tstar < s + δ_A := by
    have htri := dist_triangle v q x₀; rw [dist_comm v q, hq_dist] at htri; linarith
  have htstar_gt_half : s / 2 < tstar := by linarith [htstar_lo, hδA_le, hru_lt]
  have htstar_pos : 0 < tstar := by linarith
  -- Apply Step C to locate opposite-domain points on ∂B(u, t) ∩ ∂B(x₀, t*)
  obtain ⟨θe, _, h1, h2, horth, hx_frame, hw_frame⟩ :=
    frame_from_sphere hs_pos (mem_sphere.mpr (dist_comm x₀ u))
  have hts_lt : t / s < 2 * η := by
    rw [div_lt_iff₀ hs_pos]
    have hpow : s₀ ^ (α / 4 + 1) = s₀ ^ (3 * α / 16) * s₀ ^ (α / 16 + 1) := by
      rw [← Real.rpow_add hs₀]; congr 1; ring
    have hpos : 0 < C₀ * s₀ ^ (α / 16 + 1) := by positivity
    calc t < 2 * (C₀ * (s₀ ^ (3 * α / 16) * s₀ ^ (α / 16 + 1))) := by
            dsimp [r_u] at ht_hi; rwa [hpow] at ht_hi
      _ ≤ 2 * (η * (C₀ * s₀ ^ (α / 16 + 1))) := by
            have h3 := hs₀_pow (by linarith : α / 16 ≤ 3 * α / 16); nlinarith only [h3, hpos]
      _ < 2 * η * s := by nlinarith only [hs_lo, hη]
  have hδAt_lt : δ_A / t < (2 * C / C₀) * η := by
    rw [div_lt_iff₀ ht_pos]
    have hpow : s₀ ^ (α / 2 + 1) = s₀ ^ (α / 4) * s₀ ^ (α / 4 + 1) := by
      rw [← Real.rpow_add hs₀]; congr 1; ring
    have hprod : (2 * C / C₀ * η) * ((1 / 2) * (C₀ * s₀ ^ (α / 4 + 1))) =
        C * (η * s₀ ^ (α / 4 + 1)) := by field_simp [hC₀.ne']
    have h4 := hs₀_pow (by linarith : α / 16 ≤ α / 4)
    have hpos1 : 0 < C * s₀ ^ (α / 4 + 1) := by positivity
    calc δ_A = C * (s₀ ^ (α / 4) * s₀ ^ (α / 4 + 1)) := by dsimp [δ_A]; rw [hpow]
      _ ≤ C * (η * s₀ ^ (α / 4 + 1)) := by nlinarith only [h4, hpos1]
      _ = (2 * C / C₀ * η) * ((1 / 2) * (C₀ * s₀ ^ (α / 4 + 1))) := hprod.symm
      _ < 2 * C / C₀ * η * t := by
            dsimp [r_u] at ht_lo; exact mul_lt_mul_of_pos_left ht_lo (by positivity)
  have hsum_ann : t / s + δ_A / t < 1 / 2 := by
    have hK_gt : 2 + 2 * C / C₀ < K := by dsimp [K]; linarith [Real.pi_pos, hC₀, hpiC]
    nlinarith only [hts_lt, hδAt_lt, hK_gt, hKη_half, hη]
  obtain ⟨φ₁, hφ₁, hφ₁_eq, hopp_pts⟩ := stepC_opposite_tstar_pts hΩ hs_pos ht_pos hδA_pos
    (by linarith [hδA_le, hru_lt]) (by linarith [hδA_le, ht_lo]) h1 h2 horth hx_frame (hw_frame t)
    (hε u hu.1 t ht_pos (ht_lt_s₀.le.trans hs₀_r₀)) hct_lt ⟨z, hz_S⟩ hδB_lt hstepB hsum_ann
    htstar_lo htstar_hi
  obtain ⟨vstar, hvstar, hθ1_le⟩ := exists_vstar_on_sphere_tstar hΩ hs_pos ht_pos
    (by linarith [ht_hi, hru_lt]) htstar_pos h1 h2 horth hx_frame (hw_frame t) hφ₁.1 hφ₁.2
    hφ₁_eq hopp_pts
  -- Step D angle bounds and contradiction with trapped_boundary at (x₀, t*)
  have hθ1_lt : InnerProductGeometry.angle (u - x₀) (vstar - x₀) <
      2 * Real.pi * s₀ ^ (3 * α / 16) := by
    have h1' : t / tstar < 4 * s₀ ^ (3 * α / 16) := by
      rw [div_lt_iff₀ htstar_pos]
      have hpow : s₀ ^ (α / 4 + 1) = s₀ ^ (3 * α / 16) * s₀ ^ (α / 16 + 1) := by
        rw [← Real.rpow_add hs₀]; congr 1; ring
      have hpos : 0 < s₀ ^ (3 * α / 16) := by positivity
      dsimp [r_u] at ht_hi; rw [hpow] at ht_hi
      nlinarith only [ht_hi, hs_lo, htstar_gt_half, hpos]
    exact hθ1_le.trans_lt (by nlinarith only [h1', Real.pi_pos])
  have hθ2_lt : InnerProductGeometry.angle (q - x₀) (v - x₀) <
      (Real.pi * C / C₀) * s₀ ^ (7 * α / 16) := by
    have hlt := angle_lt_of_dist_lt hs_pos htstar_pos hq_dist rfl hqv (by linarith [hδA_le, hru_lt])
    have h1' : δ_A / tstar < (2 * C / C₀) * s₀ ^ (7 * α / 16) := by
      rw [div_lt_iff₀ htstar_pos]
      have hpow : s₀ ^ (α / 2 + 1) = s₀ ^ (7 * α / 16) * s₀ ^ (α / 16 + 1) := by
        rw [← Real.rpow_add hs₀]; congr 1; ring
      have hprod : (2 * C / C₀) * s₀ ^ (7 * α / 16) * ((1 / 2) * C₀ * s₀ ^ (α / 16 + 1)) =
          C * s₀ ^ (α / 2 + 1) := by rw [hpow]; field_simp [hC₀.ne']
      have hpos : 0 < (2 * C / C₀) * s₀ ^ (7 * α / 16) := by positivity
      dsimp [δ_A]; nlinarith only [hprod, hpos, hs_lo, htstar_gt_half]
    exact hlt.trans (by
      have hm := mul_lt_mul_of_pos_left h1' (show 0 < Real.pi / 2 by positivity)
      have hrhs : Real.pi / 2 * (2 * C / C₀ * s₀ ^ (7 * α / 16)) =
          (Real.pi * C / C₀) * s₀ ^ (7 * α / 16) := by ring
      linarith)
  have hK_ge : 2 * C₀ + 2 * Real.pi + Real.pi * C / C₀ ≤ K := by dsimp [K]; linarith [h2C]
  exact stepD_angle_contradiction hΩ hα₀ hC₀ hε hx₀ hs₀ hs₀_r₀ hC
    ((mul_le_mul_of_nonneg_right hK_ge hη.le).trans hKη_pi6)
    ((mul_le_mul_of_nonneg_right hK_ge hη.le).trans hKη_C₀)
    hs₀_pow htstar_pos (mem_ball.mp hv.2) ⟨mem_sphere.mpr rfl, hv.1⟩ hvstar
    hθ0_le hθ0_gt hθ1_lt hθ2_lt

/-! ### 3. Main Lemma 2 and vanishing Reifenberg-flatness -/

/-- Under Hölder decay $\varepsilon(x, r) \le C_0 r^\alpha$ ($\alpha > 0$) of Carleson's
$\varepsilon$-function on a planar Jordan domain, there exist $C > 0$ and $\rho_1 \in (0, r_0]$
such that $\beta(x_0, r) \le C r^{\alpha/16}$ for all $x_0 \in \partial\Omega$ and
$0 < r \le \rho_1$. -/
theorem main_lemma_2 (hΩ : IsPlanarJordanDomain Ω) (hα₀ : 0 < α) (hC₀ : 0 < C₀) (hr₀ : 0 < r₀)
    (hε : ∀ x ∈ frontier Ω, ∀ r, 0 < r → r ≤ r₀ → carlesonEpsilon Ω x r ≤ C₀ * r ^ α) :
    ∃ C > 0, ∃ ρ₁ > 0, ρ₁ ≤ r₀ ∧
      ∀ x₀ ∈ frontier Ω, ∀ r, 0 < r → r ≤ ρ₁ →
        jonesBeta (frontier Ω) x₀ r ≤ C * r ^ (α / 16) := by
  obtain ⟨ρ₂, hρ₂, hρ₂_le, hstrip⟩ := frontier_infDist_goodApproxLine_le hΩ hα₀ hC₀ hr₀ hε
  let ρ₁ : ℝ := min ρ₂ ((Real.pi / (2 * C₀)) ^ (1 / α))
  refine ⟨C₀, hC₀, ρ₁, lt_min hρ₂ (Real.rpow_pos_of_pos (by positivity) _),
    (min_le_left _ _).trans hρ₂_le, fun x₀ hx₀ r hr hr_le ↦ ?_⟩
  have hsmall : C₀ * r ^ α < Real.pi := by
    have hmul : C₀ * r ^ α ≤ Real.pi / 2 :=
      (mul_le_mul_of_nonneg_left (rpow_le_of_le_rpow_inv hr (by positivity) hα₀
        (hr_le.trans (min_le_right _ _))) hC₀.le).trans_eq (by field_simp)
    linarith [Real.pi_pos]
  obtain ⟨y, hy⟩ := exists_sphere_inter_frontier_of_carlesonEpsilon_lt_pi hΩ hr
    (hε x₀ hx₀ r hr (hr_le.trans ((min_le_left _ _).trans hρ₂_le))) hsmall
  have hxy : x₀ ≠ y := fun h ↦ by
    have := mem_sphere.mp hy.1; rw [← h, dist_self] at this; linarith
  have hle := jonesBeta_le_of_affineLine (Γ := frontier Ω) (L := lineThrough x₀ y)
    (B := C₀ * r ^ (α / 16 + 1)) hr (by positivity) (isAffineLine_lineThrough hxy)
    ⟨x₀, left_mem_lineThrough x₀ y, mem_ball_self hr⟩
    (fun u hu ↦ hstrip x₀ hx₀ r hr (hr_le.trans (min_le_left _ _)) y hy u hu)
  exact hle.trans_eq (by rw [Real.rpow_add hr, Real.rpow_one]; field_simp [hr.ne'])

private lemma infDist_lineThrough_inter_ball_le {x₀ y u : Plane} {r : ℝ} (hr : 0 < r)
    (hy : y ∈ Metric.sphere x₀ r) (hu : u ∈ Metric.ball x₀ r) :
    Metric.infDist u ((lineThrough x₀ y : Set Plane) ∩ Metric.ball x₀ r) ≤
      Metric.infDist u (lineThrough x₀ y : Set Plane) := by
  let e : Plane := r⁻¹ • (y - x₀)
  have he_norm : ‖e‖ = 1 := by
    dsimp [e]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr, ← dist_eq_norm,
      mem_sphere.mp hy, inv_mul_cancel₀ hr.ne']
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he_norm, one_pow]
  let c₀ : ℝ := ⟪u - x₀, e⟫
  let q₀ : Plane := x₀ + c₀ • e
  have hq₀L : q₀ ∈ (lineThrough x₀ y : Set Plane) :=
    mem_lineThrough_iff.mpr ⟨c₀ * r⁻¹, by dsimp [q₀, e]; rw [smul_smul]⟩
  have hq₀B : q₀ ∈ Metric.ball x₀ r := by
    rw [mem_ball, dist_eq_norm, show q₀ - x₀ = c₀ • e by dsimp [q₀]; abel, norm_smul, he_norm,
      mul_one, Real.norm_eq_abs]
    have hcs := abs_real_inner_le_norm (u - x₀) e
    rw [he_norm, mul_one, ← dist_eq_norm] at hcs
    exact hcs.trans_lt (mem_ball.mp hu)
  have horth : ⟪u - q₀, e⟫ = 0 := by
    rw [show u - q₀ = (u - x₀) - c₀ • e by dsimp [q₀]; abel, inner_sub_left, real_inner_smul_left,
      hee, mul_one]; dsimp [c₀]; ring
  refine (Metric.infDist_le_dist_of_mem
      (s := (lineThrough x₀ y : Set Plane) ∩ Metric.ball x₀ r) ⟨hq₀L, hq₀B⟩).trans
    ((Metric.le_infDist ⟨x₀, left_mem_lineThrough x₀ y⟩).mpr fun q hq ↦ ?_)
  obtain ⟨c, rfl⟩ := mem_lineThrough_iff.mp hq
  have hy_sub : y - x₀ = r • e := by
    dsimp [e]; rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  rw [dist_eq_norm, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    show u - (x₀ + c • (y - x₀)) = (u - q₀) + (c₀ - c * r) • e by
      rw [hy_sub]; dsimp [q₀]; module,
    norm_add_pow_two_real, real_inner_smul_right, horth, mul_zero, mul_zero, add_zero]
  linarith [sq_nonneg ‖(c₀ - c * r) • e‖]

/-- Vanishing Reifenberg-flatness of $\partial\Omega$ under Hölder decay
$\varepsilon(x, r) \le C_0 r^\alpha$ ($\alpha > 0$), combining directed-excess and strip
containment on the same good approximating line. -/
theorem isVanishingReifenbergFlat_of_carlesonEpsilon_decay (hΩ : IsPlanarJordanDomain Ω)
    (hα₀ : 0 < α) (hC₀ : 0 < C₀) (hr₀ : 0 < r₀)
    (hε : ∀ x ∈ frontier Ω, ∀ r, 0 < r → r ≤ r₀ → carlesonEpsilon Ω x r ≤ C₀ * r ^ α) :
    IsVanishingReifenbergFlat (frontier Ω) := by
  obtain ⟨C₁, hC₁, ρ₀, hρ₀, hρ₀_le, hML1⟩ := main_lemma_1_of_goodApproxLine hΩ hα₀ hC₀ hr₀ hε
  obtain ⟨ρ₁, hρ₁, _, hstrip⟩ := frontier_infDist_goodApproxLine_le hΩ hα₀ hC₀ hr₀ hε
  rw [isVanishingReifenbergFlat_def]
  refine ⟨isClosed_frontier, fun K hK _ δ hδ ↦ ?_⟩
  let r_K : ℝ := min (min ρ₀ ρ₁)
    (min 1 (min ((Real.pi / (2 * C₀)) ^ (1 / α)) ((δ / (C₀ + C₁)) ^ (1 / (α / 16)))))
  refine ⟨r_K, lt_min (lt_min hρ₀ hρ₁) (lt_min zero_lt_one
    (lt_min (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos (by positivity) _))),
    fun x hx r hr hr_le ↦ ?_⟩
  have hr_ρ₀ : r ≤ ρ₀ := hr_le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hr_ρ₁ : r ≤ ρ₁ := hr_le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hr_one : r ≤ 1 := hr_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hsmall : C₀ * r ^ α < Real.pi := by
    have hmul : C₀ * r ^ α ≤ Real.pi / 2 :=
      (mul_le_mul_of_nonneg_left (rpow_le_of_le_rpow_inv hr (by positivity) hα₀
        (hr_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
        hC₀.le).trans_eq (by field_simp)
    linarith [Real.pi_pos]
  obtain ⟨y, hy⟩ := exists_sphere_inter_frontier_of_carlesonEpsilon_lt_pi hΩ hr
    (hε x (hK hx) r hr (hr_ρ₀.trans hρ₀_le)) hsmall
  have hxy : x ≠ y := fun h ↦ by
    have := mem_sphere.mp hy.1; rw [← h, dist_self] at this; linarith
  let L₀ : AffineSubspace ℝ Plane := lineThrough x y
  have hV : Module.finrank ℝ L₀.direction = 1 := isAffineLine_iff.mp (isAffineLine_lineThrough hxy)
  have hmk : AffineSubspace.mk' x L₀.direction = L₀ :=
    AffineSubspace.mk'_eq (left_mem_lineThrough x y)
  have hd1 : directedExcess (frontier Ω ∩ Metric.ball x r) ((L₀ : Set Plane) ∩ Metric.ball x r) ≤
      C₀ * r ^ (α / 16 + 1) :=
    directedExcess_le (by positivity) fun u hu ↦
      (infDist_lineThrough_inter_ball_le hr hy.1 hu.2).trans
        (hstrip x (hK hx) r hr hr_ρ₁ y hy u hu)
  have hd2 : directedExcess ((L₀ : Set Plane) ∩ Metric.ball x r) (frontier Ω ∩ Metric.ball x r) ≤
      C₁ * r ^ (α / 2 + 1) := (hML1 x (hK hx) r hr hr_ρ₀ y hy).le
  have hβ_le := bilateralBeta_le_of_submodule (Γ := frontier Ω) (x := x) hr.le hV
  rw [hmk, bilateralExcess_def] at hβ_le
  have hrpow_cmp : r ^ (α / 2) ≤ r ^ (α / 16) :=
    Real.rpow_le_rpow_of_exponent_ge hr hr_one (by linarith)
  have hrpow_δ : r ^ (α / 16) ≤ δ / (C₀ + C₁) :=
    rpow_le_of_le_rpow_inv hr (by positivity) (by positivity)
      (hr_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  calc bilateralBeta (frontier Ω) x r
      ≤ r⁻¹ * (C₀ * r ^ (α / 16 + 1) + C₁ * r ^ (α / 2 + 1)) :=
        hβ_le.trans (mul_le_mul_of_nonneg_left (add_le_add hd1 hd2) (inv_nonneg.mpr hr.le))
    _ = C₀ * r ^ (α / 16) + C₁ * r ^ (α / 2) := by
        rw [Real.rpow_add hr, Real.rpow_add hr, Real.rpow_one]; field_simp [hr.ne']
    _ ≤ (C₀ + C₁) * r ^ (α / 16) := by nlinarith
    _ ≤ (C₀ + C₁) * (δ / (C₀ + C₁)) := mul_le_mul_of_nonneg_left hrpow_δ (by positivity)
    _ = δ := mul_div_cancel₀ δ (by positivity)

/-! ### 4. Main Regularity Theorem and intended-domain non-vacuity -/

private lemma jonesBeta_le_one (Γ : Set Plane) (x : Plane) {r : ℝ} (hr : 0 < r) :
    jonesBeta Γ x r ≤ 1 := by
  let y : Plane := circlePt x r 0
  have hxy : x ≠ y := fun h ↦ by
    have hd : dist y x = r := mem_sphere.mp (circlePt_mem_sphere x hr.le 0)
    rw [← h, dist_self] at hd; linarith
  have hle := jonesBeta_le_of_affineLine (Γ := Γ) (L := lineThrough x y) (B := r) hr hr.le
    (isAffineLine_lineThrough hxy) ⟨x, left_mem_lineThrough x y, mem_ball_self hr⟩
    fun u hu ↦
      (Metric.infDist_le_dist_of_mem (left_mem_lineThrough x y)).trans (mem_ball.mp hu.2).le
  exact hle.trans_eq (inv_mul_cancel₀ hr.ne')

/-- If $\Omega \subseteq \mathbb{R}^2$ is a planar Jordan domain satisfying
$\varepsilon(x, r) \le C_0 r^\alpha$ for some $\alpha \in (0, 1)$, $C_0 > 0$, $r_0 > 0$ and all
$x \in \partial\Omega$, $0 < r \le r_0$, then $\partial\Omega$ is a $C^{1,\alpha/16}$
1-dimensional submanifold of $\mathbb{R}^2$. -/
theorem main_theorem_explicit (hΩ : IsPlanarJordanDomain Ω) (hα₀ : 0 < α) (hα₁ : α < 1)
    (hC₀ : 0 < C₀) (hr₀ : 0 < r₀)
    (hε : ∀ x ∈ frontier Ω, ∀ r, 0 < r → r ≤ r₀ → carlesonEpsilon Ω x r ≤ C₀ * r ^ α) :
    IsC1HolderSubmanifoldOne (α / 16) (frontier Ω) := by
  have hRF := isVanishingReifenbergFlat_of_carlesonEpsilon_decay hΩ hα₀ hC₀ hr₀ hε
  obtain ⟨C, _, ρ₁, hρ₁, _, hβ_small⟩ := main_lemma_2 hΩ hα₀ hC₀ hr₀ hε
  refine isC1HolderSubmanifoldOne_of_vanishingReifenbergFlat_jonesBeta (by positivity)
    (by linarith) hRF fun K hK _ ↦ ⟨max C (1 / ρ₁ ^ (α / 16)), fun x hx r hr _ ↦ ?_⟩
  rcases le_or_gt r ρ₁ with hle | hgt
  · exact (hβ_small x (hK hx) r hr hle).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · have hpow : ρ₁ ^ (α / 16) < r ^ (α / 16) := Real.rpow_lt_rpow hρ₁.le hgt (by positivity)
    have h1 : (1 : ℝ) ≤ (1 / ρ₁ ^ (α / 16)) * r ^ (α / 16) := by
      have hpos : 0 < ρ₁ ^ (α / 16) := by positivity
      rw [one_div_mul_eq_div, one_le_div hpos]; exact hpow.le
    exact (jonesBeta_le_one (frontier Ω) x hr).trans
      (h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))

/-- If $\Omega \subseteq \mathbb{R}^2$ is a planar Jordan domain satisfying
$\varepsilon(x, r) \le C_0 r^\alpha$ for $\alpha \in (0, 1)$, $C_0 > 0$, $r_0 > 0$ and all
$x \in \partial\Omega$, $0 < r \le r_0$, then there exists $\beta \in (0, 1]$ (namely
$\beta = \alpha / 16$) such that $\partial\Omega$ is a $C^{1,\beta}$ 1-dimensional submanifold of
$\mathbb{R}^2$. -/
theorem main_theorem (hΩ : IsPlanarJordanDomain Ω) (hα₀ : 0 < α) (hα₁ : α < 1)
    (hC₀ : 0 < C₀) (hr₀ : 0 < r₀)
    (hε : ∀ x ∈ frontier Ω, ∀ r, 0 < r → r ≤ r₀ → carlesonEpsilon Ω x r ≤ C₀ * r ^ α) :
    ∃ β : ℝ, 0 < β ∧ β ≤ 1 ∧ IsC1HolderSubmanifoldOne β (frontier Ω) :=
  ⟨α / 16, by positivity, by linarith, main_theorem_explicit hΩ hα₀ hα₁ hC₀ hr₀ hε⟩

/-- The open unit disk $B(0, 1) \subseteq \mathbb{R}^2$ satisfies all hypotheses of
`main_theorem_explicit` and `main_theorem` with $\alpha = 1 / 2$, $C_0 = 2$, and $r_0 = 1$,
yielding $C^{1, 1/32}$ 1-dimensional submanifold regularity of the unit circle
$\partial B(0, 1)$. -/
theorem unitBall_main_theorem_nonvacuity :
    IsPlanarJordanDomain (Metric.ball (0 : Plane) 1) ∧
      (∀ x ∈ frontier (Metric.ball (0 : Plane) 1), ∀ r, 0 < r → r ≤ 1 →
        carlesonEpsilon (Metric.ball (0 : Plane) 1) x r ≤ 2 * r ^ (1 / 2 : ℝ)) ∧
      IsC1HolderSubmanifoldOne (1 / 32 : ℝ) (frontier (Metric.ball (0 : Plane) 1)) := by
  obtain ⟨hΩ, hε⟩ := unitBall_carlesonEpsilon_decay (α := 1 / 2) (by norm_num) (by norm_num)
  refine ⟨hΩ, hε, ?_⟩
  have hreg := main_theorem_explicit hΩ (α := 1 / 2) (C₀ := 2) (r₀ := 1)
    (by norm_num) (by norm_num) (by norm_num) zero_lt_one hε
  norm_num at hreg
  exact hreg

end Papers.arxiv_2410_18422
