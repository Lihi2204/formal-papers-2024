module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael López, "Differential geometry of
   curves in dual space", arXiv:2411.19494, https://arxiv.org/abs/2411.19494. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.DifferentialGeometry.FundamentalTheorem
public import Papers.arxiv_2411_19494.DualSpace

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Dual Frenet–Serret Frame and Frenet–Serret Equations

Formalizes Section 2 of Rafael López, *Differential geometry of curves in dual space*
(`arXiv:2411.19494v1`, `curves-dual-space.tex`, lines 231–250): dual curvature, principal dual
normal, dual binormal, dual torsion, orthonormality of the dual Frenet frame, and the dual
Frenet–Serret equations (`\eqref{ef}`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2411_19494.dualCurvature`, `Papers.arxiv_2411_19494.dualNormal`,
  `Papers.arxiv_2411_19494.dualBinormal`, `Papers.arxiv_2411_19494.dualTorsion`.
- `Papers.arxiv_2411_19494.fst_dualCurvature`,
  `Papers.arxiv_2411_19494.isUnit_dualCurvature_iff`,
  `Papers.arxiv_2411_19494.dualCurvature_smul_dualNormal`.
- `Papers.arxiv_2411_19494.dualInner_dualTangent_self`,
  `Papers.arxiv_2411_19494.dualInner_dualNormal_self`,
  `Papers.arxiv_2411_19494.dualInner_dualBinormal_self`,
  `Papers.arxiv_2411_19494.dualInner_dualTangent_dualNormal`,
  `Papers.arxiv_2411_19494.dualInner_dualTangent_dualBinormal`,
  `Papers.arxiv_2411_19494.dualInner_dualNormal_dualBinormal`.
- `Papers.arxiv_2411_19494.deriv_dualTangent`, `Papers.arxiv_2411_19494.deriv_dualNormal`,
  `Papers.arxiv_2411_19494.deriv_dualBinormal`, `Papers.arxiv_2411_19494.dual_frenet_equations`.

## Source correspondence

- Section 2 (`arXiv:2411.19494v1`, `curves-dual-space.tex`, lines 231–250): `dualNormal`,
  `dualCurvature`, `dualBinormal`, `dualTorsion`, frame orthonormality, and
  `dual_frenet_equations` (`\eqref{ef}`).

## Formalization Notes

None.
-/

public section

open Filter InnerProductGeometry Matrix Set Topology WithLp
open scoped ContDiff DualNumber EuclideanSpace Matrix RealInnerProductSpace

namespace Papers.arxiv_2411_19494

/-! ### 1. Dual Number Calculus, Dual Orthonormal Frames & Intrinsic Definitions -/

private lemma hasDerivAt_dualNumber_iff {f g : ℝ → ℝ} {f' g' t : ℝ} :
    HasDerivAt (fun s ↦ (TrivSqZeroExt.inl (f s) + TrivSqZeroExt.inr (g s) : DualNumber ℝ))
      (TrivSqZeroExt.inl f' + TrivSqZeroExt.inr g') t ↔
      HasDerivAt f f' t ∧ HasDerivAt g g' t := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hf, hg⟩ ↦ ?_⟩
  · simpa [Function.comp_def] using (TrivSqZeroExt.fstCLM ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h
  · simpa [Function.comp_def] using (TrivSqZeroExt.sndCLM ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h
  · have h1 : HasDerivAt (fun s ↦ (TrivSqZeroExt.inl (f s) : DualNumber ℝ))
        (TrivSqZeroExt.inl f') t := by
      simpa [Function.comp_def] using (TrivSqZeroExt.inlCLM ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hf
    have h2 : HasDerivAt (fun s ↦ (TrivSqZeroExt.inr (g s) : DualNumber ℝ))
        (TrivSqZeroExt.inr g') t := by
      simpa [Function.comp_def] using (TrivSqZeroExt.inrCLM ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hg
    exact h1.add h2

private lemma differentiableAt_dualNumber_inv {z : ℝ → DualNumber ℝ} {s : ℝ}
    (hz : DifferentiableAt ℝ z s) (hre : (z s).fst ≠ 0) :
    DifferentiableAt ℝ (fun t ↦ (z t)⁻¹) s := by
  have hf : DifferentiableAt ℝ (fun t ↦ (z t).fst) s := by
    simpa [Function.comp_def] using (TrivSqZeroExt.fstCLM ℝ ℝ).differentiableAt.comp s hz
  have hs : DifferentiableAt ℝ (fun t ↦ (z t).snd) s := by
    simpa [Function.comp_def] using (TrivSqZeroExt.sndCLM ℝ ℝ).differentiableAt.comp s hz
  have h1 := hf.inv hre
  have h2 := ((h1.mul hs).mul h1).neg
  rw [show (fun t ↦ (z t)⁻¹) = fun t ↦ TrivSqZeroExt.inl (z t).fst⁻¹ +
      TrivSqZeroExt.inr (-((z t).fst⁻¹ * (z t).snd * (z t).fst⁻¹)) from
    funext fun t ↦ by ext <;> simp [smul_eq_mul]]
  exact (hasDerivAt_dualNumber_iff.mpr ⟨h1.hasDerivAt, h2.hasDerivAt⟩).differentiableAt

private lemma differentiableAt_dualSmul {n : ℕ} {z : ℝ → DualNumber ℝ} {v : ℝ → DualSpace n}
    {s : ℝ} (hz : DifferentiableAt ℝ z s) (hv : DifferentiableAt ℝ v s) :
    DifferentiableAt ℝ (fun t ↦ z t • v t) s := by
  have hfst : DifferentiableAt ℝ (fun t ↦ (z t).fst) s := by
    simpa [Function.comp_def] using (TrivSqZeroExt.fstCLM ℝ ℝ).differentiableAt.comp s hz
  have hsnd : DifferentiableAt ℝ (fun t ↦ (z t).snd) s := by
    simpa [Function.comp_def] using (TrivSqZeroExt.sndCLM ℝ ℝ).differentiableAt.comp s hz
  obtain ⟨hv1, hv2⟩ := differentiableAt_dualCurve_iff.mp hv
  rw [differentiableAt_dualCurve_iff,
    show realPartCurve (fun t ↦ z t • v t) = fun t ↦ (z t).fst • realPartCurve v t from
      funext fun t ↦ by
        conv_lhs => rw [realPartCurve_def, ← dualVec_realPartCurve_dualPartCurve v t,
          dualVec_dual_smul, realPartVec_dualVec],
    show dualPartCurve (fun t ↦ z t • v t) =
        fun t ↦ (z t).fst • dualPartCurve v t + (z t).snd • realPartCurve v t from
      funext fun t ↦ by
        conv_lhs => rw [dualPartCurve_def, ← dualVec_realPartCurve_dualPartCurve v t,
          dualVec_dual_smul, dualPartVec_dualVec]]
  exact ⟨hfst.smul hv1, (hfst.smul hv2).add (hsnd.smul hv1)⟩

private lemma dualNumber_inv_eq {a b : ℝ} (ha : a ≠ 0) :
    (TrivSqZeroExt.inl a + TrivSqZeroExt.inr b : DualNumber ℝ)⁻¹ =
      TrivSqZeroExt.inl a⁻¹ + TrivSqZeroExt.inr (-(b / a ^ 2)) := by
  ext <;> simp [smul_eq_mul]; field_simp [ha]

private lemma dualNumber_real_smul_inv_smul {n : ℕ} {c : ℝ} (hc : c ≠ 0)
    (z : DualNumber ℝ) (w : DualSpace n) :
    (c • z)⁻¹ • (c • w) = z⁻¹ • w := by
  ext i
  · simp only [Pi.smul_apply, smul_eq_mul, Algebra.mul_smul_comm, TrivSqZeroExt.fst_smul,
      TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inv, _root_.mul_inv_rev]
    rw [mul_assoc, mul_left_comm, mul_inv_cancel_left₀ hc]
  · simp [smul_eq_mul]; field_simp [hc]

private lemma dualInner_cross3_self_eq_one {u v : DualSpace 3}
    (huu : dualInner u u = 1) (hvv : dualInner v v = 1) (huv : dualInner u v = 0) :
    dualInner (u ⨯₃ v) (u ⨯₃ v) = 1 := by
  rw [dualInner_def, cross_dot_cross, ← dualInner_def, ← dualInner_def, ← dualInner_def,
    ← dualInner_def, dualInner_comm v u, huu, hvv, huv]; ring

private lemma isRightHandedFrame3_realPart {u v : DualSpace 3}
    (huu : dualInner u u = 1) (hvv : dualInner v v = 1) (huv : dualInner u v = 0) :
    IsRightHandedFrame3 (realPartVec u) (realPartVec v) (realPartVec (u ⨯₃ v)) := by
  rw [isRightHandedFrame3_iff]
  refine ⟨(norm_realPartVec_and_inner_eq_zero_of_dualInner_self_eq_one.mp huu).1,
    (norm_realPartVec_and_inner_eq_zero_of_dualInner_self_eq_one.mp hvv).1,
    by simpa using congrArg TrivSqZeroExt.fst huv, ?_⟩
  rw [← dualVec_realPartVec_dualPartVec u, ← dualVec_realPartVec_dualPartVec v,
    crossProduct_dualVec, realPartVec_dualVec, realPartVec_dualVec, realPartVec_dualVec]

private lemma eq_dualInner_smul_add_dual3 {u v : DualSpace 3}
    (huu : dualInner u u = 1) (hvv : dualInner v v = 1) (huv : dualInner u v = 0)
    (z : DualSpace 3) :
    z = dualInner z u • u + dualInner z v • v + dualInner z (u ⨯₃ v) • (u ⨯₃ v) := by
  let w : DualSpace 3 := u ⨯₃ v
  let r : DualSpace 3 := z - (dualInner z u • u + dualInner z v • v + dualInner z w • w)
  have hww : dualInner w w = 1 := dualInner_cross3_self_eq_one huu hvv huv
  have huw : dualInner u w = 0 := by rw [dualInner_def, dot_self_cross]
  have hvw : dualInner v w = 0 := by rw [dualInner_def, dot_cross_self]
  have hru : dualInner r u = 0 := by
    simp only [r, dualInner_sub_left, dualInner_add_left, dualInner_smul_left, huu,
      dualInner_comm v u, huv, dualInner_comm w u, huw]; ring
  have hrv : dualInner r v = 0 := by
    simp only [r, dualInner_sub_left, dualInner_add_left, dualInner_smul_left, huv, hvv,
      dualInner_comm w v, hvw]; ring
  have hrw : dualInner r w = 0 := by
    simp only [r, dualInner_sub_left, dualInner_add_left, dualInner_smul_left, huw, hvw, hww]; ring
  have hf := isRightHandedFrame3_realPart huu hvv huv
  have fst0 {a : DualSpace 3} (ha : dualInner r a = 0) : ⟪realPartVec a, realPartVec r⟫ = 0 := by
    rw [real_inner_comm]; simpa using congrArg TrivSqZeroExt.fst ha
  have hr0 : realPartVec r = 0 := by
    rw [hf.eq_inner_smul_add (realPartVec r), fst0 hru, fst0 hrv, fst0 hrw]; simp
  have snd0 {a : DualSpace 3} (ha : dualInner r a = 0) : ⟪realPartVec a, dualPartVec r⟫ = 0 := by
    have h := congrArg TrivSqZeroExt.snd ha
    simp only [snd_dualInner, hr0, inner_zero_left, zero_add, TrivSqZeroExt.snd_zero] at h
    rwa [real_inner_comm]
  have hr1 : dualPartVec r = 0 := by
    rw [hf.eq_inner_smul_add (dualPartVec r), snd0 hru, snd0 hrv, snd0 hrw]; simp
  have hr_eq : r = 0 := dualSpace_ext (by simpa using hr0) (by simpa using hr1)
  exact sub_eq_zero.mp hr_eq

/-- Intrinsic dual curvature $\kappa(s) = |\gamma''(s)| \in \mathbb{R}[\varepsilon]$. -/
noncomputable def dualCurvature {n : ℕ} (γ : ℝ → DualSpace n) (s : ℝ) : DualNumber ℝ :=
  dualNorm (deriv (deriv γ) s)

lemma dualCurvature_def {n : ℕ} (γ : ℝ → DualSpace n) (s : ℝ) :
    dualCurvature γ s = dualNorm (deriv (deriv γ) s) := by rfl

/-- Intrinsic principal dual normal $N(s) = \kappa(s)^{-1} \gamma''(s) \in \mathbb{D}^n$. -/
noncomputable def dualNormal {n : ℕ} (γ : ℝ → DualSpace n) (s : ℝ) : DualSpace n :=
  (dualCurvature γ s)⁻¹ • deriv (deriv γ) s

lemma dualNormal_def {n : ℕ} (γ : ℝ → DualSpace n) (s : ℝ) :
    dualNormal γ s = (dualCurvature γ s)⁻¹ • deriv (deriv γ) s := by rfl

/-- Intrinsic dual binormal $B(s) = T(s) \times N(s) \in \mathbb{D}^3$. -/
noncomputable def dualBinormal (γ : ℝ → DualSpace 3) (s : ℝ) : DualSpace 3 :=
  dualTangent γ s ⨯₃ dualNormal γ s

lemma dualBinormal_def (γ : ℝ → DualSpace 3) (s : ℝ) :
    dualBinormal γ s = dualTangent γ s ⨯₃ dualNormal γ s := by rfl

/-- Intrinsic dual torsion $\tau(s) = \langle N'(s), B(s) \rangle \in \mathbb{R}[\varepsilon]$. -/
noncomputable def dualTorsion (γ : ℝ → DualSpace 3) (s : ℝ) : DualNumber ℝ :=
  dualInner (deriv (dualNormal γ) s) (dualBinormal γ s)

lemma dualTorsion_def (γ : ℝ → DualSpace 3) (s : ℝ) :
    dualTorsion γ s = dualInner (deriv (dualNormal γ) s) (dualBinormal γ s) := by rfl

/-! ### 2. Dual Frenet Frame Orthonormality & Dual Frenet–Serret Equations -/

private lemma unitSpeed_realPart_on_open {n : ℕ} {γ : ℝ → DualSpace n} {I : Set ℝ}
    (hI : IsOpen I) (harc : IsArcLengthDualCurveOn γ I) {s : ℝ} (hs : s ∈ I) :
    ∀ᶠ u in 𝓝 s, ‖deriv (realPartCurve γ) u‖ = 1 :=
  Filter.eventually_of_mem (hI.mem_nhds hs) fun u huI ↦
    (((isArcLengthDualCurveOn_iff hI).mp harc).2 u huI).1

theorem fst_dualCurvature {n : ℕ} {γ : ℝ → DualSpace n} {I : Set ℝ} {s : ℝ}
    (hI : IsOpen I) (hγ : ContDiffOn ℝ 2 γ I) (harc : IsArcLengthDualCurveOn γ I) (hs : s ∈ I) :
    (dualCurvature γ s).fst = frenetCurvature (realPartCurve γ) s := by
  rw [dualCurvature_def, deriv2_eq_dualVec hI hγ hs, dualNorm_dualVec]
  have hα : ContDiffAt ℝ 2 (realPartCurve γ) s :=
    (contDiffOn_realPartCurve hγ).contDiffAt (hI.mem_nhds hs)
  rw [frenetCurvature_of_unitSpeed hα (unitSpeed_realPart_on_open hI harc hs)]; simp

theorem isUnit_dualCurvature_iff {n : ℕ} {γ : ℝ → DualSpace n} {I : Set ℝ} {s : ℝ}
    (hI : IsOpen I) (hγ : ContDiffOn ℝ 2 γ I) (harc : IsArcLengthDualCurveOn γ I) (hs : s ∈ I) :
    IsUnit (dualCurvature γ s) ↔ 0 < frenetCurvature (realPartCurve γ) s := by
  rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, isUnit_iff_ne_zero, fst_dualCurvature hI hγ harc hs]
  exact ⟨fun h ↦ lt_of_le_of_ne (frenetCurvature_nonneg _ _) h.symm, fun h ↦ h.ne'⟩

theorem isUnit_dualCurvature_iff_fst_pos {n : ℕ} {γ : ℝ → DualSpace n} {I : Set ℝ} {s : ℝ}
    (hI : IsOpen I) (hγ : ContDiffOn ℝ 2 γ I) (harc : IsArcLengthDualCurveOn γ I) (hs : s ∈ I) :
    IsUnit (dualCurvature γ s) ↔ 0 < (dualCurvature γ s).fst := by
  rw [isUnit_dualCurvature_iff hI hγ harc hs, fst_dualCurvature hI hγ harc hs]

private lemma realPartVec_deriv2_ne_zero {n : ℕ} {γ : ℝ → DualSpace n} {I : Set ℝ} {s : ℝ}
    (hI : IsOpen I) (hγ : ContDiffOn ℝ 2 γ I) (harc : IsArcLengthDualCurveOn γ I) (hs : s ∈ I)
    (hκ : 0 < frenetCurvature (realPartCurve γ) s) :
    realPartVec (deriv (deriv γ) s) ≠ 0 := by
  rw [deriv2_eq_dualVec hI hγ hs, realPartVec_dualVec]
  have hα : ContDiffAt ℝ 2 (realPartCurve γ) s :=
    (contDiffOn_realPartCurve hγ).contDiffAt (hI.mem_nhds hs)
  rw [frenetCurvature_of_unitSpeed hα (unitSpeed_realPart_on_open hI harc hs)] at hκ
  exact norm_pos_iff.mp hκ

theorem dualCurvature_smul_dualNormal {n : ℕ} {γ : ℝ → DualSpace n} {I : Set ℝ} {s : ℝ}
    (hI : IsOpen I) (hγ : ContDiffOn ℝ 2 γ I) (harc : IsArcLengthDualCurveOn γ I) (hs : s ∈ I)
    (hκ : 0 < frenetCurvature (realPartCurve γ) s) :
    dualCurvature γ s • dualNormal γ s = deriv (deriv γ) s := by
  rw [dualNormal_def, smul_smul, dualCurvature_def,
    mul_inv_dualNorm (realPartVec_deriv2_ne_zero hI hγ harc hs hκ), one_smul]

theorem dualInner_dualTangent_self {n : ℕ} {γ : ℝ → DualSpace n} {I : Set ℝ} {s : ℝ}
    (harc : IsArcLengthDualCurveOn γ I) (hs : s ∈ I) :
    dualInner (dualTangent γ s) (dualTangent γ s) = 1 := by
  rw [dualTangent_def]; exact (isArcLengthDualCurveOn_def_iff.mp harc).2 s hs

theorem dualInner_dualTangent_dualNormal {n : ℕ} {γ : ℝ → DualSpace n} {I : Set ℝ} {s : ℝ}
    (hI : IsOpen I) (hγ : ContDiffOn ℝ 2 γ I) (harc : IsArcLengthDualCurveOn γ I) (hs : s ∈ I) :
    dualInner (dualTangent γ s) (dualNormal γ s) = 0 := by
  rw [dualNormal_def, dualInner_smul_right, dualInner_comm,
    dualInner_deriv_deriv_dualTangent_eq_zero hI hγ harc s hs, mul_zero]

theorem dualInner_dualNormal_dualTangent {n : ℕ} {γ : ℝ → DualSpace n} {I : Set ℝ} {s : ℝ}
    (hI : IsOpen I) (hγ : ContDiffOn ℝ 2 γ I) (harc : IsArcLengthDualCurveOn γ I) (hs : s ∈ I) :
    dualInner (dualNormal γ s) (dualTangent γ s) = 0 := by
  rw [dualInner_comm, dualInner_dualTangent_dualNormal hI hγ harc hs]

theorem dualInner_dualNormal_self {n : ℕ} {γ : ℝ → DualSpace n} {I : Set ℝ} {s : ℝ}
    (hI : IsOpen I) (hγ : ContDiffOn ℝ 2 γ I) (harc : IsArcLengthDualCurveOn γ I) (hs : s ∈ I)
    (hκ : 0 < frenetCurvature (realPartCurve γ) s) :
    dualInner (dualNormal γ s) (dualNormal γ s) = 1 := by
  have hne := realPartVec_deriv2_ne_zero hI hγ harc hs hκ
  have hsq : dualCurvature γ s * dualCurvature γ s =
      dualInner (deriv (deriv γ) s) (deriv (deriv γ) s) := by
    rw [dualCurvature_def, ← sq]; exact dualNorm_sq_eq_dualInner (Or.inl hne)
  rw [dualNormal_def, dualInner_smul_left, dualInner_smul_right, ← hsq, dualCurvature_def]
  calc (dualNorm (deriv (deriv γ) s))⁻¹ * ((dualNorm (deriv (deriv γ) s))⁻¹ *
        (dualNorm (deriv (deriv γ) s) * dualNorm (deriv (deriv γ) s)))
      = ((dualNorm (deriv (deriv γ) s))⁻¹ * dualNorm (deriv (deriv γ) s)) ^ 2 := by ring
    _ = 1 := by rw [inv_dualNorm_mul hne, one_pow]

theorem dualInner_dualBinormal_self {γ : ℝ → DualSpace 3} {I : Set ℝ} {s : ℝ}
    (hI : IsOpen I) (hγ : ContDiffOn ℝ 2 γ I) (harc : IsArcLengthDualCurveOn γ I) (hs : s ∈ I)
    (hκ : 0 < frenetCurvature (realPartCurve γ) s) :
    dualInner (dualBinormal γ s) (dualBinormal γ s) = 1 := by
  rw [dualBinormal_def]
  exact dualInner_cross3_self_eq_one (dualInner_dualTangent_self harc hs)
    (dualInner_dualNormal_self hI hγ harc hs hκ) (dualInner_dualTangent_dualNormal hI hγ harc hs)

theorem dualInner_dualTangent_dualBinormal (γ : ℝ → DualSpace 3) (s : ℝ) :
    dualInner (dualTangent γ s) (dualBinormal γ s) = 0 := by
  rw [dualBinormal_def, dualInner_def, dot_self_cross]

theorem dualInner_dualBinormal_dualTangent (γ : ℝ → DualSpace 3) (s : ℝ) :
    dualInner (dualBinormal γ s) (dualTangent γ s) = 0 := by
  rw [dualInner_comm, dualInner_dualTangent_dualBinormal]

theorem dualInner_dualNormal_dualBinormal (γ : ℝ → DualSpace 3) (s : ℝ) :
    dualInner (dualNormal γ s) (dualBinormal γ s) = 0 := by
  rw [dualBinormal_def, dualInner_def, dot_cross_self]

theorem dualInner_dualBinormal_dualNormal (γ : ℝ → DualSpace 3) (s : ℝ) :
    dualInner (dualBinormal γ s) (dualNormal γ s) = 0 := by
  rw [dualInner_comm, dualInner_dualNormal_dualBinormal]

theorem dualNormal_cross_dualBinormal {γ : ℝ → DualSpace 3} {I : Set ℝ} {s : ℝ}
    (hI : IsOpen I) (hγ : ContDiffOn ℝ 2 γ I) (harc : IsArcLengthDualCurveOn γ I) (hs : s ∈ I)
    (hκ : 0 < frenetCurvature (realPartCurve γ) s) :
    dualNormal γ s ⨯₃ dualBinormal γ s = dualTangent γ s := by
  rw [dualBinormal_def, cross_cross_eq_smul_sub_smul', ← dualInner_def, ← dualInner_def,
    dualInner_dualNormal_self hI hγ harc hs hκ, dualInner_dualTangent_dualNormal hI hγ harc hs,
    one_smul, zero_smul, sub_zero]

theorem dualBinormal_cross_dualTangent {γ : ℝ → DualSpace 3} {I : Set ℝ} {s : ℝ}
    (hI : IsOpen I) (hγ : ContDiffOn ℝ 2 γ I) (harc : IsArcLengthDualCurveOn γ I) (hs : s ∈ I) :
    dualBinormal γ s ⨯₃ dualTangent γ s = dualNormal γ s := by
  rw [dualBinormal_def, cross_cross_eq_smul_sub_smul, ← dualInner_def, ← dualInner_def,
    dualInner_dualTangent_self harc hs, dualInner_dualNormal_dualTangent hI hγ harc hs,
    one_smul, zero_smul, sub_zero]

private lemma eventually_frenetCurvature_pos {n : ℕ} {γ : ℝ → DualSpace n} {I : Set ℝ} {s : ℝ}
    (hI : IsOpen I) (hγ : ContDiffOn ℝ 2 γ I) (harc : IsArcLengthDualCurveOn γ I) (hs : s ∈ I)
    (hκ : 0 < frenetCurvature (realPartCurve γ) s) :
    ∀ᶠ u in 𝓝 s, u ∈ I ∧ 0 < frenetCurvature (realPartCurve γ) u := by
  have hα : ContDiffOn ℝ 2 (realPartCurve γ) I := contDiffOn_realPartCurve hγ
  have hd1 : ContDiffOn ℝ 1 (deriv (realPartCurve γ)) I :=
    hα.deriv_of_isOpen hI (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hd2_cont : ContinuousAt (deriv (deriv (realPartCurve γ))) s :=
    (hd1.deriv_of_isOpen hI (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousOn.continuousAt
      (hI.mem_nhds hs)
  have hne : deriv (deriv (realPartCurve γ)) s ≠ 0 := by
    have h1 := realPartVec_deriv2_ne_zero hI hγ harc hs hκ
    rwa [deriv2_eq_dualVec hI hγ hs, realPartVec_dualVec] at h1
  filter_upwards [hI.mem_nhds hs, hd2_cont.eventually_ne hne] with u huI hu_ne
  refine ⟨huI, ?_⟩
  rw [frenetCurvature_of_unitSpeed (hα.contDiffAt (hI.mem_nhds huI))
    (unitSpeed_realPart_on_open hI harc huI)]
  exact norm_pos_iff.mpr hu_ne

private lemma differentiableAt_dualTangent {n : ℕ} {γ : ℝ → DualSpace n} {I : Set ℝ} {s : ℝ}
    (hI : IsOpen I) (hγ : ContDiffOn ℝ 3 γ I) (hs : s ∈ I) :
    DifferentiableAt ℝ (dualTangent γ) s := by
  rw [show dualTangent γ = deriv γ from funext (dualTangent_def γ)]
  have hd1 : ContDiffOn ℝ 2 (deriv γ) I :=
    hγ.deriv_of_isOpen hI (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)
  exact (hd1.differentiableOn (by norm_num)).differentiableAt (hI.mem_nhds hs)

private lemma differentiableAt_dualNormal {n : ℕ} {γ : ℝ → DualSpace n} {I : Set ℝ} {s : ℝ}
    (hI : IsOpen I) (hγ : ContDiffOn ℝ 3 γ I) (harc : IsArcLengthDualCurveOn γ I) (hs : s ∈ I)
    (hκ : 0 < frenetCurvature (realPartCurve γ) s) :
    DifferentiableAt ℝ (dualNormal γ) s := by
  have hd1 : ContDiffOn ℝ 2 (deriv γ) I :=
    hγ.deriv_of_isOpen hI (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)
  have hd2 : ContDiffOn ℝ 1 (deriv (deriv γ)) I :=
    hd1.deriv_of_isOpen hI (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hd2_diff : DifferentiableAt ℝ (deriv (deriv γ)) s :=
    (hd2.differentiableOn one_ne_zero).differentiableAt (hI.mem_nhds hs)
  have hne := realPartVec_deriv2_ne_zero hI (hγ.of_le (by norm_num)) harc hs hκ
  have hκ_diff := (hasDerivAt_dualNorm hd2_diff.hasDerivAt hne).differentiableAt
  have hre : (dualCurvature γ s).fst ≠ 0 := by
    rw [fst_dualCurvature hI (hγ.of_le (by norm_num)) harc hs]; exact hκ.ne'
  exact differentiableAt_dualSmul (differentiableAt_dualNumber_inv hκ_diff hre) hd2_diff

private lemma dualInner_deriv_self_eq_zero {v : ℝ → DualSpace 3} {s : ℝ}
    (hv : DifferentiableAt ℝ v s)
    (h1 : (fun u ↦ dualInner (v u) (v u)) =ᶠ[𝓝 s] fun _ ↦ (1 : DualNumber ℝ)) :
    dualInner (deriv v s) (v s) = 0 := by
  have h0 := (hasDerivAt_dualInner hv.hasDerivAt hv.hasDerivAt).unique
    ((hasDerivAt_const s (1 : DualNumber ℝ)).congr_of_eventuallyEq h1)
  rw [dualInner_comm (v s)] at h0
  ext
  · have hf := congrArg TrivSqZeroExt.fst h0
    simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_zero] at hf ⊢; linarith
  · have hsnd := congrArg TrivSqZeroExt.snd h0
    simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_zero] at hsnd ⊢; linarith

/-- **First dual Frenet–Serret equation**: $T'(s) = \kappa(s) N(s)$. -/
theorem deriv_dualTangent {n : ℕ} {γ : ℝ → DualSpace n} {I : Set ℝ} {s : ℝ}
    (hI : IsOpen I) (hγ : ContDiffOn ℝ 2 γ I) (harc : IsArcLengthDualCurveOn γ I) (hs : s ∈ I)
    (hκ : 0 < frenetCurvature (realPartCurve γ) s) :
    deriv (dualTangent γ) s = dualCurvature γ s • dualNormal γ s := by
  rw [show dualTangent γ = deriv γ from funext (dualTangent_def γ)]
  exact (dualCurvature_smul_dualNormal hI hγ harc hs hκ).symm

/-- **Second dual Frenet–Serret equation**: $N'(s) = -\kappa(s) T(s) + \tau(s) B(s)$. -/
theorem deriv_dualNormal {γ : ℝ → DualSpace 3} {I : Set ℝ} {s : ℝ}
    (hI : IsOpen I) (hγ : ContDiffOn ℝ 3 γ I) (harc : IsArcLengthDualCurveOn γ I) (hs : s ∈ I)
    (hκ : 0 < frenetCurvature (realPartCurve γ) s) :
    deriv (dualNormal γ) s =
      -(dualCurvature γ s • dualTangent γ s) + dualTorsion γ s • dualBinormal γ s := by
  have hγ2 : ContDiffOn ℝ 2 γ I := hγ.of_le (by norm_num)
  have hT_diff := differentiableAt_dualTangent hI hγ hs
  have hN_diff := differentiableAt_dualNormal hI hγ harc hs hκ
  have hNN' := dualInner_deriv_self_eq_zero hN_diff <| by
    filter_upwards [eventually_frenetCurvature_pos hI hγ2 harc hs hκ] with u ⟨huI, huκ⟩
    exact dualInner_dualNormal_self hI hγ2 harc huI huκ
  have hNT' : dualInner (deriv (dualNormal γ) s) (dualTangent γ s) = -dualCurvature γ s := by
    have h0 := (hasDerivAt_dualInner hT_diff.hasDerivAt hN_diff.hasDerivAt).unique
      ((hasDerivAt_const s (0 : DualNumber ℝ)).congr_of_eventuallyEq <| by
        filter_upwards [hI.mem_nhds hs] with u huI
        exact dualInner_dualTangent_dualNormal hI hγ2 harc huI)
    rw [deriv_dualTangent hI hγ2 harc hs hκ, dualInner_smul_left,
      dualInner_dualNormal_self hI hγ2 harc hs hκ, mul_one, dualInner_comm (dualTangent γ s)] at h0
    exact eq_neg_of_add_eq_zero_right h0
  have hexp := eq_dualInner_smul_add_dual3 (dualInner_dualTangent_self harc hs)
    (dualInner_dualNormal_self hI hγ2 harc hs hκ) (dualInner_dualTangent_dualNormal hI hγ2 harc hs)
    (deriv (dualNormal γ) s)
  rw [← dualBinormal_def, hNT', hNN', ← dualTorsion_def, zero_smul, add_zero, neg_smul] at hexp
  exact hexp

/-- **Third dual Frenet–Serret equation**: $B'(s) = -\tau(s) N(s)$. -/
theorem deriv_dualBinormal {γ : ℝ → DualSpace 3} {I : Set ℝ} {s : ℝ}
    (hI : IsOpen I) (hγ : ContDiffOn ℝ 3 γ I) (harc : IsArcLengthDualCurveOn γ I) (hs : s ∈ I)
    (hκ : 0 < frenetCurvature (realPartCurve γ) s) :
    deriv (dualBinormal γ) s = -(dualTorsion γ s • dualNormal γ s) := by
  have hγ2 : ContDiffOn ℝ 2 γ I := hγ.of_le (by norm_num)
  have hT_diff := differentiableAt_dualTangent hI hγ hs
  have hN_diff := differentiableAt_dualNormal hI hγ harc hs hκ
  have hB_diff : DifferentiableAt ℝ (dualBinormal γ) s := by
    rw [show dualBinormal γ = fun u ↦ dualTangent γ u ⨯₃ dualNormal γ u from
      funext (dualBinormal_def γ)]
    exact (hasDerivAt_dualCross3 hT_diff.hasDerivAt hN_diff.hasDerivAt).differentiableAt
  have hBB' := dualInner_deriv_self_eq_zero hB_diff <| by
    filter_upwards [eventually_frenetCurvature_pos hI hγ2 harc hs hκ] with u ⟨huI, huκ⟩
    exact dualInner_dualBinormal_self hI hγ2 harc huI huκ
  have hBT' : dualInner (deriv (dualBinormal γ) s) (dualTangent γ s) = 0 := by
    have h0 := (hasDerivAt_dualInner hT_diff.hasDerivAt hB_diff.hasDerivAt).unique
      ((hasDerivAt_const s (0 : DualNumber ℝ)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun u ↦ dualInner_dualTangent_dualBinormal γ u))
    rw [deriv_dualTangent hI hγ2 harc hs hκ, dualInner_smul_left,
      dualInner_dualNormal_dualBinormal, mul_zero, zero_add, dualInner_comm] at h0
    exact h0
  have hBN' : dualInner (deriv (dualBinormal γ) s) (dualNormal γ s) = -dualTorsion γ s := by
    have h0 := (hasDerivAt_dualInner hN_diff.hasDerivAt hB_diff.hasDerivAt).unique
      ((hasDerivAt_const s (0 : DualNumber ℝ)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun u ↦ dualInner_dualNormal_dualBinormal γ u))
    rw [← dualTorsion_def, dualInner_comm (dualNormal γ s)] at h0
    exact eq_neg_of_add_eq_zero_right h0
  have hexp := eq_dualInner_smul_add_dual3 (dualInner_dualTangent_self harc hs)
    (dualInner_dualNormal_self hI hγ2 harc hs hκ) (dualInner_dualTangent_dualNormal hI hγ2 harc hs)
    (deriv (dualBinormal γ) s)
  rw [← dualBinormal_def, hBT', hBN', hBB', zero_smul, zero_add, zero_smul, add_zero,
    neg_smul] at hexp
  exact hexp

/-- **Dual Frenet–Serret equations** for a $C^3$ arc-length dual space curve. -/
theorem dual_frenet_equations {γ : ℝ → DualSpace 3} {I : Set ℝ} {s : ℝ}
    (hI : IsOpen I) (hγ : ContDiffOn ℝ 3 γ I) (harc : IsArcLengthDualCurveOn γ I) (hs : s ∈ I)
    (hκ : 0 < frenetCurvature (realPartCurve γ) s) :
    deriv (dualTangent γ) s = dualCurvature γ s • dualNormal γ s ∧
      deriv (dualNormal γ) s =
        -(dualCurvature γ s • dualTangent γ s) + dualTorsion γ s • dualBinormal γ s ∧
      deriv (dualBinormal γ) s = -(dualTorsion γ s • dualNormal γ s) :=
  ⟨deriv_dualTangent hI (hγ.of_le (by norm_num)) harc hs hκ,
    deriv_dualNormal hI hγ harc hs hκ, deriv_dualBinormal hI hγ harc hs hκ⟩


end Papers.arxiv_2411_19494
