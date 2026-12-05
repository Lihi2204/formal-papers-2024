module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhittin Evren Aydin, Rafael López, Adela
   Mihai, "Constant sectional curvature surfaces with a semi-symmetric non-metric connection",
   arXiv:2405.12831, https://arxiv.org/abs/2405.12831, DOI:
   https://doi.org/10.1016/j.jmaa.2024.128795. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_12831.InducedSurface

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Cylindrical Surfaces with a Semi-Symmetric Non-Metric Connection

Extrinsic and intrinsic geometry of cylindrical surfaces in `EuclideanSpace ℝ (Fin 3)` with the
semi-symmetric non-metric (snm) connection induced from an ambient generator field under standard
Lean axioms: cylindrical frames and curvatures (`G = 0`, `H = κ / 2`), coincidence `K = K̃` and
constant curvature `K = 1 / 2` for rulings parallel to the generator, the canonical cylindrical
sectional curvature formula, orthogonal `xz`-plane specialization, Riccati ODE equivalence, and
planar generating-curve characterizations.

## Source correspondence

- `arXiv:2405.12831v1` (`Manuscript-Aydin,Lopez,Mihai.tex`):
  - Sec. 2 (Cor. 2.5(2), lines 232, 236):
    `surfaceSnmSecCurvature_cylindricalSurface_eq_ambient_of_mem_span`,
    `surfaceCanonicalSnmSecCurvature_cylindricalSurface_eq_ambient_of_parallel`.
  - Sec. 3 (`\label{s3}`, Thm. 3.1 `\label{cyl-t2}` / `\label{cyl-sec2}`,
    Cor. 3.2 `\label{cor32}`, lines 272–321, 335–336): `cylindricalSurface`, `cylindricalNormal`,
    `cylindricalSignedCurvature`, `orthonormal_cylindricalFrame`, `det_cylindricalFrame`,
    `deriv_deriv_eq_cylindricalSignedCurvature_smul`,
    `surfaceCanonicalSnmSecCurvature_cylindricalSurface`,
    `surfaceCanonicalSnmSecCurvature_cylindricalSurface_eq_half_of_parallel`,
    `xzCylindricalSurface`, `surfaceCanonicalSnmSecCurvature_xzCylindricalSurface_of_regular`,
    `surfaceCanonicalSnmSecCurvature_xzCylindricalSurface_eq_const_iff`, `IsPlanarXzCurveOn`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_12831

open Bundle CovariantDerivative Function Manifold Module ParametricSurface Set TauCeti.Manifold
  TopologicalSpace WithLp
open scoped ContDiff InnerProductSpace Manifold Matrix TauCeti Topology

noncomputable section

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "E3" => EuclideanSpace ℝ (Fin 3)

private theorem diffAt_of_contDiffOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Set ℝ} (hs : IsOpen s) {f : ℝ → F} (hf : ContDiffOn ℝ ∞ f s) {t : ℝ} (ht : t ∈ s) :
    DifferentiableAt ℝ f t := (hf.contDiffAt (hs.mem_nhds ht)).differentiableAt (by simp)
private theorem diffAt_deriv_of_contDiffOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Set ℝ} (hs : IsOpen s) {f : ℝ → F} (hf : ContDiffOn ℝ ∞ f s) {t : ℝ} (ht : t ∈ s) :
    DifferentiableAt ℝ (deriv f) t :=
  ((hf.contDiffAt (hs.mem_nhds ht)).derivWithin (m := ∞) (by simp)).differentiableAt (by simp)

/-! ### General cylindrical surfaces, Frenet frame, and extrinsic curvatures -/

/-- Parametrization `ψ(s, t) = γ(s) + t • w` of a cylindrical surface in `ℝ³`. -/
def cylindricalSurface (γ : ℝ → E3) (w : E3) : E2 → E3 := fun q ↦ γ (q 0) + q 1 • w
/-- Unfolding identity for `cylindricalSurface`. -/
theorem cylindricalSurface_def (γ : ℝ → E3) (w : E3) :
    cylindricalSurface γ w = fun q ↦ γ (q 0) + q 1 • w := by rfl
/-- Pointwise evaluation of `cylindricalSurface`. -/
@[simp, grind =] theorem cylindricalSurface_apply (γ : ℝ → E3) (w : E3) (q : E2) :
    cylindricalSurface γ w q = γ (q 0) + q 1 • w := by rfl
/-- Open strip `{q ∈ ℝ² | q 0 ∈ I} = I × ℝ` over `I : Opens ℝ`. -/
def cylindricalDomain (I : Opens ℝ) : Opens E2 :=
  ⟨{q : E2 | q 0 ∈ I}, I.isOpen.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous⟩
/-- Underlying set of `cylindricalDomain I`. -/
theorem cylindricalDomain_coe (I : Opens ℝ) :
    (cylindricalDomain I : Set E2) = {q : E2 | q 0 ∈ I} := by rfl
/-- Membership in `cylindricalDomain I` depends solely on the first coordinate `q 0`. -/
@[simp, grind =] theorem mem_cylindricalDomain_iff {I : Opens ℝ} {q : E2} :
    q ∈ cylindricalDomain I ↔ q 0 ∈ I := by rfl
/-- Over `⊤ : Opens ℝ`, `cylindricalDomain` is `⊤`. -/
@[simp, grind =] theorem cylindricalDomain_top : cylindricalDomain ⊤ = ⊤ := by ext q; simp
/-- Oriented cross-product normal `n(s) = γ'(s) × w` of a cylindrical generating curve `γ`. -/
def cylindricalNormal (γ : ℝ → E3) (w : E3) (s : ℝ) : E3 := toLp 2 (ofLp (deriv γ s) ⨯₃ ofLp w)
/-- Unfolding identity for `cylindricalNormal`. -/
theorem cylindricalNormal_def (γ : ℝ → E3) (w : E3) (s : ℝ) :
    cylindricalNormal γ w s = toLp 2 (ofLp (deriv γ s) ⨯₃ ofLp w) := by rfl
/-- Signed planar curvature `κ(s) = ⟨γ''(s), n(s)⟩` with respect to `cylindricalNormal γ w s`. -/
def cylindricalSignedCurvature (γ : ℝ → E3) (w : E3) (s : ℝ) : ℝ :=
  ⟪deriv (deriv γ) s, cylindricalNormal γ w s⟫_ℝ
/-- Unfolding identity for `cylindricalSignedCurvature`. -/
theorem cylindricalSignedCurvature_def (γ : ℝ → E3) (w : E3) (s : ℝ) :
    cylindricalSignedCurvature γ w s = ⟪deriv (deriv γ) s, cylindricalNormal γ w s⟫_ℝ := by rfl
/-- Affine-plane curves `⟨γ s - γ₀, w⟩ = 0` on `I` satisfy `⟨deriv γ s, w⟩ = 0` on `I`. -/
theorem inner_deriv_eq_zero_of_mem_affinePlane {I : Opens ℝ} {γ : ℝ → E3} {γ₀ w : E3}
    (hplane : ∀ s ∈ I, ⟪γ s - γ₀, w⟫_ℝ = 0) : ∀ s ∈ I, ⟪deriv γ s, w⟫_ℝ = 0 := by
  intro s hs; by_cases hd : DifferentiableAt ℝ γ s
  · have hhd : HasDerivAt (fun t ↦ ⟪γ t - γ₀, w⟫_ℝ) ⟪deriv γ s, w⟫_ℝ s := by
      simpa using (hd.hasDerivAt.sub_const γ₀).inner ℝ (hasDerivAt_const s w)
    have hev : (fun t ↦ ⟪γ t - γ₀, w⟫_ℝ) =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
      filter_upwards [I.isOpen.mem_nhds hs] with t ht using hplane t ht
    exact hhd.unique ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev)
  · rw [deriv_zero_of_not_differentiableAt hd, inner_zero_left]
private theorem inner_deriv_deriv_eq_zero_of_inner_deriv_eq_zero {I : Opens ℝ} {γ : ℝ → E3}
    {w : E3} (horth : ∀ s ∈ I, ⟪deriv γ s, w⟫_ℝ = 0) : ∀ s ∈ I, ⟪deriv (deriv γ) s, w⟫_ℝ = 0 :=
  inner_deriv_eq_zero_of_mem_affinePlane (γ := deriv γ) (γ₀ := 0) (by simpa using horth)
/-- If `γ` lies in an affine plane orthogonal to `w` on `I`, then `⟨deriv (deriv γ) s, w⟩ = 0`. -/
theorem inner_deriv_deriv_eq_zero_of_mem_affinePlane {I : Opens ℝ} {γ : ℝ → E3} {γ₀ w : E3}
    (hplane : ∀ s ∈ I, ⟪γ s - γ₀, w⟫_ℝ = 0) : ∀ s ∈ I, ⟪deriv (deriv γ) s, w⟫_ℝ = 0 :=
  inner_deriv_deriv_eq_zero_of_inner_deriv_eq_zero (inner_deriv_eq_zero_of_mem_affinePlane hplane)
private theorem inner_cylindricalNormal_left (γ : ℝ → E3) (w v : E3) (s : ℝ) :
    ⟪cylindricalNormal γ w s, v⟫_ℝ =
      Matrix.det (Matrix.of ![ofLp (deriv γ s), ofLp w, ofLp v]) := by
  rw [cylindricalNormal_def, PiLp.inner_apply, Fin.sum_univ_three, Matrix.det_fin_three]
  simp only [cross_apply, RCLike.inner_apply, conj_trivial, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]; ring
/-- `cylindricalNormal γ w s` is orthogonal to `deriv γ s`. -/
@[simp, grind =] theorem inner_deriv_cylindricalNormal (γ : ℝ → E3) (w : E3) (s : ℝ) :
    ⟪deriv γ s, cylindricalNormal γ w s⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_cylindricalNormal_left, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
/-- `cylindricalNormal γ w s` is orthogonal to the ruling vector `w`. -/
@[simp, grind =] theorem inner_ruling_cylindricalNormal (γ : ℝ → E3) (w : E3) (s : ℝ) :
    ⟪w, cylindricalNormal γ w s⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_cylindricalNormal_left, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
/-- Unit norm `‖n(s)‖ = 1` when `‖deriv γ s‖ = 1`, `‖w‖ = 1`, and `⟨deriv γ s, w⟩ = 0`. -/
theorem norm_cylindricalNormal_of_unit_orthogonal {γ : ℝ → E3} {w : E3} {s : ℝ}
    (hw : ‖w‖ = 1) (hspeed : ‖deriv γ s‖ = 1) (horth : ⟪deriv γ s, w⟫_ℝ = 0) :
    ‖cylindricalNormal γ w s‖ = 1 := by
  have hlag : ‖cylindricalNormal γ w s‖ ^ 2 =
      ‖deriv γ s‖ ^ 2 * ‖w‖ ^ 2 - ⟪deriv γ s, w⟫_ℝ ^ 2 := by
    rw [cylindricalNormal_def, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq]
    simp only [PiLp.inner_apply, Fin.sum_univ_three, cross_apply, RCLike.inner_apply,
      conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [hlag, hspeed, hw, horth]; ring)
/-- Orthonormality of `![deriv γ s, w, cylindricalNormal γ w s]` for unit-speed orthogonal `γ`. -/
theorem orthonormal_cylindricalFrame {γ : ℝ → E3} {w : E3} {s : ℝ}
    (hw : ‖w‖ = 1) (hspeed : ‖deriv γ s‖ = 1) (horth : ⟪deriv γ s, w⟫_ℝ = 0) :
    Orthonormal ℝ ![deriv γ s, w, cylindricalNormal γ w s] := by
  have hn := norm_cylindricalNormal_of_unit_orthogonal hw hspeed horth
  have h0 : ⟪w, deriv γ s⟫_ℝ = 0 := by rw [real_inner_comm]; exact horth
  have h1 : ⟪cylindricalNormal γ w s, deriv γ s⟫_ℝ = 0 := by rw [real_inner_comm]; simp
  have h2 : ⟪cylindricalNormal γ w s, w⟫_ℝ = 0 := by rw [real_inner_comm]; simp
  rw [orthonormal_iff_ite]; intro i j; fin_cases i <;> fin_cases j <;>
    simp [hspeed, hw, hn, horth, h0, h1, h2]
/-- Positive orientation `det ![γ'(s), w, n(s)] = 1` of the orthonormal cylindrical frame. -/
theorem det_cylindricalFrame {γ : ℝ → E3} {w : E3} {s : ℝ}
    (hw : ‖w‖ = 1) (hspeed : ‖deriv γ s‖ = 1) (horth : ⟪deriv γ s, w⟫_ℝ = 0) :
    Matrix.det (Matrix.of ![ofLp (deriv γ s), ofLp w, ofLp (cylindricalNormal γ w s)]) = 1 := by
  rw [← inner_cylindricalNormal_left, real_inner_self_eq_norm_sq,
    norm_cylindricalNormal_of_unit_orthogonal hw hspeed horth, one_pow]

/-- **Planar Frenet equation (`γ''(s) = κ(s) • n(s)`)** for unit-speed `γ` orthogonal to `w`. -/
theorem deriv_deriv_eq_cylindricalSignedCurvature_smul {I : Opens ℝ} {γ : ℝ → E3} {w : E3}
    (hγ : ContDiffOn ℝ ∞ γ I) (hw : ‖w‖ = 1) (hspeed : ∀ s ∈ I, ‖deriv γ s‖ = 1)
    (horth : ∀ s ∈ I, ⟪deriv γ s, w⟫_ℝ = 0) {s : ℝ} (hs : s ∈ I) :
    deriv (deriv γ) s = cylindricalSignedCurvature γ w s • cylindricalNormal γ w s := by
  have hdγ := diffAt_deriv_of_contDiffOn I.isOpen hγ hs
  have hhd_norm : HasDerivAt (fun t ↦ ⟪deriv γ t, deriv γ t⟫_ℝ)
      (2 * ⟪deriv γ s, deriv (deriv γ) s⟫_ℝ) s := by
    have h1 := hdγ.hasDerivAt.inner ℝ hdγ.hasDerivAt
    rw [real_inner_comm (deriv γ s) (deriv (deriv γ) s), ← two_mul] at h1; exact h1
  have hev_norm : (fun t ↦ ⟪deriv γ t, deriv γ t⟫_ℝ) =ᶠ[𝓝 s] fun _ ↦ (1 : ℝ) := by
    filter_upwards [I.isOpen.mem_nhds hs] with t ht
    rw [real_inner_self_eq_norm_sq, hspeed t ht, one_pow]
  have hacc_vel : ⟪deriv γ s, deriv (deriv γ) s⟫_ℝ = 0 := by
    linarith [hhd_norm.unique ((hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq hev_norm)]
  have hacc_w : ⟪w, deriv (deriv γ) s⟫_ℝ = 0 := by
    rw [real_inner_comm]; exact inner_deriv_deriv_eq_zero_of_inner_deriv_eq_zero horth s hs
  have hon := orthonormal_cylindricalFrame hw (hspeed s hs) (horth s hs)
  have hspan := hon.linearIndependent.span_eq_top_of_card_eq_finrank (by simp)
  let b := (Module.Basis.mk hon.linearIndependent hspan.ge).toOrthonormalBasis
    (by simpa using hon)
  have hrepr := (b.sum_repr' (deriv (deriv γ) s)).symm
  rw [Fin.sum_univ_three, show b 0 = deriv γ s by simp [b], show b 1 = w by simp [b],
    show b 2 = cylindricalNormal γ w s by simp [b]] at hrepr
  rw [hrepr, hacc_vel, hacc_w, zero_smul, zero_smul, zero_add, zero_add, real_inner_comm,
    ← cylindricalSignedCurvature_def]
/-- Acceleration norm `‖γ''(s)‖ = |κ(s)|` for a smooth unit-speed curve `γ` orthogonal to `w`. -/
theorem norm_deriv_deriv_eq_abs_cylindricalSignedCurvature {I : Opens ℝ} {γ : ℝ → E3} {w : E3}
    (hγ : ContDiffOn ℝ ∞ γ I) (hw : ‖w‖ = 1) (hspeed : ∀ s ∈ I, ‖deriv γ s‖ = 1)
    (horth : ∀ s ∈ I, ⟪deriv γ s, w⟫_ℝ = 0) {s : ℝ} (hs : s ∈ I) :
    ‖deriv (deriv γ) s‖ = |cylindricalSignedCurvature γ w s| := by
  rw [deriv_deriv_eq_cylindricalSignedCurvature_smul hγ hw hspeed horth hs, norm_smul,
    Real.norm_eq_abs, norm_cylindricalNormal_of_unit_orthogonal hw (hspeed s hs) (horth s hs),
    mul_one]
/-- Smoothness of `cylindricalSurface γ w` on `cylindricalDomain I`. -/
theorem contDiffOn_cylindricalSurface {I : Opens ℝ} {γ : ℝ → E3} (hγ : ContDiffOn ℝ ∞ γ I)
    (w : E3) : ContDiffOn ℝ ∞ (cylindricalSurface γ w) (cylindricalDomain I) :=
  (hγ.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffOn fun _ hq ↦ hq).add
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.smul contDiff_const).contDiffOn
private theorem hasFDerivAt_cylindricalSurface {γ : ℝ → E3} (w : E3) {q : E2}
    (hd : DifferentiableAt ℝ γ (q 0)) :
    HasFDerivAt (cylindricalSurface γ w)
      (((ContinuousLinearMap.id ℝ ℝ).smulRight (deriv γ (q 0))).comp
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) +
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight w) q :=
  (HasFDerivAt.comp (g := γ) q hd.hasDerivAt.hasFDerivAt
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt).add
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.smul_const w)
/-- First coordinate tangent `∂_s ψ(q) = deriv γ (q 0)` of `cylindricalSurface γ w`. -/
theorem paramTangent_cylindricalSurface_zero {γ : ℝ → E3} (w : E3) {q : E2}
    (hd : DifferentiableAt ℝ γ (q 0)) :
    paramTangent (cylindricalSurface γ w) q 0 = deriv γ (q 0) := by
  rw [paramTangent_def, (hasFDerivAt_cylindricalSurface w hd).fderiv]; simp
/-- Second coordinate tangent `∂_t ψ(q) = w` of `cylindricalSurface γ w`. -/
theorem paramTangent_cylindricalSurface_one {γ : ℝ → E3} (w : E3) {q : E2}
    (hd : DifferentiableAt ℝ γ (q 0)) : paramTangent (cylindricalSurface γ w) q 1 = w := by
  rw [paramTangent_def, (hasFDerivAt_cylindricalSurface w hd).fderiv]; simp
/-- Cross-product normal of `cylindricalSurface γ w` equals `cylindricalNormal γ w (q 0)`. -/
theorem normalCross_cylindricalSurface {γ : ℝ → E3} (w : E3) {q : E2}
    (hd : DifferentiableAt ℝ γ (q 0)) :
    normalCross (cylindricalSurface γ w) q = cylindricalNormal γ w (q 0) := by
  rw [normalCross_def, paramTangent_cylindricalSurface_zero w hd,
    paramTangent_cylindricalSurface_one w hd, cylindricalNormal_def]
private theorem paramSecondDeriv_cylindricalSurface_left {I : Opens ℝ} {γ : ℝ → E3}
    (hγ : ContDiffOn ℝ ∞ γ I) (w : E3) {q : E2} (hq : q ∈ cylindricalDomain I) (i : Fin 2) :
    paramSecondDeriv (cylindricalSurface γ w) q i 0 =
      if i = 0 then deriv (deriv γ) (q 0) else 0 := by
  have hev : (fun p : E2 ↦ paramTangent (cylindricalSurface γ w) p 0) =ᶠ[𝓝 q]
      fun p : E2 ↦ deriv γ (p 0) := by
    filter_upwards [(cylindricalDomain I).isOpen.mem_nhds hq] with p hp
    exact paramTangent_cylindricalSurface_zero w (diffAt_of_contDiffOn I.isOpen hγ hp)
  have hf := (HasFDerivAt.comp (g := deriv γ) q
    (diffAt_deriv_of_contDiffOn I.isOpen hγ hq).hasDerivAt.hasFDerivAt
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt).congr_of_eventuallyEq hev
  rw [paramSecondDeriv_def, hf.fderiv]; fin_cases i <;> simp
private theorem paramSecondDeriv_cylindricalSurface_right_one {I : Opens ℝ} {γ : ℝ → E3}
    (hγ : ContDiffOn ℝ ∞ γ I) (w : E3) {q : E2} (hq : q ∈ cylindricalDomain I) (i : Fin 2) :
    paramSecondDeriv (cylindricalSurface γ w) q i 1 = 0 := by
  have hev : (fun p : E2 ↦ paramTangent (cylindricalSurface γ w) p 1) =ᶠ[𝓝 q] fun _ ↦ w := by
    filter_upwards [(cylindricalDomain I).isOpen.mem_nhds hq] with p hp
    exact paramTangent_cylindricalSurface_one w (diffAt_of_contDiffOn I.isOpen hγ hp)
  rw [paramSecondDeriv_def, ((hasFDerivAt_const (𝕜 := ℝ) w q).congr_of_eventuallyEq hev).fderiv,
    zero_apply]
/-- Every cylindrical surface over a smooth curve `γ` on `I` has `gaussCurvature = 0`. -/
theorem gaussCurvature_cylindricalSurface {I : Opens ℝ} {γ : ℝ → E3} (hγ : ContDiffOn ℝ ∞ γ I)
    (w : E3) {q : E2} (hq : q ∈ cylindricalDomain I) :
    gaussCurvature (cylindricalSurface γ w) q = 0 := by
  by_cases hnc : normalCross (cylindricalSurface γ w) q = 0
  · exact gaussCurvature_of_normalCross_eq_zero hnc
  · rw [gaussCurvature_eq_det_div hnc, Matrix.det_fin_two, secondFundFormMat_apply,
      secondFundFormMat_apply, secondFundFormMat_apply, secondFundFormMat_apply,
      paramSecondDeriv_cylindricalSurface_right_one hγ w hq 0,
      paramSecondDeriv_cylindricalSurface_right_one hγ w hq 1, inner_zero_left]; ring
/-- Regularity (`normalCross ≠ 0`) of `cylindricalSurface γ w` for unit-speed orthogonal `γ`. -/
theorem normalCross_cylindricalSurface_ne_zero {I : Opens ℝ} {γ : ℝ → E3} {w : E3}
    (hγ : ContDiffOn ℝ ∞ γ I) (hw : ‖w‖ = 1) (hspeed : ∀ s ∈ I, ‖deriv γ s‖ = 1)
    (horth : ∀ s ∈ I, ⟪deriv γ s, w⟫_ℝ = 0) :
    ∀ q ∈ cylindricalDomain I, normalCross (cylindricalSurface γ w) q ≠ 0 := by
  intro q hq; rw [normalCross_cylindricalSurface w (diffAt_of_contDiffOn I.isOpen hγ hq)]
  have hn := norm_cylindricalNormal_of_unit_orthogonal hw (hspeed (q 0) hq) (horth (q 0) hq)
  intro h0; rw [h0, norm_zero] at hn; norm_num at hn
/-- Unit normal `unitNormal (cylindricalSurface γ w) q = cylindricalNormal γ w (q 0)`. -/
theorem unitNormal_cylindricalSurface {I : Opens ℝ} {γ : ℝ → E3} {w : E3}
    (hγ : ContDiffOn ℝ ∞ γ I) (hw : ‖w‖ = 1) (hspeed : ∀ s ∈ I, ‖deriv γ s‖ = 1)
    (horth : ∀ s ∈ I, ⟪deriv γ s, w⟫_ℝ = 0) {q : E2} (hq : q ∈ cylindricalDomain I) :
    unitNormal (cylindricalSurface γ w) q = cylindricalNormal γ w (q 0) := by
  rw [unitNormal_def, normalCross_cylindricalSurface w (diffAt_of_contDiffOn I.isOpen hγ hq),
    norm_cylindricalNormal_of_unit_orthogonal hw (hspeed (q 0) hq) (horth (q 0) hq), inv_one,
    one_smul]
/-- Identity first fundamental form (`firstFundForm = 1`) for unit-speed `γ` orthogonal to `w`. -/
theorem firstFundForm_cylindricalSurface {I : Opens ℝ} {γ : ℝ → E3} {w : E3}
    (hγ : ContDiffOn ℝ ∞ γ I) (hw : ‖w‖ = 1) (hspeed : ∀ s ∈ I, ‖deriv γ s‖ = 1)
    (horth : ∀ s ∈ I, ⟪deriv γ s, w⟫_ℝ = 0) {q : E2} (hq : q ∈ cylindricalDomain I) :
    firstFundForm (cylindricalSurface γ w) q = 1 := by
  have hd := diffAt_of_contDiffOn I.isOpen hγ hq
  ext i j; fin_cases i <;> fin_cases j
  · simp [firstFundForm_apply, paramTangent_cylindricalSurface_zero w hd, hspeed (q 0) hq]
  · simp [firstFundForm_apply, paramTangent_cylindricalSurface_zero w hd,
      paramTangent_cylindricalSurface_one w hd, horth (q 0) hq]
  · simpa [firstFundForm_apply, paramTangent_cylindricalSurface_one w hd,
      paramTangent_cylindricalSurface_zero w hd, real_inner_comm] using horth (q 0) hq
  · simp [firstFundForm_apply, paramTangent_cylindricalSurface_one w hd, hw]
/-- Mean curvature `H(q) = κ(q 0) / 2` for unit-speed `γ` orthogonal to unit `w`. -/
theorem meanCurvature_cylindricalSurface {I : Opens ℝ} {γ : ℝ → E3} {w : E3}
    (hγ : ContDiffOn ℝ ∞ γ I) (hw : ‖w‖ = 1) (hspeed : ∀ s ∈ I, ‖deriv γ s‖ = 1)
    (horth : ∀ s ∈ I, ⟪deriv γ s, w⟫_ℝ = 0) {q : E2} (hq : q ∈ cylindricalDomain I) :
    meanCurvature (cylindricalSurface γ w) q = cylindricalSignedCurvature γ w (q 0) / 2 := by
  rw [meanCurvature_eq_div (normalCross_cylindricalSurface_ne_zero hγ hw hspeed horth q hq),
    firstFundForm_cylindricalSurface hγ hw hspeed horth hq, secondFundFormMat_apply,
    secondFundFormMat_apply, secondFundFormMat_apply, secondFundFormMat_apply,
    paramSecondDeriv_cylindricalSurface_left hγ w hq 0,
    paramSecondDeriv_cylindricalSurface_right_one hγ w hq 0,
    paramSecondDeriv_cylindricalSurface_left hγ w hq 1,
    paramSecondDeriv_cylindricalSurface_right_one hγ w hq 1,
    unitNormal_cylindricalSurface hγ hw hspeed horth hq]
  simp only [↓reduceIte, Fin.reduceEq, Matrix.one_apply_eq,
    Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1), inner_zero_left,
    ← cylindricalSignedCurvature_def]; ring

/-! ### Rulings parallel to the generator vector field (`K = K̃`) -/

/-- When `P(ψ(p)) ⊥ cylindricalNormal γ w (p.1 0)`, intrinsic and ambient curvatures agree. -/
theorem surfaceSnmSecCurvature_cylindricalSurface_eq_ambient_of_inner_normal_eq_zero
    {I : Opens ℝ} {γ : ℝ → E3} {w : E3} (hγ : ContDiffOn ℝ ∞ γ I)
    (hσ : ContDiffOn ℝ ∞ (cylindricalSurface γ w) (cylindricalDomain I))
    (hreg : ∀ q ∈ cylindricalDomain I, normalCross (cylindricalSurface γ w) q ≠ 0)
    (P : Π y : E3, TangentSpace 𝓘(ℝ, E3) y) (hP : CMDiff ∞ (T% P))
    [ContMDiffCovariantDerivative (semiSymmetricNonMetricConnection 𝓘(ℝ, E3) E3 P) ∞]
    (p : cylindricalDomain I)
    (horthP : ⟪tangentSpaceCastModel 𝓘(ℝ, E3) (cylindricalSurface γ w p.1)
        (P (cylindricalSurface γ w p.1)), cylindricalNormal γ w (p.1 0)⟫_ℝ = 0) :
    surfaceSnmSecCurvature (cylindricalDomain I) (cylindricalSurface γ w) hσ hreg P hP p =
      (semiSymmetricNonMetricConnection 𝓘(ℝ, E3) E3 P).symmPlaneSectionalCurvature
        (cylindricalSurface γ w p.1)
        (Submodule.map
          (tangentSpaceCastModel 𝓘(ℝ, E3) (cylindricalSurface γ w p.1)).symm.toLinearMap
          (LinearMap.range (fderiv ℝ (cylindricalSurface γ w) p.1).toLinearMap)) := by
  rw [surfaceSnmSecCurvature_eq_ambient_iff, gaussCurvature_cylindricalSurface hγ w p.2,
    unitNormal_def, normalCross_cylindricalSurface w (diffAt_of_contDiffOn I.isOpen hγ p.2),
    real_inner_smul_right, horthP]; ring
/-- When `P(ψ(p)) ∈ ℝ ∙ w` (rulings parallel to `P`), `K = K̃`. -/
theorem surfaceSnmSecCurvature_cylindricalSurface_eq_ambient_of_mem_span
    {I : Opens ℝ} {γ : ℝ → E3} {w : E3} (hγ : ContDiffOn ℝ ∞ γ I)
    (hσ : ContDiffOn ℝ ∞ (cylindricalSurface γ w) (cylindricalDomain I))
    (hreg : ∀ q ∈ cylindricalDomain I, normalCross (cylindricalSurface γ w) q ≠ 0)
    (P : Π y : E3, TangentSpace 𝓘(ℝ, E3) y) (hP : CMDiff ∞ (T% P))
    [ContMDiffCovariantDerivative (semiSymmetricNonMetricConnection 𝓘(ℝ, E3) E3 P) ∞]
    (p : cylindricalDomain I)
    (hpar : tangentSpaceCastModel 𝓘(ℝ, E3) (cylindricalSurface γ w p.1)
        (P (cylindricalSurface γ w p.1)) ∈ ℝ ∙ w) :
    surfaceSnmSecCurvature (cylindricalDomain I) (cylindricalSurface γ w) hσ hreg P hP p =
      (semiSymmetricNonMetricConnection 𝓘(ℝ, E3) E3 P).symmPlaneSectionalCurvature
        (cylindricalSurface γ w p.1)
        (Submodule.map
          (tangentSpaceCastModel 𝓘(ℝ, E3) (cylindricalSurface γ w p.1)).symm.toLinearMap
          (LinearMap.range (fderiv ℝ (cylindricalSurface γ w) p.1).toLinearMap)) := by
  rcases Submodule.mem_span_singleton.mp hpar with ⟨c, hc⟩
  refine surfaceSnmSecCurvature_cylindricalSurface_eq_ambient_of_inner_normal_eq_zero
    hγ hσ hreg P hP p ?_
  rw [← hc, real_inner_smul_left, inner_ruling_cylindricalNormal, mul_zero]
/-- For `canonicalSnmConnection C`, when `C ∈ ℝ ∙ w`, `K = K̃`. -/
theorem surfaceCanonicalSnmSecCurvature_cylindricalSurface_eq_ambient_of_mem_span
    {I : Opens ℝ} {γ : ℝ → E3} {w : E3} (hγ : ContDiffOn ℝ ∞ γ I)
    (hσ : ContDiffOn ℝ ∞ (cylindricalSurface γ w) (cylindricalDomain I))
    (hreg : ∀ q ∈ cylindricalDomain I, normalCross (cylindricalSurface γ w) q ≠ 0)
    {C : E3} (hC : C ∈ ℝ ∙ w) (p : cylindricalDomain I) :
    surfaceCanonicalSnmSecCurvature (cylindricalDomain I) (cylindricalSurface γ w) hσ hreg C p =
      (canonicalSnmConnection C).symmPlaneSectionalCurvature (cylindricalSurface γ w p.1)
        (Submodule.map
          (tangentSpaceCastModel 𝓘(ℝ, E3) (cylindricalSurface γ w p.1)).symm.toLinearMap
          (LinearMap.range (fderiv ℝ (cylindricalSurface γ w) p.1).toLinearMap)) := by
  have h1 := surfaceSnmSecCurvature_cylindricalSurface_eq_ambient_of_mem_span hγ hσ hreg
    (constFieldEuclid3 C) (contMDiff_constFieldEuclid3 C) p
    (by simpa [tangentSpaceCastModel_constFieldEuclid3] using hC)
  simpa only [surfaceCanonicalSnmSecCurvature_def, canonicalSnmConnection_def] using h1
/-- When `C = w ∨ C = -w`, a smooth regular cylindrical surface satisfies `K = K̃`. -/
theorem surfaceCanonicalSnmSecCurvature_cylindricalSurface_eq_ambient_of_parallel
    {I : Opens ℝ} {γ : ℝ → E3} {w : E3} (hγ : ContDiffOn ℝ ∞ γ I)
    (hσ : ContDiffOn ℝ ∞ (cylindricalSurface γ w) (cylindricalDomain I))
    (hreg : ∀ q ∈ cylindricalDomain I, normalCross (cylindricalSurface γ w) q ≠ 0)
    {C : E3} (hCw : C = w ∨ C = -w) (p : cylindricalDomain I) :
    surfaceCanonicalSnmSecCurvature (cylindricalDomain I) (cylindricalSurface γ w) hσ hreg C p =
      (canonicalSnmConnection C).symmPlaneSectionalCurvature (cylindricalSurface γ w p.1)
        (Submodule.map
          (tangentSpaceCastModel 𝓘(ℝ, E3) (cylindricalSurface γ w p.1)).symm.toLinearMap
          (LinearMap.range (fderiv ℝ (cylindricalSurface γ w) p.1).toLinearMap)) := by
  refine surfaceCanonicalSnmSecCurvature_cylindricalSurface_eq_ambient_of_mem_span hγ hσ hreg ?_ p
  rcases hCw with rfl | rfl
  · exact Submodule.mem_span_singleton_self _
  · exact Submodule.neg_mem _ (Submodule.mem_span_singleton_self _)

/-! ### Sectional curvature of cylindrical surfaces for canonical snm-connections -/

/-- Ambient curvature `K̃ = (⟨w, C⟩² + ⟨γ'(s), C⟩²) / 2` on the tangent plane of `ψ`. -/
theorem symmPlaneSectionalCurvature_canonicalSnmConnection_cylindricalSurface
    {I : Opens ℝ} {γ : ℝ → E3} {w : E3} (hγ : ContDiffOn ℝ ∞ γ I) (hw : ‖w‖ = 1)
    (hspeed : ∀ s ∈ I, ‖deriv γ s‖ = 1) (horth : ∀ s ∈ I, ⟪deriv γ s, w⟫_ℝ = 0)
    (C : E3) (p : cylindricalDomain I) :
    (canonicalSnmConnection C).symmPlaneSectionalCurvature (cylindricalSurface γ w p.1)
        (Submodule.map
          (tangentSpaceCastModel 𝓘(ℝ, E3) (cylindricalSurface γ w p.1)).symm.toLinearMap
          (LinearMap.range (fderiv ℝ (cylindricalSurface γ w) p.1).toLinearMap)) =
      (⟪w, C⟫_ℝ ^ 2 + ⟪deriv γ (p.1 0), C⟫_ℝ ^ 2) / 2 := by
  have hd := diffAt_of_contDiffOn I.isOpen hγ p.2
  have hinj := (injective_fderiv_iff_normalCross_ne_zero _ p.1).mpr
    (normalCross_cylindricalSurface_ne_zero hγ hw hspeed horth p.1 p.2)
  have hdim : Module.finrank ℝ
      (LinearMap.range (fderiv ℝ (cylindricalSurface γ w) p.1).toLinearMap) = 2 := by
    rw [LinearMap.finrank_range_of_inj hinj, finrank_euclideanSpace_fin]
  have hon : Orthonormal ℝ ![w, deriv γ (p.1 0)] := by
    rw [orthonormal_iff_ite]; intro i j; fin_cases i <;> fin_cases j
    · simp [hw]
    · rw [real_inner_comm]; simpa using horth (p.1 0) p.2
    · simpa using horth (p.1 0) p.2
    · simp [hspeed (p.1 0) p.2]
  exact symmPlaneSectionalCurvature_canonicalSnmConnection_map_of_orthonormal C
    (cylindricalSurface γ w p.1) hdim
    ⟨EuclideanSpace.single 1 1, by simpa [paramTangent_def] using
      paramTangent_cylindricalSurface_one w hd⟩
    ⟨EuclideanSpace.single 0 1, by simpa [paramTangent_def] using
      paramTangent_cylindricalSurface_zero w hd⟩ hon
/-- **Intrinsic sectional curvature formula**: `K = (⟨w, C⟩² + ⟨γ', C⟩² - κ ⟨n, C⟩) / 2`. -/
theorem surfaceCanonicalSnmSecCurvature_cylindricalSurface {I : Opens ℝ} {γ : ℝ → E3} {w : E3}
    (hγ : ContDiffOn ℝ ∞ γ I) (hw : ‖w‖ = 1) (hspeed : ∀ s ∈ I, ‖deriv γ s‖ = 1)
    (horth : ∀ s ∈ I, ⟪deriv γ s, w⟫_ℝ = 0)
    (hσ : ContDiffOn ℝ ∞ (cylindricalSurface γ w) (cylindricalDomain I))
    (hreg : ∀ q ∈ cylindricalDomain I, normalCross (cylindricalSurface γ w) q ≠ 0)
    (C : E3) (p : cylindricalDomain I) :
    surfaceCanonicalSnmSecCurvature (cylindricalDomain I) (cylindricalSurface γ w) hσ hreg C p =
      (⟪w, C⟫_ℝ ^ 2 + ⟪deriv γ (p.1 0), C⟫_ℝ ^ 2 -
        cylindricalSignedCurvature γ w (p.1 0) * ⟪cylindricalNormal γ w (p.1 0), C⟫_ℝ) / 2 := by
  rw [surfaceCanonicalSnmSecCurvature_eq,
    symmPlaneSectionalCurvature_canonicalSnmConnection_cylindricalSurface hγ hw hspeed horth C p,
    gaussCurvature_cylindricalSurface hγ w p.2,
    unitNormal_cylindricalSurface hγ hw hspeed horth p.2,
    meanCurvature_cylindricalSurface hγ hw hspeed horth p.2,
    real_inner_comm C (cylindricalNormal γ w (p.1 0))]; ring

/-! ### Cylindrical surfaces with rulings parallel to a canonical generator (`K = 1 / 2`) -/

/-- **Constant curvature `1 / 2` for rulings parallel to `C`** (`‖C‖ = 1`, `w = C ∨ w = -C`). -/
theorem surfaceCanonicalSnmSecCurvature_cylindricalSurface_eq_half_of_parallel {I : Opens ℝ}
    {γ : ℝ → E3} {w : E3} (hγ : ContDiffOn ℝ ∞ γ I) (hw : ‖w‖ = 1)
    (hspeed : ∀ s ∈ I, ‖deriv γ s‖ = 1) (horth : ∀ s ∈ I, ⟪deriv γ s, w⟫_ℝ = 0)
    (hσ : ContDiffOn ℝ ∞ (cylindricalSurface γ w) (cylindricalDomain I))
    (hreg : ∀ q ∈ cylindricalDomain I, normalCross (cylindricalSurface γ w) q ≠ 0)
    {C : E3} (hC : ‖C‖ = 1) (hwC : w = C ∨ w = -C) (p : cylindricalDomain I) :
    surfaceCanonicalSnmSecCurvature (cylindricalDomain I) (cylindricalSurface γ w) hσ hreg C p =
      1 / 2 := by
  rw [surfaceCanonicalSnmSecCurvature_cylindricalSurface hγ hw hspeed horth hσ hreg C p]
  have h1 := horth (p.1 0) p.2; have h2 := inner_ruling_cylindricalNormal γ w (p.1 0)
  rcases hwC with rfl | rfl
  · rw [real_inner_self_eq_norm_sq, hC, h1, real_inner_comm, h2]; norm_num
  · simp only [inner_neg_left, inner_neg_right, real_inner_self_eq_norm_sq, hC] at h1 h2 ⊢
    rw [show ⟪deriv γ (p.1 0), C⟫_ℝ = 0 by linarith,
      show ⟪cylindricalNormal γ (-C) (p.1 0), C⟫_ℝ = 0 by rw [real_inner_comm]; linarith]
    norm_num
/-- Span-equality formulation: when `‖w‖ = 1`, `‖C‖ = 1`, and `ℝ ∙ w = ℝ ∙ C`, `K = 1 / 2`. -/
theorem surfaceCanonicalSnmSecCurvature_cylindricalSurface_eq_half_of_span_eq {I : Opens ℝ}
    {γ : ℝ → E3} {w : E3} (hγ : ContDiffOn ℝ ∞ γ I) (hw : ‖w‖ = 1)
    (hspeed : ∀ s ∈ I, ‖deriv γ s‖ = 1) (horth : ∀ s ∈ I, ⟪deriv γ s, w⟫_ℝ = 0)
    (hσ : ContDiffOn ℝ ∞ (cylindricalSurface γ w) (cylindricalDomain I))
    (hreg : ∀ q ∈ cylindricalDomain I, normalCross (cylindricalSurface γ w) q ≠ 0)
    {C : E3} (hC : ‖C‖ = 1) (hspan : Submodule.span ℝ {w} = Submodule.span ℝ {C})
    (p : cylindricalDomain I) :
    surfaceCanonicalSnmSecCurvature (cylindricalDomain I) (cylindricalSurface γ w) hσ hreg C p =
      1 / 2 := by
  have hw_mem : w ∈ Submodule.span ℝ {C} := hspan ▸ Submodule.mem_span_singleton_self w
  rcases Submodule.mem_span_singleton.mp hw_mem with ⟨c, hc⟩
  have hnorm : |c| = 1 := by simpa [norm_smul, Real.norm_eq_abs, hC, hw] using congrArg norm hc
  have hwC : w = C ∨ w = -C := by
    rcases abs_eq zero_le_one |>.mp hnorm with rfl | rfl <;> [left; right] <;> simpa using hc.symm
  exact surfaceCanonicalSnmSecCurvature_cylindricalSurface_eq_half_of_parallel hγ hw hspeed horth
    hσ hreg hC hwC p

/-! ### Orthogonal `xz`-plane specialization, Riccati ODE, and planar generating curves -/

/-- Planar generating curve `γ(s) = (x(s), 0, z(s))` in the `xz`-plane of `ℝ³`. -/
def xzCurve (x z : ℝ → ℝ) (s : ℝ) : E3 := toLp 2 ![x s, 0, z s]
/-- Unfolding identity for `xzCurve`. -/
theorem xzCurve_def (x z : ℝ → ℝ) : xzCurve x z = fun s ↦ toLp 2 ![x s, 0, z s] := by rfl
/-- Coordinate evaluation of `xzCurve x z s`. -/
@[simp, grind =] theorem xzCurve_apply (x z : ℝ → ℝ) (s : ℝ) (i : Fin 3) :
    xzCurve x z s i = ![x s, 0, z s] i := by rfl
private theorem xzCurve_eq_smul_add_smul (x z : ℝ → ℝ) (s : ℝ) :
    xzCurve x z s = x s • euclid3UnitX + z s • euclid3UnitZ := by ext i; fin_cases i <;> simp

/-- Cylindrical surface `ψ(s, t) = (x(s), t, z(s))` with rulings along `euclid3UnitY`. -/
def xzCylindricalSurface (x z : ℝ → ℝ) : E2 → E3 :=
  cylindricalSurface (xzCurve x z) euclid3UnitY
/-- Unfolding identity for `xzCylindricalSurface`. -/
theorem xzCylindricalSurface_def (x z : ℝ → ℝ) :
    xzCylindricalSurface x z = cylindricalSurface (xzCurve x z) euclid3UnitY := by rfl
/-- Coordinate tuple representation `xzCylindricalSurface x z q = (x(q 0), q 1, z(q 0))`. -/
@[simp, grind =] theorem xzCylindricalSurface_eq_toLp (x z : ℝ → ℝ) (q : E2) :
    xzCylindricalSurface x z q = toLp 2 ![x (q 0), q 1, z (q 0)] := by
  ext i; fin_cases i <;> simp [xzCylindricalSurface_def]
/-- Smoothness of `xzCurve x z` on `s ⊆ ℝ`. -/
theorem contDiffOn_xzCurve {s : Set ℝ} {x z : ℝ → ℝ}
    (hx : ContDiffOn ℝ ∞ x s) (hz : ContDiffOn ℝ ∞ z s) : ContDiffOn ℝ ∞ (xzCurve x z) s := by
  rw [show xzCurve x z = fun t ↦ x t • euclid3UnitX + z t • euclid3UnitZ from
    funext (xzCurve_eq_smul_add_smul x z)]
  exact (hx.smul contDiffOn_const).add (hz.smul contDiffOn_const)
/-- Smoothness of `xzCylindricalSurface x z` on `cylindricalDomain I`. -/
theorem contDiffOn_xzCylindricalSurface {I : Opens ℝ} {x z : ℝ → ℝ}
    (hx : ContDiffOn ℝ ∞ x I) (hz : ContDiffOn ℝ ∞ z I) :
    ContDiffOn ℝ ∞ (xzCylindricalSurface x z) (cylindricalDomain I) :=
  contDiffOn_cylindricalSurface (contDiffOn_xzCurve hx hz) euclid3UnitY

private theorem hasDerivAt_xzCurve {x z : ℝ → ℝ} {s : ℝ}
    (hdx : DifferentiableAt ℝ x s) (hdz : DifferentiableAt ℝ z s) :
    HasDerivAt (xzCurve x z) (toLp 2 ![deriv x s, 0, deriv z s]) s := by
  rw [show xzCurve x z = fun t ↦ x t • euclid3UnitX + z t • euclid3UnitZ from
    funext (xzCurve_eq_smul_add_smul x z)]
  convert (hdx.hasDerivAt.smul_const euclid3UnitX).add
    (hdz.hasDerivAt.smul_const euclid3UnitZ) using 1
  ext i; fin_cases i <;> simp
/-- Velocity `deriv (xzCurve x z) s = (deriv x s, 0, deriv z s)` at any differentiable point. -/
theorem deriv_xzCurve {x z : ℝ → ℝ} {s : ℝ}
    (hdx : DifferentiableAt ℝ x s) (hdz : DifferentiableAt ℝ z s) :
    deriv (xzCurve x z) s = toLp 2 ![deriv x s, 0, deriv z s] :=
  (hasDerivAt_xzCurve hdx hdz).deriv
private theorem deriv_deriv_xzCurve {s : Set ℝ} (hs_open : IsOpen s) {x z : ℝ → ℝ}
    (hx : ContDiffOn ℝ ∞ x s) (hz : ContDiffOn ℝ ∞ z s) {t : ℝ} (ht : t ∈ s) :
    deriv (deriv (xzCurve x z)) t = toLp 2 ![deriv (deriv x) t, 0, deriv (deriv z) t] := by
  have hev : deriv (xzCurve x z) =ᶠ[𝓝 t] xzCurve (deriv x) (deriv z) := by
    filter_upwards [hs_open.mem_nhds ht] with u hu
    exact deriv_xzCurve (diffAt_of_contDiffOn hs_open hx hu) (diffAt_of_contDiffOn hs_open hz hu)
  exact ((hasDerivAt_xzCurve (diffAt_deriv_of_contDiffOn hs_open hx ht)
    (diffAt_deriv_of_contDiffOn hs_open hz ht)).congr_of_eventuallyEq hev).deriv
/-- Oriented normal `n(s) = (-z'(s), 0, x'(s))` of `xzCurve x z` along `euclid3UnitY`. -/
theorem cylindricalNormal_xzCurve {x z : ℝ → ℝ} {s : ℝ}
    (hdx : DifferentiableAt ℝ x s) (hdz : DifferentiableAt ℝ z s) :
    cylindricalNormal (xzCurve x z) euclid3UnitY s = toLp 2 ![-deriv z s, 0, deriv x s] := by
  rw [cylindricalNormal_def, deriv_xzCurve hdx hdz]; ext i; fin_cases i <;> simp [cross_apply]
/-- Signed curvature `⟨γ''(t), n(t)⟩ = x'(t) z''(t) - z'(t) x''(t)` for `xzCurve x z`. -/
theorem cylindricalSignedCurvature_xzCurve {s : Set ℝ} (hs_open : IsOpen s) {x z : ℝ → ℝ}
    (hx : ContDiffOn ℝ ∞ x s) (hz : ContDiffOn ℝ ∞ z s) {t : ℝ} (ht : t ∈ s) :
    cylindricalSignedCurvature (xzCurve x z) euclid3UnitY t =
      deriv x t * deriv (deriv z) t - deriv z t * deriv (deriv x) t := by
  rw [cylindricalSignedCurvature_def, deriv_deriv_xzCurve hs_open hx hz ht,
    cylindricalNormal_xzCurve (diffAt_of_contDiffOn hs_open hx ht)
      (diffAt_of_contDiffOn hs_open hz ht), PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]; ring
private theorem norm_sq_cylindricalNormal_xzCurve {x z : ℝ → ℝ} {s : ℝ}
    (hdx : DifferentiableAt ℝ x s) (hdz : DifferentiableAt ℝ z s) :
    ‖cylindricalNormal (xzCurve x z) euclid3UnitY s‖ ^ 2 = deriv x s ^ 2 + deriv z s ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, cylindricalNormal_xzCurve hdx hdz, PiLp.inner_apply,
    Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]; ring

/-- Regularity (`normalCross ≠ 0`) of `xzCylindricalSurface x z` for smooth regular `(x, z)`. -/
theorem normalCross_xzCylindricalSurface_ne_zero {I : Opens ℝ} {x z : ℝ → ℝ}
    (hx : ContDiffOn ℝ ∞ x I) (hz : ContDiffOn ℝ ∞ z I)
    (hreg_xz : ∀ s ∈ I, deriv x s ^ 2 + deriv z s ^ 2 ≠ 0) :
    ∀ q ∈ cylindricalDomain I, normalCross (xzCylindricalSurface x z) q ≠ 0 := by
  intro q hq; rw [xzCylindricalSurface_def, normalCross_cylindricalSurface euclid3UnitY
    (diffAt_of_contDiffOn I.isOpen (contDiffOn_xzCurve hx hz) hq)]; intro h0
  have hsq := norm_sq_cylindricalNormal_xzCurve (diffAt_of_contDiffOn I.isOpen hx hq)
    (diffAt_of_contDiffOn I.isOpen hz hq)
  rw [h0, norm_zero, zero_pow two_ne_zero] at hsq; exact hreg_xz (q 0) hq hsq.symm
/-- Vanishing Gaussian curvature `gaussCurvature (xzCylindricalSurface x z) q = 0` on `I`. -/
theorem gaussCurvature_xzCylindricalSurface {I : Opens ℝ} {x z : ℝ → ℝ}
    (hx : ContDiffOn ℝ ∞ x I) (hz : ContDiffOn ℝ ∞ z I) {q : E2} (hq : q ∈ cylindricalDomain I) :
    gaussCurvature (xzCylindricalSurface x z) q = 0 :=
  gaussCurvature_cylindricalSurface (contDiffOn_xzCurve hx hz) euclid3UnitY hq
/-- **General regular `xz`-cylindrical sectional curvature formula** under `euclid3UnitZ`. -/
theorem surfaceCanonicalSnmSecCurvature_xzCylindricalSurface_of_regular {I : Opens ℝ}
    {x z : ℝ → ℝ} (hx : ContDiffOn ℝ ∞ x I) (hz : ContDiffOn ℝ ∞ z I)
    (hreg_xz : ∀ s ∈ I, deriv x s ^ 2 + deriv z s ^ 2 ≠ 0)
    (hσ : ContDiffOn ℝ ∞ (xzCylindricalSurface x z) (cylindricalDomain I))
    (hreg : ∀ q ∈ cylindricalDomain I, normalCross (xzCylindricalSurface x z) q ≠ 0)
    (p : cylindricalDomain I) :
    surfaceCanonicalSnmSecCurvature (cylindricalDomain I) (xzCylindricalSurface x z)
        hσ hreg euclid3UnitZ p =
      (deriv z (p.1 0) ^ 2 / (deriv x (p.1 0) ^ 2 + deriv z (p.1 0) ^ 2) -
        deriv x (p.1 0) * (deriv x (p.1 0) * deriv (deriv z) (p.1 0) -
          deriv z (p.1 0) * deriv (deriv x) (p.1 0)) /
          (deriv x (p.1 0) ^ 2 + deriv z (p.1 0) ^ 2) ^ 2) / 2 := by
  let s := p.1 0; let v2 := deriv x s ^ 2 + deriv z s ^ 2
  have hs : s ∈ I := p.2; have hγ := contDiffOn_xzCurve hx hz
  have hdx := diffAt_of_contDiffOn I.isOpen hx hs; have hdz := diffAt_of_contDiffOn I.isOpen hz hs
  have hdγ := diffAt_of_contDiffOn I.isOpen hγ hs; have hv2_ne : v2 ≠ 0 := hreg_xz s hs
  have hv2_pos : 0 < v2 := lt_of_le_of_ne (by positivity) hv2_ne.symm
  have hsqrt_ne : Real.sqrt v2 ≠ 0 := Real.sqrt_ne_zero'.mpr hv2_pos
  have hpt0 : paramTangent (xzCylindricalSurface x z) p.1 0 = toLp 2 ![deriv x s, 0, deriv z s] :=
    by rw [xzCylindricalSurface_def, paramTangent_cylindricalSurface_zero euclid3UnitY hdγ,
         deriv_xzCurve hdx hdz]
  have hpt1 : paramTangent (xzCylindricalSurface x z) p.1 1 = euclid3UnitY := by
    rw [xzCylindricalSurface_def, paramTangent_cylindricalSurface_one euclid3UnitY hdγ]
  have hI00 : firstFundForm (xzCylindricalSurface x z) p.1 0 0 = v2 := by
    rw [firstFundForm_apply, hpt0, PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, v2]; ring
  have hI01 : firstFundForm (xzCylindricalSurface x z) p.1 0 1 = 0 := by
    rw [firstFundForm_apply, hpt0, hpt1, inner_euclid3UnitY_right]; rfl
  have hI11 : firstFundForm (xzCylindricalSurface x z) p.1 1 1 = 1 := by
    rw [firstFundForm_apply, hpt1, real_inner_self_eq_norm_sq, norm_euclid3UnitY, one_pow]
  have hN : unitNormal (xzCylindricalSurface x z) p.1 =
      (Real.sqrt v2)⁻¹ • toLp 2 ![-deriv z s, 0, deriv x s] := by
    rw [unitNormal_def, ← Real.sqrt_sq (norm_nonneg _), xzCylindricalSurface_def,
      normalCross_cylindricalSurface euclid3UnitY hdγ, norm_sq_cylindricalNormal_xzCurve hdx hdz,
      cylindricalNormal_xzCurve hdx hdz]
  have hp00 : paramSecondDeriv (xzCylindricalSurface x z) p.1 0 0 =
      toLp 2 ![deriv (deriv x) s, 0, deriv (deriv z) s] := by
    rw [xzCylindricalSurface_def, paramSecondDeriv_cylindricalSurface_left hγ euclid3UnitY p.2 0,
      deriv_deriv_xzCurve I.isOpen hx hz hs]; simp
  have hH : meanCurvature (xzCylindricalSurface x z) p.1 =
      (deriv x s * deriv (deriv z) s - deriv z s * deriv (deriv x) s) /
        (2 * v2 * Real.sqrt v2) := by
    rw [meanCurvature_eq_div (hreg p.1 p.2), hI00, hI01, hI11, secondFundFormMat_apply _ _ 0 0,
      hp00, hN, real_inner_smul_right, PiLp.inner_apply, Fin.sum_univ_three,
      secondFundFormMat_apply _ _ 1 1, xzCylindricalSurface_def,
      paramSecondDeriv_cylindricalSurface_right_one hγ euclid3UnitY p.2 1, inner_zero_left]
    simp only [RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]; field_simp [hv2_ne, hsqrt_ne]; ring
  rw [surfaceCanonicalSnmSecCurvature_eq_of_orthogonal_params _ _ hσ hreg euclid3UnitZ p hI01,
    show ⟪paramTangent (xzCylindricalSurface x z) p.1 0, euclid3UnitZ⟫_ℝ = deriv z s by
      rw [hpt0, inner_euclid3UnitZ_right]; rfl,
    show ⟪paramTangent (xzCylindricalSurface x z) p.1 1, euclid3UnitZ⟫_ℝ = 0 by
      rw [hpt1, inner_euclid3UnitZ_right]; simp,
    hI00, hI11, gaussCurvature_xzCylindricalSurface hx hz p.2,
    show ⟪euclid3UnitZ, unitNormal (xzCylindricalSurface x z) p.1⟫_ℝ = deriv x s / Real.sqrt v2 by
      rw [hN, real_inner_smul_right, inner_euclid3UnitZ_left]; simp [div_eq_inv_mul], hH]
  change (deriv z s ^ 2 / v2 + 0 ^ 2 / 1) / 2 + 0 - deriv x s / Real.sqrt v2 *
      ((deriv x s * deriv (deriv z) s - deriv z s * deriv (deriv x) s) /
        (2 * v2 * Real.sqrt v2)) =
    (deriv z s ^ 2 / v2 -
      deriv x s * (deriv x s * deriv (deriv z) s - deriv z s * deriv (deriv x) s) / v2 ^ 2) / 2
  field_simp [hv2_ne, hsqrt_ne]; rw [Real.sq_sqrt hv2_pos.le]; ring

/-- Regularity (`normalCross ≠ 0`) of `xzCylindricalSurface x z` for a smooth unit-speed curve. -/
theorem normalCross_xzCylindricalSurface_ne_zero_of_unit_speed {I : Opens ℝ} {x z : ℝ → ℝ}
    (hx : ContDiffOn ℝ ∞ x I) (hz : ContDiffOn ℝ ∞ z I)
    (hspeed : ∀ s ∈ I, deriv x s ^ 2 + deriv z s ^ 2 = 1) :
    ∀ q ∈ cylindricalDomain I, normalCross (xzCylindricalSurface x z) q ≠ 0 :=
  normalCross_xzCylindricalSurface_ne_zero hx hz fun s hs ↦ by rw [hspeed s hs]; exact one_ne_zero
private theorem deriv_mul_deriv_deriv_add_eq_zero {s : Set ℝ} (hs_open : IsOpen s) {x z : ℝ → ℝ}
    (hx : ContDiffOn ℝ ∞ x s) (hz : ContDiffOn ℝ ∞ z s)
    (hspeed : ∀ t ∈ s, deriv x t ^ 2 + deriv z t ^ 2 = 1) {t : ℝ} (ht : t ∈ s) :
    deriv x t * deriv (deriv x) t + deriv z t * deriv (deriv z) t = 0 := by
  have hhd : HasDerivAt (fun u ↦ deriv x u ^ 2 + deriv z u ^ 2)
      (2 * deriv x t * deriv (deriv x) t + 2 * deriv z t * deriv (deriv z) t) t := by
    convert HasDerivAt.add (f := fun u ↦ deriv x u ^ 2) (g := fun u ↦ deriv z u ^ 2)
      ((diffAt_deriv_of_contDiffOn hs_open hx ht).hasDerivAt.pow 2)
      ((diffAt_deriv_of_contDiffOn hs_open hz ht).hasDerivAt.pow 2) using 1
    ring
  have hev : (fun u ↦ deriv x u ^ 2 + deriv z u ^ 2) =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) := by
    filter_upwards [hs_open.mem_nhds ht] with u hu using hspeed u hu
  linarith [hhd.unique ((hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq hev)]
/-- **Unit-speed `xz`-cylindrical sectional curvature**: `K = (z'(s)² - z''(s)) / 2`. -/
theorem surfaceCanonicalSnmSecCurvature_xzCylindricalSurface {I : Opens ℝ} {x z : ℝ → ℝ}
    (hx : ContDiffOn ℝ ∞ x I) (hz : ContDiffOn ℝ ∞ z I)
    (hspeed : ∀ s ∈ I, deriv x s ^ 2 + deriv z s ^ 2 = 1)
    (hσ : ContDiffOn ℝ ∞ (xzCylindricalSurface x z) (cylindricalDomain I))
    (hreg : ∀ q ∈ cylindricalDomain I, normalCross (xzCylindricalSurface x z) q ≠ 0)
    (p : cylindricalDomain I) :
    surfaceCanonicalSnmSecCurvature (cylindricalDomain I) (xzCylindricalSurface x z)
        hσ hreg euclid3UnitZ p = (deriv z (p.1 0) ^ 2 - deriv (deriv z) (p.1 0)) / 2 := by
  rw [surfaceCanonicalSnmSecCurvature_xzCylindricalSurface_of_regular hx hz
    (fun s hs ↦ by rw [hspeed s hs]; exact one_ne_zero) hσ hreg p]
  have hs := hspeed (p.1 0) p.2
  have hd := deriv_mul_deriv_deriv_add_eq_zero I.isOpen hx hz hspeed p.2
  have hkey : deriv x (p.1 0) *
      (deriv x (p.1 0) * deriv (deriv z) (p.1 0) - deriv z (p.1 0) * deriv (deriv x) (p.1 0)) =
      deriv (deriv z) (p.1 0) := by
    linear_combination deriv (deriv z) (p.1 0) * hs - deriv z (p.1 0) * hd
  rw [hs, hkey]; ring
/-- **Riccati ODE equivalence**: constant curvature `K` under `euclid3UnitZ` holds iff
`∀ s ∈ I, deriv (deriv z) s = deriv z s ^ 2 - 2 * K`. -/
theorem surfaceCanonicalSnmSecCurvature_xzCylindricalSurface_eq_const_iff {I : Opens ℝ}
    {x z : ℝ → ℝ} (hx : ContDiffOn ℝ ∞ x I) (hz : ContDiffOn ℝ ∞ z I)
    (hspeed : ∀ s ∈ I, deriv x s ^ 2 + deriv z s ^ 2 = 1)
    (hσ : ContDiffOn ℝ ∞ (xzCylindricalSurface x z) (cylindricalDomain I))
    (hreg : ∀ q ∈ cylindricalDomain I, normalCross (xzCylindricalSurface x z) q ≠ 0) (K : ℝ) :
    (∀ p : cylindricalDomain I,
        surfaceCanonicalSnmSecCurvature (cylindricalDomain I) (xzCylindricalSurface x z)
          hσ hreg euclid3UnitZ p = K) ↔
      ∀ s ∈ I, deriv (deriv z) s = deriv z s ^ 2 - 2 * K := by
  constructor
  · intro hK s hs
    have hp := hK ⟨toLp 2 ![s, 0], hs⟩
    rw [surfaceCanonicalSnmSecCurvature_xzCylindricalSurface hx hz hspeed hσ hreg] at hp
    change (deriv z s ^ 2 - deriv (deriv z) s) / 2 = K at hp; linarith
  · intro hode p
    rw [surfaceCanonicalSnmSecCurvature_xzCylindricalSurface hx hz hspeed hσ hreg,
      hode (p.1 0) p.2]; ring

/-- Vanishing signed curvature `x'(t) z''(t) - z'(t) x''(t) = 0` on `s ⊆ ℝ`. -/
def IsPlanarXzCurveOn (x z : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, deriv x t * deriv (deriv z) t - deriv z t * deriv (deriv x) t = 0
/-- Unfolding identity for `IsPlanarXzCurveOn`. -/
theorem isPlanarXzCurveOn_def (x z : ℝ → ℝ) (s : Set ℝ) :
    IsPlanarXzCurveOn x z s =
      (∀ t ∈ s, deriv x t * deriv (deriv z) t - deriv z t * deriv (deriv x) t = 0) := by rfl
/-- Logical characterization of `IsPlanarXzCurveOn`. -/
@[simp, grind =] theorem isPlanarXzCurveOn_iff (x z : ℝ → ℝ) (s : Set ℝ) :
    IsPlanarXzCurveOn x z s ↔
      ∀ t ∈ s, deriv x t * deriv (deriv z) t - deriv z t * deriv (deriv x) t = 0 := by rfl
/-- Monotonicity of `IsPlanarXzCurveOn` with respect to subset inclusion. -/
theorem IsPlanarXzCurveOn.mono {x z : ℝ → ℝ} {s u : Set ℝ} (h : IsPlanarXzCurveOn x z s)
    (hus : u ⊆ s) : IsPlanarXzCurveOn x z u := fun t ht ↦ h t (hus ht)
/-- On open `s`, `IsPlanarXzCurveOn` is equivalent to vanishing `cylindricalSignedCurvature`. -/
theorem isPlanarXzCurveOn_iff_cylindricalSignedCurvature_eq_zero {s : Set ℝ} (hs_open : IsOpen s)
    {x z : ℝ → ℝ} (hx : ContDiffOn ℝ ∞ x s) (hz : ContDiffOn ℝ ∞ z s) :
    IsPlanarXzCurveOn x z s ↔
      ∀ t ∈ s, cylindricalSignedCurvature (xzCurve x z) euclid3UnitY t = 0 :=
  forall₂_congr fun _ ht ↦ by rw [cylindricalSignedCurvature_xzCurve hs_open hx hz ht]

private theorem deriv_eq_of_affine_on {s : Set ℝ} (hs_open : IsOpen s) {f : ℝ → ℝ} {a c : ℝ}
    (hf : ∀ t ∈ s, f t = a * t + c) {t : ℝ} (ht : t ∈ s) : deriv f t = a := by
  have hev : f =ᶠ[𝓝 t] fun v ↦ a * v + c := by
    filter_upwards [hs_open.mem_nhds ht] with v hv using hf v hv
  simpa using (((hasDerivAt_id t).const_mul a |>.add_const c).congr_of_eventuallyEq hev).deriv
/-- Any curve `(x, z)` that is affine-linear on an open set `s` satisfies `IsPlanarXzCurveOn`. -/
theorem isPlanarXzCurveOn_of_affine {s : Set ℝ} (hs_open : IsOpen s) {x z : ℝ → ℝ}
    {a x₀ b z₀ : ℝ} (haff : ∀ t ∈ s, x t = a * t + x₀ ∧ z t = b * t + z₀) :
    IsPlanarXzCurveOn x z s := by
  intro t ht
  have hevx : deriv x =ᶠ[𝓝 t] fun _ ↦ a := by
    filter_upwards [hs_open.mem_nhds ht] with u hu
      using deriv_eq_of_affine_on hs_open (fun v hv ↦ (haff v hv).1) hu
  have hevz : deriv z =ᶠ[𝓝 t] fun _ ↦ b := by
    filter_upwards [hs_open.mem_nhds ht] with u hu
      using deriv_eq_of_affine_on hs_open (fun v hv ↦ (haff v hv).2) hu
  rw [((hasDerivAt_const t a).congr_of_eventuallyEq hevx).deriv,
    ((hasDerivAt_const t b).congr_of_eventuallyEq hevz).deriv]; ring
/-- **Equivalence of `IsPlanarXzCurveOn` with `z'' = 0` on open sets** for unit-speed `(x, z)`. -/
theorem isPlanarXzCurveOn_iff_deriv_deriv_z_eq_zero {s : Set ℝ} (hs_open : IsOpen s)
    {x z : ℝ → ℝ} (hx : ContDiffOn ℝ ∞ x s) (hz : ContDiffOn ℝ ∞ z s)
    (hspeed : ∀ t ∈ s, deriv x t ^ 2 + deriv z t ^ 2 = 1) :
    IsPlanarXzCurveOn x z s ↔ ∀ t ∈ s, deriv (deriv z) t = 0 := by
  constructor
  · intro hplan t ht
    linear_combination deriv x t * hplan t ht +
      deriv z t * deriv_mul_deriv_deriv_add_eq_zero hs_open hx hz hspeed ht -
      deriv (deriv z) t * hspeed t ht
  · intro hz'' t ht
    rw [hz'' t ht, mul_zero, zero_sub, neg_eq_zero]
    by_cases hx' : deriv x t = 0
    · obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hs_open.mem_nhds ht)
      have hsub : Set.Ioo (t - ε) (t + ε) ⊆ s := by simpa [Real.ball_eq_Ioo] using hball
      have hdz_const : ∀ u ∈ Set.Ioo (t - ε) (t + ε), deriv z u = deriv z t := fun u hu ↦
        isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
          (fun v hv ↦ (diffAt_deriv_of_contDiffOn hs_open hz (hsub hv)).differentiableWithinAt)
          (fun v hv ↦ hz'' v (hsub hv)) hu ⟨by linarith, by linarith⟩
      have hevx : deriv x =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Ioo_mem_nhds (by linarith : t - ε < t) (by linarith : t < t + ε)]
          with u hu
        have hu1 := hspeed u (hsub hu); have ht1 := hspeed t ht; rw [hdz_const u hu] at hu1
        rw [hx'] at ht1; exact pow_eq_zero_iff two_ne_zero |>.mp (by linarith : deriv x u ^ 2 = 0)
      rw [((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hevx).deriv, mul_zero]
    · have h2 := deriv_mul_deriv_deriv_add_eq_zero hs_open hx hz hspeed ht
      rw [hz'' t ht, mul_zero, add_zero] at h2
      rw [(mul_eq_zero.mp h2).resolve_left hx', mul_zero]
/-- **Affine straight-line characterization of `IsPlanarXzCurveOn`** on preconnected open sets for
smooth unit-speed curves `(x, z)`. -/
theorem isPlanarXzCurveOn_iff_affine {s : Set ℝ} (hs_open : IsOpen s) (hs_conn : IsPreconnected s)
    {x z : ℝ → ℝ} (hx : ContDiffOn ℝ ∞ x s) (hz : ContDiffOn ℝ ∞ z s)
    (hspeed : ∀ t ∈ s, deriv x t ^ 2 + deriv z t ^ 2 = 1) :
    IsPlanarXzCurveOn x z s ↔
      ∃ a x₀ b z₀ : ℝ, ∀ t ∈ s, x t = a * t + x₀ ∧ z t = b * t + z₀ := by
  constructor
  · intro hplan
    have hz'' := (isPlanarXzCurveOn_iff_deriv_deriv_z_eq_zero hs_open hx hz hspeed).mp hplan
    have hx'' : ∀ t ∈ s, deriv (deriv x) t = 0 := fun t ht ↦ by
      linear_combination deriv x t * deriv_mul_deriv_deriv_add_eq_zero hs_open hx hz hspeed ht -
        deriv z t * hplan t ht - deriv (deriv x) t * hspeed t ht
    obtain ⟨a, ha⟩ := hs_open.exists_is_const_of_deriv_eq_zero hs_conn
      (fun t ht ↦ (diffAt_deriv_of_contDiffOn hs_open hx ht).differentiableWithinAt) hx''
    obtain ⟨b, hb⟩ := hs_open.exists_is_const_of_deriv_eq_zero hs_conn
      (fun t ht ↦ (diffAt_deriv_of_contDiffOn hs_open hz ht).differentiableWithinAt) hz''
    obtain ⟨x₀, hx₀⟩ := hs_open.exists_eq_add_of_deriv_eq hs_conn
      (hx.differentiableOn (by simp)) (differentiableOn_id.const_mul a) fun t ht ↦ by
        simpa using ha t ht
    obtain ⟨z₀, hz₀⟩ := hs_open.exists_eq_add_of_deriv_eq hs_conn
      (hz.differentiableOn (by simp)) (differentiableOn_id.const_mul b) fun t ht ↦ by
        simpa using hb t ht
    exact ⟨a, x₀, b, z₀, fun t ht ↦ ⟨hx₀ ht, hz₀ ht⟩⟩
  · rintro ⟨a, x₀, b, z₀, haff⟩; exact isPlanarXzCurveOn_of_affine hs_open haff
end
end Papers.arxiv_2405_12831
end
