module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prabal S. Negi, "Asymptotic
   Center--Manifold for the Navier--Stokes", arXiv:2411.03727 (v1),
   https://arxiv.org/abs/2411.03727v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Papers.arxiv_2411_03727.Defs
import Mathlib.LinearAlgebra.Span.Defs

/-!
# Spectral Properties of the Extended Navier--Stokes Matrix Pencil

This module formalizes Section 2.3 (`The Extended Problem`, Eqs. (10)--(12)) of Prabal S. Negi,
*Asymptotic Center--Manifold for the Navier--Stokes* (`arXiv:2411.03727v1`), under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2411_03727.IsPencilEigenpair`: generalized eigenpair predicate
  $\mathcal{L}\mathbb{v} = \lambda\mathsf{B}\mathbb{v}$ for a linear matrix pencil `(L, B)`,
  with `@[simp] isPencilEigenpair_iff`.
- `Papers.arxiv_2411_03727.isPencilEigenpair_ext_of_std`: embedding of any standard eigenpair
  $(\lambda, \mathbb{v})$ into an extended eigenpair $(\lambda, \lceil \mathbb{v} \rceil)$ of
  $(\widehat{\mathcal{L}}, \widehat{\mathsf{B}})$.
- `Papers.arxiv_2411_03727.isPencilEigenpair_ext_zero_iff`: characterization of the zero-mode
  parameter eigenvector equation $\mathcal{L}\mathbb{v}_0 - \zeta_0 \lceil \boldsymbol{f}_0 \rceil
  = 0$ (Eq. (10)).
- `Papers.arxiv_2411_03727.isPencilEigenpair_extAdjoint_zero`: exact adjoint parameter mode
  $((0, 0), \zeta_0^{\dagger})$ at $\lambda_0^* = 0$.
- `Papers.arxiv_2411_03727.extAdjointScale`,
  `Papers.arxiv_2411_03727.isPencilEigenpair_extAdjoint_of_std`: parameter-component scaling
  $\zeta^{\dagger} = -\langle \boldsymbol{f}_0, \boldsymbol{v}^{\dagger} \rangle / \lambda^*$
  lifting nonzero-eigenvalue standard adjoint modes to $(\widehat{\mathcal{L}},
  \widehat{\mathsf{B}})^{\dagger}$.
- `Papers.arxiv_2411_03727.extInner_extMassOpB_eq`,
  `Papers.arxiv_2411_03727.extInner_extMassOpB_param_cross`: block decomposition of
  $\langle \widehat{\mathbb{v}}^{\dagger}, \widehat{\mathsf{B}}\widehat{\mathbb{v}} \rangle$
  and cross-orthogonality between lifted nonzero-eigenvalue adjoint modes and the parameter mode.
- `Papers.arxiv_2411_03727.extDirectBasis`, `Papers.arxiv_2411_03727.extAdjointBasis`,
  `Papers.arxiv_2411_03727.extBiorthogonality_complete`: full $(n+1) \times (n+1)$ extended
  biorthogonality $\langle \widehat{\mathbb{v}}_i^{\dagger},
  \widehat{\mathsf{B}}\widehat{\mathbb{v}}_j \rangle = \delta_{i,j}$ (Eq. (12)).
- `Papers.arxiv_2411_03727.extEigenvector_snd_eq_zero_of_ne_zero`: vanishing of the parameter
  coordinate $\eta$ on all eigenvectors (and generalized eigenvectors) with nonzero eigenvalue,
  hence throughout the stable subspace.

## Source correspondence

- Section 2.2 (`The Standard Problem`, Eq. (5)): `IsPencilEigenpair`,
  `stdInner_massOpB_eq_zero_of_ne`.
- Section 2.3 (`The Extended Problem`, lines 199--246, Eqs. (10)--(12)):
  `isPencilEigenpair_ext_of_std`, `isPencilEigenpair_ext_zero_iff`,
  `isPencilEigenpair_extAdjoint_zero`, `extAdjointScale`, `isPencilEigenpair_extAdjoint_of_std`,
  `extInner_extMassOpB_eq`, `extInner_extMassOpB_param_cross`, `extBiorthogonality_complete`,
  `extEigenvector_snd_eq_zero_of_ne_zero`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_03727

open scoped InnerProductSpace

/-! ### Generalized Pencil Eigenpairs and Standard Biorthogonality -/

/-- Generalized eigenpair predicate $\mathcal{L}\mathbb{v} = \lambda\mathsf{B}\mathbb{v}$ for
a complex linear matrix pencil `(L, B)`. -/
def IsPencilEigenpair {E : Type*} [AddCommMonoid E] [Module ℂ E]
    (L B : E →ₗ[ℂ] E) (lam : ℂ) (v : E) : Prop :=
  L v = lam • B v

lemma isPencilEigenpair_def {E : Type*} [AddCommMonoid E] [Module ℂ E] :
    IsPencilEigenpair (E := E) = fun L B lam v ↦ L v = lam • B v := rfl

@[simp]
lemma isPencilEigenpair_iff {E : Type*} [AddCommMonoid E] [Module ℂ E]
    (L B : E →ₗ[ℂ] E) (lam : ℂ) (v : E) :
    IsPencilEigenpair L B lam v ↔ L v = lam • B v := Iff.rfl

lemma isPencilEigenpair_add {E : Type*} [AddCommMonoid E] [Module ℂ E]
    {L B : E →ₗ[ℂ] E} {lam : ℂ} {v₁ v₂ : E}
    (hv₁ : IsPencilEigenpair L B lam v₁) (hv₂ : IsPencilEigenpair L B lam v₂) :
    IsPencilEigenpair L B lam (v₁ + v₂) := by
  simp only [isPencilEigenpair_iff] at hv₁ hv₂ ⊢
  simp [hv₁, hv₂, smul_add]

lemma isPencilEigenpair_smul {E : Type*} [AddCommMonoid E] [Module ℂ E]
    {L B : E →ₗ[ℂ] E} {lam : ℂ} (c : ℂ) {v : E}
    (hv : IsPencilEigenpair L B lam v) :
    IsPencilEigenpair L B lam (c • v) := by
  simp only [isPencilEigenpair_iff] at hv ⊢
  simp [hv, smul_comm c lam]

/-- Standard biorthogonality for distinct eigenvalues: if $\mathcal{L}^{\dagger}\mathbb{v}^{\dagger}
= \lambda^* \mathsf{B}\mathbb{v}^{\dagger}$ and $\mathcal{L}\mathbb{v} = \mu\mathsf{B}\mathbb{v}$
with $\lambda \neq \mu$, then $\langle \mathbb{v}^{\dagger}, \mathsf{B}\mathbb{v} \rangle = 0$. -/
theorem stdInner_massOpB_eq_zero_of_ne {U P : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℂ U] [NormedAddCommGroup P] [InnerProductSpace ℂ P]
    {L LAdj : (U × P) →ₗ[ℂ] (U × P)}
    (hAdj : ∀ u₁ u₂, stdInner (LAdj u₁) u₂ = stdInner u₁ (L u₂))
    {lam mu : ℂ} (hne : lam ≠ mu) {vAdj v : U × P}
    (hvAdj : IsPencilEigenpair LAdj massOpB (starRingEnd ℂ lam) vAdj)
    (hv : IsPencilEigenpair L massOpB mu v) :
    stdInner vAdj (massOpB v) = 0 := by
  have hLAdj : stdInner (LAdj vAdj) v = lam * stdInner vAdj (massOpB v) := by
    rw [(isPencilEigenpair_iff _ _ _ _).mp hvAdj, stdInner_smul_left, starRingEnd_self_apply,
      stdInner_massOpB_left, stdInner_massOpB_right]
  have hL : stdInner vAdj (L v) = mu * stdInner vAdj (massOpB v) := by
    rw [(isPencilEigenpair_iff _ _ _ _).mp hv, stdInner_smul_right]
  have heq : lam * stdInner vAdj (massOpB v) = mu * stdInner vAdj (massOpB v) := by
    rw [← hLAdj, ← hL, hAdj vAdj v]
  have hmul : (lam - mu) * stdInner vAdj (massOpB v) = 0 := by
    linear_combination heq
  exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne)

/-! ### Direct Extended Eigenmodes, Parameter Mode, and Vanishing of `η` -/

/-- A ceiling-embedded state $\lceil \mathbb{v} \rceil = (\mathbb{v}, 0)$ is a generalized
eigenmode of $(\widehat{\mathcal{L}}, \widehat{\mathsf{B}})$ at $\lambda$ if and only if
$\mathbb{v}$ is a generalized eigenmode of $(\mathcal{L}, \mathsf{B})$ at $\lambda$. -/
theorem isPencilEigenpair_ext_ceilState_iff {U P : Type*} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup P] [Module ℂ P]
    (L : (U × P) →ₗ[ℂ] (U × P)) (f₀ : U) (lam : ℂ) (v : U × P) :
    IsPencilEigenpair (extLinearOp L f₀) extMassOpB lam (ceilState v) ↔
      IsPencilEigenpair L massOpB lam v := by
  simp [isPencilEigenpair_iff]

/-- Every eigenpair $\{\lambda, \mathbb{v}\}$ of the standard pencil $(\mathcal{L}, \mathsf{B})$
extends trivially to an eigenpair $\{\lambda, \lceil \mathbb{v} \rceil\}$ of the extended pencil
$(\widehat{\mathcal{L}}, \widehat{\mathsf{B}})$ (Section 2.3). -/
theorem isPencilEigenpair_ext_of_std {U P : Type*} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup P] [Module ℂ P]
    {L : (U × P) →ₗ[ℂ] (U × P)} (f₀ : U) {lam : ℂ} {v : U × P}
    (hv : IsPencilEigenpair L massOpB lam v) :
    IsPencilEigenpair (extLinearOp L f₀) extMassOpB lam (ceilState v) :=
  (isPencilEigenpair_ext_ceilState_iff L f₀ lam v).mpr hv

/-- Parameter-mode eigenvalue equation at $\lambda_0 = 0$: $(\mathbb{v}_0, \zeta_0)$ is an
eigenmode of $(\widehat{\mathcal{L}}, \widehat{\mathsf{B}})$ at eigenvalue $0$ if and only if
$\mathcal{L}\mathbb{v}_0 - \zeta_0 \lceil \boldsymbol{f}_0 \rceil = 0$ (Eq. (10)). -/
theorem isPencilEigenpair_ext_zero_iff {U P : Type*} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup P] [Module ℂ P]
    (L : (U × P) →ₗ[ℂ] (U × P)) (f₀ : U) (v₀ : U × P) (ζ₀ : ℂ) :
    IsPencilEigenpair (extLinearOp L f₀) extMassOpB 0 (v₀, ζ₀) ↔
      L v₀ - ζ₀ • ceilVel f₀ = 0 := by
  simp [extLinearOp_apply]

theorem isPencilEigenpair_ext_zero_iff_eq {U P : Type*} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup P] [Module ℂ P]
    (L : (U × P) →ₗ[ℂ] (U × P)) (f₀ : U) (v₀ : U × P) (ζ₀ : ℂ) :
    IsPencilEigenpair (extLinearOp L f₀) extMassOpB 0 (v₀, ζ₀) ↔
      L v₀ = ζ₀ • ceilVel f₀ := by
  rw [isPencilEigenpair_ext_zero_iff, sub_eq_zero]

/-- For any nonzero eigenvalue $\lambda \neq 0$, the parameter component $\eta$ of an extended
eigenvector $(\mathbb{v}, \eta)$ of $(\widehat{\mathcal{L}}, \widehat{\mathsf{B}})$ vanishes
(Section 2.3). -/
theorem extEigenvector_snd_eq_zero_of_ne_zero {U P : Type*} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup P] [Module ℂ P]
    {L : (U × P) →ₗ[ℂ] (U × P)} {f₀ : U} {lam : ℂ} {v : U × P} {η : ℂ}
    (h : IsPencilEigenpair (extLinearOp L f₀) extMassOpB lam (v, η)) (hlam : lam ≠ 0) :
    η = 0 := by
  rw [isPencilEigenpair_iff, extLinearOp_apply, extMassOpB_apply] at h
  have hsnd : (0 : ℂ) = lam * η := by
    simpa [smul_eq_mul] using congrArg Prod.snd h
  exact (mul_eq_zero.mp hsnd.symm).resolve_left hlam

/-- Characterization of nonzero-eigenvalue eigenmodes of
$(\widehat{\mathcal{L}}, \widehat{\mathsf{B}})$: for $\lambda \neq 0$, $(\mathbb{v}, \eta)$ is
an extended eigenmode if and only if $\mathbb{v}$ is a standard eigenmode and $\eta = 0$. -/
theorem isPencilEigenpair_ext_iff_of_ne_zero {U P : Type*} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup P] [Module ℂ P]
    (L : (U × P) →ₗ[ℂ] (U × P)) (f₀ : U) {lam : ℂ} (hlam : lam ≠ 0) (v : U × P) (η : ℂ) :
    IsPencilEigenpair (extLinearOp L f₀) extMassOpB lam (v, η) ↔
      IsPencilEigenpair L massOpB lam v ∧ η = 0 := by
  constructor
  · intro h
    have hη := extEigenvector_snd_eq_zero_of_ne_zero h hlam
    subst hη
    exact ⟨(isPencilEigenpair_ext_ceilState_iff L f₀ lam v).mp h, rfl⟩
  · rintro ⟨hv, rfl⟩
    exact isPencilEigenpair_ext_of_std f₀ hv

private lemma extPencil_pow_snd {U P : Type*} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup P] [Module ℂ P]
    (L : (U × P) →ₗ[ℂ] (U × P)) (f₀ : U) (lam : ℂ) :
    ∀ k : ℕ, ∀ w : (U × P) × ℂ,
      ((((extLinearOp L f₀ - lam • extMassOpB : Module.End ℂ ((U × P) × ℂ)) ^
        (k + 1))) w).2 = (-lam) ^ (k + 1) * w.2
  | 0, w => by
      simp [pow_one, extLinearOp_apply, extMassOpB_apply, smul_eq_mul]
  | k + 1, w => by
      rw [pow_succ, mul_apply_eq_comp]
      have hsnd := extPencil_pow_snd L f₀ lam k
        ((extLinearOp L f₀ - lam • extMassOpB : Module.End ℂ ((U × P) × ℂ)) w)
      rw [hsnd]
      simp [extLinearOp_apply, extMassOpB_apply, smul_eq_mul, pow_succ]
      ring

/-- Even for generalized eigenvectors satisfying
$(\widehat{\mathcal{L}} - \lambda\widehat{\mathsf{B}})^k(\mathbb{v}, \eta) = 0$ ($k \ge 1$) with
$\lambda \neq 0$, the parameter component $\eta$ vanishes identically. -/
theorem extGeneralizedEigenvector_snd_eq_zero_of_ne_zero {U P : Type*} [AddCommGroup U]
    [Module ℂ U] [AddCommGroup P] [Module ℂ P]
    {L : (U × P) →ₗ[ℂ] (U × P)} {f₀ : U} {lam : ℂ} {k : ℕ} (hk : 0 < k)
    {v : U × P} {η : ℂ}
    (h : ((extLinearOp L f₀ - lam • extMassOpB : Module.End ℂ ((U × P) × ℂ)) ^ k)
      (v, η) = 0)
    (hlam : lam ≠ 0) :
    η = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  have hsnd :
      (((extLinearOp L f₀ - lam • extMassOpB : Module.End ℂ ((U × P) × ℂ)) ^ (m + 1))
        (v, η)).2 = 0 := by
    rw [h]; rfl
  rw [extPencil_pow_snd] at hsnd
  have hpow : (-lam) ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) (neg_ne_zero.mpr hlam)
  exact (mul_eq_zero.mp hsnd).resolve_left hpow

/-- Any vector in the $\mathbb{C}$-linear span of extended vectors whose parameter component
vanishes also has vanishing parameter component (hence stable-subspace elements satisfy
$\eta = 0$). -/
theorem extStableSpan_snd_eq_zero {U P : Type*} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup P] [Module ℂ P]
    {S : Set ((U × P) × ℂ)} (hS : ∀ w ∈ S, w.2 = 0)
    {u : (U × P) × ℂ} (hu : u ∈ Submodule.span ℂ S) :
    u.2 = 0 := by
  let kerSnd : Submodule ℂ ((U × P) × ℂ) := LinearMap.ker (LinearMap.snd ℂ (U × P) ℂ)
  have hle : Submodule.span ℂ S ≤ kerSnd :=
    Submodule.span_le.mpr fun w hw ↦ by simp [kerSnd, hS w hw]
  simpa [kerSnd] using hle hu

/-! ### Adjoint Extended Eigenmodes (Eq. (11)) -/

/-- Exact adjoint parameter mode at $\lambda_0^* = 0$: $((0, 0), \zeta_0^{\dagger})$ is an
eigenmode of $(\widehat{\mathcal{L}}, \widehat{\mathsf{B}})^{\dagger}$ at eigenvalue $0$ for any
$\zeta_0^{\dagger} \in \mathbb{C}$ (Section 2.3). -/
theorem isPencilEigenpair_extAdjoint_zero {U P : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℂ U] [NormedAddCommGroup P] [InnerProductSpace ℂ P]
    (LAdj : (U × P) →ₗ[ℂ] (U × P)) (f₀ : U) (ζ₀Adj : ℂ) :
    IsPencilEigenpair (extAdjointOp LAdj f₀) extMassOpB 0 ((0, 0), ζ₀Adj) := by
  simp [extAdjointOp_apply, ← Prod.zero_eq_mk]

theorem isPencilEigenpair_extAdjoint_zero_iff {U P : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℂ U] [NormedAddCommGroup P] [InnerProductSpace ℂ P]
    (LAdj : (U × P) →ₗ[ℂ] (U × P)) (f₀ : U) (vAdj : U × P) (ζAdj : ℂ) :
    IsPencilEigenpair (extAdjointOp LAdj f₀) extMassOpB 0 (vAdj, ζAdj) ↔
      LAdj vAdj = 0 ∧ ⟪f₀, vAdj.1⟫_ℂ = 0 := by
  simp [extAdjointOp_apply]

/-- Parameter-component scaling
$\zeta^{\dagger} = -\langle \boldsymbol{f}_0, \boldsymbol{v}^{\dagger} \rangle / \lambda^*$
for extending a nonzero-eigenvalue standard adjoint mode to
$(\widehat{\mathcal{L}}, \widehat{\mathsf{B}})^{\dagger}$ (Section 2.3). -/
noncomputable def extAdjointScale {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    (f₀ vAdj : U) (lam : ℂ) : ℂ :=
  -⟪f₀, vAdj⟫_ℂ / starRingEnd ℂ lam

lemma extAdjointScale_def {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U] :
    extAdjointScale (U := U) = fun f₀ vAdj lam ↦ -⟪f₀, vAdj⟫_ℂ / starRingEnd ℂ lam := rfl

@[simp]
lemma extAdjointScale_apply {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    (f₀ vAdj : U) (lam : ℂ) :
    extAdjointScale f₀ vAdj lam = -⟪f₀, vAdj⟫_ℂ / starRingEnd ℂ lam := rfl

lemma starRingEnd_extAdjointScale {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    (f₀ vAdj : U) (lam : ℂ) :
    starRingEnd ℂ (extAdjointScale f₀ vAdj lam) = -⟪vAdj, f₀⟫_ℂ / lam := by
  rw [extAdjointScale_apply, map_div₀, map_neg, inner_conj_symm, starRingEnd_self_apply]

/-- Lifting a nonzero-eigenvalue standard adjoint eigenmode $\{\lambda^*, \mathbb{v}^{\dagger}\}$
of $(\mathcal{L}, \mathsf{B})^{\dagger}$ to an eigenmode
$\{\lambda^*, (\mathbb{v}^{\dagger}, \zeta^{\dagger})\}$ of
$(\widehat{\mathcal{L}}, \widehat{\mathsf{B}})^{\dagger}$ with
$\zeta^{\dagger} = -\langle \boldsymbol{f}_0, \boldsymbol{v}^{\dagger} \rangle / \lambda^*$
(Section 2.3). -/
theorem isPencilEigenpair_extAdjoint_of_std {U P : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℂ U] [NormedAddCommGroup P] [InnerProductSpace ℂ P]
    {LAdj : (U × P) →ₗ[ℂ] (U × P)} (f₀ : U) {lam : ℂ} (hlam : lam ≠ 0) {vAdj : U × P}
    (hvAdj : IsPencilEigenpair LAdj massOpB (starRingEnd ℂ lam) vAdj) :
    IsPencilEigenpair (extAdjointOp LAdj f₀) extMassOpB (starRingEnd ℂ lam)
      (vAdj, extAdjointScale f₀ vAdj.1 lam) := by
  have hstar : starRingEnd ℂ lam ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hlam
  rw [isPencilEigenpair_iff] at hvAdj ⊢
  rw [extAdjointOp_apply, extMassOpB_apply, Prod.smul_mk, hvAdj]
  refine Prod.ext rfl ?_
  rw [smul_eq_mul, extAdjointScale_apply, mul_div_cancel₀ _ hstar]

/-- Characterization of nonzero-eigenvalue extended adjoint eigenmodes: for $\lambda \neq 0$,
$(\mathbb{v}^{\dagger}, \zeta^{\dagger})$ is an eigenmode of
$(\widehat{\mathcal{L}}, \widehat{\mathsf{B}})^{\dagger}$ at $\lambda^*$ if and only if
$\mathbb{v}^{\dagger}$ is a standard adjoint eigenmode at $\lambda^*$ and
$\zeta^{\dagger} = \mathrm{extAdjointScale}\, \boldsymbol{f}_0\, \boldsymbol{v}^{\dagger}\,
\lambda$. -/
theorem isPencilEigenpair_extAdjoint_iff_of_ne_zero {U P : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℂ U] [NormedAddCommGroup P] [InnerProductSpace ℂ P]
    (LAdj : (U × P) →ₗ[ℂ] (U × P)) (f₀ : U) {lam : ℂ} (hlam : lam ≠ 0)
    (vAdj : U × P) (ζAdj : ℂ) :
    IsPencilEigenpair (extAdjointOp LAdj f₀) extMassOpB (starRingEnd ℂ lam) (vAdj, ζAdj) ↔
      IsPencilEigenpair LAdj massOpB (starRingEnd ℂ lam) vAdj ∧
        ζAdj = extAdjointScale f₀ vAdj.1 lam := by
  have hstar : starRingEnd ℂ lam ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hlam
  rw [isPencilEigenpair_iff, isPencilEigenpair_iff, extAdjointOp_apply, extMassOpB_apply,
    Prod.smul_mk, Prod.mk.injEq, smul_eq_mul, extAdjointScale_apply]
  refine and_congr_right fun _ ↦ ?_
  rw [eq_div_iff hstar, mul_comm, eq_comm]

/-! ### Extended Biorthogonality and Full `(n + 1) × (n + 1)` Basis (Eq. (12)) -/

lemma extInner_extMassOpB_left {U P : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [NormedAddCommGroup P] [InnerProductSpace ℂ P] (w₁ w₂ : (U × P) × ℂ) :
    extInner (extMassOpB w₁) w₂ = extInner w₁ (extMassOpB w₂) := by
  simp [extMassOpB_apply]

/-- Block expansion of the extended mass-weighted inner product
$\langle (\mathbb{v}^{\dagger}, \zeta^{\dagger}), \widehat{\mathsf{B}}(\mathbb{v}, \zeta) \rangle
= \langle \mathbb{v}^{\dagger}, \mathsf{B}\mathbb{v} \rangle + (\zeta^{\dagger})^* \zeta$
(Eq. (12)). -/
theorem extInner_extMassOpB_eq {U P : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [NormedAddCommGroup P] [InnerProductSpace ℂ P]
    (vAdj : U × P) (ζAdj : ℂ) (v : U × P) (ζ : ℂ) :
    extInner (vAdj, ζAdj) (extMassOpB (v, ζ)) =
      stdInner vAdj (massOpB v) + starRingEnd ℂ ζAdj * ζ := rfl

lemma extInner_extMassOpB_ceilState_right {U P : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℂ U] [NormedAddCommGroup P] [InnerProductSpace ℂ P]
    (vAdj : U × P) (ζAdj : ℂ) (v : U × P) :
    extInner (vAdj, ζAdj) (extMassOpB (ceilState v)) = stdInner vAdj (massOpB v) := by
  simp [ceilState_apply]

lemma extInner_extMassOpB_paramAdj_left {U P : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℂ U] [NormedAddCommGroup P] [InnerProductSpace ℂ P]
    (ζ₀Adj : ℂ) (v : U × P) (ζ : ℂ) :
    extInner ((0, 0), ζ₀Adj) (extMassOpB (v, ζ)) = starRingEnd ℂ ζ₀Adj * ζ := by
  simp

/-- Distinct-eigenvalue biorthogonality for the extended pencil
$(\widehat{\mathcal{L}}, \widehat{\mathsf{B}})$: if
$\widehat{\mathcal{L}}^{\dagger}\widehat{\mathbb{v}}^{\dagger} =
\lambda^*\widehat{\mathsf{B}}\widehat{\mathbb{v}}^{\dagger}$ and
$\widehat{\mathcal{L}}\widehat{\mathbb{v}} = \mu\widehat{\mathsf{B}}\widehat{\mathbb{v}}$ with
$\lambda \neq \mu$, then
$\langle \widehat{\mathbb{v}}^{\dagger}, \widehat{\mathsf{B}}\widehat{\mathbb{v}} \rangle = 0$. -/
theorem extInner_extMassOpB_eq_zero_of_ne {U P : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℂ U] [NormedAddCommGroup P] [InnerProductSpace ℂ P]
    {L LAdj : (U × P) →ₗ[ℂ] (U × P)} (f₀ : U)
    (hAdj : ∀ u₁ u₂, stdInner (LAdj u₁) u₂ = stdInner u₁ (L u₂))
    {lam mu : ℂ} (hne : lam ≠ mu) {wAdj w : (U × P) × ℂ}
    (hwAdj : IsPencilEigenpair (extAdjointOp LAdj f₀) extMassOpB (starRingEnd ℂ lam) wAdj)
    (hw : IsPencilEigenpair (extLinearOp L f₀) extMassOpB mu w) :
    extInner wAdj (extMassOpB w) = 0 := by
  have hLAdj : extInner (extAdjointOp LAdj f₀ wAdj) w = lam * extInner wAdj (extMassOpB w) := by
    rw [(isPencilEigenpair_iff _ _ _ _).mp hwAdj, extInner_smul_left, starRingEnd_self_apply,
      extInner_extMassOpB_left]
  have hL : extInner wAdj (extLinearOp L f₀ w) = mu * extInner wAdj (extMassOpB w) := by
    rw [(isPencilEigenpair_iff _ _ _ _).mp hw, extInner_smul_right]
  have heq : lam * extInner wAdj (extMassOpB w) = mu * extInner wAdj (extMassOpB w) := by
    rw [← hLAdj, ← hL, extInner_extAdjointOp f₀ hAdj wAdj w]
  have hmul : (lam - mu) * extInner wAdj (extMassOpB w) = 0 := by
    linear_combination heq
  exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne)

/-- Exact standard-space coupling identity between a nonzero-eigenvalue adjoint eigenmode and the
parameter mode: $\langle \mathbb{v}^{\dagger}, \mathsf{B}\mathbb{v}_0 \rangle =
\zeta_0 \langle \boldsymbol{v}^{\dagger}, \boldsymbol{f}_0 \rangle / \lambda$. -/
theorem stdInner_massOpB_paramMode {U P : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℂ U] [NormedAddCommGroup P] [InnerProductSpace ℂ P]
    {L LAdj : (U × P) →ₗ[ℂ] (U × P)} (f₀ : U)
    (hAdj : ∀ u₁ u₂, stdInner (LAdj u₁) u₂ = stdInner u₁ (L u₂))
    {lam : ℂ} (hlam : lam ≠ 0) {vAdj : U × P}
    (hvAdj : IsPencilEigenpair LAdj massOpB (starRingEnd ℂ lam) vAdj)
    {v₀ : U × P} {ζ₀ : ℂ}
    (hv₀ : IsPencilEigenpair (extLinearOp L f₀) extMassOpB 0 (v₀, ζ₀)) :
    stdInner vAdj (massOpB v₀) = ζ₀ * ⟪vAdj.1, f₀⟫_ℂ / lam := by
  have h1 : lam * stdInner vAdj (massOpB v₀) = stdInner (LAdj vAdj) v₀ := by
    rw [(isPencilEigenpair_iff _ _ _ _).mp hvAdj, stdInner_smul_left, starRingEnd_self_apply,
      stdInner_massOpB_left, stdInner_massOpB_right]
  have h2 : stdInner vAdj (L v₀) = ζ₀ * ⟪vAdj.1, f₀⟫_ℂ := by
    rw [(isPencilEigenpair_ext_zero_iff_eq L f₀ v₀ ζ₀).mp hv₀, stdInner_smul_right,
      stdInner_def, ceilVel_apply]
    simp
  rw [eq_div_iff hlam, mul_comm, h1, hAdj vAdj v₀, h2]

/-- Cross-orthogonality between a lifted nonzero-eigenvalue adjoint eigenmode and the
zero-eigenvalue parameter mode (part of Eq. (12)):
$\langle (\mathbb{v}^{\dagger}, \zeta^{\dagger}),
\widehat{\mathsf{B}}(\mathbb{v}_0, \zeta_0) \rangle = 0$. -/
theorem extInner_extMassOpB_param_cross {U P : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℂ U] [NormedAddCommGroup P] [InnerProductSpace ℂ P]
    {L LAdj : (U × P) →ₗ[ℂ] (U × P)} (f₀ : U)
    (hAdj : ∀ u₁ u₂, stdInner (LAdj u₁) u₂ = stdInner u₁ (L u₂))
    {lam : ℂ} (hlam : lam ≠ 0) {vAdj : U × P}
    (hvAdj : IsPencilEigenpair LAdj massOpB (starRingEnd ℂ lam) vAdj)
    {v₀ : U × P} {ζ₀ : ℂ}
    (hv₀ : IsPencilEigenpair (extLinearOp L f₀) extMassOpB 0 (v₀, ζ₀)) :
    extInner (vAdj, extAdjointScale f₀ vAdj.1 lam) (extMassOpB (v₀, ζ₀)) = 0 :=
  extInner_extMassOpB_eq_zero_of_ne f₀ hAdj hlam
    (isPencilEigenpair_extAdjoint_of_std f₀ hlam hvAdj) hv₀

/-- Extended direct critical basis $\widehat{\mathsf{V}} = [\widehat{\mathbb{v}}_0,
\lceil \mathbb{v}_1 \rceil, \ldots, \lceil \mathbb{v}_n \rceil]$ indexed on `Fin (n + 1)`. -/
def extDirectBasis {U P : Type*} [AddCommMonoid U] [Module ℂ U]
    [AddCommMonoid P] [Module ℂ P] {n : ℕ}
    (v₀ : U × P) (ζ₀ : ℂ) (v : Fin n → U × P) : Fin (n + 1) → (U × P) × ℂ :=
  Fin.cons (v₀, ζ₀) (fun i ↦ ceilState (v i))

lemma extDirectBasis_def {U P : Type*} [AddCommMonoid U] [Module ℂ U]
    [AddCommMonoid P] [Module ℂ P] {n : ℕ} :
    extDirectBasis (U := U) (P := P) (n := n) =
      fun v₀ ζ₀ v ↦ Fin.cons (v₀, ζ₀) (fun i ↦ ceilState (v i)) := rfl

@[simp]
lemma extDirectBasis_zero {U P : Type*} [AddCommMonoid U] [Module ℂ U]
    [AddCommMonoid P] [Module ℂ P] {n : ℕ}
    (v₀ : U × P) (ζ₀ : ℂ) (v : Fin n → U × P) :
    extDirectBasis v₀ ζ₀ v 0 = (v₀, ζ₀) := rfl

@[simp]
lemma extDirectBasis_succ {U P : Type*} [AddCommMonoid U] [Module ℂ U]
    [AddCommMonoid P] [Module ℂ P] {n : ℕ}
    (v₀ : U × P) (ζ₀ : ℂ) (v : Fin n → U × P) (i : Fin n) :
    extDirectBasis v₀ ζ₀ v i.succ = ceilState (v i) := rfl

/-- Extended adjoint critical basis $\widehat{\mathsf{W}} = [\widehat{\mathbb{v}}_0^{\dagger},
\widehat{\mathbb{v}}_1^{\dagger}, \ldots, \widehat{\mathbb{v}}_n^{\dagger}]$ indexed on
`Fin (n + 1)`. -/
noncomputable def extAdjointBasis {U P : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [Zero P] {n : ℕ} (f₀ : U) (ζ₀Adj : ℂ) (lam : Fin n → ℂ) (vAdj : Fin n → U × P) :
    Fin (n + 1) → (U × P) × ℂ :=
  Fin.cons ((0, 0), ζ₀Adj) (fun i ↦ (vAdj i, extAdjointScale f₀ (vAdj i).1 (lam i)))

lemma extAdjointBasis_def {U P : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [Zero P] {n : ℕ} :
    extAdjointBasis (U := U) (P := P) (n := n) =
      fun f₀ ζ₀Adj lam vAdj ↦
        Fin.cons ((0, 0), ζ₀Adj) (fun i ↦ (vAdj i, extAdjointScale f₀ (vAdj i).1 (lam i))) := rfl

@[simp]
lemma extAdjointBasis_zero {U P : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [Zero P] {n : ℕ} (f₀ : U) (ζ₀Adj : ℂ) (lam : Fin n → ℂ) (vAdj : Fin n → U × P) :
    extAdjointBasis f₀ ζ₀Adj lam vAdj 0 = ((0, 0), ζ₀Adj) := rfl

@[simp]
lemma extAdjointBasis_succ {U P : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [Zero P] {n : ℕ} (f₀ : U) (ζ₀Adj : ℂ) (lam : Fin n → ℂ) (vAdj : Fin n → U × P) (i : Fin n) :
    extAdjointBasis f₀ ζ₀Adj lam vAdj i.succ =
      (vAdj i, extAdjointScale f₀ (vAdj i).1 (lam i)) := rfl

theorem isPencilEigenpair_extDirectBasis {U P : Type*} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup P] [Module ℂ P]
    {L : (U × P) →ₗ[ℂ] (U × P)} (f₀ : U) {n : ℕ} {lam : Fin n → ℂ} {v : Fin n → U × P}
    (hv : ∀ i, IsPencilEigenpair L massOpB (lam i) (v i))
    {v₀ : U × P} {ζ₀ : ℂ}
    (hv₀ : IsPencilEigenpair (extLinearOp L f₀) extMassOpB 0 (v₀, ζ₀)) :
    ∀ i : Fin (n + 1),
      IsPencilEigenpair (extLinearOp L f₀) extMassOpB
        (Fin.cons (α := fun _ ↦ ℂ) 0 lam i) (extDirectBasis v₀ ζ₀ v i) := by
  refine Fin.cases hv₀ (fun i ↦ ?_)
  exact isPencilEigenpair_ext_of_std f₀ (hv i)

theorem isPencilEigenpair_extAdjointBasis {U P : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℂ U] [NormedAddCommGroup P] [InnerProductSpace ℂ P]
    {LAdj : (U × P) →ₗ[ℂ] (U × P)} (f₀ : U) (ζ₀Adj : ℂ)
    {n : ℕ} {lam : Fin n → ℂ} (hlam : ∀ i, lam i ≠ 0) {vAdj : Fin n → U × P}
    (hvAdj : ∀ i, IsPencilEigenpair LAdj massOpB (starRingEnd ℂ (lam i)) (vAdj i)) :
    ∀ i : Fin (n + 1),
      IsPencilEigenpair (extAdjointOp LAdj f₀) extMassOpB
        (starRingEnd ℂ (Fin.cons (α := fun _ ↦ ℂ) 0 lam i))
        (extAdjointBasis f₀ ζ₀Adj lam vAdj i) := by
  refine Fin.cases ?_ (fun i ↦ ?_)
  · simpa using isPencilEigenpair_extAdjoint_zero LAdj f₀ ζ₀Adj
  · exact isPencilEigenpair_extAdjoint_of_std f₀ (hlam i) (hvAdj i)

/-- Full $(n + 1) \times (n + 1)$ extended biorthogonality
$\langle \widehat{\mathbb{v}}_i^{\dagger}, \widehat{\mathsf{B}}\widehat{\mathbb{v}}_j \rangle =
\delta_{i,j}$ (Eq. (12)) for any extended direct and adjoint mode families `vHat` and
`vHatAdj`. -/
theorem extBiorthogonality_complete {U P : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℂ U] [NormedAddCommGroup P] [InnerProductSpace ℂ P]
    {L LAdj : (U × P) →ₗ[ℂ] (U × P)} (f₀ : U)
    (hAdj : ∀ u₁ u₂, stdInner (LAdj u₁) u₂ = stdInner u₁ (L u₂))
    {n : ℕ} {lam : Fin n → ℂ} (hlam : ∀ i, lam i ≠ 0)
    {v vAdj : Fin n → U × P}
    (hvAdj : ∀ i, IsPencilEigenpair LAdj massOpB (starRingEnd ℂ (lam i)) (vAdj i))
    (hbiorth : ∀ i j, stdInner (vAdj i) (massOpB (v j)) = if i = j then 1 else 0)
    {v₀ : U × P} {ζ₀ ζ₀Adj : ℂ}
    (hv₀ : IsPencilEigenpair (extLinearOp L f₀) extMassOpB 0 (v₀, ζ₀))
    (hζ₀ : starRingEnd ℂ ζ₀Adj * ζ₀ = 1)
    {vHat vHatAdj : Fin (n + 1) → (U × P) × ℂ}
    (hvHat₀ : vHat 0 = (v₀, ζ₀))
    (hvHatSucc : ∀ i : Fin n, vHat i.succ = ceilState (v i))
    (hvHatAdj₀ : vHatAdj 0 = ((0, 0), ζ₀Adj))
    (hvHatAdjSucc : ∀ i : Fin n, vHatAdj i.succ = (vAdj i, extAdjointScale f₀ (vAdj i).1 (lam i)))
    (i j : Fin (n + 1)) :
    extInner (vHatAdj i) (extMassOpB (vHat j)) = if i = j then 1 else 0 := by
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero =>
      rw [hvHatAdj₀, hvHat₀, extInner_extMassOpB_paramAdj_left, hζ₀]
      simp
    | succ j' =>
      rw [hvHatAdj₀, hvHatSucc, ceilState_apply, extInner_extMassOpB_paramAdj_left, mul_zero]
      simp [(Fin.succ_ne_zero j').symm]
  | succ i' =>
    induction j using Fin.cases with
    | zero =>
      rw [hvHatAdjSucc, hvHat₀, extInner_extMassOpB_param_cross f₀ hAdj (hlam i') (hvAdj i') hv₀]
      simp [Fin.succ_ne_zero]
    | succ j' =>
      rw [hvHatAdjSucc, hvHatSucc, extInner_extMassOpB_ceilState_right, hbiorth i' j']
      simp [Fin.succ_inj]

/-- Full $(n + 1) \times (n + 1)$ extended biorthogonality stated directly on `extDirectBasis`
and `extAdjointBasis` (Eq. (12)). -/
theorem extBiorthogonality_basis {U P : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℂ U] [NormedAddCommGroup P] [InnerProductSpace ℂ P]
    {L LAdj : (U × P) →ₗ[ℂ] (U × P)} (f₀ : U)
    (hAdj : ∀ u₁ u₂, stdInner (LAdj u₁) u₂ = stdInner u₁ (L u₂))
    {n : ℕ} {lam : Fin n → ℂ} (hlam : ∀ i, lam i ≠ 0)
    {v vAdj : Fin n → U × P}
    (hvAdj : ∀ i, IsPencilEigenpair LAdj massOpB (starRingEnd ℂ (lam i)) (vAdj i))
    (hbiorth : ∀ i j, stdInner (vAdj i) (massOpB (v j)) = if i = j then 1 else 0)
    {v₀ : U × P} {ζ₀ ζ₀Adj : ℂ}
    (hv₀ : IsPencilEigenpair (extLinearOp L f₀) extMassOpB 0 (v₀, ζ₀))
    (hζ₀ : starRingEnd ℂ ζ₀Adj * ζ₀ = 1) (i j : Fin (n + 1)) :
    extInner (extAdjointBasis f₀ ζ₀Adj lam vAdj i) (extMassOpB (extDirectBasis v₀ ζ₀ v j)) =
      if i = j then 1 else 0 :=
  extBiorthogonality_complete f₀ hAdj hlam hvAdj hbiorth hv₀ hζ₀ rfl (fun _ ↦ rfl) rfl
    (fun _ ↦ rfl) i j

end Papers.arxiv_2411_03727
