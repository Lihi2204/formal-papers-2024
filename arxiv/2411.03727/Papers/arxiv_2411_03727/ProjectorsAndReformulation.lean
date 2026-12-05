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

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Papers.arxiv_2411_03727.Defs

/-!
# Spectral Projectors and Center-Manifold System Reformulation

This module formalizes the biorthogonal spectral projectors and the center-manifold problem
reformulation of Prabal S. Negi, *Asymptotic Center--Manifold for the Navier--Stokes*
(`arXiv:2411.03727v1`, Section 2.2 Eq. (6), Section 2.3 Eqs. (9)--(12), and Section 3.1
Eqs. (13)--(21)).

## Main declarations

- `Papers.arxiv_2411_03727.critSynth`, `critProjP`, `critProjQ`: critical-subspace synthesis
  $\mathsf{V}\mathsf{x}$, oblique state projector $\mathsf{P}^{\obliquesymbol{}} =
  \mathsf{I} - \mathsf{V}\mathsf{W}^H\mathsf{B}$, and range projector
  $\mathsf{Q} = \mathsf{I} - \mathsf{B}\mathsf{V}\mathsf{W}^H$.
- `Papers.arxiv_2411_03727.critProjP_isIdempotent`, `critProjQ_isIdempotent`,
  `critProjP_critSynth_eq_zero`, `critProjQ_massOpB_critSynth_eq_zero`,
  `massOpB_critProjP_eq_critProjQ_massOpB`, `L_critProjP_eq_critProjQ_L`: algebraic projector
  identities and $(\mathcal{L}, \mathsf{B})$-invariance under biorthogonality.
- `Papers.arxiv_2411_03727.extDirectModes`, `extAdjModes`, `extEigvals`, `extCritSynth`,
  `extProjQ`: parameter-extended critical direct/adjoint eigenmodes and range projector.
- `Papers.arxiv_2411_03727.extInner_paramAdj_ceilVelExt_eq_zero`,
  `extInner_extAdj_ceilVelExt_eq`, `extProjQ_ceilVelExt_eq`: ceiling-bracket reduction
  identities showing $\dot{x}_0 = 0$ (Eq. (21)), independence from $\zeta_k^\dagger$, and
  reduction of $\widehat{\mathsf{Q}}\lceil\lceil \cdot \rceil\rceil$ to
  $\lceil \mathsf{Q}\lceil \cdot \rceil \rceil$ (Eq. (18)).
- `Papers.arxiv_2411_03727.extSystemResidual_iff`, `extSystemReformulation_iff`: exact
  equivalence splitting the substituted extended Navier--Stokes system (Eq. (14)) into the
  critical amplitude ODEs (Eq. (19)) and the stable-subspace PDE (Eq. (20)).

## Source correspondence

- Section 2.2 (`The Standard Problem`, Eqs. (5)--(6)): `critSynth`, `critProjP`, `critProjQ`,
  `critProjP_isIdempotent`, `critProjQ_isIdempotent`, `critProjP_critSynth_eq_zero`,
  `critProjQ_massOpB_critSynth_eq_zero`, `massOpB_critProjP_eq_critProjQ_massOpB`,
  `L_critProjP_eq_critProjQ_L`.
- Section 2.3 (`The Extended Problem`, Eqs. (9)--(12)): `extDirectModes`, `extAdjModes`,
  `extEigvals`, `extBiorthogonal_of_std`, `extEigen_of_std`, `extAdjointEigen_of_std`.
- Section 3.1 (`Problem Reformulation`, Eqs. (13)--(21)):
  `extInner_paramAdj_ceilVelExt_eq_zero`, `extInner_extAdj_ceilVelExt_eq`,
  `extProjQ_ceilVelExt_eq`, `extNonlinearF`, `stableNonlinearG`, `extSystemResidual_iff`,
  `extSystemReformulation_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_03727

open scoped InnerProductSpace

section AlgebraicSetup

variable {U P : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup P] [Module ℂ P]

/-- Critical-subspace synthesis $\mathsf{V}\mathsf{x} = \sum_{i=0}^{n-1} x_i \mathbb{v}_i$. -/
def critSynth {n : ℕ} (v : Fin n → U × P) (x : Fin n → ℂ) : U × P := ∑ i : Fin n, x i • v i

lemma critSynth_def {n : ℕ} (v : Fin n → U × P) (x : Fin n → ℂ) :
    critSynth v x = ∑ i : Fin n, x i • v i := rfl

@[simp]
lemma critSynth_apply {n : ℕ} (v : Fin n → U × P) (x : Fin n → ℂ) :
    critSynth v x = ∑ i : Fin n, x i • v i := rfl

/-- Extended critical direct eigenvectors $\widehat{\mathsf{V}} = [\widehat{\mathbb{v}}_0,
\lceil \mathbb{v}_1 \rceil, \dots, \lceil \mathbb{v}_n \rceil]$ where
$\widehat{\mathbb{v}}_0 = (\mathbb{v}_0, 1)$ is the parameter mode. -/
def extDirectModes {n : ℕ} (v₀ : U × P) (v : Fin n → U × P) : Fin (n + 1) → (U × P) × ℂ :=
  Fin.cons (v₀, 1) (fun i ↦ ceilState (v i))

lemma extDirectModes_zero {n : ℕ} (v₀ : U × P) (v : Fin n → U × P) :
    extDirectModes v₀ v 0 = (v₀, 1) := rfl

lemma extDirectModes_succ {n : ℕ} (v₀ : U × P) (v : Fin n → U × P) (i : Fin n) :
    extDirectModes v₀ v i.succ = ceilState (v i) := rfl

/-- Extended critical adjoint eigenvectors $\widehat{\mathsf{W}} = [\widehat{\mathbb{v}}_0^\dagger,
(\mathbb{v}_1^\dagger, \zeta_1^\dagger), \dots, (\mathbb{v}_n^\dagger, \zeta_n^\dagger)]$
where $\widehat{\mathbb{v}}_0^\dagger = ((0, 0), 1)$ is the adjoint parameter mode. -/
def extAdjModes {n : ℕ} (w : Fin n → U × P) (ζAdj : Fin n → ℂ) : Fin (n + 1) → (U × P) × ℂ :=
  Fin.cons ((0, 0), 1) (fun i ↦ (w i, ζAdj i))

omit [Module ℂ U] [Module ℂ P] in
lemma extAdjModes_zero {n : ℕ} (w : Fin n → U × P) (ζAdj : Fin n → ℂ) :
    extAdjModes w ζAdj 0 = ((0, 0), 1) := rfl

omit [Module ℂ U] [Module ℂ P] in
lemma extAdjModes_succ {n : ℕ} (w : Fin n → U × P) (ζAdj : Fin n → ℂ) (i : Fin n) :
    extAdjModes w ζAdj i.succ = (w i, ζAdj i) := rfl

/-- Extended critical eigenvalues $\widehat{\mathsf{\Lambda}} = \mathrm{diag}(0, \lambda_1,
\dots, \lambda_n)$. -/
def extEigvals {n : ℕ} (eig : Fin n → ℂ) : Fin (n + 1) → ℂ := Fin.cons 0 eig

lemma extEigvals_def {n : ℕ} (eig : Fin n → ℂ) : extEigvals eig = Fin.cons 0 eig := rfl

@[simp]
lemma extEigvals_zero {n : ℕ} (eig : Fin n → ℂ) : extEigvals eig 0 = 0 := rfl

@[simp]
lemma extEigvals_succ {n : ℕ} (eig : Fin n → ℂ) (i : Fin n) : extEigvals eig i.succ = eig i := rfl

/-- Extended critical-subspace synthesis $\widehat{\mathsf{V}}\mathsf{x} = \sum_{i=0}^{m-1}
x_i \widehat{\mathbb{v}}_i$. -/
def extCritSynth {m : ℕ} (vHat : Fin m → (U × P) × ℂ) (x : Fin m → ℂ) : (U × P) × ℂ :=
  ∑ i : Fin m, x i • vHat i

lemma extCritSynth_def {m : ℕ} (vHat : Fin m → (U × P) × ℂ) (x : Fin m → ℂ) :
    extCritSynth vHat x = ∑ i : Fin m, x i • vHat i := rfl

@[simp]
lemma extCritSynth_apply {m : ℕ} (vHat : Fin m → (U × P) × ℂ) (x : Fin m → ℂ) :
    extCritSynth vHat x = ∑ i : Fin m, x i • vHat i := rfl

/-- Extended direct eigenpair property $\widehat{\mathcal{L}}\widehat{\mathbb{v}}_i =
\widehat{\lambda}_i \widehat{\mathsf{B}}\widehat{\mathbb{v}}_i$ (Eqs. (9)--(10)). -/
theorem extEigen_of_std {n : ℕ} {L : (U × P) →ₗ[ℂ] (U × P)} {f₀ : U} {v : Fin n → U × P}
    {eig : Fin n → ℂ} {v₀ : U × P} (hv₀ : L v₀ - ceilVel f₀ = 0)
    (hv : ∀ i, L (v i) = eig i • massOpB (v i)) (i : Fin (n + 1)) :
    extLinearOp L f₀ (extDirectModes v₀ v i) =
      extEigvals eig i • extMassOpB (extDirectModes v₀ v i) := by
  refine Fin.cases ?_ (fun i' ↦ by simp [extDirectModes_succ, extEigvals_succ, hv i']) i
  rw [extDirectModes_zero, extEigvals_zero, zero_smul, extLinearOp_apply, one_smul, hv₀]; rfl

/-- Exact match between the extended nonlinear terms of Eq. (12) evaluated on the decomposed
state $\widehat{\mathbb{u}} = \widehat{\mathsf{V}}\mathsf{x} + \lceil \mathbb{u}_s \rceil$
and $\lceil\lceil \mathcal{N}(\mathsf{x}, \boldsymbol{u}_s) \rceil\rceil$ (Eq. (15)). -/
theorem extNonlinear_decomp_eq_ceilVelExt_nonlinearOpN {n : ℕ} (adv : U →ₗ[ℂ] U →ₗ[ℂ] U)
    (visc : U →ₗ[ℂ] U) (v₀ : U × P) (v : Fin n → U × P) (x : Fin (n + 1) → ℂ) (usState : U × P) :
    -ceilVelExt (P := P)
        ((extCritSynth (extDirectModes v₀ v) x + ceilState usState).2 •
          visc (extCritSynth (extDirectModes v₀ v) x + ceilState usState).1.1) -
      ceilVelExt (P := P)
        (adv (extCritSynth (extDirectModes v₀ v) x + ceilState usState).1.1
          (extCritSynth (extDirectModes v₀ v) x + ceilState usState).1.1) =
    ceilVelExt (P := P)
      (nonlinearOpN adv visc (fun i ↦ (extDirectModes v₀ v i).1.1) x usState.1) := by
  have hu_vel : (extCritSynth (extDirectModes v₀ v) x + ceilState usState).1.1 =
      (∑ i : Fin (n + 1), x i • (extDirectModes v₀ v i).1.1) + usState.1 := by
    simp only [Prod.fst_add, ceilState_apply, extCritSynth_def, Prod.fst_sum, Prod.smul_fst]
  have hu_param : (extCritSynth (extDirectModes v₀ v) x + ceilState usState).2 = x 0 := by
    simp only [Prod.snd_add, ceilState_apply, add_zero, extCritSynth_def, Prod.snd_sum,
      Prod.smul_snd, smul_eq_mul]
    rw [Fin.sum_univ_succ, extDirectModes_zero]; simp [extDirectModes_succ]
  have h0 : (if h : 0 < n + 1 then x ⟨0, h⟩ else 0) = x 0 := by simp
  rw [hu_vel, hu_param, nonlinearOpN_def, h0, map_sub, map_neg]; abel

/-- Residual of the substituted extended evolution equation (Eq. (14)) with velocity forcing
`g : U`. -/
def extSystemResidual {m : ℕ} (L : (U × P) →ₗ[ℂ] (U × P)) (f₀ : U)
    (vHat : Fin m → (U × P) × ℂ) (x xDot : Fin m → ℂ) (usState dtBUs : U × P) (g : U) :
    (U × P) × ℂ :=
  (extLinearOp L f₀ (extCritSynth vHat x) + extLinearOp L f₀ (ceilState usState) +
      ceilVelExt (P := P) g) -
    (extMassOpB (extCritSynth vHat xDot) + ceilState dtBUs)

lemma extSystemResidual_def {m : ℕ} (L : (U × P) →ₗ[ℂ] (U × P)) (f₀ : U)
    (vHat : Fin m → (U × P) × ℂ) (x xDot : Fin m → ℂ) (usState dtBUs : U × P) (g : U) :
    extSystemResidual L f₀ vHat x xDot usState dtBUs g =
      (extLinearOp L f₀ (extCritSynth vHat x) + extLinearOp L f₀ (ceilState usState) +
          ceilVelExt (P := P) g) -
        (extMassOpB (extCritSynth vHat xDot) + ceilState dtBUs) := rfl

end AlgebraicSetup

section InnerProductProjectors

variable {U P : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
  [NormedAddCommGroup P] [InnerProductSpace ℂ P]

/-- Oblique spectral projector $\mathsf{P}^{\obliquesymbol{}} = \mathsf{I} -
\mathsf{V}\mathsf{W}^H\mathsf{B}$ onto the stable subspace along the critical modes. -/
noncomputable def critProjP {n : ℕ} (v w : Fin n → U × P) (u : U × P) : U × P :=
  u - ∑ i : Fin n, stdInner (w i) (massOpB u) • v i

lemma critProjP_def {n : ℕ} (v w : Fin n → U × P) (u : U × P) :
    critProjP v w u = u - ∑ i : Fin n, stdInner (w i) (massOpB u) • v i := rfl

@[simp]
lemma critProjP_apply {n : ℕ} (v w : Fin n → U × P) (u : U × P) :
    critProjP v w u = u - ∑ i : Fin n, stdInner (w i) (massOpB u) • v i := rfl

/-- Range spectral projector $\mathsf{Q} = \mathsf{I} - \mathsf{B}\mathsf{V}\mathsf{W}^H$
removing critical-mode components from right-hand side forcings. -/
noncomputable def critProjQ {n : ℕ} (v w : Fin n → U × P) (u : U × P) : U × P :=
  u - ∑ i : Fin n, stdInner (w i) u • massOpB (v i)

lemma critProjQ_def {n : ℕ} (v w : Fin n → U × P) (u : U × P) :
    critProjQ v w u = u - ∑ i : Fin n, stdInner (w i) u • massOpB (v i) := rfl

@[simp]
lemma critProjQ_apply {n : ℕ} (v w : Fin n → U × P) (u : U × P) :
    critProjQ v w u = u - ∑ i : Fin n, stdInner (w i) u • massOpB (v i) := rfl

private lemma stdInner_sub_right (w u₁ u₂ : U × P) :
    stdInner w (u₁ - u₂) = stdInner w u₁ - stdInner w u₂ := by
  simp only [stdInner_def, Prod.fst_sub, Prod.snd_sub, inner_sub_right]; ring

private lemma stdInner_add_right (w u₁ u₂ : U × P) :
    stdInner w (u₁ + u₂) = stdInner w u₁ + stdInner w u₂ := by
  simp only [stdInner_def, Prod.fst_add, Prod.snd_add, inner_add_right]; ring

private lemma stdInner_sum_right {ι : Type*} (s : Finset ι) (w : U × P) (f : ι → U × P) :
    stdInner w (∑ i ∈ s, f i) = ∑ i ∈ s, stdInner w (f i) := by
  simp only [stdInner_def, Prod.fst_sum, Prod.snd_sum, inner_sum, Finset.sum_add_distrib]

/-- Intertwining identity $\mathsf{B}\mathsf{P}^{\obliquesymbol{}} = \mathsf{Q}\mathsf{B}$. -/
theorem massOpB_critProjP_eq_critProjQ_massOpB {n : ℕ} (v w : Fin n → U × P) (u : U × P) :
    massOpB (critProjP v w u) = critProjQ v w (massOpB u) := by
  simp only [critProjP_def, critProjQ_def, map_sub, map_sum, map_smul]

/-- Coordinate extraction $\langle \mathbb{v}_i^\dagger, \mathsf{B}(\mathsf{V}\mathsf{x}) \rangle
= x_i$ under biorthogonality. -/
theorem stdInner_massOpB_critSynth {n : ℕ} {v w : Fin n → U × P}
    (hbiorth : ∀ i j, stdInner (w i) (massOpB (v j)) = if i = j then 1 else 0)
    (x : Fin n → ℂ) (i : Fin n) : stdInner (w i) (massOpB (critSynth v x)) = x i := by
  simp only [critSynth_def, map_sum, map_smul, stdInner_sum_right, stdInner_smul_right, hbiorth,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Annihilation of adjoint critical modes by $\mathsf{Q}$. -/
theorem stdInner_critProjQ_eq_zero {n : ℕ} {v w : Fin n → U × P}
    (hbiorth : ∀ i j, stdInner (w i) (massOpB (v j)) = if i = j then 1 else 0)
    (u : U × P) (i : Fin n) : stdInner (w i) (critProjQ v w u) = 0 := by
  rw [critProjQ_def, stdInner_sub_right, stdInner_sum_right]
  simp only [stdInner_smul_right, hbiorth, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, sub_self]

/-- Annihilation of adjoint critical modes by $\mathsf{B}\mathsf{P}^{\obliquesymbol{}}$. -/
theorem stdInner_massOpB_critProjP_eq_zero {n : ℕ} {v w : Fin n → U × P}
    (hbiorth : ∀ i j, stdInner (w i) (massOpB (v j)) = if i = j then 1 else 0)
    (u : U × P) (i : Fin n) : stdInner (w i) (massOpB (critProjP v w u)) = 0 := by
  rw [massOpB_critProjP_eq_critProjQ_massOpB]; exact stdInner_critProjQ_eq_zero hbiorth _ i

/-- Idempotence $(\mathsf{P}^{\obliquesymbol{}})^2 = \mathsf{P}^{\obliquesymbol{}}$ under
biorthogonality. -/
theorem critProjP_isIdempotent {n : ℕ} {v w : Fin n → U × P}
    (hbiorth : ∀ i j, stdInner (w i) (massOpB (v j)) = if i = j then 1 else 0) (u : U × P) :
    critProjP v w (critProjP v w u) = critProjP v w u := by
  nth_rw 1 [critProjP_def]
  simp only [stdInner_massOpB_critProjP_eq_zero hbiorth, zero_smul, Finset.sum_const_zero, sub_zero]

/-- Idempotence $\mathsf{Q}^2 = \mathsf{Q}$ under biorthogonality. -/
theorem critProjQ_isIdempotent {n : ℕ} {v w : Fin n → U × P}
    (hbiorth : ∀ i j, stdInner (w i) (massOpB (v j)) = if i = j then 1 else 0) (u : U × P) :
    critProjQ v w (critProjQ v w u) = critProjQ v w u := by
  nth_rw 1 [critProjQ_def]
  simp only [stdInner_critProjQ_eq_zero hbiorth, zero_smul, Finset.sum_const_zero, sub_zero]

/-- Kernel property $\mathsf{P}^{\obliquesymbol{}}(\mathsf{V}\mathsf{x}) = 0$ under
biorthogonality. -/
theorem critProjP_critSynth_eq_zero {n : ℕ} {v w : Fin n → U × P}
    (hbiorth : ∀ i j, stdInner (w i) (massOpB (v j)) = if i = j then 1 else 0) (x : Fin n → ℂ) :
    critProjP v w (critSynth v x) = 0 := by
  rw [critProjP_def]; simp only [stdInner_massOpB_critSynth hbiorth, ← critSynth_def, sub_self]

/-- Kernel property $\mathsf{Q}(\mathsf{B}\mathsf{V}\mathsf{x}) = 0$ under biorthogonality. -/
theorem critProjQ_massOpB_critSynth_eq_zero {n : ℕ} {v w : Fin n → U × P}
    (hbiorth : ∀ i j, stdInner (w i) (massOpB (v j)) = if i = j then 1 else 0) (x : Fin n → ℂ) :
    critProjQ v w (massOpB (critSynth v x)) = 0 := by
  rw [← massOpB_critProjP_eq_critProjQ_massOpB, critProjP_critSynth_eq_zero hbiorth, map_zero]

/-- Spectral invariance $\mathcal{L}\mathsf{P}^{\obliquesymbol{}} = \mathsf{Q}\mathcal{L}$ when
`v i` and `w i` are direct and adjoint eigenmodes of $(\mathcal{L}, \mathsf{B})$ (Eq. (6)). -/
theorem L_critProjP_eq_critProjQ_L {n : ℕ} {L LAdj : (U × P) →ₗ[ℂ] (U × P)}
    {v w : Fin n → U × P} {eig : Fin n → ℂ} (hv : ∀ i, L (v i) = eig i • massOpB (v i))
    (hw : ∀ i, LAdj (w i) = starRingEnd ℂ (eig i) • massOpB (w i))
    (hL : ∀ u₁ u₂, stdInner (LAdj u₁) u₂ = stdInner u₁ (L u₂)) (u : U × P) :
    L (critProjP v w u) = critProjQ v w (L u) := by
  rw [critProjP_def, critProjQ_def, map_sub, map_sum]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, hv i, ← smul_assoc, smul_eq_mul]; congr 1
  rw [← hL, hw i, stdInner_smul_left, RingHomCompTriple.comp_apply, RingHom.id_apply,
    stdInner_massOpB_left, stdInner_massOpB_right, mul_comm]

/-- Extended range projector $\widehat{\mathsf{Q}} = \widehat{\mathsf{I}} -
\widehat{\mathsf{B}}\widehat{\mathsf{V}}\widehat{\mathsf{W}}^H$. -/
noncomputable def extProjQ {m : ℕ} (vHat wHat : Fin m → (U × P) × ℂ)
    (uHat : (U × P) × ℂ) : (U × P) × ℂ :=
  uHat - ∑ i : Fin m, extInner (wHat i) uHat • extMassOpB (vHat i)

lemma extProjQ_def {m : ℕ} (vHat wHat : Fin m → (U × P) × ℂ) (uHat : (U × P) × ℂ) :
    extProjQ vHat wHat uHat = uHat - ∑ i : Fin m, extInner (wHat i) uHat • extMassOpB (vHat i) :=
  rfl

@[simp]
lemma extProjQ_apply {m : ℕ} (vHat wHat : Fin m → (U × P) × ℂ) (uHat : (U × P) × ℂ) :
    extProjQ vHat wHat uHat = uHat - ∑ i : Fin m, extInner (wHat i) uHat • extMassOpB (vHat i) :=
  rfl

private lemma extInner_sum_right {ι : Type*} (s : Finset ι) (w : (U × P) × ℂ)
    (f : ι → (U × P) × ℂ) : extInner w (∑ i ∈ s, f i) = ∑ i ∈ s, extInner w (f i) := by
  simp only [extInner_def, Prod.fst_sum, Prod.snd_sum, stdInner_sum_right, Finset.mul_sum,
    Finset.sum_add_distrib]

/-- Extended biorthogonality $\langle \widehat{\mathbb{v}}_i^\dagger,
\widehat{\mathsf{B}}\widehat{\mathbb{v}}_j \rangle = \delta_{i,j}$ induced from standard
biorthogonality and $\lambda_i \ne 0$ (Eqs. (10)--(12)). -/
theorem extBiorthogonal_of_std {n : ℕ} {L LAdj : (U × P) →ₗ[ℂ] (U × P)}
    {f₀ : U} {v w : Fin n → U × P} {eig : Fin n → ℂ} {v₀ : U × P} {ζAdj : Fin n → ℂ}
    (hbiorth : ∀ i j, stdInner (w i) (massOpB (v j)) = if i = j then 1 else 0)
    (hv₀ : L v₀ - ceilVel f₀ = 0)
    (hw : ∀ i, LAdj (w i) = starRingEnd ℂ (eig i) • massOpB (w i))
    (hL : ∀ u₁ u₂, stdInner (LAdj u₁) u₂ = stdInner u₁ (L u₂))
    (hζ : ∀ i, starRingEnd ℂ (eig i) * ζAdj i = -⟪f₀, (w i).1⟫_ℂ)
    (heig_ne : ∀ i, eig i ≠ 0) (i j : Fin (n + 1)) :
    extInner (extAdjModes w ζAdj i) (extMassOpB (extDirectModes v₀ v j)) =
      if i = j then 1 else 0 := by
  refine Fin.cases ?_ ?_ i
  · refine Fin.cases (by simp [extAdjModes_zero, extDirectModes_zero]) (fun j' ↦ ?_) j
    simp [extAdjModes_zero, extDirectModes_succ, (Fin.succ_ne_zero j').symm]
  · intro i'; refine Fin.cases ?_ (fun j' ↦
      by simpa [extAdjModes_succ, extDirectModes_succ] using hbiorth i' j') j
    simp only [extAdjModes_succ, extDirectModes_zero, Fin.succ_ne_zero i', ↓reduceIte,
      extInner_def, extMassOpB_apply, mul_one]
    have hrel : eig i' * stdInner (w i') (massOpB v₀) = ⟪(w i').1, f₀⟫_ℂ := by
      calc eig i' * stdInner (w i') (massOpB v₀)
          = stdInner (starRingEnd ℂ (eig i') • massOpB (w i')) v₀ := by
            rw [stdInner_smul_left, RingHomCompTriple.comp_apply, RingHom.id_apply,
              stdInner_massOpB_left, stdInner_massOpB_right]
        _ = stdInner (w i') (L v₀) := by rw [← hw i', hL]
        _ = ⟪(w i').1, f₀⟫_ℂ := by simp [sub_eq_zero.mp hv₀]
    have hζ_conj : eig i' * starRingEnd ℂ (ζAdj i') = -⟪(w i').1, f₀⟫_ℂ := by
      simpa [map_mul, map_neg, inner_conj_symm] using congr_arg (starRingEnd ℂ) (hζ i')
    have hmul : eig i' * (stdInner (w i') (massOpB v₀) + starRingEnd ℂ (ζAdj i')) = 0 := by
      rw [mul_add, hrel, hζ_conj, add_neg_cancel]
    exact (mul_eq_zero.mp hmul).resolve_left (heig_ne i')

/-- Extended adjoint eigenpair property
$\widehat{\mathcal{L}}^\dagger \widehat{\mathbb{v}}_i^\dagger =
\widehat{\lambda}_i^* \widehat{\mathsf{B}}\widehat{\mathbb{v}}_i^\dagger$ (Eq. (11)). -/
theorem extAdjointEigen_of_std {n : ℕ} {LAdj : (U × P) →ₗ[ℂ] (U × P)} {f₀ : U}
    {w : Fin n → U × P} {eig : Fin n → ℂ} {ζAdj : Fin n → ℂ}
    (hw : ∀ i, LAdj (w i) = starRingEnd ℂ (eig i) • massOpB (w i))
    (hζ : ∀ i, starRingEnd ℂ (eig i) * ζAdj i = -⟪f₀, (w i).1⟫_ℂ) (i : Fin (n + 1)) :
    extAdjointOp LAdj f₀ (extAdjModes w ζAdj i) =
      starRingEnd ℂ (extEigvals eig i) • extMassOpB (extAdjModes w ζAdj i) := by
  refine Fin.cases ?_ (fun i' ↦ by ext <;> simp [extAdjModes_succ, extEigvals_succ, hw i', hζ i']) i
  have hz : ((0 : U), (0 : P)) = (0 : U × P) := rfl
  rw [extAdjModes_zero, hz, extEigvals_zero, map_zero, zero_smul]; ext <;> simp

/-- Vanishing of the adjoint parameter mode against single-ceiling states. -/
theorem extInner_paramAdj_ceilState_eq_zero (u : U × P) :
    extInner (((0 : U), (0 : P)), (1 : ℂ)) (ceilState u) = 0 := by simp

/-- Vanishing of the adjoint parameter mode against double-ceiling velocity fields, yielding
$\dot{x}_0 = 0$ (Eq. (21)). -/
theorem extInner_paramAdj_ceilVelExt_eq_zero (g : U) :
    extInner (((0 : U), (0 : P)), (1 : ℂ)) (ceilVelExt (P := P) g) = 0 := by simp

/-- Independence of extended projections on single-ceiling states from $\zeta_k^\dagger$. -/
theorem extInner_extAdj_ceilState_eq (w_k : U × P) (ζAdj_k : ℂ) (u : U × P) :
    extInner (w_k, ζAdj_k) (ceilState u) = stdInner w_k u := by simp

/-- Independence of extended projections on double-ceiling velocity fields from
$\zeta_k^\dagger$ (Section 3.1, Eq. (21) discussion). -/
theorem extInner_extAdj_ceilVelExt_eq (w_k : U × P) (ζAdj_k : ℂ) (g : U) :
    extInner (w_k, ζAdj_k) (ceilVelExt (P := P) g) = stdInner w_k (ceilVel g) := by simp

/-- Reduction of the extended projector $\widehat{\mathsf{Q}}$ on double-ceiling velocity
fields to $\lceil \mathsf{Q}\lceil \boldsymbol{g} \rceil \rceil$ (Eq. (18)). -/
theorem extProjQ_ceilVelExt_eq {n : ℕ} (v₀ : U × P) (v w : Fin n → U × P) (ζAdj : Fin n → ℂ)
    (g : U) : extProjQ (extDirectModes v₀ v) (extAdjModes w ζAdj) (ceilVelExt (P := P) g) =
      ceilState (critProjQ v w (ceilVel g)) := by
  rw [extProjQ_def, Fin.sum_univ_succ, extAdjModes_zero, extDirectModes_zero,
    extInner_paramAdj_ceilVelExt_eq_zero, zero_smul, zero_add]
  have hsum : (∑ i : Fin n, extInner (extAdjModes w ζAdj i.succ) (ceilVelExt (P := P) g) •
      extMassOpB (extDirectModes v₀ v i.succ)) =
      ceilState (∑ i : Fin n, stdInner (w i) (ceilVel g) • massOpB (v i)) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [extAdjModes_succ, extDirectModes_succ, extInner_extAdj_ceilVelExt_eq,
        extMassOpB_ceilState, map_smul]
  have hceil : ceilVelExt (P := P) g = ceilState (ceilVel g) := by
    rw [ceilVelExt_def, ceilState_def, ceilVel_def]
  rw [hsum, hceil, ← map_sub, critProjQ_def]

/-- Extended nonlinear amplitude forcing $\widehat{\mathcal{F}}_k(\mathsf{x}, \boldsymbol{u}_s)
= \langle \widehat{\mathbb{v}}_k^\dagger, \lceil\lceil \mathcal{N}(\mathsf{x}, \boldsymbol{u}_s)
\rceil\rceil \rangle$ (Eq. (18)). -/
noncomputable def extNonlinearF {m : ℕ} (wHat : Fin m → (U × P) × ℂ) (adv : U →ₗ[ℂ] U →ₗ[ℂ] U)
    (visc : U →ₗ[ℂ] U) (vVel : Fin m → U) (x : Fin m → ℂ) (us : U) (k : Fin m) : ℂ :=
  extInner (wHat k) (ceilVelExt (P := P) (nonlinearOpN adv visc vVel x us))

lemma extNonlinearF_def {m : ℕ} (wHat : Fin m → (U × P) × ℂ) (adv : U →ₗ[ℂ] U →ₗ[ℂ] U)
    (visc : U →ₗ[ℂ] U) (vVel : Fin m → U) (x : Fin m → ℂ) (us : U) (k : Fin m) :
    extNonlinearF (P := P) wHat adv visc vVel x us k =
      extInner (wHat k) (ceilVelExt (P := P) (nonlinearOpN adv visc vVel x us)) := rfl

@[simp]
lemma extNonlinearF_apply {m : ℕ} (wHat : Fin m → (U × P) × ℂ) (adv : U →ₗ[ℂ] U →ₗ[ℂ] U)
    (visc : U →ₗ[ℂ] U) (vVel : Fin m → U) (x : Fin m → ℂ) (us : U) (k : Fin m) :
    extNonlinearF (P := P) wHat adv visc vVel x us k =
      extInner (wHat k) (ceilVelExt (P := P) (nonlinearOpN adv visc vVel x us)) := rfl

/-- Zero-th component $\widehat{\mathcal{F}}_0(\mathsf{x}, \boldsymbol{u}_s) = 0$ for the
adjoint parameter mode $\widehat{\mathbb{v}}_0^\dagger = ((0, 0), 1)$. -/
theorem extNonlinearF_zero_eq_zero {n : ℕ} (w : Fin n → U × P) (ζAdj : Fin n → ℂ)
    (adv : U →ₗ[ℂ] U →ₗ[ℂ] U) (visc : U →ₗ[ℂ] U) (vVel : Fin (n + 1) → U) (x : Fin (n + 1) → ℂ)
    (us : U) : extNonlinearF (P := P) (extAdjModes w ζAdj) adv visc vVel x us 0 = 0 := by
  rw [extNonlinearF_def, extAdjModes_zero, extInner_paramAdj_ceilVelExt_eq_zero]

/-- Stable-subspace projected nonlinear forcing $\mathcal{G}(\mathsf{x}, \boldsymbol{u}_s) =
\mathsf{Q}\lceil \mathcal{N}(\mathsf{x}, \boldsymbol{u}_s) \rceil$ (Eq. (18)). -/
noncomputable def stableNonlinearG {n : ℕ} (v w : Fin n → U × P) (adv : U →ₗ[ℂ] U →ₗ[ℂ] U)
    (visc : U →ₗ[ℂ] U) (vVel : Fin (n + 1) → U) (x : Fin (n + 1) → ℂ) (us : U) : U × P :=
  critProjQ v w (ceilVel (nonlinearOpN adv visc vVel x us))

lemma stableNonlinearG_def {n : ℕ} (v w : Fin n → U × P) (adv : U →ₗ[ℂ] U →ₗ[ℂ] U)
    (visc : U →ₗ[ℂ] U) (vVel : Fin (n + 1) → U) (x : Fin (n + 1) → ℂ) (us : U) :
    stableNonlinearG v w adv visc vVel x us =
      critProjQ v w (ceilVel (nonlinearOpN adv visc vVel x us)) := rfl

@[simp]
lemma stableNonlinearG_apply {n : ℕ} (v w : Fin n → U × P) (adv : U →ₗ[ℂ] U →ₗ[ℂ] U)
    (visc : U →ₗ[ℂ] U) (vVel : Fin (n + 1) → U) (x : Fin (n + 1) → ℂ) (us : U) :
    stableNonlinearG v w adv visc vVel x us =
      critProjQ v w (ceilVel (nonlinearOpN adv visc vVel x us)) := rfl

/-- Exact splitting of `extSystemResidual` into its critical-mode and stable-subspace
components (Eqs. (14)--(20)). -/
theorem extSystemResidual_eq_decomp {n : ℕ} {L LAdj : (U × P) →ₗ[ℂ] (U × P)}
    {f₀ : U} {v w : Fin n → U × P} {eig : Fin n → ℂ} {v₀ : U × P}
    (hv₀ : L v₀ - ceilVel f₀ = 0) (hv : ∀ i, L (v i) = eig i • massOpB (v i))
    (hw : ∀ i, LAdj (w i) = starRingEnd ℂ (eig i) • massOpB (w i))
    (hL : ∀ u₁ u₂, stdInner (LAdj u₁) u₂ = stdInner u₁ (L u₂)) {usState dtBUs : U × P}
    (hus : ∀ i, stdInner (w i) (massOpB usState) = 0) (hdt : ∀ i, stdInner (w i) dtBUs = 0)
    (ζAdj : Fin n → ℂ) (x xDot : Fin (n + 1) → ℂ) (g : U) :
    extSystemResidual L f₀ (extDirectModes v₀ v) x xDot usState dtBUs g =
      extMassOpB (extCritSynth (extDirectModes v₀ v)
        (fun k ↦ extEigvals eig k * x k +
          extInner (extAdjModes w ζAdj k) (ceilVelExt (P := P) g) - xDot k)) +
      ceilState (L usState + critProjQ v w (ceilVel g) - dtBUs) := by
  have hLV : extLinearOp L f₀ (extCritSynth (extDirectModes v₀ v) x) =
      extMassOpB (extCritSynth (extDirectModes v₀ v) (fun k ↦ extEigvals eig k * x k)) := by
    simp only [extCritSynth_def, map_sum, map_smul, extEigen_of_std hv₀ hv, ← smul_assoc,
      smul_eq_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_comm]
  have hLus : ∀ i, stdInner (w i) (L usState) = 0 := fun i ↦ by
    rw [← hL, hw i, stdInner_smul_left, stdInner_massOpB_left, ← stdInner_massOpB_right,
      hus i, mul_zero]
  have hQ_rhs : critProjQ v w (L usState + ceilVel g - dtBUs) =
      L usState + critProjQ v w (ceilVel g) - dtBUs := by
    rw [critProjQ_def, critProjQ_def]
    have hsum : (∑ i : Fin n, stdInner (w i) (L usState + ceilVel g - dtBUs) • massOpB (v i)) =
        ∑ i : Fin n, stdInner (w i) (ceilVel g) • massOpB (v i) :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [stdInner_sub_right, stdInner_add_right, hLus i, hdt i, zero_add, sub_zero]
    rw [hsum]; abel
  have hQhat : extProjQ (extDirectModes v₀ v) (extAdjModes w ζAdj)
      (ceilState (L usState + ceilVel g - dtBUs)) =
      ceilState (L usState + critProjQ v w (ceilVel g) - dtBUs) := by
    rw [extProjQ_def, Fin.sum_univ_succ, extAdjModes_zero, extDirectModes_zero,
      extInner_paramAdj_ceilState_eq_zero, zero_smul, zero_add]
    have hsum : (∑ i : Fin n, extInner (extAdjModes w ζAdj i.succ)
          (ceilState (L usState + ceilVel g - dtBUs)) •
          extMassOpB (extDirectModes v₀ v i.succ)) =
        ceilState (∑ i : Fin n, stdInner (w i) (L usState + ceilVel g - dtBUs) •
          massOpB (v i)) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [extAdjModes_succ, extDirectModes_succ, extInner_extAdj_ceilState_eq,
          extMassOpB_ceilState, map_smul]
    rw [hsum, ← map_sub, ← critProjQ_def, hQ_rhs]
  have hceil : ceilVelExt (P := P) g = ceilState (ceilVel g) := by
    rw [ceilVelExt_def, ceilState_def, ceilVel_def]
  have hcombine :
      (extMassOpB (extCritSynth (extDirectModes v₀ v) (fun k ↦ extEigvals eig k * x k)) +
        ceilState (L usState) + ceilVelExt (P := P) g) -
      (extMassOpB (extCritSynth (extDirectModes v₀ v) xDot) + ceilState dtBUs) =
      extMassOpB (extCritSynth (extDirectModes v₀ v)
        (fun k ↦ extEigvals eig k * x k - xDot k)) +
      ceilState (L usState + ceilVel g - dtBUs) := by
    rw [hceil]
    simp only [extCritSynth_def, map_sum, map_smul, sub_smul, Finset.sum_sub_distrib, map_add,
      map_sub]; abel
  have hproj_id :
      ceilState (L usState + ceilVel g - dtBUs) =
      extMassOpB (extCritSynth (extDirectModes v₀ v)
        (fun k ↦ extInner (extAdjModes w ζAdj k) (ceilState (L usState + ceilVel g - dtBUs)))) +
      extProjQ (extDirectModes v₀ v) (extAdjModes w ζAdj)
        (ceilState (L usState + ceilVel g - dtBUs)) := by
    rw [extProjQ_def, extCritSynth_def, map_sum]; simp only [map_smul]; abel
  have hinner_g :
      (fun k ↦ extInner (extAdjModes w ζAdj k) (ceilState (L usState + ceilVel g - dtBUs))) =
        (fun k ↦ extInner (extAdjModes w ζAdj k) (ceilVelExt (P := P) g)) := by
    ext k; refine Fin.cases ?_ ?_ k
    · rw [extAdjModes_zero, extInner_paramAdj_ceilState_eq_zero,
        extInner_paramAdj_ceilVelExt_eq_zero]
    · intro i
      rw [extAdjModes_succ, extInner_extAdj_ceilState_eq, extInner_extAdj_ceilVelExt_eq,
        stdInner_sub_right, stdInner_add_right, hLus i, hdt i, zero_add, sub_zero]
  rw [extSystemResidual_def, hLV, extLinearOp_ceilState, hcombine, hproj_id, hinner_g, hQhat,
    ← add_assoc, ← map_add, extCritSynth_def, extCritSynth_def, extCritSynth_def,
    ← Finset.sum_add_distrib]
  congr 2; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← add_smul]; congr 1; ring

/-- Equivalence between the substituted extended system (Eq. (14)) and the coupled critical
amplitude ODEs (Eq. (19)) + stable-subspace PDE (Eq. (20)). -/
theorem extSystemResidual_iff {n : ℕ} {L LAdj : (U × P) →ₗ[ℂ] (U × P)}
    {f₀ : U} {v w : Fin n → U × P} {eig : Fin n → ℂ} {v₀ : U × P} {ζAdj : Fin n → ℂ}
    (hbiorth : ∀ i j, stdInner (w i) (massOpB (v j)) = if i = j then 1 else 0)
    (hv₀ : L v₀ - ceilVel f₀ = 0) (hv : ∀ i, L (v i) = eig i • massOpB (v i))
    (hw : ∀ i, LAdj (w i) = starRingEnd ℂ (eig i) • massOpB (w i))
    (hL : ∀ u₁ u₂, stdInner (LAdj u₁) u₂ = stdInner u₁ (L u₂))
    (hζ : ∀ i, starRingEnd ℂ (eig i) * ζAdj i = -⟪f₀, (w i).1⟫_ℂ) (heig_ne : ∀ i, eig i ≠ 0)
    {usState dtBUs : U × P} (hus : ∀ i, stdInner (w i) (massOpB usState) = 0)
    (hdt : ∀ i, stdInner (w i) dtBUs = 0) (x xDot : Fin (n + 1) → ℂ) (g : U) :
    extSystemResidual L f₀ (extDirectModes v₀ v) x xDot usState dtBUs g = 0 ↔
      (∀ k : Fin (n + 1), xDot k = extEigvals eig k * x k +
        extInner (extAdjModes w ζAdj k) (ceilVelExt (P := P) g)) ∧
      dtBUs = L usState + critProjQ v w (ceilVel g) := by
  have hdecomp := extSystemResidual_eq_decomp hv₀ hv hw hL hus hdt ζAdj x xDot g
  constructor
  · intro hres; rw [hdecomp] at hres
    have hcoeff : ∀ k : Fin (n + 1), extEigvals eig k * x k +
        extInner (extAdjModes w ζAdj k) (ceilVelExt (P := P) g) - xDot k = 0 := fun k ↦ by
      have hceil_zero : extInner (extAdjModes w ζAdj k)
          (ceilState (L usState + critProjQ v w (ceilVel g) - dtBUs)) = 0 := by
        refine Fin.cases ?_ ?_ k
        · rw [extAdjModes_zero, extInner_paramAdj_ceilState_eq_zero]
        · intro i
          rw [extAdjModes_succ, extInner_extAdj_ceilState_eq, stdInner_sub_right,
            stdInner_add_right, stdInner_critProjQ_eq_zero hbiorth, hdt i, add_zero, sub_zero,
            ← hL, hw i, stdInner_smul_left, stdInner_massOpB_left, ← stdInner_massOpB_right,
            hus i, mul_zero]
      have hinner_synth : extInner (extAdjModes w ζAdj k)
          (extMassOpB (extCritSynth (extDirectModes v₀ v)
            (fun j ↦ extEigvals eig j * x j +
              extInner (extAdjModes w ζAdj j) (ceilVelExt (P := P) g) - xDot j))) =
          extEigvals eig k * x k +
            extInner (extAdjModes w ζAdj k) (ceilVelExt (P := P) g) - xDot k := by
        simp only [extCritSynth_def, map_sum, map_smul, extInner_sum_right, extInner_smul_right,
          extBiorthogonal_of_std hbiorth hv₀ hw hL hζ heig_ne, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      have hadd : ∀ a b : (U × P) × ℂ, extInner (extAdjModes w ζAdj k) (a + b) =
          extInner (extAdjModes w ζAdj k) a + extInner (extAdjModes w ζAdj k) b := fun a b ↦ by
        simp only [extInner_def, Prod.fst_add, Prod.snd_add, stdInner_add_right, mul_add]; ring
      have hk := congr_arg (extInner (extAdjModes w ζAdj k)) hres
      rw [hadd, hinner_synth, hceil_zero, add_zero] at hk; simpa using hk
    refine ⟨fun k ↦ (sub_eq_zero.mp (hcoeff k)).symm, ?_⟩
    rw [funext hcoeff] at hres
    simp only [extCritSynth_def, zero_smul, Finset.sum_const_zero, map_zero, zero_add,
      ceilState_def, Prod.mk_eq_zero] at hres
    exact (sub_eq_zero.mp hres.1).symm
  · rintro ⟨hode, hpde⟩
    rw [hdecomp]
    have hcoeff_fun : (fun k ↦ extEigvals eig k * x k +
        extInner (extAdjModes w ζAdj k) (ceilVelExt (P := P) g) - xDot k) = 0 :=
      funext fun k ↦ sub_eq_zero.mpr (hode k).symm
    rw [hcoeff_fun, sub_eq_zero.mpr hpde.symm, map_zero, extCritSynth_def]; simp

/-- Center-manifold reformulation equivalence specialized to the Navier--Stokes nonlinearity
$\mathcal{N}(\mathsf{x}, \boldsymbol{u}_s)$ (Eqs. (19)--(21)). -/
theorem extSystemReformulation_iff {n : ℕ} {L LAdj : (U × P) →ₗ[ℂ] (U × P)}
    {f₀ : U} {v w : Fin n → U × P} {eig : Fin n → ℂ} {v₀ : U × P} {ζAdj : Fin n → ℂ}
    (hbiorth : ∀ i j, stdInner (w i) (massOpB (v j)) = if i = j then 1 else 0)
    (hv₀ : L v₀ - ceilVel f₀ = 0) (hv : ∀ i, L (v i) = eig i • massOpB (v i))
    (hw : ∀ i, LAdj (w i) = starRingEnd ℂ (eig i) • massOpB (w i))
    (hL : ∀ u₁ u₂, stdInner (LAdj u₁) u₂ = stdInner u₁ (L u₂))
    (hζ : ∀ i, starRingEnd ℂ (eig i) * ζAdj i = -⟪f₀, (w i).1⟫_ℂ) (heig_ne : ∀ i, eig i ≠ 0)
    {usState dtBUs : U × P} (hus : ∀ i, stdInner (w i) (massOpB usState) = 0)
    (hdt : ∀ i, stdInner (w i) dtBUs = 0) (adv : U →ₗ[ℂ] U →ₗ[ℂ] U) (visc : U →ₗ[ℂ] U)
    (x xDot : Fin (n + 1) → ℂ) :
    let vVel := fun i ↦ (extDirectModes v₀ v i).1.1
    extSystemResidual L f₀ (extDirectModes v₀ v) x xDot usState dtBUs
        (nonlinearOpN adv visc vVel x usState.1) = 0 ↔
      (xDot 0 = 0 ∧
        ∀ i : Fin n, xDot i.succ = eig i * x i.succ +
          extNonlinearF (P := P) (extAdjModes w ζAdj) adv visc vVel x usState.1 i.succ) ∧
      dtBUs = L usState + stableNonlinearG v w adv visc vVel x usState.1 := by
  dsimp only
  rw [extSystemResidual_iff hbiorth hv₀ hv hw hL hζ heig_ne hus hdt x xDot]
  simp only [Fin.forall_iff_succ, extEigvals_zero, extEigvals_succ, zero_mul, zero_add,
    ← extNonlinearF_def, extNonlinearF_zero_eq_zero, ← stableNonlinearG_def]

end InnerProductProjectors

end Papers.arxiv_2411_03727
