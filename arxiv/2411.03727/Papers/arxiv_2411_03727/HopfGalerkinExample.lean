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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2411_03727.Defs
public import Papers.arxiv_2411_03727.SpectralExtension
public import Papers.arxiv_2411_03727.ProjectorsAndReformulation
public import Papers.arxiv_2411_03727.AsymptoticExpansion

/-!
# Concrete Non-Degenerate Incompressible Hopf Galerkin Instantiation

This module instantiates the full extended Navier--Stokes operator tuple
(`U := EuclideanSpace ℂ (Fin 4)`, `P := ℂ`, `L`, `LAdj`, `f₀`, `v₀`, `v`, `w`, `eig`, `adv`,
`visc`, `y`) on a coupled 4-velocity / 1-pressure incompressible system undergoing a supercritical
Hopf bifurcation, simultaneously verifying every hypothesis and conclusion of the upstream
modules (`Defs`, `SpectralExtension`, `ProjectorsAndReformulation`, and `AsymptoticExpansion`)
of Prabal S. Negi, *Asymptotic Center--Manifold for the Navier--Stokes* (`arXiv:2411.03727v1`),
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2411_03727.hopfGalerkinL`, `hopfGalerkinLAdj`: standard and adjoint block
  linear operators on `EuclideanSpace ℂ (Fin 4) × ℂ` with critical eigenvalues $\pm i\omega_c$,
  a damped divergence-free mode at $-\gamma < 0$, and nontrivial pressure gradient/divergence
  coupling.
- `Papers.arxiv_2411_03727.hopfGalerkinV`, `hopfGalerkinW`, `hopfGalerkinV0`,
  `hopfGalerkinZetaAdj`: direct and adjoint critical modes, parameter mode $\mathbb{v}_0$, and
  extended adjoint parameter scalings $\zeta_k^\dagger$.
- `Papers.arxiv_2411_03727.hopfGalerkinGraphY`: closed-form solution $\mathbb{y}_{a,b}$ to the
  second-order restricted-resolvent graph balance equation for all $0 \le a \le b \le 2$.
- `Papers.arxiv_2411_03727.hopfGalerkin_joint_verification`: joint non-degenerate verification
  theorem satisfying `extInner_extAdjointOp`, `extBiorthogonality_complete`,
  `extSystemReformulation_iff`, `secondOrderGraphEq_iff`, `amplitudeEq_second_third_order_decomp`,
  and `imagAxisNonSingular_pair` simultaneously.

## Source correspondence

- Joint non-degeneracy witness for Sections 2--3 (`Defs`, `SpectralExtension`,
  `ProjectorsAndReformulation`, `AsymptoticExpansion`): `hopfGalerkin_joint_verification`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_03727

open scoped InnerProductSpace BigOperators

/-- Helper basis vectors in `EuclideanSpace ℂ (Fin 4)`. -/
noncomputable def galVec (a b c d : ℂ) : EuclideanSpace ℂ (Fin 4) := !₂[a, b, c, d]

@[simp]
lemma galVec_apply (a b c d : ℂ) (i : Fin 4) :
    galVec a b c d i = ![a, b, c, d] i := rfl

private lemma galVec_zero (a b c d : ℂ) : galVec a b c d 0 = a := rfl

private lemma galVec_one (a b c d : ℂ) : galVec a b c d 1 = b := rfl

private lemma galVec_two (a b c d : ℂ) : galVec a b c d 2 = c := rfl

private lemma galVec_three (a b c d : ℂ) : galVec a b c d 3 = d := rfl

@[simp]
private lemma vec4_cons_two (a b c d : ℂ) : (![a, b, c, d] : Fin 4 → ℂ) 2 = c := rfl

@[simp]
private lemma vec4_cons_three (a b c d : ℂ) : (![a, b, c, d] : Fin 4 → ℂ) 3 = d := rfl

@[simp]
private lemma extEigvals_fin3_one (eig : Fin 2 → ℂ) :
    extEigvals eig (1 : Fin 3) = eig 0 := rfl

@[simp]
private lemma extEigvals_fin3_two (eig : Fin 2 → ℂ) :
    extEigvals eig (2 : Fin 3) = eig 1 := rfl

@[simp]
private lemma extDirectModes_fin3_one (v₀ : EuclideanSpace ℂ (Fin 4) × ℂ)
    (v : Fin 2 → EuclideanSpace ℂ (Fin 4) × ℂ) :
    extDirectModes v₀ v (1 : Fin 3) = ceilState (v 0) := rfl

@[simp]
private lemma extDirectModes_fin3_two (v₀ : EuclideanSpace ℂ (Fin 4) × ℂ)
    (v : Fin 2 → EuclideanSpace ℂ (Fin 4) × ℂ) :
    extDirectModes v₀ v (2 : Fin 3) = ceilState (v 1) := rfl

private lemma euclideanSpace_fin4_inner (u₁ u₂ : EuclideanSpace ℂ (Fin 4)) :
    ⟪u₁, u₂⟫_ℂ =
      starRingEnd ℂ (u₁ 0) * u₂ 0 + starRingEnd ℂ (u₁ 1) * u₂ 1 +
        starRingEnd ℂ (u₁ 2) * u₂ 2 + starRingEnd ℂ (u₁ 3) * u₂ 3 := by
  rw [PiLp.inner_apply, Fin.sum_univ_four]
  simp only [RCLike.inner_apply]
  ring

/-- Velocity linear block $\mathcal{L}_{uu}$ with oscillatory pair `± i ωc`, damped mode `-γ`,
and non-normal coupling from longitudinal mode `3`. -/
noncomputable def hopfGalerkinLuu (ωc γ : ℝ) :
    EuclideanSpace ℂ (Fin 4) →ₗ[ℂ] EuclideanSpace ℂ (Fin 4) where
  toFun u := galVec (Complex.I * (ωc : ℂ) * u 0 + u 3) (-Complex.I * (ωc : ℂ) * u 1 + u 3)
    (-(γ : ℂ) * u 2) (-(γ : ℂ) * u 3)
  map_add' u₁ u₂ := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' c u := by
    ext i
    fin_cases i <;> simp <;> ring

@[simp]
lemma hopfGalerkinLuu_apply (ωc γ : ℝ) (u : EuclideanSpace ℂ (Fin 4)) :
    hopfGalerkinLuu ωc γ u =
      galVec (Complex.I * (ωc : ℂ) * u 0 + u 3) (-Complex.I * (ωc : ℂ) * u 1 + u 3)
        (-(γ : ℂ) * u 2) (-(γ : ℂ) * u 3) := rfl

/-- Adjoint velocity linear block $\mathcal{L}_{uu}^{\dagger}$ satisfying
$\langle \mathcal{L}_{uu}^{\dagger} u_1, u_2 \rangle = \langle u_1, \mathcal{L}_{uu} u_2 \rangle$.
-/
noncomputable def hopfGalerkinLuuAdj (ωc γ : ℝ) :
    EuclideanSpace ℂ (Fin 4) →ₗ[ℂ] EuclideanSpace ℂ (Fin 4) where
  toFun u := galVec (-Complex.I * (ωc : ℂ) * u 0) (Complex.I * (ωc : ℂ) * u 1)
    (-(γ : ℂ) * u 2) (u 0 + u 1 - (γ : ℂ) * u 3)
  map_add' u₁ u₂ := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' c u := by
    ext i
    fin_cases i <;> simp <;> ring

@[simp]
lemma hopfGalerkinLuuAdj_apply (ωc γ : ℝ) (u : EuclideanSpace ℂ (Fin 4)) :
    hopfGalerkinLuuAdj ωc γ u =
      galVec (-Complex.I * (ωc : ℂ) * u 0) (Complex.I * (ωc : ℂ) * u 1)
        (-(γ : ℂ) * u 2) (u 0 + u 1 - (γ : ℂ) * u 3) := rfl

/-- Pressure gradient operator $\nabla p = p \boldsymbol{e}_3$. -/
noncomputable def hopfGalerkinGrad : ℂ →ₗ[ℂ] EuclideanSpace ℂ (Fin 4) where
  toFun p := galVec 0 0 0 p
  map_add' p₁ p₂ := by ext i; fin_cases i <;> simp
  map_smul' c p := by ext i; fin_cases i <;> simp

@[simp]
lemma hopfGalerkinGrad_apply (p : ℂ) : hopfGalerkinGrad p = galVec 0 0 0 p := rfl

/-- Adjoint of the pressure gradient operator $\nabla^{\dagger} \boldsymbol{u} = u_3$. -/
noncomputable def hopfGalerkinGradAdj : EuclideanSpace ℂ (Fin 4) →ₗ[ℂ] ℂ where
  toFun u := u 3
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
lemma hopfGalerkinGradAdj_apply (u : EuclideanSpace ℂ (Fin 4)) :
    hopfGalerkinGradAdj u = u 3 := rfl

/-- Velocity divergence operator $(\nabla \cdot \boldsymbol{u}) = u_3$. -/
noncomputable def hopfGalerkinDiv : EuclideanSpace ℂ (Fin 4) →ₗ[ℂ] ℂ where
  toFun u := u 3
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
lemma hopfGalerkinDiv_apply (u : EuclideanSpace ℂ (Fin 4)) :
    hopfGalerkinDiv u = u 3 := rfl

/-- Adjoint of the divergence operator $(\nabla \cdot)^{\dagger} p = p \boldsymbol{e}_3$. -/
noncomputable def hopfGalerkinDivAdj : ℂ →ₗ[ℂ] EuclideanSpace ℂ (Fin 4) where
  toFun p := galVec 0 0 0 p
  map_add' p₁ p₂ := by ext i; fin_cases i <;> simp
  map_smul' c p := by ext i; fin_cases i <;> simp

@[simp]
lemma hopfGalerkinDivAdj_apply (p : ℂ) : hopfGalerkinDivAdj p = galVec 0 0 0 p := rfl

/-- Standard block linear operator $\mathcal{L}$ for the Hopf Galerkin system. -/
noncomputable def hopfGalerkinL (ωc γ : ℝ) :
    (EuclideanSpace ℂ (Fin 4) × ℂ) →ₗ[ℂ] (EuclideanSpace ℂ (Fin 4) × ℂ) :=
  stdLinearOp (hopfGalerkinLuu ωc γ) hopfGalerkinGrad hopfGalerkinDiv

/-- Adjoint block linear operator $\mathcal{L}^{\dagger}$ for the Hopf Galerkin system. -/
noncomputable def hopfGalerkinLAdj (ωc γ : ℝ) :
    (EuclideanSpace ℂ (Fin 4) × ℂ) →ₗ[ℂ] (EuclideanSpace ℂ (Fin 4) × ℂ) :=
  stdAdjointOp (hopfGalerkinLuuAdj ωc γ) hopfGalerkinGradAdj hopfGalerkinDivAdj

/-- Critical direct eigenvectors $\mathbb{v}_1 = (\boldsymbol{e}_0, 0)$ and
$\mathbb{v}_2 = (\boldsymbol{e}_1, 0)$. -/
noncomputable def hopfGalerkinV : Fin 2 → EuclideanSpace ℂ (Fin 4) × ℂ :=
  ![(galVec 1 0 0 0, 0), (galVec 0 1 0 0, 0)]

/-- Critical adjoint eigenvectors $\mathbb{w}_1 = (\boldsymbol{e}_0, -1)$ and
$\mathbb{w}_2 = (\boldsymbol{e}_1, -1)$ (carrying nontrivial pressure component `-1`). -/
noncomputable def hopfGalerkinW : Fin 2 → EuclideanSpace ℂ (Fin 4) × ℂ :=
  ![(galVec 1 0 0 0, -1), (galVec 0 1 0 0, -1)]

/-- Critical eigenvalue pair $\lambda = (\pm i \omega_c)$. -/
def hopfGalerkinEig (ωc : ℝ) : Fin 2 → ℂ :=
  ![Complex.I * (ωc : ℂ), -Complex.I * (ωc : ℂ)]

/-- Viscous base-flow forcing $\boldsymbol{f}_0 = (1, -1, 1, 1)$. -/
noncomputable def hopfGalerkinF0 : EuclideanSpace ℂ (Fin 4) := galVec 1 (-1) 1 1

/-- Parameter mode $\mathbb{v}_0 = (\boldsymbol{v}_0, p_0)$ solving
$\mathcal{L}\mathbb{v}_0 = \lceil \boldsymbol{f}_0 \rceil$. -/
noncomputable def hopfGalerkinV0 (ωc γ : ℝ) : EuclideanSpace ℂ (Fin 4) × ℂ :=
  (galVec (-Complex.I / (ωc : ℂ)) (-Complex.I / (ωc : ℂ)) (-1 / (γ : ℂ)) 0, -1)

/-- Extended adjoint parameter coefficients $\zeta_k^\dagger = -\langle \boldsymbol{f}_0,
\boldsymbol{v}_k^\dagger \rangle / \lambda_k^*$. -/
noncomputable def hopfGalerkinZetaAdj (ωc : ℝ) : Fin 2 → ℂ :=
  fun i ↦ extAdjointScale hopfGalerkinF0 (hopfGalerkinW i).1 (hopfGalerkinEig ωc i)

/-- Nonlinear convective bilinear operator $\mathrm{adv}(\boldsymbol{u}, \boldsymbol{v})$
coupling oscillatory modes `0, 1`, damped mode `2`, and gradient mode `3`. -/
noncomputable def hopfGalerkinAdv :
    EuclideanSpace ℂ (Fin 4) →ₗ[ℂ] EuclideanSpace ℂ (Fin 4) →ₗ[ℂ] EuclideanSpace ℂ (Fin 4) where
  toFun u :=
    { toFun := fun v ↦
        galVec ((u 0 + u 1) * v 2 + u 2 * v 0)
          ((u 0 + u 1) * v 2 + u 2 * v 1)
          (-(u 0 * v 0 + u 1 * v 1 + 2 * (u 0 * v 1 + u 1 * v 0)))
          (u 0 * v 0 + u 1 * v 1 + 2 * (u 0 * v 1 + u 1 * v 0))
      map_add' v₁ v₂ := by
        ext i
        fin_cases i <;> simp <;> ring
      map_smul' c v := by
        ext i
        fin_cases i <;> simp <;> ring }
  map_add' u₁ u₂ := by
    ext v i
    fin_cases i <;> simp <;> ring
  map_smul' c u := by
    ext v i
    fin_cases i <;> simp <;> ring

@[simp]
lemma hopfGalerkinAdv_apply (u v : EuclideanSpace ℂ (Fin 4)) :
    hopfGalerkinAdv u v =
      galVec ((u 0 + u 1) * v 2 + u 2 * v 0)
        ((u 0 + u 1) * v 2 + u 2 * v 1)
        (-(u 0 * v 0 + u 1 * v 1 + 2 * (u 0 * v 1 + u 1 * v 0)))
        (u 0 * v 0 + u 1 * v 1 + 2 * (u 0 * v 1 + u 1 * v 0)) := rfl

/-- Viscous operator $\mathrm{visc}(\boldsymbol{u}) = -\boldsymbol{u}$. -/
noncomputable def hopfGalerkinVisc : EuclideanSpace ℂ (Fin 4) →ₗ[ℂ] EuclideanSpace ℂ (Fin 4) :=
  -LinearMap.id

@[simp]
lemma hopfGalerkinVisc_apply (u : EuclideanSpace ℂ (Fin 4)) :
    hopfGalerkinVisc u = -u := rfl

/-- Range spectral projector $\mathsf{Q} = \mathsf{I} - \mathsf{B}\mathsf{V}\mathsf{W}^H$
bundled as a `ℂ`-linear map. -/
noncomputable def hopfGalerkinQ :
    (EuclideanSpace ℂ (Fin 4) × ℂ) →ₗ[ℂ] (EuclideanSpace ℂ (Fin 4) × ℂ) where
  toFun u := critProjQ hopfGalerkinV hopfGalerkinW u
  map_add' u₁ u₂ := by
    refine Prod.ext (by
      ext i
      simp only [critProjQ_apply, Prod.fst_sub, Prod.fst_add, Prod.smul_fst, massOpB_apply,
        stdInner_apply, Prod.snd_add, Fin.sum_univ_two, inner_add_right, PiLp.sub_apply,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring) ?_
    simp [Fin.sum_univ_two]
  map_smul' c u := by
    refine Prod.ext (by
      ext i
      simp only [critProjQ_apply, Prod.fst_sub, Prod.fst_add, Prod.smul_fst, massOpB_apply,
        stdInner_apply, Prod.smul_snd, Fin.sum_univ_two, inner_smul_right, PiLp.sub_apply,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, RCLike.inner_apply]
      ring) ?_
    simp [Fin.sum_univ_two]

@[simp]
lemma hopfGalerkinQ_apply (u : EuclideanSpace ℂ (Fin 4) × ℂ) :
    hopfGalerkinQ u = critProjQ hopfGalerkinV hopfGalerkinW u := rfl

/-- Explicit closed-form solution $\boldsymbol{y}_{a,b}$ to the restricted-resolvent second-order
graph system $[(\hat{\lambda}_a + \hat{\lambda}_b)\mathsf{B} - \mathcal{L}]\mathbb{y}_{a,b} =
\mathbb{f}_{a,b}$ for all $0 \le a \le b \le 2$. -/
noncomputable def hopfGalerkinGraphY (ωc γ : ℝ) (a b : Fin 3) : EuclideanSpace ℂ (Fin 4) × ℂ :=
  let vVel := fun i ↦ (extDirectModes (hopfGalerkinV0 ωc γ) hopfGalerkinV i).1.1
  let f := secondOrderForcing hopfGalerkinQ hopfGalerkinAdv hopfGalerkinVisc vVel a b
  let lam := extEigvals (hopfGalerkinEig ωc)
  (galVec 0 0 (f.1 2 / (lam a + lam b + (γ : ℂ))) 0, f.1 3)

/-- Pole set $\{-\gamma\}$ of the restricted resolvent on the divergence-free stable subspace. -/
def hopfGalerkinPoles (γ : ℝ) : Set ℂ := {(-(γ : ℂ))}

theorem hopfGalerkin_stdAdjoint {ωc γ : ℝ} (u₁ u₂ : EuclideanSpace ℂ (Fin 4) × ℂ) :
    stdInner (hopfGalerkinLAdj ωc γ u₁) u₂ = stdInner u₁ (hopfGalerkinL ωc γ u₂) := by
  refine stdInner_stdAdjointOp ?_ ?_ ?_ u₁ u₂
  · intro a b
    simp only [euclideanSpace_fin4_inner, hopfGalerkinLuuAdj_apply, hopfGalerkinLuu_apply,
      galVec_zero, galVec_one, galVec_two, galVec_three]
    simp only [map_add, map_sub, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
    ring
  · intro a p
    simp only [euclideanSpace_fin4_inner, hopfGalerkinGradAdj_apply, hopfGalerkinGrad_apply,
      galVec_zero, galVec_one, galVec_two, galVec_three, RCLike.inner_apply,
      mul_zero, add_zero, zero_add]
    ring
  · intro p a
    simp only [euclideanSpace_fin4_inner, hopfGalerkinDivAdj_apply, hopfGalerkinDiv_apply,
      galVec_zero, galVec_one, galVec_two, galVec_three, RCLike.inner_apply, map_zero,
      zero_mul, zero_add]
    ring

private lemma hopfGalerkin_direct_eig {ωc γ : ℝ} (i : Fin 2) :
    hopfGalerkinL ωc γ (hopfGalerkinV i) =
      hopfGalerkinEig ωc i • massOpB (hopfGalerkinV i) := by
  fin_cases i <;> dsimp only
  · refine Prod.ext (by ext j; fin_cases j <;> simp [hopfGalerkinL, hopfGalerkinV,
      hopfGalerkinEig]) ?_
    simp [hopfGalerkinL, hopfGalerkinV]
  · refine Prod.ext (by ext j; fin_cases j <;> simp [hopfGalerkinL, hopfGalerkinV,
      hopfGalerkinEig]) ?_
    simp [hopfGalerkinL, hopfGalerkinV]

private lemma hopfGalerkin_adjoint_eig {ωc γ : ℝ} (i : Fin 2) :
    hopfGalerkinLAdj ωc γ (hopfGalerkinW i) =
      starRingEnd ℂ (hopfGalerkinEig ωc i) • massOpB (hopfGalerkinW i) := by
  fin_cases i <;> dsimp only
  · refine Prod.ext (by ext j; fin_cases j <;> simp [hopfGalerkinLAdj, hopfGalerkinW,
      hopfGalerkinEig]) ?_
    simp [hopfGalerkinLAdj, hopfGalerkinW]
  · refine Prod.ext (by ext j; fin_cases j <;> simp [hopfGalerkinLAdj, hopfGalerkinW,
      hopfGalerkinEig]) ?_
    simp [hopfGalerkinLAdj, hopfGalerkinW]

private lemma hopfGalerkin_biorth (i j : Fin 2) :
    stdInner (hopfGalerkinW i) (massOpB (hopfGalerkinV j)) = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> dsimp only <;>
    (simp only [stdInner_apply, euclideanSpace_fin4_inner, hopfGalerkinW, hopfGalerkinV,
      massOpB_apply, inner_zero_right, add_zero]; norm_num)

private lemma hopfGalerkin_v0_eq {ωc γ : ℝ} (hω : ωc ≠ 0) (hγ : 0 < γ) :
    hopfGalerkinL ωc γ (hopfGalerkinV0 ωc γ) - ceilVel hopfGalerkinF0 = 0 := by
  have hωC : (ωc : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  have hγC : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ.ne'
  refine Prod.ext (by
    ext j
    fin_cases j
    · simp [hopfGalerkinL, hopfGalerkinV0, hopfGalerkinF0]
      field_simp [hωC]
      rw [Complex.I_sq]
      ring
    · simp [hopfGalerkinL, hopfGalerkinV0, hopfGalerkinF0]
      field_simp [hωC]
      rw [Complex.I_sq]
      ring
    · simp [hopfGalerkinL, hopfGalerkinV0, hopfGalerkinF0]
      field_simp [hγC]
      ring
    · simp [hopfGalerkinL, hopfGalerkinV0, hopfGalerkinF0]) ?_
  simp [hopfGalerkinL, hopfGalerkinV0, hopfGalerkinF0]

private lemma hopfGalerkinQ_ceilVel_eq (g : EuclideanSpace ℂ (Fin 4)) :
    hopfGalerkinQ (ceilVel g) = (galVec 0 0 (g 2) (g 3), 0) := by
  refine Prod.ext (by
    ext j
    fin_cases j <;>
      simp [hopfGalerkinQ, critProjQ_apply, euclideanSpace_fin4_inner, hopfGalerkinW,
        hopfGalerkinV, Fin.sum_univ_two]) ?_
  simp [hopfGalerkinQ, critProjQ_apply, Fin.sum_univ_two]

private lemma hopfGalerkin_graphY_solves {ωc γ : ℝ} (hγ : 0 < γ) (a b : Fin 3) :
    ((extEigvals (hopfGalerkinEig ωc) a + extEigvals (hopfGalerkinEig ωc) b) •
        (massOpB : (EuclideanSpace ℂ (Fin 4) × ℂ) →ₗ[ℂ] (EuclideanSpace ℂ (Fin 4) × ℂ)) -
        hopfGalerkinL ωc γ) (hopfGalerkinGraphY ωc γ a b) =
      secondOrderForcing hopfGalerkinQ hopfGalerkinAdv hopfGalerkinVisc
        (fun i ↦ (extDirectModes (hopfGalerkinV0 ωc γ) hopfGalerkinV i).1.1) a b := by
  set vVel := fun i ↦ (extDirectModes (hopfGalerkinV0 ωc γ) hopfGalerkinV i).1.1
  set lam := extEigvals (hopfGalerkinEig ωc)
  have hlam_re : ∀ i : Fin 3, (lam i).re = 0 := by
    intro i; fin_cases i <;> simp [lam, hopfGalerkinEig]
  have hden : lam a + lam b + (γ : ℂ) ≠ 0 := by
    intro heq
    have hre := congr_arg Complex.re heq
    simp only [Complex.add_re, hlam_re, Complex.ofReal_re, zero_add, Complex.zero_re] at hre
    linarith
  let g : EuclideanSpace ℂ (Fin 4) :=
    -(if a.1 = 0 then (1 : ℂ) else 0) • hopfGalerkinVisc (vVel b) +
      (if a = b then (1 : ℂ) else 0) • hopfGalerkinAdv (vVel a) (vVel b) -
      (hopfGalerkinAdv (vVel a) (vVel b) + hopfGalerkinAdv (vVel b) (vVel a))
  have hg :
      secondOrderForcing hopfGalerkinQ hopfGalerkinAdv hopfGalerkinVisc vVel a b =
        hopfGalerkinQ (ceilVel g) := by
    rw [secondOrderForcing_def]
    dsimp only [g]
    simp only [map_sub, map_add, map_smul, map_neg, neg_smul]
  have hf_simp :
      secondOrderForcing hopfGalerkinQ hopfGalerkinAdv hopfGalerkinVisc vVel a b =
        (galVec 0 0 (g 2) (g 3), 0) := by
    rw [hg, hopfGalerkinQ_ceilVel_eq]
  rw [hf_simp]
  dsimp only [hopfGalerkinGraphY]
  rw [hf_simp]
  refine Prod.ext (by
    ext j
    fin_cases j
    · simp [hopfGalerkinL]
    · simp [hopfGalerkinL]
    · simp only [LinearMap.sub_apply, LinearMap.smul_apply, Prod.smul_fst, Prod.fst_sub,
        massOpB_apply, hopfGalerkinL, stdLinearOp_apply, hopfGalerkinLuu_apply,
        hopfGalerkinGrad_apply, galVec_two, galVec_three, smul_eq_mul, PiLp.sub_apply,
        PiLp.smul_apply, mul_zero]
      change (lam a + lam b) * (g 2 / (lam a + lam b + (γ : ℂ))) -
        (-(γ : ℂ) * (g 2 / (lam a + lam b + (γ : ℂ))) - 0) = g 2
      field_simp [hden]
      ring
    · simp [hopfGalerkinL]) ?_
  simp [hopfGalerkinL]

private lemma hopfGalerkin_graphY_nondeg {ωc γ : ℝ} (hω : ωc ≠ 0) (hγ : 0 < γ)
    (a b : Fin 3) (hab : a ≤ b) :
    (hopfGalerkinGraphY ωc γ a b).1 ≠ 0 ∧ (hopfGalerkinGraphY ωc γ a b).2 ≠ 0 := by
  have hωC : (ωc : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  have hγC : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ.ne'
  have hden :
      extEigvals (hopfGalerkinEig ωc) a + extEigvals (hopfGalerkinEig ωc) b + (γ : ℂ) ≠ 0 := by
    intro heq
    have hre := congr_arg Complex.re heq
    have ha : (extEigvals (hopfGalerkinEig ωc) a).re = 0 := by
      fin_cases a <;> simp [hopfGalerkinEig]
    have hb : (extEigvals (hopfGalerkinEig ωc) b).re = 0 := by
      fin_cases b <;> simp [hopfGalerkinEig]
    simp only [Complex.add_re, ha, hb, Complex.ofReal_re, zero_add, Complex.zero_re] at hre
    linarith
  have hc2 : ∀ (c2 c3 : ℂ), c2 ≠ 0 → c3 ≠ 0 →
      (galVec 0 0 (c2 / (extEigvals (hopfGalerkinEig ωc) a +
        extEigvals (hopfGalerkinEig ωc) b + (γ : ℂ))) 0, c3).1 ≠ 0 ∧
      (galVec 0 0 (c2 / (extEigvals (hopfGalerkinEig ωc) a +
        extEigvals (hopfGalerkinEig ωc) b + (γ : ℂ))) 0, c3).2 ≠ 0 := by
    intro c2 c3 hc2 hc3
    refine ⟨fun h ↦ ?_, hc3⟩
    have h2 := congr_arg (fun u : EuclideanSpace ℂ (Fin 4) ↦ u 2) h
    simp only [galVec_two, PiLp.zero_apply, div_eq_zero_iff] at h2
    exact h2.elim hc2 hden
  dsimp only [hopfGalerkinGraphY]
  fin_cases a <;> fin_cases b <;> dsimp only
  all_goals try (exfalso; revert hab; decide)
  · -- (0, 0)
    have hf2 : (secondOrderForcing hopfGalerkinQ hopfGalerkinAdv hopfGalerkinVisc
        (fun i ↦ (extDirectModes (hopfGalerkinV0 ωc γ) hopfGalerkinV i).1.1) 0 0).1 2 =
        -((1 : ℂ) / (γ : ℂ) + 6 / (ωc : ℂ) ^ 2) := by
      simp only [secondOrderForcing_diag, Fin.coe_ofNat_eq_mod, Nat.zero_mod, ↓reduceIte,
        one_smul, extDirectModes_zero, hopfGalerkinV0, hopfGalerkinVisc_apply, map_neg,
        hopfGalerkinQ_ceilVel_eq, galVec_zero, galVec_one, galVec_two, galVec_three,
        hopfGalerkinAdv_apply, Prod.fst_sub, Prod.fst_neg, PiLp.sub_apply, PiLp.neg_apply]
      field_simp [hωC, hγC]
      rw [Complex.I_sq]
      ring
    have hf3 : (secondOrderForcing hopfGalerkinQ hopfGalerkinAdv hopfGalerkinVisc
        (fun i ↦ (extDirectModes (hopfGalerkinV0 ωc γ) hopfGalerkinV i).1.1) 0 0).1 3 =
        6 / (ωc : ℂ) ^ 2 := by
      simp only [secondOrderForcing_diag, Fin.coe_ofNat_eq_mod, Nat.zero_mod, ↓reduceIte,
        one_smul, extDirectModes_zero, hopfGalerkinV0, hopfGalerkinVisc_apply, map_neg,
        hopfGalerkinQ_ceilVel_eq, galVec_zero, galVec_one, galVec_two, galVec_three,
        hopfGalerkinAdv_apply, Prod.fst_sub, Prod.fst_neg, PiLp.sub_apply, PiLp.neg_apply]
      field_simp [hωC]
      rw [Complex.I_sq]
      ring
    simp only [Fin.zero_eta]
    rw [hf2, hf3]
    refine hc2 _ _ (neg_ne_zero.mpr fun h ↦ ?_) (div_ne_zero (by norm_num) (pow_ne_zero 2 hωC))
    have hre := congr_arg Complex.re h
    have h1 : (1 / (γ : ℂ)).re = 1 / γ := by
      rw [one_div, ← Complex.ofReal_inv, Complex.ofReal_re, one_div]
    have h2 : (6 / (ωc : ℂ) ^ 2).re = 6 / ωc ^ 2 := by
      norm_cast
    rw [Complex.add_re, h1, h2, Complex.zero_re] at hre
    have hpos : 0 < 1 / γ + 6 / ωc ^ 2 :=
      add_pos (one_div_pos.mpr hγ) (div_pos (by norm_num) (sq_pos_of_ne_zero hω))
    linarith
  · -- (0, 1)
    have h01 : (0 : Fin 3) ≠ 1 := by decide
    have hf2 : (secondOrderForcing hopfGalerkinQ hopfGalerkinAdv hopfGalerkinVisc
        (fun i ↦ (extDirectModes (hopfGalerkinV0 ωc γ) hopfGalerkinV i).1.1) 0 1).1 2 =
        -6 * Complex.I / (ωc : ℂ) := by
      simp only [secondOrderForcing_offDiag _ _ _ _ h01, Fin.coe_ofNat_eq_mod, Nat.zero_mod,
        ↓reduceIte, one_smul, extDirectModes_zero, extDirectModes_fin3_one, ceilState_apply,
        hopfGalerkinV0, hopfGalerkinV, hopfGalerkinVisc_apply, map_neg, hopfGalerkinAdv_apply,
        hopfGalerkinQ_ceilVel_eq, galVec_zero, galVec_one, galVec_two, galVec_three,
        Matrix.cons_val_zero, Prod.fst_sub, Prod.fst_neg, PiLp.sub_apply, PiLp.neg_apply,
        PiLp.add_apply]
      field_simp [hωC]
      ring
    have hf3 : (secondOrderForcing hopfGalerkinQ hopfGalerkinAdv hopfGalerkinVisc
        (fun i ↦ (extDirectModes (hopfGalerkinV0 ωc γ) hopfGalerkinV i).1.1) 0 1).1 3 =
        6 * Complex.I / (ωc : ℂ) := by
      simp only [secondOrderForcing_offDiag _ _ _ _ h01, Fin.coe_ofNat_eq_mod, Nat.zero_mod,
        ↓reduceIte, one_smul, extDirectModes_zero, extDirectModes_fin3_one, ceilState_apply,
        hopfGalerkinV0, hopfGalerkinV, hopfGalerkinVisc_apply, map_neg, hopfGalerkinAdv_apply,
        hopfGalerkinQ_ceilVel_eq, galVec_zero, galVec_one, galVec_two, galVec_three,
        Matrix.cons_val_zero, Prod.fst_sub, Prod.fst_neg, PiLp.sub_apply, PiLp.neg_apply,
        PiLp.add_apply]
      field_simp [hωC]
      ring
    simp only [Fin.zero_eta, Fin.mk_one]
    rw [hf2, hf3]
    exact hc2 _ _ (div_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) hωC)
      (div_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) hωC)
  · -- (0, 2)
    have h02 : (0 : Fin 3) ≠ 2 := by decide
    have hf2 : (secondOrderForcing hopfGalerkinQ hopfGalerkinAdv hopfGalerkinVisc
        (fun i ↦ (extDirectModes (hopfGalerkinV0 ωc γ) hopfGalerkinV i).1.1) 0 2).1 2 =
        -6 * Complex.I / (ωc : ℂ) := by
      simp only [secondOrderForcing_offDiag _ _ _ _ h02, Fin.coe_ofNat_eq_mod, Nat.zero_mod,
        ↓reduceIte, one_smul, extDirectModes_zero, extDirectModes_fin3_two, ceilState_apply,
        hopfGalerkinV0, hopfGalerkinV, hopfGalerkinVisc_apply, map_neg, hopfGalerkinAdv_apply,
        hopfGalerkinQ_ceilVel_eq, galVec_zero, galVec_one, galVec_two, Matrix.cons_val_one,
        Matrix.cons_val_zero, Prod.fst_sub, Prod.fst_neg, PiLp.sub_apply, PiLp.neg_apply,
        PiLp.add_apply]
      field_simp [hωC]
      ring
    have hf3 : (secondOrderForcing hopfGalerkinQ hopfGalerkinAdv hopfGalerkinVisc
        (fun i ↦ (extDirectModes (hopfGalerkinV0 ωc γ) hopfGalerkinV i).1.1) 0 2).1 3 =
        6 * Complex.I / (ωc : ℂ) := by
      simp only [secondOrderForcing_offDiag _ _ _ _ h02, Fin.coe_ofNat_eq_mod, Nat.zero_mod,
        ↓reduceIte, one_smul, extDirectModes_zero, extDirectModes_fin3_two, ceilState_apply,
        hopfGalerkinV0, hopfGalerkinV, hopfGalerkinVisc_apply, map_neg, hopfGalerkinAdv_apply,
        hopfGalerkinQ_ceilVel_eq, galVec_zero, galVec_one, galVec_three, Matrix.cons_val_one,
        Matrix.cons_val_zero, Prod.fst_sub, Prod.fst_neg, PiLp.sub_apply, PiLp.neg_apply,
        PiLp.add_apply]
      field_simp [hωC]
      ring
    rw [show (⟨0, by decide⟩ : Fin 3) = 0 from rfl, show (⟨2, by decide⟩ : Fin 3) = 2 from rfl,
      hf2, hf3]
    exact hc2 _ _ (div_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) hωC)
      (div_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) hωC)
  · -- (1, 1)
    have hf2 : (secondOrderForcing hopfGalerkinQ hopfGalerkinAdv hopfGalerkinVisc
        (fun i ↦ (extDirectModes (hopfGalerkinV0 ωc γ) hopfGalerkinV i).1.1) 1 1).1 2 = 1 := by
      simp [secondOrderForcing_diag, hopfGalerkinV]
    have hf3 : (secondOrderForcing hopfGalerkinQ hopfGalerkinAdv hopfGalerkinVisc
        (fun i ↦ (extDirectModes (hopfGalerkinV0 ωc γ) hopfGalerkinV i).1.1) 1 1).1 3 = -1 := by
      simp [secondOrderForcing_diag, hopfGalerkinV]
    simp only [Fin.mk_one]
    rw [hf2, hf3]
    exact hc2 1 (-1) one_ne_zero (by norm_num)
  · -- (1, 2)
    have h12 : (1 : Fin 3) ≠ 2 := by decide
    have hf2 : (secondOrderForcing hopfGalerkinQ hopfGalerkinAdv hopfGalerkinVisc
        (fun i ↦ (extDirectModes (hopfGalerkinV0 ωc γ) hopfGalerkinV i).1.1) 1 2).1 2 = 4 := by
      simp [secondOrderForcing_offDiag _ _ _ _ h12, hopfGalerkinV]
      norm_num
    have hf3 : (secondOrderForcing hopfGalerkinQ hopfGalerkinAdv hopfGalerkinVisc
        (fun i ↦ (extDirectModes (hopfGalerkinV0 ωc γ) hopfGalerkinV i).1.1) 1 2).1 3 = -4 := by
      simp [secondOrderForcing_offDiag _ _ _ _ h12, hopfGalerkinV]
      norm_num
    rw [show (⟨1, by decide⟩ : Fin 3) = 1 from rfl, show (⟨2, by decide⟩ : Fin 3) = 2 from rfl,
      hf2, hf3]
    exact hc2 4 (-4) (by norm_num) (by norm_num)
  · -- (2, 2)
    have hf2 : (secondOrderForcing hopfGalerkinQ hopfGalerkinAdv hopfGalerkinVisc
        (fun i ↦ (extDirectModes (hopfGalerkinV0 ωc γ) hopfGalerkinV i).1.1) 2 2).1 2 = 1 := by
      simp [secondOrderForcing_diag, hopfGalerkinV]
    have hf3 : (secondOrderForcing hopfGalerkinQ hopfGalerkinAdv hopfGalerkinVisc
        (fun i ↦ (extDirectModes (hopfGalerkinV0 ωc γ) hopfGalerkinV i).1.1) 2 2).1 3 = -1 := by
      simp [secondOrderForcing_diag, hopfGalerkinV]
    rw [show (⟨2, by decide⟩ : Fin 3) = 2 from rfl, hf2, hf3]
    exact hc2 1 (-1) one_ne_zero (by norm_num)

/-- Joint non-degenerate verification theorem: on the single concrete 4-velocity / 1-pressure
incompressible Navier--Stokes Hopf Galerkin system (`U := EuclideanSpace ℂ (Fin 4)`, `P := ℂ`,
for any `ωc ≠ 0` and `γ > 0`), **every** hypothesis and conclusion of:
1. `extInner_extAdjointOp` (`Defs`),
2. `extBiorthogonality_complete` (`SpectralExtension`),
3. `extSystemReformulation_iff` (`ProjectorsAndReformulation`),
4. `secondOrderGraphEq_iff` (`AsymptoticExpansion`),
5. `amplitudeEq_second_third_order_decomp` (`AsymptoticExpansion`), and
6. `imagAxisNonSingular_pair` (`AsymptoticExpansion`)
hold simultaneously, with non-zero pressure gradient/divergence coupling, a strictly damped
divergence-free eigenmode `(e₂, 0)` at `-γ < 0`, non-zero parameter mode `v₀`, non-zero quadratic
graph solutions `y_{a,b}`, and nontrivial cubic feedback into the critical amplitude ODEs. -/
theorem hopfGalerkin_joint_verification {ωc γ : ℝ} (hω : ωc ≠ 0) (hγ : 0 < γ)
    (w₁ w₂ : (EuclideanSpace ℂ (Fin 4) × ℂ) × ℂ)
    (x xDot : Fin 3 → ℂ) (k : Fin 3) :
    let L := hopfGalerkinL ωc γ
    let LAdj := hopfGalerkinLAdj ωc γ
    let f₀ := hopfGalerkinF0
    let v₀ := hopfGalerkinV0 ωc γ
    let v := hopfGalerkinV
    let w := hopfGalerkinW
    let eig := hopfGalerkinEig ωc
    let ζAdj := hopfGalerkinZetaAdj ωc
    let adv := hopfGalerkinAdv
    let visc := hopfGalerkinVisc
    let vVel := fun i ↦ (extDirectModes v₀ v i).1.1
    let wExt := fun i ↦ (extAdjModes w ζAdj i).1
    let y := hopfGalerkinGraphY ωc γ
    let usState : EuclideanSpace ℂ (Fin 4) × ℂ := (galVec 0 0 1 0, 0)
    let dtBUs : EuclideanSpace ℂ (Fin 4) × ℂ := (galVec 0 0 (-γ) 0, 0)
    -- Non-degeneracy of operators, damped mode, parameter mode, and graph fields:
    (hopfGalerkinGrad ≠ 0 ∧ hopfGalerkinDiv ≠ 0 ∧ adv ≠ 0 ∧ visc ≠ 0 ∧
      v₀.1 ≠ 0 ∧ v₀.2 ≠ 0 ∧
      IsPencilEigenpair L massOpB (-(γ : ℂ)) usState ∧
      (∀ a b : Fin 3, a ≤ b → (y a b).1 ≠ 0 ∧ (y a b).2 ≠ 0)) ∧
    -- 1. `Defs.extInner_extAdjointOp`:
    (extInner (extAdjointOp LAdj f₀ w₁) w₂ = extInner w₁ (extLinearOp L f₀ w₂)) ∧
    -- 2. `SpectralExtension.extBiorthogonality_complete`:
    (∀ i j : Fin 3,
      extInner (extAdjModes w ζAdj i) (extMassOpB (extDirectModes v₀ v j)) =
        if i = j then 1 else 0) ∧
    -- 3. `ProjectorsAndReformulation.extSystemReformulation_iff`:
    (extSystemResidual L f₀ (extDirectModes v₀ v) x xDot usState dtBUs
        (nonlinearOpN adv visc vVel x usState.1) = 0 ↔
      (xDot 0 = 0 ∧
        ∀ i : Fin 2, xDot i.succ = eig i * x i.succ +
          extNonlinearF (P := ℂ) (extAdjModes w ζAdj) adv visc vVel x usState.1 i.succ) ∧
      dtBUs = L usState + stableNonlinearG v w adv visc vVel x usState.1) ∧
    -- 4. `AsymptoticExpansion.secondOrderGraphEq_iff` (and actual solution equality):
    (quadraticGraphLhs L (extEigvals eig) y =
      quadraticGraphRhs hopfGalerkinQ adv visc vVel) ∧
    -- 5. `AsymptoticExpansion.amplitudeEq_second_third_order_decomp`:
    (MvPolynomial.homogeneousComponent 2 (amplitudePoly adv visc vVel wExt y k) =
        amplitudeSecondOrderF2 adv visc vVel wExt k ∧
      MvPolynomial.homogeneousComponent 3 (amplitudePoly adv visc vVel wExt y k) =
        amplitudeThirdOrderF3 adv visc vVel wExt y k ∧
      MvPolynomial.homogeneousComponent 4 (amplitudePoly adv visc vVel wExt y k) =
        amplitudeFourthOrderF4 adv wExt y k) ∧
    -- 6. `AsymptoticExpansion.imagAxisNonSingular_pair`:
    (∀ i j : Fin 3, extEigvals eig i + extEigvals eig j ∉ hopfGalerkinPoles γ) := by
  dsimp only
  have hAdj : ∀ u₁ u₂, stdInner (hopfGalerkinLAdj ωc γ u₁) u₂ =
      stdInner u₁ (hopfGalerkinL ωc γ u₂) := hopfGalerkin_stdAdjoint
  have heig_ne : ∀ i : Fin 2, hopfGalerkinEig ωc i ≠ 0 := fun i ↦ by
    fin_cases i <;> dsimp only <;> simp [hopfGalerkinEig, Complex.I_ne_zero, hω]
  have hv₀_sub : hopfGalerkinL ωc γ (hopfGalerkinV0 ωc γ) - ceilVel hopfGalerkinF0 = 0 :=
    hopfGalerkin_v0_eq hω hγ
  have hv₀_eig :
      IsPencilEigenpair (extLinearOp (hopfGalerkinL ωc γ) hopfGalerkinF0) extMassOpB 0
        (hopfGalerkinV0 ωc γ, (1 : ℂ)) :=
    (isPencilEigenpair_ext_zero_iff _ _ _ _).mpr (by simpa using hv₀_sub)
  have hζ : ∀ i : Fin 2,
      starRingEnd ℂ (hopfGalerkinEig ωc i) * hopfGalerkinZetaAdj ωc i =
        -⟪hopfGalerkinF0, (hopfGalerkinW i).1⟫_ℂ := fun i ↦ by
    have hstar : starRingEnd ℂ (hopfGalerkinEig ωc i) ≠ 0 :=
      (map_ne_zero (starRingEnd ℂ)).mpr (heig_ne i)
    simp [hopfGalerkinZetaAdj, extAdjointScale_apply, mul_div_cancel₀ _ hstar]
  have hus : ∀ i : Fin 2,
      stdInner (hopfGalerkinW i) (massOpB (galVec 0 0 1 0, (0 : ℂ))) = 0 := fun i ↦ by
    fin_cases i <;> dsimp only <;>
      simp [euclideanSpace_fin4_inner, hopfGalerkinW]
  have hdt : ∀ i : Fin 2,
      stdInner (hopfGalerkinW i) (galVec 0 0 (-(γ : ℂ)) 0, (0 : ℂ)) = 0 := fun i ↦ by
    fin_cases i <;> dsimp only <;>
      simp [euclideanSpace_fin4_inner, hopfGalerkinW]
  have hnondeg :
      hopfGalerkinGrad ≠ 0 ∧ hopfGalerkinDiv ≠ 0 ∧ hopfGalerkinAdv ≠ 0 ∧ hopfGalerkinVisc ≠ 0 ∧
        (hopfGalerkinV0 ωc γ).1 ≠ 0 ∧ (hopfGalerkinV0 ωc γ).2 ≠ 0 ∧
        IsPencilEigenpair (hopfGalerkinL ωc γ) massOpB (-(γ : ℂ)) (galVec 0 0 1 0, 0) ∧
        (∀ a b : Fin 3, a ≤ b →
          (hopfGalerkinGraphY ωc γ a b).1 ≠ 0 ∧ (hopfGalerkinGraphY ωc γ a b).2 ≠ 0) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun a b hab ↦ hopfGalerkin_graphY_nondeg hω hγ a b hab⟩
    · intro h
      have h1 := congr_arg (fun T ↦ (T (1 : ℂ)) 3) h
      simp at h1
    · intro h
      have h1 := congr_arg (fun T ↦ T (galVec 0 0 0 1)) h
      simp at h1
    · intro h
      have h1 := congr_arg (fun T ↦ (T (galVec 1 0 0 0) (galVec 1 0 0 0)) 2) h
      simp at h1
    · intro h
      have h1 := congr_arg (fun T ↦ (T (galVec 1 0 0 0)) 0) h
      simp at h1
    · intro h
      have h1 := congr_arg (fun u ↦ u 2) h
      simp [hopfGalerkinV0, hγ.ne'] at h1
    · simp [hopfGalerkinV0]
    · rw [isPencilEigenpair_iff]
      refine Prod.ext (by ext j; fin_cases j <;> simp [hopfGalerkinL]) ?_
      simp [hopfGalerkinL]
  refine ⟨hnondeg, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact extInner_extAdjointOp hopfGalerkinF0 hAdj w₁ w₂
  · intro i j
    exact extBiorthogonality_complete hopfGalerkinF0 hAdj heig_ne hopfGalerkin_adjoint_eig
      hopfGalerkin_biorth hv₀_eig (by simp)
      rfl (fun _ ↦ rfl) rfl (fun _ ↦ rfl) i j
  · exact extSystemReformulation_iff hopfGalerkin_biorth hv₀_sub hopfGalerkin_direct_eig
      hopfGalerkin_adjoint_eig hAdj hζ heig_ne hus hdt hopfGalerkinAdv hopfGalerkinVisc x xDot
  · rw [secondOrderGraphEq_iff]
    intro a b _
    exact hopfGalerkin_graphY_solves hγ a b
  · exact amplitudeEq_second_third_order_decomp hopfGalerkinAdv hopfGalerkinVisc
      (fun i ↦ (extDirectModes (hopfGalerkinV0 ωc γ) hopfGalerkinV i).1.1)
      (fun i ↦ (extAdjModes hopfGalerkinW (hopfGalerkinZetaAdj ωc) i).1)
      (hopfGalerkinGraphY ωc γ) k
  · intro i j
    refine imagAxisNonSingular_pair (hopfGalerkinPoles γ) (extEigvals (hopfGalerkinEig ωc))
      (fun lam hlam ↦ ?_) (fun idx ↦ ?_) i j
    · simp only [hopfGalerkinPoles, Set.mem_singleton_iff] at hlam
      subst hlam
      simpa using hγ
    · fin_cases idx <;> simp [hopfGalerkinEig]

end Papers.arxiv_2411_03727
