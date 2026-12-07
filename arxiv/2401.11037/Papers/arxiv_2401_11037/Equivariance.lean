module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minkai Xu, Jiaqi Han, Aaron Lou, Jean
   Kossaifi, Arvind Ramanathan, Kamyar Azizzadenesheli, Jure Leskovec, Stefano Ermon, Anima
   Anandkumar, "Equivariant Graph Neural Operator for Modeling 3D Dynamics", arXiv:2401.11037
   (v2), https://arxiv.org/abs/2401.11037v2. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_11037.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases

/-!
# Equivariance of Temporal Fourier Convolutions and Generalized EGNO Blocks

This module proves the rotational and roto-translational equivariance theorems for the Equivariant
Graph Neural Operator (EGNO) architecture of `arXiv:2401.11037v2` under standard Lean axioms.

1. Forward and inverse discrete Fourier equivariance on 3D directional signals and geometric graph
   trajectories (`dft_rotVec3C`, `truncDFT_rotVec3C`, `geomDFT_rotTrajectory`,
   `isBandLimitedDFT_rotVec3C`, `truncInvDFT_rotVec3C_of_categorical`, `truncInvDFT_rotVec3C`,
   `geomInvDFT_rotFreqGeomGraph`), covering both categorical frequency-truncation closure and
   unconditional inverse linearity.
2. Spectral channel-mixing equivariance (`mulFreqZ_rotVec3C`, `blockDiagFreqMul_rotFreqGeomGraph`,
   `temporalKernel_rotTrajectory`) and norm-gated activation equivariance (`gatedVecAct_rotVec3`,
   `temporalActivation_rotGeomGraph`), paired with a concrete `SO(3)` counterexample
   (`not_forall_coordwiseVecAct_rotVec3`) for non-gated coordinatewise ReLU on `Vec3`.
3. Full `SO(3)`-equivariance of `temporalConvLayer`, center-of-mass `SE(3)`-equivariance of
   `comTemporalConvLayer`, `egnoPhaseBlock`, and multi-block `egnoPhaseStack`, a concrete pairwise
   distance-weighted EGNN message-passing instantiation of `IsSE3EquivariantLayer` on `n + 2 ≥ 2`
   particles, and `SE(3)`-invariance of `finalMSE` and `averageMSE`.

## Source correspondence

From `icml2024.tex` (`arXiv:2401.11037v2`):

- Lemma A.2 (`\label{lemma:fourier}`, lines 781--810): `dft_rotVec3C`, `truncDFT_rotVec3C`,
  `geomDFT_rotTrajectory`, `isBandLimitedDFT_rotVec3C`, `truncInvDFT_rotVec3C_of_categorical`,
  `truncInvDFT_rotVec3C`, `geomInvDFT_rotFreqGeomGraph`.
- Proof of Theorem 4.1 intermediate steps (`\label{eqn:proof:sigma}`,
  lines 314--317 and 831--902): `mulFreqZ_rotVec3C`, `blockDiagFreqMul_rotFreqGeomGraph`,
  `temporalKernel_rotTrajectory`, `gatedVecAct_rotVec3`, `temporalActivation_rotGeomGraph`,
  `coordwiseVecAct`, `quarterTurnZ`, `not_forall_coordwiseVecAct_rotVec3`.
- Theorem 4.1 (`\label{theorem:equivariance}`, lines 318--322 and 814--900):
  `temporalConvLayer_rotTrajectory`, `temporalConvLayer_rotTrajectory_eq`.
- Section 4.3 (`\label{subsec:method-arch}`, lines 327--338) and Section 5.1
  (`\label{subsec:exp-nbody}`, lines 520, 583): `centerOfMass_se3`, `zeroCoMPhase_se3PhaseGraph`,
  `comTemporalConvLayer_se3Equivariant`, `egnoPhaseBlock_se3Equivariant`, `egnoPhaseStack`,
  `egnoPhaseStack_se3Equivariant`, `egnnMessagePassingLayer`,
  `egnnMessagePassingLayer_isSE3Equivariant`, `egnoPhaseStack_egnn_se3Equivariant`,
  `exists_nontrivial_se3Equivariant_egnnLayer`, `finalMSE_se3_invariant`,
  `averageMSE_se3_invariant`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_11037

open Matrix BigOperators

/-! ### Finite-Sum Linearity Helpers for Real and Complex Rotations -/

private theorem rotVec3_finset_sum {ι : Type*} (R : SO3) (s : Finset ι) (g : ι → Vec3) :
    rotVec3 R (∑ i ∈ s, g i) = ∑ i ∈ s, rotVec3 R (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

private theorem rotVec3C_finset_sum {ι : Type*} (R : SO3) (s : Finset ι) (g : ι → Vec3C) :
    rotVec3C R (∑ i ∈ s, g i) = ∑ i ∈ s, rotVec3C R (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

private theorem ofLp_finset_sum_vec3 {ι : Type*} (s : Finset ι) (g : ι → Vec3) (a : Fin 3) :
    (∑ i ∈ s, g i).ofLp a = ∑ i ∈ s, (g i).ofLp a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih => simp [Finset.sum_insert hx, ih]

private theorem ofLp_finset_sum_vec3C {ι : Type*} (s : Finset ι) (g : ι → Vec3C) (a : Fin 3) :
    (∑ i ∈ s, g i).ofLp a = ∑ i ∈ s, (g i).ofLp a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih => simp [Finset.sum_insert hx, ih]

private theorem dft_vec3C_ofLp {P : ℕ} [NeZero P] (Φ : ZMod P → Vec3C) (k : ZMod P) (a : Fin 3) :
    (ZMod.dft Φ k).ofLp a = ZMod.dft (fun t ↦ (Φ t).ofLp a) k := by
  rw [ZMod.dft_apply, ZMod.dft_apply, ofLp_finset_sum_vec3C]
  rfl

/-! ### Fourier and Inverse Fourier Action `SO(3)`-Equivariance -/

/-- Coordinatewise `SO(3)`-equivariance of the discrete Fourier transform on `Vec3C`-valued
temporal signals at frequency mode `k : ZMod P`. -/
@[simp]
theorem dft_rotVec3C_apply {P : ℕ} [NeZero P] (R : SO3) (Φ : ZMod P → Vec3C) (k : ZMod P) :
    ZMod.dft (fun t ↦ rotVec3C R (Φ t)) k = rotVec3C R (ZMod.dft Φ k) := by
  ext a
  have hlin :
      (∑ b : Fin 3, (R.1 a b : ℂ) * ZMod.dft (fun t ↦ (Φ t).ofLp b) k) =
        ZMod.dft (fun t ↦ ∑ b : Fin 3, (R.1 a b : ℂ) * (Φ t).ofLp b) k := by
    have hfun :
        (fun t : ZMod P ↦ ∑ b : Fin 3, (R.1 a b : ℂ) * (Φ t).ofLp b) =
          ∑ b : Fin 3, (R.1 a b : ℂ) • (fun t : ZMod P ↦ (Φ t).ofLp b) := by
      ext t; simp
    rw [hfun, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [LinearEquiv.map_smul, Pi.smul_apply, smul_eq_mul]
  calc
    (ZMod.dft (fun t ↦ rotVec3C R (Φ t)) k).ofLp a
        = ZMod.dft (fun t ↦ (rotVec3C R (Φ t)).ofLp a) k :=
          dft_vec3C_ofLp (fun t ↦ rotVec3C R (Φ t)) k a
    _ = ZMod.dft (fun t ↦ ∑ b : Fin 3, (R.1 a b : ℂ) * (Φ t).ofLp b) k := by
          simp only [rotVec3C_apply]
    _ = ∑ b : Fin 3, (R.1 a b : ℂ) * ZMod.dft (fun t ↦ (Φ t).ofLp b) k := hlin.symm
    _ = ∑ b : Fin 3, (R.1 a b : ℂ) * (ZMod.dft Φ k).ofLp b := by
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [dft_vec3C_ofLp]
    _ = (rotVec3C R (ZMod.dft Φ k)).ofLp a := (rotVec3C_apply R (ZMod.dft Φ k) a).symm

/-- Function-level `SO(3)`-equivariance of the discrete Fourier transform on `Vec3C` signals. -/
theorem dft_rotVec3C {P : ℕ} [NeZero P] (R : SO3) (Φ : ZMod P → Vec3C) :
    ZMod.dft (fun t ↦ rotVec3C R (Φ t)) = fun k ↦ rotVec3C R (ZMod.dft Φ k) := by
  ext k a; rw [dft_rotVec3C_apply]

/-- Function-level `SO(3)`-equivariance of the truncated discrete Fourier transform on
`Vec3C`-valued signals. -/
theorem truncDFT_rotVec3C (P I : ℕ) [NeZero P] (R : SO3) (Φ : ZMod P → Vec3C) :
    truncDFT P I (fun t ↦ rotVec3C R (Φ t)) = fun i ↦ rotVec3C R (truncDFT P I Φ i) := by
  funext i
  rw [congr_fun (truncDFT_def P I (fun t ↦ rotVec3C R (Φ t))) i,
    congr_fun (truncDFT_def P I Φ) i, dft_rotVec3C_apply]

/-- Forward discrete Fourier transform on geometric graph trajectories is `SO(3)`-equivariant:
`𝓕(R · f) = R · 𝓕(f)`. -/
theorem geomDFT_rotTrajectory (P I : ℕ) [NeZero P] {N k m : ℕ}
    (R : SO3) (f : ZMod P → GeomGraph N k m) :
    geomDFT P I (rotTrajectory R f) = rotFreqGeomGraph R (geomDFT P I f) := by
  refine FreqGeomGraph.ext (by ext u i j; simp) ?_
  funext u i s
  rw [geomDFT_Z, rotFreqGeomGraph_Z, geomDFT_Z]
  simp only [rotTrajectory_apply, rotGeomGraph_Z, ofRealVec3_rotVec3]
  exact congr_fun (truncDFT_rotVec3C P I R (fun t ↦ ofRealVec3 ((f t).Z u s))) i

/-- Closure of the frequency-truncated subspace `IsBandLimitedDFT P I` under addition and complex
scalar multiplication. -/
theorem isBandLimitedDFT_add_smul {P I : ℕ} [NeZero P] {E : Type*} [AddCommGroup E] [Module ℂ E]
    (c₁ c₂ : ℂ) {Φ₁ Φ₂ : ZMod P → E}
    (h₁ : IsBandLimitedDFT P I Φ₁) (h₂ : IsBandLimitedDFT P I Φ₂) :
    IsBandLimitedDFT P I (c₁ • Φ₁ + c₂ • Φ₂) := by
  rw [isBandLimitedDFT_iff] at h₁ h₂ ⊢
  intro k hk
  simp [h₁ k hk, h₂ k hk]

/-- Closure of the frequency-truncated subspace `IsBandLimitedDFT P I` under `rotVec3C R`. -/
theorem isBandLimitedDFT_rotVec3C {P I : ℕ} [NeZero P] (R : SO3)
    {Φ : ZMod P → Vec3C} (hΦ : IsBandLimitedDFT P I Φ) :
    IsBandLimitedDFT P I (fun t ↦ rotVec3C R (Φ t)) := by
  rw [isBandLimitedDFT_iff] at hΦ ⊢
  intro k hk
  rw [dft_rotVec3C_apply, hΦ k hk, rotVec3C_zero]

/-- Categorical right/left-inverse deduction of `SO(3)`-equivariance for `truncInvDFT P I` when
`I ≤ P`: since `R · (𝓕⁻¹ Ψ)` stays in `IsBandLimitedDFT P I`, the identity
`𝓕(R · 𝓕⁻¹ Ψ) = R · 𝓕(𝓕⁻¹ Ψ) = R · Ψ` inverts on the left to `𝓕⁻¹(R · Ψ) = R · 𝓕⁻¹ Ψ`. -/
theorem truncInvDFT_rotVec3C_of_categorical {P I : ℕ} [NeZero P] (hIP : I ≤ P)
    (R : SO3) (Ψ : Fin I → Vec3C) :
    truncInvDFT P I (fun i ↦ rotVec3C R (Ψ i)) =
      fun t ↦ rotVec3C R (truncInvDFT P I Ψ t) := by
  have hBL : IsBandLimitedDFT P I (fun t ↦ rotVec3C R (truncInvDFT P I Ψ t)) :=
    isBandLimitedDFT_rotVec3C R (isBandLimitedDFT_truncInvDFT P I Ψ)
  have hFwd :
      truncDFT P I (fun t ↦ rotVec3C R (truncInvDFT P I Ψ t)) =
        fun i ↦ rotVec3C R (Ψ i) := by
    rw [truncDFT_rotVec3C, truncDFT_truncInvDFT hIP]
  calc
    truncInvDFT P I (fun i ↦ rotVec3C R (Ψ i))
        = truncInvDFT P I (truncDFT P I (fun t ↦ rotVec3C R (truncInvDFT P I Ψ t))) := by
          rw [hFwd]
    _ = fun t ↦ rotVec3C R (truncInvDFT P I Ψ t) :=
          truncInvDFT_truncDFT_of_isBandLimitedDFT hBL

private theorem zeroPadModes_rotVec3C (P I : ℕ) (R : SO3) (Ψ : Fin I → Vec3C) (k : ZMod P) :
    zeroPadModes P I (fun i ↦ rotVec3C R (Ψ i)) k = rotVec3C R (zeroPadModes P I Ψ k) := by
  by_cases hk : ZMod.val k < I
  · rw [zeroPadModes_of_lt _ hk, zeroPadModes_of_lt _ hk]
  · rw [zeroPadModes_of_ge _ (le_of_not_gt hk), zeroPadModes_of_ge _ (le_of_not_gt hk),
      rotVec3C_zero]

/-- Unconditional `SO(3)`-equivariance of `truncInvDFT P I` on `Vec3C` modes for arbitrary `P, I`
(`[NeZero P]`) via direct linearity of `zeroPadModes` and the inverse discrete Fourier sum. -/
theorem truncInvDFT_rotVec3C (P I : ℕ) [NeZero P] (R : SO3) (Ψ : Fin I → Vec3C) :
    truncInvDFT P I (fun i ↦ rotVec3C R (Ψ i)) =
      fun t ↦ rotVec3C R (truncInvDFT P I Ψ t) := by
  funext t
  rw [truncInvDFT_apply, truncInvDFT_apply, rotVec3C_smul, rotVec3C_finset_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [zeroPadModes_rotVec3C, rotVec3C_smul]

/-- Inverse discrete Fourier transform on frequency-domain geometric graph spectra is
`SO(3)`-equivariant: `𝓕⁻¹(R · F) = R · 𝓕⁻¹(F)`. -/
theorem geomInvDFT_rotFreqGeomGraph (P I : ℕ) [NeZero P] {N k m : ℕ}
    (R : SO3) (F : FreqGeomGraph N I k m) :
    geomInvDFT P I (rotFreqGeomGraph R F) = rotTrajectory R (geomInvDFT P I F) := by
  funext t
  refine GeomGraph.ext (by ext u j; simp) ?_
  funext u s
  rw [geomInvDFT_Z, rotTrajectory_apply, rotGeomGraph_Z, geomInvDFT_Z]
  simp only [rotFreqGeomGraph_Z]
  rw [congr_fun (truncInvDFT_rotVec3C P I R (fun i ↦ F.Z u i s)) t, reVec3_rotVec3C]

/-! ### Spectral Channel Mixing, Gated Nonlinearity, and Non-Gated Counterexample -/

/-- Complex scalar directional-channel mixing `M^Z_θ` commutes with `rotVec3C R`. -/
theorem mulFreqZ_rotVec3C {I m : ℕ} (MZ : Fin I → Fin m → Fin m → ℂ)
    (R : SO3) (FZ : Fin I → Fin m → Vec3C) :
    mulFreqZ MZ (fun i s ↦ rotVec3C R (FZ i s)) =
      fun i s ↦ rotVec3C R (mulFreqZ MZ FZ i s) := by
  funext i s
  rw [mulFreqZ_apply, mulFreqZ_apply, rotVec3C_finset_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [rotVec3C_smul]

/-- Block-diagonal spectral multiplication `diag(M^h_θ, M^Z_θ)` commutes with `rotFreqGeomGraph R`
in the frequency domain. -/
@[simp]
theorem blockDiagFreqMul_rotFreqGeomGraph {N I k m : ℕ}
    (θ : TemporalKernelParams I k m) (R : SO3) (F : FreqGeomGraph N I k m) :
    blockDiagFreqMul θ (rotFreqGeomGraph R F) =
      rotFreqGeomGraph R (blockDiagFreqMul θ F) := by
  refine FreqGeomGraph.ext (by ext u i j; simp) ?_
  funext u i s
  have h1 := congr_fun₂ (blockDiagFreqMul_Z θ (rotFreqGeomGraph R F) u) i s
  have h2 := congr_fun₂ (blockDiagFreqMul_Z θ F u) i s
  have hZ : (rotFreqGeomGraph R F).Z u = fun i' s' ↦ rotVec3C R (F.Z u i' s') := by
    funext i' s'; exact rotFreqGeomGraph_Z R F u i' s'
  rw [h1, rotFreqGeomGraph_Z, h2, hZ, congr_fun₂ (mulFreqZ_rotVec3C θ.MZ R (F.Z u)) i s]

/-- Function-level `SO(3)`-equivariance of the temporal Fourier kernel operator `K_θ`. -/
theorem temporalKernel_rotTrajectory (P I : ℕ) [NeZero P] {N k m : ℕ}
    (θ : TemporalKernelParams I k m) (R : SO3) (f : ZMod P → GeomGraph N k m) :
    temporalKernel P I θ (rotTrajectory R f) =
      rotTrajectory R (temporalKernel P I θ f) := by
  calc
    temporalKernel P I θ (rotTrajectory R f)
        = geomInvDFT P I (blockDiagFreqMul θ (geomDFT P I (rotTrajectory R f))) :=
          temporalKernel_def P I θ (rotTrajectory R f)
    _ = geomInvDFT P I (blockDiagFreqMul θ (rotFreqGeomGraph R (geomDFT P I f))) := by
          rw [geomDFT_rotTrajectory]
    _ = geomInvDFT P I (rotFreqGeomGraph R (blockDiagFreqMul θ (geomDFT P I f))) := by
          rw [blockDiagFreqMul_rotFreqGeomGraph]
    _ = rotTrajectory R (geomInvDFT P I (blockDiagFreqMul θ (geomDFT P I f))) :=
          geomInvDFT_rotFreqGeomGraph P I R (blockDiagFreqMul θ (geomDFT P I f))
    _ = rotTrajectory R (temporalKernel P I θ f) := by
          rw [← temporalKernel_def]

/-- Orientation-preserving norm-gated vector activation `σ̂(z) = σ_Z(‖z‖) • z` is
`SO(3)`-equivariant for any scalar gate `σ_Z : ℝ → ℝ`. -/
theorem gatedVecAct_rotVec3 (σZ : ℝ → ℝ) (R : SO3) (z : Vec3) :
    gatedVecAct σZ (rotVec3 R z) = rotVec3 R (gatedVecAct σZ z) := by
  rw [gatedVecAct_apply, gatedVecAct_apply, norm_rotVec3, rotVec3_smul]

/-- Split geometric graph activation `[σ_h(G_h), σ̂(G_Z)]` commutes with `rotGeomGraph R` for all
scalar functions `σ_h, σ_Z : ℝ → ℝ`. -/
@[simp]
theorem temporalActivation_rotGeomGraph {N k m : ℕ} (σh σZ : ℝ → ℝ)
    (R : SO3) (G : GeomGraph N k m) :
    temporalActivation σh σZ (rotGeomGraph R G) =
      rotGeomGraph R (temporalActivation σh σZ G) := by
  refine GeomGraph.ext (by ext u j; simp) ?_
  funext u s
  rw [temporalActivation_Z, rotGeomGraph_Z, rotGeomGraph_Z, temporalActivation_Z,
    gatedVecAct_rotVec3]

/-- Un-gated coordinatewise scalar activation `(z_1, z_2, z_3) ↦ (σ(z_1), σ(z_2), σ(z_3))` on
`Vec3`, used to demonstrate sharpness of the norm-gated nonlinearity. -/
noncomputable def coordwiseVecAct (σ : ℝ → ℝ) (z : Vec3) : Vec3 :=
  WithLp.toLp 2 (fun a ↦ σ (z.ofLp a))

theorem coordwiseVecAct_def (σ : ℝ → ℝ) (z : Vec3) :
    coordwiseVecAct σ z = WithLp.toLp 2 (fun a ↦ σ (z.ofLp a)) := by
  rfl

@[simp]
theorem coordwiseVecAct_apply (σ : ℝ → ℝ) (z : Vec3) (a : Fin 3) :
    (coordwiseVecAct σ z).ofLp a = σ (z.ofLp a) := by
  rfl

/-- Quarter-turn rotation around the third coordinate axis in `SO(3)`, sending `(x_1, x_2, x_3)`
to `(-x_2, x_1, x_3)`. -/
def quarterTurnZ : SO3 :=
  ⟨!![0, -1, 0; 1, 0, 0; 0, 0, 1], by
    rw [Matrix.mem_specialOrthogonalGroup_iff]
    refine ⟨?_, by simp [Matrix.det_fin_three]⟩
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]⟩

@[simp]
theorem quarterTurnZ_val :
    quarterTurnZ.1 = !![0, -1, 0; 1, 0, 0; 0, 0, 1] := by
  rfl

/-- Applying a non-gated coordinatewise ReLU activation `r ↦ max r 0` directly to `Vec3` fails to
commute with the concrete rotation `quarterTurnZ ∈ SO(3)` at `z = (1, 1, 0)`. -/
theorem coordwiseVecAct_relu_quarterTurnZ_ne :
    coordwiseVecAct (fun r ↦ max r 0)
        (rotVec3 quarterTurnZ (WithLp.toLp 2 ![1, 1, 0])) ≠
      rotVec3 quarterTurnZ
        (coordwiseVecAct (fun r ↦ max r 0) (WithLp.toLp 2 ![1, 1, 0])) := by
  intro hEq
  have h0 := congr_arg (fun v : Vec3 ↦ v.ofLp 0) hEq
  simp [Fin.sum_univ_three] at h0

/-- Coordinatewise scalar activations on `Vec3` are not `SO(3)`-equivariant in general (witnessed
by ReLU `r ↦ max r 0` and `quarterTurnZ ∈ SO(3)`). -/
theorem not_forall_coordwiseVecAct_rotVec3 :
    ¬ ∀ (σ : ℝ → ℝ) (R : SO3) (z : Vec3),
        coordwiseVecAct σ (rotVec3 R z) = rotVec3 R (coordwiseVecAct σ z) := by
  intro hAll
  exact coordwiseVecAct_relu_quarterTurnZ_ne
    (hAll (fun r ↦ max r 0) quarterTurnZ (WithLp.toLp 2 ![1, 1, 0]))

/-! ### `SO(3)`-Equivariance of the Temporal Fourier Convolution Layer -/

/-- Pointwise `SO(3)`-equivariance of the temporal Fourier convolution layer:
`(T_θ (R · f))(t) = R · ((T_θ f)(t))` for every `R ∈ SO(3)` and `t : ZMod P`. -/
theorem temporalConvLayer_rotTrajectory (P I : ℕ) [NeZero P] {N k m : ℕ}
    (σh σZ : ℝ → ℝ) (θ : TemporalKernelParams I k m)
    (R : SO3) (f : ZMod P → GeomGraph N k m) (t : ZMod P) :
    temporalConvLayer P I σh σZ θ (rotTrajectory R f) t =
      rotGeomGraph R (temporalConvLayer P I σh σZ θ f t) := by
  have hK : temporalKernel P I θ (rotTrajectory R f) t =
      rotGeomGraph R (temporalKernel P I θ f t) := by
    simpa using congr_fun (temporalKernel_rotTrajectory P I θ R f) t
  calc
    temporalConvLayer P I σh σZ θ (rotTrajectory R f) t
        = rotTrajectory R f t +
            temporalActivation σh σZ (temporalKernel P I θ (rotTrajectory R f) t) :=
          temporalConvLayer_apply P I σh σZ θ (rotTrajectory R f) t
    _ = rotGeomGraph R (f t) +
          temporalActivation σh σZ (rotGeomGraph R (temporalKernel P I θ f t)) := by
          rw [rotTrajectory_apply, hK]
    _ = rotGeomGraph R (f t) +
          rotGeomGraph R (temporalActivation σh σZ (temporalKernel P I θ f t)) := by
          rw [temporalActivation_rotGeomGraph]
    _ = rotGeomGraph R (f t + temporalActivation σh σZ (temporalKernel P I θ f t)) := by
          rw [← rotGeomGraph_add]
    _ = rotGeomGraph R (temporalConvLayer P I σh σZ θ f t) := by
          rw [← temporalConvLayer_apply]

/-- Trajectory-level `SO(3)`-equivariance of the temporal Fourier convolution layer:
`T_θ (R · f) = R · (T_θ f)`. -/
theorem temporalConvLayer_rotTrajectory_eq (P I : ℕ) [NeZero P] {N k m : ℕ}
    (σh σZ : ℝ → ℝ) (θ : TemporalKernelParams I k m)
    (R : SO3) (f : ZMod P → GeomGraph N k m) :
    temporalConvLayer P I σh σZ θ (rotTrajectory R f) =
      rotTrajectory R (temporalConvLayer P I σh σZ θ f) := by
  funext t
  rw [temporalConvLayer_rotTrajectory, rotTrajectory_apply]

/-! ### Center-of-Mass `SE(3)`-Equivariance, Stacked EGNO Architecture, and Metrics -/

/-- For `N > 0` particles, the center of mass transforms equivariantly under any rigid motion
`(R, μ) ∈ SE(3)`: `centerOfMass (R x + μ) = R (centerOfMass x) + μ`. -/
theorem centerOfMass_se3 {N : ℕ} [NeZero N] (R : SO3) (μ : Vec3) (x : Fin N → Vec3) :
    centerOfMass (fun u ↦ rotVec3 R (x u) + μ) = rotVec3 R (centerOfMass x) + μ := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [centerOfMass_apply, centerOfMass_apply, Finset.sum_add_distrib, ← rotVec3_finset_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ N μ,
    smul_add, ← rotVec3_smul, smul_smul, inv_mul_cancel₀ hN, one_smul]

/-- Subtracting the instantaneous center of mass cancels any global translation `μ ∈ ℝ³`,
reducing the `SE(3)` action `(R, μ)` to the pure `SO(3)` rotation `(R, 0)`. -/
@[simp]
theorem zeroCoMPhase_se3PhaseGraph {N k : ℕ} [NeZero N] (R : SO3) (μ : Vec3)
    (G : PhaseGeomGraph N k) :
    zeroCoMPhase (se3PhaseGraph R μ G) = se3PhaseGraph R 0 (zeroCoMPhase G) := by
  refine PhaseGeomGraph.ext (by ext u j; simp) ?_ (by ext u a; simp)
  ext u a
  have hx : (se3PhaseGraph R μ G).x = fun w ↦ rotVec3 R (G.x w) + μ := by
    funext w; exact se3PhaseGraph_x R μ G w
  rw [zeroCoMPhase_x, hx, centerOfMass_se3, add_sub_add_right_eq_sub, ← rotVec3_sub]
  simp

private theorem toGeomGraph_se3PhaseGraph_zero {N k : ℕ} (R : SO3) (G : PhaseGeomGraph N k) :
    (se3PhaseGraph R 0 G).toGeomGraph = rotGeomGraph R G.toGeomGraph := by
  refine GeomGraph.ext (by ext u j; simp) (by ext u s a; fin_cases s <;> simp)

private theorem ofGeomGraph_rotGeomGraph {N k : ℕ} (R : SO3) (G : GeomGraph N k 2) :
    PhaseGeomGraph.ofGeomGraph (rotGeomGraph R G) =
      se3PhaseGraph R 0 (PhaseGeomGraph.ofGeomGraph G) := by
  refine PhaseGeomGraph.ext (by ext u j; simp) (by ext u a; simp) (by ext u a; simp)

private theorem addCoordOffset_se3PhaseGraph_zero {N k : ℕ} (R : SO3) (c μ : Vec3)
    (G : PhaseGeomGraph N k) :
    addCoordOffset (rotVec3 R c + μ) (se3PhaseGraph R 0 G) =
      se3PhaseGraph R μ (addCoordOffset c G) := by
  refine PhaseGeomGraph.ext (by ext u j; simp) (by ext u a; simp [add_assoc]) (by ext u a; simp)

/-- Center-of-mass-normalized temporal Fourier convolution is `SE(3)`-equivariant on phase-space
trajectories `[h, x, v]`: coordinates roto-translate by `(R, μ)`, velocities rotate by `R` without
translation, and invariant scalar features `h` remain unchanged. -/
theorem comTemporalConvLayer_se3Equivariant (P I : ℕ) [NeZero P] {N k : ℕ} [NeZero N]
    (σh σZ : ℝ → ℝ) (θ : TemporalKernelParams I k 2)
    (R : SO3) (μ : Vec3) (f : ZMod P → PhaseGeomGraph N k) (t : ZMod P) :
    comTemporalConvLayer P I σh σZ θ (fun τ ↦ se3PhaseGraph R μ (f τ)) t =
      se3PhaseGraph R μ (comTemporalConvLayer P I σh σZ θ f t) := by
  have hTraj :
      (fun τ ↦ (zeroCoMPhase (se3PhaseGraph R μ (f τ))).toGeomGraph) =
        rotTrajectory R (fun τ ↦ (zeroCoMPhase (f τ)).toGeomGraph) := by
    funext τ
    rw [zeroCoMPhase_se3PhaseGraph, toGeomGraph_se3PhaseGraph_zero, rotTrajectory_apply]
  have hx : (se3PhaseGraph R μ (f t)).x = fun u ↦ rotVec3 R ((f t).x u) + μ := by
    funext u; exact se3PhaseGraph_x R μ (f t) u
  rw [comTemporalConvLayer_apply, comTemporalConvLayer_apply, hx, centerOfMass_se3, hTraj,
    temporalConvLayer_rotTrajectory, ofGeomGraph_rotGeomGraph, addCoordOffset_se3PhaseGraph_zero]

/-- One EGNO block combining center-of-mass-normalized temporal Fourier convolution with any
`SE(3)`-equivariant spatial graph neural network layer `EL` is `SE(3)`-equivariant. -/
theorem egnoPhaseBlock_se3Equivariant (P I : ℕ) [NeZero P] {N k k' : ℕ} [NeZero N]
    (σh σZ : ℝ → ℝ) (θ : TemporalKernelParams I k 2)
    {EL : PhaseGeomGraph N k → PhaseGeomGraph N k'} (hEL : IsSE3EquivariantLayer EL)
    (R : SO3) (μ : Vec3) (f : ZMod P → PhaseGeomGraph N k) (t : ZMod P) :
    egnoPhaseBlock P I σh σZ θ EL (fun τ ↦ se3PhaseGraph R μ (f τ)) t =
      se3PhaseGraph R μ (egnoPhaseBlock P I σh σZ θ EL f t) := by
  rw [egnoPhaseBlock_apply, egnoPhaseBlock_apply, comTemporalConvLayer_se3Equivariant]
  exact (isSE3EquivariantLayer_iff EL).mp hEL R μ (comTemporalConvLayer P I σh σZ θ f t)

/-- Multi-block EGNO network sequentially applying a list of `(θ_l, EL_l)` temporal-spatial block
pairs with activations `(σ_h, σ_Z)` to a `ZMod P`-indexed phase-space trajectory. -/
noncomputable def egnoPhaseStack (P I : ℕ) [NeZero P] {N k : ℕ}
    (σh σZ : ℝ → ℝ)
    (blocks : List (TemporalKernelParams I k 2 × (PhaseGeomGraph N k → PhaseGeomGraph N k)))
    (f : ZMod P → PhaseGeomGraph N k) : ZMod P → PhaseGeomGraph N k :=
  blocks.foldl (fun g b ↦ egnoPhaseBlock P I σh σZ b.1 b.2 g) f

theorem egnoPhaseStack_def (P I : ℕ) [NeZero P] {N k : ℕ}
    (σh σZ : ℝ → ℝ)
    (blocks : List (TemporalKernelParams I k 2 × (PhaseGeomGraph N k → PhaseGeomGraph N k)))
    (f : ZMod P → PhaseGeomGraph N k) :
    egnoPhaseStack P I σh σZ blocks f =
      blocks.foldl (fun g b ↦ egnoPhaseBlock P I σh σZ b.1 b.2 g) f := by
  rfl

@[simp]
theorem egnoPhaseStack_nil (P I : ℕ) [NeZero P] {N k : ℕ}
    (σh σZ : ℝ → ℝ) (f : ZMod P → PhaseGeomGraph N k) :
    egnoPhaseStack P I σh σZ [] f = f := by
  rfl

@[simp]
theorem egnoPhaseStack_cons (P I : ℕ) [NeZero P] {N k : ℕ}
    (σh σZ : ℝ → ℝ)
    (b : TemporalKernelParams I k 2 × (PhaseGeomGraph N k → PhaseGeomGraph N k))
    (blocks : List (TemporalKernelParams I k 2 × (PhaseGeomGraph N k → PhaseGeomGraph N k)))
    (f : ZMod P → PhaseGeomGraph N k) :
    egnoPhaseStack P I σh σZ (b :: blocks) f =
      egnoPhaseStack P I σh σZ blocks (egnoPhaseBlock P I σh σZ b.1 b.2 f) := by
  rfl

/-- By induction over the block list, an arbitrarily deep stack of EGNO blocks whose spatial
layers satisfy `IsSE3EquivariantLayer` is `SE(3)`-equivariant. -/
theorem egnoPhaseStack_se3Equivariant (P I : ℕ) [NeZero P] {N k : ℕ} [NeZero N]
    (σh σZ : ℝ → ℝ)
    (blocks : List (TemporalKernelParams I k 2 × (PhaseGeomGraph N k → PhaseGeomGraph N k)))
    (hBlocks : ∀ b ∈ blocks, IsSE3EquivariantLayer b.2)
    (R : SO3) (μ : Vec3) (f : ZMod P → PhaseGeomGraph N k) (t : ZMod P) :
    egnoPhaseStack P I σh σZ blocks (fun τ ↦ se3PhaseGraph R μ (f τ)) t =
      se3PhaseGraph R μ (egnoPhaseStack P I σh σZ blocks f t) := by
  induction blocks generalizing f with
  | nil => simp
  | cons b bs ih =>
      have hb : IsSE3EquivariantLayer b.2 := hBlocks b List.mem_cons_self
      have hbs : ∀ b' ∈ bs, IsSE3EquivariantLayer b'.2 :=
        fun b' hmem ↦ hBlocks b' (List.mem_cons_of_mem b hmem)
      have hStep :
          egnoPhaseBlock P I σh σZ b.1 b.2 (fun τ ↦ se3PhaseGraph R μ (f τ)) =
            fun τ ↦ se3PhaseGraph R μ (egnoPhaseBlock P I σh σZ b.1 b.2 f τ) := by
        funext τ
        exact egnoPhaseBlock_se3Equivariant P I σh σZ b.1 hb R μ f τ
      rw [egnoPhaseStack_cons, egnoPhaseStack_cons, hStep]
      exact ih hbs (egnoPhaseBlock P I σh σZ b.1 b.2 f)

/-! ### Concrete Multi-Body Pairwise Message-Passing EGNN Layer -/

/-- Pairwise Euclidean distance-weighted EGNN message-passing layer on `PhaseGeomGraph N k`,
updating scalar node features from aggregated squared inter-particle distances and updating
positions and velocities via radial pairwise relative displacement forces:
`x'_u = x_u + c_v • v_u + ∑_w φ_x(‖x_u - x_w‖²) • (x_u - x_w)` and
`v'_u = c_damp • v_u + ∑_w ψ_v(‖x_u - x_w‖²) • (x_u - x_w)`. -/
noncomputable def egnnMessagePassingLayer {N k k' : ℕ}
    (φh : (Fin k → ℝ) → ℝ → Fin k' → ℝ) (φe : ℝ → ℝ)
    (cv cdamp : ℝ) (φx ψv : ℝ → ℝ)
    (G : PhaseGeomGraph N k) : PhaseGeomGraph N k' where
  h := fun u ↦ φh (G.h u) (∑ w : Fin N, φe (‖G.x u - G.x w‖ ^ 2))
  x := fun u ↦
    G.x u + cv • G.v u + ∑ w : Fin N, φx (‖G.x u - G.x w‖ ^ 2) • (G.x u - G.x w)
  v := fun u ↦
    cdamp • G.v u + ∑ w : Fin N, ψv (‖G.x u - G.x w‖ ^ 2) • (G.x u - G.x w)

theorem egnnMessagePassingLayer_def {N k k' : ℕ}
    (φh : (Fin k → ℝ) → ℝ → Fin k' → ℝ) (φe : ℝ → ℝ)
    (cv cdamp : ℝ) (φx ψv : ℝ → ℝ) (G : PhaseGeomGraph N k) :
    egnnMessagePassingLayer φh φe cv cdamp φx ψv G =
      { h := fun u ↦ φh (G.h u) (∑ w : Fin N, φe (‖G.x u - G.x w‖ ^ 2))
        x := fun u ↦
          G.x u + cv • G.v u + ∑ w : Fin N, φx (‖G.x u - G.x w‖ ^ 2) • (G.x u - G.x w)
        v := fun u ↦
          cdamp • G.v u + ∑ w : Fin N, ψv (‖G.x u - G.x w‖ ^ 2) • (G.x u - G.x w) } := by
  rfl

@[simp]
theorem egnnMessagePassingLayer_h {N k k' : ℕ}
    (φh : (Fin k → ℝ) → ℝ → Fin k' → ℝ) (φe : ℝ → ℝ)
    (cv cdamp : ℝ) (φx ψv : ℝ → ℝ) (G : PhaseGeomGraph N k) (u : Fin N) :
    (egnnMessagePassingLayer φh φe cv cdamp φx ψv G).h u =
      φh (G.h u) (∑ w : Fin N, φe (‖G.x u - G.x w‖ ^ 2)) := by
  rfl

@[simp]
theorem egnnMessagePassingLayer_x {N k k' : ℕ}
    (φh : (Fin k → ℝ) → ℝ → Fin k' → ℝ) (φe : ℝ → ℝ)
    (cv cdamp : ℝ) (φx ψv : ℝ → ℝ) (G : PhaseGeomGraph N k) (u : Fin N) :
    (egnnMessagePassingLayer φh φe cv cdamp φx ψv G).x u =
      G.x u + cv • G.v u + ∑ w : Fin N, φx (‖G.x u - G.x w‖ ^ 2) • (G.x u - G.x w) := by
  rfl

@[simp]
theorem egnnMessagePassingLayer_v {N k k' : ℕ}
    (φh : (Fin k → ℝ) → ℝ → Fin k' → ℝ) (φe : ℝ → ℝ)
    (cv cdamp : ℝ) (φx ψv : ℝ → ℝ) (G : PhaseGeomGraph N k) (u : Fin N) :
    (egnnMessagePassingLayer φh φe cv cdamp φx ψv G).v u =
      cdamp • G.v u + ∑ w : Fin N, ψv (‖G.x u - G.x w‖ ^ 2) • (G.x u - G.x w) := by
  rfl

private theorem pairwiseForce_se3 {N k : ℕ} (R : SO3) (μ : Vec3)
    (φ : ℝ → ℝ) (G : PhaseGeomGraph N k) (u : Fin N) :
    (∑ w : Fin N,
        φ (‖(se3PhaseGraph R μ G).x u - (se3PhaseGraph R μ G).x w‖ ^ 2) •
          ((se3PhaseGraph R μ G).x u - (se3PhaseGraph R μ G).x w)) =
      rotVec3 R (∑ w : Fin N, φ (‖G.x u - G.x w‖ ^ 2) • (G.x u - G.x w)) := by
  rw [rotVec3_finset_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hsub : (se3PhaseGraph R μ G).x u - (se3PhaseGraph R μ G).x w =
      rotVec3 R (G.x u - G.x w) := by
    rw [se3PhaseGraph_x, se3PhaseGraph_x, add_sub_add_right_eq_sub, ← rotVec3_sub]
  rw [hsub, norm_rotVec3, rotVec3_smul]

/-- Every pairwise distance-weighted message-passing EGNN layer satisfies `IsSE3EquivariantLayer`
for any particle count `N` and feature dimensions `k, k'`. -/
theorem egnnMessagePassingLayer_isSE3Equivariant {N k k' : ℕ}
    (φh : (Fin k → ℝ) → ℝ → Fin k' → ℝ) (φe : ℝ → ℝ)
    (cv cdamp : ℝ) (φx ψv : ℝ → ℝ) :
    IsSE3EquivariantLayer (egnnMessagePassingLayer (N := N) φh φe cv cdamp φx ψv) := by
  rw [isSE3EquivariantLayer_iff]
  intro R μ G
  refine PhaseGeomGraph.ext (by ext u j; simp [← rotVec3_sub]) ?_ ?_
  · funext u
    rw [egnnMessagePassingLayer_x, pairwiseForce_se3, se3PhaseGraph_x, se3PhaseGraph_v,
      se3PhaseGraph_x, egnnMessagePassingLayer_x, rotVec3_add, rotVec3_add, rotVec3_smul]
    abel
  · funext u
    rw [egnnMessagePassingLayer_v, pairwiseForce_se3, se3PhaseGraph_v, se3PhaseGraph_v,
      egnnMessagePassingLayer_v, rotVec3_add, rotVec3_smul]

/-- Unconditional `SE(3)`-equivariance of a multi-block EGNO stack built directly from concrete
pairwise distance-weighted EGNN layers. -/
theorem egnoPhaseStack_egnn_se3Equivariant (P I : ℕ) [NeZero P] {N k : ℕ} [NeZero N]
    (σh σZ : ℝ → ℝ) (φh : (Fin k → ℝ) → ℝ → Fin k → ℝ) (φe : ℝ → ℝ)
    (cv cdamp : ℝ) (φx ψv : ℝ → ℝ) (kernels : List (TemporalKernelParams I k 2))
    (R : SO3) (μ : Vec3) (f : ZMod P → PhaseGeomGraph N k) (t : ZMod P) :
    let blocks := kernels.map fun θ ↦ (θ, egnnMessagePassingLayer φh φe cv cdamp φx ψv)
    egnoPhaseStack P I σh σZ blocks (fun τ ↦ se3PhaseGraph R μ (f τ)) t =
      se3PhaseGraph R μ (egnoPhaseStack P I σh σZ blocks f t) := by
  refine egnoPhaseStack_se3Equivariant P I σh σZ _ (fun b hb ↦ ?_) R μ f t
  rcases List.mem_map.mp hb with ⟨θ, _, rfl⟩
  exact egnnMessagePassingLayer_isSE3Equivariant φh φe cv cdamp φx ψv

/-- Concrete multi-body (`n + 2 ≥ 2` particles) instantiation witnessing that a regularized
inverse-distance EGNN layer satisfies `IsSE3EquivariantLayer` while genuinely updating particle
positions and velocities on 3D configurations. -/
theorem exists_nontrivial_se3Equivariant_egnnLayer (n k : ℕ) :
    ∃ (EL : PhaseGeomGraph (n + 2) k → PhaseGeomGraph (n + 2) k)
      (G : PhaseGeomGraph (n + 2) k),
      IsSE3EquivariantLayer EL ∧ (EL G).x ≠ G.x ∧ (EL G).v ≠ G.v := by
  let EL : PhaseGeomGraph (n + 2) k → PhaseGeomGraph (n + 2) k :=
    egnnMessagePassingLayer (fun h _ ↦ h) (fun d ↦ d) 1 1
      (fun d ↦ (1 + d)⁻¹) (fun d ↦ -(1 + d)⁻¹)
  let e₀ : Vec3 := WithLp.toLp 2 ![1, 0, 0]
  let e₁ : Vec3 := WithLp.toLp 2 ![0, 1, 0]
  let G : PhaseGeomGraph (n + 2) k :=
    ⟨0, fun u ↦ if u = 0 then e₀ else 0, fun u ↦ if u = 0 then e₁ else 0⟩
  refine ⟨EL, G, egnnMessagePassingLayer_isSE3Equivariant _ _ _ _ _ _, ?_, ?_⟩
  · intro hx
    have h1 := congr_arg (fun v : Vec3 ↦ v.ofLp 1) (congr_fun hx 0)
    simp only [EL, G, egnnMessagePassingLayer_x, ↓reduceIte, one_smul] at h1
    have h1' : (e₀ + e₁).ofLp 1 +
        (∑ w : Fin (n + 2), (1 + ‖e₀ - if w = 0 then e₀ else 0‖ ^ 2)⁻¹ •
          (e₀ - if w = 0 then e₀ else 0)).ofLp 1 = e₀.ofLp 1 := h1
    rw [ofLp_finset_sum_vec3, Finset.sum_eq_zero fun w _ ↦ by
      by_cases hw : w = 0 <;> simp [hw, e₀], add_zero] at h1'
    simp [e₀, e₁] at h1'
  · intro hv
    have h0 := congr_arg (fun v : Vec3 ↦ v.ofLp 0) (congr_fun hv 0)
    simp only [EL, G, egnnMessagePassingLayer_v, ↓reduceIte, one_smul] at h0
    have h0' : e₁.ofLp 0 +
        (∑ w : Fin (n + 2), (-(1 + ‖e₀ - if w = 0 then e₀ else 0‖ ^ 2)⁻¹) •
          (e₀ - if w = 0 then e₀ else 0)).ofLp 0 = e₁.ofLp 0 := h0
    rw [ofLp_finset_sum_vec3] at h0'
    let term : Fin (n + 2) → ℝ := fun w ↦
      (-(1 + ‖e₀ - if w = 0 then e₀ else 0‖ ^ 2)⁻¹ •
        (e₀ - if w = 0 then e₀ else 0)).ofLp 0
    have h10 : (1 : Fin (n + 2)) ≠ 0 := fun h ↦ by simpa using congr_arg Fin.val h
    have ht1 : term 1 < 0 := by
      have hp : 0 < (1 + ‖e₀‖ ^ 2)⁻¹ := by positivity
      simpa [term, h10, e₀] using hp
    have hnonpos : ∑ w ∈ Finset.univ.erase (1 : Fin (n + 2)), term w ≤ 0 := by
      refine Finset.sum_nonpos fun w _ ↦ ?_
      by_cases hw : w = 0
      · simp [term, hw]
      · have hp : 0 ≤ (1 + ‖e₀‖ ^ 2)⁻¹ := by positivity
        simpa [term, hw, e₀] using hp
    have hsplit : ∑ w : Fin (n + 2), term w =
        term 1 + ∑ w ∈ Finset.univ.erase (1 : Fin (n + 2)), term w :=
      (Finset.add_sum_erase Finset.univ term (Finset.mem_univ 1)).symm
    change e₁.ofLp 0 + ∑ w : Fin (n + 2), term w = e₁.ofLp 0 at h0'
    linarith

/-! ### `SE(3)`-Invariance of Trajectory Evaluation Metrics -/

/-- Final Mean Squared Error (`F-MSE`) is invariant under simultaneous `SE(3)` roto-translations
`(R, μ)` applied to predicted and ground-truth particle coordinates. -/
@[simp]
theorem finalMSE_se3_invariant {N : ℕ} (R : SO3) (μ : Vec3)
    (xPred xTrue : Fin N → Vec3) :
    finalMSE (fun u ↦ rotVec3 R (xPred u) + μ) (fun u ↦ rotVec3 R (xTrue u) + μ) =
      finalMSE xPred xTrue := by
  rw [finalMSE_def, finalMSE_def]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [add_sub_add_right_eq_sub, ← rotVec3_sub, norm_rotVec3]

/-- Average Mean Squared Error (`A-MSE`) across a `P`-step trajectory is invariant under
simultaneous `SE(3)` roto-translations `(R, μ)` of predicted and ground-truth trajectories. -/
@[simp]
theorem averageMSE_se3_invariant {P N : ℕ} (R : SO3) (μ : Vec3)
    (xPred xTrue : Fin P → Fin N → Vec3) :
    averageMSE (fun p u ↦ rotVec3 R (xPred p u) + μ)
        (fun p u ↦ rotVec3 R (xTrue p u) + μ) =
      averageMSE xPred xTrue := by
  rw [averageMSE_def, averageMSE_def]
  simp [finalMSE_se3_invariant]

end Papers.arxiv_2401_11037
