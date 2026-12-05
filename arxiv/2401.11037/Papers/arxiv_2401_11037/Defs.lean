module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minkai Xu, Jiaqi Han, Aaron Lou, Jean
   Kossaifi, Arvind Ramanathan, Kamyar Azizzadenesheli, Jure Leskovec, Stefano Ermon, Anima
   Anandkumar, "Equivariant Graph Neural Operator for Modeling 3D Dynamics", arXiv:2401.11037
   (v1), https://arxiv.org/abs/2401.11037v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Definitions for Equivariant Graph Neural Operators

This module formalizes the geometric graph state spaces, three-dimensional orthogonal and rigid-body
actions, truncated discrete Fourier and inverse discrete Fourier transforms over temporal windows,
block-diagonal Fourier integral kernels, orientation-preserving gated nonlinearities, center-of-mass
translation normalization, stacked equivariant graph neural operator (EGNO) blocks, sinusoidal time
embeddings, and trajectory evaluation metrics from `arXiv:2401.11037v1` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2401_11037.Vec3`, `Papers.arxiv_2401_11037.Vec3C`,
  `Papers.arxiv_2401_11037.SO3`: canonical 3D real and complex Euclidean vector spaces and
  `Matrix.specialOrthogonalGroup (Fin 3) ℝ`.
- `Papers.arxiv_2401_11037.GeomGraph`, `Papers.arxiv_2401_11037.FreqGeomGraph`:
  time-domain and truncated frequency-domain geometric graph states combining scalar node features
  and `m` directional 3D channels across `N` nodes.
- `Papers.arxiv_2401_11037.rotVec3`, `Papers.arxiv_2401_11037.rotVec3C`,
  `Papers.arxiv_2401_11037.rotGeomGraph`, `Papers.arxiv_2401_11037.rotTrajectory`,
  `Papers.arxiv_2401_11037.rotFreqGeomGraph`: left `SO(3)` actions on real/complex 3D vectors,
  geometric graphs, discrete trajectories, and truncated frequency tensors.
- `Papers.arxiv_2401_11037.PhaseGeomGraph`, `Papers.arxiv_2401_11037.se3PhaseGraph`:
  position-velocity geometric graph specialization (`m = 2`) and the `SE(3)` action rotating both
  coordinates and velocities while translating only coordinates.
- `Papers.arxiv_2401_11037.truncDFT`, `Papers.arxiv_2401_11037.truncInvDFT`,
  `Papers.arxiv_2401_11037.IsBandLimitedDFT`, `Papers.arxiv_2401_11037.geomDFT`,
  `Papers.arxiv_2401_11037.geomInvDFT`: truncated discrete Fourier and inverse discrete Fourier
  transforms on `ZMod P` with frequency cutoff `I`.
- `Papers.arxiv_2401_11037.TemporalKernelParams`, `Papers.arxiv_2401_11037.mulFreqH`,
  `Papers.arxiv_2401_11037.mulFreqZ`, `Papers.arxiv_2401_11037.temporalKernel`,
  `Papers.arxiv_2401_11037.gatedVecAct`, `Papers.arxiv_2401_11037.temporalActivation`,
  `Papers.arxiv_2401_11037.temporalConvLayer`: Fourier-space equivariant temporal convolution
  layer `T_θ f = f + σ(K_θ f)`.
- `Papers.arxiv_2401_11037.centerOfMass`, `Papers.arxiv_2401_11037.comTemporalConvLayer`,
  `Papers.arxiv_2401_11037.IsSE3EquivariantLayer`, `Papers.arxiv_2401_11037.egnoPhaseBlock`,
  `Papers.arxiv_2401_11037.sinusoidalTimeEmb`, `Papers.arxiv_2401_11037.uniformGridStep`,
  `Papers.arxiv_2401_11037.tailGridStep`, `Papers.arxiv_2401_11037.finalMSE`,
  `Papers.arxiv_2401_11037.averageMSE`: generalized architecture, time discretization, and
  trajectory evaluation metrics.

## Source correspondence

From `icml2024.tex` (`arXiv:2401.11037v1`):

- `\label{subsec:prelim-notation}` (lines 202--216): `GeomGraph`, `PhaseGeomGraph`, `rotVec3`,
  `rotGeomGraph`, `se3PhaseGraph`.
- `\label{subsec:method-timeconv}`, `\label{eq:method-nonlinear}` (lines 268--326):
  `truncDFT`, `truncInvDFT`, `geomDFT`, `geomInvDFT`, `TemporalKernelParams`, `mulFreqH`,
  `mulFreqZ`, `temporalKernel`, `gatedVecAct`, `temporalActivation`, `temporalConvLayer`.
- `\label{subsec:method-arch}` (lines 327--338): `IsSE3EquivariantLayer`, `centerOfMass`,
  `comTemporalConvLayer`, `egnoPhaseBlock`.
- `\label{subsec:exp-nbody}` (lines 520, 583) and Appendix B.2 (lines 927--934):
  `finalMSE`, `averageMSE`, `uniformGridStep`, `tailGridStep`, `sinusoidalTimeEmb`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_11037

open Matrix BigOperators

/-! ### Three-Dimensional Euclidean Space and Orthogonal Rotations -/

/-- Canonical three-dimensional real Euclidean vector space `ℝ³`. -/
abbrev Vec3 := EuclideanSpace ℝ (Fin 3)

/-- Canonical three-dimensional complex Euclidean vector space `ℂ³` for Fourier modes of
directional features. -/
abbrev Vec3C := EuclideanSpace ℂ (Fin 3)

/-- Three-dimensional special orthogonal group `SO(3)`. -/
abbrev SO3 := Matrix.specialOrthogonalGroup (Fin 3) ℝ

/-- Left linear action of a `3 × 3` real matrix `R` on a real 3D Euclidean vector `x ∈ ℝ³`. -/
noncomputable def matActVec3 (R : Matrix (Fin 3) (Fin 3) ℝ) (x : Vec3) : Vec3 :=
  WithLp.toLp 2 (R.mulVec x.ofLp)

theorem matActVec3_def (R : Matrix (Fin 3) (Fin 3) ℝ) (x : Vec3) :
    matActVec3 R x = WithLp.toLp 2 (R.mulVec x.ofLp) := by
  rfl

@[simp]
theorem matActVec3_apply (R : Matrix (Fin 3) (Fin 3) ℝ) (x : Vec3) (a : Fin 3) :
    (matActVec3 R x).ofLp a = ∑ b : Fin 3, R a b * x.ofLp b := by
  rfl

/-- Left action of `R ∈ SO(3)` on a real 3D Euclidean vector `x ∈ ℝ³`. -/
noncomputable def rotVec3 (R : SO3) (x : Vec3) : Vec3 :=
  matActVec3 R.1 x

theorem rotVec3_def (R : SO3) (x : Vec3) :
    rotVec3 R x = matActVec3 R.1 x := by
  rfl

@[simp]
theorem rotVec3_apply (R : SO3) (x : Vec3) (a : Fin 3) :
    (rotVec3 R x).ofLp a = ∑ b : Fin 3, R.1 a b * x.ofLp b := by
  rfl

@[simp]
theorem rotVec3_zero (R : SO3) : rotVec3 R 0 = 0 := by
  ext a
  simp

@[simp]
theorem rotVec3_add (R : SO3) (x y : Vec3) :
    rotVec3 R (x + y) = rotVec3 R x + rotVec3 R y := by
  ext a
  simp [mul_add, Finset.sum_add_distrib]

@[simp]
theorem rotVec3_sub (R : SO3) (x y : Vec3) :
    rotVec3 R (x - y) = rotVec3 R x - rotVec3 R y := by
  ext a
  simp [mul_sub, Finset.sum_sub_distrib]

@[simp]
theorem rotVec3_smul (R : SO3) (c : ℝ) (x : Vec3) :
    rotVec3 R (c • x) = c • rotVec3 R x := by
  ext a
  simp [Finset.mul_sum, mul_left_comm]

@[simp]
theorem rotVec3_one (x : Vec3) : rotVec3 1 x = x := by
  ext a
  change (1 *ᵥ x.ofLp) a = x.ofLp a
  simp

@[simp]
theorem rotVec3_mul (R₁ R₂ : SO3) (x : Vec3) :
    rotVec3 (R₁ * R₂) x = rotVec3 R₁ (rotVec3 R₂ x) := by
  ext a
  change ((R₁.1 * R₂.1) *ᵥ x.ofLp) a = (R₁.1 *ᵥ (R₂.1 *ᵥ x.ofLp)) a
  rw [Matrix.mulVec_mulVec]

/-- Norm preservation of `rotVec3 R` for `R ∈ SO(3)`: `‖R x‖ = ‖x‖`. -/
@[simp]
theorem norm_rotVec3 (R : SO3) (x : Vec3) : ‖rotVec3 R x‖ = ‖x‖ := by
  have hmem := (Matrix.mem_specialOrthogonalGroup_iff.mp R.2).1
  have horth : R.1ᵀ * R.1 = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hmem
  have hsq : ‖rotVec3 R x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    have hdot : dotProduct (R.1 *ᵥ x.ofLp) (R.1 *ᵥ x.ofLp) = dotProduct x.ofLp x.ofLp := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, horth, Matrix.vecMul_one]
    simpa [dotProduct, pow_two, rotVec3, matActVec3] using hdot
  nlinarith [norm_nonneg (rotVec3 R x), norm_nonneg x]

/-- Complexified left action of `R ∈ SO(3)` on a complex 3D vector `z ∈ ℂ³`. -/
noncomputable def rotVec3C (R : SO3) (z : Vec3C) : Vec3C :=
  WithLp.toLp 2 (fun a ↦ ∑ b : Fin 3, (R.1 a b : ℂ) * z.ofLp b)

theorem rotVec3C_def (R : SO3) (z : Vec3C) :
    rotVec3C R z = WithLp.toLp 2 (fun a ↦ ∑ b : Fin 3, (R.1 a b : ℂ) * z.ofLp b) := by
  rfl

@[simp]
theorem rotVec3C_apply (R : SO3) (z : Vec3C) (a : Fin 3) :
    (rotVec3C R z).ofLp a = ∑ b : Fin 3, (R.1 a b : ℂ) * z.ofLp b := by
  rfl

@[simp]
theorem rotVec3C_zero (R : SO3) : rotVec3C R 0 = 0 := by
  ext a
  simp

@[simp]
theorem rotVec3C_add (R : SO3) (z w : Vec3C) :
    rotVec3C R (z + w) = rotVec3C R z + rotVec3C R w := by
  ext a
  simp [mul_add, Finset.sum_add_distrib]

@[simp]
theorem rotVec3C_smul (R : SO3) (c : ℂ) (z : Vec3C) :
    rotVec3C R (c • z) = c • rotVec3C R z := by
  ext a
  simp [Finset.mul_sum, mul_left_comm]

/-- Complex embedding `ℝ³ → ℂ³` sending each real coordinate `x_a` to `(x_a : ℂ)`. -/
noncomputable def ofRealVec3 (x : Vec3) : Vec3C :=
  WithLp.toLp 2 (fun a ↦ (x.ofLp a : ℂ))

theorem ofRealVec3_def (x : Vec3) :
    ofRealVec3 x = WithLp.toLp 2 (fun a ↦ (x.ofLp a : ℂ)) := by
  rfl

@[simp]
theorem ofRealVec3_apply (x : Vec3) (a : Fin 3) :
    (ofRealVec3 x).ofLp a = (x.ofLp a : ℂ) := by
  rfl

/-- Real-part projection `ℂ³ → ℝ³` sending each complex coordinate `z_a` to `z_a.re`. -/
noncomputable def reVec3 (z : Vec3C) : Vec3 :=
  WithLp.toLp 2 (fun a ↦ (z.ofLp a).re)

theorem reVec3_def (z : Vec3C) :
    reVec3 z = WithLp.toLp 2 (fun a ↦ (z.ofLp a).re) := by
  rfl

@[simp]
theorem reVec3_apply (z : Vec3C) (a : Fin 3) :
    (reVec3 z).ofLp a = (z.ofLp a).re := by
  rfl

@[simp]
theorem reVec3_ofRealVec3 (x : Vec3) : reVec3 (ofRealVec3 x) = x := by
  ext a
  simp

@[simp]
theorem ofRealVec3_rotVec3 (R : SO3) (x : Vec3) :
    ofRealVec3 (rotVec3 R x) = rotVec3C R (ofRealVec3 x) := by
  ext a
  simp

@[simp]
theorem reVec3_rotVec3C (R : SO3) (z : Vec3C) :
    reVec3 (rotVec3C R z) = rotVec3 R (reVec3 z) := by
  ext a
  simp [Complex.re_sum]

/-! ### Geometric Graph States and Group Actions -/

/-- A 3D geometric graph state `[h, Z]` with `N` nodes, `k` invariant scalar node features
`h ∈ ℝ^{N × k}`, and `m` directional 3D channels `Z ∈ ℝ^{N × m × 3}`. -/
@[ext]
structure GeomGraph (N k m : ℕ) where
  /-- Scalar (rotation- and translation-invariant) node features `h ∈ ℝ^{N × k}`. -/
  h : Fin N → Fin k → ℝ
  /-- Directional 3D node features `Z ∈ ℝ^{N × m × 3}`. -/
  Z : Fin N → Fin m → Vec3

namespace GeomGraph

/-- Zero geometric graph state. -/
noncomputable instance instZero {N k m : ℕ} : Zero (GeomGraph N k m) :=
  ⟨⟨0, 0⟩⟩

/-- Componentwise addition of geometric graph states. -/
noncomputable instance instAdd {N k m : ℕ} : Add (GeomGraph N k m) :=
  ⟨fun G₁ G₂ ↦ ⟨G₁.h + G₂.h, G₁.Z + G₂.Z⟩⟩

@[simp]
theorem zero_h {N k m : ℕ} : (0 : GeomGraph N k m).h = 0 := by
  rfl

@[simp]
theorem zero_Z {N k m : ℕ} : (0 : GeomGraph N k m).Z = 0 := by
  rfl

@[simp]
theorem add_h {N k m : ℕ} (G₁ G₂ : GeomGraph N k m) : (G₁ + G₂).h = G₁.h + G₂.h := by
  rfl

@[simp]
theorem add_Z {N k m : ℕ} (G₁ G₂ : GeomGraph N k m) : (G₁ + G₂).Z = G₁.Z + G₂.Z := by
  rfl

end GeomGraph

/-- Action of `R ∈ SO(3)` on a geometric graph state `[h, Z] ↦ [h, R · Z]`, leaving `h` invariant
and rotating each directional 3D vector in `Z`. -/
noncomputable def rotGeomGraph {N k m : ℕ} (R : SO3) (G : GeomGraph N k m) : GeomGraph N k m where
  h := G.h
  Z := fun u s ↦ rotVec3 R (G.Z u s)

theorem rotGeomGraph_def {N k m : ℕ} (R : SO3) (G : GeomGraph N k m) :
    rotGeomGraph R G = ⟨G.h, fun u s ↦ rotVec3 R (G.Z u s)⟩ := by
  rfl

@[simp]
theorem rotGeomGraph_h {N k m : ℕ} (R : SO3) (G : GeomGraph N k m) :
    (rotGeomGraph R G).h = G.h := by
  rfl

@[simp]
theorem rotGeomGraph_Z {N k m : ℕ} (R : SO3) (G : GeomGraph N k m) (u : Fin N) (s : Fin m) :
    (rotGeomGraph R G).Z u s = rotVec3 R (G.Z u s) := by
  rfl

@[simp]
theorem rotGeomGraph_add {N k m : ℕ} (R : SO3) (G₁ G₂ : GeomGraph N k m) :
    rotGeomGraph R (G₁ + G₂) = rotGeomGraph R G₁ + rotGeomGraph R G₂ := by
  ext u j
  · rfl
  · simp [Pi.add_apply]

/-- Pointwise `SO(3)` action `(R · f)(t) = [f_h(t), R · f_Z(t)]` on a geometric graph trajectory
`f : D → GeomGraph N k m`. -/
noncomputable def rotTrajectory {D : Type*} {N k m : ℕ} (R : SO3)
    (f : D → GeomGraph N k m) : D → GeomGraph N k m :=
  fun t ↦ rotGeomGraph R (f t)

theorem rotTrajectory_def {D : Type*} {N k m : ℕ} (R : SO3) (f : D → GeomGraph N k m) :
    rotTrajectory R f = fun t ↦ rotGeomGraph R (f t) := by
  rfl

@[simp]
theorem rotTrajectory_apply {D : Type*} {N k m : ℕ} (R : SO3) (f : D → GeomGraph N k m) (t : D) :
    rotTrajectory R f t = rotGeomGraph R (f t) := by
  rfl

/-- Position-velocity specialization `[h, [x, v]]` (`m = 2`) of a 3D geometric graph state. -/
@[ext]
structure PhaseGeomGraph (N k : ℕ) where
  /-- Invariant node features `h ∈ ℝ^{N × k}`. -/
  h : Fin N → Fin k → ℝ
  /-- Node spatial coordinates `x ∈ ℝ^{N × 3}`. -/
  x : Fin N → Vec3
  /-- Node velocities `v ∈ ℝ^{N × 3}`. -/
  v : Fin N → Vec3

/-- Canonical embedding of `PhaseGeomGraph N k` into `GeomGraph N k 2` via `Z = [x, v]`. -/
noncomputable def PhaseGeomGraph.toGeomGraph {N k : ℕ} (G : PhaseGeomGraph N k) :
    GeomGraph N k 2 where
  h := G.h
  Z := fun u s ↦ if s = 0 then G.x u else G.v u

@[simp]
theorem PhaseGeomGraph.toGeomGraph_h {N k : ℕ} (G : PhaseGeomGraph N k) :
    G.toGeomGraph.h = G.h := by
  rfl

@[simp]
theorem PhaseGeomGraph.toGeomGraph_Z_zero {N k : ℕ} (G : PhaseGeomGraph N k) (u : Fin N) :
    G.toGeomGraph.Z u 0 = G.x u := by
  rfl

@[simp]
theorem PhaseGeomGraph.toGeomGraph_Z_one {N k : ℕ} (G : PhaseGeomGraph N k) (u : Fin N) :
    G.toGeomGraph.Z u 1 = G.v u := by
  rfl

/-- Action of `(R, μ) ∈ SE(3)` on a phase-space geometric graph `[h, x, v]`: coordinates transform
as `R x_u + μ`, velocities rotate as `R v_u` without translation, and `h` is invariant. -/
noncomputable def se3PhaseGraph {N k : ℕ} (R : SO3) (μ : Vec3)
    (G : PhaseGeomGraph N k) : PhaseGeomGraph N k where
  h := G.h
  x := fun u ↦ rotVec3 R (G.x u) + μ
  v := fun u ↦ rotVec3 R (G.v u)

theorem se3PhaseGraph_def {N k : ℕ} (R : SO3) (μ : Vec3) (G : PhaseGeomGraph N k) :
    se3PhaseGraph R μ G = ⟨G.h, fun u ↦ rotVec3 R (G.x u) + μ, fun u ↦ rotVec3 R (G.v u)⟩ := by
  rfl

@[simp]
theorem se3PhaseGraph_h {N k : ℕ} (R : SO3) (μ : Vec3) (G : PhaseGeomGraph N k) :
    (se3PhaseGraph R μ G).h = G.h := by
  rfl

@[simp]
theorem se3PhaseGraph_x {N k : ℕ} (R : SO3) (μ : Vec3) (G : PhaseGeomGraph N k) (u : Fin N) :
    (se3PhaseGraph R μ G).x u = rotVec3 R (G.x u) + μ := by
  rfl

@[simp]
theorem se3PhaseGraph_v {N k : ℕ} (R : SO3) (μ : Vec3) (G : PhaseGeomGraph N k) (u : Fin N) :
    (se3PhaseGraph R μ G).v u = rotVec3 R (G.v u) := by
  rfl

/-! ### Truncated Discrete Fourier Transform on Trajectories -/

/-- Frequency-domain geometric graph spectrum on `I` retained Fourier modes, with complex scalar
features `H ∈ ℂ^{N × I × k}` and complex 3D directional modes `Z ∈ ℂ^{N × I × m × 3}`. -/
@[ext]
structure FreqGeomGraph (N I k m : ℕ) where
  /-- Truncated Fourier coefficients of invariant node features `H ∈ ℂ^{N × I × k}`. -/
  H : Fin N → Fin I → Fin k → ℂ
  /-- Truncated Fourier coefficients of directional 3D features `Z ∈ ℂ^{N × I × m × 3}`. -/
  Z : Fin N → Fin I → Fin m → Vec3C

/-- Left `SO(3)` action `R · [H, Z] = [H, R · Z]` on a frequency-domain geometric graph tensor. -/
noncomputable def rotFreqGeomGraph {N I k m : ℕ} (R : SO3)
    (F : FreqGeomGraph N I k m) : FreqGeomGraph N I k m where
  H := F.H
  Z := fun u i s ↦ rotVec3C R (F.Z u i s)

theorem rotFreqGeomGraph_def {N I k m : ℕ} (R : SO3) (F : FreqGeomGraph N I k m) :
    rotFreqGeomGraph R F = ⟨F.H, fun u i s ↦ rotVec3C R (F.Z u i s)⟩ := by
  rfl

@[simp]
theorem rotFreqGeomGraph_H {N I k m : ℕ} (R : SO3) (F : FreqGeomGraph N I k m) :
    (rotFreqGeomGraph R F).H = F.H := by
  rfl

@[simp]
theorem rotFreqGeomGraph_Z {N I k m : ℕ} (R : SO3) (F : FreqGeomGraph N I k m)
    (u : Fin N) (i : Fin I) (s : Fin m) :
    (rotFreqGeomGraph R F).Z u i s = rotVec3C R (F.Z u i s) := by
  rfl

/-- Truncated discrete Fourier transform mapping a `ZMod P`-indexed signal in any complex module `E`
to its first `I` Fourier modes `i ↦ (ZMod.dft Φ)(i.val)`. -/
noncomputable def truncDFT (P I : ℕ) [NeZero P] {E : Type*} [AddCommGroup E] [Module ℂ E]
    (Φ : ZMod P → E) : Fin I → E :=
  fun i ↦ ZMod.dft Φ (i.val : ZMod P)

theorem truncDFT_def (P I : ℕ) [NeZero P] {E : Type*} [AddCommGroup E] [Module ℂ E]
    (Φ : ZMod P → E) :
    truncDFT P I Φ = fun i ↦ ZMod.dft Φ (i.val : ZMod P) := by
  rfl

@[simp]
theorem truncDFT_apply (P I : ℕ) [NeZero P] {E : Type*} [AddCommGroup E] [Module ℂ E]
    (Φ : ZMod P → E) (i : Fin I) :
    truncDFT P I Φ i = ∑ t : ZMod P, ZMod.stdAddChar (-(t * (i.val : ZMod P))) • Φ t := by
  simp [truncDFT, ZMod.dft_apply]

/-- Zero-padding extension of `I` retained Fourier modes `Ψ : Fin I → E` to `ZMod P → E` (when
`0 < P` and `I ≤ P`, each `k : ZMod P` with `k.val < I` receives `Ψ ⟨k.val, _⟩` and higher modes
are `0`). -/
noncomputable def zeroPadModes (P I : ℕ) {E : Type*} [Zero E]
    (Ψ : Fin I → E) : ZMod P → E :=
  fun k ↦ if hk : ZMod.val k < I then Ψ ⟨ZMod.val k, hk⟩ else 0

theorem zeroPadModes_def (P I : ℕ) {E : Type*} [Zero E] (Ψ : Fin I → E) :
    zeroPadModes P I Ψ = fun k ↦ if hk : ZMod.val k < I then Ψ ⟨ZMod.val k, hk⟩ else 0 := by
  rfl

@[simp]
theorem zeroPadModes_of_lt {P I : ℕ} {E : Type*} [Zero E] (Ψ : Fin I → E)
    {k : ZMod P} (hk : ZMod.val k < I) :
    zeroPadModes P I Ψ k = Ψ ⟨ZMod.val k, hk⟩ := by
  simp [zeroPadModes, hk]

@[simp]
theorem zeroPadModes_of_ge {P I : ℕ} {E : Type*} [Zero E] (Ψ : Fin I → E)
    {k : ZMod P} (hk : I ≤ ZMod.val k) :
    zeroPadModes P I Ψ k = 0 := by
  have hnot : ¬ ZMod.val k < I := not_lt_of_ge hk
  simp [zeroPadModes, hnot]

/-- Truncated inverse discrete Fourier transform mapping `I` Fourier modes `Ψ : Fin I → E` back to
a `ZMod P`-indexed signal via zero-padding and `ZMod.dft.symm`. -/
noncomputable def truncInvDFT (P I : ℕ) [NeZero P] {E : Type*} [AddCommGroup E] [Module ℂ E]
    (Ψ : Fin I → E) : ZMod P → E :=
  ZMod.dft.symm (zeroPadModes P I Ψ)

theorem truncInvDFT_def (P I : ℕ) [NeZero P] {E : Type*} [AddCommGroup E] [Module ℂ E]
    (Ψ : Fin I → E) :
    truncInvDFT P I Ψ = ZMod.dft.symm (zeroPadModes P I Ψ) := by
  rfl

@[simp]
theorem truncInvDFT_apply (P I : ℕ) [NeZero P] {E : Type*} [AddCommGroup E] [Module ℂ E]
    (Ψ : Fin I → E) (t : ZMod P) :
    truncInvDFT P I Ψ t =
      (P : ℂ)⁻¹ • ∑ k : ZMod P, ZMod.stdAddChar (k * t) • zeroPadModes P I Ψ k := by
  simpa [truncInvDFT] using ZMod.invDFT_apply (zeroPadModes P I Ψ) t

/-- Predicate characterizing `ZMod P`-indexed signals whose discrete Fourier coefficients vanish
for all frequency indices `k` with `I ≤ k.val`. -/
def IsBandLimitedDFT (P I : ℕ) [NeZero P] {E : Type*} [AddCommGroup E] [Module ℂ E]
    (Φ : ZMod P → E) : Prop :=
  ∀ k : ZMod P, I ≤ ZMod.val k → ZMod.dft Φ k = 0

theorem isBandLimitedDFT_def (P I : ℕ) [NeZero P] {E : Type*} [AddCommGroup E] [Module ℂ E]
    (Φ : ZMod P → E) :
    IsBandLimitedDFT P I Φ ↔ ∀ k : ZMod P, I ≤ ZMod.val k → ZMod.dft Φ k = 0 := by
  rfl

@[simp]
theorem isBandLimitedDFT_iff (P I : ℕ) [NeZero P] {E : Type*} [AddCommGroup E] [Module ℂ E]
    (Φ : ZMod P → E) :
    IsBandLimitedDFT P I Φ ↔ ∀ k : ZMod P, I ≤ ZMod.val k → ZMod.dft Φ k = 0 := by
  rfl

/-- Right-inverse identity `truncDFT P I (truncInvDFT P I Ψ) = Ψ` when `I ≤ P`. -/
@[simp]
theorem truncDFT_truncInvDFT {P I : ℕ} [NeZero P] (hIP : I ≤ P)
    {E : Type*} [AddCommGroup E] [Module ℂ E] (Ψ : Fin I → E) :
    truncDFT P I (truncInvDFT P I Ψ) = Ψ := by
  ext i
  have hiP : i.val < P := lt_of_lt_of_le i.isLt hIP
  have hval : ZMod.val (i.val : ZMod P) = i.val := ZMod.val_natCast_of_lt hiP
  simp [truncDFT, truncInvDFT, zeroPadModes, hval, i.isLt]

/-- Image of `truncInvDFT P I` has vanishing Fourier coefficients above `I`. -/
theorem isBandLimitedDFT_truncInvDFT (P I : ℕ) [NeZero P]
    {E : Type*} [AddCommGroup E] [Module ℂ E] (Ψ : Fin I → E) :
    IsBandLimitedDFT P I (truncInvDFT P I Ψ) := by
  intro k hk
  simp [truncInvDFT, hk]

/-- Left-inverse identity `truncInvDFT P I (truncDFT P I Φ) = Φ` on the frequency-truncated
subspace `IsBandLimitedDFT P I Φ`. -/
theorem truncInvDFT_truncDFT_of_isBandLimitedDFT {P I : ℕ} [NeZero P]
    {E : Type*} [AddCommGroup E] [Module ℂ E] {Φ : ZMod P → E}
    (hΦ : IsBandLimitedDFT P I Φ) :
    truncInvDFT P I (truncDFT P I Φ) = Φ := by
  have hpad : zeroPadModes P I (truncDFT P I Φ) = ZMod.dft Φ := by
    ext k
    by_cases hk : ZMod.val k < I
    · simp [zeroPadModes, hk, truncDFT]
    · rw [zeroPadModes_of_ge _ (le_of_not_gt hk), hΦ k (le_of_not_gt hk)]
  simp [truncInvDFT, hpad]

/-- Dimension-wise truncated forward discrete Fourier transform `𝓕` on a real geometric graph
trajectory `f : ZMod P → GeomGraph N k m`. -/
noncomputable def geomDFT (P I : ℕ) [NeZero P] {N k m : ℕ}
    (f : ZMod P → GeomGraph N k m) : FreqGeomGraph N I k m where
  H := fun u i j ↦ truncDFT P I (fun t ↦ ((f t).h u j : ℂ)) i
  Z := fun u i s ↦ truncDFT P I (fun t ↦ ofRealVec3 ((f t).Z u s)) i

theorem geomDFT_def (P I : ℕ) [NeZero P] {N k m : ℕ} (f : ZMod P → GeomGraph N k m) :
    geomDFT P I f =
      ⟨fun u i j ↦ truncDFT P I (fun t ↦ ((f t).h u j : ℂ)) i,
       fun u i s ↦ truncDFT P I (fun t ↦ ofRealVec3 ((f t).Z u s)) i⟩ := by
  rfl

@[simp]
theorem geomDFT_H (P I : ℕ) [NeZero P] {N k m : ℕ} (f : ZMod P → GeomGraph N k m)
    (u : Fin N) (i : Fin I) (j : Fin k) :
    (geomDFT P I f).H u i j = truncDFT P I (fun t ↦ ((f t).h u j : ℂ)) i := by
  rfl

@[simp]
theorem geomDFT_Z (P I : ℕ) [NeZero P] {N k m : ℕ} (f : ZMod P → GeomGraph N k m)
    (u : Fin N) (i : Fin I) (s : Fin m) :
    (geomDFT P I f).Z u i s = truncDFT P I (fun t ↦ ofRealVec3 ((f t).Z u s)) i := by
  rfl

/-- Dimension-wise complex inverse discrete Fourier transform `𝓕⁻¹` on `FreqGeomGraph N I k m`,
taking the real part to return a real geometric graph trajectory `ZMod P → GeomGraph N k m`. -/
noncomputable def geomInvDFT (P I : ℕ) [NeZero P] {N k m : ℕ}
    (F : FreqGeomGraph N I k m) : ZMod P → GeomGraph N k m :=
  fun t ↦
    { h := fun u j ↦ (truncInvDFT P I (fun i ↦ F.H u i j) t).re
      Z := fun u s ↦ reVec3 (truncInvDFT P I (fun i ↦ F.Z u i s) t) }

theorem geomInvDFT_def (P I : ℕ) [NeZero P] {N k m : ℕ} (F : FreqGeomGraph N I k m) :
    geomInvDFT P I F = fun t ↦
      { h := fun u j ↦ (truncInvDFT P I (fun i ↦ F.H u i j) t).re
        Z := fun u s ↦ reVec3 (truncInvDFT P I (fun i ↦ F.Z u i s) t) } := by
  rfl

@[simp]
theorem geomInvDFT_h (P I : ℕ) [NeZero P] {N k m : ℕ} (F : FreqGeomGraph N I k m)
    (t : ZMod P) (u : Fin N) (j : Fin k) :
    (geomInvDFT P I F t).h u j = (truncInvDFT P I (fun i ↦ F.H u i j) t).re := by
  rfl

@[simp]
theorem geomInvDFT_Z (P I : ℕ) [NeZero P] {N k m : ℕ} (F : FreqGeomGraph N I k m)
    (t : ZMod P) (u : Fin N) (s : Fin m) :
    (geomInvDFT P I F t).Z u s = reVec3 (truncInvDFT P I (fun i ↦ F.Z u i s) t) := by
  rfl

/-! ### Block-Diagonal Fourier Kernel, Gated Nonlinearity, and Temporal Convolution Layer -/

/-- Complex Fourier kernel weights `(M^h_θ, M^Z_θ)` with `M^h_θ ∈ ℂ^{I × k × k}` and
`M^Z_θ ∈ ℂ^{I × m × m}` for an equivariant temporal convolution layer. -/
@[ext]
structure TemporalKernelParams (I k m : ℕ) where
  /-- Scalar-channel spectral weight tensor `M^h_θ ∈ ℂ^{I × k × k}`. -/
  Mh : Fin I → Fin k → Fin k → ℂ
  /-- Directional-channel spectral weight tensor `M^Z_θ ∈ ℂ^{I × m × m}`. -/
  MZ : Fin I → Fin m → Fin m → ℂ

/-- Scalar-channel spectral product
`[M^h_θ · (𝓕 f_h)]_{i,j} = ∑_{l=1}^k (M^h_θ)_{i,j,l} (𝓕 f_h)_{i,l}`. -/
noncomputable def mulFreqH {I k : ℕ} (Mh : Fin I → Fin k → Fin k → ℂ)
    (Fh : Fin I → Fin k → ℂ) : Fin I → Fin k → ℂ :=
  fun i j ↦ ∑ l : Fin k, Mh i j l * Fh i l

theorem mulFreqH_def {I k : ℕ} (Mh : Fin I → Fin k → Fin k → ℂ) (Fh : Fin I → Fin k → ℂ) :
    mulFreqH Mh Fh = fun i j ↦ ∑ l : Fin k, Mh i j l * Fh i l := by
  rfl

@[simp]
theorem mulFreqH_apply {I k : ℕ} (Mh : Fin I → Fin k → Fin k → ℂ) (Fh : Fin I → Fin k → ℂ)
    (i : Fin I) (j : Fin k) :
    mulFreqH Mh Fh i j = ∑ l : Fin k, Mh i j l * Fh i l := by
  rfl

/-- Directional-channel spectral product
`[M^Z_θ · (𝓕 f_Z)]_{i,s} = ∑_{l=1}^m (M^Z_θ)_{i,s,l} • (𝓕 f_Z)_{i,l}` combining 3D complex vectors
by scalar-vector multiplications. -/
noncomputable def mulFreqZ {I m : ℕ} (MZ : Fin I → Fin m → Fin m → ℂ)
    (FZ : Fin I → Fin m → Vec3C) : Fin I → Fin m → Vec3C :=
  fun i s ↦ ∑ l : Fin m, MZ i s l • FZ i l

theorem mulFreqZ_def {I m : ℕ} (MZ : Fin I → Fin m → Fin m → ℂ) (FZ : Fin I → Fin m → Vec3C) :
    mulFreqZ MZ FZ = fun i s ↦ ∑ l : Fin m, MZ i s l • FZ i l := by
  rfl

@[simp]
theorem mulFreqZ_apply {I m : ℕ} (MZ : Fin I → Fin m → Fin m → ℂ) (FZ : Fin I → Fin m → Vec3C)
    (i : Fin I) (s : Fin m) :
    mulFreqZ MZ FZ i s = ∑ l : Fin m, MZ i s l • FZ i l := by
  rfl

/-- Block-diagonal spectral multiplication `diag(M^h_θ, M^Z_θ) · F` in frequency space. -/
noncomputable def blockDiagFreqMul {N I k m : ℕ} (θ : TemporalKernelParams I k m)
    (F : FreqGeomGraph N I k m) : FreqGeomGraph N I k m where
  H := fun u ↦ mulFreqH θ.Mh (F.H u)
  Z := fun u ↦ mulFreqZ θ.MZ (F.Z u)

theorem blockDiagFreqMul_def {N I k m : ℕ} (θ : TemporalKernelParams I k m)
    (F : FreqGeomGraph N I k m) :
    blockDiagFreqMul θ F = ⟨fun u ↦ mulFreqH θ.Mh (F.H u), fun u ↦ mulFreqZ θ.MZ (F.Z u)⟩ := by
  rfl

@[simp]
theorem blockDiagFreqMul_H {N I k m : ℕ} (θ : TemporalKernelParams I k m)
    (F : FreqGeomGraph N I k m) (u : Fin N) :
    (blockDiagFreqMul θ F).H u = mulFreqH θ.Mh (F.H u) := by
  rfl

@[simp]
theorem blockDiagFreqMul_Z {N I k m : ℕ} (θ : TemporalKernelParams I k m)
    (F : FreqGeomGraph N I k m) (u : Fin N) :
    (blockDiagFreqMul θ F).Z u = mulFreqZ θ.MZ (F.Z u) := by
  rfl

/-- Temporal Fourier integral operator `K_θ f = 𝓕⁻¹(diag(M^h_θ, M^Z_θ) · 𝓕 f)`. -/
noncomputable def temporalKernel (P I : ℕ) [NeZero P] {N k m : ℕ}
    (θ : TemporalKernelParams I k m) (f : ZMod P → GeomGraph N k m) :
    ZMod P → GeomGraph N k m :=
  geomInvDFT P I (blockDiagFreqMul θ (geomDFT P I f))

theorem temporalKernel_def (P I : ℕ) [NeZero P] {N k m : ℕ}
    (θ : TemporalKernelParams I k m) (f : ZMod P → GeomGraph N k m) :
    temporalKernel P I θ f = geomInvDFT P I (blockDiagFreqMul θ (geomDFT P I f)) := by
  rfl

@[simp]
theorem temporalKernel_apply (P I : ℕ) [NeZero P] {N k m : ℕ}
    (θ : TemporalKernelParams I k m) (f : ZMod P → GeomGraph N k m) (t : ZMod P) :
    temporalKernel P I θ f t = geomInvDFT P I (blockDiagFreqMul θ (geomDFT P I f)) t := by
  rfl

/-- Norm-gated orientation-preserving activation `σ̂(z) = σ_Z(‖z‖) • z` on a 3D Euclidean vector
`z ∈ ℝ³`, including the identity special case `σ_Z = fun _ ↦ 1`. -/
noncomputable def gatedVecAct (σZ : ℝ → ℝ) (z : Vec3) : Vec3 :=
  σZ ‖z‖ • z

theorem gatedVecAct_def (σZ : ℝ → ℝ) (z : Vec3) :
    gatedVecAct σZ z = σZ ‖z‖ • z := by
  rfl

@[simp]
theorem gatedVecAct_apply (σZ : ℝ → ℝ) (z : Vec3) :
    gatedVecAct σZ z = σZ ‖z‖ • z := by
  rfl

/-- Identity special case `σ̂(z) = z` when the radial gate is identically `1`. -/
theorem gatedVecAct_const_one (z : Vec3) :
    gatedVecAct (fun _ ↦ 1) z = z :=
  one_smul ℝ z

/-- Split equivariant nonlinearity `[σ_h(K_h), σ̂(K_Z)]` on a geometric graph state, applying
`σ_h : ℝ → ℝ` coordinatewise to `h` and `gatedVecAct σ_Z` to each 3D vector in `Z`. -/
noncomputable def temporalActivation {N k m : ℕ} (σh σZ : ℝ → ℝ)
    (G : GeomGraph N k m) : GeomGraph N k m where
  h := fun u j ↦ σh (G.h u j)
  Z := fun u s ↦ gatedVecAct σZ (G.Z u s)

theorem temporalActivation_def {N k m : ℕ} (σh σZ : ℝ → ℝ) (G : GeomGraph N k m) :
    temporalActivation σh σZ G =
      ⟨fun u j ↦ σh (G.h u j), fun u s ↦ gatedVecAct σZ (G.Z u s)⟩ := by
  rfl

@[simp]
theorem temporalActivation_h {N k m : ℕ} (σh σZ : ℝ → ℝ) (G : GeomGraph N k m)
    (u : Fin N) (j : Fin k) :
    (temporalActivation σh σZ G).h u j = σh (G.h u j) := by
  rfl

@[simp]
theorem temporalActivation_Z {N k m : ℕ} (σh σZ : ℝ → ℝ) (G : GeomGraph N k m)
    (u : Fin N) (s : Fin m) :
    (temporalActivation σh σZ G).Z u s = gatedVecAct σZ (G.Z u s) := by
  rfl

/-- Equivariant temporal convolution layer `(T_θ f)(t) = f(t) + σ((K_θ f)(t))` in Fourier space. -/
noncomputable def temporalConvLayer (P I : ℕ) [NeZero P] {N k m : ℕ}
    (σh σZ : ℝ → ℝ) (θ : TemporalKernelParams I k m)
    (f : ZMod P → GeomGraph N k m) : ZMod P → GeomGraph N k m :=
  fun t ↦ f t + temporalActivation σh σZ (temporalKernel P I θ f t)

theorem temporalConvLayer_def (P I : ℕ) [NeZero P] {N k m : ℕ}
    (σh σZ : ℝ → ℝ) (θ : TemporalKernelParams I k m) (f : ZMod P → GeomGraph N k m) :
    temporalConvLayer P I σh σZ θ f =
      fun t ↦ f t + temporalActivation σh σZ (temporalKernel P I θ f t) := by
  rfl

@[simp]
theorem temporalConvLayer_apply (P I : ℕ) [NeZero P] {N k m : ℕ}
    (σh σZ : ℝ → ℝ) (θ : TemporalKernelParams I k m) (f : ZMod P → GeomGraph N k m) (t : ZMod P) :
    temporalConvLayer P I σh σZ θ f t =
      f t + temporalActivation σh σZ (temporalKernel P I θ f t) := by
  rfl

/-! ### Center-of-Mass Normalization, Generalized Architecture, and Evaluation Metrics -/

/-- Center of mass `x̄ = N⁻¹ • ∑_{u=1}^N x_u` of `N` spatial coordinates in `ℝ³`. -/
noncomputable def centerOfMass {N : ℕ} (x : Fin N → Vec3) : Vec3 :=
  (N : ℝ)⁻¹ • ∑ u : Fin N, x u

theorem centerOfMass_def {N : ℕ} (x : Fin N → Vec3) :
    centerOfMass x = (N : ℝ)⁻¹ • ∑ u : Fin N, x u := by
  rfl

@[simp]
theorem centerOfMass_apply {N : ℕ} (x : Fin N → Vec3) :
    centerOfMass x = (N : ℝ)⁻¹ • ∑ u : Fin N, x u := by
  rfl

/-- Subtract the instantaneous center of mass from the coordinate channel of a phase-space
geometric graph `[h, x, v] ↦ [h, x - x̄, v]`. -/
noncomputable def zeroCoMPhase {N k : ℕ} (G : PhaseGeomGraph N k) : PhaseGeomGraph N k where
  h := G.h
  x := fun u ↦ G.x u - centerOfMass G.x
  v := G.v

@[simp]
theorem zeroCoMPhase_h {N k : ℕ} (G : PhaseGeomGraph N k) :
    (zeroCoMPhase G).h = G.h := by
  rfl

@[simp]
theorem zeroCoMPhase_x {N k : ℕ} (G : PhaseGeomGraph N k) (u : Fin N) :
    (zeroCoMPhase G).x u = G.x u - centerOfMass G.x := by
  rfl

@[simp]
theorem zeroCoMPhase_v {N k : ℕ} (G : PhaseGeomGraph N k) (u : Fin N) :
    (zeroCoMPhase G).v u = G.v u := by
  rfl

/-- Add a translation offset `μ ∈ ℝ³` to the coordinate channel of a phase-space geometric graph. -/
noncomputable def addCoordOffset {N k : ℕ} (μ : Vec3)
    (G : PhaseGeomGraph N k) : PhaseGeomGraph N k where
  h := G.h
  x := fun u ↦ G.x u + μ
  v := G.v

@[simp]
theorem addCoordOffset_h {N k : ℕ} (μ : Vec3) (G : PhaseGeomGraph N k) :
    (addCoordOffset μ G).h = G.h := by
  rfl

@[simp]
theorem addCoordOffset_x {N k : ℕ} (μ : Vec3) (G : PhaseGeomGraph N k) (u : Fin N) :
    (addCoordOffset μ G).x u = G.x u + μ := by
  rfl

@[simp]
theorem addCoordOffset_v {N k : ℕ} (μ : Vec3) (G : PhaseGeomGraph N k) (u : Fin N) :
    (addCoordOffset μ G).v u = G.v u := by
  rfl

/-- Convert a `GeomGraph N k 2` back into `PhaseGeomGraph N k` by reading channels `0` and `1`. -/
noncomputable def PhaseGeomGraph.ofGeomGraph {N k : ℕ} (G : GeomGraph N k 2) :
    PhaseGeomGraph N k where
  h := G.h
  x := fun u ↦ G.Z u 0
  v := fun u ↦ G.Z u 1

@[simp]
theorem PhaseGeomGraph.ofGeomGraph_h {N k : ℕ} (G : GeomGraph N k 2) :
    (PhaseGeomGraph.ofGeomGraph G).h = G.h := by
  rfl

@[simp]
theorem PhaseGeomGraph.ofGeomGraph_x {N k : ℕ} (G : GeomGraph N k 2) (u : Fin N) :
    (PhaseGeomGraph.ofGeomGraph G).x u = G.Z u 0 := by
  rfl

@[simp]
theorem PhaseGeomGraph.ofGeomGraph_v {N k : ℕ} (G : GeomGraph N k 2) (u : Fin N) :
    (PhaseGeomGraph.ofGeomGraph G).v u = G.Z u 1 := by
  rfl

@[simp]
theorem PhaseGeomGraph.ofGeomGraph_toGeomGraph {N k : ℕ} (G : PhaseGeomGraph N k) :
    PhaseGeomGraph.ofGeomGraph G.toGeomGraph = G := by
  ext u j <;> rfl

/-- Center-of-mass-normalized temporal convolution layer on phase-space trajectories: subtract the
framewise center of mass `x̄(t)`, apply `temporalConvLayer`, and restore `x̄(t)`. -/
noncomputable def comTemporalConvLayer (P I : ℕ) [NeZero P] {N k : ℕ}
    (σh σZ : ℝ → ℝ) (θ : TemporalKernelParams I k 2)
    (f : ZMod P → PhaseGeomGraph N k) : ZMod P → PhaseGeomGraph N k :=
  fun t ↦
    addCoordOffset (centerOfMass (f t).x)
      (PhaseGeomGraph.ofGeomGraph
        (temporalConvLayer P I σh σZ θ (fun τ ↦ (zeroCoMPhase (f τ)).toGeomGraph) t))

theorem comTemporalConvLayer_def (P I : ℕ) [NeZero P] {N k : ℕ}
    (σh σZ : ℝ → ℝ) (θ : TemporalKernelParams I k 2)
    (f : ZMod P → PhaseGeomGraph N k) :
    comTemporalConvLayer P I σh σZ θ f = fun t ↦
      addCoordOffset (centerOfMass (f t).x)
        (PhaseGeomGraph.ofGeomGraph
          (temporalConvLayer P I σh σZ θ (fun τ ↦ (zeroCoMPhase (f τ)).toGeomGraph) t)) := by
  rfl

@[simp]
theorem comTemporalConvLayer_apply (P I : ℕ) [NeZero P] {N k : ℕ}
    (σh σZ : ℝ → ℝ) (θ : TemporalKernelParams I k 2)
    (f : ZMod P → PhaseGeomGraph N k) (t : ZMod P) :
    comTemporalConvLayer P I σh σZ θ f t =
      addCoordOffset (centerOfMass (f t).x)
        (PhaseGeomGraph.ofGeomGraph
          (temporalConvLayer P I σh σZ θ (fun τ ↦ (zeroCoMPhase (f τ)).toGeomGraph) t)) := by
  rfl

/-- Abstract `SE(3)`-equivariance predicate for spatial equivariant graph neural network layers
`EL : PhaseGeomGraph N k → PhaseGeomGraph N k'` (`h^out, R Z^out + μ = EL(h^in, R Z^in + μ)`). -/
def IsSE3EquivariantLayer {N k k' : ℕ}
    (EL : PhaseGeomGraph N k → PhaseGeomGraph N k') : Prop :=
  ∀ (R : SO3) (μ : Vec3) (G : PhaseGeomGraph N k),
    EL (se3PhaseGraph R μ G) = se3PhaseGraph R μ (EL G)

theorem isSE3EquivariantLayer_def {N k k' : ℕ}
    (EL : PhaseGeomGraph N k → PhaseGeomGraph N k') :
    IsSE3EquivariantLayer EL ↔
      ∀ (R : SO3) (μ : Vec3) (G : PhaseGeomGraph N k),
        EL (se3PhaseGraph R μ G) = se3PhaseGraph R μ (EL G) := by
  rfl

@[simp]
theorem isSE3EquivariantLayer_iff {N k k' : ℕ}
    (EL : PhaseGeomGraph N k → PhaseGeomGraph N k') :
    IsSE3EquivariantLayer EL ↔
      ∀ (R : SO3) (μ : Vec3) (G : PhaseGeomGraph N k),
        EL (se3PhaseGraph R μ G) = se3PhaseGraph R μ (EL G) := by
  rfl

/-- One EGNO block stacking a CoM-centered temporal Fourier convolution layer with a framewise
spatial equivariant graph layer `EL`. -/
noncomputable def egnoPhaseBlock (P I : ℕ) [NeZero P] {N k k' : ℕ}
    (σh σZ : ℝ → ℝ) (θ : TemporalKernelParams I k 2)
    (EL : PhaseGeomGraph N k → PhaseGeomGraph N k')
    (f : ZMod P → PhaseGeomGraph N k) : ZMod P → PhaseGeomGraph N k' :=
  fun t ↦ EL (comTemporalConvLayer P I σh σZ θ f t)

theorem egnoPhaseBlock_def (P I : ℕ) [NeZero P] {N k k' : ℕ}
    (σh σZ : ℝ → ℝ) (θ : TemporalKernelParams I k 2)
    (EL : PhaseGeomGraph N k → PhaseGeomGraph N k')
    (f : ZMod P → PhaseGeomGraph N k) :
    egnoPhaseBlock P I σh σZ θ EL f = fun t ↦ EL (comTemporalConvLayer P I σh σZ θ f t) := by
  rfl

@[simp]
theorem egnoPhaseBlock_apply (P I : ℕ) [NeZero P] {N k k' : ℕ}
    (σh σZ : ℝ → ℝ) (θ : TemporalKernelParams I k 2)
    (EL : PhaseGeomGraph N k → PhaseGeomGraph N k')
    (f : ZMod P → PhaseGeomGraph N k) (t : ZMod P) :
    egnoPhaseBlock P I σh σZ θ EL f t = EL (comTemporalConvLayer P I σh σZ θ f t) := by
  rfl

/-- Sinusoidal positional time embedding for step index `i : ℕ` and half-dimension `dEmb`
(`0 < dEmb`), with `emb_{2j} = sin(i / 10000^{2j / (2 dEmb)})` and
`emb_{2j+1} = cos(i / 10000^{2j / (2 dEmb)})`. -/
noncomputable def sinusoidalTimeEmb (dEmb : ℕ) (i : ℕ) (idx : Fin (2 * dEmb)) : ℝ :=
  let j : ℕ := idx.val / 2
  let freq : ℝ := (i : ℝ) / ((10000 : ℝ) ^ ((2 * (j : ℝ)) / (2 * (dEmb : ℝ))))
  if idx.val % 2 = 0 then Real.sin freq else Real.cos freq

@[simp]
theorem sinusoidalTimeEmb_apply (dEmb : ℕ) (i : ℕ) (idx : Fin (2 * dEmb)) :
    sinusoidalTimeEmb dEmb i idx =
      if idx.val % 2 = 0 then
        Real.sin
          ((i : ℝ) / ((10000 : ℝ) ^ ((2 * ((idx.val / 2 : ℕ) : ℝ)) / (2 * (dEmb : ℝ)))))
      else
        Real.cos
          ((i : ℝ) / ((10000 : ℝ) ^ ((2 * ((idx.val / 2 : ℕ) : ℝ)) / (2 * (dEmb : ℝ))))) := by
  rfl

/-- Uniform temporal discretization `t_p = t + ((p + 1) / P) * ΔT` for `p ∈ Fin P`
(`0 < P`, `EGNO-U`). -/
noncomputable def uniformGridStep (P : ℕ) (t ΔT : ℝ) (p : Fin P) : ℝ :=
  t + (((p.val + 1 : ℕ) : ℝ) / (P : ℝ)) * ΔT

@[simp]
theorem uniformGridStep_apply (P : ℕ) (t ΔT : ℝ) (p : Fin P) :
    uniformGridStep P t ΔT p = t + (((p.val + 1 : ℕ) : ℝ) / (P : ℝ)) * ΔT := by
  rfl

/-- Tail temporal discretization `t_p = t + ΔT - δ * (P - 1 - p)` for `p ∈ Fin P` (`EGNO-L`). -/
noncomputable def tailGridStep (P : ℕ) (t ΔT δ : ℝ) (p : Fin P) : ℝ :=
  t + ΔT - δ * ((P - 1 - p.val : ℕ) : ℝ)

@[simp]
theorem tailGridStep_apply (P : ℕ) (t ΔT δ : ℝ) (p : Fin P) :
    tailGridStep P t ΔT δ p = t + ΔT - δ * ((P - 1 - p.val : ℕ) : ℝ) := by
  rfl

/-- Final Mean Squared Error `F-MSE = ∑_u ‖x(t_P)_u - x^†(t_P)_u‖²` at the final snapshot. -/
noncomputable def finalMSE {N : ℕ} (xPred xTrue : Fin N → Vec3) : ℝ :=
  ∑ u : Fin N, ‖xPred u - xTrue u‖ ^ 2

theorem finalMSE_def {N : ℕ} (xPred xTrue : Fin N → Vec3) :
    finalMSE xPred xTrue = ∑ u : Fin N, ‖xPred u - xTrue u‖ ^ 2 := by
  rfl

@[simp]
theorem finalMSE_self {N : ℕ} (x : Fin N → Vec3) : finalMSE x x = 0 := by
  simp [finalMSE]

/-- Average Mean Squared Error `A-MSE = P⁻¹ * ∑_{p=1}^P ∑_u ‖x(t_p)_u - x^†(t_p)_u‖²` across a
`P`-step trajectory (`0 < P`). -/
noncomputable def averageMSE {P N : ℕ} (xPred xTrue : Fin P → Fin N → Vec3) : ℝ :=
  (P : ℝ)⁻¹ * ∑ p : Fin P, finalMSE (xPred p) (xTrue p)

theorem averageMSE_def {P N : ℕ} (xPred xTrue : Fin P → Fin N → Vec3) :
    averageMSE xPred xTrue = (P : ℝ)⁻¹ * ∑ p : Fin P, finalMSE (xPred p) (xTrue p) := by
  rfl

@[simp]
theorem averageMSE_self {P N : ℕ} (x : Fin P → Fin N → Vec3) : averageMSE x x = 0 := by
  simp [averageMSE]

end Papers.arxiv_2401_11037
