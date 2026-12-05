module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Nitzsche, Bernadette N Hahn,
   "Dynamic image reconstruction in MPI with RESESOP-Kaczmarz", arXiv:2401.14202,
   https://arxiv.org/abs/2401.14202. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Discrete Dynamic MPI Forward Models, Subframe Decompositions, and Motion Inexactness

Formalization of the discretized Magnetic Particle Imaging (MPI) linear systems, piecewise-static
subinterval decompositions, frame/subframe subdivisions, and motion-coupled operator reformulations
from Sections 1, 2.1, and 2.1.2 of Marius Nitzsche and Bernadette N. Hahn, *Dynamic image
reconstruction in MPI with RESESOP-Kaczmarz* (`arXiv:2401.14202`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- Stationary and instantaneous discrete MPI systems (Sections 1 & 2.1):
  - `discreteSystemDim`, `discreteStaticMatrix`, `discreteStaticMatrix_apply`,
    `discreteStaticMatrix_mulVec_apply`, `discreteStaticOp`
  - `InstantaneousDiscreteSystem`, `instantaneousDiscreteSystem_def`,
    `instantaneousDiscreteSystem_iff`
- Piecewise-static subproblem systems and subframe subdivisions (Sections 2.1 & 2.1.1):
  - `subproblemOp`, `subproblemOp_apply`, `PiecewiseStaticSystem`,
    `piecewiseStaticSystem_def`, `piecewiseStaticSystem_iff`,
    `piecewiseStaticSystem_iff_sum_sq_eq_zero`
  - `subframeIndex`, `subframeIndex_def`, `subframeIndex_apply_val`, `subframeIndex_symm_fst_val`,
    `subframeIndex_symm_snd_val`, `frameMeasurementCount_eq`
- Motion-coupled discrete operators and model-inexactness bounds (Section 2.1.2):
  - `motionSubproblemMatrix`, `motionSubproblemMatrix_def`, `motionSubproblemMatrix_apply`,
    `motionSubproblemOp_apply`, `MotionCoupledSystem`, `motionCoupledSystem_def`,
    `motionCoupledSystem_iff_piecewiseStatic`, `norm_subproblemOp_sub_motionSubproblemOp_le`
  - Concrete two-voxel, two-frame cyclic permutation witness:
    `cyclicSwapMatrix`, `cyclicSwap_motionCoupled_witness`

## Source correspondence (exact `arXiv:2401.14202`)

- Section 1 (`equ:dis`): `discreteSystemDim`, `discreteStaticMatrix`,
  `discreteStaticMatrix_mulVec_apply`, `discreteStaticOp`.
- Section 2.1 (`equ:time_dis`, `equ:p_static`): `InstantaneousDiscreteSystem`,
  `subproblemOp`, `PiecewiseStaticSystem`, `piecewiseStaticSystem_iff_sum_sq_eq_zero`.
- Section 2.1.1 & Section 4.2 (frame vs `1/k`-subframe subdivisions): `subframeIndex`,
  `frameMeasurementCount_eq`.
- Section 2.1.2 (`equ:p_static2`, motion operator `A_{i,\Gamma}` and static-model inexactness):
  `motionSubproblemMatrix`, `motionSubproblemOp_apply`, `MotionCoupledSystem`,
  `motionCoupledSystem_iff_piecewiseStatic`, `norm_subproblemOp_sub_motionSubproblemOp_le`,
  `cyclicSwap_motionCoupled_witness`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2401_14202

open scoped InnerProductSpace Matrix

/-! ### 1. Discretized stationary and instantaneous MPI linear systems -/

/-- Total row dimension `Nt * 3` of a 3-coil discrete MPI system matrix with `Nt` temporal
samples. -/
def discreteSystemDim (Nt : ℕ) : ℕ :=
  Nt * 3

/-- Defining formula for `discreteSystemDim`. -/
theorem discreteSystemDim_def (Nt : ℕ) :
    discreteSystemDim Nt = Nt * 3 :=
  rfl

/-- Quadrature-discretized stationary MPI system matrix `A ∈ ℝ^{(Nt * 3) × M}` built from spatial
quadrature weights `w : Fin M → ℝ`, voxel centers `x : Fin M → ℝ³`, temporal grid `t : Fin Nt → ℝ`,
and coil-resolved system kernel `S : ℝ³ → Fin 3 → ℝ → ℝ`. -/
def discreteStaticMatrix {Nt M : ℕ} (w : Fin M → ℝ)
    (x : Fin M → EuclideanSpace ℝ (Fin 3)) (t : Fin Nt → ℝ)
    (S : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℝ → ℝ) :
    Matrix (Fin (Nt * 3)) (Fin M) ℝ :=
  Matrix.of fun k m ↦
    let p := finProdFinEquiv.symm k
    w m * S (x m) p.2 (t p.1)

/-- Entrywise evaluation of `discreteStaticMatrix`. -/
@[simp, grind =]
theorem discreteStaticMatrix_apply {Nt M : ℕ} (w : Fin M → ℝ)
    (x : Fin M → EuclideanSpace ℝ (Fin 3)) (t : Fin Nt → ℝ)
    (S : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℝ → ℝ)
    (it : Fin Nt) (ic : Fin 3) (m : Fin M) :
    discreteStaticMatrix w x t S (finProdFinEquiv (it, ic)) m =
      w m * S (x m) ic (t it) := by
  dsimp only [discreteStaticMatrix, Matrix.of_apply]
  rw [Equiv.symm_apply_apply]

/-- Matrix-vector product `(A *ᵥ c)` at time sample `it` and coil `ic` equals the quadrature sum
approximating `∫_Ω c(x) S_{ic}(x, t_{it}) dx`. -/
theorem discreteStaticMatrix_mulVec_apply {Nt M : ℕ} (w : Fin M → ℝ)
    (x : Fin M → EuclideanSpace ℝ (Fin 3)) (t : Fin Nt → ℝ)
    (S : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℝ → ℝ)
    (c : Fin M → ℝ) (it : Fin Nt) (ic : Fin 3) :
    (discreteStaticMatrix w x t S *ᵥ c) (finProdFinEquiv (it, ic)) =
      ∑ m : Fin M, w m * c m * S (x m) ic (t it) := by
  simp only [Matrix.mulVec, dotProduct, discreteStaticMatrix_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  ring

/-- Continuous linear operator `EuclideanSpace ℝ (Fin M) →L[ℝ] EuclideanSpace ℝ (Fin N)`
associated with a real `N × M` matrix `A`. -/
def subproblemOp {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℝ) :
    EuclideanSpace ℝ (Fin M) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  (Matrix.toEuclideanLin A).toContinuousLinearMap

/-- Defining formula for `subproblemOp`. -/
theorem subproblemOp_def {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℝ) :
    subproblemOp A = (Matrix.toEuclideanLin A).toContinuousLinearMap :=
  rfl

/-- Coordinate evaluation of `subproblemOp A c`. -/
@[simp, grind =]
theorem subproblemOp_apply {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℝ)
    (c : EuclideanSpace ℝ (Fin M)) (k : Fin N) :
    subproblemOp A c k = ∑ m : Fin M, A k m * c m := by
  change (WithLp.toLp 2 (A *ᵥ c.ofLp)) k = ∑ m : Fin M, A k m * c m
  simp [Matrix.mulVec, dotProduct]

/-- Continuous linear operator `EuclideanSpace ℝ (Fin M) →L[ℝ] EuclideanSpace ℝ (Fin (Nt * 3))`
associated with `discreteStaticMatrix`. -/
def discreteStaticOp {Nt M : ℕ} (w : Fin M → ℝ)
    (x : Fin M → EuclideanSpace ℝ (Fin 3)) (t : Fin Nt → ℝ)
    (S : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℝ → ℝ) :
    EuclideanSpace ℝ (Fin M) →L[ℝ] EuclideanSpace ℝ (Fin (Nt * 3)) :=
  subproblemOp (discreteStaticMatrix w x t S)

/-- Coordinate evaluation of `discreteStaticOp`. -/
@[simp, grind =]
theorem discreteStaticOp_apply {Nt M : ℕ} (w : Fin M → ℝ)
    (x : Fin M → EuclideanSpace ℝ (Fin 3)) (t : Fin Nt → ℝ)
    (S : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℝ → ℝ)
    (c : EuclideanSpace ℝ (Fin M)) (it : Fin Nt) (ic : Fin 3) :
    discreteStaticOp w x t S c (finProdFinEquiv (it, ic)) =
      ∑ m : Fin M, w m * c m * S (x m) ic (t it) := by
  rw [discreteStaticOp, subproblemOp_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [discreteStaticMatrix_apply]
  ring

/-- Instantaneous time-discretized MPI system `A_t c_t = v_t` for all `t ∈ I`, with
`A_t ∈ ℝ^{1 × M}`, `c_t ∈ ℝ^M`, and `v_t ∈ ℝ¹`. -/
def InstantaneousDiscreteSystem {M : ℕ} (I : Set ℝ)
    (A : ℝ → Matrix (Fin 1) (Fin M) ℝ)
    (c : ℝ → EuclideanSpace ℝ (Fin M))
    (v : ℝ → EuclideanSpace ℝ (Fin 1)) : Prop :=
  ∀ t ∈ I, subproblemOp (A t) (c t) = v t

/-- Defining formula for `InstantaneousDiscreteSystem`. -/
theorem instantaneousDiscreteSystem_def {M : ℕ} (I : Set ℝ)
    (A : ℝ → Matrix (Fin 1) (Fin M) ℝ)
    (c : ℝ → EuclideanSpace ℝ (Fin M))
    (v : ℝ → EuclideanSpace ℝ (Fin 1)) :
    InstantaneousDiscreteSystem I A c v ↔ ∀ t ∈ I, subproblemOp (A t) (c t) = v t :=
  Iff.rfl

/-- Scalar row characterization of `InstantaneousDiscreteSystem`. -/
@[simp, grind =]
theorem instantaneousDiscreteSystem_iff {M : ℕ} {I : Set ℝ}
    {A : ℝ → Matrix (Fin 1) (Fin M) ℝ}
    {c : ℝ → EuclideanSpace ℝ (Fin M)}
    {v : ℝ → EuclideanSpace ℝ (Fin 1)} :
    InstantaneousDiscreteSystem I A c v ↔
      ∀ t ∈ I, ∑ m : Fin M, A t 0 m * c t m = v t 0 := by
  refine forall₂_congr fun t _ ↦ ?_
  constructor
  · intro h
    simpa only [subproblemOp_apply] using congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) h
  · intro h
    ext j
    fin_cases j
    simpa [subproblemOp_apply] using h

/-! ### 2. Piecewise-static subproblem systems and subframe subdivisions -/

/-- Piecewise-static discrete MPI subproblem system `A_i c_{τ_i} = v_i` across `Nτ` temporal
subintervals `i : Fin Nτ`, where `A_i ∈ ℝ^{(N_i * 3) × M}` and `v_i ∈ ℝ^{N_i * 3}`. -/
def PiecewiseStaticSystem {Nτ M : ℕ} {N : Fin Nτ → ℕ}
    (A : ∀ i : Fin Nτ, Matrix (Fin (N i * 3)) (Fin M) ℝ)
    (c : Fin Nτ → EuclideanSpace ℝ (Fin M))
    (v : ∀ i : Fin Nτ, EuclideanSpace ℝ (Fin (N i * 3))) : Prop :=
  ∀ i : Fin Nτ, subproblemOp (A i) (c i) = v i

/-- Defining formula for `PiecewiseStaticSystem`. -/
theorem piecewiseStaticSystem_def {Nτ M : ℕ} {N : Fin Nτ → ℕ}
    (A : ∀ i : Fin Nτ, Matrix (Fin (N i * 3)) (Fin M) ℝ)
    (c : Fin Nτ → EuclideanSpace ℝ (Fin M))
    (v : ∀ i : Fin Nτ, EuclideanSpace ℝ (Fin (N i * 3))) :
    PiecewiseStaticSystem A c v ↔ ∀ i : Fin Nτ, subproblemOp (A i) (c i) = v i :=
  Iff.rfl

/-- Membership characterization for `PiecewiseStaticSystem`. -/
@[simp, grind =]
theorem piecewiseStaticSystem_iff {Nτ M : ℕ} {N : Fin Nτ → ℕ}
    {A : ∀ i : Fin Nτ, Matrix (Fin (N i * 3)) (Fin M) ℝ}
    {c : Fin Nτ → EuclideanSpace ℝ (Fin M)}
    {v : ∀ i : Fin Nτ, EuclideanSpace ℝ (Fin (N i * 3))} :
    PiecewiseStaticSystem A c v ↔ ∀ i : Fin Nτ, subproblemOp (A i) (c i) = v i :=
  Iff.rfl

/-- Least-squares equivalence: `PiecewiseStaticSystem A c v` holds if and only if the total
squared Euclidean residual across all subproblems vanishes. -/
theorem piecewiseStaticSystem_iff_sum_sq_eq_zero {Nτ M : ℕ} {N : Fin Nτ → ℕ}
    (A : ∀ i : Fin Nτ, Matrix (Fin (N i * 3)) (Fin M) ℝ)
    (c : Fin Nτ → EuclideanSpace ℝ (Fin M))
    (v : ∀ i : Fin Nτ, EuclideanSpace ℝ (Fin (N i * 3))) :
    PiecewiseStaticSystem A c v ↔
      ∑ i : Fin Nτ, ‖subproblemOp (A i) (c i) - v i‖ ^ 2 = 0 := by
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _), piecewiseStaticSystem_iff]
  refine forall_congr' fun i ↦ ?_
  simp only [Finset.mem_univ, forall_true_left, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]

/-- Bijective pairing between `(frame, intra-frame subframe)` indices `Fin Nframes × Fin k` and
global subproblem indices `Fin (Nframes * k)` when each frame is split into `k` equal
subframes (`k = 1` full frames, `k = 2` half-frames, `k = 4` quarter-frames). -/
def subframeIndex (Nframes k : ℕ) : Fin Nframes × Fin k ≃ Fin (Nframes * k) :=
  finProdFinEquiv

/-- Defining formula for `subframeIndex`. -/
theorem subframeIndex_def (Nframes k : ℕ) :
    subframeIndex Nframes k = finProdFinEquiv :=
  rfl

/-- Underlying natural index `f * k + s` of `subframeIndex Nframes k (f, s)`. -/
@[simp, grind =]
theorem subframeIndex_apply_val (Nframes k : ℕ) (f : Fin Nframes) (s : Fin k) :
    (subframeIndex Nframes k (f, s)).val = f.val * k + s.val := by
  simp only [subframeIndex, finProdFinEquiv, Equiv.coe_fn_mk]
  ring

/-- Frame component recovered from a global subproblem index `i : Fin (Nframes * k)`. -/
@[simp, grind =]
theorem subframeIndex_symm_fst_val (Nframes k : ℕ) (i : Fin (Nframes * k)) :
    ((subframeIndex Nframes k).symm i).1.val = i.val / k := by
  simp [subframeIndex, finProdFinEquiv]

/-- Intra-frame phase component recovered from a global subproblem index `i : Fin (Nframes * k)`. -/
@[simp, grind =]
theorem subframeIndex_symm_snd_val (Nframes k : ℕ) (i : Fin (Nframes * k)) :
    ((subframeIndex Nframes k).symm i).2.val = i.val % k := by
  simp [subframeIndex, finProdFinEquiv]

/-- Conservation of total measurement rows under `1 / k` subframe subdivision: `Nframes` full
frames of `k * Nsub` time samples each yield the exact same `3`-coil measurement count as
`Nframes * k` subframes of `Nsub` time samples each. -/
theorem frameMeasurementCount_eq (Nframes k Nsub : ℕ) :
    Nframes * ((k * Nsub) * 3) = (Nframes * k) * (Nsub * 3) := by
  ring

/-! ### 3. Motion-coupled subproblem operators and static-model inexactness -/

/-- Motion-coupled discrete system matrix `A_{i, Γ} := A_i * M_{Γ, i}` mapping the reference
concentration `c₀` to subproblem data `v_i` when the discrete concentration at subinterval `I_i`
evolves via `c_{τ_i} = M_{Γ, i} c₀`. -/
def motionSubproblemMatrix {Nτ M : ℕ} {N : Fin Nτ → ℕ}
    (A : ∀ i : Fin Nτ, Matrix (Fin (N i * 3)) (Fin M) ℝ)
    (MΓ : Fin Nτ → Matrix (Fin M) (Fin M) ℝ) (i : Fin Nτ) :
    Matrix (Fin (N i * 3)) (Fin M) ℝ :=
  A i * MΓ i

/-- Defining formula for `motionSubproblemMatrix`. -/
theorem motionSubproblemMatrix_def {Nτ M : ℕ} {N : Fin Nτ → ℕ}
    (A : ∀ i : Fin Nτ, Matrix (Fin (N i * 3)) (Fin M) ℝ)
    (MΓ : Fin Nτ → Matrix (Fin M) (Fin M) ℝ) (i : Fin Nτ) :
    motionSubproblemMatrix A MΓ i = A i * MΓ i :=
  rfl

/-- Entrywise formula for `motionSubproblemMatrix`. -/
@[simp, grind =]
theorem motionSubproblemMatrix_apply {Nτ M : ℕ} {N : Fin Nτ → ℕ}
    (A : ∀ i : Fin Nτ, Matrix (Fin (N i * 3)) (Fin M) ℝ)
    (MΓ : Fin Nτ → Matrix (Fin M) (Fin M) ℝ) (i : Fin Nτ)
    (r : Fin (N i * 3)) (m : Fin M) :
    motionSubproblemMatrix A MΓ i r m = ∑ l : Fin M, A i r l * MΓ i l m :=
  Matrix.mul_apply

/-- Operator factorization `subproblemOp (A_i * M_{Γ, i}) c₀ =
subproblemOp A_i (subproblemOp M_{Γ, i} c₀)`. -/
theorem motionSubproblemOp_apply {Nτ M : ℕ} {N : Fin Nτ → ℕ}
    (A : ∀ i : Fin Nτ, Matrix (Fin (N i * 3)) (Fin M) ℝ)
    (MΓ : Fin Nτ → Matrix (Fin M) (Fin M) ℝ) (i : Fin Nτ)
    (c₀ : EuclideanSpace ℝ (Fin M)) :
    subproblemOp (motionSubproblemMatrix A MΓ i) c₀ =
      subproblemOp (A i) (subproblemOp (MΓ i) c₀) := by
  ext r
  simp only [subproblemOp_apply, motionSubproblemMatrix_apply]
  calc
    ∑ m : Fin M, (∑ l : Fin M, A i r l * MΓ i l m) * c₀ m
      = ∑ m : Fin M, ∑ l : Fin M, A i r l * (MΓ i l m * c₀ m) := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ ↦ by ring
    _ = ∑ l : Fin M, ∑ m : Fin M, A i r l * (MΓ i l m * c₀ m) := Finset.sum_comm
    _ = ∑ l : Fin M, A i r l * ∑ m : Fin M, MΓ i l m * c₀ m := by
        refine Finset.sum_congr rfl fun l _ ↦ (Finset.mul_sum _ _ _).symm

/-- Motion-coupled discrete MPI inverse problem `A_{i, Γ} c₀ = v_i` for all
`i ∈ {0, ..., Nτ - 1}`. -/
def MotionCoupledSystem {Nτ M : ℕ} {N : Fin Nτ → ℕ}
    (AΓ : ∀ i : Fin Nτ, Matrix (Fin (N i * 3)) (Fin M) ℝ)
    (c₀ : EuclideanSpace ℝ (Fin M))
    (v : ∀ i : Fin Nτ, EuclideanSpace ℝ (Fin (N i * 3))) : Prop :=
  ∀ i : Fin Nτ, subproblemOp (AΓ i) c₀ = v i

/-- Defining formula for `MotionCoupledSystem`. -/
theorem motionCoupledSystem_def {Nτ M : ℕ} {N : Fin Nτ → ℕ}
    (AΓ : ∀ i : Fin Nτ, Matrix (Fin (N i * 3)) (Fin M) ℝ)
    (c₀ : EuclideanSpace ℝ (Fin M))
    (v : ∀ i : Fin Nτ, EuclideanSpace ℝ (Fin (N i * 3))) :
    MotionCoupledSystem AΓ c₀ v ↔ ∀ i : Fin Nτ, subproblemOp (AΓ i) c₀ = v i :=
  Iff.rfl

/-- Equivalence between `MotionCoupledSystem (motionSubproblemMatrix A MΓ) c₀ v` and
`PiecewiseStaticSystem A (fun i ↦ subproblemOp (MΓ i) c₀) v`. -/
theorem motionCoupledSystem_iff_piecewiseStatic {Nτ M : ℕ} {N : Fin Nτ → ℕ}
    (A : ∀ i : Fin Nτ, Matrix (Fin (N i * 3)) (Fin M) ℝ)
    (MΓ : Fin Nτ → Matrix (Fin M) (Fin M) ℝ)
    (c₀ : EuclideanSpace ℝ (Fin M))
    (v : ∀ i : Fin Nτ, EuclideanSpace ℝ (Fin (N i * 3))) :
    MotionCoupledSystem (motionSubproblemMatrix A MΓ) c₀ v ↔
      PiecewiseStaticSystem A (fun i ↦ subproblemOp (MΓ i) c₀) v := by
  refine forall_congr' fun i ↦ ?_
  rw [motionSubproblemOp_apply]

/-- **Motion-as-model-inexactness bound**: approximating the true motion-coupled operator
`A_{i, Γ} = A_i * M_{Γ, i}` by the static matrix `A_i` incurs operator-norm error bounded by
`‖A_i‖ * ‖I - M_{Γ, i}‖`. -/
theorem norm_subproblemOp_sub_motionSubproblemOp_le {Nτ M : ℕ} {N : Fin Nτ → ℕ}
    (A : ∀ i : Fin Nτ, Matrix (Fin (N i * 3)) (Fin M) ℝ)
    (MΓ : Fin Nτ → Matrix (Fin M) (Fin M) ℝ) (i : Fin Nτ) :
    ‖subproblemOp (A i) - subproblemOp (motionSubproblemMatrix A MΓ i)‖ ≤
      ‖subproblemOp (A i)‖ *
        ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin M)) - subproblemOp (MΓ i)‖ := by
  have hcomp :
      subproblemOp (A i) - subproblemOp (motionSubproblemMatrix A MΓ i) =
        (subproblemOp (A i)).comp
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin M)) - subproblemOp (MΓ i)) := by
    ext c k
    simp [ContinuousLinearMap.comp_apply, motionSubproblemOp_apply]
  rw [hcomp]
  exact ContinuousLinearMap.opNorm_comp_le _ _

/-- `2 × 2` cyclic voxel swap matrix modeling a two-voxel rotating phantom between frame `0`
(identity) and frame `1` (transposition). -/
def cyclicSwapMatrix : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
  fun i ↦ if i = 0 then (1 : Matrix (Fin 2) (Fin 2) ℝ) else Matrix.of ![![0, 1], ![1, 0]]

/-- Frame `0` value of `cyclicSwapMatrix` is the `2 × 2` identity matrix. -/
@[simp]
theorem cyclicSwapMatrix_zero :
    cyclicSwapMatrix 0 = (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
  rfl

/-- Frame `1` value of `cyclicSwapMatrix` is the `2 × 2` swap matrix. -/
@[simp]
theorem cyclicSwapMatrix_one :
    cyclicSwapMatrix 1 = Matrix.of ![![0, 1], ![1, 0]] :=
  rfl

/-- Concrete two-voxel, two-frame dynamic MPI forward witness: with static calibration matrix
`A_i = diag(2, 1)` across `3` receive coils (`N_i = 1`), reference concentration `c₀ = (3, 1)`,
and cyclic voxel swap `cyclicSwapMatrix`, frame `0` yields `v₀ = (6, 1, 0)` while frame `1`
yields `v₁ = (2, 3, 0)` with static-model discrepancy `‖A₁ c₀ - v₁‖² = 20 > 0`. -/
theorem cyclicSwap_motionCoupled_witness :
    let A : ∀ _ : Fin 2, Matrix (Fin (1 * 3)) (Fin 2) ℝ := fun _ ↦
      Matrix.of fun r m ↦
        if r = 0 ∧ m = 0 then (2 : ℝ)
        else if r = 1 ∧ m = 1 then (1 : ℝ)
        else 0
    let c₀ : EuclideanSpace ℝ (Fin 2) := !₂[3, 1]
    let v : Fin 2 → EuclideanSpace ℝ (Fin (1 * 3)) := fun i ↦
      if i = 0 then !₂[6, 1, 0] else !₂[2, 3, 0]
    MotionCoupledSystem (motionSubproblemMatrix A cyclicSwapMatrix) c₀ v ∧
      ‖subproblemOp (A 1) c₀ - v 1‖ ^ 2 = 20 := by
  dsimp only
  let A : ∀ _ : Fin 2, Matrix (Fin (1 * 3)) (Fin 2) ℝ := fun _ ↦
    Matrix.of fun r m ↦
      if r = 0 ∧ m = 0 then (2 : ℝ)
      else if r = 1 ∧ m = 1 then (1 : ℝ)
      else 0
  set c₀ : EuclideanSpace ℝ (Fin 2) := !₂[3, 1]
  let v : Fin 2 → EuclideanSpace ℝ (Fin (1 * 3)) := fun i ↦
    if i = 0 then !₂[6, 1, 0] else !₂[2, 3, 0]
  refine ⟨fun i ↦ ?_, ?_⟩
  · ext r
    rw [motionSubproblemOp_apply, subproblemOp_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases r <;>
      simp [cyclicSwapMatrix, c₀, subproblemOp_apply]
    norm_num
  · rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp [c₀, subproblemOp_apply]
    norm_num

end Papers.arxiv_2401_14202
