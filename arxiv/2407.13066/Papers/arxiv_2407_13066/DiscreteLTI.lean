module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sreeram Venkat, Milinda Fernando, Stefan
   Henneking, Omar Ghattas, "Fast and Scalable FFT-Based GPU-Accelerated Algorithms for
   Block-Triangular Toeplitz Matrices with Application to Linear Inverse Problems Governed by
   Autonomous Dynamical Systems", arXiv:2407.13066, https://arxiv.org/abs/2407.13066, DOI:
   https://doi.org/10.1137/24m1683172. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.BlockSwap
public import PaperLib.LinearAlgebra.Matrix.BlockToeplitzDFT.Basic
public import PaperLib.LinearAlgebra.Matrix.BlockTriangularRank
public import PaperLib.NumericalAnalysis.LinearAlgebra.DiagonalSparsity.Diagonals
public import PaperLib.Optimization.Control.Controllability.Basic

/-!
# Discrete Linear Time-Invariant Systems and Parameter-to-Observable Maps

Formalization of Sections 2.1–2.3 (and the computational-complexity conclusions) of Sreeram
Venkat, Milinda Fernando, Stefan Henneking, and Omar Ghattas, *Fast And Scalable FFT-Based
GPU-Accelerated Algorithms for Block-Triangular Toeplitz Matrices With Application to Linear
Inverse Problems Governed by Autonomous Dynamical Systems* (`arXiv:2407.13066`):

1. **Discrete LTI impulse kernels and p2o maps**: `ltiKernel`, `ltiP2O`, and the
   direct-feedthrough extension `ltiFeedthroughP2O` (defined via `Matrix.blockLowerToeplitz`
   from `PaperLib.LinearAlgebra.Matrix.BlockToeplitzDFT.Basic`), with causality,
   shift-invariance, and transpose/adjoint formulas.
2. **Discrete-time trajectory equivalence**: exact agreement of `ltiP2O` and `ltiFeedthroughP2O`
   actions with `Matrix.controlTrajectory` for `u₀ = 0` and general `u₀`.
3. **Block triangularity, block Toeplitz, and SOTI Toeplitz structure**:
   `Matrix.IsBlockToeplitz`, `Matrix.IsBlockLowerTriangular`,
   `Matrix.IsLowerBlockTriangularBy` / `Matrix.IsUpperBlockTriangularBy`, and `Matrix.prodSwap`
   block identification with `Matrix.toeplitz` (`Matrix.IsToeplitz`).
4. **FLOP and storage complexity**: PDE solve, conventional inversion, p2o precomputation, storage,
   FFT matvec, and FFT inversion costs, benchmark evaluations, `> 1000×` matvec and `> 750×`
   inversion speedups, and parametric linear/quasi-linear comparison.
5. **Nontrivial and sharpness witnesses**: concrete `Fin 2 × Fin 2` LTI system and `Fin 3` LTV
   counterexample breaking `IsToeplitz`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2407_13066`:
- `ltiKernel`, `ltiP2O`, `ltiFeedthroughP2O` and evaluation/shift API.
- `mulVec_controlTrajectory_eq_add_mulVec_ltiP2O`,
  `mulVec_ltiP2O_eq_controlTrajectory_zero`, `mulVec_ltiFeedthroughP2O_eq_controlTrajectory`.
- `isBlockToeplitz_ltiP2O`, `isBlockLowerTriangular_ltiP2O`,
  `isBlockToeplitz_ltiFeedthroughP2O`, `isBlockLowerTriangular_ltiFeedthroughP2O`,
  `isLowerBlockTriangularBy_ltiP2O`, `isUpperBlockTriangularBy_ltiP2O_transpose`,
  `ltiP2O_transpose_apply`, `isLowerBlockTriangularBy_ltiFeedthroughP2O`,
  `isUpperBlockTriangularBy_ltiFeedthroughP2O_transpose`.
- `prodSwap_ltiP2O_block_eq_toeplitz`, `isToeplitz_prodSwap_ltiP2O_block`,
  `prodSwap_ltiFeedthroughP2O_block_eq_toeplitz`, `isToeplitz_prodSwap_ltiFeedthroughP2O_block`.
- `ltiPdeSolveFlops`, `ltiConventionalInvFlops`, `ltiPrecomputeFlops`, `ltiStorageBytes`,
  `ltiFFTMatvecFlops`, `ltiFFTInvFlops`, benchmarks, speedups, `lti_precompute_solve_count_savings`,
  `lti_benchmark_grid_params`, and `lti_complexity_parametric_comparison`.
- `exists_nontrivial_ltiP2O_witness`, `exists_timeVarying_not_isToeplitz_witness`.

## Source correspondence

- `background.tex`:
  - Section 2.1 (`sec:LinearTimeInvariantDynamicalSystem`, lines 11–137):
    discrete time-stepping (`eq:LTI-time-stepping`), and direct-feedthrough `N_t + 1` remark
    (line 135).
  - Section 2.2 (`sec:HessianMatvecforInverseProblems`, lines 139–210): adjoint p2o
    upper-triangularity and `Aᵀ` action (line 156); solve counts, grid parameters, PDE solve &
    conventional inversion FLOPs (lines 164, 175–203).
  - Section 2.3 (`sec:InverseProblemsInvolvingShiftInvariantSystems`, lines 212–259) and
    `conclusions.tex` (line 26): precompute solve savings (line
    221), storage, FFT matvec, FFT inversion FLOPs, benchmark counts, `1000×`/`750×` speedups, and
    asymptotic bounds.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_13066

open Matrix PaperLib.Matrix

/-! ### 1. Discrete LTI Kernels and Parameter-to-Observable (p2o) Maps -/

section LTIDefs

variable {R ι μ δ : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- Discrete-time LTI impulse-response kernel at lag `k : ℕ`: `B * A ^ k * C`, corresponding to
`F_{i,j} = B A^{i-j} C` for `u_{k+1} = A u_k + C m_k` and `d_{k+1} = B u_{k+1}`. -/
@[expose]
def ltiKernel (A : Matrix ι ι R) (B : Matrix δ ι R) (C : Matrix ι μ R) (k : ℕ) :
    Matrix δ μ R :=
  B * A ^ k * C

/-- Definitional expansion of `ltiKernel`. -/
theorem ltiKernel_def (A : Matrix ι ι R) (B : Matrix δ ι R) (C : Matrix ι μ R) (k : ℕ) :
    ltiKernel A B C k = B * A ^ k * C := rfl

/-- At lag `0`, `ltiKernel A B C 0` reduces to `B * C`. -/
@[simp, grind =]
theorem ltiKernel_zero (A : Matrix ι ι R) (B : Matrix δ ι R) (C : Matrix ι μ R) :
    ltiKernel A B C 0 = B * C := by simp [ltiKernel_def]

/-- One-step lag recursion for `ltiKernel`:
`ltiKernel A B C (k + 1) = ltiKernel A B (A * C) k`. -/
theorem ltiKernel_succ (A : Matrix ι ι R) (B : Matrix δ ι R) (C : Matrix ι μ R) (k : ℕ) :
    ltiKernel A B C (k + 1) = ltiKernel A B (A * C) k := by
  simp only [ltiKernel_def, pow_succ, Matrix.mul_assoc]

/-- Transpose duality for `ltiKernel`:
`(ltiKernel A B C k)ᵀ = ltiKernel Aᵀ Cᵀ Bᵀ k`. -/
@[simp]
theorem ltiKernel_transpose (A : Matrix ι ι R) (B : Matrix δ ι R) (C : Matrix ι μ R) (k : ℕ) :
    (ltiKernel A B C k)ᵀ = ltiKernel Aᵀ Cᵀ Bᵀ k := by
  simp [ltiKernel_def, Matrix.transpose_mul, Matrix.transpose_pow, Matrix.mul_assoc]

/-- The discrete parameter-to-observable (p2o) operator `F : Matrix (Fin N_t × δ) (Fin N_t × μ) R`
of a linear time-invariant system over `N_t` time steps, defined via `Matrix.blockLowerToeplitz` on
the impulse kernel `k ↦ ltiKernel A B C k.1`. -/
@[expose]
def ltiP2O (N_t : ℕ) (A : Matrix ι ι R) (B : Matrix δ ι R) (C : Matrix ι μ R) :
    Matrix (Fin N_t × δ) (Fin N_t × μ) R :=
  Matrix.blockLowerToeplitz fun k : Fin N_t ↦ ltiKernel A B C k.1

/-- Definitional expansion of `ltiP2O`. -/
theorem ltiP2O_def (N_t : ℕ) (A : Matrix ι ι R) (B : Matrix δ ι R) (C : Matrix ι μ R) :
    ltiP2O N_t A B C = Matrix.blockLowerToeplitz fun k : Fin N_t ↦ ltiKernel A B C k.1 := rfl

/-- Entrywise evaluation of `ltiP2O`. -/
@[simp, grind =]
theorem ltiP2O_apply (N_t : ℕ) (A : Matrix ι ι R) (B : Matrix δ ι R) (C : Matrix ι μ R)
    (p : Fin N_t × δ) (q : Fin N_t × μ) :
    ltiP2O N_t A B C p q =
      if q.1 ≤ p.1 then ltiKernel A B C (p.1.1 - q.1.1) p.2 q.2 else 0 := by
  rw [ltiP2O_def, Matrix.blockLowerToeplitz_def, Matrix.of_apply]
  by_cases h : q.1 ≤ p.1
  · have hp : p.1.1 < N_t := p.1.isLt
    have hq : q.1.1 ≤ p.1.1 := h
    have hsub : ((p.1 - q.1 : Fin N_t) : ℕ) = p.1.1 - q.1.1 := by
      rw [Fin.val_sub, show N_t - q.1.1 + p.1.1 = (p.1.1 - q.1.1) + N_t by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    simp [hq, h, hsub]
  · have hq : ¬ (q.1.1 ≤ p.1.1) := h
    simp [hq, h]

/-- Time causality: strictly upper-triangular blocks (`p.1 < q.1`) of `ltiP2O` vanish. -/
theorem ltiP2O_eq_zero_of_lt {N_t : ℕ} {A : Matrix ι ι R} {B : Matrix δ ι R} {C : Matrix ι μ R}
    {p : Fin N_t × δ} {q : Fin N_t × μ} (hlt : p.1 < q.1) :
    ltiP2O N_t A B C p q = 0 := by simp [ltiP2O_apply, not_le.mpr hlt]

/-- Causal block evaluation: for `q.1 ≤ p.1`, `ltiP2O` evaluates to `ltiKernel` at lag
`p.1.1 - q.1.1`. -/
theorem ltiP2O_apply_of_le {N_t : ℕ} {A : Matrix ι ι R} {B : Matrix δ ι R} {C : Matrix ι μ R}
    {p : Fin N_t × δ} {q : Fin N_t × μ} (hle : q.1 ≤ p.1) :
    ltiP2O N_t A B C p q = ltiKernel A B C (p.1.1 - q.1.1) p.2 q.2 := by simp [ltiP2O_apply, hle]

/-- Diagonal kernel equality on causal blocks (`j'.1 ≤ i'.1`) having equal lag
`(i'.1 : ℤ) - j'.1 = (i.1 : ℤ) - j.1`. -/
theorem ltiP2O_eq_diag_of_le {N_t : ℕ} (A : Matrix ι ι R) (B : Matrix δ ι R) (C : Matrix ι μ R)
    {i j i' j' : Fin N_t} (hle' : j'.1 ≤ i'.1)
    (hdiff : (i'.1 : ℤ) - (j'.1 : ℤ) = (i.1 : ℤ) - (j.1 : ℤ)) (a : δ) (b : μ) :
    ltiP2O N_t A B C (i', a) (j', b) = ltiKernel A B C (i.1 - j.1) a b := by
  rw [ltiP2O_apply_of_le (Fin.le_def.mpr hle')]
  dsimp only
  have hnat : i'.1 - j'.1 = i.1 - j.1 := by omega
  rw [hnat]

/-- Shift invariance of `ltiP2O`: blocks at time pairs with equal difference
`(i'.1 : ℤ) - j'.1 = (i.1 : ℤ) - j.1` are identical. -/
theorem ltiP2O_sub_shift {N_t : ℕ} (A : Matrix ι ι R) (B : Matrix δ ι R) (C : Matrix ι μ R)
    {i j i' j' : Fin N_t} (hdiff : (i'.1 : ℤ) - (j'.1 : ℤ) = (i.1 : ℤ) - (j.1 : ℤ))
    (a : δ) (b : μ) :
    ltiP2O N_t A B C (i', a) (j', b) = ltiP2O N_t A B C (i, a) (j, b) := by
  by_cases hle : j.1 ≤ i.1
  · have hle' : j'.1 ≤ i'.1 := by omega
    rw [ltiP2O_eq_diag_of_le A B C hle' hdiff, ltiP2O_apply_of_le (Fin.le_def.mpr hle)]
  · have hlt : i < j := Fin.lt_def.mpr (Nat.lt_of_not_le hle)
    have hlt' : i' < j' := Fin.lt_def.mpr (by omega)
    rw [ltiP2O_eq_zero_of_lt hlt', ltiP2O_eq_zero_of_lt hlt]

/-- Direct-feedthrough extension `d_k = B u_k + D m_k` of `ltiP2O` over `N_t + 1` time
indices `0, 1, ..., N_t`: defined via `Matrix.blockLowerToeplitz` with lag `0` equal to `D` and
lag `k ≥ 1` equal to `B * A ^ (k - 1) * C`. -/
@[expose]
def ltiFeedthroughP2O (N_t : ℕ) (A : Matrix ι ι R) (B : Matrix δ ι R) (C : Matrix ι μ R)
    (D : Matrix δ μ R) : Matrix (Fin (N_t + 1) × δ) (Fin (N_t + 1) × μ) R :=
  Matrix.blockLowerToeplitz fun k : Fin (N_t + 1) ↦
    if k.1 = 0 then D else ltiKernel A B C (k.1 - 1)

/-- Definitional expansion of `ltiFeedthroughP2O`. -/
theorem ltiFeedthroughP2O_def (N_t : ℕ) (A : Matrix ι ι R) (B : Matrix δ ι R) (C : Matrix ι μ R)
    (D : Matrix δ μ R) :
    ltiFeedthroughP2O N_t A B C D =
      Matrix.blockLowerToeplitz fun k : Fin (N_t + 1) ↦
        if k.1 = 0 then D else ltiKernel A B C (k.1 - 1) := rfl

/-- Entrywise evaluation of `ltiFeedthroughP2O`. -/
@[simp, grind =]
theorem ltiFeedthroughP2O_apply (N_t : ℕ) (A : Matrix ι ι R) (B : Matrix δ ι R) (C : Matrix ι μ R)
    (D : Matrix δ μ R) (p : Fin (N_t + 1) × δ) (q : Fin (N_t + 1) × μ) :
    ltiFeedthroughP2O N_t A B C D p q =
      if p.1 = q.1 then D p.2 q.2
      else if q.1 < p.1 then ltiKernel A B C (p.1.1 - q.1.1 - 1) p.2 q.2
      else 0 := by
  rw [ltiFeedthroughP2O_def, Matrix.blockLowerToeplitz_def, Matrix.of_apply]
  rcases lt_trichotomy q.1 p.1 with hlt | heq | hgt
  · have hp : p.1.1 < N_t + 1 := p.1.isLt
    have hq : q.1.1 < p.1.1 := hlt
    have hne : p.1 ≠ q.1 := ne_of_gt hlt
    have hle : q.1.1 ≤ p.1.1 := hq.le
    have hsub : ((p.1 - q.1 : Fin (N_t + 1)) : ℕ) = p.1.1 - q.1.1 := by
      rw [Fin.val_sub, show N_t + 1 - q.1.1 + p.1.1 = (p.1.1 - q.1.1) + (N_t + 1) by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hsub0 : p.1.1 - q.1.1 ≠ 0 := by omega
    simp [hle, hne, hlt, hsub, hsub0]
  · simp [heq]
  · have hle : ¬ (q.1.1 ≤ p.1.1) := not_le.mpr hgt
    simp [hle, ne_of_lt hgt, not_lt.mpr hgt.le]

/-- Diagonal block (`p.1 = q.1`) evaluation of `ltiFeedthroughP2O`. -/
theorem ltiFeedthroughP2O_diag {N_t : ℕ} {A : Matrix ι ι R} {B : Matrix δ ι R}
    {C : Matrix ι μ R} {D : Matrix δ μ R} {p : Fin (N_t + 1) × δ} {q : Fin (N_t + 1) × μ}
    (heq : p.1 = q.1) :
    ltiFeedthroughP2O N_t A B C D p q = D p.2 q.2 := by simp [ltiFeedthroughP2O_apply, heq]

/-- Strictly lower causal block (`q.1 < p.1`) evaluation of `ltiFeedthroughP2O`. -/
theorem ltiFeedthroughP2O_apply_of_lt {N_t : ℕ} {A : Matrix ι ι R} {B : Matrix δ ι R}
    {C : Matrix ι μ R} {D : Matrix δ μ R} {p : Fin (N_t + 1) × δ} {q : Fin (N_t + 1) × μ}
    (hlt : q.1 < p.1) :
    ltiFeedthroughP2O N_t A B C D p q = ltiKernel A B C (p.1.1 - q.1.1 - 1) p.2 q.2 := by
  simp [ltiFeedthroughP2O_apply, ne_of_gt hlt, hlt]

/-- Strictly upper block (`p.1 < q.1`) vanishing of `ltiFeedthroughP2O`. -/
theorem ltiFeedthroughP2O_eq_zero_of_lt {N_t : ℕ} {A : Matrix ι ι R} {B : Matrix δ ι R}
    {C : Matrix ι μ R} {D : Matrix δ μ R} {p : Fin (N_t + 1) × δ} {q : Fin (N_t + 1) × μ}
    (hlt : p.1 < q.1) :
    ltiFeedthroughP2O N_t A B C D p q = 0 := by
  simp [ltiFeedthroughP2O_apply, ne_of_lt hlt, not_lt.mpr hlt.le]

end LTIDefs

/-! ### 2. Equivalence with Recursive Discrete-Time LTI Trajectories -/

section TrajectoryEquiv

variable {R ι μ δ : Type*} [Fintype ι] [DecidableEq ι] [Fintype μ] [CommRing R]

private lemma sum_fin_ite_lt_nat {M : Type*} [AddCommMonoid M] {N_t m : ℕ} (hm : m ≤ N_t)
    (f : ℕ → M) :
    (∑ j : Fin N_t, if j.1 < m then f j.1 else 0) = ∑ j ∈ Finset.range m, f j := by
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ if j < m then f j else 0),
    ← Finset.sum_range_add_sum_Ico _ hm]
  have h1 : (∑ j ∈ Finset.range m, if j < m then f j else 0) = ∑ j ∈ Finset.range m, f j :=
    Finset.sum_congr rfl fun j hj ↦ by simp [Finset.mem_range.mp hj]
  have h2 : (∑ j ∈ Finset.Ico m N_t, if j < m then f j else 0) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by simp [not_lt.mpr (Finset.mem_Ico.mp hj).1]
  rw [h1, h2, add_zero]

/-- **General initial-state LTI trajectory equivalence**: for any initial state `u₀`, parameter
vector `m : Fin N_t × μ → R`, and zero-extended input sequence `uExt`, the observation
`B *ᵥ controlTrajectory A C u₀ uExt (k.1 + 1)` splits into the free response `(B * A^(k.1+1)) *ᵥ u₀`
plus the p2o forced response `(ltiP2O N_t A B C *ᵥ m) (k, ·)`. -/
theorem mulVec_controlTrajectory_eq_add_mulVec_ltiP2O (N_t : ℕ) (A : Matrix ι ι R)
    (B : Matrix δ ι R) (C : Matrix ι μ R) (u₀ : ι → R) (m : Fin N_t × μ → R) (k : Fin N_t) :
    B *ᵥ Matrix.controlTrajectory A C u₀
        (fun j b ↦ if hj : j < N_t then m (⟨j, hj⟩, b) else 0) (k.1 + 1) =
      (B * A ^ (k.1 + 1)) *ᵥ u₀ + fun a ↦ (ltiP2O N_t A B C *ᵥ m) (k, a) := by
  let uExt : ℕ → μ → R := fun j b ↦ if hj : j < N_t then m (⟨j, hj⟩, b) else 0
  rw [Matrix.controlTrajectory_eq_pow_add_sum, mulVec_add, mulVec_mulVec]
  congr 1
  ext a
  have hsum : (B *ᵥ ∑ j ∈ Finset.range (k.1 + 1), (A ^ (k.1 + 1 - 1 - j) * C) *ᵥ uExt j) a =
      ∑ j ∈ Finset.range (k.1 + 1), ((B * A ^ (k.1 - j) * C) *ᵥ uExt j) a := by
    rw [show B *ᵥ ∑ j ∈ Finset.range (k.1 + 1), (A ^ (k.1 + 1 - 1 - j) * C) *ᵥ uExt j =
        ∑ j ∈ Finset.range (k.1 + 1), B *ᵥ ((A ^ (k.1 + 1 - 1 - j) * C) *ᵥ uExt j) from
      map_sum B.mulVecLin _ _, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mulVec_mulVec, Matrix.mul_assoc, Nat.add_sub_cancel]
  rw [hsum]
  have hp2o : (ltiP2O N_t A B C *ᵥ m) (k, a) =
      ∑ j : Fin N_t, if j.1 < k.1 + 1 then (ltiKernel A B C (k.1 - j.1) *ᵥ uExt j.1) a else 0 := by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hu : (fun b ↦ m (j, b)) = uExt j.1 := funext fun b ↦ by
      simp only [uExt, j.isLt, ↓reduceDIte]
    by_cases hj : j ≤ k
    · have hj' : j.1 < k.1 + 1 := Nat.lt_succ_of_le hj
      simp only [hj', ↓reduceIte, ltiP2O_apply, hj, ← hu, Matrix.mulVec, dotProduct]
    · have hj' : ¬ j.1 < k.1 + 1 := fun h ↦ hj (Nat.lt_succ_iff.mp h)
      simp only [hj', ↓reduceIte, ltiP2O_apply, hj, zero_mul, Finset.sum_const_zero]
  rw [hp2o, sum_fin_ite_lt_nat k.isLt (fun j ↦ (ltiKernel A B C (k.1 - j) *ᵥ uExt j) a)]
  simp only [ltiKernel_def]

/-- **Homogeneous LTI trajectory equivalence**: starting from `u₀ = 0`, the `k`-th block of
`ltiP2O N_t A B C *ᵥ m` equals `B *ᵥ Matrix.controlTrajectory A C 0 uExt (k.1 + 1)`. -/
theorem mulVec_ltiP2O_eq_controlTrajectory_zero (N_t : ℕ) (A : Matrix ι ι R) (B : Matrix δ ι R)
    (C : Matrix ι μ R) (m : Fin N_t × μ → R) (k : Fin N_t) :
    (fun a ↦ (ltiP2O N_t A B C *ᵥ m) (k, a)) =
      B *ᵥ Matrix.controlTrajectory A C 0
        (fun j b ↦ if hj : j < N_t then m (⟨j, hj⟩, b) else 0) (k.1 + 1) := by
  have h := mulVec_controlTrajectory_eq_add_mulVec_ltiP2O N_t A B C 0 m k
  simpa only [mulVec_zero, zero_add] using h.symm

/-- **Direct-feedthrough LTI trajectory equivalence**: for `d_k = B u_k + D m_k` over
`k ∈ Fin (N_t + 1)` with `u₀ = 0`, `ltiFeedthroughP2O N_t A B C D *ᵥ m` agrees blockwise with
`B *ᵥ Matrix.controlTrajectory A C 0 uExt k.1 + D *ᵥ (fun b ↦ m (k, b))`. -/
theorem mulVec_ltiFeedthroughP2O_eq_controlTrajectory (N_t : ℕ) (A : Matrix ι ι R)
    (B : Matrix δ ι R) (C : Matrix ι μ R) (D : Matrix δ μ R) (m : Fin (N_t + 1) × μ → R)
    (k : Fin (N_t + 1)) :
    (fun a ↦ (ltiFeedthroughP2O N_t A B C D *ᵥ m) (k, a)) =
      B *ᵥ Matrix.controlTrajectory A C 0
        (fun j b ↦ if hj : j < N_t + 1 then m (⟨j, hj⟩, b) else 0) k.1 +
        D *ᵥ fun b ↦ m (k, b) := by
  let uExt : ℕ → μ → R := fun j b ↦ if hj : j < N_t + 1 then m (⟨j, hj⟩, b) else 0
  ext a
  rw [Pi.add_apply, Matrix.controlTrajectory_eq_pow_add_sum, mulVec_add]
  simp only [mulVec_zero, zero_add]
  have hsum : (B *ᵥ ∑ j ∈ Finset.range k.1, (A ^ (k.1 - 1 - j) * C) *ᵥ uExt j) a =
      ∑ j ∈ Finset.range k.1, ((B * A ^ (k.1 - j - 1) * C) *ᵥ uExt j) a := by
    rw [show B *ᵥ ∑ j ∈ Finset.range k.1, (A ^ (k.1 - 1 - j) * C) *ᵥ uExt j =
        ∑ j ∈ Finset.range k.1, B *ᵥ ((A ^ (k.1 - 1 - j) * C) *ᵥ uExt j) from
      map_sum B.mulVecLin _ _, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mulVec_mulVec, Matrix.mul_assoc, Nat.sub_right_comm]
  rw [hsum]
  have hsplit : (ltiFeedthroughP2O N_t A B C D *ᵥ m) (k, a) =
      (∑ j : Fin (N_t + 1),
        if j.1 < k.1 then (ltiKernel A B C (k.1 - j.1 - 1) *ᵥ uExt j.1) a else 0) +
        (D *ᵥ fun b ↦ m (k, b)) a := by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    have hdiag : ∀ j : Fin (N_t + 1),
        (∑ b : μ, ltiFeedthroughP2O N_t A B C D (k, a) (j, b) * m (j, b)) =
        (if k = j then (D *ᵥ fun b ↦ m (j, b)) a else 0) +
        (if j.1 < k.1 then (ltiKernel A B C (k.1 - j.1 - 1) *ᵥ uExt j.1) a else 0) := by
      intro j
      have hu : (fun b ↦ m (j, b)) = uExt j.1 := funext fun b ↦ by
        simp only [uExt, j.isLt, ↓reduceDIte]
      rcases lt_trichotomy j k with hlt | rfl | hgt
      · simp [ne_of_gt hlt, hlt, Fin.lt_def.mp hlt, ← hu, Matrix.mulVec, dotProduct]
      · simp [Matrix.mulVec, dotProduct]
      · simp [ne_of_lt hgt, not_lt.mpr hgt.le, show ¬ j.1 < k.1 from not_lt.mpr hgt.le]
    simp_rw [hdiag, Finset.sum_add_distrib]
    rw [Finset.sum_ite_eq Finset.univ k (fun j ↦ (D *ᵥ fun b ↦ m (j, b)) a)]
    simp [add_comm]
  rw [hsplit, sum_fin_ite_lt_nat (Nat.le_of_lt k.isLt)
    (fun j ↦ (ltiKernel A B C (k.1 - j - 1) *ᵥ uExt j) a)]
  simp only [ltiKernel_def]

end TrajectoryEquiv

/-! ### 3. Block Triangularity, Block Toeplitz, and SOTI Toeplitz Structure -/

section Structure

variable {R ι μ δ : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- `ltiP2O N_t A B C` is block Toeplitz (`Matrix.IsBlockToeplitz`). -/
theorem isBlockToeplitz_ltiP2O (N_t : ℕ) (A : Matrix ι ι R) (B : Matrix δ ι R)
    (C : Matrix ι μ R) :
    (ltiP2O N_t A B C).IsBlockToeplitz :=
  Matrix.isBlockToeplitz_blockLowerToeplitz _

/-- `ltiP2O N_t A B C` is block lower-triangular (`Matrix.IsBlockLowerTriangular`). -/
theorem isBlockLowerTriangular_ltiP2O (N_t : ℕ) (A : Matrix ι ι R) (B : Matrix δ ι R)
    (C : Matrix ι μ R) :
    (ltiP2O N_t A B C).IsBlockLowerTriangular :=
  Matrix.isBlockLowerTriangular_blockLowerToeplitz _

/-- `ltiFeedthroughP2O N_t A B C D` is block Toeplitz (`Matrix.IsBlockToeplitz`). -/
theorem isBlockToeplitz_ltiFeedthroughP2O (N_t : ℕ) (A : Matrix ι ι R) (B : Matrix δ ι R)
    (C : Matrix ι μ R) (D : Matrix δ μ R) :
    (ltiFeedthroughP2O N_t A B C D).IsBlockToeplitz :=
  Matrix.isBlockToeplitz_blockLowerToeplitz _

/-- `ltiFeedthroughP2O N_t A B C D` is block lower-triangular (`Matrix.IsBlockLowerTriangular`). -/
theorem isBlockLowerTriangular_ltiFeedthroughP2O (N_t : ℕ) (A : Matrix ι ι R) (B : Matrix δ ι R)
    (C : Matrix ι μ R) (D : Matrix δ μ R) :
    (ltiFeedthroughP2O N_t A B C D).IsBlockLowerTriangular :=
  Matrix.isBlockLowerTriangular_blockLowerToeplitz _

/-- Time causality: `ltiP2O` is lower block-triangular with respect to the time index. -/
theorem isLowerBlockTriangularBy_ltiP2O (N_t : ℕ) (A : Matrix ι ι R) (B : Matrix δ ι R)
    (C : Matrix ι μ R) :
    (ltiP2O N_t A B C).IsLowerBlockTriangularBy Prod.fst Prod.fst :=
  fun _ _ hpq ↦ ltiP2O_eq_zero_of_lt hpq

/-- Adjoint causality: `(ltiP2O N_t A B C)ᵀ` is upper block-triangular with respect to the
time index. -/
theorem isUpperBlockTriangularBy_ltiP2O_transpose (N_t : ℕ) (A : Matrix ι ι R) (B : Matrix δ ι R)
    (C : Matrix ι μ R) :
    (ltiP2O N_t A B C)ᵀ.IsUpperBlockTriangularBy Prod.fst Prod.fst :=
  isUpperBlockTriangularBy_transpose_iff.mpr (isLowerBlockTriangularBy_ltiP2O N_t A B C)

/-- Entrywise evaluation of the transpose/adjoint p2o map `(ltiP2O N_t A B C)ᵀ`: for `i ≤ j`
(block row `i`, block column `j`), the entry equals `(Cᵀ * (Aᵀ) ^ (j.1 - i.1) * Bᵀ) b a`, and
for `j < i` it vanishes. -/
theorem ltiP2O_transpose_apply (N_t : ℕ) (A : Matrix ι ι R) (B : Matrix δ ι R) (C : Matrix ι μ R)
    (i j : Fin N_t) (b : μ) (a : δ) :
    (ltiP2O N_t A B C)ᵀ (i, b) (j, a) =
      if i ≤ j then (Cᵀ * (Aᵀ) ^ (j.1 - i.1) * Bᵀ) b a else 0 := by
  rw [Matrix.transpose_apply, ltiP2O_apply]
  dsimp only
  by_cases hij : i ≤ j
  · simp only [hij, ↓reduceIte]
    rw [← Matrix.transpose_apply (ltiKernel A B C (j.1 - i.1)) b a, ltiKernel_transpose,
      ltiKernel_def]
  · simp only [hij, ↓reduceIte]

/-- Causal block evaluation of `(ltiP2O N_t A B C)ᵀ` for `i ≤ j`. -/
theorem ltiP2O_transpose_apply_of_le {N_t : ℕ} (A : Matrix ι ι R) (B : Matrix δ ι R)
    (C : Matrix ι μ R) {i j : Fin N_t} (hij : i ≤ j) (b : μ) (a : δ) :
    (ltiP2O N_t A B C)ᵀ (i, b) (j, a) = (Cᵀ * (Aᵀ) ^ (j.1 - i.1) * Bᵀ) b a := by
  rw [ltiP2O_transpose_apply]; simp [hij]

/-- Direct-feedthrough `ltiFeedthroughP2O` is lower block-triangular with respect to the
time index. -/
theorem isLowerBlockTriangularBy_ltiFeedthroughP2O (N_t : ℕ) (A : Matrix ι ι R)
    (B : Matrix δ ι R) (C : Matrix ι μ R) (D : Matrix δ μ R) :
    (ltiFeedthroughP2O N_t A B C D).IsLowerBlockTriangularBy Prod.fst Prod.fst :=
  fun _ _ hpq ↦ ltiFeedthroughP2O_eq_zero_of_lt hpq

/-- Transpose `(ltiFeedthroughP2O N_t A B C D)ᵀ` is upper block-triangular with respect to
the time index. -/
theorem isUpperBlockTriangularBy_ltiFeedthroughP2O_transpose (N_t : ℕ) (A : Matrix ι ι R)
    (B : Matrix δ ι R) (C : Matrix ι μ R) (D : Matrix δ μ R) :
    (ltiFeedthroughP2O N_t A B C D)ᵀ.IsUpperBlockTriangularBy Prod.fst Prod.fst :=
  isUpperBlockTriangularBy_transpose_iff.mpr
    (isLowerBlockTriangularBy_ltiFeedthroughP2O N_t A B C D)

/-- **SOTI Toeplitz block theorem**: after `Matrix.prodSwap` reorders TOSI coordinates into SOTI
coordinates, every spatial `(a, b)` block of `prodSwap (ltiP2O N_t A B C)` equals
`Matrix.toeplitz N_t` generated by the guarded causal kernel
`t ↦ if h : 0 ≤ -t then ltiKernel A B C (-t).toNat a b else 0`. -/
theorem prodSwap_ltiP2O_block_eq_toeplitz (N_t : ℕ) (A : Matrix ι ι R) (B : Matrix δ ι R)
    (C : Matrix ι μ R) (a : δ) (b : μ) :
    (Matrix.of fun i j : Fin N_t ↦ prodSwap (ltiP2O N_t A B C) (a, i) (b, j)) =
      Matrix.toeplitz N_t
        (fun t ↦ if _ : 0 ≤ -t then ltiKernel A B C (-t).toNat a b else 0) := by
  ext i j
  simp only [Matrix.of_apply, prodSwap_apply, ltiP2O_apply, Matrix.toeplitz_apply]
  by_cases hji : j ≤ i
  · have hnonneg : (0 : ℤ) ≤ -((j : ℤ) - (i : ℤ)) := by have : j.1 ≤ i.1 := hji; omega
    have hnat : (-((j : ℤ) - (i : ℤ))).toNat = i.1 - j.1 := by have : j.1 ≤ i.1 := hji; omega
    simp only [hji, ↓reduceIte, hnonneg, ↓reduceDIte, hnat]
  · have hneg : ¬ (0 : ℤ) ≤ -((j : ℤ) - (i : ℤ)) := by have : i.1 < j.1 := not_le.mp hji; omega
    simp only [hji, ↓reduceIte, hneg, ↓reduceDIte]

/-- Every spatial `(a, b)` block of `Matrix.prodSwap (ltiP2O N_t A B C)` is a Toeplitz matrix. -/
theorem isToeplitz_prodSwap_ltiP2O_block (N_t : ℕ) (A : Matrix ι ι R) (B : Matrix δ ι R)
    (C : Matrix ι μ R) (a : δ) (b : μ) :
    (Matrix.of fun i j : Fin N_t ↦ prodSwap (ltiP2O N_t A B C) (a, i) (b, j)).IsToeplitz := by
  rw [prodSwap_ltiP2O_block_eq_toeplitz]
  exact isToeplitz_toeplitz N_t _

/-- **SOTI Toeplitz block theorem (direct feedthrough)**: every spatial `(a, b)` block of
`Matrix.prodSwap (ltiFeedthroughP2O N_t A B C D)` equals `Matrix.toeplitz (N_t + 1)` with lag-`0`
entry `D a b` and strictly causal lag entry `ltiKernel A B C (-t - 1).toNat a b` guarded by
`0 ≤ -t - 1`. -/
theorem prodSwap_ltiFeedthroughP2O_block_eq_toeplitz (N_t : ℕ) (A : Matrix ι ι R)
    (B : Matrix δ ι R) (C : Matrix ι μ R) (D : Matrix δ μ R) (a : δ) (b : μ) :
    (Matrix.of fun i j : Fin (N_t + 1) ↦
        prodSwap (ltiFeedthroughP2O N_t A B C D) (a, i) (b, j)) =
      Matrix.toeplitz (N_t + 1)
        (fun t ↦ if t = 0 then D a b
          else if _ : 0 ≤ -t - 1 then ltiKernel A B C (-t - 1).toNat a b else 0) := by
  ext i j
  simp only [Matrix.of_apply, prodSwap_apply, ltiFeedthroughP2O_apply, Matrix.toeplitz_apply]
  rcases lt_trichotomy j i with hji | rfl | hij
  · have hne : i ≠ j := ne_of_gt hji
    have htz : (j : ℤ) - (i : ℤ) ≠ 0 := by have : j.1 < i.1 := hji; omega
    have hnonneg : (0 : ℤ) ≤ -((j : ℤ) - (i : ℤ)) - 1 := by have : j.1 < i.1 := hji; omega
    have hnat : (-((j : ℤ) - (i : ℤ)) - 1).toNat = i.1 - j.1 - 1 := by
      have : j.1 < i.1 := hji; omega
    simp only [hne, ↓reduceIte, hji, htz, hnonneg, ↓reduceDIte, hnat]
  · simp
  · have hne : i ≠ j := ne_of_lt hij
    have hnot : ¬ j < i := not_lt.mpr hij.le
    have htz : (j : ℤ) - (i : ℤ) ≠ 0 := by have : i.1 < j.1 := hij; omega
    have hneg : ¬ (0 : ℤ) ≤ -((j : ℤ) - (i : ℤ)) - 1 := by have : i.1 < j.1 := hij; omega
    simp only [hne, ↓reduceIte, hnot, htz, hneg, ↓reduceDIte]

/-- Every spatial `(a, b)` block of `Matrix.prodSwap (ltiFeedthroughP2O N_t A B C D)` is a
Toeplitz matrix. -/
theorem isToeplitz_prodSwap_ltiFeedthroughP2O_block (N_t : ℕ) (A : Matrix ι ι R)
    (B : Matrix δ ι R) (C : Matrix ι μ R) (D : Matrix δ μ R) (a : δ) (b : μ) :
    (Matrix.of fun i j : Fin (N_t + 1) ↦
      prodSwap (ltiFeedthroughP2O N_t A B C D) (a, i) (b, j)).IsToeplitz := by
  rw [prodSwap_ltiFeedthroughP2O_block_eq_toeplitz]
  exact isToeplitz_toeplitz (N_t + 1) _

end Structure

/-! ### 4. FLOP and Storage Complexity Analysis (Sections 2.2–2.3) -/

section Complexity

/-- Approximate FLOP count for one forward or adjoint PDE solve using an RK4 27-point stencil
discretization with `N_u` state DOFs over `N_t` time steps: `324 * N_u * N_t`. -/
@[expose]
def ltiPdeSolveFlops (N_u N_t : ℕ) : ℕ :=
  324 * N_u * N_t

/-- Definitional formula for `ltiPdeSolveFlops`. -/
theorem ltiPdeSolveFlops_def (N_u N_t : ℕ) :
    ltiPdeSolveFlops N_u N_t = 324 * N_u * N_t := rfl

/-- Total FLOP count for solving the inverse problem conventionally via `r` Hessian matvecs,
where each Hessian matvec performs one forward and one adjoint PDE solve:
`2 * r * ltiPdeSolveFlops N_u N_t`. -/
@[expose]
def ltiConventionalInvFlops (r N_u N_t : ℕ) : ℕ :=
  2 * r * ltiPdeSolveFlops N_u N_t

/-- Definitional formula for `ltiConventionalInvFlops`. -/
theorem ltiConventionalInvFlops_def (r N_u N_t : ℕ) :
    ltiConventionalInvFlops r N_u N_t = 2 * r * ltiPdeSolveFlops N_u N_t := rfl

/-- One-time precomputation FLOP count for forming the compact p2o operator via `N_d` adjoint
PDE solves: `N_d * ltiPdeSolveFlops N_u N_t`. -/
@[expose]
def ltiPrecomputeFlops (N_d N_u N_t : ℕ) : ℕ :=
  N_d * ltiPdeSolveFlops N_u N_t

/-- Definitional formula for `ltiPrecomputeFlops`. -/
theorem ltiPrecomputeFlops_def (N_d N_u N_t : ℕ) :
    ltiPrecomputeFlops N_d N_u N_t = N_d * ltiPdeSolveFlops N_u N_t := rfl

/-- Double-precision storage requirement (in bytes) for compactly storing the p2o blocks as
`N_d` vectors of length `N_m * N_t`: `8 * N_d * N_m * N_t`. -/
@[expose]
def ltiStorageBytes (N_d N_m N_t : ℕ) : ℕ :=
  8 * N_d * N_m * N_t

/-- Definitional formula for `ltiStorageBytes`. -/
theorem ltiStorageBytes_def (N_d N_m N_t : ℕ) :
    ltiStorageBytes N_d N_m N_t = 8 * N_d * N_m * N_t := rfl

/-- Approximate FLOP count for one FFT-accelerated p2o or adjoint p2o matvec (complex SBGEMV
dominated: 6 multiplications + 2 additions = 8 FLOPs per entry): `8 * N_d * N_m * N_t`. -/
@[expose]
def ltiFFTMatvecFlops (N_d N_m N_t : ℕ) : ℕ :=
  8 * N_d * N_m * N_t

/-- Definitional formula for `ltiFFTMatvecFlops`. -/
theorem ltiFFTMatvecFlops_def (N_d N_m N_t : ℕ) :
    ltiFFTMatvecFlops N_d N_m N_t = 8 * N_d * N_m * N_t := rfl

/-- Total FLOP count for solving the inverse problem via `N_d` adjoint precomputation solves
followed by `r` Hessian matvecs (`2 * r` FFT-accelerated forward/adjoint p2o applications):
`ltiPrecomputeFlops N_d N_u N_t + 2 * r * ltiFFTMatvecFlops N_d N_m N_t`. -/
@[expose]
def ltiFFTInvFlops (r N_d N_m N_u N_t : ℕ) : ℕ :=
  ltiPrecomputeFlops N_d N_u N_t + 2 * r * ltiFFTMatvecFlops N_d N_m N_t

/-- Definitional formula for `ltiFFTInvFlops`. -/
theorem ltiFFTInvFlops_def (r N_d N_m N_u N_t : ℕ) :
    ltiFFTInvFlops r N_d N_m N_u N_t =
      ltiPrecomputeFlops N_d N_u N_t + 2 * r * ltiFFTMatvecFlops N_d N_m N_t := rfl

/-- Benchmark PDE solve FLOP count (`N_g = 10^9`, `N_u = 3 * 10^9`, `N_t = 10^4`):
`9.72 * 10^15` FLOPs (`9.72` petaFLOPs). -/
theorem ltiPdeSolveFlops_benchmark :
    ltiPdeSolveFlops (3 * 10 ^ 9) (10 ^ 4) = 972 * 10 ^ 13 := by
  rw [ltiPdeSolveFlops_def]; norm_num

/-- Benchmark conventional inverse-problem FLOP count (`r = 10^5`):
`1.944 * 10^21` FLOPs (`1944` exaFLOPs). -/
theorem ltiConventionalInvFlops_benchmark :
    ltiConventionalInvFlops (10 ^ 5) (3 * 10 ^ 9) (10 ^ 4) = 1944 * 10 ^ 18 := by
  rw [ltiConventionalInvFlops_def, ltiPdeSolveFlops_benchmark]; norm_num

/-- Benchmark one-time p2o precomputation FLOP count (`N_d = 10^2`):
`9.72 * 10^17` FLOPs (`972` petaFLOPs). -/
theorem ltiPrecomputeFlops_benchmark :
    ltiPrecomputeFlops (10 ^ 2) (3 * 10 ^ 9) (10 ^ 4) = 972 * 10 ^ 15 := by
  rw [ltiPrecomputeFlops_def, ltiPdeSolveFlops_benchmark]; norm_num

/-- Benchmark compact p2o storage (`N_d = 10^2`, `N_m = 10^6`, `N_t = 10^4`):
`8 * 10^12` bytes (`8` TB). -/
theorem ltiStorageBytes_benchmark :
    ltiStorageBytes (10 ^ 2) (10 ^ 6) (10 ^ 4) = 8 * 10 ^ 12 := by
  rw [ltiStorageBytes_def]; norm_num

/-- Benchmark FFT-accelerated p2o matvec FLOP count: `8 * 10^12` FLOPs (`8` teraFLOPs). -/
theorem ltiFFTMatvecFlops_benchmark :
    ltiFFTMatvecFlops (10 ^ 2) (10 ^ 6) (10 ^ 4) = 8 * 10 ^ 12 := by
  rw [ltiFFTMatvecFlops_def]; norm_num

/-- Benchmark total FFT-accelerated inverse-problem FLOP count:
`2.572 * 10^18` FLOPs (`2.572` exaFLOPs). -/
theorem ltiFFTInvFlops_benchmark :
    ltiFFTInvFlops (10 ^ 5) (10 ^ 2) (10 ^ 6) (3 * 10 ^ 9) (10 ^ 4) = 2572 * 10 ^ 15 := by
  rw [ltiFFTInvFlops_def, ltiPrecomputeFlops_benchmark, ltiFFTMatvecFlops_benchmark]; norm_num

/-- Real-valued FLOP counts for the benchmark instance: `9.72e15`, `1.944e21`, `9.72e17`, `8e12`,
and `2.572e18`. -/
theorem ltiFlops_benchmark_real :
    (ltiPdeSolveFlops (3 * 10 ^ 9) (10 ^ 4) : ℝ) = (9.72 : ℝ) * 10 ^ 15 ∧
    (ltiConventionalInvFlops (10 ^ 5) (3 * 10 ^ 9) (10 ^ 4) : ℝ) = (1.944 : ℝ) * 10 ^ 21 ∧
    (ltiPrecomputeFlops (10 ^ 2) (3 * 10 ^ 9) (10 ^ 4) : ℝ) = (9.72 : ℝ) * 10 ^ 17 ∧
    (ltiFFTMatvecFlops (10 ^ 2) (10 ^ 6) (10 ^ 4) : ℝ) = (8 : ℝ) * 10 ^ 12 ∧
    (ltiFFTInvFlops (10 ^ 5) (10 ^ 2) (10 ^ 6) (3 * 10 ^ 9) (10 ^ 4) : ℝ) =
      (2.572 : ℝ) * 10 ^ 18 := by
  rw [ltiPdeSolveFlops_benchmark, ltiConventionalInvFlops_benchmark, ltiPrecomputeFlops_benchmark,
    ltiFFTMatvecFlops_benchmark, ltiFFTInvFlops_benchmark]
  norm_num

/-- Benchmark per-matvec speedup exceeds `1000×` in `ℕ`. -/
theorem lti_matvec_speedup_gt_thousand :
    1000 * ltiFFTMatvecFlops (10 ^ 2) (10 ^ 6) (10 ^ 4) <
      ltiPdeSolveFlops (3 * 10 ^ 9) (10 ^ 4) := by
  rw [ltiFFTMatvecFlops_benchmark, ltiPdeSolveFlops_benchmark]; norm_num

/-- Benchmark per-matvec speedup exceeds `1000×` in `ℝ`. -/
theorem lti_matvec_speedup_gt_thousand_real :
    (1000 : ℝ) < (ltiPdeSolveFlops (3 * 10 ^ 9) (10 ^ 4) : ℝ) /
      (ltiFFTMatvecFlops (10 ^ 2) (10 ^ 6) (10 ^ 4) : ℝ) := by
  rw [ltiPdeSolveFlops_benchmark, ltiFFTMatvecFlops_benchmark]; norm_num

/-- Benchmark total inversion speedup exceeds `750×` in `ℕ`. -/
theorem lti_inv_speedup_gt_750 :
    750 * ltiFFTInvFlops (10 ^ 5) (10 ^ 2) (10 ^ 6) (3 * 10 ^ 9) (10 ^ 4) <
      ltiConventionalInvFlops (10 ^ 5) (3 * 10 ^ 9) (10 ^ 4) := by
  rw [ltiFFTInvFlops_benchmark, ltiConventionalInvFlops_benchmark]; norm_num

/-- Benchmark total inversion speedup exceeds `750×` in `ℝ`. -/
theorem lti_inv_speedup_gt_750_real :
    (750 : ℝ) < (ltiConventionalInvFlops (10 ^ 5) (3 * 10 ^ 9) (10 ^ 4) : ℝ) /
      (ltiFFTInvFlops (10 ^ 5) (10 ^ 2) (10 ^ 6) (3 * 10 ^ 9) (10 ^ 4) : ℝ) := by
  rw [ltiConventionalInvFlops_benchmark, ltiFFTInvFlops_benchmark]; norm_num

/-- Parametric linear/quasi-linear comparison in `(N_u, N_d, N_m, N_t)`:
(1) compact p2o storage reduces dense `8 * (N_d * N_t) * (N_m * N_t)` storage by `N_t`;
(2) FFT matvec FLOPs scale linearly in `N_t`;
(3) when `2 * C * N_d * N_m ≤ 81 * N_u`, FFT matvecs achieve at least `C×` speedup over PDE
    solves;
(4) when additionally `2 * C' ≤ C` and `2 * C' * N_d ≤ r`, total FFT-accelerated inversion achieves
    at least `C'×` speedup over conventional PDE-based inversion;
(5) for `2 ≤ N_t`, the `O(N_d * N_m * N_t * log N_t)` FFT matvec complexity is positive (when
    `N_d, N_m > 0`) and subquadratic (`≤ N_d * N_m * N_t ^ 2`). -/
theorem lti_complexity_parametric_comparison {C C' r N_u N_d N_m N_t : ℕ}
    (hmat : 2 * C * N_d * N_m ≤ 81 * N_u) (hC' : 2 * C' ≤ C) (hpre : 2 * C' * N_d ≤ r)
    (ht : 2 ≤ N_t) :
    ltiStorageBytes N_d N_m N_t * N_t = 8 * (N_d * N_t) * (N_m * N_t) ∧
    (∀ k : ℕ, ltiFFTMatvecFlops N_d N_m (k * N_t) = k * ltiFFTMatvecFlops N_d N_m N_t) ∧
    C * ltiFFTMatvecFlops N_d N_m N_t ≤ ltiPdeSolveFlops N_u N_t ∧
    C' * ltiFFTInvFlops r N_d N_m N_u N_t ≤ ltiConventionalInvFlops r N_u N_t ∧
    (0 < (N_d * N_m * N_t : ℝ) * Real.log (N_t : ℝ) ∨ N_d = 0 ∨ N_m = 0) ∧
    (N_d * N_m * N_t : ℝ) * Real.log (N_t : ℝ) ≤ (N_d * N_m : ℝ) * (N_t : ℝ) ^ 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ltiStorageBytes_def]; ring
  · intro k; rw [ltiFFTMatvecFlops_def, ltiFFTMatvecFlops_def]; ring
  · rw [ltiFFTMatvecFlops_def, ltiPdeSolveFlops_def]
    calc C * (8 * N_d * N_m * N_t)
        = 4 * (2 * C * N_d * N_m) * N_t := by ring
      _ ≤ 4 * (81 * N_u) * N_t := by gcongr
      _ = 324 * N_u * N_t := by ring
  · rw [ltiFFTInvFlops_def, ltiPrecomputeFlops_def, ltiFFTMatvecFlops_def,
      ltiConventionalInvFlops_def, ltiPdeSolveFlops_def]
    calc C' * (N_d * (324 * N_u * N_t) + 2 * r * (8 * N_d * N_m * N_t))
        = (2 * C' * N_d) * (162 * N_u * N_t) + 4 * r * (2 * (2 * C') * N_d * N_m) * N_t := by ring
      _ ≤ r * (162 * N_u * N_t) + 4 * r * (2 * C * N_d * N_m) * N_t := by gcongr
      _ ≤ r * (162 * N_u * N_t) + 4 * r * (81 * N_u) * N_t := by gcongr
      _ = 486 * r * N_u * N_t := by ring
      _ ≤ 648 * r * N_u * N_t := by gcongr; norm_num
      _ = 2 * r * (324 * N_u * N_t) := by ring
  · by_cases hdm : N_d = 0 ∨ N_m = 0
    · exact Or.inr hdm
    · push Not at hdm
      refine Or.inl ?_
      have hlog : 0 < Real.log (N_t : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N_t))
      have hd : (0 : ℝ) < (N_d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hdm.1)
      have hm : (0 : ℝ) < (N_m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hdm.2)
      have hnt : (0 : ℝ) < (N_t : ℝ) := Nat.cast_pos.mpr (by omega)
      positivity
  · have hnt : (0 : ℝ) < (N_t : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_le : Real.log (N_t : ℝ) ≤ (N_t : ℝ) :=
      (Real.log_le_sub_one_of_pos hnt).trans (by linarith)
    have hnonneg : (0 : ℝ) ≤ (N_d : ℝ) * (N_m : ℝ) * (N_t : ℝ) := by positivity
    calc (N_d * N_m * N_t : ℝ) * Real.log (N_t : ℝ)
        ≤ (N_d * N_m * N_t : ℝ) * (N_t : ℝ) := mul_le_mul_of_nonneg_left hlog_le hnonneg
      _ = (N_d * N_m : ℝ) * (N_t : ℝ) ^ 2 := by ring

/-- Precomputation solve-count and FLOP savings from shift invariance: naive column-by-column
assembly needs `min (N_m * N_t) (N_d * N_t)` solves, whereas compact p2o assembly needs
`min N_m N_d` solves (`N_t` times fewer), and naive adjoint assembly scales `ltiPrecomputeFlops`
by `N_t`. -/
theorem lti_precompute_solve_count_savings (N_m N_d N_u N_t : ℕ) :
    min (N_m * N_t) (N_d * N_t) = min N_m N_d * N_t ∧
    (N_d * N_t) * ltiPdeSolveFlops N_u N_t = ltiPrecomputeFlops N_d N_u N_t * N_t := by
  refine ⟨?_, ?_⟩
  · rcases le_total N_m N_d with h | h
    · simp [min_eq_left h, min_eq_left (Nat.mul_le_mul_right N_t h)]
    · simp [min_eq_right h, min_eq_right (Nat.mul_le_mul_right N_t h)]
  · rw [ltiPrecomputeFlops_def]
    ring

/-- Benchmark grid-size and RK4 27-point stencil identities for `N_g = 10^9`, `N_d = 10^2`,
`N_t = 10^4`, and `N_u = 3 * N_g`: `N_m = 10^6` satisfies `N_m^3 = N_g^2` (`N_g^(2/3) = 10^6`),
the effective rank `N_d * N_t / 10 = 10^5`, and four RK4 stages of `81 * N_u` equal
`ltiPdeSolveFlops N_u N_t`. -/
theorem lti_benchmark_grid_params :
    (10 ^ 6 : ℕ) ^ 3 = (10 ^ 9 : ℕ) ^ 2 ∧
    (10 ^ 2 * 10 ^ 4 / 10 : ℕ) = 10 ^ 5 ∧
    (∀ N_g N_t : ℕ, ltiPdeSolveFlops (3 * N_g) N_t = 4 * (81 * (3 * N_g)) * N_t) ∧
    (10 ^ 9 : ℝ) ^ ((2 : ℝ) / 3) = (10 ^ 6 : ℝ) := by
  refine ⟨by norm_num, by norm_num, fun N_g N_t ↦ ?_, ?_⟩
  · rw [ltiPdeSolveFlops_def]
    ring
  · have hbase : (10 ^ 9 : ℝ) = (10 ^ 3 : ℝ) ^ (3 : ℕ) := by norm_num
    rw [hbase, ← Real.rpow_natCast _ 3, ← Real.rpow_mul (by norm_num)]
    norm_num

end Complexity

/-! ### 5. Nontrivial and Time-Varying Sharpness Witnesses -/

section Witnesses

/-- Concrete `Fin 2 × Fin 2` LTI system `(A, B, C)` over `ℚ` with `A * C ≠ 0` witnessing that
`ltiP2O 2 A B C` is nonzero, non-symmetric, shift-invariant (with Toeplitz spatial blocks), and
agrees with `Matrix.controlTrajectory`. -/
theorem exists_nontrivial_ltiP2O_witness :
    ∃ (A B C : Matrix (Fin 2) (Fin 2) ℚ),
      A * C ≠ 0 ∧
      ltiP2O 2 A B C ≠ 0 ∧
      ¬ (ltiP2O 2 A B C).IsSymm ∧
      (∀ (a b : Fin 2) (i j i' j' : Fin 2),
        (i'.1 : ℤ) - (j'.1 : ℤ) = (i.1 : ℤ) - (j.1 : ℤ) →
        ltiP2O 2 A B C (i', a) (j', b) = ltiP2O 2 A B C (i, a) (j, b)) ∧
      (∀ a b : Fin 2,
        (Matrix.of fun i j : Fin 2 ↦ prodSwap (ltiP2O 2 A B C) (a, i) (b, j)).IsToeplitz) ∧
      (∀ (m : Fin 2 × Fin 2 → ℚ) (k : Fin 2),
        (fun a ↦ (ltiP2O 2 A B C *ᵥ m) (k, a)) =
          B *ᵥ Matrix.controlTrajectory A C 0
            (fun j b ↦ if hj : j < 2 then m (⟨j, hj⟩, b) else 0) (k.1 + 1)) := by
  let A : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun i j ↦ if i.1 ≤ j.1 then 1 else 0
  let B : Matrix (Fin 2) (Fin 2) ℚ := 1
  let C : Matrix (Fin 2) (Fin 2) ℚ := 1
  have hAC : A * C ≠ 0 := by
    intro h0
    have h := congrFun (congrFun h0 0) 0
    simp [A, C] at h
  have hP2O : ltiP2O 2 A B C ≠ 0 := by
    intro h0
    have h := congrFun (congrFun h0 (0, 0)) (0, 0)
    simp [A, B, C] at h
  have hNotSymm : ¬ (ltiP2O 2 A B C).IsSymm := by
    intro hsym
    have h := congrFun (congrFun hsym (0, 0)) (1, 0)
    simp only [Matrix.transpose_apply] at h
    have h01 : ltiP2O 2 A B C (0, 0) (1, 0) = 0 := ltiP2O_eq_zero_of_lt (by decide)
    have h10 : ltiP2O 2 A B C (1, 0) (0, 0) = 1 := by
      rw [ltiP2O_apply_of_le (by decide)]
      simp [ltiKernel_def, A, B, C]
    rw [h01, h10] at h
    norm_num at h
  refine ⟨A, B, C, hAC, hP2O, hNotSymm, ?_, ?_, ?_⟩
  · intro a b i j i' j' hdiff
    exact ltiP2O_sub_shift A B C hdiff a b
  · intro a b
    exact isToeplitz_prodSwap_ltiP2O_block 2 A B C a b
  · intro m k
    exact mulVec_ltiP2O_eq_controlTrajectory_zero 2 A B C m k

/-- Sharpness witness: dropping time-invariance (allowing a time-dependent state transition matrix
`A_k` in `u_{k+1} = A_k u_k + C m_k` over `N_t = 3` steps) yields a causal p2o block matrix whose
spatial `(0, 0)` block violates `Matrix.IsToeplitz`. -/
theorem exists_timeVarying_not_isToeplitz_witness :
    ∃ (A : ℕ → Matrix (Fin 2) (Fin 2) ℚ) (B C : Matrix (Fin 2) (Fin 2) ℚ),
      let ltvTrans : ℕ → ℕ → Matrix (Fin 2) (Fin 2) ℚ := fun j i ↦
        List.foldl (fun acc t ↦ A (t + 1) * acc) 1 (List.range' j (i - j))
      let ltvP2O : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℚ :=
        Matrix.of fun p q ↦
          if q.1 ≤ p.1 then (B * ltvTrans q.1.1 p.1.1 * C) p.2 q.2 else 0
      ¬ (Matrix.of fun i j : Fin 3 ↦ prodSwap ltvP2O (0, i) (0, j)).IsToeplitz := by
  let A : ℕ → Matrix (Fin 2) (Fin 2) ℚ := fun k ↦ if k = 2 then (2 : ℚ) • 1 else 1
  let B : Matrix (Fin 2) (Fin 2) ℚ := 1
  let C : Matrix (Fin 2) (Fin 2) ℚ := 1
  refine ⟨A, B, C, ?_⟩
  dsimp only
  intro hT
  have h10_21 := hT 1 0 2 1 (by decide)
  have hle10 : (0 : Fin 3) ≤ 1 := by decide
  have hle21 : (1 : Fin 3) ≤ 2 := by decide
  simp only [Matrix.of_apply, prodSwap_apply, hle10, hle21, ↓reduceIte] at h10_21
  have hv0 : ((0 : Fin 3) : ℕ) = 0 := rfl
  have hv1 : ((1 : Fin 3) : ℕ) = 1 := rfl
  have hv2 : ((2 : Fin 3) : ℕ) = 2 := rfl
  simp only [hv0, hv1, hv2, A, B, C] at h10_21
  norm_num at h10_21

end Witnesses

end Papers.arxiv_2407_13066
