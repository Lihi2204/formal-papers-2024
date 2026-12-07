module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mithilesh Kumar, "On properties of Schmidt
   Decomposition", arXiv:2411.05703 (v2), https://arxiv.org/abs/2411.05703. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.InformationTheory.QuantumEntropy.Multipartite
public import PaperLib.LinearAlgebra.QuantumInformation.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.LinearAlgebra.Matrix.Trace.Partial

import Mathlib.Analysis.Complex.Order

/-!
# Core Quantum State, Local Unitary, and Reduced Density Matrix Definitions

Formalizes the pure-state, local-unitary, partial-trace, purification, and subsystem-matricization
foundations of Mithilesh Kumar, *"On properties of Schmidt Decomposition"*, `arXiv:2411.05703v2`,
built on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`EuclideanSpace ℂ`,
`QuantumInformation.IsNormalizedState`, `Matrix.IsDensityMatrix`, `Matrix.partialTraceRight`,
`Matrix.partialTraceLeft`, `Matrix.piKronecker`, and `Matrix.unitaryGroup`).

## Main declarations

- `QuantumInformation.IsNormalizedState` (reused from `PaperLib`),
  `Papers.«arxiv-2411.05703».pureDensityMatrix`, `stdKet`: unit state vectors and pure-state
  outer-product density matrices $\lvert\psi\rangle\langle\psi\rvert$.
- `Papers.«arxiv-2411.05703».coeffMatrix`, `ofCoeffMatrix`, `ketProd`, `unitaryVecAct`,
  `bipartiteUnitaryAct`, `IsPurification`: bipartite state representations, local unitary actions,
  and density-matrix purifications.
- `Papers.«arxiv-2411.05703».piKet`, `localUnitaryAct`, `subsetSplit`, `reducedDensityMatrix`,
  `matricize`: multipartite product kets, separable local unitary actions, subsystem partial traces
  $\rho^S = \mathrm{Tr}_{S^c}(\rho)$, and subsystem unfoldings.

## Source correspondence

- `main.tex`, Section I (`\label{eq:bipartite}`,
  `\label{eq:multipartite}`), Section II (reduced density matrices and unfoldings), and Section III
  (purifications, lines 445–452).
-/

public section

noncomputable section

namespace Papers.arxiv_2411_05703

open Matrix
open QuantumInformation (IsNormalizedState isNormalizedState_iff)
open scoped ComplexInnerProductSpace ComplexOrder Kronecker MatrixOrder

/-! ### 1. Pure Quantum States, Computational Basis Kets, and Pure Density Matrices -/

section PureStates

variable {α : Type*}

/-- Computational basis ket $\lvert a \rangle \in \mathbb{C}^\alpha$. -/
def stdKet [DecidableEq α] (a : α) : EuclideanSpace ℂ α :=
  EuclideanSpace.single a 1

theorem stdKet_def [DecidableEq α] (a : α) :
    stdKet a = EuclideanSpace.single a 1 := by rfl

@[simp]
theorem stdKet_apply [DecidableEq α] (a x : α) :
    stdKet a x = if x = a then 1 else 0 := by
  simp [stdKet_def, PiLp.single_apply]

theorem isNormalizedState_stdKet [Fintype α] [DecidableEq α] (a : α) :
    IsNormalizedState (stdKet a) := by
  rw [isNormalizedState_iff]
  simp [stdKet_def]

theorem orthonormal_stdKet [Fintype α] [DecidableEq α] :
    Orthonormal ℂ (stdKet (α := α)) := by
  have h := (EuclideanSpace.basisFun α ℂ).orthonormal
  convert h using 1
  ext a x
  simp [stdKet_apply]

/-- Outer-product density matrix $\rho = \lvert\psi\rangle\langle\psi\rvert$ of a pure state vector
$\lvert\psi\rangle$. -/
def pureDensityMatrix (ψ : EuclideanSpace ℂ α) : Matrix α α ℂ :=
  Matrix.of fun x y ↦ ψ x * star (ψ y)

theorem pureDensityMatrix_def (ψ : EuclideanSpace ℂ α) :
    pureDensityMatrix ψ = Matrix.of fun x y ↦ ψ x * star (ψ y) := by rfl

@[simp]
theorem pureDensityMatrix_apply (ψ : EuclideanSpace ℂ α) (x y : α) :
    pureDensityMatrix ψ x y = ψ x * star (ψ y) := by rfl

theorem isHermitian_pureDensityMatrix (ψ : EuclideanSpace ℂ α) :
    (pureDensityMatrix ψ).IsHermitian := by
  ext x y
  simp [mul_comm]

theorem posSemidef_pureDensityMatrix [Finite α] (ψ : EuclideanSpace ℂ α) :
    (pureDensityMatrix ψ).PosSemidef := by
  let R : Matrix (Fin 1) α ℂ := Matrix.of fun _ x ↦ star (ψ x)
  have hEq : pureDensityMatrix ψ = Rᴴ * R := by
    ext x y
    simp [R, Matrix.mul_apply]
  rw [hEq]
  exact Matrix.posSemidef_conjTranspose_mul_self R

theorem trace_pureDensityMatrix [Fintype α] (ψ : EuclideanSpace ℂ α) :
    (pureDensityMatrix ψ).trace = ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Matrix.trace, Matrix.diag, pureDensityMatrix_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← Complex.normSq_eq_norm_sq]
  exact Complex.mul_conj (ψ x)

theorem isDensityMatrix_pureDensityMatrix_iff [Fintype α] {ψ : EuclideanSpace ℂ α} :
    (pureDensityMatrix ψ).IsDensityMatrix ↔ IsNormalizedState ψ := by
  rw [Matrix.isDensityMatrix_iff, isNormalizedState_iff, trace_pureDensityMatrix]
  constructor
  · rintro ⟨_, htr⟩
    have hsq : ‖ψ‖ ^ 2 = 1 := by exact_mod_cast htr
    have hnn : 0 ≤ ‖ψ‖ := norm_nonneg ψ
    nlinarith
  · intro hnorm
    exact ⟨posSemidef_pureDensityMatrix ψ, by simp [hnorm]⟩

end PureStates

/-! ### 2. Unitary Vector Actions and Bipartite Pure States -/

section Bipartite

variable {α β : Type*}

/-- Action of a unitary matrix $U \in U(\alpha)$ on $\mathbb{C}^\alpha$. -/
def unitaryVecAct [Fintype α] [DecidableEq α]
    (U : Matrix.unitaryGroup α ℂ) (u : EuclideanSpace ℂ α) : EuclideanSpace ℂ α :=
  WithLp.toLp 2 ((U : Matrix α α ℂ) *ᵥ u.ofLp)

theorem unitaryVecAct_def [Fintype α] [DecidableEq α]
    (U : Matrix.unitaryGroup α ℂ) (u : EuclideanSpace ℂ α) :
    unitaryVecAct U u = WithLp.toLp 2 ((U : Matrix α α ℂ) *ᵥ u.ofLp) := by rfl

@[simp]
theorem unitaryVecAct_apply [Fintype α] [DecidableEq α]
    (U : Matrix.unitaryGroup α ℂ) (u : EuclideanSpace ℂ α) (x : α) :
    unitaryVecAct U u x = ∑ y, (U : Matrix α α ℂ) x y * u y := by rfl

@[simp]
theorem unitaryVecAct_one [Fintype α] [DecidableEq α] (u : EuclideanSpace ℂ α) :
    unitaryVecAct 1 u = u := by
  ext x
  simp [unitaryVecAct_def]

theorem unitaryVecAct_add [Fintype α] [DecidableEq α]
    (U : Matrix.unitaryGroup α ℂ) (u v : EuclideanSpace ℂ α) :
    unitaryVecAct U (u + v) = unitaryVecAct U u + unitaryVecAct U v := by
  ext x
  simp [unitaryVecAct_def, mulVec_add]

theorem unitaryVecAct_smul [Fintype α] [DecidableEq α]
    (U : Matrix.unitaryGroup α ℂ) (c : ℂ) (u : EuclideanSpace ℂ α) :
    unitaryVecAct U (c • u) = c • unitaryVecAct U u := by
  ext x
  simp [unitaryVecAct_apply, Finset.mul_sum, mul_left_comm]

theorem unitaryVecAct_mul [Fintype α] [DecidableEq α]
    (U V : Matrix.unitaryGroup α ℂ) (u : EuclideanSpace ℂ α) :
    unitaryVecAct (U * V) u = unitaryVecAct U (unitaryVecAct V u) := by
  ext x
  rw [unitaryVecAct_def, unitaryVecAct_def, unitaryVecAct_def]
  exact congrFun (mulVec_mulVec u.ofLp (U : Matrix α α ℂ) (V : Matrix α α ℂ)).symm x

@[simp]
theorem inner_unitaryVecAct [Fintype α] [DecidableEq α]
    (U : Matrix.unitaryGroup α ℂ) (u v : EuclideanSpace ℂ α) :
    ⟪unitaryVecAct U u, unitaryVecAct U v⟫ = ⟪u, v⟫ := by
  have hU : (U : Matrix α α ℂ)ᴴ * (U : Matrix α α ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp U.2
  calc
    ⟪unitaryVecAct U u, unitaryVecAct U v⟫
        = star ((U : Matrix α α ℂ) *ᵥ u.ofLp) ⬝ᵥ ((U : Matrix α α ℂ) *ᵥ v.ofLp) := by
          simp [EuclideanSpace.inner_eq_star_dotProduct, unitaryVecAct_def, dotProduct_comm]
    _ = star u.ofLp ⬝ᵥ (((U : Matrix α α ℂ)ᴴ * (U : Matrix α α ℂ)) *ᵥ v.ofLp) := by
          rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, ← dotProduct_mulVec]
    _ = star u.ofLp ⬝ᵥ v.ofLp := by rw [hU, one_mulVec]
    _ = ⟪u, v⟫ := by simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]

@[simp]
theorem norm_unitaryVecAct [Fintype α] [DecidableEq α]
    (U : Matrix.unitaryGroup α ℂ) (u : EuclideanSpace ℂ α) :
    ‖unitaryVecAct U u‖ = ‖u‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ), inner_unitaryVecAct]

theorem orthonormal_unitaryVecAct [Fintype α] [DecidableEq α] {ι : Type*}
    (U : Matrix.unitaryGroup α ℂ) {e : ι → EuclideanSpace ℂ α} (he : Orthonormal ℂ e) :
    Orthonormal ℂ (fun l ↦ unitaryVecAct U (e l)) := by
  classical
  rw [orthonormal_iff_ite] at he ⊢
  intro i j
  rw [inner_unitaryVecAct, he i j]

/-- Coefficient matrix $A_{ij} = a_{ij}$ of a bipartite pure state
$\lvert\psi\rangle = \sum_{i,j} a_{ij}\lvert i_A\rangle\lvert j_B\rangle$. -/
def coeffMatrix (ψ : EuclideanSpace ℂ (α × β)) : Matrix α β ℂ :=
  Matrix.of fun i j ↦ ψ (i, j)

theorem coeffMatrix_def (ψ : EuclideanSpace ℂ (α × β)) :
    coeffMatrix ψ = Matrix.of fun i j ↦ ψ (i, j) := by rfl

@[simp]
theorem coeffMatrix_apply (ψ : EuclideanSpace ℂ (α × β)) (i : α) (j : β) :
    coeffMatrix ψ i j = ψ (i, j) := by rfl

/-- Bipartite state vector reconstructed from its coefficient matrix $A_{ij}$. -/
def ofCoeffMatrix (A : Matrix α β ℂ) : EuclideanSpace ℂ (α × β) :=
  WithLp.toLp 2 (fun p : α × β ↦ A p.1 p.2)

theorem ofCoeffMatrix_def (A : Matrix α β ℂ) :
    ofCoeffMatrix A = WithLp.toLp 2 (fun p : α × β ↦ A p.1 p.2) := by rfl

@[simp]
theorem ofCoeffMatrix_apply (A : Matrix α β ℂ) (p : α × β) :
    ofCoeffMatrix A p = A p.1 p.2 := by rfl

@[simp]
theorem ofCoeffMatrix_coeffMatrix (ψ : EuclideanSpace ℂ (α × β)) :
    ofCoeffMatrix (coeffMatrix ψ) = ψ := by
  ext p
  rfl

@[simp]
theorem coeffMatrix_ofCoeffMatrix (A : Matrix α β ℂ) :
    coeffMatrix (ofCoeffMatrix A) = A := by
  ext i j
  rfl

theorem coeffMatrix_add (ψ φ : EuclideanSpace ℂ (α × β)) :
    coeffMatrix (ψ + φ) = coeffMatrix ψ + coeffMatrix φ := by
  ext i j
  rfl

theorem coeffMatrix_smul (c : ℂ) (ψ : EuclideanSpace ℂ (α × β)) :
    coeffMatrix (c • ψ) = c • coeffMatrix ψ := by
  ext i j
  rfl

/-- Bipartite product ket
$\lvert u \rangle \otimes \lvert v \rangle \in \mathbb{C}^{\alpha \times \beta}$. -/
def ketProd (u : EuclideanSpace ℂ α) (v : EuclideanSpace ℂ β) : EuclideanSpace ℂ (α × β) :=
  WithLp.toLp 2 (fun p : α × β ↦ u p.1 * v p.2)

theorem ketProd_def (u : EuclideanSpace ℂ α) (v : EuclideanSpace ℂ β) :
    ketProd u v = WithLp.toLp 2 (fun p : α × β ↦ u p.1 * v p.2) := by rfl

@[simp]
theorem ketProd_apply (u : EuclideanSpace ℂ α) (v : EuclideanSpace ℂ β) (p : α × β) :
    ketProd u v p = u p.1 * v p.2 := by rfl

theorem inner_ketProd [Fintype α] [Fintype β]
    (u₁ u₂ : EuclideanSpace ℂ α) (v₁ v₂ : EuclideanSpace ℂ β) :
    ⟪ketProd u₁ v₁, ketProd u₂ v₂⟫ = ⟪u₁, u₂⟫ * ⟪v₁, v₂⟫ := by
  simp only [PiLp.inner_apply, ketProd_apply, RCLike.inner_apply, map_mul, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

theorem norm_ketProd [Fintype α] [Fintype β]
    (u : EuclideanSpace ℂ α) (v : EuclideanSpace ℂ β) :
    ‖ketProd u v‖ = ‖u‖ * ‖v‖ := by
  have hsq : ‖ketProd u v‖ ^ 2 = (‖u‖ * ‖v‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ketProd_apply, norm_mul, mul_pow]
  exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hsq

/-- Separable bipartite unitary action $(U \otimes V)\lvert\psi\rangle$. -/
def bipartiteUnitaryAct [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (U : Matrix.unitaryGroup α ℂ) (V : Matrix.unitaryGroup β ℂ)
    (ψ : EuclideanSpace ℂ (α × β)) : EuclideanSpace ℂ (α × β) :=
  WithLp.toLp 2 (((U : Matrix α α ℂ) ⊗ₖ (V : Matrix β β ℂ)) *ᵥ ψ.ofLp)

theorem bipartiteUnitaryAct_def [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (U : Matrix.unitaryGroup α ℂ) (V : Matrix.unitaryGroup β ℂ)
    (ψ : EuclideanSpace ℂ (α × β)) :
    bipartiteUnitaryAct U V ψ =
      WithLp.toLp 2 (((U : Matrix α α ℂ) ⊗ₖ (V : Matrix β β ℂ)) *ᵥ ψ.ofLp) := by rfl

@[simp]
theorem bipartiteUnitaryAct_apply [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (U : Matrix.unitaryGroup α ℂ) (V : Matrix.unitaryGroup β ℂ)
    (ψ : EuclideanSpace ℂ (α × β)) (p : α × β) :
    bipartiteUnitaryAct U V ψ p =
      ∑ q : α × β, (U : Matrix α α ℂ) p.1 q.1 * (V : Matrix β β ℂ) p.2 q.2 * ψ q := by
  simp [bipartiteUnitaryAct_def, mulVec, dotProduct]

theorem bipartiteUnitaryAct_ketProd [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (U : Matrix.unitaryGroup α ℂ) (V : Matrix.unitaryGroup β ℂ)
    (u : EuclideanSpace ℂ α) (v : EuclideanSpace ℂ β) :
    bipartiteUnitaryAct U V (ketProd u v) = ketProd (unitaryVecAct U u) (unitaryVecAct V v) := by
  ext ⟨i, j⟩
  rw [bipartiteUnitaryAct_apply, ketProd_apply, unitaryVecAct_apply, unitaryVecAct_apply,
    Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i' _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j' _ ↦ ?_
  simp only [ketProd_apply]
  ring

/-- A pure state $\lvert AR\rangle \in \mathbb{C}^{\alpha \times R}$ is a *purification* of a
density matrix $\rho$ on $\alpha$ if $\mathrm{Tr}_R(\lvert AR\rangle\langle AR\rvert) = \rho$. -/
def IsPurification [Fintype β]
    (ρ : Matrix α α ℂ) (ψ : EuclideanSpace ℂ (α × β)) : Prop :=
  Matrix.partialTraceRight (pureDensityMatrix ψ) = ρ

theorem isPurification_def [Fintype β]
    (ρ : Matrix α α ℂ) (ψ : EuclideanSpace ℂ (α × β)) :
    IsPurification ρ ψ = (Matrix.partialTraceRight (pureDensityMatrix ψ) = ρ) := by rfl

@[simp]
theorem isPurification_iff [Fintype β]
    {ρ : Matrix α α ℂ} {ψ : EuclideanSpace ℂ (α × β)} :
    IsPurification ρ ψ ↔ Matrix.partialTraceRight (pureDensityMatrix ψ) = ρ := by rfl

theorem IsPurification.isNormalizedState_of_isDensityMatrix [Fintype α] [Fintype β]
    {ρ : Matrix α α ℂ} {ψ : EuclideanSpace ℂ (α × β)}
    (hρ : ρ.IsDensityMatrix) (hψ : IsPurification ρ ψ) :
    IsNormalizedState ψ := by
  rw [← isDensityMatrix_pureDensityMatrix_iff, Matrix.isDensityMatrix_iff]
  refine ⟨posSemidef_pureDensityMatrix ψ, ?_⟩
  have htr : Matrix.partialTraceRight (pureDensityMatrix ψ) = ρ := hψ
  rw [← Matrix.trace_partialTraceRight, htr, hρ.trace]

end Bipartite

/-! ### 3. Multipartite Pure States, Partial Traces, Matricization, and Schmidt Decompositions -/

section Multipartite

/-- Separable multipartite product ket
$\bigotimes_{i \in \iota} \lvert u_i \rangle \in \mathbb{C}^{\prod_i \alpha_i}$. -/
def piKet {ι : Type*} [Fintype ι] {α : ι → Type*}
    (u : ∀ i, EuclideanSpace ℂ (α i)) : EuclideanSpace ℂ (∀ i, α i) :=
  WithLp.toLp 2 (fun x ↦ ∏ i, u i (x i))

theorem piKet_def {ι : Type*} [Fintype ι] {α : ι → Type*}
    (u : ∀ i, EuclideanSpace ℂ (α i)) :
    piKet u = WithLp.toLp 2 (fun x ↦ ∏ i, u i (x i)) := by rfl

@[simp]
theorem piKet_apply {ι : Type*} [Fintype ι] {α : ι → Type*}
    (u : ∀ i, EuclideanSpace ℂ (α i)) (x : ∀ i, α i) :
    piKet u x = ∏ i, u i (x i) := by rfl

theorem inner_piKet {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)]
    (u v : ∀ i, EuclideanSpace ℂ (α i)) :
    ⟪piKet u, piKet v⟫ = ∏ i, ⟪u i, v i⟫ := by
  simp only [PiLp.inner_apply, piKet_apply, RCLike.inner_apply, map_prod]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← Finset.prod_mul_distrib]

theorem norm_piKet {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)]
    (u : ∀ i, EuclideanSpace ℂ (α i)) :
    ‖piKet u‖ = ∏ i, ‖u i‖ := by
  have hsq : ‖piKet u‖ ^ 2 = (∏ i, ‖u i‖) ^ 2 := by
    rw [← Finset.prod_pow, EuclideanSpace.norm_sq_eq]
    have hrhs : (∏ i, ‖u i‖ ^ 2) = ∏ i, ∑ a : α i, ‖u i a‖ ^ 2 :=
      Finset.prod_congr rfl fun i _ ↦ EuclideanSpace.norm_sq_eq (u i)
    rw [hrhs, Fintype.prod_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [piKet_apply, norm_prod, Finset.prod_pow]
  have hnn : 0 ≤ ∏ i, ‖u i‖ := Finset.prod_nonneg fun i _ ↦ norm_nonneg (u i)
  exact (sq_eq_sq₀ (norm_nonneg _) hnn).mp hsq

theorem orthonormal_piKet_of_nonempty {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] {κ : Type*}
    {e : ∀ i, κ → EuclideanSpace ℂ (α i)} (he : ∀ i, Orthonormal ℂ (e i)) :
    Orthonormal ℂ (fun l ↦ piKet (fun i ↦ e i l)) := by
  classical
  rw [orthonormal_iff_ite]
  intro l m
  rw [inner_piKet]
  by_cases hlm : l = m
  · subst hlm
    simp only [↓reduceIte]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    have hi := orthonormal_iff_ite.mp (he i) l l
    simpa using hi
  · simp only [hlm, ↓reduceIte]
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    have hi := orthonormal_iff_ite.mp (he i₀) l m
    simpa [hlm] using hi

/-- Separable multipartite unitary action $(U_1 \otimes \cdots \otimes U_n)\lvert\psi\rangle$. -/
def localUnitaryAct {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (U : ∀ i, Matrix.unitaryGroup (α i) ℂ)
    (ψ : EuclideanSpace ℂ (∀ i, α i)) : EuclideanSpace ℂ (∀ i, α i) :=
  WithLp.toLp 2 (Matrix.piKronecker (fun i ↦ (U i : Matrix (α i) (α i) ℂ)) *ᵥ ψ.ofLp)

theorem localUnitaryAct_def {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (U : ∀ i, Matrix.unitaryGroup (α i) ℂ)
    (ψ : EuclideanSpace ℂ (∀ i, α i)) :
    localUnitaryAct U ψ =
      WithLp.toLp 2 (Matrix.piKronecker (fun i ↦ (U i : Matrix (α i) (α i) ℂ)) *ᵥ ψ.ofLp) := by rfl

@[simp]
theorem localUnitaryAct_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (U : ∀ i, Matrix.unitaryGroup (α i) ℂ)
    (ψ : EuclideanSpace ℂ (∀ i, α i)) (x : ∀ i, α i) :
    localUnitaryAct U ψ x =
      ∑ y : ∀ i, α i, (∏ i, (U i : Matrix (α i) (α i) ℂ) (x i) (y i)) * ψ y := by
  simp [localUnitaryAct_def, mulVec, dotProduct, Matrix.piKronecker_apply]

theorem localUnitaryAct_add {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (U : ∀ i, Matrix.unitaryGroup (α i) ℂ)
    (ψ φ : EuclideanSpace ℂ (∀ i, α i)) :
    localUnitaryAct U (ψ + φ) = localUnitaryAct U ψ + localUnitaryAct U φ := by
  ext x
  simp [localUnitaryAct_apply, mul_add, Finset.sum_add_distrib]

theorem localUnitaryAct_smul {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (U : ∀ i, Matrix.unitaryGroup (α i) ℂ) (c : ℂ)
    (ψ : EuclideanSpace ℂ (∀ i, α i)) :
    localUnitaryAct U (c • ψ) = c • localUnitaryAct U ψ := by
  ext x
  simp [localUnitaryAct_apply, Finset.mul_sum, mul_left_comm]

theorem localUnitaryAct_sum {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] {κ : Type*}
    (U : ∀ i, Matrix.unitaryGroup (α i) ℂ) (s : Finset κ)
    (f : κ → EuclideanSpace ℂ (∀ i, α i)) :
    localUnitaryAct U (∑ l ∈ s, f l) = ∑ l ∈ s, localUnitaryAct U (f l) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext x
    simp [localUnitaryAct_apply]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, localUnitaryAct_add, ih, Finset.sum_insert ha]

@[simp]
theorem localUnitaryAct_one {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (ψ : EuclideanSpace ℂ (∀ i, α i)) :
    localUnitaryAct (fun _ ↦ 1) ψ = ψ := by
  ext x
  rw [localUnitaryAct_def]
  change (Matrix.piKronecker (fun i ↦ (1 : Matrix (α i) (α i) ℂ)) *ᵥ ψ.ofLp) x = ψ.ofLp x
  rw [Matrix.piKronecker_one, one_mulVec]

theorem localUnitaryAct_mul {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (U V : ∀ i, Matrix.unitaryGroup (α i) ℂ)
    (ψ : EuclideanSpace ℂ (∀ i, α i)) :
    localUnitaryAct (fun i ↦ U i * V i) ψ = localUnitaryAct U (localUnitaryAct V ψ) := by
  ext x
  rw [localUnitaryAct_def, localUnitaryAct_def, localUnitaryAct_def]
  change (Matrix.piKronecker (fun i ↦ (U i : Matrix (α i) (α i) ℂ) * (V i : Matrix (α i) (α i) ℂ))
      *ᵥ ψ.ofLp) x = _
  rw [← Matrix.piKronecker_mul, ← mulVec_mulVec]

theorem localUnitaryAct_piKet {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (U : ∀ i, Matrix.unitaryGroup (α i) ℂ) (u : ∀ i, EuclideanSpace ℂ (α i)) :
    localUnitaryAct U (piKet u) = piKet (fun i ↦ unitaryVecAct (U i) (u i)) := by
  ext x
  simp only [localUnitaryAct_apply, piKet_apply, unitaryVecAct_apply]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Finset.prod_mul_distrib]

@[simp]
theorem inner_localUnitaryAct {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (U : ∀ i, Matrix.unitaryGroup (α i) ℂ)
    (ψ φ : EuclideanSpace ℂ (∀ i, α i)) :
    ⟪localUnitaryAct U ψ, localUnitaryAct U φ⟫ = ⟪ψ, φ⟫ := by
  let M := Matrix.piKronecker (fun i ↦ (U i : Matrix (α i) (α i) ℂ))
  have hM : Mᴴ * M = 1 := by
    dsimp [M]
    rw [Matrix.piKronecker_conjTranspose, Matrix.piKronecker_mul]
    have h1 : (fun i ↦ (U i : Matrix (α i) (α i) ℂ)ᴴ * (U i : Matrix (α i) (α i) ℂ)) =
        fun _ ↦ 1 := by
      funext i
      exact Matrix.mem_unitaryGroup_iff'.mp (U i).2
    rw [h1, Matrix.piKronecker_one]
  calc
    ⟪localUnitaryAct U ψ, localUnitaryAct U φ⟫
        = star (M *ᵥ ψ.ofLp) ⬝ᵥ (M *ᵥ φ.ofLp) := by
          simp [EuclideanSpace.inner_eq_star_dotProduct, localUnitaryAct_def, M, dotProduct_comm]
    _ = star ψ.ofLp ⬝ᵥ ((Mᴴ * M) *ᵥ φ.ofLp) := by
          rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, ← dotProduct_mulVec]
    _ = star ψ.ofLp ⬝ᵥ φ.ofLp := by rw [hM, one_mulVec]
    _ = ⟪ψ, φ⟫ := by simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]

@[simp]
theorem norm_localUnitaryAct {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (U : ∀ i, Matrix.unitaryGroup (α i) ℂ)
    (ψ : EuclideanSpace ℂ (∀ i, α i)) :
    ‖localUnitaryAct U ψ‖ = ‖ψ‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ), inner_localUnitaryAct]

/-- Coordinate equivalence splitting `∀ i : ι, α i` into coordinates in `S` and coordinates in
`Sᶜ`. -/
def subsetSplit {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι) (α : ι → Type*) :
    (∀ i, α i) ≃ (∀ i : S, α i) × (∀ i : ↥Sᶜ, α i) where
  toFun x := (fun i ↦ x i.1, fun j ↦ x j.1)
  invFun p i := if h : i ∈ S then p.1 ⟨i, h⟩ else p.2 ⟨i, Finset.mem_compl.mpr h⟩
  left_inv x := by
    funext i
    by_cases h : i ∈ S <;> simp [h]
  right_inv := by
    rintro ⟨u, v⟩
    ext ⟨i, hi⟩
    · simp [hi]
    · have hni : i ∉ S := Finset.mem_compl.mp hi
      simp [hni]

@[simp]
theorem subsetSplit_apply_fst {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) {α : ι → Type*} (x : ∀ i, α i) (i : S) :
    (subsetSplit S α x).1 i = x i.1 := by rfl

@[simp]
theorem subsetSplit_apply_snd {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) {α : ι → Type*} (x : ∀ i, α i) (j : ↥Sᶜ) :
    (subsetSplit S α x).2 j = x j.1 := by rfl

@[simp]
theorem subsetSplit_symm_apply_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) {α : ι → Type*}
    (p : (∀ i : S, α i) × (∀ i : ↥Sᶜ, α i)) {i : ι} (hi : i ∈ S) :
    (subsetSplit S α).symm p i = p.1 ⟨i, hi⟩ := by
  simp [subsetSplit, hi]

@[simp]
theorem subsetSplit_symm_apply_notMem {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) {α : ι → Type*}
    (p : (∀ i : S, α i) × (∀ i : ↥Sᶜ, α i)) {i : ι} (hi : i ∉ S) :
    (subsetSplit S α).symm p i = p.2 ⟨i, Finset.mem_compl.mpr hi⟩ := by
  simp [subsetSplit, hi]

/-- Reduced density matrix $\rho^S = \mathrm{Tr}_{S^c}(\rho)$ obtained by tracing out the
complement $S^c$ of subsystem $S \subseteq \iota$. -/
def reducedDensityMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)]
    (S : Finset ι) (ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ) :
    Matrix (∀ i : S, α i) (∀ i : S, α i) ℂ :=
  Matrix.partialTraceRight (ρ.submatrix (subsetSplit S α).symm (subsetSplit S α).symm)

theorem reducedDensityMatrix_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)]
    (S : Finset ι) (ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ) :
    reducedDensityMatrix S ρ =
      Matrix.partialTraceRight (ρ.submatrix (subsetSplit S α).symm (subsetSplit S α).symm) := by
  rfl

@[simp]
theorem reducedDensityMatrix_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)]
    (S : Finset ι) (ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ)
    (x y : ∀ i : S, α i) :
    reducedDensityMatrix S ρ x y =
      ∑ z : ∀ j : ↥Sᶜ, α j,
        ρ ((subsetSplit S α).symm (x, z)) ((subsetSplit S α).symm (y, z)) := by
  simp [reducedDensityMatrix_def, Matrix.partialTraceRight_apply]

theorem posSemidef_reducedDensityMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)]
    (S : Finset ι) {ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ} (hρ : ρ.PosSemidef) :
    (reducedDensityMatrix S ρ).PosSemidef :=
  (hρ.submatrix _).partialTraceRight

theorem trace_reducedDensityMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)]
    (S : Finset ι) (ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ) :
    (reducedDensityMatrix S ρ).trace = ρ.trace := by
  rw [reducedDensityMatrix_def, Matrix.trace_partialTraceRight]
  simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
  exact Equiv.sum_comp (subsetSplit S α).symm fun x ↦ ρ x x

theorem isDensityMatrix_reducedDensityMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)]
    (S : Finset ι) {ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ} (hρ : ρ.IsDensityMatrix) :
    (reducedDensityMatrix S ρ).IsDensityMatrix := by
  rw [Matrix.isDensityMatrix_iff]
  exact ⟨posSemidef_reducedDensityMatrix S hρ.posSemidef,
    (trace_reducedDensityMatrix S ρ).trans hρ.trace⟩

/-- Subsystem unfolding (matricization) $M_S$ of a multipartite pure state $\lvert\psi\rangle$
splitting rows indexed by $S$ from columns indexed by $S^c$. -/
def matricize {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    (S : Finset ι) (ψ : EuclideanSpace ℂ (∀ i, α i)) :
    Matrix (∀ i : S, α i) (∀ i : ↥Sᶜ, α i) ℂ :=
  Matrix.of fun x y ↦ ψ ((subsetSplit S α).symm (x, y))

theorem matricize_def {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    (S : Finset ι) (ψ : EuclideanSpace ℂ (∀ i, α i)) :
    matricize S ψ = Matrix.of fun x y ↦ ψ ((subsetSplit S α).symm (x, y)) := by rfl

@[simp]
theorem matricize_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    (S : Finset ι) (ψ : EuclideanSpace ℂ (∀ i, α i))
    (x : ∀ i : S, α i) (y : ∀ i : ↥Sᶜ, α i) :
    matricize S ψ x y = ψ ((subsetSplit S α).symm (x, y)) := by rfl

theorem matricize_add {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    (S : Finset ι) (ψ φ : EuclideanSpace ℂ (∀ i, α i)) :
    matricize S (ψ + φ) = matricize S ψ + matricize S φ := by
  ext x y
  rfl

theorem matricize_smul {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    (S : Finset ι) (c : ℂ) (ψ : EuclideanSpace ℂ (∀ i, α i)) :
    matricize S (c • ψ) = c • matricize S ψ := by
  ext x y
  rfl

end Multipartite

end Papers.arxiv_2411_05703
