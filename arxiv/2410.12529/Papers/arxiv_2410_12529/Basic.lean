module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Ferko, Eashan Iyer, Kasra
   Mossayebi, Gregor Sanfey, "Hodge Theory for Entanglement Cohomology", arXiv:2410.12529 (v1),
   https://arxiv.org/abs/2410.12529v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.InformationTheory.QuantumEntropy.Multipartite

import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.ConjSqrt
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Multipartite Quantum Systems, Support Projections, Partial Traces, and Entanglement $k$-Forms

This module formalizes the foundational definitions and theorems of Section 2.1 and Appendix A of
*Hodge Theory for Entanglement Cohomology* (`arXiv:2410.12529v1`) under standard Lean axioms:

1. **Multipartite Hilbert spaces, product vs. entangled pure states, and density matrices**:
   finite-dimensional $n$-partite basis index types `FullIdx α` and subsystem index types
   `SubsysIdx α I`, state normalization `IsNormalizedState`, product states `IsProductState` and
   entangled states `IsEntangledState`, rank-one pure-state density matrices `pureDensityMatrix`,
   convex ensembles `ensembleDensityMatrix`, and the trace-purity characterization
   $\mathrm{Tr}(\rho^2) \le 1$ with $\mathrm{Tr}(\rho^2) = 1 \iff \rho^2 = \rho$ and
   $\mathrm{Re}\,\mathrm{Tr}(\rho^2) < 1$ for mixed states.
2. **Support projection operator $s_\rho$**:
   the orthogonal projection `supportProj ρ` onto the image (support subspace) of a positive
   semidefinite operator $\rho$, its spectral expansion as a sum of orthonormal eigenvector
   projections, Hermiticity, idempotency, positivity of $s_\rho$ and $1 - s_\rho$, absorption
   $s_\rho \rho = \rho = \rho s_\rho$, kernel and range characterizations
   ($s_\rho A = 0 \iff \rho A = 0$ and $s_\rho A = A \iff \exists B,\, A = \rho B$), and the
   pure-state specialization $s_{\ket{\psi}\bra{\psi}} = \ket{\psi}\bra{\psi}$.
3. **Partial traces, reduced density matrices, and compatibility of supports**:
   coordinate restrictions `restrictSubsys`, canonical subsystem splittings `subsysSplitOfSubset`
   and `subsysSplit`, subsystem partial traces `partialTraceSubsys`, global partial traces
   `partialTraceTo`, single-subsystem partial traces `partialTraceSingle`, functoriality of
   iterated partial traces, lifted subsystem operators `liftSubsysOp`, trace duality, and
   compatibility of supports $(s_I \otimes \mathbb{I}_{J \setminus I}) s_J = s_J =
   s_J (s_I \otimes \mathbb{I}_{J \setminus I})$ together with the bipartite form
   $(s_A \otimes s_B) s_{AB} = s_{AB} = s_{AB} (s_A \otimes s_B)$.
4. **Operator restriction and entanglement $k$-forms**:
   the support-sandwich restriction $\mathcal{O}|_\rho = s_\rho \mathcal{O} s_\rho$ (`restrictOp`
   and `restrictOpLinearMap`), subsystem operator spaces `SubsysFormSubmodule`, and the spaces of
   entanglement $k$-forms $\Omega^k(\rho)$ (`EntanglementFormSubmodule`, `EntanglementForm`),
   including the canonical 0-form linear equivalence $\Omega^0(\rho) \simeq_{\mathbb{C}} \mathbb{C}$
   (`entanglementFormZeroEquiv`).

## Main declarations

- `Papers.arxiv-2410.12529.FullIdx`, `Papers.arxiv-2410.12529.SubsysIdx`,
  `Papers.arxiv-2410.12529.FullState`, `Papers.arxiv-2410.12529.SubsysState`,
  `Papers.arxiv-2410.12529.FullOp`, `Papers.arxiv-2410.12529.SubsysOp`
- `Papers.arxiv-2410.12529.IsNormalizedState`, `Papers.arxiv-2410.12529.productState`,
  `Papers.arxiv-2410.12529.IsProductState`, `Papers.arxiv-2410.12529.IsEntangledState`
- `Papers.arxiv-2410.12529.pureDensityMatrix`, `Papers.arxiv-2410.12529.ensembleDensityMatrix`,
  `Papers.arxiv-2410.12529.re_trace_mul_self_le_one_of_isDensityMatrix`,
  `Papers.arxiv-2410.12529.trace_mul_self_eq_one_iff_of_isDensityMatrix`,
  `Papers.arxiv-2410.12529.re_trace_mul_self_lt_one_iff_not_pure`
- `Papers.arxiv-2410.12529.supportProj`, `Papers.arxiv-2410.12529.supportEigenvector`,
  `Papers.arxiv-2410.12529.supportPseudoinv`
- `Papers.arxiv-2410.12529.restrictSubsys`, `Papers.arxiv-2410.12529.subsysSplitOfSubset`,
  `Papers.arxiv-2410.12529.subsysSplit`, `Papers.arxiv-2410.12529.partialTraceSubsys`,
  `Papers.arxiv-2410.12529.partialTraceTo`, `Papers.arxiv-2410.12529.partialTraceSingle`,
  `Papers.arxiv-2410.12529.partialTraceSingle_apply`, `Papers.arxiv-2410.12529.reducedDensity`,
  `Papers.arxiv-2410.12529.reducedSupportProj`, `Papers.arxiv-2410.12529.liftSubsysOp`
- `Papers.arxiv-2410.12529.liftSubsysOp_reducedSupportProj_mul`,
  `Papers.arxiv-2410.12529.mul_liftSubsysOp_reducedSupportProj`,
  `Papers.arxiv-2410.12529.bipartite_supportProj_compatibility`
- `Papers.arxiv-2410.12529.restrictOp`, `Papers.arxiv-2410.12529.restrictOpLinearMap`,
  `Papers.arxiv-2410.12529.SubsysFormSubmodule`, `Papers.arxiv-2410.12529.RawFormTuple`,
  `Papers.arxiv-2410.12529.EntanglementFormSubmodule`, `Papers.arxiv-2410.12529.EntanglementForm`,
  `Papers.arxiv-2410.12529.mkEntanglementForm`, `Papers.arxiv-2410.12529.entanglementFormZeroEquiv`

## Source correspondence

Corresponds to `pra_v2.tex`:
- Section 2.1:
  - Equations (7)–(9):
    `FullIdx`, `SubsysIdx`, `FullState`, `SubsysState`, `productState`, `IsProductState`,
    `IsEntangledState`.
  - Equation (10): `pureDensityMatrix` and its Hermiticity,
    positivity, trace, and rank-one idempotency properties.
  - Equation (11): `ensembleDensityMatrix`,
    `isDensityMatrix_ensembleDensityMatrix`, `re_trace_mul_self_le_one_of_isDensityMatrix`,
    `trace_mul_self_eq_one_iff_of_isDensityMatrix`, `re_trace_mul_self_lt_one_iff_not_pure`,
    `exists_pureDensityMatrix_iff_mul_self_eq_self`.
  - Equations (12)–(13): `supportProj`,
    `supportEigenvector`, `eq_sum_eigenvalues_smul_pureDensityMatrix`,
    `supportProj_eq_sum_pureDensityMatrix`, `IsNormalizedState.supportProj_pureDensityMatrix`.
  - Equations (15)–(22): `partialTraceSubsys`,
    `partialTraceTo`, `partialTraceSingle`, `partialTraceSingle_apply`,
    `partialTraceSubsys_partialTraceSubsys`, `reducedDensity`, `reducedSupportProj`,
    `liftSubsysOp`.
  - Equations (23)–(26): `restrictOp`,
    `SubsysFormSubmodule`, `EntanglementFormSubmodule`, `EntanglementForm`.
- Section 2.2 & Appendix A:
  - Equation (38) and Appendix A:
    `liftSubsysOp_reducedSupportProj_mul`, `mul_liftSubsysOp_reducedSupportProj`,
    `bipartite_supportProj_compatibility`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder Kronecker MatrixOrder

namespace Papers.arxiv_2410_12529

/-! ### 1. Multipartite Hilbert Spaces, Product vs. Entangled States, and Density Matrices -/
section MultipartiteStates
variable {n : ℕ}
/-- Full basis index type $\prod_{i=1}^n \alpha_i$ of an $n$-partite Hilbert space
$\mathcal{H}_{\underline{1}\ldots\underline{n}} = \bigotimes_{i=1}^n \mathcal{H}_{\underline{i}}$.
-/
abbrev FullIdx (α : Fin n → Type*) : Type _ := ∀ i : Fin n, α i
/-- Basis index type $\prod_{i \in I} \alpha_i$ of the reduced Hilbert space $\mathcal{H}_I =
\bigotimes_{i \in I} \mathcal{H}_{\underline{i}}$ over a subset of subsystems $I \subseteq \{1,
\ldots, n\}$. -/
abbrev SubsysIdx (α : Fin n → Type*) (I : Finset (Fin n)) : Type _ := ∀ i : I, α i.1
/-- A state vector (ket) $\ket{\psi} \in \mathcal{H}_{\underline{1}\ldots\underline{n}}$ on the full
$n$-partite system, represented by its complex expansion coefficients. -/
abbrev FullState (α : Fin n → Type*) : Type _ := FullIdx α → ℂ
/-- A state vector (ket) on the subsystem Hilbert space $\mathcal{H}_I$. -/
abbrev SubsysState (α : Fin n → Type*) (I : Finset (Fin n)) : Type _ := SubsysIdx α I → ℂ
/-- Operator algebra $\mathrm{End}(\mathcal{H}_{\underline{1}\ldots\underline{n}})$ on the full
$n$-partite Hilbert space. -/
abbrev FullOp (α : Fin n → Type*) : Type _ := Matrix (FullIdx α) (FullIdx α) ℂ
/-- Operator algebra $\mathrm{End}(\mathcal{H}_I)$ on subsystem $I$. -/
abbrev SubsysOp (α : Fin n → Type*) (I : Finset (Fin n)) : Type _ :=
  Matrix (SubsysIdx α I) (SubsysIdx α I) ℂ
/-- The unique basis index of the empty subsystem $I = \emptyset$. -/
def emptySubsysIdx {α : Fin n → Type*} : SubsysIdx α ∅ := fun i ↦ (Finset.notMem_empty i.1 i.2).elim
/-- Scoped `Unique` instance on the empty subsystem basis index type `SubsysIdx α ∅`. -/
scoped instance instUniqueSubsysIdxEmpty {α : Fin n → Type*} : Unique (SubsysIdx α ∅) where
  default := emptySubsysIdx
  uniq _ := funext fun i ↦ (Finset.notMem_empty i.1 i.2).elim
/-- A state vector $\psi : m \to \mathbb{C}$ is normalized if $\sum_x \|\psi(x)\|^2 = 1$. -/
def IsNormalizedState {m : Type*} [Fintype m] (ψ : m → ℂ) : Prop := ∑ x : m, ‖ψ x‖ ^ 2 = 1
theorem isNormalizedState_def {m : Type*} [Fintype m] (ψ : m → ℂ) : IsNormalizedState ψ = (∑ x : m,
    ‖ψ x‖ ^ 2 = 1) := by rfl
theorem isNormalizedState_iff_sum_normSq {m : Type*} [Fintype m] {ψ : m → ℂ} : IsNormalizedState ψ ↔
    ∑ x : m, Complex.normSq (ψ x) = 1 := by simp only [IsNormalizedState, Complex.normSq_eq_norm_sq]
theorem isNormalizedState_iff_sum_mul_star {m : Type*} [Fintype m] {ψ : m → ℂ} : IsNormalizedState ψ
    ↔ ∑ x : m, ψ x * star (ψ x) = 1 := by
  rw [isNormalizedState_iff_sum_normSq]
  have hterm (x : m) : ψ x * star (ψ x) = (Complex.normSq (ψ x) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj]
  simp_rw [hterm, ← Complex.ofReal_sum, ← Complex.ofReal_one, Complex.ofReal_inj]
theorem isNormalizedState_iff_dotProduct {m : Type*} [Fintype m] {ψ : m → ℂ} : IsNormalizedState ψ ↔
    star ψ ⬝ᵥ ψ = 1 := by
  rw [isNormalizedState_iff_sum_mul_star]; simp only [dotProduct, Pi.star_apply, mul_comm]
theorem IsNormalizedState.sum_mul_star {m : Type*} [Fintype m] {ψ : m → ℂ} (hψ : IsNormalizedState
    ψ) : ∑ x : m, ψ x * star (ψ x) = 1 := isNormalizedState_iff_sum_mul_star.mp hψ
theorem IsNormalizedState.dotProduct_star_self {m : Type*} [Fintype m] {ψ : m → ℂ} (hψ :
    IsNormalizedState ψ) : star ψ ⬝ᵥ ψ = 1 := isNormalizedState_iff_dotProduct.mp hψ
theorem IsNormalizedState.ne_zero {m : Type*} [Fintype m] {ψ : m → ℂ} (hψ : IsNormalizedState ψ) : ψ
    ≠ 0 := by
  rintro rfl; have h0 : (0 : ℝ) = 1 := by simp [IsNormalizedState] at hψ
  norm_num at h0
theorem IsNormalizedState.nonempty {m : Type*} [Fintype m] {ψ : m → ℂ} (hψ : IsNormalizedState ψ) :
    Nonempty m := by
  by_contra h; rw [not_nonempty_iff] at h
  have h0 : (0 : ℝ) = 1 := by simp [IsNormalizedState] at hψ
  norm_num at h0
/-- The tensor-product pure state $\bigotimes_{i=1}^n \ket{\varphi_i}$ on $\mathrm{FullIdx}\,\alpha$
formed from single-subsystem states $\varphi_i : \alpha_i \to \mathbb{C}$. -/
def productState {α : Fin n → Type*} (φ : ∀ i : Fin n, α i → ℂ) : FullState α :=
  fun x ↦ ∏ i : Fin n, φ i (x i)
theorem productState_def {α : Fin n → Type*} (φ : ∀ i : Fin n, α i → ℂ) : productState φ = fun x ↦ ∏
    i : Fin n, φ i (x i) := by rfl
@[simp, grind =] theorem productState_apply {α : Fin n → Type*} (φ : ∀ i : Fin n, α i → ℂ) (x :
    FullIdx α) : productState φ x = ∏ i : Fin n, φ i (x i) := by rfl
/-- A pure state $\ket{\psi} \in \mathcal{H}_{\underline{1}\ldots\underline{n}}$ is a *product
state* if it factors as $\ket{\psi_{\underline{1}}} \otimes \cdots \otimes
\ket{\psi_{\underline{n}}}$ for single-subsystem states $\ket{\psi_{\underline{i}}} \in
\mathcal{H}_{\underline{i}}$. -/
def IsProductState {α : Fin n → Type*} (ψ : FullState α) : Prop :=
  ∃ φ : ∀ i : Fin n, α i → ℂ, ∀ x : FullIdx α, ψ x = ∏ i : Fin n, φ i (x i)
theorem isProductState_def {α : Fin n → Type*} (ψ : FullState α) : IsProductState ψ = (∃ φ : ∀ i :
    Fin n, α i → ℂ, ∀ x : FullIdx α, ψ x = ∏ i : Fin n, φ i (x i)) := by rfl
theorem isProductState_iff {α : Fin n → Type*} {ψ : FullState α} : IsProductState ψ ↔ ∃ φ : ∀ i :
    Fin n, α i → ℂ, ψ = productState φ :=
  ⟨fun ⟨φ, hφ⟩ ↦ ⟨φ, funext hφ⟩, fun ⟨φ, hφ⟩ ↦ ⟨φ, fun x ↦ congrFun hφ x⟩⟩
theorem isProductState_productState {α : Fin n → Type*} (φ : ∀ i : Fin n, α i → ℂ) : IsProductState
    (productState φ) := ⟨φ, fun _ ↦ rfl⟩
theorem isNormalizedState_productState {α : Fin n → Type*} [∀ i, Fintype (α i)] {φ : ∀ i : Fin n, α
    i → ℂ} (hφ : ∀ i, IsNormalizedState (φ i)) : IsNormalizedState (productState φ) := by
  simp only [IsNormalizedState, productState_apply, norm_prod, ← Finset.prod_pow]
  rw [(Fintype.prod_sum fun i a ↦ ‖φ i a‖ ^ 2).symm]
  exact Finset.prod_eq_one fun i _ ↦ hφ i
/-- A pure state $\ket{\psi} \in \mathcal{H}_{\underline{1}\ldots\underline{n}}$ is *entangled* if
it is not a product state. -/
def IsEntangledState {α : Fin n → Type*} (ψ : FullState α) : Prop := ¬ IsProductState ψ
theorem isEntangledState_def {α : Fin n → Type*} (ψ : FullState α) : IsEntangledState ψ = (¬
    IsProductState ψ) := by rfl
@[simp] theorem isEntangledState_iff {α : Fin n → Type*} {ψ : FullState α} : IsEntangledState ψ ↔ ¬
    IsProductState ψ := by rfl
/-- The pure-state density matrix $\rho = \ket{\psi}\bra{\psi}$ associated to a state vector $\psi :
m \to \mathbb{C}$, with matrix entries $\rho_{x,y} = \psi(x)\,\overline{\psi(y)}$. -/
def pureDensityMatrix {m : Type*} (ψ : m → ℂ) : Matrix m m ℂ := Matrix.of fun x y ↦ ψ x * star (ψ y)
theorem pureDensityMatrix_def {m : Type*} (ψ : m → ℂ) : pureDensityMatrix ψ = Matrix.of fun x y ↦ ψ
    x * star (ψ y) := by rfl
@[simp, grind =] theorem pureDensityMatrix_apply {m : Type*} (ψ : m → ℂ) (x y : m) :
    pureDensityMatrix ψ x y = ψ x * star (ψ y) := by rfl
@[simp] theorem pureDensityMatrix_zero {m : Type*} : pureDensityMatrix (0 : m → ℂ) = 0 := by
  ext; simp
theorem pureDensityMatrix_smul {m : Type*} (c : ℂ) (ψ : m → ℂ) : pureDensityMatrix (c • ψ) = (c *
    star c) • pureDensityMatrix ψ := by ext x y; simp [mul_assoc, mul_left_comm, mul_comm]
theorem pureDensityMatrix_eq_conjTranspose_mul_self {m : Type*} (ψ : m → ℂ) : pureDensityMatrix ψ =
    (Matrix.of fun (_ : Unit) (x : m) ↦ star (ψ x))ᴴ * Matrix.of fun (_ : Unit) (x : m) ↦ star (ψ x)
    := by ext x y; simp [Matrix.mul_apply]
@[simp] theorem pureDensityMatrix_conjTranspose {m : Type*} (ψ : m → ℂ) : (pureDensityMatrix ψ)ᴴ =
    pureDensityMatrix ψ := by ext x y; simp [mul_comm]
theorem isHermitian_pureDensityMatrix {m : Type*} (ψ : m → ℂ) : (pureDensityMatrix ψ).IsHermitian :=
    pureDensityMatrix_conjTranspose ψ
theorem posSemidef_pureDensityMatrix {m : Type*} [Finite m] (ψ : m → ℂ) : (pureDensityMatrix
    ψ).PosSemidef := by
  rw [pureDensityMatrix_eq_conjTranspose_mul_self]
  exact posSemidef_conjTranspose_mul_self (Matrix.of fun (_ : Unit) (x : m) ↦ star (ψ x))
@[simp] theorem trace_pureDensityMatrix {m : Type*} [Fintype m] (ψ : m → ℂ) : (pureDensityMatrix
    ψ).trace = ∑ x : m, ψ x * star (ψ x) := by simp [Matrix.trace]
theorem re_trace_pureDensityMatrix {m : Type*} [Fintype m] (ψ : m → ℂ) : RCLike.re
    (pureDensityMatrix ψ).trace = ∑ x : m, ‖ψ x‖ ^ 2 := by
  have hterm (x : m) : ψ x * star (ψ x) = ((‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [trace_pureDensityMatrix, hterm, ← Complex.ofReal_sum]; rfl
theorem pureDensityMatrix_mul_pureDensityMatrix {m : Type*} [Fintype m] (ψ φ : m → ℂ) :
    pureDensityMatrix ψ * pureDensityMatrix φ = (∑ z : m, star (ψ z) * φ z) • Matrix.of fun x y ↦ ψ
    x * star (φ y) := by
  ext x y; simp only [Matrix.mul_apply, pureDensityMatrix_apply, Matrix.smul_apply, Matrix.of_apply,
    smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun z _ ↦ by ring
theorem pureDensityMatrix_mul_self {m : Type*} [Fintype m] (ψ : m → ℂ) : pureDensityMatrix ψ *
    pureDensityMatrix ψ = (∑ x : m, ψ x * star (ψ x)) • pureDensityMatrix ψ := by
  rw [pureDensityMatrix_mul_pureDensityMatrix]; congr 1; simp [mul_comm]
theorem IsNormalizedState.trace_pureDensityMatrix {m : Type*} [Fintype m] {ψ : m → ℂ} (hψ :
    IsNormalizedState ψ) : (pureDensityMatrix ψ).trace = 1 := by
  rw [Papers.arxiv_2410_12529.trace_pureDensityMatrix, hψ.sum_mul_star]
theorem IsNormalizedState.isDensityMatrix_pureDensityMatrix {m : Type*} [Fintype m] {ψ : m → ℂ} (hψ
    : IsNormalizedState ψ) : (pureDensityMatrix ψ).IsDensityMatrix :=
  Matrix.isDensityMatrix_iff.mpr ⟨posSemidef_pureDensityMatrix ψ, hψ.trace_pureDensityMatrix⟩
theorem IsNormalizedState.pureDensityMatrix_mul_self {m : Type*} [Fintype m] {ψ : m → ℂ} (hψ :
    IsNormalizedState ψ) : pureDensityMatrix ψ * pureDensityMatrix ψ = pureDensityMatrix ψ := by
  rw [Papers.arxiv_2410_12529.pureDensityMatrix_mul_self, hψ.sum_mul_star, one_smul]
theorem IsNormalizedState.trace_pureDensityMatrix_sq {m : Type*} [Fintype m] {ψ : m → ℂ} (hψ :
    IsNormalizedState ψ) : (pureDensityMatrix ψ * pureDensityMatrix ψ).trace = 1 := by
  rw [hψ.pureDensityMatrix_mul_self, hψ.trace_pureDensityMatrix]
theorem pureDensityMatrix_productState {α : Fin n → Type*} (φ : ∀ i : Fin n, α i → ℂ) :
    pureDensityMatrix (productState φ) = Matrix.piKronecker (fun i ↦ pureDensityMatrix (φ i)) := by
  ext x y; simp [pureDensityMatrix_apply, Matrix.piKronecker_apply, star_prod,
    Finset.prod_mul_distrib]
/-- Convex combination (statistical ensemble) $\rho = \sum_a p_a \ket{\psi_a}\bra{\psi_a}$ of pure
state density matrices with weights $p : \iota \to \mathbb{R}$. -/
def ensembleDensityMatrix {m ι : Type*} [Fintype ι] (p : ι → ℝ) (ψ : ι → m → ℂ) : Matrix m m ℂ :=
  ∑ a : ι, (p a : ℂ) • pureDensityMatrix (ψ a)
theorem ensembleDensityMatrix_def {m ι : Type*} [Fintype ι] (p : ι → ℝ) (ψ : ι → m → ℂ) :
    ensembleDensityMatrix p ψ = ∑ a : ι, (p a : ℂ) • pureDensityMatrix (ψ a) := by rfl
/-- Any convex combination of normalized pure-state density matrices with nonnegative weights
summing to $1$ is a density matrix. -/
theorem isDensityMatrix_ensembleDensityMatrix {m ι : Type*} [Fintype m] [Fintype ι] {p : ι → ℝ} {ψ :
    ι → m → ℂ} (hp_nonneg : ∀ a, 0 ≤ p a) (hp_sum : ∑ a : ι, p a = 1) (hψ : ∀ a, IsNormalizedState
    (ψ a)) : (ensembleDensityMatrix p ψ).IsDensityMatrix := by
  have hrew : ensembleDensityMatrix p ψ = ∑ a : ι, p a • pureDensityMatrix (ψ a) :=
    Finset.sum_congr rfl fun a _ ↦ by ext x y; simp [RCLike.real_smul_eq_coe_mul]
  rw [Matrix.isDensityMatrix_iff]
  refine ⟨hrew ▸ posSemidef_sum _ fun a _ ↦
    (posSemidef_pureDensityMatrix (ψ a)).smul (hp_nonneg a), ?_⟩
  rw [ensembleDensityMatrix_def, trace_sum]
  simp_rw [trace_smul, (hψ _).trace_pureDensityMatrix, smul_eq_mul, mul_one,
    ← Complex.ofReal_sum, hp_sum, Complex.ofReal_one]
theorem sum_eigenvalues_of_isDensityMatrix {m : Type*} [Fintype m] [DecidableEq m] {ρ : Matrix m m
    ℂ} (hρ : ρ.IsDensityMatrix) : ∑ j : m, hρ.isHermitian.eigenvalues j = 1 := by
  have htr := hρ.re_trace
  rw [hρ.isHermitian.trace_eq_sum_eigenvalues, map_sum] at htr; simpa using htr
/-- For any density matrix $\rho$, every eigenvalue lies in $[0, 1]$. -/
theorem eigenvalue_le_one_of_isDensityMatrix {m : Type*} [Fintype m] [DecidableEq m] {ρ : Matrix m m
    ℂ} (hρ : ρ.IsDensityMatrix) (i : m) : hρ.isHermitian.eigenvalues i ≤ 1 := by
  rw [← sum_eigenvalues_of_isDensityMatrix hρ]
  exact Finset.single_le_sum (fun j _ ↦ hρ.posSemidef.eigenvalues_nonneg j) (Finset.mem_univ i)
theorem trace_mul_self_eq_sum_eigenvalues_sq {m : Type*} [Fintype m] [DecidableEq m] {ρ : Matrix m m
    ℂ} (hρ : ρ.IsHermitian) : (ρ * ρ).trace = ∑ j : m, ((hρ.eigenvalues j : ℂ)) ^ 2 := by
  rw [← sq]; exact hρ.trace_pow_eq_sum_eigenvalues_pow 2
/-- Purity bound: for any density matrix $\rho$, $\mathrm{Re}\,\mathrm{Tr}(\rho^2) \le 1$. -/
theorem re_trace_mul_self_le_one_of_isDensityMatrix {m : Type*} [Fintype m] {ρ : Matrix m m ℂ} (hρ :
    ρ.IsDensityMatrix) : RCLike.re (ρ * ρ).trace ≤ 1 := by
  classical
  rw [trace_mul_self_eq_sum_eigenvalues_sq hρ.isHermitian, ← sum_eigenvalues_of_isDensityMatrix hρ]
  simp only [← Complex.ofReal_pow, ← Complex.ofReal_sum, RCLike.re_eq_complex_re, Complex.ofReal_re]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have h0 := hρ.posSemidef.eigenvalues_nonneg j
  have h1 := eigenvalue_le_one_of_isDensityMatrix hρ j
  nlinarith
/-- For any density matrix $\rho$, $\mathrm{Tr}(\rho^2) = 1$ if and only if $\rho^2 = \rho$. -/
theorem trace_mul_self_eq_one_iff_of_isDensityMatrix {m : Type*} [Fintype m] {ρ : Matrix m m ℂ} (hρ
    : ρ.IsDensityMatrix) : (ρ * ρ).trace = 1 ↔ ρ * ρ = ρ := by
  classical
  refine ⟨fun htr ↦ ?_, fun hsq ↦ by rw [hsq, hρ.trace]⟩
  have htr_re : ∑ j : m, (hρ.isHermitian.eigenvalues j) ^ 2 = 1 := by
    have h := congrArg Complex.re htr
    rw [trace_mul_self_eq_sum_eigenvalues_sq hρ.isHermitian] at h
    simpa only [← Complex.ofReal_pow, ← Complex.ofReal_sum, Complex.ofReal_re, Complex.one_re] using
      h
  have hdiff : ∑ j : m, (hρ.isHermitian.eigenvalues j - (hρ.isHermitian.eigenvalues j) ^ 2) = 0 :=
      by
    rw [Finset.sum_sub_distrib, sum_eigenvalues_of_isDensityMatrix hρ, htr_re, sub_self]
  have heig_sq (j : m) : (hρ.isHermitian.eigenvalues j) ^ 2 = hρ.isHermitian.eigenvalues j := by
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ by
      have hk0 := hρ.posSemidef.eigenvalues_nonneg k
      have hk1 := eigenvalue_le_one_of_isDensityMatrix hρ k
      nlinarith).mp hdiff j (Finset.mem_univ j)
    linarith
  conv_lhs => rw [hρ.isHermitian.spectral_theorem]
  conv_rhs => rw [hρ.isHermitian.spectral_theorem]
  rw [← sq, ← map_pow, diagonal_pow]
  congr 2; ext j; simp [Function.comp_apply, ← Complex.ofReal_pow, heig_sq j]
/-- A density matrix $\rho$ has $\mathrm{Re}\,\mathrm{Tr}(\rho^2) < 1$ if and only if it is not a
pure state $\ket{\psi}\bra{\psi}$ (Section 2.1, Eq. (11) of `arXiv:2410.12529v1`). -/
theorem re_trace_mul_self_lt_one_iff_not_pure {m : Type*} [Fintype m] {ρ : Matrix m m ℂ}
    (hρ : ρ.IsDensityMatrix) :
    RCLike.re (ρ * ρ).trace < 1 ↔
      ¬ ∃ ψ : m → ℂ, IsNormalizedState ψ ∧ ρ = pureDensityMatrix ψ := by
  classical
  have htr_eq : (ρ * ρ).trace = ((RCLike.re (ρ * ρ).trace : ℝ) : ℂ) := by
    rw [trace_mul_self_eq_sum_eigenvalues_sq hρ.isHermitian]
    simp [← Complex.ofReal_pow, ← Complex.ofReal_sum]
  have hlt_iff_ne : RCLike.re (ρ * ρ).trace < 1 ↔ (ρ * ρ).trace ≠ 1 := by
    rw [lt_iff_le_and_ne, and_iff_right (re_trace_mul_self_le_one_of_isDensityMatrix hρ), ne_eq,
      ne_eq]
    refine not_congr ⟨fun h ↦ by rw [htr_eq, h, Complex.ofReal_one], fun h ↦ ?_⟩
    have := congrArg RCLike.re h
    simpa using this
  rw [hlt_iff_ne, not_iff_not, trace_mul_self_eq_one_iff_of_isDensityMatrix hρ]
  refine ⟨fun hsq ↦ ?_, fun ⟨ψ, hψ, hρψ⟩ ↦ hρψ ▸ hψ.pureDensityMatrix_mul_self⟩
  have htr_re : ∑ j : m, (hρ.isHermitian.eigenvalues j) ^ 2 = 1 := by
    have h := congrArg Complex.re ((trace_mul_self_eq_one_iff_of_isDensityMatrix hρ).mpr hsq)
    rw [trace_mul_self_eq_sum_eigenvalues_sq hρ.isHermitian] at h
    simpa only [← Complex.ofReal_pow, ← Complex.ofReal_sum, Complex.ofReal_re, Complex.one_re] using
      h
  have hdiff : ∑ j : m, (hρ.isHermitian.eigenvalues j - (hρ.isHermitian.eigenvalues j) ^ 2) =
    0 := by
    rw [Finset.sum_sub_distrib, sum_eigenvalues_of_isDensityMatrix hρ, htr_re, sub_self]
  have heig_bin (j : m) :
      hρ.isHermitian.eigenvalues j = 0 ∨ hρ.isHermitian.eigenvalues j = 1 := by
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ by
      have hk0 := hρ.posSemidef.eigenvalues_nonneg k
      have hk1 := eigenvalue_le_one_of_isDensityMatrix hρ k
      nlinarith).mp hdiff j (Finset.mem_univ j)
    have hmul : hρ.isHermitian.eigenvalues j * (1 - hρ.isHermitian.eigenvalues j) = 0 := by
      linarith
    rcases mul_eq_zero.mp hmul with hzero | hone
    · exact Or.inl hzero
    · exact Or.inr (by linarith)
  have hex : ∃ j₀ : m, hρ.isHermitian.eigenvalues j₀ = 1 ∧
      ∀ j : m, j ≠ j₀ → hρ.isHermitian.eigenvalues j = 0 := by
    by_contra! hall
    have hzero : ∀ j ∈ (Finset.univ : Finset m), hρ.isHermitian.eigenvalues j = 0 := by
      intro j _
      rcases heig_bin j with h0 | h1
      · exact h0
      · obtain ⟨k, hkj, hk0⟩ := hall j h1
        exfalso
        rcases heig_bin k with hk | hk
        · exact hk0 hk
        · have hle : hρ.isHermitian.eigenvalues j + hρ.isHermitian.eigenvalues k ≤
              ∑ i : m, hρ.isHermitian.eigenvalues i :=
            Finset.add_le_sum (fun i _ ↦ hρ.posSemidef.eigenvalues_nonneg i)
              (Finset.mem_univ j) (Finset.mem_univ k) hkj.symm
          rw [sum_eigenvalues_of_isDensityMatrix hρ, h1, hk] at hle
          linarith
    have hsum0 := Finset.sum_eq_zero hzero
    rw [sum_eigenvalues_of_isDensityMatrix hρ] at hsum0
    norm_num at hsum0
  obtain ⟨j₀, hj₀, hother⟩ := hex
  let U : Matrix m m ℂ := (hρ.isHermitian.eigenvectorUnitary : Matrix m m ℂ)
  refine ⟨fun x ↦ U x j₀, ?_, ?_⟩
  · rw [isNormalizedState_iff_sum_mul_star]
    have hu : star U * U = 1 := Unitary.coe_star_mul_self hρ.isHermitian.eigenvectorUnitary
    have hjj : (star U * U) j₀ j₀ = 1 := by rw [hu, Matrix.one_apply_eq]
    simpa [Matrix.mul_apply, mul_comm] using hjj
  · ext x y
    conv_lhs => rw [hρ.isHermitian.spectral_theorem]
    simp only [U, pureDensityMatrix_apply, Unitary.conjStarAlgAut_apply, Matrix.mul_apply,
      Matrix.diagonal_apply, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal, star_apply]
    rw [Finset.sum_eq_single j₀]
    · rw [Finset.sum_eq_single j₀]
      · simp [hj₀]
      · intro j _ hj
        simp [hj]
      · intro hmem
        exact (hmem (Finset.mem_univ j₀)).elim
    · intro k _ hk
      rw [Finset.sum_eq_single k]
      · simp [hother k hk]
      · intro j _ hj
        simp [hj]
      · intro hmem
        exact (hmem (Finset.mem_univ k)).elim
    · intro hmem
      exact (hmem (Finset.mem_univ j₀)).elim
end MultipartiteStates

/-! ### 2. Support Projection Operator $s_\rho$ -/
section SupportProjection
variable {m : Type*} [Fintype m] [DecidableEq m]
/-- The support projection operator $s_\rho$ projecting orthogonally onto the image of a positive
semidefinite matrix $\rho : \mathrm{Matrix}\,m\,m\,\mathbb{C}$ (and $0$ if $\rho$ is not positive
semidefinite). -/
def supportProj (ρ : Matrix m m ℂ) : Matrix m m ℂ :=
  by classical exact
    if hρ : ρ.PosSemidef then Matrix.supportIsometry hρ * (Matrix.supportIsometry hρ)ᴴ else 0
theorem supportProj_of_posSemidef {ρ : Matrix m m ℂ} (hρ : ρ.PosSemidef) : supportProj ρ =
    Matrix.supportIsometry hρ * (Matrix.supportIsometry hρ)ᴴ := by classical simp [supportProj, hρ]
theorem supportProj_of_not_posSemidef {ρ : Matrix m m ℂ} (hρ : ¬ ρ.PosSemidef) : supportProj ρ = 0
    := by classical simp [supportProj, hρ]
/-- The $a$-th orthonormal support eigenvector $\ket{\chi_a}$ of a positive semidefinite matrix
$\rho$, indexed by $a \in \mathrm{SupportIdx}\,h\rho$. -/
def supportEigenvector {ρ : Matrix m m ℂ} (hρ : ρ.PosSemidef) (a : Matrix.SupportIdx hρ) : m → ℂ :=
  fun x ↦ Matrix.supportIsometry hρ x a
@[simp, grind =] theorem supportEigenvector_apply {ρ : Matrix m m ℂ} (hρ : ρ.PosSemidef) (a :
    Matrix.SupportIdx hρ) (x : m) : supportEigenvector hρ a x = Matrix.supportIsometry hρ x a := by
    rfl
/-- The support eigenvectors $\{\ket{\chi_a}\}$ of a positive semidefinite matrix $\rho$ form an
orthonormal family. -/
theorem dotProduct_star_supportEigenvector {ρ : Matrix m m ℂ} (hρ : ρ.PosSemidef) (a b :
    Matrix.SupportIdx hρ) : star (supportEigenvector hρ a) ⬝ᵥ supportEigenvector hρ b = if a = b
    then 1 else 0 := by
  have hiso := congr_fun₂ (Matrix.conjTranspose_mul_supportIsometry hρ) a b
  simpa only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply, dotProduct, Pi.star_apply,
    supportEigenvector_apply] using hiso
theorem isNormalizedState_supportEigenvector {ρ : Matrix m m ℂ} (hρ : ρ.PosSemidef) (a :
    Matrix.SupportIdx hρ) : IsNormalizedState (supportEigenvector hρ a) := by
  simp [isNormalizedState_iff_dotProduct, dotProduct_star_supportEigenvector]
/-- Spectral decomposition $\rho = \sum_{a} \lambda_a \ket{\chi_a}\bra{\chi_a}$ of a positive
semidefinite matrix $\rho$ over its strictly positive eigenvalues. -/
theorem eq_sum_eigenvalues_smul_pureDensityMatrix {ρ : Matrix m m ℂ} (hρ : ρ.PosSemidef) : ρ = ∑ a :
    Matrix.SupportIdx hρ, (hρ.isHermitian.eigenvalues a.1 : ℂ) • pureDensityMatrix
    (supportEigenvector hρ a) := by
  conv_lhs =>
    rw [← Matrix.supportIsometry_conj_supportState hρ, Matrix.supportState_eq_diagonal]
  ext x y; rw [Matrix.mul_apply]
  simp only [Matrix.sum_apply, Matrix.smul_apply, pureDensityMatrix_apply, supportEigenvector_apply,
    conjTranspose_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Matrix.mul_diagonal, mul_assoc]; exact mul_left_comm (Matrix.supportIsometry hρ x a)
    (hρ.isHermitian.eigenvalues a.1 : ℂ) (star (Matrix.supportIsometry hρ y a))
/-- Spectral expansion $s_\rho = \sum_a \ket{\chi_a}\bra{\chi_a}$ of the support projection as the
sum of rank-one projections onto the orthonormal eigenvectors with positive eigenvalues. -/
theorem supportProj_eq_sum_pureDensityMatrix {ρ : Matrix m m ℂ} (hρ : ρ.PosSemidef) : supportProj ρ
    = ∑ a : Matrix.SupportIdx hρ, pureDensityMatrix (supportEigenvector hρ a) := by
  rw [supportProj_of_posSemidef hρ]
  ext x y; simp [Matrix.mul_apply, Matrix.sum_apply, pureDensityMatrix_apply,
    supportEigenvector_apply]
@[simp] theorem supportProj_zero : supportProj (0 : Matrix m m ℂ) = 0 := by
  rw [supportProj_of_posSemidef PosSemidef.zero]
  have hEmpty : IsEmpty (Matrix.SupportIdx (PosSemidef.zero (n := m) (R := ℂ))) := by
    refine ⟨fun ⟨k, hk⟩ ↦ ?_⟩
    have h0 : (PosSemidef.zero (n := m) (R := ℂ)).isHermitian.eigenvalues = 0 :=
      (PosSemidef.zero (n := m) (R := ℂ)).isHermitian.eigenvalues_eq_zero_iff.mpr rfl
    have h0k : (PosSemidef.zero (n := m) (R := ℂ)).isHermitian.eigenvalues k = 0 :=
      congrFun h0 k
    linarith
  ext x y; simp [Matrix.mul_apply]
@[simp] theorem supportProj_conjTranspose (ρ : Matrix m m ℂ) : (supportProj ρ)ᴴ = supportProj ρ :=
    by
  by_cases hρ : ρ.PosSemidef
  · rw [supportProj_of_posSemidef hρ, conjTranspose_mul, conjTranspose_conjTranspose]
  · rw [supportProj_of_not_posSemidef hρ, conjTranspose_zero]
theorem isHermitian_supportProj (ρ : Matrix m m ℂ) : (supportProj ρ).IsHermitian :=
    supportProj_conjTranspose ρ
@[simp] theorem supportProj_mul_self (ρ : Matrix m m ℂ) : supportProj ρ * supportProj ρ =
    supportProj ρ := by
  by_cases hρ : ρ.PosSemidef
  · rw [supportProj_of_posSemidef hρ, Matrix.mul_assoc,
      ← Matrix.mul_assoc (Matrix.supportIsometry hρ)ᴴ,
      Matrix.conjTranspose_mul_supportIsometry hρ, Matrix.one_mul]
  · rw [supportProj_of_not_posSemidef hρ, Matrix.mul_zero]
theorem posSemidef_supportProj (ρ : Matrix m m ℂ) : (supportProj ρ).PosSemidef := by
  rw [← supportProj_mul_self ρ]; nth_rw 1 [← supportProj_conjTranspose ρ]
  exact posSemidef_conjTranspose_mul_self (supportProj ρ)
theorem posSemidef_one_sub_supportProj (ρ : Matrix m m ℂ) : (1 - supportProj ρ).PosSemidef := by
  by_cases hρ : ρ.PosSemidef
  · rw [supportProj_of_posSemidef hρ]
    exact Matrix.posSemidef_one_sub_supportIsometry_mul_conjTranspose hρ
  · rw [supportProj_of_not_posSemidef hρ, sub_zero]; exact PosSemidef.one
theorem one_sub_supportProj_mul_self {ρ : Matrix m m ℂ} (hρ : ρ.PosSemidef) : (1 - supportProj ρ) *
    ρ = 0 := by
  rw [supportProj_of_posSemidef hρ]; exact Matrix.one_sub_supportIsometry_mul_conjTranspose_mul hρ
theorem supportProj_mul_of_posSemidef {ρ : Matrix m m ℂ} (hρ : ρ.PosSemidef) : supportProj ρ * ρ = ρ
    := by
  have h := one_sub_supportProj_mul_self hρ
  rw [sub_mul, Matrix.one_mul, sub_eq_zero] at h; exact h.symm
theorem mul_supportProj_of_posSemidef {ρ : Matrix m m ℂ} (hρ : ρ.PosSemidef) : ρ * supportProj ρ = ρ
    := by
  have h := congrArg conjTranspose (supportProj_mul_of_posSemidef hρ)
  simpa only [conjTranspose_mul, supportProj_conjTranspose, hρ.isHermitian.eq] using h
@[simp] theorem trace_supportProj {ρ : Matrix m m ℂ} (hρ : ρ.PosSemidef) : (supportProj ρ).trace =
    Fintype.card (Matrix.SupportIdx hρ) := by
  rw [supportProj_of_posSemidef hρ, Matrix.trace_mul_comm, Matrix.conjTranspose_mul_supportIsometry
    hρ, trace_one]
/-- The Moore-Penrose pseudoinverse $\rho^+ = \sum_{a} \lambda_a^{-1} \ket{\chi_a}\bra{\chi_a}$ of a
positive semidefinite matrix $\rho$ on its support subspace. -/
def supportPseudoinv {ρ : Matrix m m ℂ} (hρ : ρ.PosSemidef) : Matrix m m ℂ :=
  Matrix.supportIsometry hρ *
    Matrix.diagonal (fun k : Matrix.SupportIdx hρ ↦ ((hρ.isHermitian.eigenvalues k.1 : ℂ))⁻¹) *
    (Matrix.supportIsometry hρ)ᴴ
theorem mul_supportPseudoinv {ρ : Matrix m m ℂ} (hρ : ρ.PosSemidef) : ρ * supportPseudoinv hρ =
    supportProj ρ := by
  let W := Matrix.supportIsometry hρ
  let D : Matrix (Matrix.SupportIdx hρ) (Matrix.SupportIdx hρ) ℂ :=
    Matrix.diagonal (fun k ↦ (hρ.isHermitian.eigenvalues k.1 : ℂ))
  let Dinv : Matrix (Matrix.SupportIdx hρ) (Matrix.SupportIdx hρ) ℂ :=
    Matrix.diagonal (fun k ↦ ((hρ.isHermitian.eigenvalues k.1 : ℂ))⁻¹)
  have hDD : D * Dinv = 1 := by
    dsimp only [D, Dinv]; rw [diagonal_mul_diagonal]
    have hfun : (fun k : Matrix.SupportIdx hρ ↦ (hρ.isHermitian.eigenvalues k.1 : ℂ) *
        (hρ.isHermitian.eigenvalues k.1 : ℂ)⁻¹) = fun _ ↦ 1 :=
      funext fun k ↦ mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (ne_of_gt k.2))
    rw [hfun, diagonal_one]
  conv_lhs =>
    lhs; rw [← Matrix.supportIsometry_conj_supportState hρ, Matrix.supportState_eq_diagonal]
  rw [supportPseudoinv, supportProj_of_posSemidef hρ]
  change (W * D * Wᴴ) * (W * Dinv * Wᴴ) = W * Wᴴ
  calc (W * D * Wᴴ) * (W * Dinv * Wᴴ)
      = W * D * (Wᴴ * W) * Dinv * Wᴴ := by simp only [Matrix.mul_assoc]
    _ = W * (D * Dinv) * Wᴴ := by
        rw [Matrix.conjTranspose_mul_supportIsometry hρ, Matrix.mul_one, Matrix.mul_assoc W D Dinv]
    _ = W * Wᴴ := by rw [hDD, Matrix.mul_one]
theorem supportPseudoinv_mul {ρ : Matrix m m ℂ} (hρ : ρ.PosSemidef) : supportPseudoinv hρ * ρ =
    supportProj ρ := by
  let W := Matrix.supportIsometry hρ
  let D : Matrix (Matrix.SupportIdx hρ) (Matrix.SupportIdx hρ) ℂ :=
    Matrix.diagonal (fun k ↦ (hρ.isHermitian.eigenvalues k.1 : ℂ))
  let Dinv : Matrix (Matrix.SupportIdx hρ) (Matrix.SupportIdx hρ) ℂ :=
    Matrix.diagonal (fun k ↦ ((hρ.isHermitian.eigenvalues k.1 : ℂ))⁻¹)
  have hDD : Dinv * D = 1 := by
    dsimp only [D, Dinv]; rw [diagonal_mul_diagonal]
    have hfun : (fun k : Matrix.SupportIdx hρ ↦ (hρ.isHermitian.eigenvalues k.1 : ℂ)⁻¹ *
        (hρ.isHermitian.eigenvalues k.1 : ℂ)) = fun _ ↦ 1 :=
      funext fun k ↦ inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (ne_of_gt k.2))
    rw [hfun, diagonal_one]
  conv_lhs =>
    rhs; rw [← Matrix.supportIsometry_conj_supportState hρ, Matrix.supportState_eq_diagonal]
  rw [supportPseudoinv, supportProj_of_posSemidef hρ]
  change (W * Dinv * Wᴴ) * (W * D * Wᴴ) = W * Wᴴ
  calc (W * Dinv * Wᴴ) * (W * D * Wᴴ)
      = W * Dinv * (Wᴴ * W) * D * Wᴴ := by simp only [Matrix.mul_assoc]
    _ = W * (Dinv * D) * Wᴴ := by
        rw [Matrix.conjTranspose_mul_supportIsometry hρ, Matrix.mul_one, Matrix.mul_assoc W Dinv D]
    _ = W * Wᴴ := by rw [hDD, Matrix.mul_one]
/-- Left kernel equivalence: for any positive semidefinite $\rho$, $s_\rho A = 0 \iff \rho A = 0$.
-/
theorem supportProj_mul_eq_zero_iff {l : Type*} {ρ : Matrix m m ℂ} (hρ : ρ.PosSemidef) (A : Matrix m
    l ℂ) : supportProj ρ * A = 0 ↔ ρ * A = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← mul_supportProj_of_posSemidef hρ, Matrix.mul_assoc, h, Matrix.mul_zero]
  · rw [← supportPseudoinv_mul hρ, Matrix.mul_assoc, h, Matrix.mul_zero]
/-- Right kernel equivalence: for any positive semidefinite $\rho$, $A s_\rho = 0 \iff A \rho = 0$.
-/
theorem mul_supportProj_eq_zero_iff {l : Type*} {ρ : Matrix m m ℂ} (hρ : ρ.PosSemidef) (A : Matrix l
    m ℂ) : A * supportProj ρ = 0 ↔ A * ρ = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← supportProj_mul_of_posSemidef hρ, ← Matrix.mul_assoc, h, Matrix.zero_mul]
  · rw [← mul_supportPseudoinv hρ, ← Matrix.mul_assoc, h, Matrix.zero_mul]
/-- Range characterization: $s_\rho A = A$ if and only if $A = \rho B$ for some matrix $B$. -/
theorem supportProj_mul_eq_self_iff {l : Type*} {ρ : Matrix m m ℂ} (hρ : ρ.PosSemidef) (A : Matrix m
    l ℂ) : supportProj ρ * A = A ↔ ∃ B : Matrix m l ℂ, A = ρ * B := by
  refine ⟨fun h ↦ ⟨supportPseudoinv hρ * A, ?_⟩, fun ⟨B, hB⟩ ↦ ?_⟩
  · rw [← Matrix.mul_assoc, mul_supportPseudoinv hρ, h]
  · rw [hB, ← Matrix.mul_assoc, supportProj_mul_of_posSemidef hρ]
/-- Any Hermitian idempotent projection matrix $P$ equals its own support projection $s_P = P$. -/
theorem supportProj_eq_self_of_isHermitian_of_mul_self {P : Matrix m m ℂ} (hHerm : P.IsHermitian)
    (hIdem : P * P = P) : supportProj P = P := by
  have hPSD : P.PosSemidef := by
    rw [← hIdem]; nth_rw 1 [← hHerm.eq]; exact posSemidef_conjTranspose_mul_self P
  have h1 : (1 - P) * P = 0 := by rw [sub_mul, Matrix.one_mul, hIdem, sub_self]
  have h2 : (1 - P) * supportProj P = 0 := (mul_supportProj_eq_zero_iff hPSD (1 - P)).mpr h1
  rw [sub_mul, Matrix.one_mul, sub_eq_zero] at h2; rw [h2, mul_supportProj_of_posSemidef hPSD]
@[simp] theorem supportProj_supportProj (ρ : Matrix m m ℂ) : supportProj (supportProj ρ) =
    supportProj ρ :=
  supportProj_eq_self_of_isHermitian_of_mul_self
    (isHermitian_supportProj ρ) (supportProj_mul_self ρ)
/-- For a normalized pure state $\ket{\psi}$, the pure-state density matrix $\rho =
\ket{\psi}\bra{\psi}$ is already a rank-one projection, so $s_\rho = \rho$. -/
theorem IsNormalizedState.supportProj_pureDensityMatrix {ψ : m → ℂ} (hψ : IsNormalizedState ψ) :
    supportProj (pureDensityMatrix ψ) = pureDensityMatrix ψ :=
  supportProj_eq_self_of_isHermitian_of_mul_self
    (isHermitian_pureDensityMatrix ψ) hψ.pureDensityMatrix_mul_self
omit [DecidableEq m] in
/-- A density matrix $\rho$ satisfies $\rho^2 = \rho$ if and only if $\rho = \ket{\psi}\bra{\psi}$
for some normalized state vector $\psi$. -/
theorem exists_pureDensityMatrix_iff_mul_self_eq_self {ρ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix) :
    (∃ ψ : m → ℂ, IsNormalizedState ψ ∧ ρ = pureDensityMatrix ψ) ↔ ρ * ρ = ρ := by
  classical
  refine ⟨fun ⟨ψ, hψ, hρψ⟩ ↦ hρψ ▸ hψ.pureDensityMatrix_mul_self, fun hsq ↦ ?_⟩
  have hsupp : supportProj ρ = ρ :=
    supportProj_eq_self_of_isHermitian_of_mul_self hρ.isHermitian hsq
  have hcard : Fintype.card (Matrix.SupportIdx hρ.posSemidef) = 1 := by
    have htr := trace_supportProj hρ.posSemidef
    rw [hsupp, hρ.trace] at htr; exact_mod_cast htr.symm
  obtain ⟨a₀, ha₀⟩ := Fintype.card_eq_one_iff.mp hcard
  refine ⟨supportEigenvector hρ.posSemidef a₀,
    isNormalizedState_supportEigenvector hρ.posSemidef a₀, ?_⟩
  conv_lhs => rw [← hsupp]
  rw [supportProj_eq_sum_pureDensityMatrix hρ.posSemidef, Finset.sum_eq_single a₀]
  · intro b _ hb; exact (hb (ha₀ b)).elim
  · intro hmem; exact (hmem (Finset.mem_univ a₀)).elim
end SupportProjection

/-! ### 3. Subsystem Splits, Partial Trace, Reduced Density Matrices, and Support Compatibility -/
section PartialTraceAndCompatibility
variable {n : ℕ} {α : Fin n → Type*}
/-- Coordinate restriction from $\mathrm{SubsysIdx}\,\alpha\,J$ to $\mathrm{SubsysIdx}\,\alpha\,I$
for $I \subseteq J$. -/
def restrictSubsys {I J : Finset (Fin n)} (hIJ : I ⊆ J) (x : SubsysIdx α J) : SubsysIdx α I :=
  fun i : I ↦ x ⟨i.1, hIJ i.2⟩
theorem restrictSubsys_def {I J : Finset (Fin n)} (hIJ : I ⊆ J) (x : SubsysIdx α J) : restrictSubsys
    hIJ x = fun i : I ↦ x ⟨i.1, hIJ i.2⟩ := by rfl
@[simp, grind =] theorem restrictSubsys_apply {I J : Finset (Fin n)} (hIJ : I ⊆ J) (x : SubsysIdx α
    J) (i : I) : restrictSubsys hIJ x i = x ⟨i.1, hIJ i.2⟩ := by rfl
@[simp] theorem restrictSubsys_refl {I : Finset (Fin n)} (x : SubsysIdx α I) : restrictSubsys
    (Finset.Subset.refl I) x = x := by rfl
@[simp] theorem restrictSubsys_trans {I J K : Finset (Fin n)} (hIJ : I ⊆ J) (hJK : J ⊆ K) (x :
    SubsysIdx α K) : restrictSubsys hIJ (restrictSubsys hJK x) = restrictSubsys (hIJ.trans hJK) x :=
    by rfl
/-- Canonical splitting equivalence $\mathrm{SubsysIdx}\,\alpha\,J \simeq
\mathrm{SubsysIdx}\,\alpha\,I \times \mathrm{SubsysIdx}\,\alpha\,(J \setminus I)$ for $I \subseteq
J$. -/
def subsysSplitOfSubset {I J : Finset (Fin n)} (hIJ : I ⊆ J) : SubsysIdx α J ≃ SubsysIdx α I ×
    SubsysIdx α (J \ I) where
  toFun x := (restrictSubsys hIJ x, restrictSubsys Finset.sdiff_subset x)
  invFun p j :=
    if hj : j.1 ∈ I then p.1 ⟨j.1, hj⟩ else p.2 ⟨j.1, Finset.mem_sdiff.mpr ⟨j.2, hj⟩⟩
  left_inv x := by ext j; dsimp only [restrictSubsys]; split_ifs <;> rfl
  right_inv := by
    rintro ⟨x, z⟩; ext i
    · dsimp only [restrictSubsys]; split_ifs with h
      · rfl
      · exact (h i.2).elim
    · dsimp only [restrictSubsys]; split_ifs with h
      · exact ((Finset.mem_sdiff.mp i.2).2 h).elim
      · rfl
@[simp, grind =] theorem subsysSplitOfSubset_apply_fst {I J : Finset (Fin n)} (hIJ : I ⊆ J) (x :
    SubsysIdx α J) : (subsysSplitOfSubset hIJ x).1 = restrictSubsys hIJ x := by rfl
@[simp, grind =] theorem subsysSplitOfSubset_apply_snd {I J : Finset (Fin n)} (hIJ : I ⊆ J) (x :
    SubsysIdx α J) : (subsysSplitOfSubset hIJ x).2 = restrictSubsys (Finset.sdiff_subset : J \ I ⊆
    J) x := by rfl
@[simp] theorem restrictSubsys_subsysSplitOfSubset_symm_left {I J : Finset (Fin n)} (hIJ : I ⊆ J) (x
    : SubsysIdx α I) (z : SubsysIdx α (J \ I)) : restrictSubsys hIJ ((subsysSplitOfSubset hIJ).symm
    (x, z)) = x := congrArg Prod.fst ((subsysSplitOfSubset hIJ).apply_symm_apply (x, z))
@[simp] theorem restrictSubsys_subsysSplitOfSubset_symm_right {I J : Finset (Fin n)} (hIJ : I ⊆ J)
    (x : SubsysIdx α I) (z : SubsysIdx α (J \ I)) : restrictSubsys (Finset.sdiff_subset : J \ I ⊆ J)
    ((subsysSplitOfSubset hIJ).symm (x, z)) = z :=
  congrArg Prod.snd ((subsysSplitOfSubset hIJ).apply_symm_apply (x, z))
/-- Canonical global splitting equivalence $\mathrm{FullIdx}\,\alpha \simeq
\mathrm{SubsysIdx}\,\alpha\,I \times \mathrm{SubsysIdx}\,\alpha\,I^c$. -/
def subsysSplit (I : Finset (Fin n)) : FullIdx α ≃ SubsysIdx α I × SubsysIdx α Iᶜ where
  toFun x := (fun i ↦ x i.1, fun i ↦ x i.1)
  invFun p j := if hj : j ∈ I then p.1 ⟨j, hj⟩ else p.2 ⟨j, Finset.mem_compl.mpr hj⟩
  left_inv x := by ext j; dsimp only; split_ifs <;> rfl
  right_inv := by
    rintro ⟨x, z⟩; ext i
    · dsimp only; split_ifs with h
      · rfl
      · exact (h i.2).elim
    · dsimp only; split_ifs with h
      · exact (Finset.mem_compl.mp i.2 h).elim
      · rfl
@[simp, grind =] theorem subsysSplit_apply_fst (I : Finset (Fin n)) (x : FullIdx α) (i : I) :
    (subsysSplit I x).1 i = x i.1 := by rfl
@[simp, grind =] theorem subsysSplit_apply_snd (I : Finset (Fin n)) (x : FullIdx α)
    (i : (Iᶜ : Finset (Fin n))) :
    (subsysSplit I x).2 i = x i.1 := by rfl
@[simp, grind =] theorem subsysSplit_symm_apply (I : Finset (Fin n))
    (p : SubsysIdx α I × SubsysIdx α Iᶜ) (j : Fin n) :
    (subsysSplit I).symm p j =
      if hj : j ∈ I then p.1 ⟨j, hj⟩ else p.2 ⟨j, Finset.mem_compl.mpr hj⟩ := by rfl
/-- Equivalence between `FullIdx α` and `SubsysIdx α Finset.univ`. -/
def fullIdxEquivSubsysUniv : FullIdx α ≃ SubsysIdx α Finset.univ where
  toFun x i := x i.1
  invFun x i := x ⟨i, Finset.mem_univ i⟩
  left_inv _ := rfl
  right_inv _ := rfl
section LiftSubsysOpBasic
variable [∀ i, DecidableEq (α i)]
/-- Lift an operator $A$ on subsystem $I$ to $A \otimes \mathbb{I}_{J \setminus I}$ on a larger
subsystem $J \supseteq I$. -/
def liftSubsysOp {I J : Finset (Fin n)} (hIJ : I ⊆ J) (A : SubsysOp α I) : SubsysOp α J :=
  (A ⊗ₖ (1 : SubsysOp α (J \ I))).submatrix
    (subsysSplitOfSubset hIJ) (subsysSplitOfSubset hIJ)
theorem liftSubsysOp_def {I J : Finset (Fin n)} (hIJ : I ⊆ J) (A : SubsysOp α I) : liftSubsysOp hIJ
    A = (A ⊗ₖ (1 : SubsysOp α (J \ I))).submatrix (subsysSplitOfSubset hIJ) (subsysSplitOfSubset
    hIJ) := by rfl
@[simp, grind =] theorem liftSubsysOp_apply {I J : Finset (Fin n)} (hIJ : I ⊆ J) (A : SubsysOp α I)
    (x y : SubsysIdx α J) : liftSubsysOp hIJ A x y = if restrictSubsys (Finset.sdiff_subset : J \ I
    ⊆ J) x = restrictSubsys (Finset.sdiff_subset : J \ I ⊆ J) y then A (restrictSubsys hIJ x)
    (restrictSubsys hIJ y) else 0 := by simp [liftSubsysOp_def, Matrix.one_apply]
@[simp] theorem submatrix_subsysSplitOfSubset_liftSubsysOp {I J : Finset (Fin n)} (hIJ : I ⊆ J) (A :
    SubsysOp α I) : (liftSubsysOp hIJ A).submatrix (subsysSplitOfSubset hIJ).symm
    (subsysSplitOfSubset hIJ).symm = A ⊗ₖ (1 : SubsysOp α (J \ I)) := by
  ext p q; simp [liftSubsysOp_def]
@[simp] theorem liftSubsysOp_zero {I J : Finset (Fin n)} (hIJ : I ⊆ J) : liftSubsysOp hIJ (0 :
    SubsysOp α I) = 0 := by ext; simp
@[simp] theorem liftSubsysOp_one {I J : Finset (Fin n)} (hIJ : I ⊆ J) : liftSubsysOp hIJ (1 :
    SubsysOp α I) = 1 := by
  ext x y; simp only [liftSubsysOp_def, submatrix_apply, one_kronecker_one, Matrix.one_apply,
    (subsysSplitOfSubset hIJ).injective.eq_iff]
@[simp] theorem liftSubsysOp_add {I J : Finset (Fin n)} (hIJ : I ⊆ J) (A B : SubsysOp α I) :
    liftSubsysOp hIJ (A + B) = liftSubsysOp hIJ A + liftSubsysOp hIJ B := by
  ext x y; simp only [liftSubsysOp_apply, Matrix.add_apply]; split_ifs <;> simp
@[simp] theorem liftSubsysOp_sub {I J : Finset (Fin n)} (hIJ : I ⊆ J) (A B : SubsysOp α I) :
    liftSubsysOp hIJ (A - B) = liftSubsysOp hIJ A - liftSubsysOp hIJ B := by
  ext x y; simp only [liftSubsysOp_apply, Matrix.sub_apply]; split_ifs <;> simp
@[simp] theorem liftSubsysOp_smul {I J : Finset (Fin n)} (hIJ : I ⊆ J) (c : ℂ) (A : SubsysOp α I) :
    liftSubsysOp hIJ (c • A) = c • liftSubsysOp hIJ A := by
  ext x y; simp only [liftSubsysOp_apply, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> simp
@[simp] theorem liftSubsysOp_conjTranspose {I J : Finset (Fin n)} (hIJ : I ⊆ J) (A : SubsysOp α I) :
    liftSubsysOp hIJ Aᴴ = (liftSubsysOp hIJ A)ᴴ := by
  ext x y; simp only [liftSubsysOp_apply, conjTranspose_apply, eq_comm]; split_ifs <;> simp
theorem PosSemidef.liftSubsysOp [∀ i, Finite (α i)] {I J : Finset (Fin n)} (hIJ : I ⊆ J) {A :
    SubsysOp α I} (hA : A.PosSemidef) : (Papers.arxiv_2410_12529.liftSubsysOp hIJ A).PosSemidef :=
  (hA.kronecker PosSemidef.one).submatrix _
theorem liftSubsysOp_sum {ι : Type*} {I J : Finset (Fin n)} (hIJ : I ⊆ J) (s : Finset ι) (f : ι →
    SubsysOp α I) : liftSubsysOp hIJ (∑ a ∈ s, f a) = ∑ a ∈ s, liftSubsysOp hIJ (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, liftSubsysOp_add, ih, Finset.sum_insert ha]
/-- Functoriality of subsystem operator lifts: for $I \subseteq J \subseteq K$, lifting from $I$ to
$J$ and then from $J$ to $K$ coincides with lifting directly from $I$ to $K$. -/
theorem liftSubsysOp_liftSubsysOp {I J K : Finset (Fin n)} (hIJ : I ⊆ J) (hJK : J ⊆ K) (A : SubsysOp
    α I) : liftSubsysOp hJK (liftSubsysOp hIJ A) = liftSubsysOp (hIJ.trans hJK) A := by
  ext x y; simp only [liftSubsysOp_apply]
  have hiff : (restrictSubsys (Finset.sdiff_subset : K \ J ⊆ K) x = restrictSubsys
      (Finset.sdiff_subset : K \ J ⊆ K) y ∧ restrictSubsys (Finset.sdiff_subset : J \ I ⊆ J)
      (restrictSubsys hJK x) = restrictSubsys (Finset.sdiff_subset : J \ I ⊆ J) (restrictSubsys hJK
      y)) ↔ restrictSubsys (Finset.sdiff_subset : K \ I ⊆ K) x = restrictSubsys (Finset.sdiff_subset
      : K \ I ⊆ K) y := by
    simp only [funext_iff, restrictSubsys_apply, Subtype.forall]
    refine ⟨fun ⟨hKJ, hJI⟩ k hkKI ↦ ?_, fun hKI ↦ ⟨fun k hkKJ ↦ ?_, fun k hkJI ↦ ?_⟩⟩
    · by_cases hkJ : k ∈ J
      · exact hJI k (Finset.mem_sdiff.mpr ⟨hkJ, (Finset.mem_sdiff.mp hkKI).2⟩)
      · exact hKJ k (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hkKI).1, hkJ⟩)
    · exact hKI k (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hkKJ).1,
        fun hkI ↦ (Finset.mem_sdiff.mp hkKJ).2 (hIJ hkI)⟩)
    · exact hKI k (Finset.mem_sdiff.mpr ⟨hJK (Finset.mem_sdiff.mp hkJI).1,
        (Finset.mem_sdiff.mp hkJI).2⟩)
  by_cases h1 : restrictSubsys (Finset.sdiff_subset : K \ J ⊆ K) x =
      restrictSubsys (Finset.sdiff_subset : K \ J ⊆ K) y
  · by_cases h2 : restrictSubsys (Finset.sdiff_subset : J \ I ⊆ J) (restrictSubsys hJK x) =
        restrictSubsys (Finset.sdiff_subset : J \ I ⊆ J) (restrictSubsys hJK y)
    · have h3 := hiff.mp ⟨h1, h2⟩
      simp only [h1, h2, h3, ↓reduceIte, restrictSubsys_trans]
    · have h3 : ¬ (restrictSubsys (Finset.sdiff_subset : K \ I ⊆ K) x =
          restrictSubsys (Finset.sdiff_subset : K \ I ⊆ K) y) := fun hc ↦ h2 (hiff.mpr hc).2
      simp only [h1, h2, h3, ↓reduceIte]
  · have h3 : ¬ (restrictSubsys (Finset.sdiff_subset : K \ I ⊆ K) x =
        restrictSubsys (Finset.sdiff_subset : K \ I ⊆ K) y) := fun hc ↦ h1 (hiff.mpr hc).1
    simp only [h1, h3, ↓reduceIte]
end LiftSubsysOpBasic
section WithFintype
variable [∀ i, Fintype (α i)]
/-- Partial trace $\mathrm{tr}_{J \setminus I}(\mathcal{O})$ from subsystem $J$ to a subset $I
\subseteq J$. -/
def partialTraceSubsys {I J : Finset (Fin n)} (hIJ : I ⊆ J) (O : SubsysOp α J) : SubsysOp α I :=
  Matrix.partialTraceRight
    (O.submatrix (subsysSplitOfSubset hIJ).symm (subsysSplitOfSubset hIJ).symm)
theorem partialTraceSubsys_def {I J : Finset (Fin n)} (hIJ : I ⊆ J) (O : SubsysOp α J) :
    partialTraceSubsys hIJ O = Matrix.partialTraceRight (O.submatrix (subsysSplitOfSubset hIJ).symm
    (subsysSplitOfSubset hIJ).symm) := by rfl
@[simp, grind =] theorem partialTraceSubsys_apply {I J : Finset (Fin n)} (hIJ : I ⊆ J) (O : SubsysOp
    α J) (x y : SubsysIdx α I) : partialTraceSubsys hIJ O x y = ∑ z : SubsysIdx α (J \ I), O
    ((subsysSplitOfSubset hIJ).symm (x, z)) ((subsysSplitOfSubset hIJ).symm (y, z)) := by
  simp [partialTraceSubsys_def]
@[simp] theorem partialTraceSubsys_zero {I J : Finset (Fin n)} (hIJ : I ⊆ J) : partialTraceSubsys
    hIJ (0 : SubsysOp α J) = 0 := by ext; simp
@[simp] theorem partialTraceSubsys_add {I J : Finset (Fin n)} (hIJ : I ⊆ J) (O₁ O₂ : SubsysOp α J) :
    partialTraceSubsys hIJ (O₁ + O₂) = partialTraceSubsys hIJ O₁ + partialTraceSubsys hIJ O₂ := by
  ext; simp [Finset.sum_add_distrib]
@[simp] theorem partialTraceSubsys_smul {I J : Finset (Fin n)} (hIJ : I ⊆ J) (c : ℂ) (O : SubsysOp α
    J) : partialTraceSubsys hIJ (c • O) = c • partialTraceSubsys hIJ O := by ext; simp
    [Finset.mul_sum]
@[simp] theorem partialTraceSubsys_conjTranspose {I J : Finset (Fin n)} (hIJ : I ⊆ J) (O : SubsysOp
    α J) : partialTraceSubsys hIJ Oᴴ = (partialTraceSubsys hIJ O)ᴴ := by ext; simp
@[simp] theorem trace_partialTraceSubsys {I J : Finset (Fin n)} (hIJ : I ⊆ J) (O : SubsysOp α J) :
    (partialTraceSubsys hIJ O).trace = O.trace := by
  rw [partialTraceSubsys_def, trace_partialTraceRight]
  simp only [trace, diag_apply, submatrix_apply]
  exact Equiv.sum_comp (subsysSplitOfSubset hIJ).symm fun x ↦ O x x
theorem PosSemidef.partialTraceSubsys {I J : Finset (Fin n)} (hIJ : I ⊆ J) {O : SubsysOp α J} (hO :
    O.PosSemidef) : (Papers.arxiv_2410_12529.partialTraceSubsys hIJ O).PosSemidef :=
  (hO.submatrix _).partialTraceRight
theorem IsDensityMatrix.partialTraceSubsys {I J : Finset (Fin n)} (hIJ : I ⊆ J) {O : SubsysOp α J}
    (hO : O.IsDensityMatrix) : (Papers.arxiv_2410_12529.partialTraceSubsys hIJ O).IsDensityMatrix
    :=
  Matrix.isDensityMatrix_iff.mpr
    ⟨PosSemidef.partialTraceSubsys hIJ hO.posSemidef,
      (trace_partialTraceSubsys hIJ O).trans hO.trace⟩
/-- Global partial trace $\mathrm{tr}_{I^c}(\mathcal{O})$ from the full $n$-partite Hilbert space to
subsystem $I \subseteq \{1, \ldots, n\}$. -/
def partialTraceTo (I : Finset (Fin n)) (O : FullOp α) : SubsysOp α I :=
  Matrix.partialTraceRight (O.submatrix (subsysSplit I).symm (subsysSplit I).symm)
theorem partialTraceTo_def (I : Finset (Fin n)) (O : FullOp α) : partialTraceTo I O =
    Matrix.partialTraceRight (O.submatrix (subsysSplit I).symm (subsysSplit I).symm) := by rfl
@[simp, grind =] theorem partialTraceTo_apply (I : Finset (Fin n)) (O : FullOp α) (x y : SubsysIdx α
    I) : partialTraceTo I O x y = ∑ z : SubsysIdx α Iᶜ, O ((subsysSplit I).symm (x, z))
    ((subsysSplit I).symm (y, z)) := by simp [partialTraceTo_def]
@[simp] theorem trace_partialTraceTo (I : Finset (Fin n)) (O : FullOp α) : (partialTraceTo I
    O).trace = O.trace := by
  rw [partialTraceTo_def, trace_partialTraceRight]; simp only [trace, diag_apply, submatrix_apply]
  exact Equiv.sum_comp (subsysSplit I).symm fun x ↦ O x x
theorem PosSemidef.partialTraceTo (I : Finset (Fin n)) {O : FullOp α} (hO : O.PosSemidef) :
    (Papers.arxiv_2410_12529.partialTraceTo I O).PosSemidef := (hO.submatrix _).partialTraceRight
theorem IsDensityMatrix.partialTraceTo (I : Finset (Fin n)) {O : FullOp α} (hO : O.IsDensityMatrix)
    : (Papers.arxiv_2410_12529.partialTraceTo I O).IsDensityMatrix :=
  Matrix.isDensityMatrix_iff.mpr
    ⟨PosSemidef.partialTraceTo I hO.posSemidef, (trace_partialTraceTo I O).trans hO.trace⟩
/-- Single-subsystem partial trace $\mathrm{tr}_{\underline{k}}(\mathcal{O}_{\underline{1}\ldots
\underline{n}})$ tracing out subsystem $k$ to obtain an operator on
$\mathcal{H}_{\underline{1}\ldots\slashed{\underline{k}}\ldots\underline{n}}$. -/
def partialTraceSingle (k : Fin n) (O : FullOp α) : SubsysOp α ({k}ᶜ) := partialTraceTo ({k}ᶜ) O
theorem partialTraceSingle_def (k : Fin n) (O : FullOp α) : partialTraceSingle k O = partialTraceTo
    ({k}ᶜ) O := by rfl
/-- Expansion-coefficient formula for the single-subsystem partial trace
$\mathrm{tr}_{\underline{k}}(\mathcal{O})$ (Section 2.1, Eq. (19) of `arXiv:2410.12529v1`): summing
diagonal entries over subsystem $k$. -/
@[simp, grind =] theorem partialTraceSingle_apply (k : Fin n)
    (O : FullOp α) (x y : SubsysIdx α ({k}ᶜ)) :
    partialTraceSingle k O x y =
      ∑ a : α k,
        O (fun i ↦ if hi : i = k then hi ▸ a else x ⟨i, Finset.mem_compl.mpr
            (Finset.notMem_singleton.mpr hi)⟩)
          (fun i ↦ if hi : i = k then hi ▸ a else y ⟨i, Finset.mem_compl.mpr
            (Finset.notMem_singleton.mpr hi)⟩) := by
  let e : α k ≃ SubsysIdx α ({k}ᶜ)ᶜ :=
    { toFun := fun a i ↦
        have hik : i.1 = k := by
          have hi := i.2
          simp only [Finset.mem_compl, Finset.mem_singleton, not_not] at hi
          exact hi
        cast (congrArg α hik.symm) a
      invFun := fun z ↦ z ⟨k, by simp⟩
      left_inv := fun a ↦ by simp
      right_inv := fun z ↦ by
        ext ⟨i, hi⟩
        have hik : i = k := by
          simp only [Finset.mem_compl, Finset.mem_singleton, not_not] at hi
          exact hi
        subst hik
        simp }
  rw [partialTraceSingle_def, partialTraceTo_apply, ← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hcomp (u : SubsysIdx α ({k}ᶜ)) :
      (subsysSplit ({k}ᶜ)).symm (u, e a) =
        fun i ↦ if hi : i = k then hi ▸ a else u ⟨i, Finset.mem_compl.mpr
          (Finset.notMem_singleton.mpr hi)⟩ := by
    ext i
    simp only [subsysSplit_symm_apply, Finset.mem_compl, Finset.mem_singleton]
    by_cases hik : i = k
    · subst hik; simp [e]
    · simp [hik]
  rw [hcomp x, hcomp y]
private def sdiffSplitEquiv {I J K : Finset (Fin n)} (hIJ : I ⊆ J) (hJK : J ⊆ K) : SubsysIdx α (J \
    I) × SubsysIdx α (K \ J) ≃ SubsysIdx α (K \ I) where
  toFun p k :=
    if hk : k.1 ∈ J then
      p.1 ⟨k.1, Finset.mem_sdiff.mpr ⟨hk, (Finset.mem_sdiff.mp k.2).2⟩⟩
    else
      p.2 ⟨k.1, Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp k.2).1, hk⟩⟩
  invFun z :=
    (fun j ↦ z ⟨j.1, Finset.mem_sdiff.mpr ⟨hJK (Finset.mem_sdiff.mp j.2).1,
        (Finset.mem_sdiff.mp j.2).2⟩⟩,
     fun k ↦ z ⟨k.1, Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp k.2).1,
        fun hkI ↦ (Finset.mem_sdiff.mp k.2).2 (hIJ hkI)⟩⟩)
  left_inv := by
    rintro ⟨z₁, z₂⟩; ext j
    · dsimp only; split_ifs with h
      · rfl
      · exact (h (Finset.mem_sdiff.mp j.2).1).elim
    · dsimp only; split_ifs with h
      · exact ((Finset.mem_sdiff.mp j.2).2 h).elim
      · rfl
  right_inv z := by ext k; dsimp only; split_ifs <;> rfl
/-- Transitivity of iterated subsystem partial traces: for $I \subseteq J \subseteq K$,
$\mathrm{tr}_{J \setminus I}(\mathrm{tr}_{K \setminus J}(\mathcal{O})) = \mathrm{tr}_{K \setminus
I}(\mathcal{O})$. -/
theorem partialTraceSubsys_partialTraceSubsys {I J K : Finset (Fin n)} (hIJ : I ⊆ J) (hJK : J ⊆ K)
    (O : SubsysOp α K) : partialTraceSubsys hIJ (partialTraceSubsys hJK O) = partialTraceSubsys
    (hIJ.trans hJK) O := by
  ext x y; simp only [partialTraceSubsys_apply]
  rw [← Fintype.sum_prod_type', ← Equiv.sum_comp (sdiffSplitEquiv hIJ hJK)]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hcomp (u : SubsysIdx α I) : (subsysSplitOfSubset hJK).symm ((subsysSplitOfSubset hIJ).symm
      (u, p.1), p.2) = (subsysSplitOfSubset (hIJ.trans hJK)).symm (u, sdiffSplitEquiv hIJ hJK p) :=
      by
    ext k; simp only [subsysSplitOfSubset, sdiffSplitEquiv, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk]
    by_cases hkI : k.1 ∈ I
    · have hkJ : k.1 ∈ J := hIJ hkI; simp [hkJ, hkI]
    · by_cases hkJ : k.1 ∈ J <;> simp [hkJ, hkI]
  rw [hcomp x, hcomp y]
/-- Compatibility of `partialTraceSubsys` with `partialTraceTo`: for $I \subseteq J$,
$\mathrm{tr}_{J \setminus I}(\mathrm{tr}_{J^c}(\mathcal{O})) = \mathrm{tr}_{I^c}(\mathcal{O})$. -/
theorem partialTraceSubsys_partialTraceTo {I J : Finset (Fin n)} (hIJ : I ⊆ J) (O : FullOp α) :
    partialTraceSubsys hIJ (partialTraceTo J O) = partialTraceTo I O := by
  let e : SubsysIdx α (J \ I) × SubsysIdx α Jᶜ ≃ SubsysIdx α Iᶜ :=
    { toFun := fun p k ↦
        if hk : k.1 ∈ J then
          p.1 ⟨k.1, Finset.mem_sdiff.mpr ⟨hk, Finset.mem_compl.mp k.2⟩⟩
        else
          p.2 ⟨k.1, Finset.mem_compl.mpr hk⟩
      invFun := fun z ↦
        (fun j ↦ z ⟨j.1, Finset.mem_compl.mpr (Finset.mem_sdiff.mp j.2).2⟩,
         fun k ↦ z ⟨k.1, Finset.mem_compl.mpr fun hkI ↦ Finset.mem_compl.mp k.2 (hIJ hkI)⟩)
      left_inv := by
        rintro ⟨z₁, z₂⟩; ext j
        · dsimp only; split_ifs with h
          · rfl
          · exact (h (Finset.mem_sdiff.mp j.2).1).elim
        · dsimp only; split_ifs with h
          · exact (Finset.mem_compl.mp j.2 h).elim
          · rfl
      right_inv := fun z ↦ by ext k; dsimp only; split_ifs <;> rfl }
  ext x y; simp only [partialTraceSubsys_apply, partialTraceTo_apply]
  rw [← Fintype.sum_prod_type', ← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hcomp (u : SubsysIdx α I) : (subsysSplit J).symm ((subsysSplitOfSubset hIJ).symm (u, p.1),
      p.2) = (subsysSplit I).symm (u, e p) := by
    ext k; simp only [subsysSplit, subsysSplitOfSubset, e, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk]
    by_cases hkI : k ∈ I
    · have hkJ : k ∈ J := hIJ hkI; simp [hkJ, hkI]
    · by_cases hkJ : k ∈ J <;> simp [hkJ, hkI]
  rw [hcomp x, hcomp y]
/-- The reduced density matrix $\rho_I = \mathrm{tr}_{I^c}(\rho)$ on subsystem $I$. -/
def reducedDensity (ρ : FullOp α) (I : Finset (Fin n)) : SubsysOp α I := partialTraceTo I ρ
theorem reducedDensity_def (ρ : FullOp α) (I : Finset (Fin n)) : reducedDensity ρ I = partialTraceTo
    I ρ := by rfl
@[simp] theorem partialTraceSubsys_reducedDensity {I J : Finset (Fin n)} (hIJ : I ⊆ J) (ρ : FullOp
    α) : partialTraceSubsys hIJ (reducedDensity ρ J) = reducedDensity ρ I :=
  partialTraceSubsys_partialTraceTo hIJ ρ
@[simp] theorem trace_reducedDensity (ρ : FullOp α) (I : Finset (Fin n)) : (reducedDensity ρ
    I).trace = ρ.trace := trace_partialTraceTo I ρ
theorem PosSemidef.reducedDensity {ρ : FullOp α} (hρ : ρ.PosSemidef) (I : Finset (Fin n)) :
    (Papers.arxiv_2410_12529.reducedDensity ρ I).PosSemidef := PosSemidef.partialTraceTo I hρ
theorem IsDensityMatrix.reducedDensity {ρ : FullOp α} (hρ : ρ.IsDensityMatrix) (I : Finset (Fin n))
    : (Papers.arxiv_2410_12529.reducedDensity ρ I).IsDensityMatrix :=
  IsDensityMatrix.partialTraceTo I hρ
end WithFintype
section WithFintypeAndDecidable
variable [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
/-- The support projection operator $s_I = s_{\rho_I}$ of the reduced density matrix $\rho_I$ on
subsystem $I$. -/
def reducedSupportProj (ρ : FullOp α) (I : Finset (Fin n)) : SubsysOp α I := supportProj
    (reducedDensity ρ I)
theorem reducedSupportProj_def (ρ : FullOp α) (I : Finset (Fin n)) : reducedSupportProj ρ I =
    supportProj (reducedDensity ρ I) := by rfl
@[simp] theorem reducedSupportProj_conjTranspose (ρ : FullOp α) (I : Finset (Fin n)) :
    (reducedSupportProj ρ I)ᴴ = reducedSupportProj ρ I := supportProj_conjTranspose _
theorem isHermitian_reducedSupportProj (ρ : FullOp α) (I : Finset (Fin n)) : (reducedSupportProj ρ
    I).IsHermitian := isHermitian_supportProj _
@[simp] theorem reducedSupportProj_mul_self (ρ : FullOp α) (I : Finset (Fin n)) : reducedSupportProj
    ρ I * reducedSupportProj ρ I = reducedSupportProj ρ I := supportProj_mul_self _
theorem posSemidef_reducedSupportProj (ρ : FullOp α) (I : Finset (Fin n)) : (reducedSupportProj ρ
    I).PosSemidef := posSemidef_supportProj _
@[simp] theorem reducedDensity_empty_of_isDensityMatrix {ρ : FullOp α} (hρ : ρ.IsDensityMatrix) :
    reducedDensity ρ ∅ = 1 := by
  have htr : (reducedDensity ρ ∅).trace = 1 := (trace_reducedDensity ρ ∅).trans hρ.trace
  rw [Matrix.trace, Fintype.sum_unique] at htr
  ext x y; rw [Subsingleton.elim x default, Subsingleton.elim y default]; simpa using htr
@[simp] theorem reducedSupportProj_empty_of_isDensityMatrix {ρ : FullOp α} (hρ : ρ.IsDensityMatrix)
    : reducedSupportProj ρ ∅ = 1 := by
  rw [reducedSupportProj_def, reducedDensity_empty_of_isDensityMatrix hρ]
  exact supportProj_eq_self_of_isHermitian_of_mul_self isHermitian_one (Matrix.mul_one 1)
@[simp] theorem liftSubsysOp_mul {I J : Finset (Fin n)} (hIJ : I ⊆ J) (A B : SubsysOp α I) :
    liftSubsysOp hIJ (A * B) = liftSubsysOp hIJ A * liftSubsysOp hIJ B := by
  apply submatrix_injective (subsysSplitOfSubset hIJ).symm.surjective
    (subsysSplitOfSubset hIJ).symm.surjective
  change (liftSubsysOp hIJ (A * B)).submatrix
      (subsysSplitOfSubset hIJ).symm (subsysSplitOfSubset hIJ).symm =
    (liftSubsysOp hIJ A * liftSubsysOp hIJ B).submatrix
      (subsysSplitOfSubset hIJ).symm (subsysSplitOfSubset hIJ).symm
  have hmul : (liftSubsysOp hIJ A * liftSubsysOp hIJ B).submatrix (subsysSplitOfSubset hIJ).symm
      (subsysSplitOfSubset hIJ).symm = (liftSubsysOp hIJ A).submatrix (subsysSplitOfSubset hIJ).symm
      (subsysSplitOfSubset hIJ).symm * (liftSubsysOp hIJ B).submatrix (subsysSplitOfSubset hIJ).symm
      (subsysSplitOfSubset hIJ).symm := by
    ext p q; simp only [submatrix_apply, Matrix.mul_apply]
    exact (Equiv.sum_comp (subsysSplitOfSubset hIJ).symm _).symm
  rw [hmul, submatrix_subsysSplitOfSubset_liftSubsysOp, submatrix_subsysSplitOfSubset_liftSubsysOp,
    submatrix_subsysSplitOfSubset_liftSubsysOp, ← mul_kronecker_mul, Matrix.mul_one]
/-- Left bimodule property of `partialTraceSubsys` with respect to `liftSubsysOp`. -/
theorem partialTraceSubsys_liftSubsysOp_mul {I J : Finset (Fin n)} (hIJ : I ⊆ J) (A : SubsysOp α I)
    (O : SubsysOp α J) : partialTraceSubsys hIJ (liftSubsysOp hIJ A * O) = A * partialTraceSubsys
    hIJ O := by
  have hmul : (liftSubsysOp hIJ A * O).submatrix (subsysSplitOfSubset hIJ).symm (subsysSplitOfSubset
      hIJ).symm = (A ⊗ₖ (1 : SubsysOp α (J \ I))) * O.submatrix (subsysSplitOfSubset hIJ).symm
      (subsysSplitOfSubset hIJ).symm := by
    rw [← submatrix_subsysSplitOfSubset_liftSubsysOp hIJ A]
    ext p q; simp only [submatrix_apply, Matrix.mul_apply]
    exact (Equiv.sum_comp (subsysSplitOfSubset hIJ).symm _).symm
  rw [partialTraceSubsys_def, hmul, partialTraceRight_kronecker_one_mul, partialTraceSubsys_def]
/-- Right bimodule property of `partialTraceSubsys` with respect to `liftSubsysOp`. -/
theorem partialTraceSubsys_mul_liftSubsysOp {I J : Finset (Fin n)} (hIJ : I ⊆ J) (O : SubsysOp α J)
    (B : SubsysOp α I) : partialTraceSubsys hIJ (O * liftSubsysOp hIJ B) = partialTraceSubsys hIJ O
    * B := by
  have hmul : (O * liftSubsysOp hIJ B).submatrix (subsysSplitOfSubset hIJ).symm (subsysSplitOfSubset
      hIJ).symm = O.submatrix (subsysSplitOfSubset hIJ).symm (subsysSplitOfSubset hIJ).symm * (B ⊗ₖ
      (1 : SubsysOp α (J \ I))) := by
    rw [← submatrix_subsysSplitOfSubset_liftSubsysOp hIJ B]
    ext p q; simp only [submatrix_apply, Matrix.mul_apply]
    exact (Equiv.sum_comp (subsysSplitOfSubset hIJ).symm _).symm
  rw [partialTraceSubsys_def, hmul, partialTraceRight_mul_kronecker_one, partialTraceSubsys_def]
/-- Trace duality (operator on the right): $\mathrm{Tr}(\mathrm{tr}_{J \setminus I}(\mathcal{O})\,A)
= \mathrm{Tr}(\mathcal{O}\,(A \otimes \mathbb{I}_{J \setminus I}))$. -/
theorem trace_partialTraceSubsys_mul {I J : Finset (Fin n)} (hIJ : I ⊆ J) (O : SubsysOp α J) (A :
    SubsysOp α I) : (partialTraceSubsys hIJ O * A).trace = (O * liftSubsysOp hIJ A).trace := by
  rw [← partialTraceSubsys_mul_liftSubsysOp hIJ O A, trace_partialTraceSubsys]
/-- Trace duality (operator on the left): $\mathrm{Tr}(A\,\mathrm{tr}_{J \setminus I}(\mathcal{O}))
= \mathrm{Tr}((A \otimes \mathbb{I}_{J \setminus I})\,\mathcal{O})$. -/
theorem trace_mul_partialTraceSubsys {I J : Finset (Fin n)} (hIJ : I ⊆ J) (A : SubsysOp α I) (O :
    SubsysOp α J) : (A * partialTraceSubsys hIJ O).trace = (liftSubsysOp hIJ A * O).trace := by
  rw [← partialTraceSubsys_liftSubsysOp_mul hIJ A O, trace_partialTraceSubsys]
private lemma posSemidef_mul_eq_zero_of_trace_mul_eq_zero {m : Type*} [Fintype m] {A B : Matrix m m
    ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) (htr : (A * B).trace = 0) : A * B = 0 := by
  classical
  let S := CFC.sqrt A
  let T := CFC.sqrt B
  have hS : S * S = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
  have hT : T * T = B := CFC.sqrt_mul_sqrt_self B hB.nonneg
  have hSh : S.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian
  have hTh : T.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian
  have hM0 : S * T = 0 := trace_mul_conjTranspose_self_eq_zero_iff.mp <| by
    rw [conjTranspose_mul, hTh.eq, hSh.eq, ← Matrix.mul_assoc, Matrix.mul_assoc S T T,
      trace_mul_cycle, hS, hT, htr]
  rw [← hS, ← hT, Matrix.mul_assoc, ← Matrix.mul_assoc S T T, hM0, Matrix.zero_mul, Matrix.mul_zero]
/-- **Compatibility of Supports (left absorption on reduced density matrix)**: for any positive
semidefinite $\rho$ and $I \subseteq J$, $(s_I \otimes \mathbb{I}_{J \setminus I})\,\rho_J =
\rho_J$. -/
theorem liftSubsysOp_reducedSupportProj_mul_reducedDensity {ρ : FullOp α} (hρ : ρ.PosSemidef) {I J :
    Finset (Fin n)} (hIJ : I ⊆ J) : liftSubsysOp hIJ (reducedSupportProj ρ I) * reducedDensity ρ J =
    reducedDensity ρ J := by
  have hρI : (reducedDensity ρ I).PosSemidef := PosSemidef.reducedDensity hρ I
  have hρJ : (reducedDensity ρ J).PosSemidef := PosSemidef.reducedDensity hρ J
  have hpsd : (liftSubsysOp hIJ (1 - reducedSupportProj ρ I)).PosSemidef :=
    PosSemidef.liftSubsysOp hIJ (posSemidef_one_sub_supportProj (reducedDensity ρ I))
  have htr : (liftSubsysOp hIJ (1 - reducedSupportProj ρ I) * reducedDensity ρ J).trace = 0 := by
    rw [← trace_mul_partialTraceSubsys hIJ, partialTraceSubsys_reducedDensity hIJ,
      reducedSupportProj_def, one_sub_supportProj_mul_self hρI, trace_zero]
  have hzero := posSemidef_mul_eq_zero_of_trace_mul_eq_zero hpsd hρJ htr
  rw [liftSubsysOp_sub, liftSubsysOp_one, sub_mul, Matrix.one_mul, sub_eq_zero] at hzero
  exact hzero.symm
/-- **Compatibility of Supports (left absorption on support projection)**: for any positive
semidefinite $\rho$ and $I \subseteq J$, $(s_I \otimes \mathbb{I}_{J \setminus I})\,s_J = s_J$. -/
theorem liftSubsysOp_reducedSupportProj_mul {ρ : FullOp α} (hρ : ρ.PosSemidef) {I J : Finset (Fin
    n)} (hIJ : I ⊆ J) : liftSubsysOp hIJ (reducedSupportProj ρ I) * reducedSupportProj ρ J =
    reducedSupportProj ρ J := by
  have hρJ : (reducedDensity ρ J).PosSemidef := PosSemidef.reducedDensity hρ J
  have h0 : (1 - liftSubsysOp hIJ (reducedSupportProj ρ I)) * reducedDensity ρ J = 0 := by
    rw [sub_mul, Matrix.one_mul, liftSubsysOp_reducedSupportProj_mul_reducedDensity hρ hIJ,
      sub_self]
  have h1 : (1 - liftSubsysOp hIJ (reducedSupportProj ρ I)) * reducedSupportProj ρ J = 0 :=
    (mul_supportProj_eq_zero_iff hρJ (1 - liftSubsysOp hIJ (reducedSupportProj ρ I))).mpr h0
  rw [sub_mul, Matrix.one_mul, sub_eq_zero] at h1; exact h1.symm
/-- **Compatibility of Supports (right absorption on support projection)**: for any positive
semidefinite $\rho$ and $I \subseteq J$, $s_J\,(s_I \otimes \mathbb{I}_{J \setminus I}) = s_J$. -/
theorem mul_liftSubsysOp_reducedSupportProj {ρ : FullOp α} (hρ : ρ.PosSemidef) {I J : Finset (Fin
    n)} (hIJ : I ⊆ J) : reducedSupportProj ρ J * liftSubsysOp hIJ (reducedSupportProj ρ I) =
    reducedSupportProj ρ J := by
  have h := congrArg conjTranspose (liftSubsysOp_reducedSupportProj_mul hρ hIJ)
  simpa only [conjTranspose_mul, ← liftSubsysOp_conjTranspose, reducedSupportProj_conjTranspose]
    using h
/-- **Bipartite Compatibility of Supports**: for any positive semidefinite bipartite state
$\rho_{AB} : \mathrm{Matrix}\,(m_A \times m_B)\,(m_A \times m_B)\,\mathbb{C}$ with marginals $\rho_A
= \mathrm{tr}_B(\rho_{AB})$ and $\rho_B = \mathrm{tr}_A(\rho_{AB})$, $(s_A \otimes s_B)\,s_{AB} =
s_{AB}$ and $s_{AB}\,(s_A \otimes s_B) = s_{AB}$. -/
theorem bipartite_supportProj_compatibility {mA mB : Type*} [Fintype mA] [DecidableEq mA] [Fintype
    mB] [DecidableEq mB] {ρ : Matrix (mA × mB) (mA × mB) ℂ} (hρ : ρ.PosSemidef) : (supportProj
    ρ.partialTraceRight ⊗ₖ supportProj ρ.partialTraceLeft) * supportProj ρ = supportProj ρ ∧
    supportProj ρ * (supportProj ρ.partialTraceRight ⊗ₖ supportProj ρ.partialTraceLeft) =
    supportProj ρ := by
  let sA := supportProj ρ.partialTraceRight
  let sB := supportProj ρ.partialTraceLeft
  have hρA : ρ.partialTraceRight.PosSemidef := hρ.partialTraceRight
  have hρB : ρ.partialTraceLeft.PosSemidef := hρ.partialTraceLeft
  have hA0 : ((1 - sA) ⊗ₖ (1 : Matrix mB mB ℂ)) * ρ = 0 := by
    refine posSemidef_mul_eq_zero_of_trace_mul_eq_zero
      ((posSemidef_one_sub_supportProj _).kronecker PosSemidef.one) hρ ?_
    rw [← trace_partialTraceRight, partialTraceRight_kronecker_one_mul, one_sub_supportProj_mul_self
      hρA, trace_zero]
  have hB0 : ((1 : Matrix mA mA ℂ) ⊗ₖ (1 - sB)) * ρ = 0 := by
    refine posSemidef_mul_eq_zero_of_trace_mul_eq_zero
      (PosSemidef.one.kronecker (posSemidef_one_sub_supportProj _)) hρ ?_
    rw [← trace_partialTraceLeft, partialTraceLeft_one_kronecker_mul, one_sub_supportProj_mul_self
      hρB, trace_zero]
  have hsubA : (1 - sA) ⊗ₖ (1 : Matrix mB mB ℂ) = 1 - (sA ⊗ₖ (1 : Matrix mB mB ℂ)) := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [kroneckerMap_apply, Matrix.sub_apply, Matrix.one_apply, Prod.mk.injEq]
    by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;> simp [ha, hb]
  have hsubB : (1 : Matrix mA mA ℂ) ⊗ₖ (1 - sB) = 1 - ((1 : Matrix mA mA ℂ) ⊗ₖ sB) := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [kroneckerMap_apply, Matrix.sub_apply, Matrix.one_apply, Prod.mk.injEq]
    by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;> simp [ha, hb]
  have hAs : (sA ⊗ₖ (1 : Matrix mB mB ℂ)) * supportProj ρ = supportProj ρ := by
    have h := (mul_supportProj_eq_zero_iff hρ ((1 - sA) ⊗ₖ (1 : Matrix mB mB ℂ))).mpr hA0
    rw [hsubA, sub_mul, Matrix.one_mul, sub_eq_zero] at h; exact h.symm
  have hBs : ((1 : Matrix mA mA ℂ) ⊗ₖ sB) * supportProj ρ = supportProj ρ := by
    have h := (mul_supportProj_eq_zero_iff hρ ((1 : Matrix mA mA ℂ) ⊗ₖ (1 - sB))).mpr hB0
    rw [hsubB, sub_mul, Matrix.one_mul, sub_eq_zero] at h; exact h.symm
  have hleft : (sA ⊗ₖ sB) * supportProj ρ = supportProj ρ := by
    have hsplit : sA ⊗ₖ sB = (sA ⊗ₖ (1 : Matrix mB mB ℂ)) * ((1 : Matrix mA mA ℂ) ⊗ₖ sB) := by
      rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    rw [hsplit, Matrix.mul_assoc, hBs, hAs]
  refine ⟨hleft, ?_⟩
  have hright := congrArg conjTranspose hleft
  have hconj : (sA ⊗ₖ sB)ᴴ = sA ⊗ₖ sB := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; simp only [conjTranspose_apply, kroneckerMap_apply, star_mul]
    rw [← conjTranspose_apply sA, ← conjTranspose_apply sB, supportProj_conjTranspose,
      supportProj_conjTranspose, mul_comm]
  rwa [conjTranspose_mul, hconj, supportProj_conjTranspose] at hright
end WithFintypeAndDecidable
end PartialTraceAndCompatibility

/-! ### 4. Restricted Operators and Entanglement $k$-Forms -/
section RestrictOp
variable {m : Type*} [Fintype m] [DecidableEq m]
/-- The support-restricted operator $\mathcal{O}\big|_\rho = s_\rho \mathcal{O} s_\rho$. -/
def restrictOp (ρ O : Matrix m m ℂ) : Matrix m m ℂ := supportProj ρ * O * supportProj ρ
theorem restrictOp_def (ρ O : Matrix m m ℂ) : restrictOp ρ O = supportProj ρ * O * supportProj ρ :=
    by rfl
@[simp] theorem restrictOp_zero (ρ : Matrix m m ℂ) : restrictOp ρ (0 : Matrix m m ℂ) = 0 := by simp
    [restrictOp_def]
@[simp] theorem restrictOp_add (ρ O₁ O₂ : Matrix m m ℂ) : restrictOp ρ (O₁ + O₂) = restrictOp ρ O₁ +
    restrictOp ρ O₂ := by simp [restrictOp_def, mul_add, add_mul]
@[simp] theorem restrictOp_sub (ρ O₁ O₂ : Matrix m m ℂ) : restrictOp ρ (O₁ - O₂) = restrictOp ρ O₁ -
    restrictOp ρ O₂ := by simp [restrictOp_def, mul_sub, sub_mul]
@[simp] theorem restrictOp_neg (ρ O : Matrix m m ℂ) : restrictOp ρ (-O) = -restrictOp ρ O := by simp
    [restrictOp_def]
@[simp] theorem restrictOp_smul (ρ : Matrix m m ℂ) (c : ℂ) (O : Matrix m m ℂ) : restrictOp ρ (c • O)
    = c • restrictOp ρ O := by simp [restrictOp_def]
@[simp] theorem restrictOp_conjTranspose (ρ O : Matrix m m ℂ) : (restrictOp ρ O)ᴴ = restrictOp ρ Oᴴ
    := by simp [restrictOp_def, Matrix.mul_assoc]
@[simp] theorem supportProj_mul_restrictOp (ρ O : Matrix m m ℂ) : supportProj ρ * restrictOp ρ O =
    restrictOp ρ O := by
  rw [restrictOp_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc, supportProj_mul_self]
@[simp] theorem restrictOp_mul_supportProj (ρ O : Matrix m m ℂ) : restrictOp ρ O * supportProj ρ =
    restrictOp ρ O := by rw [restrictOp_def, Matrix.mul_assoc, supportProj_mul_self]
@[simp] theorem restrictOp_idem (ρ O : Matrix m m ℂ) : restrictOp ρ (restrictOp ρ O) = restrictOp ρ
    O := by rw [restrictOp_def, supportProj_mul_restrictOp, restrictOp_mul_supportProj]
@[simp] theorem restrictOp_supportProj (ρ : Matrix m m ℂ) : restrictOp ρ (supportProj ρ) =
    supportProj ρ := by simp [restrictOp_def]
@[simp] theorem restrictOp_one (ρ : Matrix m m ℂ) : restrictOp ρ 1 = supportProj ρ := by simp
    [restrictOp_def]
theorem restrictOp_self_of_posSemidef {ρ : Matrix m m ℂ} (hρ : ρ.PosSemidef) : restrictOp ρ ρ = ρ :=
    by
  rw [restrictOp_def, supportProj_mul_of_posSemidef hρ, mul_supportProj_of_posSemidef hρ]
theorem restrictOp_eq_self_iff (ρ O : Matrix m m ℂ) : restrictOp ρ O = O ↔ supportProj ρ * O = O ∧ O
    * supportProj ρ = O := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hl, hr⟩ ↦ by rw [restrictOp_def, hl, hr]⟩
  · conv_lhs => rhs; rw [← h]
    rw [supportProj_mul_restrictOp, h]
  · conv_lhs => lhs; rw [← h]
    rw [restrictOp_mul_supportProj, h]
/-- Operator restriction $\mathcal{O} \mapsto \mathcal{O}\big|_\rho = s_\rho \mathcal{O} s_\rho$
bundled as a $\mathbb{C}$-linear map. -/
def restrictOpLinearMap (ρ : Matrix m m ℂ) : Matrix m m ℂ →ₗ[ℂ] Matrix m m ℂ where
  toFun := restrictOp ρ
  map_add' := restrictOp_add ρ
  map_smul' := restrictOp_smul ρ
@[simp, grind =] theorem restrictOpLinearMap_apply (ρ O : Matrix m m ℂ) : restrictOpLinearMap ρ O =
    restrictOp ρ O := by rfl
end RestrictOp
section EntanglementForms
variable {n : ℕ} {α : Fin n → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
/-- The space $\Omega^{|I|}(\rho_I)$ of operators on subsystem $I$ restricted to the support of the
reduced density matrix $\rho_I$. -/
def SubsysFormSubmodule (ρ : FullOp α) (I : Finset (Fin n)) : Submodule ℂ (SubsysOp α I) :=
  LinearMap.range (restrictOpLinearMap (reducedDensity ρ I))
@[simp] theorem mem_subsysFormSubmodule_iff {ρ : FullOp α} {I : Finset (Fin n)} {O : SubsysOp α I} :
    O ∈ SubsysFormSubmodule ρ I ↔ restrictOp (reducedDensity ρ I) O = O := by
  simp only [SubsysFormSubmodule, LinearMap.mem_range, restrictOpLinearMap_apply]
  exact ⟨fun ⟨A, hA⟩ ↦ by rw [← hA, restrictOp_idem], fun h ↦ ⟨O, h⟩⟩
theorem mem_subsysFormSubmodule_iff_mul {ρ : FullOp α} {I : Finset (Fin n)} {O : SubsysOp α I} : O ∈
    SubsysFormSubmodule ρ I ↔ reducedSupportProj ρ I * O = O ∧ O * reducedSupportProj ρ I = O := by
  rw [mem_subsysFormSubmodule_iff, restrictOp_eq_self_iff, reducedSupportProj_def]
/-- The ambient product type $\prod_{|I| = k} \mathrm{Matrix}\,(\mathrm{SubsysIdx}\,\alpha\,I)\,
(\mathrm{SubsysIdx}\,\alpha\,I)\,\mathbb{C}$ of raw operator tuples over all size-$k$ subsets $I
\subseteq \{1, \ldots, n\}$. -/
abbrev RawFormTuple (α : Fin n → Type*) (k : ℕ) : Type _ :=
  ∀ I : {I : Finset (Fin n) // I.card = k}, SubsysOp α I.1
/-- The $\mathbb{C}$-submodule $\Omega^k(\rho_{\underline{1}\ldots\underline{n}}) = \bigtimes_{|I| =
k} \Omega^k(\rho_I)$ of entanglement $k$-forms associated to a state $\rho$. -/
def EntanglementFormSubmodule (ρ : FullOp α) (k : ℕ) : Submodule ℂ (RawFormTuple α k) where
  carrier := {ω | ∀ I : {I : Finset (Fin n) // I.card = k},
    restrictOp (reducedDensity ρ I.1) (ω I) = ω I}
  add_mem' {ω₁ ω₂} h₁ h₂ I := by rw [Pi.add_apply, restrictOp_add, h₁ I, h₂ I]
  zero_mem' I := by rw [Pi.zero_apply, restrictOp_zero]
  smul_mem' c {ω} h I := by rw [Pi.smul_apply, restrictOp_smul, h I]
@[simp] theorem mem_entanglementFormSubmodule_iff {ρ : FullOp α} {k : ℕ} {ω : RawFormTuple α k} : ω
    ∈ EntanglementFormSubmodule ρ k ↔ ∀ I : {I : Finset (Fin n) // I.card = k}, restrictOp
    (reducedDensity ρ I.1) (ω I) = ω I := by rfl
/-- The space $\Omega^k(\rho)$ of entanglement $k$-forms. -/
abbrev EntanglementForm (ρ : FullOp α) (k : ℕ) : Type _ := EntanglementFormSubmodule ρ k
/-- Componentwise extensionality for entanglement $k$-forms in $\Omega^k(\rho)$. -/
@[scoped ext] theorem EntanglementForm.ext {ρ : FullOp α} {k : ℕ} {ω η : EntanglementForm ρ k}
    (h : ∀ I : {I : Finset (Fin n) // I.card = k}, ω.1 I = η.1 I) : ω = η :=
  Subtype.ext (funext h)
@[simp] theorem EntanglementForm.restrictOp_eq {ρ : FullOp α} {k : ℕ} (ω : EntanglementForm ρ k) (I
    : {I : Finset (Fin n) // I.card = k}) : restrictOp (reducedDensity ρ I.1) (ω.1 I) = ω.1 I := ω.2
    I
@[simp] theorem EntanglementForm.reducedSupportProj_mul {ρ : FullOp α} {k : ℕ} (ω : EntanglementForm
    ρ k) (I : {I : Finset (Fin n) // I.card = k}) : reducedSupportProj ρ I.1 * ω.1 I = ω.1 I :=
  ((restrictOp_eq_self_iff (reducedDensity ρ I.1) (ω.1 I)).mp (ω.2 I)).1
@[simp] theorem EntanglementForm.mul_reducedSupportProj {ρ : FullOp α} {k : ℕ} (ω : EntanglementForm
    ρ k) (I : {I : Finset (Fin n) // I.card = k}) : ω.1 I * reducedSupportProj ρ I.1 = ω.1 I :=
  ((restrictOp_eq_self_iff (reducedDensity ρ I.1) (ω.1 I)).mp (ω.2 I)).2
/-- Project any raw tuple of subsystem operators $\omega : \mathrm{RawFormTuple}\,\alpha\,k$ to an
entanglement $k$-form by restricting each component $\omega_I$ to $\rho_I$. -/
def mkEntanglementForm (ρ : FullOp α) (k : ℕ) (ω : RawFormTuple α k) : EntanglementForm ρ k :=
  ⟨fun I ↦ restrictOp (reducedDensity ρ I.1) (ω I), fun _ ↦ restrictOp_idem _ _⟩
@[simp, grind =] theorem mkEntanglementForm_coe (ρ : FullOp α) (k : ℕ) (ω : RawFormTuple α k) (I :
    {I : Finset (Fin n) // I.card = k}) : (mkEntanglementForm ρ k ω).1 I = restrictOp
    (reducedDensity ρ I.1) (ω I) := by rfl
/-- Componentwise restriction `mkEntanglementForm` bundled as a $\mathbb{C}$-linear projection. -/
def mkEntanglementFormLinearMap (ρ : FullOp α) (k : ℕ) : RawFormTuple α k →ₗ[ℂ] EntanglementForm ρ k
    where
  toFun := mkEntanglementForm ρ k
  map_add' _ _ := by ext I; simp
  map_smul' _ _ := by ext I; simp
/-- For any density matrix $\rho$, the space $\Omega^0(\rho)$ of entanglement $0$-forms is
canonically $\mathbb{C}$-linearly isomorphic to $\mathbb{C}$. -/
def entanglementFormZeroEquiv {ρ : FullOp α} (hρ : ρ.IsDensityMatrix) : ℂ ≃ₗ[ℂ] EntanglementForm ρ 0
    where
  toFun c :=
    ⟨fun I ↦ c • reducedSupportProj ρ I.1,
     fun I ↦ by dsimp only; rw [restrictOp_smul, reducedSupportProj_def, restrictOp_supportProj]⟩
  map_add' c₁ c₂ := by ext I x y; simp [add_mul]
  map_smul' c₁ c₂ := by ext I x y; simp [mul_assoc]
  invFun ω := ω.1 ⟨∅, Finset.card_empty⟩ emptySubsysIdx emptySubsysIdx
  left_inv c := by simp [reducedSupportProj_empty_of_isDensityMatrix hρ]
  right_inv ω := by
    ext ⟨I, hI⟩ x y
    have hI0 : I = ∅ := Finset.card_eq_zero.mp hI
    subst hI0; rw [Subsingleton.elim x emptySubsysIdx, Subsingleton.elim y emptySubsysIdx]
    simp [reducedSupportProj_empty_of_isDensityMatrix hρ]
end EntanglementForms
end Papers.arxiv_2410_12529
