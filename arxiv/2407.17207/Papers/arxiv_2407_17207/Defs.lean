module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kapil Goswami, Gagan Anekonda Veereshi,
   Peter Schmelcher, Rick Mukherjee, "Solving The Travelling Salesman Problem Using A Single
   Qubit", arXiv:2407.17207v1, https://arxiv.org/abs/2407.17207, DOI:
   https://doi.org/10.1088/2058-9565/ae1e9a. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.TSP.HeldKarp
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import TauCeti.LinearAlgebra.Matrix.Pauli

/-!
# Core Definitions for arXiv:2407.17207v1

Core mathematical definitions for the formalization of *Solving The Travelling Salesman Problem
Using A Single Qubit* (`arXiv:2407.17207v1`, `main.tex`), reusing canonical carriers from
`CslibFrontier` (`Cslib.Algorithms.Lean.TSP`) and `TauCeti` (`TauCeti.pauli`).

## Main definitions

* `IsSymmetricCost`, `IsAsymmetricCost`: symmetry/asymmetry of a TSP cost matrix (`main.tex:95`).
* `tourPermList`, `tourCity`, `tourCost`, `tspOptCost`: Hamiltonian cycles starting at city `0`
  and the TSP objective `D` (`main.tex:98–103`, Eq. `mainobj`), bridged to
  `Cslib.Algorithms.Lean.TSP.walkCost` and `heldKarp`.
* `brachistochroneAngle`, `brachistochroneSegment`, `brachistochroneTourTime`,
  `brachistochroneOptTime`: discrete 2D Brachistochrone encoding and time functional `Q`
  (`main.tex:129–138`, Eq. `time`).
* `blochState`, `paperBlochState`, `blochVector`, `equatorAzimuth`, `cityState`, `meridianAxis`,
  `pauliRotOp`, `blochOptimalTime`, `blochTourTime`, `blochOptTime`: Bloch-sphere state encoding,
  axis-angle Pauli rotation operators, and quantum time functional `T` (`main.tex:160–210`,
  Eqs. `eqn_psi`, `U`, `T`, `tau`).
* `RoutingOpIndex`, `penultimateGramMatrix`, `penultimateOverlapVec`: routing-chart rotation
  operator index set and Gram linear system `ℰ X = K` (`main.tex:275–307`, Eqs. `EXK`, `MEQ`).
* `costMatrix4S`, `costMatrix5S`, `costMatrix5A`, `costMatrix8S`: Appendix cost matrices
  (`main.tex:455–496`, Eqs. `cm4`, `cm1`, `cm2`, `cm8`).
-/

public section

open Matrix Complex
open scoped ComplexConjugate InnerProductSpace

namespace Papers.arxiv_2407_17207

/-! ### Section 2.1: Travelling Salesman Problem -/

/-- A cost matrix `B` is symmetric if `B i j = B j i` for all `i, j` (`main.tex:95`). -/
def IsSymmetricCost {ι : Type*} (B : ι → ι → ℝ) : Prop :=
  ∀ i j, B i j = B j i

/-- A cost matrix `B` is asymmetric if `B i j ≠ B j i` for some `i, j` (`main.tex:95`). -/
def IsAsymmetricCost {ι : Type*} (B : ι → ι → ℝ) : Prop :=
  ∃ i j, B i j ≠ B j i

/-- The list of non-initial cities `1, ..., n` visited in order by a tour permutation
`σ : Equiv.Perm (Fin n)`. -/
def tourPermList {n : ℕ} (σ : Equiv.Perm (Fin n)) : List (Fin n) :=
  (List.finRange n).map σ

/-- The cyclic sequence of cities `0 = c_{i_0} → c_{i_1} → ... → c_{i_n}` on `Fin (n + 1)`
induced by a permutation `σ` of the `n` non-initial cities. -/
def tourCity {n : ℕ} (σ : Equiv.Perm (Fin n)) : Fin (n + 1) → Fin (n + 1) :=
  Fin.cases 0 (fun i => (σ i).succ)

/-- Total cost of the Hamiltonian cycle `σ` starting and ending at city `0`, defined directly via
`Cslib.Algorithms.Lean.TSP.walkCost` (`main.tex:98–103`). -/
def tourCost {n : ℕ} (B : Fin (n + 1) → Fin (n + 1) → ℝ) (σ : Equiv.Perm (Fin n)) : ℝ :=
  Cslib.Algorithms.Lean.TSP.walkCost B 0 ((tourPermList σ).map Fin.succ) 0

/-- Optimal TSP cost `D` (Eq. `mainobj`, `main.tex:98–103`), defined as the Bellman–Held–Karp
minimum over all `(n)!` Hamiltonian cycles on `Fin (n + 1)`. -/
noncomputable def tspOptCost {n : ℕ} (B : Fin (n + 1) → Fin (n + 1) → ℝ) : ℝ :=
  Cslib.Algorithms.Lean.TSP.heldKarp B

/-- Tour reversal on `Equiv.Perm (Fin n)`, reversing the visitation order of non-initial cities. -/
def revTour {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  σ * Fin.revPerm

/-! ### Section 2.2: Discrete Brachistochrone Encoding -/

/-- The angle `θ = arccos(Δx / s)` subtended with the `x`-axis by a segment of Euclidean length `s`
and horizontal step `Δx` (`main.tex:131`). -/
noncomputable def brachistochroneAngle (Δx s : ℝ) : ℝ :=
  Real.arccos (Δx / s)

/-- The 2D displacement `(Δx, √(s² - Δx²))` of a discrete Brachistochrone segment
(`main.tex:129`). -/
noncomputable def brachistochroneSegment (Δx s : ℝ) : ℝ × ℝ :=
  (Δx, Real.sqrt (s ^ 2 - Δx ^ 2))

/-- Discrete Brachistochrone time functional along a single Hamiltonian cycle `σ`
(`main.tex:133–138`, Eq. `time`), summing `Δx / (v * cos θ_k)` over the `n + 1` tour edges. -/
noncomputable def brachistochroneTourTime {n : ℕ} (B : Fin (n + 1) → Fin (n + 1) → ℝ)
    (Δx v : ℝ) (σ : Equiv.Perm (Fin n)) : ℝ :=
  (Δx / v) * ∑ k : Fin (n + 1),
    (1 / Real.cos (brachistochroneAngle Δx (B (tourCity σ k) (tourCity σ (k + 1)))))

/-- Minimum discrete Brachistochrone time functional `Q` over all Hamiltonian cycles
(`main.tex:133–138`, Eq. `time`). -/
noncomputable def brachistochroneOptTime {n : ℕ} (B : Fin (n + 1) → Fin (n + 1) → ℝ)
    (Δx v : ℝ) : ℝ :=
  Cslib.Algorithms.Lean.TSP.heldKarp
    (fun i j => (Δx / v) * (1 / Real.cos (brachistochroneAngle Δx (B i j))))

/-! ### Section 2.3: Bloch Sphere Encoding, Rotations, and Time Functional -/

/-- Standard single-qubit pure state on the Bloch sphere with polar angle `ξ` and azimuth `φ`:
`|ψ(ξ, φ)⟩ = cos(ξ/2)|0⟩ + e^{iφ} sin(ξ/2)|1⟩`. -/
noncomputable def blochState (ξ φ : ℝ) : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![↑(Real.cos (ξ / 2)), Complex.exp (Complex.I * ↑φ) * ↑(Real.sin (ξ / 2))]

/-- Literal Eq. `eqn_psi` (`main.tex:161`), which carries phase `e^{i φ / 2}` instead of `e^{i φ}`.
Used to state and prove the Bloch-coordinate discrepancy in `BlochEncoding.lean`. -/
noncomputable def paperBlochState (ξ φ : ℝ) : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![↑(Real.cos (ξ / 2)), Complex.exp (Complex.I * ↑(φ / 2)) * ↑(Real.sin (ξ / 2))]

/-- The Bloch vector `(⟨ψ|σ_x|ψ⟩, ⟨ψ|σ_y|ψ⟩, ⟨ψ|σ_z|ψ⟩) ∈ ℝ³` of a single-qubit state `ψ`,
defined via `TauCeti.pauli`. -/
noncomputable def blochVector (ψ : EuclideanSpace ℂ (Fin 2)) : Fin 3 → ℝ :=
  fun k => (star ψ.ofLp ⬝ᵥ (TauCeti.pauli (Pi.single k 1) *ᵥ ψ.ofLp)).re

/-- Equator azimuth `φ_i = 2π i / N` dividing the Bloch-sphere equator into `N` equal arcs
(`main.tex:164`). -/
noncomputable def equatorAzimuth (N : ℕ) (i : Fin N) : ℝ :=
  2 * Real.pi * (i.val : ℝ) / (N : ℝ)

/-- Quantum state `|P_{ij}⟩` encoding the pair of cities `(i, j)` on the Bloch sphere
(`main.tex:164–168`): equator state at `ξ = π/2` for `i = j`, and meridian state at
`ξ = π/2 - B i j` along the geodesic from `P_{ii}` to the north pole `P_0 = |0⟩` for `i ≠ j`. -/
noncomputable def cityState {N : ℕ} (B : Fin N → Fin N → ℝ) (i j : Fin N) :
    EuclideanSpace ℂ (Fin 2) :=
  blochState (if i = j then Real.pi / 2 else Real.pi / 2 - B i j) (equatorAzimuth N i)

/-- Unit rotation axis `(sin φ, -cos φ, 0)` normal to the meridian at azimuth `φ`, rotating
equator states towards the north pole `|0⟩`. -/
noncomputable def meridianAxis (φ : ℝ) : Fin 3 → ℝ :=
  ![Real.sin φ, -Real.cos φ, 0]

/-- Single-qubit Pauli axis-angle rotation operator
`U(δ, n) = cos(δ/2) I - i sin(δ/2) (n · σ)` (`main.tex:177`, Eq. `U`), built on
`TauCeti.pauli`. -/
noncomputable def pauliRotOp (δ : ℝ) (nvec : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Real.cos (δ / 2) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
    (Complex.I * ((Real.sin (δ / 2) : ℝ) : ℂ)) • TauCeti.pauli nvec

/-- Optimal quantum transition time `τ = (1/|ω|) arccos(Re ⟨φ|ψ⟩)` (`main.tex:208`, Eq. `tau`).
Along any meridian with `0 ≤ s ≤ π/2`, `⟨P_{ij}|P_{ii}⟩` is real and nonnegative. -/
noncomputable def blochOptimalTime (ω : ℝ) (ψ φ : EuclideanSpace ℂ (Fin 2)) : ℝ :=
  (1 / |ω|) * Real.arccos (⟪φ, ψ⟫_ℂ).re

/-- Total Bloch-sphere time functional along a Hamiltonian cycle `σ` (`main.tex:202`, Eq. `T`),
summing the up-rotation times `τ_{ii-ij}` over all `n + 1` tour edges. -/
noncomputable def blochTourTime {n : ℕ} (B : Fin (n + 1) → Fin (n + 1) → ℝ)
    (ω : ℝ) (σ : Equiv.Perm (Fin n)) : ℝ :=
  ∑ k : Fin (n + 1),
    blochOptimalTime ω (cityState B (tourCity σ k) (tourCity σ k))
      (cityState B (tourCity σ k) (tourCity σ (k + 1)))

/-- Minimum Bloch-sphere time functional `T` over all Hamiltonian cycles (`main.tex:202`,
Eq. `T`). -/
noncomputable def blochOptTime {n : ℕ} (B : Fin (n + 1) → Fin (n + 1) → ℝ) (ω : ℝ) : ℝ :=
  Cslib.Algorithms.Lean.TSP.heldKarp
    (fun i j => blochOptimalTime ω (cityState B i i) (cityState B i j))

/-! ### Section 2.3 Step III(b): Routing Chart Operators and Gram System -/

/-- Index set of all independent up-rotation operators `U^u` across the `2N + 1` layers of the
routing chart for an `N`-city TSP (`main.tex:275`, `fin_1.pdf`):
* `.initial j`: layer `L_0 → L_1` (`N - 1` operators `U^u_{11-1j}`),
* `.middle l i j`: repeated middle layers `L_{2l+2} → L_{2l+3}` for `l : Fin (N - 2)` and
  distinct non-initial cities `i ≠ j` (`(N - 2) * (N - 1) * (N - 2)` operators),
* `.final j`: penultimate up-layer `L_{2N-2} → L_{2N-1}` (`N - 1` operators `U^u_{jj-j1}`). -/
inductive UpOperatorIndex (N : ℕ) : Type
  | initial (j : Fin (N - 1))
  | middle (layer : Fin (N - 2)) (i : Fin (N - 1)) (j : Fin (N - 2))
  | final (j : Fin (N - 1))
  deriving DecidableEq

/-- Full index set of all independent rotation operators (`U^u` and `U^d`) in the `N`-city
routing chart (`main.tex:275`), of cardinality `2(N - 1)(2 + (N - 2)²)`. -/
abbrev RoutingOpIndex (N : ℕ) : Type :=
  Bool × UpOperatorIndex N

/-- The `(n × n)` penultimate-layer Gram matrix `ℰ` with entries `ℰ_{jk} = ⟨P_{j1}|P_{k1}⟩` for
the `n` non-initial cities `j, k ∈ {2, ..., n + 1}` (`main.tex:292–297`, Eq. `MEQ`). -/
noncomputable def penultimateGramMatrix {n : ℕ} (B : Fin (n + 1) → Fin (n + 1) → ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun j k => ⟪cityState B j.succ 0, cityState B k.succ 0⟫_ℂ

/-- The penultimate-layer overlap vector `K` with entries `K_j = ⟨P_{j1}|g⟩` (`main.tex:302–303`,
Eq. `MEQ`). -/
noncomputable def penultimateOverlapVec {n : ℕ} (B : Fin (n + 1) → Fin (n + 1) → ℝ)
    (g : EuclideanSpace ℂ (Fin 2)) : Fin n → ℂ :=
  fun j => ⟪cityState B j.succ 0, g⟫_ℂ

/-! ### Appendix: Concrete Cost Matrices -/

/-- Exact scaled-by-100 natural-number entries of the symmetric 4-city cost matrix `B^{4S}`
(`main.tex:456–461`, Eq. `cm4`). -/
@[expose] def costMatrix4SNat : Fin 4 → Fin 4 → ℕ :=
  ![![0, 57, 78, 55],
    ![57, 0, 41, 90],
    ![78, 41, 0, 30],
    ![55, 90, 30, 0]]

/-- Symmetric 4-city cost matrix `B^{4S}` (`main.tex:456–461`, Eq. `cm4`). -/
noncomputable def costMatrix4S : Fin 4 → Fin 4 → ℝ :=
  fun i j => (costMatrix4SNat i j : ℝ) / 100

/-- Exact scaled-by-100 natural-number entries of the symmetric 5-city cost matrix `B^{5S}`
(`main.tex:466–472`, Eq. `cm1`). -/
@[expose] def costMatrix5SNat : Fin 5 → Fin 5 → ℕ :=
  ![![0, 35, 48, 28, 63],
    ![35, 0, 28, 13, 31],
    ![48, 28, 0, 45, 78],
    ![28, 13, 45, 0, 33],
    ![63, 31, 78, 33, 0]]

/-- Symmetric 5-city cost matrix `B^{5S}` (`main.tex:466–472`, Eq. `cm1`). -/
noncomputable def costMatrix5S : Fin 5 → Fin 5 → ℝ :=
  fun i j => (costMatrix5SNat i j : ℝ) / 100

/-- Exact scaled-by-100 natural-number entries of the asymmetric 5-city cost matrix `B^{5A}`
(`main.tex:475–481`, Eq. `cm2`). -/
@[expose] def costMatrix5ANat : Fin 5 → Fin 5 → ℕ :=
  ![![0, 58, 92, 20, 97],
    ![44, 0, 98, 83, 6],
    ![92, 19, 0, 54, 9],
    ![2, 14, 15, 0, 98],
    ![94, 34, 5, 80, 0]]

/-- Asymmetric 5-city cost matrix `B^{5A}` (`main.tex:475–481`, Eq. `cm2`). -/
noncomputable def costMatrix5A : Fin 5 → Fin 5 → ℝ :=
  fun i j => (costMatrix5ANat i j : ℝ) / 100

/-- Exact scaled-by-100 natural-number entries of the symmetric 8-city cost matrix `B^{8S}`
(`main.tex:486–495`, Eq. `cm8`). -/
@[expose] def costMatrix8SNat : Fin 8 → Fin 8 → ℕ :=
  ![![0, 84, 46, 60, 36, 67, 40, 40],
    ![84, 0, 59, 36, 49, 28, 58, 20],
    ![46, 59, 0, 41, 81, 15, 64, 28],
    ![60, 36, 41, 0, 73, 27, 42, 47],
    ![36, 49, 81, 73, 0, 20, 26, 59],
    ![67, 28, 15, 27, 20, 0, 53, 58],
    ![40, 58, 64, 42, 26, 53, 0, 76],
    ![40, 20, 28, 47, 59, 58, 76, 0]]

/-- Symmetric 8-city cost matrix `B^{8S}` (`main.tex:486–495`, Eq. `cm8`). -/
noncomputable def costMatrix8S : Fin 8 → Fin 8 → ℝ :=
  fun i j => (costMatrix8SNat i j : ℝ) / 100

/-! ### Basic Equation Lemmas for Core Definitions -/

theorem isSymmetricCost_iff {ι : Type*} (B : ι → ι → ℝ) :
    IsSymmetricCost B ↔ ∀ i j, B i j = B j i := by
  rfl

theorem isAsymmetricCost_iff {ι : Type*} (B : ι → ι → ℝ) :
    IsAsymmetricCost B ↔ ∃ i j, B i j ≠ B j i := by
  rfl

theorem tourPermList_eq {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    tourPermList σ = (List.finRange n).map σ := by
  rfl

theorem tourCost_eq_walkCost {n : ℕ} (B : Fin (n + 1) → Fin (n + 1) → ℝ)
    (σ : Equiv.Perm (Fin n)) :
    tourCost B σ =
      Cslib.Algorithms.Lean.TSP.walkCost B 0 ((tourPermList σ).map Fin.succ) 0 := by
  rfl

theorem tspOptCost_eq_heldKarp {n : ℕ} (B : Fin (n + 1) → Fin (n + 1) → ℝ) :
    tspOptCost B = Cslib.Algorithms.Lean.TSP.heldKarp B := by
  rfl

@[simp]
theorem revTour_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    revTour σ i = σ (Fin.rev i) := by
  rfl

@[simp]
theorem tourCity_zero {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    tourCity σ 0 = 0 := by
  rfl

@[simp]
theorem tourCity_succ {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    tourCity σ i.succ = (σ i).succ := by
  rfl

theorem brachistochroneAngle_eq (Δx s : ℝ) :
    brachistochroneAngle Δx s = Real.arccos (Δx / s) := by
  rfl

@[simp]
theorem brachistochroneSegment_fst (Δx s : ℝ) :
    (brachistochroneSegment Δx s).1 = Δx := by
  rfl

@[simp]
theorem brachistochroneSegment_snd (Δx s : ℝ) :
    (brachistochroneSegment Δx s).2 = Real.sqrt (s ^ 2 - Δx ^ 2) := by
  rfl

theorem brachistochroneTourTime_eq_sum {n : ℕ} (B : Fin (n + 1) → Fin (n + 1) → ℝ)
    (Δx v : ℝ) (σ : Equiv.Perm (Fin n)) :
    brachistochroneTourTime B Δx v σ =
      (Δx / v) * ∑ k : Fin (n + 1),
        (1 / Real.cos (brachistochroneAngle Δx (B (tourCity σ k) (tourCity σ (k + 1))))) := by
  rfl

theorem brachistochroneOptTime_eq_heldKarp {n : ℕ} (B : Fin (n + 1) → Fin (n + 1) → ℝ)
    (Δx v : ℝ) :
    brachistochroneOptTime B Δx v =
      Cslib.Algorithms.Lean.TSP.heldKarp
        (fun i j => (Δx / v) * (1 / Real.cos (brachistochroneAngle Δx (B i j)))) := by
  rfl

@[simp]
theorem blochState_apply_zero (ξ φ : ℝ) :
    (blochState ξ φ).ofLp 0 = ↑(Real.cos (ξ / 2)) := by
  rfl

@[simp]
theorem blochState_apply_one (ξ φ : ℝ) :
    (blochState ξ φ).ofLp 1 = Complex.exp (Complex.I * ↑φ) * ↑(Real.sin (ξ / 2)) := by
  rfl

theorem paperBlochState_eq_blochState (ξ φ : ℝ) :
    paperBlochState ξ φ = blochState ξ (φ / 2) := by
  rfl

theorem blochVector_apply (ψ : EuclideanSpace ℂ (Fin 2)) (k : Fin 3) :
    blochVector ψ k = (star ψ.ofLp ⬝ᵥ (TauCeti.pauli (Pi.single k 1) *ᵥ ψ.ofLp)).re := by
  rfl

theorem equatorAzimuth_eq (N : ℕ) (i : Fin N) :
    equatorAzimuth N i = 2 * Real.pi * (i.val : ℝ) / (N : ℝ) := by
  rfl

@[simp]
theorem cityState_self {N : ℕ} (B : Fin N → Fin N → ℝ) (i : Fin N) :
    cityState B i i = blochState (Real.pi / 2) (equatorAzimuth N i) := by
  simp [cityState]

theorem cityState_ne {N : ℕ} (B : Fin N → Fin N → ℝ) {i j : Fin N} (hij : i ≠ j) :
    cityState B i j = blochState (Real.pi / 2 - B i j) (equatorAzimuth N i) := by
  simp [cityState, hij]

theorem meridianAxis_eq (φ : ℝ) :
    meridianAxis φ = ![Real.sin φ, -Real.cos φ, 0] := by
  rfl

theorem pauliRotOp_eq (δ : ℝ) (nvec : Fin 3 → ℝ) :
    pauliRotOp δ nvec =
      ((Real.cos (δ / 2) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        (Complex.I * ((Real.sin (δ / 2) : ℝ) : ℂ)) • TauCeti.pauli nvec := by
  rfl

theorem blochOptimalTime_eq (ω : ℝ) (ψ φ : EuclideanSpace ℂ (Fin 2)) :
    blochOptimalTime ω ψ φ = (1 / |ω|) * Real.arccos (⟪φ, ψ⟫_ℂ).re := by
  rfl

theorem blochTourTime_eq_sum {n : ℕ} (B : Fin (n + 1) → Fin (n + 1) → ℝ)
    (ω : ℝ) (σ : Equiv.Perm (Fin n)) :
    blochTourTime B ω σ = ∑ k : Fin (n + 1),
      blochOptimalTime ω (cityState B (tourCity σ k) (tourCity σ k))
        (cityState B (tourCity σ k) (tourCity σ (k + 1))) := by
  rfl

theorem blochOptTime_eq_heldKarp {n : ℕ} (B : Fin (n + 1) → Fin (n + 1) → ℝ) (ω : ℝ) :
    blochOptTime B ω =
      Cslib.Algorithms.Lean.TSP.heldKarp
        (fun i j => blochOptimalTime ω (cityState B i i) (cityState B i j)) := by
  rfl

@[simp]
theorem penultimateGramMatrix_apply {n : ℕ} (B : Fin (n + 1) → Fin (n + 1) → ℝ)
    (j k : Fin n) :
    penultimateGramMatrix B j k = ⟪cityState B j.succ 0, cityState B k.succ 0⟫_ℂ := by
  rfl

@[simp]
theorem penultimateOverlapVec_apply {n : ℕ} (B : Fin (n + 1) → Fin (n + 1) → ℝ)
    (g : EuclideanSpace ℂ (Fin 2)) (j : Fin n) :
    penultimateOverlapVec B g j = ⟪cityState B j.succ 0, g⟫_ℂ := by
  rfl

theorem costMatrix4S_apply (i j : Fin 4) :
    costMatrix4S i j = (costMatrix4SNat i j : ℝ) / 100 := by
  rfl

theorem costMatrix5S_apply (i j : Fin 5) :
    costMatrix5S i j = (costMatrix5SNat i j : ℝ) / 100 := by
  rfl

theorem costMatrix5A_apply (i j : Fin 5) :
    costMatrix5A i j = (costMatrix5ANat i j : ℝ) / 100 := by
  rfl

theorem costMatrix8S_apply (i j : Fin 8) :
    costMatrix8S i j = (costMatrix8SNat i j : ℝ) / 100 := by
  rfl

end Papers.arxiv_2407_17207
