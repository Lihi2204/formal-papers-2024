module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tara Esmaeilbeig, Kumar Vijay Mishra,
   Mojtaba Soltanalian, "Beyond Diagonal RIS: Key to Next-Generation Integrated Sensing and
   Communications?", arXiv:2402.14157 (v2), https://arxiv.org/abs/2402.14157. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Vec
import Mathlib.Algebra.Order.Floor.Ring

/-!
# BD-RIS-Enabled ISAC System Model, Half-Vectorization, and Duplication Matrix

This module formalizes the matrix vectorization, half-vectorization (`vech`), and duplication
matrix (`D_n`) infrastructure from Section I of `arXiv:2402.14157v2`, together with the
Beyond Diagonal Reconfigurable Intelligent Surface (BD-RIS) Integrated Sensing and
Communications (ISAC) system model from Section II.

## Main declarations

* `Papers.arxiv_2402_14157.vecInv`: inverse vectorization reshaping a column vector in
  `n × m → R` into a matrix in `Matrix m n R`.
* `Papers.arxiv_2402_14157.LowerTriIdx`: the index type `{ p : Fin n × Fin n // p.1 ≤ p.2 }`
  of lower-triangular matrix positions, with cardinality `n * (n + 1) / 2`
  (`card_lowerTriIdx`).
* `Papers.arxiv_2402_14157.vech`: half-vectorization extracting the lower-triangular entries
  of an `n × n` matrix.
* `Papers.arxiv_2402_14157.duplicationMatrix`: the duplication matrix `D_n` satisfying
  `D_n *ᵥ vech A = A.vec` for every symmetric `n × n` matrix `A`
  (`duplicationMatrix_mulVec_vech`) and uniquely determined by this property
  (`duplicationMatrix_unique`).
* `Papers.arxiv_2402_14157.upaSteeringVecX`, `Papers.arxiv_2402_14157.upaSteeringVecY`,
  `Papers.arxiv_2402_14157.upaSteeringVec`: uniform planar array (UPA) RIS steering vectors.
* `Papers.arxiv_2402_14157.unitCirclePhaseSet`, `Papers.arxiv_2402_14157.discretePhaseAngles`,
  `Papers.arxiv_2402_14157.discretePhaseSet`: continuous unimodular phase set `Ω` and
  `M`-ary quantized phase sets `Π_M`, `Ω_M` (together with `discretePhaseAnglesLiteral` and
  `discretePhaseSetLiteral` documenting the angle `1` vs. `0` discrepancy in Eq. (2)).
* `Papers.arxiv_2402_14157.IsBDRISScattering`, `Papers.arxiv_2402_14157.IsDRISScattering`:
  complex symmetric unitary BD-RIS scattering constraints and diagonal D-RIS specialization.
* `Papers.arxiv_2402_14157.commChannel`, `Papers.arxiv_2402_14157.commRxSignal`,
  `Papers.arxiv_2402_14157.radarRespMatrix`, `Papers.arxiv_2402_14157.radarRxSignal`:
  received communications and radar sensing signal models.
* `Papers.arxiv_2402_14157.snrComm`, `Papers.arxiv_2402_14157.snrRadar`,
  `Papers.arxiv_2402_14157.snrTotal`: output communications SNR, radar SNR, and weighted sum
  ISAC SNR.

## Source correspondence

* Section I, lines 66–67 (`\mathrm{vec}_{K,L}^{-1}`, `\mathrm{vech}`, duplication matrix `D_n`):
  `vecInv`, `LowerTriIdx`, `card_lowerTriIdx`, `vech`, `duplicationMatrix`,
  `duplicationMatrix_mulVec_vech`, `duplicationMatrix_unique`.
* Section II, line 71 (UPA steering vector): `upaSteeringVecX`, `upaSteeringVecY`,
  `upaSteeringVec`.
* Section II, Eq. (1): `IsBDRISScattering`, `IsDRISScattering`,
  `IsDRISScattering.isBDRISScattering`.
* Section II, Eq. (2) and line 84: `discretePhaseAngles`, `discretePhaseSet`,
  `unitCirclePhaseSet`, `discretePhaseSet_subset_unitCirclePhaseSet`.
* Section II, Eqs. (3)–(6): `commChannel`, `commRxSignal`,
  `radarRespMatrix`, `radarRxSignal`, `snrComm`, `snrRadar`, `snrTotal`.

## Formalization Notes

* In Eq. (2) (`main.tex`, line 80) and Eq. (26) (`main.tex`, line 271), the discrete phase-angle
  set is written `\Pi_M = \{1, 2\pi/M, \ldots, 2\pi(M-1)/M\}`, writing the complex root of unity
  `1 = e^{\mathrm{j}\cdot 0}` in place of the phase angle `0 = 2\pi \cdot 0 / M` used in Eq. (27)
  (`main.tex`, lines 278–282). We formalize both the consistent `0`-indexed set
  `discretePhaseAngles` / `discretePhaseSet` and the literal set `discretePhaseAnglesLiteral` /
  `discretePhaseSetLiteral`, proving in `zero_not_mem_discretePhaseAnglesLiteral` and
  `one_not_mem_discretePhaseSetLiteral_two` that the `m = 0` phase `e^{\mathrm{j}\cdot 0} = 1`
  is excluded by the literal formula.
-/

public section

open scoped Matrix Kronecker

namespace Papers.arxiv_2402_14157

/-! ### Inverse vectorization, half-vectorization, and duplication matrix -/

section Vectorization

variable {m n R : Type*}

/-- Inverse column-stacking vectorization `\mathrm{vec}_{m,n}^{-1}`, reshaping a vector indexed by
`n × m` into a matrix in `Matrix m n R` such that `(vecInv v).vec = v`. -/
def vecInv (v : n × m → R) : Matrix m n R :=
  Matrix.of fun i j ↦ v (j, i)

theorem vecInv_def (v : n × m → R) : vecInv v = Matrix.of fun i j ↦ v (j, i) := by
  rfl

@[simp]
theorem vecInv_apply (v : n × m → R) (i : m) (j : n) : vecInv v i j = v (j, i) := by
  rfl

@[simp]
theorem vec_vecInv (v : n × m → R) : (vecInv v).vec = v := by
  ext ⟨j, i⟩
  rfl

@[simp]
theorem vecInv_vec (A : Matrix m n R) : vecInv A.vec = A := by
  ext i j
  rfl

/-- Column-stacking vectorization as an equivalence between `Matrix m n R` and `n × m → R`. -/
def vecEquiv (m n R : Type*) : Matrix m n R ≃ (n × m → R) where
  toFun := Matrix.vec
  invFun := vecInv
  left_inv := vecInv_vec
  right_inv := vec_vecInv

@[simp]
theorem vecEquiv_apply (A : Matrix m n R) : vecEquiv m n R A = A.vec := by
  rfl

@[simp]
theorem vecEquiv_symm_apply (v : n × m → R) : (vecEquiv m n R).symm v = vecInv v := by
  rfl

end Vectorization

section HalfVectorization

/-- The index type of the lower-triangular entries `(j, i)` of an `n × n` matrix, where `j = p.1`
is the column index and `i = p.2` is the row index satisfying `j ≤ i`. -/
abbrev LowerTriIdx (n : ℕ) : Type :=
  { p : Fin n × Fin n // p.1 ≤ p.2 }

/-- The number of lower-triangular indices of an `n × n` matrix is `n * (n + 1) / 2`. -/
theorem card_lowerTriIdx (n : ℕ) : Fintype.card (LowerTriIdx n) = n * (n + 1) / 2 := by
  classical
  let lower : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.1 ≤ p.2
  let upper : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.2 ≤ p.1
  have hcard : Fintype.card (LowerTriIdx n) = lower.card :=
    Fintype.card_subtype (fun p : Fin n × Fin n ↦ p.1 ≤ p.2)
  have hswap : lower.card = upper.card := by
    refine Finset.card_bij (fun p _ ↦ Prod.swap p) ?_ ?_ ?_
    · intro ⟨j, i⟩ hp
      simp only [lower, upper, Finset.mem_filter, Finset.mem_univ, true_and, Prod.swap] at hp ⊢
      exact hp
    · intro p₁ _ p₂ _ h
      exact Prod.swap_injective h
    · intro ⟨j, i⟩ hp
      refine ⟨(i, j), ?_, rfl⟩
      simp only [lower, upper, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
  have hunion : lower ∪ upper = Finset.univ := by
    ext ⟨j, i⟩
    simp only [lower, upper, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    exact le_total j i
  have hinter : lower ∩ upper = Finset.univ.image (fun i : Fin n ↦ (i, i)) := by
    ext ⟨j, i⟩
    simp only [lower, upper, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨hji, hij⟩
      exact ⟨j, rfl, le_antisymm hji hij⟩
    · rintro ⟨k, rfl, rfl⟩
      exact ⟨le_rfl, le_rfl⟩
  have hinter_card : (lower ∩ upper).card = n := by
    rw [hinter, Finset.card_image_of_injective]
    · simp
    · intro a b h
      exact (Prod.mk.injEq a a b b).mp h |>.1
  have hunion_card : (lower ∪ upper).card = n * n := by
    rw [hunion]
    simp
  have hsum : 2 * lower.card = n * (n + 1) := by
    calc
      2 * lower.card = lower.card + upper.card := by omega
      _ = (lower ∪ upper).card + (lower ∩ upper).card :=
        (Finset.card_union_add_card_inter lower upper).symm
      _ = n * n + n := by rw [hunion_card, hinter_card]
      _ = n * (n + 1) := by ring
  rw [hcard, ← hsum, Nat.mul_div_right _ (by decide)]

/-- Symmetrized lower-triangular projection mapping any matrix index pair `(j, i)` to
`⟨(j, i), _⟩` when `j ≤ i` and to `⟨(i, j), _⟩` when `i < j`. -/
def symmPair {n : ℕ} (p : Fin n × Fin n) : LowerTriIdx n :=
  if h : p.1 ≤ p.2 then ⟨p, h⟩ else ⟨(p.2, p.1), le_of_not_ge h⟩

theorem symmPair_def {n : ℕ} (p : Fin n × Fin n) :
    symmPair p = if h : p.1 ≤ p.2 then ⟨p, h⟩ else ⟨(p.2, p.1), le_of_not_ge h⟩ := by
  rfl

@[simp]
theorem symmPair_of_le {n : ℕ} {j i : Fin n} (h : j ≤ i) :
    symmPair (j, i) = ⟨(j, i), h⟩ := by
  simp [symmPair, h]

@[simp]
theorem symmPair_swap {n : ℕ} (p : Fin n × Fin n) :
    symmPair p.swap = symmPair p := by
  rcases p with ⟨j, i⟩
  by_cases h : j ≤ i
  · by_cases h' : i ≤ j
    · have hij : i = j := le_antisymm h' h
      subst hij
      simp [symmPair]
    · simp [symmPair, h, h']
  · have h' : i ≤ j := le_of_not_ge h
    simp [symmPair, h, h']

@[simp]
theorem symmPair_coe {n : ℕ} (q : LowerTriIdx n) :
    symmPair q.1 = q := by
  rcases q with ⟨⟨j, i⟩, h⟩
  simp [symmPair, h]

/-- Half-vectorization `\mathrm{vech}(\mathbf{A})` of an `n × n` matrix `A`, extracting the
lower-triangular entries `(i, j)` with `j ≤ i`. -/
def vech {n : ℕ} {R : Type*} (A : Matrix (Fin n) (Fin n) R) : LowerTriIdx n → R :=
  fun q ↦ A q.1.2 q.1.1

theorem vech_def {n : ℕ} {R : Type*} (A : Matrix (Fin n) (Fin n) R) :
    vech A = fun q ↦ A q.1.2 q.1.1 := by
  rfl

@[simp]
theorem vech_apply {n : ℕ} {R : Type*} (A : Matrix (Fin n) (Fin n) R) (q : LowerTriIdx n) :
    vech A q = A q.1.2 q.1.1 := by
  rfl

/-- Evaluating `vech A` at `symmPair p` for a symmetric matrix `A` yields `A.vec p`. -/
theorem vech_symmPair_of_isSymm {n : ℕ} {R : Type*} {A : Matrix (Fin n) (Fin n) R}
    (hA : A.IsSymm) (p : Fin n × Fin n) :
    vech A (symmPair p) = A.vec p := by
  rcases p with ⟨j, i⟩
  by_cases h : j ≤ i
  · simp [symmPair, h, Matrix.vec]
  · simp only [symmPair, h, ↓reduceDIte, vech_apply, Matrix.vec]
    exact hA.apply i j

/-- The `n² × (n(n+1)/2)` duplication matrix `\mathbf{D}_n`, whose `(p, q)` entry is `1` if the
symmetrized pair of `p` equals `q` and `0` otherwise. -/
def duplicationMatrix (n : ℕ) (R : Type*) [Zero R] [One R] :
    Matrix (Fin n × Fin n) (LowerTriIdx n) R :=
  Matrix.of fun p q ↦ if symmPair p = q then 1 else 0

theorem duplicationMatrix_def (n : ℕ) (R : Type*) [Zero R] [One R] :
    duplicationMatrix n R = Matrix.of fun p q ↦ if symmPair p = q then 1 else 0 := by
  rfl

@[simp]
theorem duplicationMatrix_apply (n : ℕ) (R : Type*) [Zero R] [One R]
    (p : Fin n × Fin n) (q : LowerTriIdx n) :
    duplicationMatrix n R p q = if symmPair p = q then 1 else 0 := by
  rfl

@[simp]
theorem duplicationMatrix_mulVec {n : ℕ} {R : Type*} [NonAssocSemiring R]
    (v : LowerTriIdx n → R) (p : Fin n × Fin n) :
    (duplicationMatrix n R *ᵥ v) p = v (symmPair p) := by
  simp [Matrix.mulVec, dotProduct, duplicationMatrix]

/-- For every symmetric `n × n` matrix `A`, the duplication matrix `D_n` transforms `vech A` into
`vec A`: `D_n *ᵥ vech A = A.vec`. -/
@[simp]
theorem duplicationMatrix_mulVec_vech {n : ℕ} {R : Type*} [NonAssocSemiring R]
    {A : Matrix (Fin n) (Fin n) R} (hA : A.IsSymm) :
    duplicationMatrix n R *ᵥ vech A = A.vec := by
  ext p
  rw [duplicationMatrix_mulVec, vech_symmPair_of_isSymm hA]

/-- Reshaping `D_n *ᵥ v` via `vecInv` always produces a symmetric `n × n` matrix. -/
theorem isSymm_vecInv_duplicationMatrix_mulVec {n : ℕ} {R : Type*} [NonAssocSemiring R]
    (v : LowerTriIdx n → R) :
    (vecInv (duplicationMatrix n R *ᵥ v)).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, vecInv_apply, duplicationMatrix_mulVec]
  exact congrArg v (symmPair_swap (j, i))

/-- Half-vectorization is a left inverse to reshaping `D_n *ᵥ v` via `vecInv`. -/
@[simp]
theorem vech_vecInv_duplicationMatrix_mulVec {n : ℕ} {R : Type*} [NonAssocSemiring R]
    (v : LowerTriIdx n → R) :
    vech (vecInv (duplicationMatrix n R *ᵥ v)) = v := by
  ext q
  simp [vech, vecInv, duplicationMatrix_mulVec]

/-- For any symmetric matrix `A`, reshaping `D_n *ᵥ vech A` via `vecInv` recovers `A`. -/
theorem vecInv_duplicationMatrix_mulVec_vech {n : ℕ} {R : Type*} [NonAssocSemiring R]
    {A : Matrix (Fin n) (Fin n) R} (hA : A.IsSymm) :
    vecInv (duplicationMatrix n R *ᵥ vech A) = A := by
  rw [duplicationMatrix_mulVec_vech hA, vecInv_vec]

/-- Uniqueness of the duplication matrix `D_n`: any matrix `D` satisfying `D *ᵥ vech A = A.vec`
for all symmetric `n × n` matrices `A` is equal to `duplicationMatrix n R`. -/
theorem duplicationMatrix_unique {n : ℕ} {R : Type*} [NonAssocSemiring R]
    (D : Matrix (Fin n × Fin n) (LowerTriIdx n) R)
    (hD : ∀ A : Matrix (Fin n) (Fin n) R, A.IsSymm → D *ᵥ vech A = A.vec) :
    D = duplicationMatrix n R := by
  ext p q
  let A : Matrix (Fin n) (Fin n) R := vecInv (duplicationMatrix n R *ᵥ Pi.single q 1)
  have hAsymm : A.IsSymm := isSymm_vecInv_duplicationMatrix_mulVec (Pi.single q 1)
  have hvechA : vech A = Pi.single q 1 := vech_vecInv_duplicationMatrix_mulVec (Pi.single q 1)
  have hEq := congrFun (hD A hAsymm) p
  rw [hvechA] at hEq
  have hLHS : (D *ᵥ Pi.single q 1) p = D p q := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have hRHS : A.vec p = duplicationMatrix n R p q := by
    simp [A, eq_comm]
  rw [← hLHS, hEq, hRHS]

/-- Since `duplicationMatrix` has `{0, 1}` entries, its conjugate transpose equals its transpose. -/
@[simp]
theorem conjTranspose_duplicationMatrix (n : ℕ) {R : Type*} [Semiring R] [StarRing R] :
    (duplicationMatrix n R)ᴴ = (duplicationMatrix n R)ᵀ := by
  ext q p
  simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply, duplicationMatrix_apply]
  split_ifs <;> simp

end HalfVectorization

/-! ### UPA steering vectors and BD-RIS phase sets -/

section SteeringAndPhases

/-- Horizontal uniform planar array (UPA) steering vector `\mathbf{a}_x(\theta_h, \theta_v)` of
length `Lx` with inter-element spacing `d` and carrier wavelength `waveLen`. -/
noncomputable def upaSteeringVecX (Lx : ℕ) (d waveLen θh θv : ℝ) : Fin Lx → ℂ :=
  fun k ↦ Complex.exp
    (Complex.I * ((2 * Real.pi * d * (k : ℝ) / waveLen * Real.cos θh * Real.sin θv : ℝ) : ℂ))

theorem upaSteeringVecX_def (Lx : ℕ) (d waveLen θh θv : ℝ) (k : Fin Lx) :
    upaSteeringVecX Lx d waveLen θh θv k =
      Complex.exp (Complex.I *
        ((2 * Real.pi * d * (k : ℝ) / waveLen * Real.cos θh * Real.sin θv : ℝ) : ℂ)) := by
  rfl

/-- Vertical uniform planar array (UPA) steering vector `\mathbf{a}_y(\theta_h, \theta_v)` of
length `Ly` with inter-element spacing `d` and carrier wavelength `waveLen`. -/
noncomputable def upaSteeringVecY (Ly : ℕ) (d waveLen θh θv : ℝ) : Fin Ly → ℂ :=
  fun l ↦ Complex.exp
    (Complex.I * ((2 * Real.pi * d * (l : ℝ) / waveLen * Real.cos θh * Real.sin θv : ℝ) : ℂ))

theorem upaSteeringVecY_def (Ly : ℕ) (d waveLen θh θv : ℝ) (l : Fin Ly) :
    upaSteeringVecY Ly d waveLen θh θv l =
      Complex.exp (Complex.I *
        ((2 * Real.pi * d * (l : ℝ) / waveLen * Real.cos θh * Real.sin θv : ℝ) : ℂ)) := by
  rfl

/-- Two-dimensional UPA RIS steering vector `\mathbf{a}(\theta_h, \theta_v) = \mathbf{a}_x \otimes
\mathbf{a}_y` indexed by `Fin Lx × Fin Ly`. -/
noncomputable def upaSteeringVec (Lx Ly : ℕ) (d waveLen θh θv : ℝ) : Fin Lx × Fin Ly → ℂ :=
  fun kl ↦ upaSteeringVecX Lx d waveLen θh θv kl.1 * upaSteeringVecY Ly d waveLen θh θv kl.2

theorem upaSteeringVec_def (Lx Ly : ℕ) (d waveLen θh θv : ℝ) (kl : Fin Lx × Fin Ly) :
    upaSteeringVec Lx Ly d waveLen θh θv kl =
      upaSteeringVecX Lx d waveLen θh θv kl.1 * upaSteeringVecY Ly d waveLen θh θv kl.2 := by
  rfl

/-- Every entry of the UPA RIS steering vector has unit complex modulus. -/
@[simp]
theorem norm_upaSteeringVec (Lx Ly : ℕ) (d waveLen θh θv : ℝ) (kl : Fin Lx × Fin Ly) :
    ‖upaSteeringVec Lx Ly d waveLen θh θv kl‖ = 1 := by
  simp only [upaSteeringVec, upaSteeringVecX, upaSteeringVecY, norm_mul, mul_comm Complex.I,
    Complex.norm_exp_ofReal_mul_I, mul_one]

/-- The continuous unimodular phase set `\mathbf{\Omega} = \{ e^{\mathrm{j}\omega} :
\omega \in [0, 2\pi) \}`. -/
@[expose] def unitCirclePhaseSet : Set ℂ :=
  { s : ℂ | ∃ ω ∈ Set.Ico (0 : ℝ) (2 * Real.pi), s = Complex.exp (Complex.I * (ω : ℂ)) }

theorem unitCirclePhaseSet_def :
    unitCirclePhaseSet =
      { s : ℂ | ∃ ω ∈ Set.Ico (0 : ℝ) (2 * Real.pi), s = Complex.exp (Complex.I * (ω : ℂ)) } := by
  rfl

/-- Every element of `unitCirclePhaseSet` has complex norm `1`. -/
theorem norm_eq_one_of_mem_unitCirclePhaseSet {s : ℂ} (hs : s ∈ unitCirclePhaseSet) :
    ‖s‖ = 1 := by
  rcases hs with ⟨ω, _, rfl⟩
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

/-- For any real phase angle `ω`, `e^{\mathrm{j}\omega}` belongs to `unitCirclePhaseSet`. -/
theorem exp_I_mul_ofReal_mem_unitCirclePhaseSet (ω : ℝ) :
    Complex.exp (Complex.I * (ω : ℂ)) ∈ unitCirclePhaseSet := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  let k : ℤ := ⌊ω / (2 * Real.pi)⌋
  let ω₀ : ℝ := ω - (k : ℝ) * (2 * Real.pi)
  refine ⟨ω₀, ⟨?_, ?_⟩, ?_⟩
  · dsimp [ω₀, k]
    have hle := Int.floor_le (ω / (2 * Real.pi))
    have := (le_div_iff₀ h2pi).mp hle
    linarith
  · dsimp [ω₀, k]
    have hlt := Int.lt_floor_add_one (ω / (2 * Real.pi))
    have := (div_lt_iff₀ h2pi).mp hlt
    linarith
  · have hEq :
        Complex.I * (ω : ℂ) = Complex.I * (ω₀ : ℂ) + (k : ℂ) * (2 * Real.pi * Complex.I) := by
      dsimp [ω₀]
      push_cast
      ring
    rw [hEq, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- The `M`-ary discrete phase-angle set `\Pi_M = \{ 2\pi m / M : m \in \{0, \ldots, M-1\} \}`. -/
@[expose] def discretePhaseAngles (M : ℕ) : Set ℝ :=
  { ω : ℝ | ∃ m < M, ω = 2 * Real.pi * (m : ℝ) / (M : ℝ) }

theorem discretePhaseAngles_def (M : ℕ) :
    discretePhaseAngles M = { ω : ℝ | ∃ m < M, ω = 2 * Real.pi * (m : ℝ) / (M : ℝ) } := by
  rfl

/-- The `M`-ary discrete complex phase alphabet `\mathbf{\Omega}_M = \{ e^{\mathrm{j}\omega} :
\omega \in \Pi_M \}`. -/
@[expose] def discretePhaseSet (M : ℕ) : Set ℂ :=
  { s : ℂ | ∃ ω ∈ discretePhaseAngles M, s = Complex.exp (Complex.I * (ω : ℂ)) }

theorem discretePhaseSet_def (M : ℕ) :
    discretePhaseSet M =
      { s : ℂ | ∃ ω ∈ discretePhaseAngles M, s = Complex.exp (Complex.I * (ω : ℂ)) } := by
  rfl

/-- Every discrete phase in `\mathbf{\Omega}_M` lies in the continuous unimodular phase set
`\mathbf{\Omega}`. -/
theorem discretePhaseSet_subset_unitCirclePhaseSet (M : ℕ) :
    discretePhaseSet M ⊆ unitCirclePhaseSet := by
  rintro s ⟨ω, _, rfl⟩
  exact exp_I_mul_ofReal_mem_unitCirclePhaseSet ω

/-- For `M > 0`, the discrete phase set `\mathbf{\Omega}_M` contains `1 = e^{\mathrm{j}\cdot 0}`. -/
theorem one_mem_discretePhaseSet {M : ℕ} (hM : 0 < M) :
    (1 : ℂ) ∈ discretePhaseSet M := by
  refine ⟨0, ⟨0, hM, by simp⟩, by simp⟩

/-- The literal angle set `{1, 2π/M, ..., 2π(M-1)/M}` written in Eq. (2) (`main.tex`, line 80) and
Eq. (26) (`main.tex`, line 271), where `1` appears in place of the `m = 0` angle `0`. -/
def discretePhaseAnglesLiteral (M : ℕ) : Set ℝ :=
  { ω : ℝ | ω = 1 ∨ ∃ m : ℕ, 1 ≤ m ∧ m < M ∧ ω = 2 * Real.pi * (m : ℝ) / (M : ℝ) }

theorem discretePhaseAnglesLiteral_def (M : ℕ) :
    discretePhaseAnglesLiteral M =
      { ω : ℝ | ω = 1 ∨ ∃ m : ℕ, 1 ≤ m ∧ m < M ∧ ω = 2 * Real.pi * (m : ℝ) / (M : ℝ) } := by
  rfl

/-- The literal discrete phase set generated by `discretePhaseAnglesLiteral M`. -/
def discretePhaseSetLiteral (M : ℕ) : Set ℂ :=
  { s : ℂ | ∃ ω ∈ discretePhaseAnglesLiteral M, s = Complex.exp (Complex.I * (ω : ℂ)) }

theorem discretePhaseSetLiteral_def (M : ℕ) :
    discretePhaseSetLiteral M =
      { s : ℂ | ∃ ω ∈ discretePhaseAnglesLiteral M, s = Complex.exp (Complex.I * (ω : ℂ)) } := by
  rfl

/-- The `m = 0` phase angle `0` used in Eq. (27) (`main.tex`, lines 278–282) does not belong to
the literal angle set `discretePhaseAnglesLiteral M` of Eq. (2). -/
theorem zero_not_mem_discretePhaseAnglesLiteral (M : ℕ) :
    (0 : ℝ) ∉ discretePhaseAnglesLiteral M := by
  rintro (h1 | ⟨m, hm1, hmM, h0⟩)
  · norm_num at h1
  · have hM : (0 : ℝ) < (M : ℝ) := by
      exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (hm1.trans_lt hmM).le
    have hm : (0 : ℝ) < (m : ℝ) := by
      exact_mod_cast Nat.zero_lt_one.trans_le hm1
    have hpi : 0 < 2 * Real.pi * (m : ℝ) / (M : ℝ) := by
      have := Real.pi_pos
      positivity
    linarith

/-- For `M = 2`, the `m = 0` discrete phase `e^{\mathrm{j}\cdot 0} = 1` produced by Eq. (27)
(`main.tex`, line 282) does not belong to `discretePhaseSetLiteral 2`. -/
theorem one_not_mem_discretePhaseSetLiteral_two :
    (1 : ℂ) ∉ discretePhaseSetLiteral 2 := by
  rintro ⟨ω, hω, hExp⟩
  have hIm := congrArg Complex.im hExp
  rw [Complex.one_im, mul_comm Complex.I, Complex.exp_ofReal_mul_I_im] at hIm
  rcases hω with rfl | ⟨m, hm1, hm2, rfl⟩
  · have hsin1 : 0 < Real.sin 1 :=
      Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.two_le_pi])
    linarith
  · have hm : m = 1 := by omega
    subst hm
    have hpi : 2 * Real.pi * ((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) = Real.pi := by
      push_cast
      ring
    have hRe := congrArg Complex.re hExp
    rw [Complex.one_re, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re, hpi, Real.cos_pi] at hRe
    norm_num at hRe

/-- Predicate stating that all entries of a vector lie in the continuous unimodular phase set
`\mathbf{\Omega}`. -/
@[expose] def IsUnimodularVec {ι : Type*} (v : ι → ℂ) : Prop :=
  ∀ i, v i ∈ unitCirclePhaseSet

@[simp]
theorem isUnimodularVec_iff {ι : Type*} (v : ι → ℂ) :
    IsUnimodularVec v ↔ ∀ i, v i ∈ unitCirclePhaseSet :=
  Iff.rfl

/-- Predicate stating that all entries of a vector lie in the `M`-ary quantized phase set
`\mathbf{\Omega}_M`. -/
@[expose] def IsQuantizedVec (M : ℕ) {ι : Type*} (v : ι → ℂ) : Prop :=
  ∀ i, v i ∈ discretePhaseSet M

@[simp]
theorem isQuantizedVec_iff (M : ℕ) {ι : Type*} (v : ι → ℂ) :
    IsQuantizedVec M v ↔ ∀ i, v i ∈ discretePhaseSet M :=
  Iff.rfl

/-- Every `M`-ary quantized vector is unimodular. -/
theorem IsQuantizedVec.isUnimodularVec {M : ℕ} {ι : Type*} {v : ι → ℂ} (h : IsQuantizedVec M v) :
    IsUnimodularVec v :=
  fun i ↦ discretePhaseSet_subset_unitCirclePhaseSet M (h i)

/-- The Euclidean inner product `star v ⬝ᵥ v` of a unimodular vector `v : ι → ℂ` over a finite
index type `ι` equals `Fintype.card ι`. -/
theorem IsUnimodularVec.star_dotProduct_self {ι : Type*} [Fintype ι] {v : ι → ℂ}
    (hv : IsUnimodularVec v) :
    star v ⬝ᵥ v = (Fintype.card ι : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.star_def]
  have hterm : ∀ i : ι, (starRingEnd ℂ) (v i) * v i = 1 := by
    intro i
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      norm_eq_one_of_mem_unitCirclePhaseSet (hv i), one_pow, Complex.ofReal_one]
  simp [hterm]

/-- If `ϕ : LowerTriIdx L → ℂ` is unimodular, then `D_L *ᵥ ϕ` is unimodular. -/
theorem IsUnimodularVec.duplicationMatrix_mulVec {L : ℕ} {ϕ : LowerTriIdx L → ℂ}
    (hϕ : IsUnimodularVec ϕ) :
    IsUnimodularVec (duplicationMatrix L ℂ *ᵥ ϕ) := by
  intro p
  rw [Papers.arxiv_2402_14157.duplicationMatrix_mulVec]
  exact hϕ (symmPair p)

end SteeringAndPhases

/-! ### BD-RIS hardware constraints, received signals, and SNRs -/

section SystemModel

variable {K L N : ℕ}

/-- Hardware constraint (Eq. (1)) for a fully-connected Beyond Diagonal RIS (BD-RIS) scattering
matrix `\mathbf{\Phi} \in \mathbb{C}^{L \times L}`: complex symmetric (`\mathbf{\Phi}^{\top} =
\mathbf{\Phi}`) and unitary (`\mathbf{\Phi}^{\mathrm{H}}\mathbf{\Phi} = \mathbf{I}`). -/
@[expose] def IsBDRISScattering (Φ : Matrix (Fin L) (Fin L) ℂ) : Prop :=
  Φ.IsSymm ∧ Φᴴ * Φ = 1

@[simp]
theorem isBDRISScattering_iff (Φ : Matrix (Fin L) (Fin L) ℂ) :
    IsBDRISScattering Φ ↔ Φ.IsSymm ∧ Φᴴ * Φ = 1 :=
  Iff.rfl

/-- Hardware constraint for a conventional Diagonal RIS (D-RIS) scattering matrix: diagonal and
unitary (`\mathbf{\Phi}^{\mathrm{H}}\mathbf{\Phi} = \mathbf{I}`). -/
@[expose] def IsDRISScattering (Φ : Matrix (Fin L) (Fin L) ℂ) : Prop :=
  Φ.IsDiag ∧ Φᴴ * Φ = 1

@[simp]
theorem isDRISScattering_iff (Φ : Matrix (Fin L) (Fin L) ℂ) :
    IsDRISScattering Φ ↔ Φ.IsDiag ∧ Φᴴ * Φ = 1 :=
  Iff.rfl

/-- Every conventional diagonal RIS (D-RIS) scattering matrix satisfies the fully-connected
BD-RIS hardware constraints (Eq. (1)). -/
theorem IsDRISScattering.isBDRISScattering {Φ : Matrix (Fin L) (Fin L) ℂ}
    (h : IsDRISScattering Φ) :
    IsBDRISScattering Φ :=
  ⟨h.1.isSymm, h.2⟩

/-- Effective communications channel matrix `\mathbf{C} = \mathbf{F} + \mathbf{H}\mathbf{\Phi}
\mathbf{G} \in \mathbb{C}^{K \times N}`. -/
def commChannel (F : Matrix (Fin K) (Fin N) ℂ) (H : Matrix (Fin K) (Fin L) ℂ)
    (Φ : Matrix (Fin L) (Fin L) ℂ) (G : Matrix (Fin L) (Fin N) ℂ) :
    Matrix (Fin K) (Fin N) ℂ :=
  F + H * Φ * G

theorem commChannel_def (F : Matrix (Fin K) (Fin N) ℂ) (H : Matrix (Fin K) (Fin L) ℂ)
    (Φ : Matrix (Fin L) (Fin L) ℂ) (G : Matrix (Fin L) (Fin N) ℂ) :
    commChannel F H Φ G = F + H * Φ * G := by
  rfl

/-- Concatenated received communications signal vector (Eq. (3)):
`\mathbf{y}_c = (\mathbf{F} + \mathbf{H}\mathbf{\Phi}\mathbf{G})\mathbf{P}\mathbf{s} +
\mathbf{n}_c`. -/
def commRxSignal (F : Matrix (Fin K) (Fin N) ℂ) (H : Matrix (Fin K) (Fin L) ℂ)
    (Φ : Matrix (Fin L) (Fin L) ℂ) (G : Matrix (Fin L) (Fin N) ℂ)
    (P : Matrix (Fin N) (Fin K) ℂ) (s nc : Fin K → ℂ) : Fin K → ℂ :=
  (commChannel F H Φ G * P) *ᵥ s + nc

theorem commRxSignal_def (F : Matrix (Fin K) (Fin N) ℂ) (H : Matrix (Fin K) (Fin L) ℂ)
    (Φ : Matrix (Fin L) (Fin L) ℂ) (G : Matrix (Fin L) (Fin N) ℂ)
    (P : Matrix (Fin N) (Fin K) ℂ) (s nc : Fin K → ℂ) :
    commRxSignal F H Φ G P s nc = (commChannel F H Φ G * P) *ᵥ s + nc := by
  rfl

/-- Symmetric rank-one steering outer product `\mathbf{a}\mathbf{a}^{\top} \in
\mathbb{C}^{L \times L}` for a steering vector `a : Fin L → ℂ`. -/
def steeringOuter (a : Fin L → ℂ) : Matrix (Fin L) (Fin L) ℂ :=
  Matrix.vecMulVec a a

theorem steeringOuter_def (a : Fin L → ℂ) : steeringOuter a = Matrix.vecMulVec a a := by
  rfl

@[simp]
theorem steeringOuter_apply (a : Fin L → ℂ) (i j : Fin L) :
    steeringOuter a i j = a i * a j := by
  rfl

/-- The steering outer product `\mathbf{a}\mathbf{a}^{\top}` is symmetric. -/
theorem isSymm_steeringOuter (a : Fin L → ℂ) : (steeringOuter a).IsSymm := by
  ext i j
  simp [mul_comm]

/-- NLoS radar target response matrix `\mathbf{R} = \alpha_T \mathbf{G}^{\top}\mathbf{\Phi}
\mathbf{a}\mathbf{a}^{\top}\mathbf{\Phi}\mathbf{G} \in \mathbb{C}^{N \times N}`. -/
def radarRespMatrix (αT : ℂ) (G : Matrix (Fin L) (Fin N) ℂ)
    (Φ : Matrix (Fin L) (Fin L) ℂ) (a : Fin L → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  αT • (Gᵀ * Φ * steeringOuter a * Φ * G)

theorem radarRespMatrix_def (αT : ℂ) (G : Matrix (Fin L) (Fin N) ℂ)
    (Φ : Matrix (Fin L) (Fin L) ℂ) (a : Fin L → ℂ) :
    radarRespMatrix αT G Φ a = αT • (Gᵀ * Φ * steeringOuter a * Φ * G) := by
  rfl

/-- Stacked received radar sensing signal vector at the DFBS (Eq. (4)):
`\mathbf{y}_r = \mathbf{R}\mathbf{P}\mathbf{s} + \mathbf{n}_r`. -/
def radarRxSignal (αT : ℂ) (G : Matrix (Fin L) (Fin N) ℂ)
    (Φ : Matrix (Fin L) (Fin L) ℂ) (a : Fin L → ℂ)
    (P : Matrix (Fin N) (Fin K) ℂ) (s : Fin K → ℂ) (nr : Fin N → ℂ) : Fin N → ℂ :=
  (radarRespMatrix αT G Φ a * P) *ᵥ s + nr

theorem radarRxSignal_def (αT : ℂ) (G : Matrix (Fin L) (Fin N) ℂ)
    (Φ : Matrix (Fin L) (Fin L) ℂ) (a : Fin L → ℂ)
    (P : Matrix (Fin N) (Fin K) ℂ) (s : Fin K → ℂ) (nr : Fin N → ℂ) :
    radarRxSignal αT G Φ a P s nr = (radarRespMatrix αT G Φ a * P) *ᵥ s + nr := by
  rfl

/-- Output SNR at the communications receivers (Eq. (5)):
`\mathrm{SNR}_c = \frac{1}{\sigma_c^2}\mathrm{Tr}(\mathbf{C}\mathbf{P}\mathbf{P}^{\mathrm{H}}
\mathbf{C}^{\mathrm{H}})`. -/
noncomputable def snrComm (σcSq : ℝ) (F : Matrix (Fin K) (Fin N) ℂ)
    (H : Matrix (Fin K) (Fin L) ℂ) (Φ : Matrix (Fin L) (Fin L) ℂ)
    (G : Matrix (Fin L) (Fin N) ℂ) (P : Matrix (Fin N) (Fin K) ℂ) : ℝ :=
  (1 / σcSq) * (commChannel F H Φ G * P * Pᴴ * (commChannel F H Φ G)ᴴ).trace.re

theorem snrComm_def (σcSq : ℝ) (F : Matrix (Fin K) (Fin N) ℂ)
    (H : Matrix (Fin K) (Fin L) ℂ) (Φ : Matrix (Fin L) (Fin L) ℂ)
    (G : Matrix (Fin L) (Fin N) ℂ) (P : Matrix (Fin N) (Fin K) ℂ) :
    snrComm σcSq F H Φ G P =
      (1 / σcSq) * (commChannel F H Φ G * P * Pᴴ * (commChannel F H Φ G)ᴴ).trace.re := by
  rfl

/-- Output SNR at the DFBS radar receiver (Eq. (6)):
`\mathrm{SNR}_r = \frac{1}{\sigma_r^2}\mathrm{Tr}(\mathbf{R}\mathbf{P}\mathbf{P}^{\mathrm{H}}
\mathbf{R}^{\mathrm{H}})`. -/
noncomputable def snrRadar (σrSq : ℝ) (αT : ℂ) (G : Matrix (Fin L) (Fin N) ℂ)
    (Φ : Matrix (Fin L) (Fin L) ℂ) (a : Fin L → ℂ) (P : Matrix (Fin N) (Fin K) ℂ) : ℝ :=
  (1 / σrSq) * (radarRespMatrix αT G Φ a * P * Pᴴ * (radarRespMatrix αT G Φ a)ᴴ).trace.re

theorem snrRadar_def (σrSq : ℝ) (αT : ℂ) (G : Matrix (Fin L) (Fin N) ℂ)
    (Φ : Matrix (Fin L) (Fin L) ℂ) (a : Fin L → ℂ) (P : Matrix (Fin N) (Fin K) ℂ) :
    snrRadar σrSq αT G Φ a P =
      (1 / σrSq) * (radarRespMatrix αT G Φ a * P * Pᴴ * (radarRespMatrix αT G Φ a)ᴴ).trace.re := by
  rfl

/-- Weighted sum ISAC design objective `\mathrm{SNR}_T = \beta \mathrm{SNR}_r +
(1 - \beta)\mathrm{SNR}_c`. -/
noncomputable def snrTotal (β σcSq σrSq : ℝ) (αT : ℂ)
    (F : Matrix (Fin K) (Fin N) ℂ) (H : Matrix (Fin K) (Fin L) ℂ)
    (Φ : Matrix (Fin L) (Fin L) ℂ) (G : Matrix (Fin L) (Fin N) ℂ)
    (a : Fin L → ℂ) (P : Matrix (Fin N) (Fin K) ℂ) : ℝ :=
  β * snrRadar σrSq αT G Φ a P + (1 - β) * snrComm σcSq F H Φ G P

theorem snrTotal_def (β σcSq σrSq : ℝ) (αT : ℂ)
    (F : Matrix (Fin K) (Fin N) ℂ) (H : Matrix (Fin K) (Fin L) ℂ)
    (Φ : Matrix (Fin L) (Fin L) ℂ) (G : Matrix (Fin L) (Fin N) ℂ)
    (a : Fin L → ℂ) (P : Matrix (Fin N) (Fin K) ℂ) :
    snrTotal β σcSq σrSq αT F H Φ G a P =
      β * snrRadar σrSq αT G Φ a P + (1 - β) * snrComm σcSq F H Φ G P := by
  rfl

/-- For any complex matrices `X` and `P`, `\mathrm{Tr}(X P P^{\mathrm{H}} X^{\mathrm{H}}) =
\mathrm{vec}(X P)^{\mathrm{H}} \mathrm{vec}(X P)`. -/
theorem trace_mul_mul_conjTranspose_eq_star_vec_dotProduct_vec
    {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    (X : Matrix m n ℂ) (P : Matrix n p ℂ) :
    (X * P * Pᴴ * Xᴴ).trace = star (X * P).vec ⬝ᵥ (X * P).vec := by
  have h1 : X * P * Pᴴ * Xᴴ = (X * P) * (X * P)ᴴ := by
    simp [Matrix.mul_assoc]
  rw [h1, Matrix.star_vec_dotProduct_vec, Matrix.trace_mul_comm]

/-- For any complex vector `v : ι → ℂ`, `star v ⬝ᵥ v` has zero imaginary part and nonnegative
real part. -/
theorem star_dotProduct_self_im_eq_zero {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    (star v ⬝ᵥ v).im = 0 := by
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.im_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [mul_comm, Complex.mul_conj, Complex.ofReal_im]

/-- For any complex vector `v : ι → ℂ`, `0 ≤ (star v ⬝ᵥ v).re`. -/
theorem star_dotProduct_self_re_nonneg {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    0 ≤ (star v ⬝ᵥ v).re := by
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]
  exact Complex.normSq_nonneg (v i)

/-- The communications SNR is nonnegative whenever `\sigma_c^2 > 0`. -/
theorem snrComm_nonneg {σcSq : ℝ} (hσ : 0 < σcSq)
    (F : Matrix (Fin K) (Fin N) ℂ) (H : Matrix (Fin K) (Fin L) ℂ)
    (Φ : Matrix (Fin L) (Fin L) ℂ) (G : Matrix (Fin L) (Fin N) ℂ)
    (P : Matrix (Fin N) (Fin K) ℂ) :
    0 ≤ snrComm σcSq F H Φ G P := by
  rw [snrComm, trace_mul_mul_conjTranspose_eq_star_vec_dotProduct_vec]
  exact mul_nonneg (by positivity) (star_dotProduct_self_re_nonneg _)

/-- The radar sensing SNR is nonnegative whenever `\sigma_r^2 > 0`. -/
theorem snrRadar_nonneg {σrSq : ℝ} (hσ : 0 < σrSq) (αT : ℂ)
    (G : Matrix (Fin L) (Fin N) ℂ) (Φ : Matrix (Fin L) (Fin L) ℂ)
    (a : Fin L → ℂ) (P : Matrix (Fin N) (Fin K) ℂ) :
    0 ≤ snrRadar σrSq αT G Φ a P := by
  rw [snrRadar, trace_mul_mul_conjTranspose_eq_star_vec_dotProduct_vec]
  exact mul_nonneg (by positivity) (star_dotProduct_self_re_nonneg _)

end SystemModel

end Papers.arxiv_2402_14157
