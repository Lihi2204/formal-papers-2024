module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinbo Li and Christopher Phillips, "Detailed
   Error Analysis of the HHL Algorithm", arXiv:2401.17182 (v1),
   https://arxiv.org/abs/2401.17182. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.QuantumQuery.PhaseEstimation
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Registers, Tensor-Product Kets, and Unitary Primitives for the HHL Circuit

Defines the three-register Hilbert space and unitary quantum-circuit primitives used throughout the
formalization of *Detailed Error Analysis of the HHL Algorithm* (`arXiv:2401.17182v1` by Xinbo Li
and Christopher Phillips) under standard Lean axioms:

- The qutrit flag basis `FlagQutrit` (`well`, `ill`, `nothing`), the three-register state space
  `HHLState N T`, and the product ket constructor `ketProd`;
- The unit-vector Hilbert-space distance-fidelity identity
  `‖φ₁ - φ₂‖ = √(2 * (1 - Re ⟪φ₁, φ₂⟫))`;
- Sine-weighted clock state preparation `initClockState` and unitary `clockPrepUnitary` (constructed
  via `QuantumQuery.unitaryFromZeroReal`);
- Hamiltonian simulation `hamSimMatrix` and controlled Hamiltonian simulation unitary
  `controlledHamSim`;
- The Quantum Fourier Transform unitary `qftOp` on the clock register (reusing
  `QuantumQuery.qftUnitary.symm` from `PaperLib.Computability.QuantumQuery.PhaseEstimation`);
- Unitary register lifts `liftClockOp`, `liftICOp`, and `controlledFlagOp`.

## Main declarations

- `Papers.arxiv_2401_17182.FlagQutrit`: basis index type `{well, ill, nothing}` of the flag
  register `S`.
- `Papers.arxiv_2401_17182.flagBasis`: standard orthonormal basis kets of the qutrit flag
  register `EuclideanSpace ℂ FlagQutrit`.
- `Papers.arxiv_2401_17182.HHLState`, `Papers.arxiv_2401_17182.ketProd`: composite
  three-register Hilbert space and tensor-product ket constructor.
- `Papers.arxiv_2401_17182.norm_sub_eq_of_norm_eq_one`: unit-vector distance-fidelity identity.
- `Papers.arxiv_2401_17182.initClockState`, `Papers.arxiv_2401_17182.clockPrepUnitary`:
  sine-weighted clock state and unitary preparation operator.
- `Papers.arxiv_2401_17182.hamSimMatrix`, `Papers.arxiv_2401_17182.controlledHamSim`:
  Hamiltonian simulation matrix exponential and controlled unitary operator.
- `Papers.arxiv_2401_17182.qftOp`: Quantum Fourier Transform unitary on the clock register.
- `Papers.arxiv_2401_17182.liftClockOp`, `Papers.arxiv_2401_17182.liftICOp`,
  `Papers.arxiv_2401_17182.controlledFlagOp`: unitary lifts to composite register spaces.

## Source correspondence

- `manuscript.tex` (`arXiv:2401.17182v1`), and `\label{eq: distance between two states}`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators ComplexInnerProductSpace Matrix

namespace Papers.arxiv_2401_17182

/-! ### Qutrit Flag Register and Three-Register Hilbert Space -/

/-- Basis index type of the three-dimensional qutrit flag register `S` in the HHL circuit. -/
inductive FlagQutrit : Type
  /-- Basis index corresponding to well-conditioned eigenvalues. -/
  | well
  /-- Basis index corresponding to ill-conditioned eigenvalues. -/
  | ill
  /-- Unrotated initial basis index of the flag register. -/
  | nothing
  deriving DecidableEq, Repr

/-- Equivalence between `FlagQutrit` and `Fin 3` sending `nothing` to `0`, `well` to `1`, and `ill`
to `2`. -/
def flagQutritEquivFin3 : FlagQutrit ≃ Fin 3 where
  toFun s := match s with
    | FlagQutrit.nothing => ⟨0, by decide⟩
    | FlagQutrit.well => ⟨1, by decide⟩
    | FlagQutrit.ill => ⟨2, by decide⟩
  invFun i := match i with
    | ⟨0, _⟩ => FlagQutrit.nothing
    | ⟨1, _⟩ => FlagQutrit.well
    | ⟨2, _⟩ => FlagQutrit.ill
  left_inv s := by cases s <;> rfl
  right_inv i := by fin_cases i <;> rfl

@[simp]
theorem flagQutritEquivFin3_nothing : flagQutritEquivFin3 FlagQutrit.nothing = 0 := by rfl

@[simp]
theorem flagQutritEquivFin3_symm_zero : flagQutritEquivFin3.symm 0 = FlagQutrit.nothing := by rfl

/-- Finite-type instance on `FlagQutrit` induced by `flagQutritEquivFin3`. -/
instance instFintypeFlagQutrit : Fintype FlagQutrit :=
  Fintype.ofEquiv (Fin 3) flagQutritEquivFin3.symm

@[simp]
theorem fintype_card_flagQutrit : Fintype.card FlagQutrit = 3 := by
  rw [Fintype.card_congr flagQutritEquivFin3, Fintype.card_fin]

/-- Unitary coordinate equivalence between `EuclideanSpace ℂ FlagQutrit` and
`EuclideanSpace ℂ (Fin 3)` induced by `flagQutritEquivFin3`. -/
noncomputable def flagQutritSpaceEquiv :
    EuclideanSpace ℂ FlagQutrit ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 3) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ flagQutritEquivFin3

@[simp]
theorem flagQutritSpaceEquiv_apply (χ : EuclideanSpace ℂ FlagQutrit) (i : Fin 3) :
    flagQutritSpaceEquiv χ i = χ (flagQutritEquivFin3.symm i) := by
  simp [flagQutritSpaceEquiv]

@[simp]
theorem flagQutritSpaceEquiv_symm_apply (v : EuclideanSpace ℂ (Fin 3)) (s : FlagQutrit) :
    flagQutritSpaceEquiv.symm v s = v (flagQutritEquivFin3 s) := by
  simp [flagQutritSpaceEquiv]

/-- Standard orthonormal basis ket `|s⟩_S` in the qutrit flag register
`EuclideanSpace ℂ FlagQutrit`. -/
noncomputable def flagBasis (s : FlagQutrit) : EuclideanSpace ℂ FlagQutrit :=
  EuclideanSpace.single s 1

theorem flagBasis_def (s : FlagQutrit) :
    flagBasis s = EuclideanSpace.single s 1 := by rfl

@[simp]
theorem flagBasis_apply (s t : FlagQutrit) :
    flagBasis s t = if s = t then 1 else 0 := by
  simp [flagBasis, PiLp.single_apply, eq_comm]

@[simp]
theorem inner_flagBasis (s t : FlagQutrit) :
    ⟪flagBasis s, flagBasis t⟫ = if s = t then (1 : ℂ) else 0 := by
  simp [flagBasis, EuclideanSpace.inner_single_left, PiLp.single_apply]

@[simp]
theorem norm_flagBasis (s : FlagQutrit) : ‖flagBasis s‖ = 1 := by
  simp [flagBasis]

/-- Composite three-register Hilbert space `H_I ⊗ H_C ⊗ H_S` for an `N`-dimensional input/output
register, a `T`-dimensional clock register, and the qutrit flag register. -/
abbrev HHLState (N T : ℕ) : Type := EuclideanSpace ℂ (Fin N × Fin T × FlagQutrit)

/-- Tensor-product ket `|ψ⟩_I ⊗ |φ⟩_C ⊗ |χ⟩_S` in `HHLState N T`. -/
noncomputable def ketProd {N T : ℕ} (ψ : EuclideanSpace ℂ (Fin N))
    (φ : EuclideanSpace ℂ (Fin T)) (χ : EuclideanSpace ℂ FlagQutrit) : HHLState N T :=
  WithLp.toLp 2 fun idx : Fin N × Fin T × FlagQutrit ↦ ψ idx.1 * φ idx.2.1 * χ idx.2.2

theorem ketProd_def {N T : ℕ} (ψ : EuclideanSpace ℂ (Fin N))
    (φ : EuclideanSpace ℂ (Fin T)) (χ : EuclideanSpace ℂ FlagQutrit) :
    ketProd ψ φ χ =
      WithLp.toLp 2 fun idx : Fin N × Fin T × FlagQutrit ↦ ψ idx.1 * φ idx.2.1 * χ idx.2.2 := by
  rfl

@[simp]
theorem ketProd_apply {N T : ℕ} (ψ : EuclideanSpace ℂ (Fin N))
    (φ : EuclideanSpace ℂ (Fin T)) (χ : EuclideanSpace ℂ FlagQutrit)
    (i : Fin N) (k : Fin T) (s : FlagQutrit) :
    ketProd ψ φ χ (i, k, s) = ψ i * φ k * χ s := by rfl

/-- Multiplicativity of the inner product on tensor-product kets `ketProd`. -/
theorem inner_ketProd {N T : ℕ} (ψ₁ ψ₂ : EuclideanSpace ℂ (Fin N))
    (φ₁ φ₂ : EuclideanSpace ℂ (Fin T)) (χ₁ χ₂ : EuclideanSpace ℂ FlagQutrit) :
    ⟪ketProd ψ₁ φ₁ χ₁, ketProd ψ₂ φ₂ χ₂⟫ = ⟪ψ₁, ψ₂⟫ * ⟪φ₁, φ₂⟫ * ⟪χ₁, χ₂⟫ := by
  have hterm : ∀ (i : Fin N) (k : Fin T) (s : FlagQutrit),
      (ψ₂ i * φ₂ k * χ₂ s) *
        (((starRingEnd ℂ) (ψ₁ i) * (starRingEnd ℂ) (φ₁ k)) * (starRingEnd ℂ) (χ₁ s)) =
        (ψ₂ i * (starRingEnd ℂ) (ψ₁ i)) *
          ((φ₂ k * (starRingEnd ℂ) (φ₁ k)) * (χ₂ s * (starRingEnd ℂ) (χ₁ s))) :=
    fun _ _ _ ↦ by ring
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type]
  change (∑ x : Fin N, ∑ y : Fin T, ∑ z : FlagQutrit,
      (ketProd ψ₂ φ₂ χ₂) (x, y, z) * (starRingEnd ℂ) ((ketProd ψ₁ φ₁ χ₁) (x, y, z))) =
    (∑ x : Fin N, ψ₂ x * (starRingEnd ℂ) (ψ₁ x)) *
      (∑ y : Fin T, φ₂ y * (starRingEnd ℂ) (φ₁ y)) *
      (∑ z : FlagQutrit, χ₂ z * (starRingEnd ℂ) (χ₁ z))
  simp_rw [ketProd_apply, map_mul, hterm, ← Finset.mul_sum, ← Finset.sum_mul, mul_assoc]

/-- Squared Euclidean norm of a tensor-product ket `ketProd`. -/
theorem norm_sq_ketProd {N T : ℕ} (ψ : EuclideanSpace ℂ (Fin N))
    (φ : EuclideanSpace ℂ (Fin T)) (χ : EuclideanSpace ℂ FlagQutrit) :
    ‖ketProd ψ φ χ‖ ^ 2 = ‖ψ‖ ^ 2 * ‖φ‖ ^ 2 * ‖χ‖ ^ 2 := by
  have h : (‖ketProd ψ φ χ‖ ^ 2 : ℂ) = ⟪ketProd ψ φ χ, ketProd ψ φ χ⟫ :=
    (inner_self_eq_norm_sq_to_K (ketProd ψ φ χ)).symm
  rw [inner_ketProd, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
    inner_self_eq_norm_sq_to_K] at h
  exact Complex.ofReal_injective (by simpa using h)

/-- Scalar linearity of `ketProd` in the first register. -/
theorem ketProd_smul_left {N T : ℕ} (c : ℂ) (ψ : EuclideanSpace ℂ (Fin N))
    (φ : EuclideanSpace ℂ (Fin T)) (χ : EuclideanSpace ℂ FlagQutrit) :
    ketProd (c • ψ) φ χ = c • ketProd ψ φ χ := by
  ext ⟨i, k, s⟩; simp [ketProd_apply, mul_assoc]

/-- Scalar linearity of `ketProd` in the second register. -/
theorem ketProd_smul_mid {N T : ℕ} (c : ℂ) (ψ : EuclideanSpace ℂ (Fin N))
    (φ : EuclideanSpace ℂ (Fin T)) (χ : EuclideanSpace ℂ FlagQutrit) :
    ketProd ψ (c • φ) χ = c • ketProd ψ φ χ := by
  ext ⟨i, k, s⟩; simp [ketProd_apply]; ring

/-- Scalar linearity of `ketProd` in the third register. -/
theorem ketProd_smul_right {N T : ℕ} (c : ℂ) (ψ : EuclideanSpace ℂ (Fin N))
    (φ : EuclideanSpace ℂ (Fin T)) (χ : EuclideanSpace ℂ FlagQutrit) :
    ketProd ψ φ (c • χ) = c • ketProd ψ φ χ := by
  ext ⟨i, k, s⟩; simp [ketProd_apply]; ring

/-- Additivity of `ketProd` in the first register. -/
theorem ketProd_add_left {N T : ℕ} (ψ₁ ψ₂ : EuclideanSpace ℂ (Fin N))
    (φ : EuclideanSpace ℂ (Fin T)) (χ : EuclideanSpace ℂ FlagQutrit) :
    ketProd (ψ₁ + ψ₂) φ χ = ketProd ψ₁ φ χ + ketProd ψ₂ φ χ := by
  ext ⟨i, k, s⟩; simp [ketProd_apply]; ring

/-- Additivity of `ketProd` in the second register. -/
theorem ketProd_add_mid {N T : ℕ} (ψ : EuclideanSpace ℂ (Fin N))
    (φ₁ φ₂ : EuclideanSpace ℂ (Fin T)) (χ : EuclideanSpace ℂ FlagQutrit) :
    ketProd ψ (φ₁ + φ₂) χ = ketProd ψ φ₁ χ + ketProd ψ φ₂ χ := by
  ext ⟨i, k, s⟩; simp [ketProd_apply]; ring

/-- Additivity of `ketProd` in the third register. -/
theorem ketProd_add_right {N T : ℕ} (ψ : EuclideanSpace ℂ (Fin N))
    (φ : EuclideanSpace ℂ (Fin T)) (χ₁ χ₂ : EuclideanSpace ℂ FlagQutrit) :
    ketProd ψ φ (χ₁ + χ₂) = ketProd ψ φ χ₁ + ketProd ψ φ χ₂ := by
  ext ⟨i, k, s⟩; simp [ketProd_apply]; ring

/-- Finite-sum linearity of `ketProd` in the first register. -/
theorem ketProd_sum_left {N T : ℕ} {ι : Type*} (s : Finset ι)
    (ψ : ι → EuclideanSpace ℂ (Fin N)) (φ : EuclideanSpace ℂ (Fin T))
    (χ : EuclideanSpace ℂ FlagQutrit) :
    ketProd (∑ i ∈ s, ψ i) φ χ = ∑ i ∈ s, ketProd (ψ i) φ χ := by
  classical
  induction s using Finset.induction_on with
  | empty => ext ⟨a, b, c⟩; simp [ketProd_apply]
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ketProd_add_left, ih]

/-- Finite-sum linearity of `ketProd` in the second register. -/
theorem ketProd_sum_mid {N T : ℕ} {ι : Type*} (s : Finset ι)
    (ψ : EuclideanSpace ℂ (Fin N)) (φ : ι → EuclideanSpace ℂ (Fin T))
    (χ : EuclideanSpace ℂ FlagQutrit) :
    ketProd ψ (∑ k ∈ s, φ k) χ = ∑ k ∈ s, ketProd ψ (φ k) χ := by
  classical
  induction s using Finset.induction_on with
  | empty => ext ⟨a, b, c⟩; simp [ketProd_apply]
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ketProd_add_mid, ih]

/-- Parseval identity `‖∑_i c_i • v_i‖^2 = ∑_i ‖c_i‖^2` for an orthonormal family `v`. -/
theorem norm_sq_sum_smul_of_orthonormal {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] {v : ι → E} (hv : Orthonormal ℂ v)
    (c : ι → ℂ) :
    ‖∑ i : ι, c i • v i‖ ^ 2 = ∑ i : ι, ‖c i‖ ^ 2 := by
  classical
  have h : (‖∑ i : ι, c i • v i‖ ^ 2 : ℂ) = ⟪∑ i : ι, c i • v i, ∑ j : ι, c j • v j⟫ :=
    (inner_self_eq_norm_sq_to_K (∑ i : ι, c i • v i)).symm
  rw [sum_inner] at h
  simp_rw [inner_sum, inner_smul_left, inner_smul_right, orthonormal_iff_ite.mp hv] at h
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h
  have hmul : ∀ i : ι, (starRingEnd ℂ) (c i) * c i = ((‖c i‖ ^ 2 : ℝ) : ℂ) := fun i ↦ by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [hmul, ← Complex.ofReal_sum] at h
  exact Complex.ofReal_injective (by simpa using h)

/-! ### Complex Hilbert-Space Distance-Fidelity Identity -/

/-- Squared distance-fidelity identity `‖φ₁ - φ₂‖^2 = 2 * (1 - Re ⟪φ₁, φ₂⟫)` for unit vectors in
a complex inner product space. -/
theorem norm_sub_sq_eq_of_norm_eq_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {φ₁ φ₂ : E} (h₁ : ‖φ₁‖ = 1) (h₂ : ‖φ₂‖ = 1) :
    ‖φ₁ - φ₂‖ ^ 2 = 2 * (1 - Complex.re ⟪φ₁, φ₂⟫) := by
  rw [@norm_sub_sq ℂ, h₁, h₂]
  simp only [RCLike.re_to_complex]
  ring

/-- Distance-fidelity identity `‖φ₁ - φ₂‖ = √(2 * (1 - Re ⟪φ₁, φ₂⟫))` for unit vectors in a
complex inner product space. -/
theorem norm_sub_eq_of_norm_eq_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {φ₁ φ₂ : E} (h₁ : ‖φ₁‖ = 1) (h₂ : ‖φ₂‖ = 1) :
    ‖φ₁ - φ₂‖ = Real.sqrt (2 * (1 - Complex.re ⟪φ₁, φ₂⟫)) := by
  rw [← norm_sub_sq_eq_of_norm_eq_one h₁ h₂, Real.sqrt_sq (norm_nonneg _)]

/-! ### Sine-Prepared Clock State and Unitary Preparation -/

/-- Sine-tapered clock state
`|Φ⟩ = √(2/T) ∑_{τ=0}^{T-1} sin((π/T)(τ + 1/2)) |τ⟩` on register `C`. -/
noncomputable def initClockState (T : ℕ) : EuclideanSpace ℂ (Fin T) :=
  WithLp.toLp 2 fun τ : Fin T ↦
    ((Real.sqrt (2 / T) * Real.sin (Real.pi / T * ((τ : ℝ) + 1 / 2)) : ℝ) : ℂ)

@[simp]
theorem initClockState_apply (T : ℕ) (τ : Fin T) :
    initClockState T τ =
      ((Real.sqrt (2 / T) * Real.sin (Real.pi / T * ((τ : ℝ) + 1 / 2)) : ℝ) : ℂ) := by rfl

private lemma sum_sin_sq_half_shift {T : ℕ} (hT : 2 ≤ T) :
    ∑ τ : Fin T, Real.sin (Real.pi / T * ((τ : ℝ) + 1 / 2)) ^ 2 = (T : ℝ) / 2 := by
  have hT_pos : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  have hT_ne : (T : ℝ) ≠ 0 := hT_pos.ne'
  have hT_ne_C : (T : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrew : ∀ τ : Fin T,
      Real.sin (Real.pi / T * ((τ : ℝ) + 1 / 2)) ^ 2 =
        1 / 2 - 1 / 2 * Real.cos (Real.pi / T + (τ : ℝ) * (2 * Real.pi / T)) := by
    intro τ
    rw [Real.sin_sq_eq_half_sub]
    have harg : 2 * (Real.pi / T * ((τ : ℝ) + 1 / 2)) =
        Real.pi / T + (τ : ℝ) * (2 * Real.pi / T) := by ring
    rw [harg]
    ring
  simp_rw [hrew, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum]
  have hcos_sum : ∑ τ : Fin T, Real.cos (Real.pi / T + (τ : ℝ) * (2 * Real.pi / T)) = 0 := by
    let z : ℂ := Complex.exp (Complex.I * ((2 * Real.pi / T : ℝ) : ℂ))
    have hz_ne : z ≠ 1 := by
      intro hz
      rw [Complex.exp_eq_one_iff] at hz
      obtain ⟨m, hm⟩ := hz
      have hm_real : (2 * Real.pi / T : ℝ) = m * (2 * Real.pi) := by
        simpa using congrArg Complex.im hm
      have hdiv : (1 : ℝ) / T = m := by
        have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
        field_simp [hT_ne, hpi] at hm_real ⊢
        linarith
      have hm_pos : (0 : ℝ) < m := by rw [← hdiv]; positivity
      have hm_ge : (1 : ℤ) ≤ m := Int.lt_iff_add_one_le.mp (by exact_mod_cast hm_pos)
      have hlt : (1 : ℝ) / T < 1 := (div_lt_one hT_pos).mpr (by exact_mod_cast (by omega : 1 < T))
      have hm_le : (m : ℝ) < 1 := hdiv ▸ hlt
      have hm_ge' : (1 : ℝ) ≤ m := by exact_mod_cast hm_ge
      linarith
    have hzT : z ^ T = 1 := by
      dsimp [z]
      rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
      refine ⟨1, ?_⟩
      push_cast
      field_simp [hT_ne_C]
    have hgeom : ∑ τ : Fin T, z ^ (τ : ℕ) = 0 := by
      rw [Fin.sum_univ_eq_sum_range, geom_sum_eq hz_ne, hzT, sub_self, zero_div]
    have hmul : Complex.exp (Complex.I * ((Real.pi / T : ℝ) : ℂ)) * ∑ τ : Fin T, z ^ (τ : ℕ) =
        ∑ τ : Fin T,
          Complex.exp (Complex.I * ((Real.pi / T + (τ : ℝ) * (2 * Real.pi / T) : ℝ) : ℂ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      dsimp [z]
      rw [← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hgeom, mul_zero] at hmul
    have hre := congrArg Complex.re hmul.symm
    simp only [Complex.re_sum, Complex.zero_re] at hre
    refine Eq.trans ?_ hre
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    have hexp_re : Complex.re (Complex.exp
        (Complex.I * ((Real.pi / T + (τ : ℝ) * (2 * Real.pi / T) : ℝ) : ℂ))) =
        Real.cos (Real.pi / T + (τ : ℝ) * (2 * Real.pi / T)) := by
      rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
    exact hexp_re.symm
  rw [hcos_sum, mul_zero, sub_zero]
  ring

/-- Squared norm identity `‖initClockState T‖^2 = 1` whenever `T ≥ 2`. -/
theorem norm_sq_initClockState {T : ℕ} (hT : 2 ≤ T) : ‖initClockState T‖ ^ 2 = 1 := by
  have hT_pos : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  have hinner : (‖initClockState T‖ ^ 2 : ℂ) = ⟪initClockState T, initClockState T⟫ :=
    (inner_self_eq_norm_sq_to_K (initClockState T)).symm
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at hinner
  change (‖initClockState T‖ ^ 2 : ℂ) =
    ∑ τ : Fin T, (initClockState T) τ * (starRingEnd ℂ) ((initClockState T) τ) at hinner
  have hsum_c : (∑ τ : Fin T, (initClockState T) τ * (starRingEnd ℂ) ((initClockState T) τ)) =
      ((∑ τ : Fin T,
        (Real.sqrt (2 / T) * Real.sin (Real.pi / T * ((τ : ℝ) + 1 / 2))) ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    simp only [initClockState_apply, Complex.conj_ofReal]
    rw [← Complex.ofReal_mul, ← sq]
  rw [hsum_c] at hinner
  have hreal : ‖initClockState T‖ ^ 2 =
      ∑ τ : Fin T, (Real.sqrt (2 / T) * Real.sin (Real.pi / T * ((τ : ℝ) + 1 / 2))) ^ 2 :=
    Complex.ofReal_injective (by simpa using hinner)
  rw [hreal]
  simp_rw [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 / T), ← Finset.mul_sum,
    sum_sin_sq_half_shift hT]
  field_simp [hT_pos.ne']

/-- Unit norm `‖initClockState T‖ = 1` whenever `T ≥ 2`. -/
theorem norm_initClockState {T : ℕ} (hT : 2 ≤ T) : ‖initClockState T‖ = 1 := by
  have hsq : ‖initClockState T‖ ^ 2 = 1 := norm_sq_initClockState hT
  nlinarith [norm_nonneg (initClockState T)]

private lemma initClockState_zero_nonneg {T : ℕ} (hT : 2 ≤ T) :
    ∃ r : ℝ, 0 ≤ r ∧ (initClockState T).ofLp ⟨0, by omega⟩ = (r : ℂ) := by
  refine ⟨Real.sqrt (2 / T) * Real.sin (Real.pi / T * (1 / 2)), ?_, ?_⟩
  · have hT_ge : (2 : ℝ) ≤ T := by exact_mod_cast hT
    have hsin : 0 ≤ Real.sin (Real.pi / T * (1 / 2)) := by
      apply Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      have h1 : Real.pi / T * (1 / 2) = Real.pi / (2 * T) := by ring
      have h2 : Real.pi / (2 * (T : ℝ)) ≤ Real.pi / 4 := by gcongr; linarith
      linarith [Real.pi_pos]
    exact mul_nonneg (Real.sqrt_nonneg _) hsin
  · simp [initClockState]

/-- Unitary clock-preparation operator `U_Φ` on `EuclideanSpace ℂ (Fin T)` mapping
`|0⟩_C ↦ initClockState T`, constructed via `QuantumQuery.unitaryFromZeroReal`. -/
noncomputable def clockPrepUnitary (T : ℕ) (hT : 2 ≤ T) :
    EuclideanSpace ℂ (Fin T) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin T) :=
  QuantumQuery.unitaryFromZeroReal (by omega) (initClockState T) (norm_initClockState hT)
    (initClockState_zero_nonneg hT)

@[simp]
theorem clockPrepUnitary_zero (T : ℕ) (hT : 2 ≤ T) :
    clockPrepUnitary T hT (EuclideanSpace.single ⟨0, by omega⟩ 1) = initClockState T :=
  QuantumQuery.unitaryFromZeroReal_zero _ _ _ _

/-! ### Controlled Hamiltonian Simulation -/

/-- Hamiltonian simulation matrix `exp(i * t * A)` for an `N × N` complex matrix `A` and real
evolution time `t`. -/
noncomputable def hamSimMatrix {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (t : ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  NormedSpace.exp ((Complex.I * (t : ℂ)) • A)

/-- Spectral diagonalization of `hamSimMatrix A t` for a Hermitian matrix `A`. -/
theorem hamSimMatrix_spectral {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (t : ℝ) :
    hamSimMatrix A t =
      (hA.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ) *
        Matrix.diagonal (fun j ↦ Complex.exp (Complex.I * (t : ℂ) * (hA.eigenvalues j : ℂ))) *
        (star (hA.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ)) := by
  have hdiag : (RCLike.ofReal ∘ hA.eigenvalues : Fin N → ℂ) = fun j ↦ (hA.eigenvalues j : ℂ) := by
    ext j; simp
  have hspec : A = (hA.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ) *
      Matrix.diagonal (fun j ↦ (hA.eigenvalues j : ℂ)) *
      (star (hA.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ)) := by
    have hs := hA.spectral_theorem
    simp only [Unitary.conjStarAlgAut_apply] at hs
    rwa [hdiag] at hs
  have hsmul : (Complex.I * (t : ℂ)) • A =
      (hA.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ) *
        Matrix.diagonal (fun j ↦ Complex.I * (t : ℂ) * (hA.eigenvalues j : ℂ)) *
        (star (hA.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ)) := by
    conv_lhs => rw [hspec]
    ext i j
    simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.diagonal_apply, smul_eq_mul,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hamSimMatrix, hsmul]
  have hunit : IsUnit (hA.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ) :=
    ⟨Unitary.toUnits hA.eigenvectorUnitary, rfl⟩
  have hinv : star (hA.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ) =
      (hA.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ)⁻¹ :=
    Matrix.inv_eq_right_inv (Unitary.coe_mul_star_self hA.eigenvectorUnitary) |>.symm
  rw [hinv, Matrix.exp_conj _ _ hunit, Matrix.exp_diagonal, Pi.exp_def, Complex.exp_eq_exp_ℂ]

/-- Action of `hamSimMatrix A t` on each eigenvector `hA.eigenvectorBasis j`. -/
theorem hamSimMatrix_mulVec_eigenvector {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (t : ℝ) (j : Fin N) :
    hamSimMatrix A t *ᵥ ⇑(hA.eigenvectorBasis j) =
      Complex.exp (Complex.I * (t : ℂ) * (hA.eigenvalues j : ℂ)) •
        ⇑(hA.eigenvectorBasis j) := by
  have hsingle :
      (Pi.single j (Complex.exp (Complex.I * (t : ℂ) * (hA.eigenvalues j : ℂ))) : Fin N → ℂ) =
        Complex.exp (Complex.I * (t : ℂ) * (hA.eigenvalues j : ℂ)) • Pi.single j (1 : ℂ) := by
    ext i; simp [Pi.single_apply]
  rw [hamSimMatrix_spectral hA t, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.IsHermitian.star_eigenvectorUnitary_mulVec, Matrix.diagonal_mulVec_single, mul_one,
    hsingle, Matrix.mulVec_smul, Matrix.IsHermitian.eigenvectorUnitary_mulVec]

/-- Unitarity identity `(hamSimMatrix A t)ᴴ * hamSimMatrix A t = 1` for Hermitian `A`. -/
theorem hamSimMatrix_conjTranspose_mul_self {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (t : ℝ) :
    (hamSimMatrix A t)ᴴ * hamSimMatrix A t = 1 := by
  rw [hamSimMatrix_spectral hA t]
  set U : Matrix (Fin N) (Fin N) ℂ := (hA.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ)
  set D : Matrix (Fin N) (Fin N) ℂ :=
    Matrix.diagonal (fun j ↦ Complex.exp (Complex.I * (t : ℂ) * (hA.eigenvalues j : ℂ)))
  have hU1 : U * Uᴴ = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hU2 : Uᴴ * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hD : Dᴴ * D = 1 := by
    ext i j
    simp only [D, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
      Matrix.one_apply, apply_ite star, star_zero, ite_mul, zero_mul, mul_ite, mul_zero]
    rcases eq_or_ne j i with rfl | hij
    · simp only [↓reduceIte, Finset.sum_ite_eq', Finset.mem_univ]
      have harg : Complex.I * (t : ℂ) * (hA.eigenvalues j : ℂ) =
          (((t * hA.eigenvalues j : ℝ) : ℂ) * Complex.I) := by push_cast; ring
      rw [harg, Complex.star_def, ← Complex.exp_conj]
      simp [← Complex.exp_add]
    · simp [hij, Ne.symm hij]
  calc (U * D * Uᴴ)ᴴ * (U * D * Uᴴ)
      = U * (Dᴴ * (Uᴴ * U) * D) * Uᴴ := by
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    _ = U * (Dᴴ * D) * Uᴴ := by rw [hU2, Matrix.mul_one]
    _ = U * Uᴴ := by rw [hD, Matrix.mul_one]
    _ = 1 := hU1

/-- Controlled Hamiltonian simulation linear map `∑_{τ=0}^{T-1} exp(i A (t₀/T) τ) ⊗ |τ⟩⟨τ|`. -/
noncomputable def controlledHamSimLinear {N T : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (t₀ : ℝ) :
    EuclideanSpace ℂ (Fin N × Fin T) →ₗ[ℂ] EuclideanSpace ℂ (Fin N × Fin T) where
  toFun ψ := WithLp.toLp 2 fun p : Fin N × Fin T ↦
    ∑ i' : Fin N, hamSimMatrix A (t₀ / T * (p.2 : ℝ)) p.1 i' * ψ (i', p.2)
  map_add' ψ₁ ψ₂ := by ext ⟨i, τ⟩; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c ψ := by ext ⟨i, τ⟩; simp [Finset.mul_sum, mul_left_comm]

@[simp]
theorem controlledHamSimLinear_apply {N T : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (t₀ : ℝ)
    (ψ : EuclideanSpace ℂ (Fin N × Fin T)) (i : Fin N) (τ : Fin T) :
    controlledHamSimLinear A t₀ ψ (i, τ) =
      ∑ i' : Fin N, hamSimMatrix A (t₀ / T * (τ : ℝ)) i i' * ψ (i', τ) := by rfl

/-- Inner-product preservation for `controlledHamSimLinear` when `A` is Hermitian. -/
theorem inner_controlledHamSimLinear {N T : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (t₀ : ℝ) (ψ₁ ψ₂ : EuclideanSpace ℂ (Fin N × Fin T)) :
    ⟪controlledHamSimLinear A t₀ ψ₁, controlledHamSimLinear A t₀ ψ₂⟫ = ⟪ψ₁, ψ₂⟫ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  let U : Fin N → Fin N → ℂ := hamSimMatrix A (t₀ / T * (τ : ℝ))
  have hU : (hamSimMatrix A (t₀ / T * (τ : ℝ)))ᴴ * hamSimMatrix A (t₀ / T * (τ : ℝ)) = 1 :=
    hamSimMatrix_conjTranspose_mul_self hA _
  have hswap : (∑ i : Fin N, (∑ j' : Fin N, U i j' * ψ₂ (j', τ)) *
      (starRingEnd ℂ) (∑ i' : Fin N, U i i' * ψ₁ (i', τ))) =
      ∑ i' : Fin N, ∑ j' : Fin N,
        ψ₂ (j', τ) * (∑ i : Fin N, (starRingEnd ℂ) (U i i') * U i j') *
          (starRingEnd ℂ) (ψ₁ (i', τ)) := by
    simp_rw [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i' _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j' _ ↦ ?_
    conv_rhs => rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  calc ∑ i : Fin N,
        (controlledHamSimLinear A t₀ ψ₂) (i, τ) *
          (starRingEnd ℂ) ((controlledHamSimLinear A t₀ ψ₁) (i, τ))
      = ∑ i : Fin N, (∑ j' : Fin N, U i j' * ψ₂ (j', τ)) *
          (starRingEnd ℂ) (∑ i' : Fin N, U i i' * ψ₁ (i', τ)) := rfl
    _ = ∑ i' : Fin N, ∑ j' : Fin N,
          ψ₂ (j', τ) * (∑ i : Fin N, (starRingEnd ℂ) (U i i') * U i j') *
            (starRingEnd ℂ) (ψ₁ (i', τ)) := hswap
    _ = ∑ i' : Fin N, ∑ j' : Fin N,
          ψ₂ (j', τ) * (if i' = j' then 1 else 0) * (starRingEnd ℂ) (ψ₁ (i', τ)) := by
        refine Finset.sum_congr rfl fun i' _ ↦ Finset.sum_congr rfl fun j' _ ↦ ?_
        have hij : (∑ i : Fin N, (starRingEnd ℂ) (U i i') * U i j') =
            ((hamSimMatrix A (t₀ / T * (τ : ℝ)))ᴴ * hamSimMatrix A (t₀ / T * (τ : ℝ))) i' j' := by
          simp [U, Matrix.mul_apply, Matrix.conjTranspose_apply]
        rw [hij, hU, Matrix.one_apply]
    _ = ∑ i' : Fin N, ψ₂ (i', τ) * (starRingEnd ℂ) (ψ₁ (i', τ)) := by simp

/-- Unitary controlled Hamiltonian simulation operator on `EuclideanSpace ℂ (Fin N × Fin T)`. -/
noncomputable def controlledHamSim {N T : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (t₀ : ℝ) :
    EuclideanSpace ℂ (Fin N × Fin T) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin N × Fin T) :=
  (controlledHamSimLinear A t₀).isometryOfInner
    (inner_controlledHamSimLinear hA t₀) |>.toLinearIsometryEquiv rfl

@[simp]
theorem controlledHamSim_apply {N T : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (t₀ : ℝ) (ψ : EuclideanSpace ℂ (Fin N × Fin T)) (i : Fin N) (τ : Fin T) :
    controlledHamSim hA t₀ ψ (i, τ) =
      ∑ i' : Fin N, hamSimMatrix A (t₀ / T * (τ : ℝ)) i i' * ψ (i', τ) := by rfl

/-! ### Quantum Fourier Transform on the Clock Register -/

/-- Quantum Fourier Transform unitary `|τ⟩ ↦ (1/√T) ∑_{k=0}^{T-1} exp(-2π i k τ / T) |k⟩` on
`EuclideanSpace ℂ (Fin T)`, obtained from `QuantumQuery.qftUnitary`. -/
noncomputable def qftOp (T : ℕ) (hT : 0 < T) :
    EuclideanSpace ℂ (Fin T) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin T) :=
  (QuantumQuery.qftUnitary hT).symm

@[simp]
theorem qftOp_apply (T : ℕ) (hT : 0 < T) (φ : EuclideanSpace ℂ (Fin T)) (k : Fin T) :
    qftOp T hT φ k = ((1 / Real.sqrt T : ℝ) : ℂ) *
      ∑ τ : Fin T, Complex.exp (-Complex.I * ((2 * Real.pi / T : ℝ) : ℂ) *
        ((k : ℕ) : ℂ) * ((τ : ℕ) : ℂ)) * φ τ := by
  change ((QuantumQuery.qftUnitary hT).symm φ).ofLp k = _
  rw [QuantumQuery.qftUnitary_symm_apply, one_div]
  congr 1
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [← QuantumQuery.qftPhase_neg_left, QuantumQuery.qftPhase_def]
  congr 1
  congr 1
  push_cast
  ring

/-! ### Register Operator Lifts -/

private noncomputable def liftClockLinear {N T : ℕ}
    (U : EuclideanSpace ℂ (Fin T) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin T)) :
    EuclideanSpace ℂ (Fin N × Fin T) →ₗ[ℂ] EuclideanSpace ℂ (Fin N × Fin T) where
  toFun ψ := WithLp.toLp 2 fun p ↦ U (WithLp.toLp 2 fun τ ↦ ψ (p.1, τ)) p.2
  map_add' ψ₁ ψ₂ := by
    ext ⟨i, τ⟩
    have h : (WithLp.toLp 2 fun τ' ↦ (ψ₁ + ψ₂) (i, τ')) =
        (WithLp.toLp 2 fun τ' ↦ ψ₁ (i, τ')) + (WithLp.toLp 2 fun τ' ↦ ψ₂ (i, τ')) := rfl
    change U (WithLp.toLp 2 fun τ' ↦ (ψ₁ + ψ₂) (i, τ')) τ =
      U (WithLp.toLp 2 fun τ' ↦ ψ₁ (i, τ')) τ + U (WithLp.toLp 2 fun τ' ↦ ψ₂ (i, τ')) τ
    rw [h, map_add]; rfl
  map_smul' c ψ := by
    ext ⟨i, τ⟩
    have h : (WithLp.toLp 2 fun τ' ↦ (c • ψ) (i, τ')) =
        c • (WithLp.toLp 2 fun τ' ↦ ψ (i, τ')) := rfl
    change U (WithLp.toLp 2 fun τ' ↦ (c • ψ) (i, τ')) τ =
      c • U (WithLp.toLp 2 fun τ' ↦ ψ (i, τ')) τ
    rw [h, map_smul]; rfl

private lemma inner_liftClockLinear {N T : ℕ}
    (U : EuclideanSpace ℂ (Fin T) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin T))
    (ψ₁ ψ₂ : EuclideanSpace ℂ (Fin N × Fin T)) :
    ⟪liftClockLinear U ψ₁, liftClockLinear U ψ₂⟫ = ⟪ψ₁, ψ₂⟫ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hU := U.inner_map_map (WithLp.toLp 2 fun τ ↦ ψ₁ (i, τ)) (WithLp.toLp 2 fun τ ↦ ψ₂ (i, τ))
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at hU
  exact hU

/-- Lift of a clock-register unitary `U_C` to `I_I ⊗ U_C` on `EuclideanSpace ℂ (Fin N × Fin T)`. -/
noncomputable def liftClockOp {N T : ℕ}
    (U : EuclideanSpace ℂ (Fin T) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin T)) :
    EuclideanSpace ℂ (Fin N × Fin T) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin N × Fin T) :=
  (liftClockLinear U).isometryOfInner (inner_liftClockLinear U) |>.toLinearIsometryEquiv rfl

@[simp]
theorem liftClockOp_prod {N T : ℕ}
    (U : EuclideanSpace ℂ (Fin T) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin T))
    (ψ : EuclideanSpace ℂ (Fin N)) (φ : EuclideanSpace ℂ (Fin T)) :
    liftClockOp (N := N) U (WithLp.toLp 2 fun p : Fin N × Fin T ↦ ψ p.1 * φ p.2) =
      WithLp.toLp 2 fun p : Fin N × Fin T ↦ ψ p.1 * U φ p.2 := by
  ext ⟨i, τ⟩
  have h : (WithLp.toLp 2 fun τ' ↦ ψ i * φ τ') = ψ i • φ := by ext τ'; simp
  change (liftClockLinear U (WithLp.toLp 2 fun p : Fin N × Fin T ↦ ψ p.1 * φ p.2)) (i, τ) = _
  simp [liftClockLinear, h]

private noncomputable def liftICLinear {N T : ℕ}
    (U : EuclideanSpace ℂ (Fin N × Fin T) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin N × Fin T)) :
    HHLState N T →ₗ[ℂ] HHLState N T where
  toFun Ψ := WithLp.toLp 2 fun idx : Fin N × Fin T × FlagQutrit ↦
    U (WithLp.toLp 2 fun p : Fin N × Fin T ↦ Ψ (p.1, p.2, idx.2.2)) (idx.1, idx.2.1)
  map_add' Ψ₁ Ψ₂ := by
    ext ⟨i, k, s⟩
    have h : (WithLp.toLp 2 fun p : Fin N × Fin T ↦ (Ψ₁ + Ψ₂) (p.1, p.2, s)) =
        (WithLp.toLp 2 fun p ↦ Ψ₁ (p.1, p.2, s)) +
          (WithLp.toLp 2 fun p ↦ Ψ₂ (p.1, p.2, s)) := rfl
    change U (WithLp.toLp 2 fun p : Fin N × Fin T ↦ (Ψ₁ + Ψ₂) (p.1, p.2, s)) (i, k) =
      U (WithLp.toLp 2 fun p ↦ Ψ₁ (p.1, p.2, s)) (i, k) +
        U (WithLp.toLp 2 fun p ↦ Ψ₂ (p.1, p.2, s)) (i, k)
    rw [h, map_add]; rfl
  map_smul' c Ψ := by
    ext ⟨i, k, s⟩
    have h : (WithLp.toLp 2 fun p : Fin N × Fin T ↦ (c • Ψ) (p.1, p.2, s)) =
        c • (WithLp.toLp 2 fun p ↦ Ψ (p.1, p.2, s)) := rfl
    change U (WithLp.toLp 2 fun p : Fin N × Fin T ↦ (c • Ψ) (p.1, p.2, s)) (i, k) =
      c • U (WithLp.toLp 2 fun p ↦ Ψ (p.1, p.2, s)) (i, k)
    rw [h, map_smul]; rfl

private lemma inner_liftICLinear {N T : ℕ}
    (U : EuclideanSpace ℂ (Fin N × Fin T) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin N × Fin T))
    (Ψ₁ Ψ₂ : HHLState N T) :
    ⟪liftICLinear U Ψ₁, liftICLinear U Ψ₂⟫ = ⟪Ψ₁, Ψ₂⟫ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  have hsum : ∀ F : Fin N × Fin T × FlagQutrit → ℂ,
      (∑ x : Fin N × Fin T × FlagQutrit, F x) =
        ∑ s : FlagQutrit, ∑ p : Fin N × Fin T, F (p.1, p.2, s) := by
    intro F
    rw [← (Equiv.prodAssoc (Fin N) (Fin T) FlagQutrit).sum_comp, Fintype.sum_prod_type,
      Finset.sum_comm]
    rfl
  rw [hsum, hsum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hU := U.inner_map_map (WithLp.toLp 2 fun p : Fin N × Fin T ↦ Ψ₁ (p.1, p.2, s))
    (WithLp.toLp 2 fun p : Fin N × Fin T ↦ Ψ₂ (p.1, p.2, s))
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at hU
  exact hU

/-- Lift of an input-clock unitary `P` to `P ⊗ I_S` on `HHLState N T`. -/
noncomputable def liftICOp {N T : ℕ}
    (U : EuclideanSpace ℂ (Fin N × Fin T) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin N × Fin T)) :
    HHLState N T ≃ₗᵢ[ℂ] HHLState N T :=
  (liftICLinear U).isometryOfInner (inner_liftICLinear U) |>.toLinearIsometryEquiv rfl

@[simp]
theorem liftICOp_apply {N T : ℕ}
    (U : EuclideanSpace ℂ (Fin N × Fin T) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin N × Fin T))
    (Ψ : HHLState N T) (i : Fin N) (k : Fin T) (s : FlagQutrit) :
    liftICOp U Ψ (i, k, s) =
      U (WithLp.toLp 2 fun p : Fin N × Fin T ↦ Ψ (p.1, p.2, s)) (i, k) := by rfl

@[simp]
theorem liftICOp_symm {N T : ℕ}
    (U : EuclideanSpace ℂ (Fin N × Fin T) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin N × Fin T)) :
    (liftICOp (N := N) U).symm = liftICOp U.symm := by
  ext Ψ : 1
  apply (liftICOp U).injective
  rw [(liftICOp U).apply_symm_apply]
  ext ⟨i, k, s⟩
  simp only [liftICOp_apply]
  have hslice :
      (WithLp.toLp 2 fun p : Fin N × Fin T ↦
        U.symm (WithLp.toLp 2 fun p' : Fin N × Fin T ↦ Ψ (p'.1, p'.2, s)) (p.1, p.2)) =
      U.symm (WithLp.toLp 2 fun p' : Fin N × Fin T ↦ Ψ (p'.1, p'.2, s)) := rfl
  rw [hslice, U.apply_symm_apply]

@[simp]
theorem liftICOp_ketProd {N T : ℕ}
    (U : EuclideanSpace ℂ (Fin N × Fin T) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin N × Fin T))
    (ψ : EuclideanSpace ℂ (Fin N)) (φ : EuclideanSpace ℂ (Fin T))
    (χ : EuclideanSpace ℂ FlagQutrit) :
    liftICOp U (ketProd ψ φ χ) =
      WithLp.toLp 2 fun idx : Fin N × Fin T × FlagQutrit ↦
        U (WithLp.toLp 2 fun p : Fin N × Fin T ↦ ψ p.1 * φ p.2) (idx.1, idx.2.1) * χ idx.2.2 := by
  ext ⟨i, k, s⟩
  have h : (WithLp.toLp 2 fun p : Fin N × Fin T ↦ ketProd ψ φ χ (p.1, p.2, s)) =
      χ s • (WithLp.toLp 2 fun p : Fin N × Fin T ↦ ψ p.1 * φ p.2) := by
    ext ⟨a, b⟩; simp [ketProd_apply]; ring
  rw [liftICOp_apply, h, map_smul, PiLp.smul_apply, smul_eq_mul, mul_comm]

private noncomputable def controlledFlagLinear {N T : ℕ}
    (R : Fin T → (EuclideanSpace ℂ FlagQutrit ≃ₗᵢ[ℂ] EuclideanSpace ℂ FlagQutrit)) :
    HHLState N T →ₗ[ℂ] HHLState N T where
  toFun Ψ := WithLp.toLp 2 fun idx : Fin N × Fin T × FlagQutrit ↦
    R idx.2.1 (WithLp.toLp 2 fun s : FlagQutrit ↦ Ψ (idx.1, idx.2.1, s)) idx.2.2
  map_add' Ψ₁ Ψ₂ := by
    ext ⟨i, k, s⟩
    have h : (WithLp.toLp 2 fun s' ↦ (Ψ₁ + Ψ₂) (i, k, s')) =
        (WithLp.toLp 2 fun s' ↦ Ψ₁ (i, k, s')) + (WithLp.toLp 2 fun s' ↦ Ψ₂ (i, k, s')) := rfl
    change R k (WithLp.toLp 2 fun s' ↦ (Ψ₁ + Ψ₂) (i, k, s')) s =
      R k (WithLp.toLp 2 fun s' ↦ Ψ₁ (i, k, s')) s + R k (WithLp.toLp 2 fun s' ↦ Ψ₂ (i, k, s')) s
    rw [h, map_add]; rfl
  map_smul' c Ψ := by
    ext ⟨i, k, s⟩
    have h : (WithLp.toLp 2 fun s' ↦ (c • Ψ) (i, k, s')) =
        c • (WithLp.toLp 2 fun s' ↦ Ψ (i, k, s')) := rfl
    change R k (WithLp.toLp 2 fun s' ↦ (c • Ψ) (i, k, s')) s =
      c • R k (WithLp.toLp 2 fun s' ↦ Ψ (i, k, s')) s
    rw [h, map_smul]; rfl

private lemma inner_controlledFlagLinear {N T : ℕ}
    (R : Fin T → (EuclideanSpace ℂ FlagQutrit ≃ₗᵢ[ℂ] EuclideanSpace ℂ FlagQutrit))
    (Ψ₁ Ψ₂ : HHLState N T) :
    ⟪controlledFlagLinear R Ψ₁, controlledFlagLinear R Ψ₂⟫ = ⟪Ψ₁, Ψ₂⟫ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  have hR := (R k).inner_map_map (WithLp.toLp 2 fun s ↦ Ψ₁ (i, k, s))
    (WithLp.toLp 2 fun s ↦ Ψ₂ (i, k, s))
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at hR
  exact hR

/-- Clock-controlled flag-register unitary `∑_{k=0}^{T-1} I_I ⊗ |k⟩⟨k|_C ⊗ R_k` on
`HHLState N T`. -/
noncomputable def controlledFlagOp {N T : ℕ}
    (R : Fin T → (EuclideanSpace ℂ FlagQutrit ≃ₗᵢ[ℂ] EuclideanSpace ℂ FlagQutrit)) :
    HHLState N T ≃ₗᵢ[ℂ] HHLState N T :=
  (controlledFlagLinear R).isometryOfInner (inner_controlledFlagLinear R)
    |>.toLinearIsometryEquiv rfl

@[simp]
theorem controlledFlagOp_ketProd_single {N T : ℕ}
    (R : Fin T → (EuclideanSpace ℂ FlagQutrit ≃ₗᵢ[ℂ] EuclideanSpace ℂ FlagQutrit))
    (ψ : EuclideanSpace ℂ (Fin N)) (k : Fin T) (χ : EuclideanSpace ℂ FlagQutrit) :
    controlledFlagOp R (ketProd ψ (EuclideanSpace.single k 1) χ) =
      ketProd ψ (EuclideanSpace.single k 1) (R k χ) := by
  ext ⟨i, k', s⟩
  have hslice : (WithLp.toLp 2 fun s' : FlagQutrit ↦
      ketProd ψ (EuclideanSpace.single k 1) χ (i, k', s')) =
      (ψ i * EuclideanSpace.single k (1 : ℂ) k') • χ := by
    ext s'
    change ψ i * EuclideanSpace.single k (1 : ℂ) k' * χ s' =
      (ψ i * EuclideanSpace.single k (1 : ℂ) k') * χ s'
    ring
  change R k' (WithLp.toLp 2 fun s' ↦ ketProd ψ (EuclideanSpace.single k 1) χ (i, k', s')) s = _
  rw [hslice, map_smul, PiLp.smul_apply, smul_eq_mul, ketProd_apply]
  rcases eq_or_ne k' k with rfl | hk
  · rfl
  · simp [hk]

end Papers.arxiv_2401_17182
