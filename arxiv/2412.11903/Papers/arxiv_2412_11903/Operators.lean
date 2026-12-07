module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valentin Vankov Iliev, "On the Protection
   Against Noise for Measurement-Based Quantum Computation", arXiv:2412.11903 (v2),
   https://arxiv.org/abs/2412.11903. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_11903.Basic

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Bloch-Sphere Gates and Single-Qubit Eigenframes

This module formalizes the single-qubit operator and eigenframe constructions in Sections 1.1 and 2
(`\label{1.1}`, `\label{5}`) of Valentin Vankov Iliev, *On the Protection Against Noise for
Measurement-Based Quantum Computation* (`arXiv:2412.11903v2`):

1. The $3$-dimensional real Euclidean space $\mathcal{E}$ of traceless self-adjoint operators on
   $\mathcal{H}$, its identification with $\mathbb{R}^3$ via `TauCeti.pauli`, its unit sphere
   characterizing self-adjoint involutions with spectrum $\{1, -1\}$, and ray directions
   $\mathbb{R}_+(A)$.
2. The Bloch-sphere parametrization $A_{\mu,\eta}$ (`blochGate`), its Pauli coordinates
   $(\sin\mu\cos\eta, \sin\mu\sin\eta, \cos\mu)$, self-adjointness, involutivity
   $A_{\mu,\eta}^2 = 1$, and surjectivity onto the unit sphere of $\mathcal{E}$ for
   $(\mu, \eta) \in [0, \pi] \times [0, 2\pi)$.
3. The normalized single-qubit eigenvectors $u_{\mu,\eta}^{(k)}$ (`blochEigenket`), their
   mutual orthonormality, expansion `repr_blochEigenket`, and the $\lambda_k$-eigenspaces
   $H_{\mu,\eta}^{(k)} = \mathbb{C} u_{\mu,\eta}^{(k)}$ (`blochEigenspace`).

## Main declarations

- `Papers.arxiv_2412_11903.IsTracelessHermitian`,
  `Papers.arxiv_2412_11903.tracelessHermitianFromVec`,
  `Papers.arxiv_2412_11903.IsUnitSphereTracelessHermitian`,
  `Papers.arxiv_2412_11903.rayDirection`:
  the space $\mathcal{E}$ of traceless Hermitian single-qubit operators, its unit sphere, and rays.
- `Papers.arxiv_2412_11903.blochGate`,
  `Papers.arxiv_2412_11903.blochGate_eq_tracelessHermitianFromVec`,
  `Papers.arxiv_2412_11903.exists_blochGate_eq_of_isUnitSphereTracelessHermitian`:
  polar-coordinate gate $A_{\mu,\eta}$ and isomorphism with the unit sphere of $\mathcal{E}$.
- `Papers.arxiv_2412_11903.blochEigenket`,
  `Papers.arxiv_2412_11903.applySingleMat_blochGate_blochEigenket`,
  `Papers.arxiv_2412_11903.inner_blochEigenket`,
  `Papers.arxiv_2412_11903.repr_blochEigenket`,
  `Papers.arxiv_2412_11903.blochEigenspace`:
  orthonormal single-qubit eigenframe $u_{\mu,\eta}^{(k)}$ and eigenspaces $H_{\mu,\eta}^{(k)}$.

## Source correspondence

- `main.tex` (`arXiv:2412.11903v2`, `\label{1.1}`, `\label{5}`):
  - $\mathcal{E}$ and $\mathbb{R}_+(A)$: `IsTracelessHermitian`, `tracelessHermitianFromVec`,
    `IsUnitSphereTracelessHermitian`, `rayDirection`
  - $A_{\mu,\eta}$ and polar isomorphism: `blochGate`, `blochGate_eq_tracelessHermitianFromVec`,
    `exists_blochGate_eq_of_isUnitSphereTracelessHermitian`
  - $u_{\mu,\eta}^{(k)}$ and $H_{\mu,\eta}^{(k)}$: `blochEigenket`,
    `applySingleMat_blochGate_blochEigenket`, `inner_blochEigenket`, `repr_blochEigenket`,
    `blochEigenspace`, `mem_blochEigenspace_iff_eigenvector`
-/

@[expose] public section

open Complex Matrix
open scoped InnerProductSpace Kronecker

namespace Papers.arxiv_2412_11903

private lemma zmod_two_cases (k : ZMod 2) : k = 0 ∨ k = 1 := by
  fin_cases k
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma sum_zmod_two {M : Type*} [AddCommMonoid M] (f : ZMod 2 → M) :
    ∑ k : ZMod 2, f k = f 0 + f 1 := by
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [huniv, Finset.sum_pair (by decide)]

private lemma trace_reindexZModTwo (M : Matrix (Fin 2) (Fin 2) ℂ) :
    (reindexZModTwo M).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag, reindexZModTwo_def]
  exact Finset.sum_equiv zmodTwoEquivFinTwo (fun _ ↦ by simp) (fun _ _ ↦ rfl)

/-! ### Traceless Hermitian space $\mathcal{E}$, unit sphere, and ray directions -/

/-- Predicate asserting that a $2 \times 2$ complex matrix belongs to the real Euclidean space
$\mathcal{E}$ of self-adjoint traceless operators on $\mathcal{H}$. -/
def IsTracelessHermitian (A : Matrix (ZMod 2) (ZMod 2) ℂ) : Prop :=
  A.IsHermitian ∧ A.trace = 0

/-- Unfolding characterization of `IsTracelessHermitian`. -/
@[simp, grind =]
lemma isTracelessHermitian_iff (A : Matrix (ZMod 2) (ZMod 2) ℂ) :
    IsTracelessHermitian A ↔ A.IsHermitian ∧ A.trace = 0 :=
  Iff.rfl

/-- Real-linear Pauli parametrization sending $(x, y, z) \in \mathbb{R}^3$ to
$x\sigma_1 + y\sigma_2 + z\sigma_3 \in \mathcal{E}$. -/
def tracelessHermitianFromVec (x : Fin 3 → ℝ) : Matrix (ZMod 2) (ZMod 2) ℂ :=
  reindexZModTwo (TauCeti.pauli x)

/-- Every matrix `tracelessHermitianFromVec x` belongs to $\mathcal{E}$. -/
theorem isTracelessHermitian_tracelessHermitianFromVec (x : Fin 3 → ℝ) :
    IsTracelessHermitian (tracelessHermitianFromVec x) := by
  refine ⟨?_, ?_⟩
  · ext i j
    simpa [tracelessHermitianFromVec, reindexZModTwo_def] using
      congrFun₂ (TauCeti.isHermitian_pauli x) (zmodTwoEquivFinTwo i) (zmodTwoEquivFinTwo j)
  · rw [tracelessHermitianFromVec, trace_reindexZModTwo, TauCeti.trace_pauli]

/-- Characterization of $\mathcal{E}$ as the range of `tracelessHermitianFromVec`. -/
theorem exists_tracelessHermitianFromVec_iff {A : Matrix (ZMod 2) (ZMod 2) ℂ} :
    (∃ x : Fin 3 → ℝ, tracelessHermitianFromVec x = A) ↔ IsTracelessHermitian A := by
  constructor
  · rintro ⟨x, rfl⟩
    exact isTracelessHermitian_tracelessHermitianFromVec x
  · rintro ⟨hH, htr⟩
    have hH' : (reindexZModTwo.symm A).IsHermitian := by
      ext i j
      simpa [reindexZModTwo_symm_apply] using
        congrFun₂ hH (zmodTwoEquivFinTwo.symm i) (zmodTwoEquivFinTwo.symm j)
    have htr' : (reindexZModTwo.symm A).trace = 0 := by
      have hsymm : reindexZModTwo (reindexZModTwo.symm A) = A :=
        AlgEquiv.apply_symm_apply reindexZModTwo A
      rw [← hsymm, trace_reindexZModTwo] at htr
      exact htr
    obtain ⟨x, hx⟩ := TauCeti.exists_pauli_eq_iff.mpr ⟨hH', htr'⟩
    refine ⟨x, ?_⟩
    simpa [tracelessHermitianFromVec] using congrArg reindexZModTwo hx

/-- Predicate characterizing self-adjoint operators on $\mathcal{H}$ with spectrum $\{1, -1\}$,
equivalently elements of the unit sphere of $\mathcal{E}$ ($A^* = A$, $\mathrm{tr}(A) = 0$,
$A^2 = I$). -/
def IsUnitSphereTracelessHermitian (A : Matrix (ZMod 2) (ZMod 2) ℂ) : Prop :=
  IsTracelessHermitian A ∧ A * A = 1

/-- Characterization of the unit sphere of $\mathcal{E}$ as Pauli operators with Euclidean norm
$1$, i.e. $x^2 + y^2 + z^2 = 1$. -/
theorem isUnitSphereTracelessHermitian_iff_exists_unit_vec {A : Matrix (ZMod 2) (ZMod 2) ℂ} :
    IsUnitSphereTracelessHermitian A ↔
      ∃ x : Fin 3 → ℝ, x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 ∧ tracelessHermitianFromVec x = A := by
  constructor
  · rintro ⟨hE, hsq⟩
    obtain ⟨x, rfl⟩ := exists_tracelessHermitianFromVec_iff.mpr hE
    refine ⟨x, ?_, rfl⟩
    have hmul :
        (TauCeti.pauli x * TauCeti.pauli x) 0 0 = (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 := by
      have h0 := congrArg reindexZModTwo.symm hsq
      simp only [tracelessHermitianFromVec, map_mul, map_one, AlgEquiv.symm_apply_apply] at h0
      exact congrFun₂ h0 0 0
    rw [TauCeti.pauli_mul_self] at hmul
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, dotProduct,
      Fin.sum_univ_three] at hmul
    have hreal : x 0 * x 0 + x 1 * x 1 + x 2 * x 2 = 1 := by exact_mod_cast hmul
    linarith [sq (x 0), sq (x 1), sq (x 2)]
  · rintro ⟨x, hnorm, rfl⟩
    refine ⟨isTracelessHermitian_tracelessHermitianFromVec x, ?_⟩
    have hmul : TauCeti.pauli x * TauCeti.pauli x = 1 := by
      rw [TauCeti.pauli_mul_self]
      have hdot : x ⬝ᵥ x = 1 := by
        simp only [dotProduct, Fin.sum_univ_three]
        linarith [sq (x 0), sq (x 1), sq (x 2)]
      rw [hdot]
      simp
    simpa [tracelessHermitianFromVec] using congrArg reindexZModTwo hmul

/-- Ray direction $\mathbb{R}_+(x) = \{c x \mid c \in \mathbb{R}, c \ge 0\}$ of a coordinate vector
$x \in \mathbb{R}^3$ representing an operator in $\mathcal{E}$. -/
def rayDirection (x : Fin 3 → ℝ) : Set (Fin 3 → ℝ) :=
  {y | ∃ c : ℝ, 0 ≤ c ∧ y = c • x}

/-- Membership characterization for `rayDirection`. -/
@[simp, grind =]
lemma mem_rayDirection_iff (x y : Fin 3 → ℝ) :
    y ∈ rayDirection x ↔ ∃ c : ℝ, 0 ≤ c ∧ y = c • x :=
  Iff.rfl

/-! ### Bloch-sphere single-qubit gates $A_{\mu,\eta}$ -/

/-- The self-adjoint single-qubit gate with spectrum $\{1, -1\}$ parametrized by polar angle $\mu$
and azimuthal angle $\eta$:
$A_{\mu,\eta} = \begin{pmatrix} \cos\mu & e^{-i\eta}\sin\mu \\
e^{i\eta}\sin\mu & -\cos\mu \end{pmatrix}$. -/
noncomputable def blochGate (μ η : ℝ) : Matrix (ZMod 2) (ZMod 2) ℂ :=
  Matrix.of fun
    | 0, 0 => (Real.cos μ : ℂ)
    | 0, 1 => Complex.exp (-Complex.I * (η : ℂ)) * (Real.sin μ : ℂ)
    | 1, 0 => Complex.exp (Complex.I * (η : ℂ)) * (Real.sin μ : ℂ)
    | 1, 1 => -(Real.cos μ : ℂ)

/-- Entry $(0, 0)$ of `blochGate μ η`. -/
@[simp, grind =]
lemma blochGate_apply_zero_zero (μ η : ℝ) :
    blochGate μ η 0 0 = (Real.cos μ : ℂ) :=
  rfl

/-- Entry $(0, 1)$ of `blochGate μ η`. -/
@[simp, grind =]
lemma blochGate_apply_zero_one (μ η : ℝ) :
    blochGate μ η 0 1 = Complex.exp (-Complex.I * (η : ℂ)) * (Real.sin μ : ℂ) :=
  rfl

/-- Entry $(1, 0)$ of `blochGate μ η`. -/
@[simp, grind =]
lemma blochGate_apply_one_zero (μ η : ℝ) :
    blochGate μ η 1 0 = Complex.exp (Complex.I * (η : ℂ)) * (Real.sin μ : ℂ) :=
  rfl

/-- Entry $(1, 1)$ of `blochGate μ η`. -/
@[simp, grind =]
lemma blochGate_apply_one_one (μ η : ℝ) :
    blochGate μ η 1 1 = -(Real.cos μ : ℂ) :=
  rfl

private lemma exp_neg_I_mul_ofReal (η : ℝ) :
    Complex.exp (-Complex.I * (η : ℂ)) = (Real.cos η : ℂ) - (Real.sin η : ℂ) * Complex.I := by
  have h : -Complex.I * (η : ℂ) = ((-η : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.exp_mul_I]
  simp [sub_eq_add_neg]

private lemma exp_I_mul_ofReal (η : ℝ) :
    Complex.exp (Complex.I * (η : ℂ)) = (Real.cos η : ℂ) + (Real.sin η : ℂ) * Complex.I := by
  rw [mul_comm, Complex.exp_mul_I]
  simp

/-- Identification of $A_{\mu,\eta}$ with the Pauli-basis operator having coordinates
$(\sin\mu\cos\eta, \sin\mu\sin\eta, \cos\mu) \in \mathcal{E}$. -/
theorem blochGate_eq_tracelessHermitianFromVec (μ η : ℝ) :
    blochGate μ η =
      tracelessHermitianFromVec
        ![Real.sin μ * Real.cos η, Real.sin μ * Real.sin η, Real.cos μ] := by
  ext k l
  rcases zmod_two_cases k with rfl | rfl <;> rcases zmod_two_cases l with rfl | rfl
  · simp [tracelessHermitianFromVec, TauCeti.pauli_apply]
  · simp only [blochGate_apply_zero_one, tracelessHermitianFromVec, reindexZModTwo_def,
      TauCeti.pauli_apply, exp_neg_I_mul_ofReal]
    simp only [Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_symm, zmodTwoEquivFinTwo_zero, zmodTwoEquivFinTwo_one, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_mul]
    ring
  · simp only [blochGate_apply_one_zero, tracelessHermitianFromVec, reindexZModTwo_def,
      TauCeti.pauli_apply, exp_I_mul_ofReal]
    simp only [Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_symm, zmodTwoEquivFinTwo_zero, zmodTwoEquivFinTwo_one, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_mul]
    ring
  · simp [tracelessHermitianFromVec, TauCeti.pauli_apply]

/-- Every Bloch gate $A_{\mu,\eta}$ lies on the unit sphere of $\mathcal{E}$. -/
theorem isUnitSphereTracelessHermitian_blochGate (μ η : ℝ) :
    IsUnitSphereTracelessHermitian (blochGate μ η) := by
  rw [blochGate_eq_tracelessHermitianFromVec, isUnitSphereTracelessHermitian_iff_exists_unit_vec]
  refine ⟨![Real.sin μ * Real.cos η, Real.sin μ * Real.sin η, Real.cos μ], ?_, rfl⟩
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  calc
    (Real.sin μ * Real.cos η) ^ 2 + (Real.sin μ * Real.sin η) ^ 2 + Real.cos μ ^ 2
      = Real.sin μ ^ 2 * (Real.cos η ^ 2 + Real.sin η ^ 2) + Real.cos μ ^ 2 := by ring
    _ = Real.sin μ ^ 2 + Real.cos μ ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
    _ = 1 := Real.sin_sq_add_cos_sq μ

/-- `blochGate μ η` is self-adjoint (`Matrix.IsHermitian`). -/
theorem isHermitian_blochGate (μ η : ℝ) : (blochGate μ η).IsHermitian :=
  (isUnitSphereTracelessHermitian_blochGate μ η).1.1

/-- `blochGate μ η` has trace $0$. -/
@[simp]
theorem trace_blochGate (μ η : ℝ) : (blochGate μ η).trace = 0 :=
  (isUnitSphereTracelessHermitian_blochGate μ η).1.2

/-- `blochGate μ η` is involutive: $A_{\mu,\eta}^2 = 1$. -/
@[simp]
theorem blochGate_mul_self (μ η : ℝ) : blochGate μ η * blochGate μ η = 1 :=
  (isUnitSphereTracelessHermitian_blochGate μ η).2

/-- Surjectivity of the polar parametrization: every self-adjoint operator $A$ on $\mathcal{H}$
with spectrum $\{1, -1\}$ (unit sphere of $\mathcal{E}$) has the form $A = A_{\mu,\eta}$ for some
polar angle $\mu \in [0, \pi]$ and azimuthal angle $\eta \in [0, 2\pi)$. -/
theorem exists_blochGate_eq_of_isUnitSphereTracelessHermitian
    {A : Matrix (ZMod 2) (ZMod 2) ℂ} (hA : IsUnitSphereTracelessHermitian A) :
    ∃ μ ∈ Set.Icc (0 : ℝ) Real.pi, ∃ η ∈ Set.Ico (0 : ℝ) (2 * Real.pi),
      blochGate μ η = A := by
  obtain ⟨x, hnorm, rfl⟩ := isUnitSphereTracelessHermitian_iff_exists_unit_vec.mp hA
  have hx2_sq : x 2 ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  have hx2_le : x 2 ≤ 1 := by nlinarith
  have hx2_ge : -1 ≤ x 2 := by nlinarith
  let μ : ℝ := Real.arccos (x 2)
  have hμ_mem : μ ∈ Set.Icc (0 : ℝ) Real.pi := ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  have hcos_μ : Real.cos μ = x 2 := Real.cos_arccos hx2_ge hx2_le
  have hsin_μ_nonneg : 0 ≤ Real.sin μ := Real.sin_nonneg_of_mem_Icc hμ_mem
  have hsin_μ_sq : Real.sin μ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    linear_combination Real.sin_sq_add_cos_sq μ - hnorm - (Real.cos μ + x 2) * hcos_μ
  by_cases hsin0 : Real.sin μ = 0
  · have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    refine ⟨μ, hμ_mem, 0, ⟨le_rfl, by positivity⟩, ?_⟩
    rw [blochGate_eq_tracelessHermitianFromVec]
    congr 1
    ext i
    fin_cases i <;> simp [hsin0, hx0, hx1, hcos_μ]
  · let z : ℂ := ⟨x 0, x 1⟩
    have hnorm_z_sq : ‖z‖ ^ 2 = Real.sin μ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      dsimp [z]
      linarith
    have hnorm_z : ‖z‖ = Real.sin μ := by
      nlinarith [norm_nonneg z]
    let θ : ℝ := Complex.arg z
    let η : ℝ := if 0 ≤ θ then θ else θ + 2 * Real.pi
    have hη_mem : η ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := by
      dsimp [η]
      split_ifs with hθ
      · exact ⟨hθ, lt_of_le_of_lt (Complex.arg_le_pi z) (by linarith [Real.pi_pos])⟩
      · push Not at hθ
        exact ⟨by linarith [Complex.neg_pi_lt_arg z], by linarith⟩
    have hcos_η : Real.cos η = Real.cos θ := by
      dsimp [η]
      split_ifs with hθ
      · rfl
      · exact Real.cos_add_two_pi θ
    have hsin_η : Real.sin η = Real.sin θ := by
      dsimp [η]
      split_ifs with hθ
      · rfl
      · exact Real.sin_add_two_pi θ
    have hx0_eq : Real.sin μ * Real.cos η = x 0 := by
      rw [hcos_η, ← hnorm_z]
      exact Complex.norm_mul_cos_arg z
    have hx1_eq : Real.sin μ * Real.sin η = x 1 := by
      rw [hsin_η, ← hnorm_z]
      exact Complex.norm_mul_sin_arg z
    refine ⟨μ, hμ_mem, η, hη_mem, ?_⟩
    rw [blochGate_eq_tracelessHermitianFromVec]
    congr 1
    ext i
    fin_cases i <;> simp [hx0_eq, hx1_eq, hcos_μ]

/-! ### Normalized single-qubit eigenstates $u_{\mu,\eta}^{(k)}$ and eigenspaces
$H_{\mu,\eta}^{(k)}$ -/

/-- Normalized $\lambda_k$-eigenvector of $A_{\mu,\eta}$ for $k \in \mathbb{Z}_2$:
$u_{\mu,\eta}^{(k)} = (-1)^k e^{-i\eta} \mathrm{tr}_k\frac{\mu}{2} |0\rangle +
\mathrm{tr}_{k+1}\frac{\mu}{2} |1\rangle$. -/
noncomputable def blochEigenket (μ η : ℝ) (k : ZMod 2) : SingleQubit :=
  ((spinEigenvalue k : ℂ) * Complex.exp (-Complex.I * (η : ℂ)) * (trigIdx k (μ / 2) : ℂ)) •
    ket0 + ((trigIdx (k + 1) (μ / 2) : ℂ)) • ket1

/-- Definitional unfolding of `blochEigenket`. -/
lemma blochEigenket_def (μ η : ℝ) (k : ZMod 2) :
    blochEigenket μ η k =
      ((spinEigenvalue k : ℂ) * Complex.exp (-Complex.I * (η : ℂ)) * (trigIdx k (μ / 2) : ℂ)) •
        ket0 + ((trigIdx (k + 1) (μ / 2) : ℂ)) • ket1 :=
  rfl

/-- $0$-th computational amplitude of $u_{\mu,\eta}^{(k)}$. -/
@[simp, grind =]
lemma blochEigenket_apply_zero (μ η : ℝ) (k : ZMod 2) :
    (blochEigenket μ η k).ofLp 0 =
      (spinEigenvalue k : ℂ) * Complex.exp (-Complex.I * (η : ℂ)) * (trigIdx k (μ / 2) : ℂ) := by
  simp [blochEigenket, ket0_def, ket1_def]

/-- $1$-st computational amplitude of $u_{\mu,\eta}^{(k)}$. -/
@[simp, grind =]
lemma blochEigenket_apply_one (μ η : ℝ) (k : ZMod 2) :
    (blochEigenket μ η k).ofLp 1 = (trigIdx (k + 1) (μ / 2) : ℂ) := by
  simp [blochEigenket, ket0_def, ket1_def]

/-- Eigenvalue equation $A_{\mu,\eta} u_{\mu,\eta}^{(k)} = \lambda_k u_{\mu,\eta}^{(k)}$. -/
theorem applySingleMat_blochGate_blochEigenket (μ η : ℝ) (k : ZMod 2) :
    applySingleMat (blochGate μ η) (blochEigenket μ η k) =
      (spinEigenvalue k : ℂ) • blochEigenket μ η k := by
  have hcos_half :
      (Real.cos μ : ℂ) * (Real.cos (μ / 2) : ℂ) + (Real.sin μ : ℂ) * (Real.sin (μ / 2) : ℂ) =
        (Real.cos (μ / 2) : ℂ) := by
    have h : Real.cos μ * Real.cos (μ / 2) + Real.sin μ * Real.sin (μ / 2) = Real.cos (μ / 2) := by
      rw [← Real.cos_sub]
      congr 1
      ring
    exact_mod_cast h
  have hsin_half :
      (Real.sin μ : ℂ) * (Real.cos (μ / 2) : ℂ) - (Real.cos μ : ℂ) * (Real.sin (μ / 2) : ℂ) =
        (Real.sin (μ / 2) : ℂ) := by
    have h : Real.sin μ * Real.cos (μ / 2) - Real.cos μ * Real.sin (μ / 2) = Real.sin (μ / 2) := by
      rw [← Real.sin_sub]
      congr 1
      ring
    exact_mod_cast h
  have hpyth_eta : (Real.cos η : ℂ) ^ 2 + (Real.sin η : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq η
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  ext j
  rcases zmod_two_cases k with rfl | rfl <;> rcases zmod_two_cases j with rfl | rfl
  · simp only [applySingleMat_apply, sum_zmod_two, blochGate_apply_zero_zero,
      blochEigenket_apply_zero, spinEigenvalue_zero, Complex.ofReal_one, one_mul, trigIdx_zero,
      blochGate_apply_zero_one, blochEigenket_apply_one, trigIdx_zero_add_one, PiLp.smul_apply,
      smul_eq_mul, exp_neg_I_mul_ofReal]
    linear_combination ((Real.cos η : ℂ) - (Real.sin η : ℂ) * Complex.I) * hcos_half
  · simp only [applySingleMat_apply, sum_zmod_two, blochGate_apply_one_zero,
      blochEigenket_apply_zero, spinEigenvalue_zero, Complex.ofReal_one, one_mul, trigIdx_zero,
      blochGate_apply_one_one, blochEigenket_apply_one, trigIdx_zero_add_one, PiLp.smul_apply,
      smul_eq_mul, exp_I_mul_ofReal, exp_neg_I_mul_ofReal]
    linear_combination
      hsin_half + (Real.sin μ : ℂ) * (Real.cos (μ / 2) : ℂ) *
        (hpyth_eta - (Real.sin η : ℂ) ^ 2 * hI2)
  · simp only [applySingleMat_apply, sum_zmod_two, blochGate_apply_zero_zero,
      blochEigenket_apply_zero, spinEigenvalue_one, Complex.ofReal_neg, Complex.ofReal_one,
      trigIdx_one, blochGate_apply_zero_one, blochEigenket_apply_one,
      trigIdx_one_add_one, PiLp.smul_apply, smul_eq_mul, exp_neg_I_mul_ofReal]
    linear_combination ((Real.cos η : ℂ) - (Real.sin η : ℂ) * Complex.I) * hsin_half
  · simp only [applySingleMat_apply, sum_zmod_two, blochGate_apply_one_zero,
      blochEigenket_apply_zero, spinEigenvalue_one, Complex.ofReal_neg, Complex.ofReal_one,
      trigIdx_one, blochGate_apply_one_one, blochEigenket_apply_one,
      trigIdx_one_add_one, PiLp.smul_apply, smul_eq_mul, exp_I_mul_ofReal, exp_neg_I_mul_ofReal]
    linear_combination
      -hcos_half - (Real.sin μ : ℂ) * (Real.sin (μ / 2) : ℂ) *
        (hpyth_eta - (Real.sin η : ℂ) ^ 2 * hI2)

/-- The eigenstates $\{u_{\mu,\eta}^{(0)}, u_{\mu,\eta}^{(1)}\}$ form an orthonormal frame of
$\mathcal{H}$. -/
@[simp]
theorem inner_blochEigenket (μ η : ℝ) (k j : ZMod 2) :
    ⟪blochEigenket μ η k, blochEigenket μ η j⟫_ℂ = kroneckerDelta k j := by
  have hpyth : (Real.cos (μ / 2) : ℂ) ^ 2 + (Real.sin (μ / 2) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (μ / 2)
  have hpyth_eta : (Real.cos η : ℂ) ^ 2 + (Real.sin η : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq η
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  simp only [PiLp.inner_apply, sum_zmod_two, RCLike.inner_apply, starRingEnd_apply]
  rcases zmod_two_cases k with rfl | rfl <;> rcases zmod_two_cases j with rfl | rfl
  · simp only [blochEigenket_apply_zero, blochEigenket_apply_one, spinEigenvalue_zero,
      Complex.ofReal_one, one_mul, trigIdx_zero, trigIdx_zero_add_one, star_mul',
      Complex.star_def, Complex.conj_ofReal, kroneckerDelta_self, exp_neg_I_mul_ofReal,
      map_sub, map_mul, Complex.conj_I]
    linear_combination
      hpyth + (Real.cos (μ / 2) : ℂ) ^ 2 * (hpyth_eta - (Real.sin η : ℂ) ^ 2 * hI2)
  · simp only [blochEigenket_apply_zero, blochEigenket_apply_one, spinEigenvalue_zero,
      spinEigenvalue_one, Complex.ofReal_one, Complex.ofReal_neg,
      trigIdx_zero, trigIdx_one, trigIdx_zero_add_one, trigIdx_one_add_one, star_mul',
      Complex.star_def, Complex.conj_ofReal, kroneckerDelta_zero_one, exp_neg_I_mul_ofReal,
      map_sub, map_mul, map_one, Complex.conj_I]
    linear_combination
      -(Real.cos (μ / 2) : ℂ) * (Real.sin (μ / 2) : ℂ) *
        (hpyth_eta - (Real.sin η : ℂ) ^ 2 * hI2)
  · simp only [blochEigenket_apply_zero, blochEigenket_apply_one, spinEigenvalue_zero,
      spinEigenvalue_one, Complex.ofReal_one, Complex.ofReal_neg,
      trigIdx_zero, trigIdx_one, trigIdx_zero_add_one, trigIdx_one_add_one, star_mul',
      star_neg, Complex.star_def, Complex.conj_ofReal, kroneckerDelta_one_zero,
      exp_neg_I_mul_ofReal, map_sub, map_mul, map_one, Complex.conj_I]
    linear_combination
      -(Real.cos (μ / 2) : ℂ) * (Real.sin (μ / 2) : ℂ) *
        (hpyth_eta - (Real.sin η : ℂ) ^ 2 * hI2)
  · simp only [blochEigenket_apply_zero, blochEigenket_apply_one, spinEigenvalue_one,
      Complex.ofReal_neg, Complex.ofReal_one, trigIdx_one, trigIdx_one_add_one,
      star_mul', star_neg, Complex.star_def, Complex.conj_ofReal, kroneckerDelta_self,
      exp_neg_I_mul_ofReal, map_sub, map_mul, map_one, Complex.conj_I]
    linear_combination
      hpyth + (Real.sin (μ / 2) : ℂ) ^ 2 * (hpyth_eta - (Real.sin η : ℂ) ^ 2 * hI2)

/-- Each eigenstate $u_{\mu,\eta}^{(k)}$ is normalized ($\|u_{\mu,\eta}^{(k)}\| = 1$). -/
theorem isNormalizedState_blochEigenket (μ η : ℝ) (k : ZMod 2) :
    QuantumInformation.IsNormalizedState (blochEigenket μ η k) := by
  rw [QuantumInformation.isNormalizedState_iff]
  have hsq : ((‖blochEigenket μ η k‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), inner_blochEigenket]
    simp
  have hsq' : ‖blochEigenket μ η k‖ ^ 2 = 1 := by exact_mod_cast hsq
  nlinarith [norm_nonneg (blochEigenket μ η k)]

/-- Expansion of any single-qubit vector $v \in \mathcal{H}$ in the orthonormal eigenframe
$\{u_{\mu,\eta}^{(0)}, u_{\mu,\eta}^{(1)}\}$. -/
theorem repr_blochEigenket (μ η : ℝ) (v : SingleQubit) :
    ∑ k : ZMod 2, ⟪blochEigenket μ η k, v⟫_ℂ • blochEigenket μ η k = v := by
  have hpyth : (Real.cos (μ / 2) : ℂ) ^ 2 + (Real.sin (μ / 2) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (μ / 2)
  have hpyth_eta : (Real.cos η : ℂ) ^ 2 + (Real.sin η : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq η
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  ext j
  simp only [sum_zmod_two, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply,
    RCLike.inner_apply, starRingEnd_apply]
  rcases zmod_two_cases j with rfl | rfl
  · simp only [blochEigenket_apply_zero, blochEigenket_apply_one, spinEigenvalue_zero,
      spinEigenvalue_one, Complex.ofReal_one, Complex.ofReal_neg,
      trigIdx_zero, trigIdx_one, trigIdx_zero_add_one, trigIdx_one_add_one, star_mul',
      star_neg, Complex.star_def, Complex.conj_ofReal, exp_neg_I_mul_ofReal,
      map_sub, map_mul, map_one, Complex.conj_I]
    linear_combination
      v.ofLp 0 * hpyth +
        v.ofLp 0 * ((Real.cos (μ / 2) : ℂ) ^ 2 + (Real.sin (μ / 2) : ℂ) ^ 2) *
          (hpyth_eta - (Real.sin η : ℂ) ^ 2 * hI2)
  · simp only [blochEigenket_apply_zero, blochEigenket_apply_one, spinEigenvalue_zero,
      spinEigenvalue_one, Complex.ofReal_one, Complex.ofReal_neg,
      trigIdx_zero, trigIdx_one, trigIdx_zero_add_one, trigIdx_one_add_one, star_mul',
      star_neg, Complex.star_def, Complex.conj_ofReal, exp_neg_I_mul_ofReal,
      map_sub, map_mul, Complex.conj_I]
    linear_combination v.ofLp 1 * hpyth

/-- The $\lambda_k$-eigenspace $H_{\mu,\eta}^{(k)} = \mathbb{C} u_{\mu,\eta}^{(k)}$ of
$A_{\mu,\eta}$. -/
noncomputable def blochEigenspace (μ η : ℝ) (k : ZMod 2) : Submodule ℂ SingleQubit :=
  Submodule.span ℂ {blochEigenket μ η k}

/-- `blochEigenspace μ η k` coincides with the $\lambda_k$-eigenspace of `blochGate μ η`. -/
theorem mem_blochEigenspace_iff_eigenvector (μ η : ℝ) (k : ZMod 2) (v : SingleQubit) :
    v ∈ blochEigenspace μ η k ↔
      applySingleMat (blochGate μ η) v = (spinEigenvalue k : ℂ) • v := by
  constructor
  · intro hv
    rw [blochEigenspace, Submodule.mem_span_singleton] at hv
    obtain ⟨c, rfl⟩ := hv
    rw [map_smul, applySingleMat_blochGate_blochEigenket, smul_comm]
  · intro hv
    have horth : ⟪blochEigenket μ η (k + 1), v⟫_ℂ = 0 := by
      have h1 :
          ⟪applySingleMat (blochGate μ η) (blochEigenket μ η (k + 1)), v⟫_ℂ =
            (spinEigenvalue (k + 1) : ℂ) * ⟪blochEigenket μ η (k + 1), v⟫_ℂ := by
        rw [applySingleMat_blochGate_blochEigenket, inner_smul_left, Complex.conj_ofReal]
      have h2 :
          ⟪blochEigenket μ η (k + 1), applySingleMat (blochGate μ η) v⟫_ℂ =
            (spinEigenvalue k : ℂ) * ⟪blochEigenket μ η (k + 1), v⟫_ℂ := by
        rw [hv, inner_smul_right]
      have hadj :
          ⟪applySingleMat (blochGate μ η) (blochEigenket μ η (k + 1)), v⟫_ℂ =
            ⟪blochEigenket μ η (k + 1), applySingleMat (blochGate μ η) v⟫_ℂ := by
        simp only [PiLp.inner_apply, applySingleMat_apply, RCLike.inner_apply, starRingEnd_apply,
          star_sum, star_mul', Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        have hH : star (blochGate μ η b a) = blochGate μ η a b := by
          simpa [Matrix.conjTranspose_apply] using congrFun₂ (isHermitian_blochGate μ η) a b
        rw [hH]
        ring
      have heq :
          (spinEigenvalue (k + 1) : ℂ) * ⟪blochEigenket μ η (k + 1), v⟫_ℂ =
            (spinEigenvalue k : ℂ) * ⟪blochEigenket μ η (k + 1), v⟫_ℂ := by
        rw [← h1, ← h2, hadj]
      rw [spinEigenvalue_add_one, Complex.ofReal_neg, neg_mul] at heq
      have hne : (spinEigenvalue k : ℂ) ≠ 0 := by
        rcases zmod_two_cases k with rfl | rfl <;> simp
      have h2zero :
          (2 : ℂ) * ((spinEigenvalue k : ℂ) * ⟪blochEigenket μ η (k + 1), v⟫_ℂ) = 0 := by
        linear_combination -heq
      have hmul0 : (spinEigenvalue k : ℂ) * ⟪blochEigenket μ η (k + 1), v⟫_ℂ = 0 :=
        (mul_eq_zero.mp h2zero).resolve_left (by norm_num)
      exact (mul_eq_zero.mp hmul0).resolve_left hne
    have hsum := repr_blochEigenket μ η v
    rw [sum_zmod_two] at hsum
    rw [blochEigenspace, Submodule.mem_span_singleton]
    rcases zmod_two_cases k with rfl | rfl
    · refine ⟨⟪blochEigenket μ η 0, v⟫_ℂ, ?_⟩
      have horth1 : ⟪blochEigenket μ η 1, v⟫_ℂ = 0 := by simpa using horth
      calc
        ⟪blochEigenket μ η 0, v⟫_ℂ • blochEigenket μ η 0
          = ⟪blochEigenket μ η 0, v⟫_ℂ • blochEigenket μ η 0 +
              ⟪blochEigenket μ η 1, v⟫_ℂ • blochEigenket μ η 1 := by
            rw [horth1, zero_smul, add_zero]
        _ = v := hsum
    · refine ⟨⟪blochEigenket μ η 1, v⟫_ℂ, ?_⟩
      have horth0 : ⟪blochEigenket μ η 0, v⟫_ℂ = 0 := by
        have h11 : (1 : ZMod 2) + 1 = 0 := by decide
        simpa [h11] using horth
      calc
        ⟪blochEigenket μ η 1, v⟫_ℂ • blochEigenket μ η 1
          = ⟪blochEigenket μ η 0, v⟫_ℂ • blochEigenket μ η 0 +
              ⟪blochEigenket μ η 1, v⟫_ℂ • blochEigenket μ η 1 := by
            rw [horth0, zero_smul, zero_add]
        _ = v := hsum

end Papers.arxiv_2412_11903
