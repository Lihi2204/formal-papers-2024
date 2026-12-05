module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Kalev, Itay Hen, "A simple quantum
   simulation algorithm with near-optimal precision scaling", arXiv:2412.10667,
   https://arxiv.org/abs/2412.10667, DOI: https://doi.org/10.1088/2058-9565/ae075a. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.PEquiv
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.Analysis.Matrix.L2OpNorm
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
public import Papers.arxiv_2412_10667.DividedDiff
public import Papers.arxiv_2412_10667.HermiteGenocchi
public import Papers.arxiv_2412_10667.PhaseApprox
public import Papers.arxiv_2412_10667.PhaseApproxBounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Permutation Matrix Representation (PMR) Expansion and Simulation Error Bounds

This module formalizes Section 2 (Eqs. `eq:PMRofH`–`eq:dj`), Section 3.2–3.3.2
(Eqs. `eq:Uod-hat`, `eq:Uod-hat2`, `eq:V`, `eq:Uik`–(25)), and Section 3.4 (Eqs. (28)–(29) and
near-optimal precision scaling of `Q` and `K = 2^κ`) of Amir Kalev and Itay Hen,
*A simple quantum simulation algorithm with near-optimal precision scaling* (`arXiv:2412.10667`).

## Main definitions

* `permMatrix`: unitary permutation matrix representing `σ : Equiv.Perm ι` (`P_σ |z⟩ = |σ z⟩`).
* `PMRHamiltonian`: Hamiltonian in PMR form `H = D_0 + ∑_{i=1}^M D_i P_i` (Eq. `eq:PMRofH`).
* `PMRHamiltonian.timeEvolution`: exact time-evolution operator `U(t) = e^{-i t H}`.
* `PMRHamiltonian.offDiagNorm`: off-diagonal norm `Γ = ∑_i Γ_i` where `Γ_i = max_z |d_i(z)|`.
* `PMRHamiltonian.AOp`: normalized diagonal divided-difference operator `A_i` (Eq. `eq:Aiq`).
* `PMRHamiltonian.approxEvolution`, `PMRHamiltonian.truncEvolution`: phase-sum approximation
  `\hat{U}` (Eq. `eq:Uod-hat`) and order-`Q` truncation `\widetilde{U}` (Eq. `eq:Uod-hat2`).
* `PMRHamiltonian.stepUnitary`, `PMRHamiltonian.selectUnitary`: interleaved step unitary
  `U_{(i_s, k)}` (Eq. `eq:Uik`) and select unitary `V_{(i, k)}` (Eq. `eq:V`).

## Main results

* `PMRHamiltonian.hasSum_pmrExpansion`: exact PMR series expansion of `U(Δt)` (Eq. `eq:Uod`).
* `PMRHamiltonian.selectUnitary_eq_interleaved_prod`: interleaved factorization of
  `V_{({\bf i}_q, {\bf k}_q)}` (Section 3.3.2, Eqs. `eq:Uik`–(25)).
* `PMRHamiltonian.l2_opNorm_approxEvolution_sub_timeEvolution_le`: sharp unconditional spectral
  error bound `‖\hat{U} - U(Δt)‖ ≤ (Γ |Δt| e^{Γ |Δt|} / 24) (Δt ΔE / K)^2`.
* `PMRHamiltonian.l2_opNorm_approxEvolution_sub_timeEvolution_le_ln2`: headline spectral error
  bound `‖\hat{U} - U(Δt)‖ ≤ (1 / 2) (Δt ΔE / K)^2` at `Γ Δt = ln 2` (Section 3.4, Eq. (29)).
* `PMRHamiltonian.l2_opNorm_truncEvolution_sub_approxEvolution_le`: truncation error bound in
  terms of the exponential tail `e^{Γ |Δt|} - ∑_{q=0}^Q (Γ |Δt|)^q / q!`.
* `PMRHamiltonian.exists_Q_truncation_bound`, `PMRHamiltonian.exists_K_pow_two_approx_bound`:
  explicit `Q = O(log(Γ t / ε) / log log(Γ t / ε))` and `K = 2^κ = O(μ √(r / ε))` achieving
  `‖\widetilde{U} - U(Δt)‖ ≤ ε / r` (Section 3.4).
* `l2_opNorm_pow_sub_pow_le`: `r`-step spectral subadditivity `‖M^r - U^r‖ ≤ r ‖M - U‖`.
-/

public section

namespace Papers.arxiv_2412_10667

open Complex Finset Matrix
open scoped BigOperators Matrix.Norms.L2Operator

/-! ### Permutation matrices and spectral-norm unitary invariance -/

/-- Unitary permutation matrix `P_σ` acting on computational basis vectors as `P_σ |z⟩ = |σ z⟩`. -/
def permMatrix {ι : Type*} [DecidableEq ι] (σ : Equiv.Perm ι) : Matrix ι ι ℂ :=
  σ⁻¹.toPEquiv.toMatrix

theorem permMatrix_apply {ι : Type*} [DecidableEq ι] (σ : Equiv.Perm ι) (y z : ι) :
    permMatrix σ y z = if σ z = y then 1 else 0 := by
  by_cases h : σ z = y
  · subst h
    simp [permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Equiv.Perm.inv_def]
  · have h' : σ.symm y ≠ z := fun heq ↦ h (by rw [← heq, Equiv.apply_symm_apply])
    simp [permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Equiv.Perm.inv_def, h, h']

@[simp]
theorem permMatrix_one {ι : Type*} [DecidableEq ι] :
    permMatrix (1 : Equiv.Perm ι) = 1 := by
  ext y z
  rw [permMatrix_apply, Matrix.one_apply]
  simp [eq_comm]

theorem permMatrix_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (τ σ : Equiv.Perm ι) :
    permMatrix (τ * σ) = permMatrix τ * permMatrix σ := by
  ext y z
  rw [permMatrix_apply, Matrix.mul_apply]
  simp_rw [permMatrix_apply]
  rw [Finset.sum_eq_single (σ z)]
  · simp [Equiv.Perm.mul_apply]; rfl
  · intro b _ hb; simp [Ne.symm hb]
  · intro h; exact (h (Finset.mem_univ _)).elim

theorem permMatrix_conjTranspose {ι : Type*} [DecidableEq ι] (σ : Equiv.Perm ι) :
    (permMatrix σ)ᴴ = permMatrix σ⁻¹ := by
  ext y z
  rw [Matrix.conjTranspose_apply, permMatrix_apply, permMatrix_apply, Equiv.Perm.inv_def]
  by_cases h : σ y = z
  · subst h; simp
  · have h' : σ.symm z ≠ y := fun heq ↦ h (by rw [← heq, Equiv.apply_symm_apply])
    simp [h, h']

theorem permMatrix_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : Equiv.Perm ι) :
    permMatrix σ ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
    permMatrix_conjTranspose, ← permMatrix_mul, inv_mul_cancel, permMatrix_one]

theorem diagonal_mul_permMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℂ) (σ : Equiv.Perm ι) :
    Matrix.diagonal d * permMatrix σ = permMatrix σ * Matrix.diagonal (fun z ↦ d (σ z)) := by
  ext y z
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, permMatrix_apply]
  split_ifs with h
  · rw [h]; ring
  · simp

theorem permMatrix_mulVec_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) (z : ι) :
    permMatrix σ *ᵥ Pi.single z (1 : ℂ) = Pi.single (σ z) 1 := by
  ext y
  simp [Matrix.mulVec_single, permMatrix_apply, Pi.single_apply, eq_comm]

/-- Left multiplication by a unitary matrix preserves the L2 spectral operator norm. -/
theorem l2_opNorm_unitary_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) (A : Matrix ι ι ℂ) :
    ‖U * A‖ = ‖A‖ := by
  have hUU : Uᴴ * U = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.mp hU
  have hsq : ‖U * A‖ * ‖U * A‖ = ‖A‖ * ‖A‖ := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, ← Matrix.l2_opNorm_conjTranspose_mul_self,
      Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U A, hUU, Matrix.one_mul]
  nlinarith [norm_nonneg (U * A), norm_nonneg A]

/-- Right multiplication by a unitary matrix preserves the L2 spectral operator norm. -/
theorem l2_opNorm_mul_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) (A : Matrix ι ι ℂ) :
    ‖A * U‖ = ‖A‖ := by
  rw [← Matrix.l2_opNorm_conjTranspose, Matrix.conjTranspose_mul]
  have hU' : Uᴴ ∈ Matrix.unitaryGroup ι ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_conjTranspose, ← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff.mp hU
  rw [l2_opNorm_unitary_mul hU', Matrix.l2_opNorm_conjTranspose]

/-- Any unitary matrix has L2 spectral operator norm at most `1`. -/
theorem l2_opNorm_unitary_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) : ‖U‖ ≤ 1 := by
  have h1 : ‖U * (1 : Matrix ι ι ℂ)‖ = ‖(1 : Matrix ι ι ℂ)‖ := l2_opNorm_unitary_mul hU 1
  rw [Matrix.mul_one] at h1
  rw [h1]
  exact Matrix.l2_opNorm_one_le

/-- A diagonal matrix of unit-modulus phases is unitary. -/
theorem diagonal_exp_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι] (θ : ι → ℝ) :
    Matrix.diagonal (fun z ↦ Complex.exp (Complex.I * (θ z : ℂ))) ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  ext y z
  rw [Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs with h
  · subst h
    simp only [Pi.star_apply, RCLike.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I,
      Complex.conj_ofReal, ← Complex.exp_add]
    have : -Complex.I * (θ y : ℂ) + Complex.I * (θ y : ℂ) = 0 := by ring
    rw [this, Complex.exp_zero]
  · rfl

/-- Spectral norm subadditivity for `r` repetitions of an approximate step `M` with `‖M‖ ≤ 1`
against a unitary step `U`: `‖M ^ r - U ^ r‖ ≤ r * ‖M - U‖` (Section 3.4). -/
theorem l2_opNorm_pow_sub_pow_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M U : Matrix ι ι ℂ} (hM : ‖M‖ ≤ 1) (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    ∀ r : ℕ, ‖M ^ r - U ^ r‖ ≤ (r : ℝ) * ‖M - U‖
  | 0 => by simp
  | r + 1 => by
    have hsplit : M ^ (r + 1) - U ^ (r + 1) = M * (M ^ r - U ^ r) + (M - U) * U ^ r := by
      rw [pow_succ', pow_succ']; noncomm_ring
    have hUr : U ^ r ∈ Matrix.unitaryGroup ι ℂ := Submonoid.pow_mem _ hU r
    rw [hsplit]
    calc
      ‖M * (M ^ r - U ^ r) + (M - U) * U ^ r‖
        ≤ ‖M * (M ^ r - U ^ r)‖ + ‖(M - U) * U ^ r‖ := norm_add_le _ _
      _ ≤ ‖M‖ * ‖M ^ r - U ^ r‖ + ‖M - U‖ := by
          gcongr
          · exact Matrix.l2_opNorm_mul M _
          · exact (l2_opNorm_mul_unitary hUr _).le
      _ ≤ 1 * ((r : ℝ) * ‖M - U‖) + ‖M - U‖ := by
          gcongr
          · exact l2_opNorm_pow_sub_pow_le hM hU r
      _ = ((r + 1 : ℕ) : ℝ) * ‖M - U‖ := by push_cast; ring

/-! ### PMR Hamiltonian carrier and path definitions (Section 2, Eqs. (1)–(4)) -/

/-- A time-independent Hamiltonian in Permutation Matrix Representation (PMR) form
`H = D_0 + ∑_{i=1}^M D_i P_i` (Section 2, Eq. `eq:PMRofH`) on computational basis `ι`. -/
@[ext]
structure PMRHamiltonian (ι : Type*) [Fintype ι] [DecidableEq ι] (M : ℕ) where
  /-- Diagonal classical energies `E_z = ⟨z | D_0 | z⟩` (real-valued). -/
  diag0 : ι → ℝ
  /-- Diagonal hopping coefficients `d_i(z) = ⟨z | D_i | z⟩` (Eq. `eq:dj`). -/
  diagOff : Fin M → ι → ℂ
  /-- Basis permutations `P_i` with `P_i |z⟩ = |perm i z⟩`. -/
  perm : Fin M → Equiv.Perm ι

namespace PMRHamiltonian

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}

/-- The diagonal matrix `D_0 = ∑_z E_z |z⟩⟨z|`. -/
def diag0Matrix (H : PMRHamiltonian ι M) : Matrix ι ι ℂ :=
  Matrix.diagonal fun z ↦ (H.diag0 z : ℂ)

/-- The Hamiltonian matrix `H = D_0 + ∑_{i=1}^M D_i P_i` (Eq. `eq:PMRofH`). -/
def matrix (H : PMRHamiltonian ι M) : Matrix ι ι ℂ :=
  H.diag0Matrix + ∑ i : Fin M, Matrix.diagonal (H.diagOff i) * permMatrix (H.perm i)

theorem matrix_eq_sum (H : PMRHamiltonian ι M) :
    H.matrix = Matrix.diagonal (fun z ↦ (H.diag0 z : ℂ)) +
      ∑ i : Fin M, Matrix.diagonal (H.diagOff i) * permMatrix (H.perm i) := by
  rfl

/-- The exact unitary time-evolution operator `U(t) = e^{-i t H}`. -/
noncomputable def timeEvolution (H : PMRHamiltonian ι M) (t : ℝ) : Matrix ι ι ℂ :=
  NormedSpace.exp ((-Complex.I * (t : ℂ)) • H.matrix)

/-- If `H.matrix` is Hermitian, then `U(t) = e^{-i t H}` is unitary for all `t : ℝ`. -/
theorem timeEvolution_mem_unitaryGroup (H : PMRHamiltonian ι M) (hH : H.matrix.IsHermitian)
    (t : ℝ) : H.timeEvolution t ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  unfold timeEvolution
  rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, hH.eq]
  have hstar : star (-Complex.I * (t : ℂ)) = -(-Complex.I * (t : ℂ)) := by
    simp [RCLike.star_def]
  rw [hstar, neg_smul]
  have hcomm : Commute (-((-Complex.I * (t : ℂ)) • H.matrix))
      ((-Complex.I * (t : ℂ)) • H.matrix) :=
    (Commute.refl _).neg_left
  rw [← Matrix.exp_add_of_commute _ _ hcomm, neg_add_cancel, NormedSpace.exp_zero]

/-- Multiplicative splitting `U(r * Δt) = U(Δt) ^ r` for `r` short-time steps. -/
theorem timeEvolution_nsmul (H : PMRHamiltonian ι M) (Δt : ℝ) :
    ∀ r : ℕ, H.timeEvolution ((r : ℝ) * Δt) = H.timeEvolution Δt ^ r
  | 0 => by simp [timeEvolution, NormedSpace.exp_zero]
  | r + 1 => by
    unfold timeEvolution
    have hadd : (-Complex.I * ((((r + 1 : ℕ) : ℝ) * Δt : ℝ) : ℂ)) • H.matrix =
        (-Complex.I * (((r : ℝ) * Δt : ℝ) : ℂ)) • H.matrix +
          (-Complex.I * (Δt : ℂ)) • H.matrix := by
      rw [← add_smul]; congr 1; push_cast; ring
    have hcomm : Commute ((-Complex.I * (((r : ℝ) * Δt : ℝ) : ℂ)) • H.matrix)
        ((-Complex.I * (Δt : ℂ)) • H.matrix) :=
      (Commute.refl H.matrix).smul_left _ |>.smul_right _
    rw [hadd, Matrix.exp_add_of_commute _ _ hcomm, pow_succ]
    congr 1
    exact H.timeEvolution_nsmul Δt r

/-- Max-norm `Γ_i = max_z |d_i(z)|` of the `i`-th off-diagonal hopping operator (Eq. `eq:dj`). -/
noncomputable def gamma (H : PMRHamiltonian ι M) (i : Fin M) : ℝ :=
  ‖H.diagOff i‖

theorem gamma_eq_norm (H : PMRHamiltonian ι M) (i : Fin M) : H.gamma i = ‖H.diagOff i‖ := by
  rfl

theorem gamma_nonneg (H : PMRHamiltonian ι M) (i : Fin M) : 0 ≤ H.gamma i :=
  norm_nonneg _

theorem norm_diagOff_le_gamma (H : PMRHamiltonian ι M) (i : Fin M) (z : ι) :
    ‖H.diagOff i z‖ ≤ H.gamma i :=
  norm_le_pi_norm (H.diagOff i) z

theorem gamma_le_iff (H : PMRHamiltonian ι M) (i : Fin M) {C : ℝ} (hC : 0 ≤ C) :
    H.gamma i ≤ C ↔ ∀ z : ι, ‖H.diagOff i z‖ ≤ C :=
  pi_norm_le_iff_of_nonneg hC

/-- Off-diagonal norm `Γ = ∑_{i=1}^M Γ_i` (Section 3.1). -/
noncomputable def offDiagNorm (H : PMRHamiltonian ι M) : ℝ :=
  ∑ i : Fin M, H.gamma i

theorem offDiagNorm_eq_sum (H : PMRHamiltonian ι M) :
    H.offDiagNorm = ∑ i : Fin M, H.gamma i := by
  rfl

theorem offDiagNorm_nonneg (H : PMRHamiltonian ι M) : 0 ≤ H.offDiagNorm :=
  Finset.sum_nonneg fun i _ ↦ H.gamma_nonneg i

/-- Product of max-norms `Γ_{{\bf i}_q} = ∏_{j=1}^q Γ_{i_j}` (Section 2). -/
noncomputable def gammaProd (H : PMRHamiltonian ι M) {q : ℕ} (idx : Fin q → Fin M) : ℝ :=
  ∏ j : Fin q, H.gamma (idx j)

theorem gammaProd_eq_prod (H : PMRHamiltonian ι M) {q : ℕ} (idx : Fin q → Fin M) :
    H.gammaProd idx = ∏ j : Fin q, H.gamma (idx j) := by
  rfl

theorem gammaProd_nonneg (H : PMRHamiltonian ι M) {q : ℕ} (idx : Fin q → Fin M) :
    0 ≤ H.gammaProd idx :=
  Finset.prod_nonneg fun j _ ↦ H.gamma_nonneg (idx j)

theorem sum_gammaProd (H : PMRHamiltonian ι M) (q : ℕ) :
    ∑ idx : Fin q → Fin M, H.gammaProd idx = H.offDiagNorm ^ q := by
  unfold gammaProd offDiagNorm
  rw [← Fintype.prod_sum (fun _ : Fin q ↦ fun i : Fin M ↦ H.gamma i),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Ordered permutation word `P_{{\bf i}_q} = P_{i_q} ⋯ P_{i_1}` for `{\bf i}_q : Fin q → Fin M`. -/
def permWord (H : PMRHamiltonian ι M) : {q : ℕ} → (Fin q → Fin M) → Equiv.Perm ι
  | 0, _ => 1
  | _ + 1, idx => H.permWord (idx ∘ Fin.succ) * H.perm (idx 0)

theorem permWord_zero (H : PMRHamiltonian ι M) (idx : Fin 0 → Fin M) :
    H.permWord idx = 1 := by
  rfl

theorem permWord_cons (H : PMRHamiltonian ι M) {q : ℕ} (i : Fin M) (idx : Fin q → Fin M) :
    H.permWord (Fin.cons i idx) = H.permWord idx * H.perm i := by
  simp [permWord, Function.comp_def]

/-- Sequence of intermediate basis states `z_0 = z`, `z_j = P_{i_j} ⋯ P_{i_1} z` (Section 2). -/
def statePath (H : PMRHamiltonian ι M) : {q : ℕ} → (Fin q → Fin M) → ι → Fin (q + 1) → ι
  | 0, _, z => fun _ ↦ z
  | _ + 1, idx, z => Fin.cons z (H.statePath (idx ∘ Fin.succ) (H.perm (idx 0) z))

theorem statePath_zero (H : PMRHamiltonian ι M) {q : ℕ} (idx : Fin q → Fin M) (z : ι) :
    H.statePath idx z 0 = z := by
  cases q <;> rfl

theorem statePath_cons_succ (H : PMRHamiltonian ι M) {q : ℕ} (i : Fin M) (idx : Fin q → Fin M)
    (z : ι) (j : Fin (q + 1)) :
    H.statePath (Fin.cons i idx) z j.succ = H.statePath idx (H.perm i z) j := by
  simp [statePath, Function.comp_def]

theorem statePath_step (H : PMRHamiltonian ι M) :
    ∀ {q : ℕ} (idx : Fin q → Fin M) (z : ι) (j : Fin q),
      H.statePath idx z j.succ = H.perm (idx j) (H.statePath idx z j.castSucc)
  | 0, _, _, j => Fin.elim0 j
  | _ + 1, idx, z, j => by
    refine Fin.cases ?_ ?_ j
    · simp [statePath, statePath_zero]
    · intro j'
      exact H.statePath_step (idx ∘ Fin.succ) (H.perm (idx 0) z) j'

theorem statePath_last (H : PMRHamiltonian ι M) :
    ∀ {q : ℕ} (idx : Fin q → Fin M) (z : ι),
      H.statePath idx z (Fin.last q) = H.permWord idx z
  | 0, _, _ => rfl
  | q + 1, idx, z => by
    change H.statePath (idx ∘ Fin.succ) (H.perm (idx 0) z) (Fin.last q) =
      (H.permWord (idx ∘ Fin.succ) * H.perm (idx 0)) z
    rw [H.statePath_last (idx ∘ Fin.succ) (H.perm (idx 0) z), Equiv.Perm.mul_apply]

/-- Sequence of diagonal energies `E_{z_j} = ⟨z_j | D_0 | z_j⟩` along the path `statePath`. -/
def energyPath (H : PMRHamiltonian ι M) {q : ℕ} (idx : Fin q → Fin M) (z : ι) :
    Fin (q + 1) → ℝ :=
  fun j ↦ H.diag0 (H.statePath idx z j)

theorem energyPath_zero (H : PMRHamiltonian ι M) {q : ℕ} (idx : Fin q → Fin M) (z : ι) :
    H.energyPath idx z 0 = H.diag0 z := by
  simp [energyPath, statePath_zero]

theorem energyPath_cons_succ (H : PMRHamiltonian ι M) {q : ℕ} (i : Fin M) (idx : Fin q → Fin M)
    (z : ι) :
    H.energyPath (Fin.cons i idx) z ∘ Fin.succ = H.energyPath idx (H.perm i z) := by
  ext j; simp [energyPath, statePath_cons_succ]

/-- Product of off-diagonal hopping matrix elements `d_{{\bf i}_q}(z) = ∏_{j=1}^q d_{i_j}(z_j)`
(Section 2, Eq. `eq:dj`). -/
def hoppingProd (H : PMRHamiltonian ι M) {q : ℕ} (idx : Fin q → Fin M) (z : ι) : ℂ :=
  ∏ j : Fin q, H.diagOff (idx j) (H.statePath idx z j.succ)

theorem hoppingProd_eq_prod (H : PMRHamiltonian ι M) {q : ℕ} (idx : Fin q → Fin M) (z : ι) :
    H.hoppingProd idx z = ∏ j : Fin q, H.diagOff (idx j) (H.statePath idx z j.succ) := by
  rfl

theorem hoppingProd_zero (H : PMRHamiltonian ι M) (idx : Fin 0 → Fin M) (z : ι) :
    H.hoppingProd idx z = 1 := by
  simp [hoppingProd]

theorem hoppingProd_cons (H : PMRHamiltonian ι M) {q : ℕ} (i : Fin M) (idx : Fin q → Fin M)
    (z : ι) :
    H.hoppingProd (Fin.cons i idx) z =
      H.diagOff i (H.perm i z) * H.hoppingProd idx (H.perm i z) := by
  unfold hoppingProd
  rw [Fin.prod_univ_succ]
  congr 1
  simp only [Fin.cons_zero]
  rw [statePath_cons_succ, statePath_zero]

theorem norm_hoppingProd_le (H : PMRHamiltonian ι M) {q : ℕ} (idx : Fin q → Fin M) (z : ι) :
    ‖H.hoppingProd idx z‖ ≤ H.gammaProd idx := by
  unfold hoppingProd gammaProd
  rw [norm_prod]
  gcongr
  exact H.norm_diagOff_le_gamma _ _

/-- Normalized diagonal divided-difference operator `A_{{\bf i}_q}` (Section 2, Eq. `eq:Aiq`). -/
noncomputable def AOp (H : PMRHamiltonian ι M) (Δt : ℝ) {q : ℕ} (idx : Fin q → Fin M) :
    Matrix ι ι ℂ :=
  Matrix.diagonal fun z ↦
    (H.hoppingProd idx z / (H.gammaProd idx : ℂ)) *
      ((q.factorial : ℂ) / ((Δt : ℂ) ^ q)) *
      expDividedDiff Δt (H.energyPath idx z)

/-- Unnormalized `q`-th order PMR term
`P_{{\bf i}_q} diag_z(d_{{\bf i}_q}(z) e^{-i Δt [E_{z_0},...,E_{z_q}]})` (Section 2, Eq. `eq:Uod`),
well-defined for all `Δt : ℝ`. -/
noncomputable def pmrTerm (H : PMRHamiltonian ι M) (Δt : ℝ) (q : ℕ) (idx : Fin q → Fin M) :
    Matrix ι ι ℂ :=
  permMatrix (H.permWord idx) *
    Matrix.diagonal fun z ↦ H.hoppingProd idx z * expDividedDiff Δt (H.energyPath idx z)

/-- Correspondence between `pmrTerm` and the normalized Eq. `eq:Uod` / `eq:Aiq` form (`Δt ≠ 0`). -/
theorem pmrTerm_eq_AOp (H : PMRHamiltonian ι M) {Δt : ℝ} (hΔt : Δt ≠ 0)
    (q : ℕ) (idx : Fin q → Fin M) :
    H.pmrTerm Δt q idx =
      (((Δt : ℂ) ^ q / (q.factorial : ℂ)) * (H.gammaProd idx : ℂ)) •
        (permMatrix (H.permWord idx) * H.AOp Δt idx) := by
  unfold pmrTerm AOp
  rw [← Matrix.mul_smul, ← Matrix.diagonal_smul]
  congr 1
  ext y z
  rw [Matrix.diagonal_apply, Matrix.diagonal_apply]
  split_ifs with hyz
  · subst hyz
    simp only [Pi.smul_apply, smul_eq_mul]
    have hqf : (q.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)
    have hΔtq : ((Δt : ℂ) ^ q) ≠ 0 := pow_ne_zero q (Complex.ofReal_ne_zero.mpr hΔt)
    by_cases hγ : H.gammaProd idx = 0
    · have hhop : H.hoppingProd idx y = 0 := by
        have hle := H.norm_hoppingProd_le idx y
        rw [hγ] at hle
        exact norm_le_zero_iff.mp hle
      simp [hγ, hhop]
    · have hγc : (H.gammaProd idx : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ
      field_simp [hqf, hΔtq, hγc]
  · rfl

/-! ### Exact PMR series expansion of `U(Δt) = e^{-i Δt H}` (Section 2, Eq. `eq:Uod`) -/

private noncomputable def pmrHomogBlock (H : PMRHamiltonian ι M) (q m : ℕ) : Matrix ι ι ℂ :=
  ∑ idx : Fin q → Fin M,
    permMatrix (H.permWord idx) *
      Matrix.diagonal fun z ↦
        H.hoppingProd idx z * (completeHomogeneous (H.energyPath idx z) m : ℂ)

private theorem matrix_pow_eq_sum_pmrHomogBlock (H : PMRHamiltonian ι M) :
    ∀ n : ℕ, H.matrix ^ n = ∑ q ∈ Finset.range (n + 1), H.pmrHomogBlock q (n - q)
  | 0 => by
    simp only [pow_zero, Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero,
      pmrHomogBlock]
    have huniq : (Finset.univ : Finset (Fin 0 → Fin M)) = {Fin.elim0} := by
      ext f; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; ext j; exact Fin.elim0 j
    rw [huniq, Finset.sum_singleton, permWord_zero, permMatrix_one, Matrix.one_mul]
    ext y z
    simp [hoppingProd_zero, completeHomogeneous_zero, Matrix.diagonal_apply, Matrix.one_apply]
  | n + 1 => by
    rw [pow_succ, H.matrix_pow_eq_sum_pmrHomogBlock n]
    have hmul_diag0 (q m : ℕ) :
        H.pmrHomogBlock q m * H.diag0Matrix =
          ∑ idx : Fin q → Fin M,
            permMatrix (H.permWord idx) *
              Matrix.diagonal fun z ↦
                H.hoppingProd idx z *
                  ((H.energyPath idx z 0 *
                    completeHomogeneous (H.energyPath idx z) m : ℝ) : ℂ) := by
      unfold pmrHomogBlock diag0Matrix
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      rw [Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
      congr 1; ext y z
      simp only [Matrix.diagonal_apply]
      split_ifs with h
      · subst h; rw [energyPath_zero]; push_cast; ring
      · rfl
    have hmul_off (q m : ℕ) :
        H.pmrHomogBlock q m *
            (∑ i : Fin M, Matrix.diagonal (H.diagOff i) * permMatrix (H.perm i)) =
          ∑ idx : Fin (q + 1) → Fin M,
            permMatrix (H.permWord idx) *
              Matrix.diagonal fun z ↦
                H.hoppingProd idx z *
                  (completeHomogeneous (H.energyPath idx z ∘ Fin.succ) m : ℂ) := by
      unfold pmrHomogBlock
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_product']
      refine Finset.sum_nbij (fun p : (Fin q → Fin M) × Fin M ↦ Fin.cons p.2 p.1)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun p₁ _ p₂ _ h ↦ by
          have h0 : p₁.2 = p₂.2 := by simpa using congrFun h 0
          have hs : p₁.1 = p₂.1 := by
            ext j; exact congrArg Fin.val (by simpa using congrFun h j.succ)
          exact Prod.ext hs h0)
        (fun idx _ ↦ ⟨(idx ∘ Fin.succ, idx 0), Finset.mem_univ _, by
          ext j; refine Fin.cases ?_ ?_ j <;> simp⟩)
        (fun p _ ↦ ?_)
      rcases p with ⟨idx, i⟩
      dsimp only
      rw [permWord_cons, permMatrix_mul, Matrix.mul_assoc,
        ← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal,
        diagonal_mul_permMatrix, ← Matrix.mul_assoc]
      congr 1
      ext y z
      simp only [Matrix.diagonal_apply]
      split_ifs with h
      · subst h
        rw [hoppingProd_cons, energyPath_cons_succ]
        ring
      · rfl
    -- Expand `(∑_{q=0}^n pmrHomogBlock q (n - q)) * (diag0 + offDiag)`
    have hstep :
        (∑ q ∈ Finset.range (n + 1), H.pmrHomogBlock q (n - q)) * H.matrix =
        (∑ q ∈ Finset.range (n + 1), H.pmrHomogBlock q (n - q) * H.diag0Matrix) +
        (∑ q ∈ Finset.range (n + 1),
          H.pmrHomogBlock q (n - q) *
            (∑ i : Fin M, Matrix.diagonal (H.diagOff i) * permMatrix (H.perm i))) := by
      unfold matrix
      rw [mul_add, Finset.sum_mul, Finset.sum_mul]
    rw [hstep]
    simp_rw [hmul_diag0, hmul_off]
    -- Split LHS: first sum at `q = 0` + `1..n`; second sum shifted gives `1..n` + `n + 1`
    rw [Finset.sum_range_succ' _ n]
    rw [Finset.sum_range_succ _ n]
    rw [Finset.sum_range_succ' _ (n + 1), Finset.sum_range_succ _ n]
    -- Reorder to compare `q = 0`, `q = k + 1` for `k ∈ range n`, and `q = n + 1`
    have hq0 :
        (∑ idx : Fin 0 → Fin M,
            permMatrix (H.permWord idx) *
              Matrix.diagonal fun z ↦
                H.hoppingProd idx z *
                  ((H.energyPath idx z 0 *
                    completeHomogeneous (H.energyPath idx z) (n - 0) : ℝ) : ℂ)) =
        H.pmrHomogBlock 0 (n + 1 - 0) := by
      unfold pmrHomogBlock
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      congr 1; ext y z
      simp only [Matrix.diagonal_apply, Nat.sub_zero]
      split_ifs with h
      · subst h
        rw [completeHomogeneous_fin_one, completeHomogeneous_fin_one, pow_succ']
      · rfl
    have hqn1 :
        (∑ idx : Fin (n + 1) → Fin M,
            permMatrix (H.permWord idx) *
              Matrix.diagonal fun z ↦
                H.hoppingProd idx z *
                  (completeHomogeneous (H.energyPath idx z ∘ Fin.succ) (n - n) : ℂ)) =
        H.pmrHomogBlock (n + 1) (n + 1 - (n + 1)) := by
      unfold pmrHomogBlock
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      congr 1; ext y z
      simp only [Matrix.diagonal_apply, Nat.sub_self, completeHomogeneous_zero]
    have hmid :
        (∑ k ∈ Finset.range n,
          ∑ idx : Fin (k + 1) → Fin M,
            permMatrix (H.permWord idx) *
              Matrix.diagonal fun z ↦
                H.hoppingProd idx z *
                  ((H.energyPath idx z 0 *
                    completeHomogeneous (H.energyPath idx z) (n - (k + 1)) : ℝ) : ℂ)) +
        (∑ k ∈ Finset.range n,
          ∑ idx : Fin (k + 1) → Fin M,
            permMatrix (H.permWord idx) *
              Matrix.diagonal fun z ↦
                H.hoppingProd idx z *
                  (completeHomogeneous (H.energyPath idx z ∘ Fin.succ) (n - k) : ℂ)) =
        ∑ k ∈ Finset.range n, H.pmrHomogBlock (k + 1) (n + 1 - (k + 1)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk' : k < n := Finset.mem_range.mp hk
      unfold pmrHomogBlock
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      rw [← Matrix.mul_add]
      congr 1; ext y z
      simp only [Matrix.add_apply, Matrix.diagonal_apply]
      split_ifs with h
      · subst h
        have hsub : n - k = (n - (k + 1)) + 1 := by omega
        have hsub2 : n + 1 - (k + 1) = (n - (k + 1)) + 1 := by omega
        rw [hsub, hsub2, completeHomogeneous_succ_succ]
        push_cast; ring
      · simp
    have hrearr : ∀ a b c d : Matrix ι ι ℂ, (a + b) + (c + d) = (a + c) + d + b :=
      fun _ _ _ _ ↦ by abel
    rw [hrearr, hmid, hq0, hqn1]

private theorem abs_completeHomogeneous_le :
    ∀ {q : ℕ} {x : Fin (q + 1) → ℝ} {R : ℝ} (_hR : 0 ≤ R) (_hx : ∀ j, |x j| ≤ R) (m : ℕ),
      |completeHomogeneous x m| ≤ ((q + m).choose m : ℝ) * R ^ m
  | 0, x, R, hR, hx, m => by
    rw [completeHomogeneous_fin_one, abs_pow, Nat.zero_add, Nat.choose_self, Nat.cast_one, one_mul]
    exact pow_le_pow_left₀ (abs_nonneg _) (hx 0) m
  | q + 1, x, R, hR, hx, 0 => by
    simp [completeHomogeneous_zero]
  | q + 1, x, R, hR, hx, m + 1 => by
    rw [completeHomogeneous_succ_succ]
    have h1 := abs_completeHomogeneous_le (q := q + 1) hR hx m
    have h2 := abs_completeHomogeneous_le (q := q) hR (fun j ↦ hx j.succ) (m + 1)
    calc
      |x 0 * completeHomogeneous x m + completeHomogeneous (x ∘ Fin.succ) (m + 1)|
        ≤ |x 0 * completeHomogeneous x m| + |completeHomogeneous (x ∘ Fin.succ) (m + 1)| :=
          abs_add_le _ _
      _ = |x 0| * |completeHomogeneous x m| + |completeHomogeneous (x ∘ Fin.succ) (m + 1)| := by
          rw [abs_mul]
      _ ≤ R * (((q + 1 + m).choose m : ℝ) * R ^ m) +
            ((q + (m + 1)).choose (m + 1) : ℝ) * R ^ (m + 1) := by
          gcongr
          · exact hx 0
          · exact h2
      _ = ((((q + m + 1).choose m : ℝ) + ((q + m + 1).choose (m + 1) : ℝ))) * R ^ (m + 1) := by
          have h1' : q + 1 + m = q + m + 1 := by omega
          have h2' : q + (m + 1) = q + m + 1 := by omega
          rw [h1', h2', pow_succ']; ring
      _ = ((q + 1 + (m + 1)).choose (m + 1) : ℝ) * R ^ (m + 1) := by
          have hch : (q + 1 + (m + 1)).choose (m + 1) =
              (q + m + 1).choose m + (q + m + 1).choose (m + 1) := by
            have : q + 1 + (m + 1) = (q + m + 1) + 1 := by omega
            rw [this, Nat.choose_succ_succ]
          rw [hch]; push_cast; ring

private noncomputable def pmrDoubleTerm (H : PMRHamiltonian ι M) (Δt : ℝ) (q m : ℕ) :
    Matrix ι ι ℂ :=
  ((-Complex.I * (Δt : ℂ)) ^ (q + m) / ((q + m).factorial : ℂ)) • H.pmrHomogBlock q m

private theorem l2_opNorm_pmrDoubleTerm_le (H : PMRHamiltonian ι M) (Δt : ℝ) (q m : ℕ) :
    ‖H.pmrDoubleTerm Δt q m‖ ≤
      ((H.offDiagNorm * |Δt|) ^ q / (q.factorial : ℝ)) *
        ((‖H.diag0‖ * |Δt|) ^ m / (m.factorial : ℝ)) := by
  unfold pmrDoubleTerm
  rw [norm_smul, norm_div, norm_pow, norm_mul, norm_neg, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
  have hblock : ‖H.pmrHomogBlock q m‖ ≤
      H.offDiagNorm ^ q * (((q + m).choose m : ℝ) * ‖H.diag0‖ ^ m) := by
    unfold pmrHomogBlock
    calc
      ‖∑ idx : Fin q → Fin M,
          permMatrix (H.permWord idx) *
            Matrix.diagonal fun z ↦
              H.hoppingProd idx z * (completeHomogeneous (H.energyPath idx z) m : ℂ)‖
        ≤ ∑ idx : Fin q → Fin M,
            ‖permMatrix (H.permWord idx) *
              Matrix.diagonal fun z ↦
                H.hoppingProd idx z * (completeHomogeneous (H.energyPath idx z) m : ℂ)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ idx : Fin q → Fin M,
            H.gammaProd idx * (((q + m).choose m : ℝ) * ‖H.diag0‖ ^ m) := by
          refine Finset.sum_le_sum fun idx _ ↦ ?_
          rw [l2_opNorm_unitary_mul (permMatrix_mem_unitaryGroup _), Matrix.l2_opNorm_diagonal]
          refine (pi_norm_le_iff_of_nonneg
            (mul_nonneg (H.gammaProd_nonneg idx) (by positivity))).mpr fun z ↦ ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul (H.norm_hoppingProd_le idx z)
            (abs_completeHomogeneous_le (norm_nonneg _)
              (fun j ↦ by
                have := norm_le_pi_norm H.diag0 (H.statePath idx z j)
                simpa [energyPath, Real.norm_eq_abs] using this) m)
            (abs_nonneg _) (H.gammaProd_nonneg idx)
      _ = H.offDiagNorm ^ q * (((q + m).choose m : ℝ) * ‖H.diag0‖ ^ m) := by
          rw [← Finset.sum_mul, H.sum_gammaProd]
  calc
    |Δt| ^ (q + m) / ((q + m).factorial : ℝ) * ‖H.pmrHomogBlock q m‖
      ≤ |Δt| ^ (q + m) / ((q + m).factorial : ℝ) *
          (H.offDiagNorm ^ q * (((q + m).choose m : ℝ) * ‖H.diag0‖ ^ m)) := by
        gcongr
    _ = ((H.offDiagNorm * |Δt|) ^ q / (q.factorial : ℝ)) *
          ((‖H.diag0‖ * |Δt|) ^ m / (m.factorial : ℝ)) := by
        have hch : ((q + m).choose m : ℝ) * (m.factorial : ℝ) * (q.factorial : ℝ) =
            ((q + m).factorial : ℝ) := by
          have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left m q)
          rw [Nat.add_sub_cancel] at this
          exact_mod_cast this
        have hqf : (q.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)
        have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
        have hqmf : ((q + m).factorial : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (q + m))
        rw [pow_add, mul_pow, mul_pow]
        field_simp [hqf, hmf, hqmf]
        linear_combination (|Δt| ^ q * |Δt| ^ m * H.offDiagNorm ^ q * ‖H.diag0‖ ^ m) * hch

/-- **Exact PMR series expansion of the time-evolution operator** (Section 2, Eq. `eq:Uod`):
`U(Δt) = e^{-i Δt H} = ∑_{q=0}^∞ ∑_i P_i diag_z(d_i(z) e^{-i Δt [E_{z_0},...,E_{z_q}]})`. -/
theorem hasSum_pmrExpansion (H : PMRHamiltonian ι M) (Δt : ℝ) :
    HasSum (fun q : ℕ ↦ ∑ idx : Fin q → Fin M, H.pmrTerm Δt q idx) (H.timeEvolution Δt) := by
  have hsum_norm : Summable fun p : ℕ × ℕ ↦ ‖H.pmrDoubleTerm Δt p.1 p.2‖ := by
    have h1 : Summable fun q : ℕ ↦ (H.offDiagNorm * |Δt|) ^ q / (q.factorial : ℝ) :=
      Real.summable_pow_div_factorial _
    have h2 : Summable fun m : ℕ ↦ (‖H.diag0‖ * |Δt|) ^ m / (m.factorial : ℝ) :=
      Real.summable_pow_div_factorial _
    have hnn1 : ∀ q : ℕ, 0 ≤ (H.offDiagNorm * |Δt|) ^ q / (q.factorial : ℝ) := fun q ↦
      div_nonneg (pow_nonneg (mul_nonneg H.offDiagNorm_nonneg (abs_nonneg _)) q) (Nat.cast_nonneg _)
    exact Summable.of_nonneg_of_le (fun p ↦ norm_nonneg _)
      (fun p ↦ H.l2_opNorm_pmrDoubleTerm_le Δt p.1 p.2)
      (h1.mul_of_nonneg h2 hnn1 (fun _ ↦ by positivity))
  have hsum_prod : Summable fun p : ℕ × ℕ ↦ H.pmrDoubleTerm Δt p.1 p.2 :=
    hsum_norm.of_norm
  -- 1. Summing over `m` for each fixed `q` gives `∑ idx, H.pmrTerm Δt q idx`
  have hrow (q : ℕ) :
      HasSum (fun m : ℕ ↦ H.pmrDoubleTerm Δt q m) (∑ idx : Fin q → Fin M, H.pmrTerm Δt q idx) := by
    have hrow_entry (y z : ι) :
        HasSum (fun m : ℕ ↦ H.pmrDoubleTerm Δt q m y z)
          ((∑ idx : Fin q → Fin M, H.pmrTerm Δt q idx) y z) := by
      have hterm_entry (m : ℕ) :
          H.pmrDoubleTerm Δt q m y z =
            ∑ idx : Fin q → Fin M,
              (if H.permWord idx z = y then H.hoppingProd idx z else 0) *
                ((-Complex.I * (Δt : ℂ)) ^ (q + m) / ((q + m).factorial : ℂ) *
                  (completeHomogeneous (H.energyPath idx z) m : ℂ)) := by
        unfold pmrDoubleTerm pmrHomogBlock
        rw [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun idx _ ↦ ?_
        rw [Matrix.mul_diagonal, permMatrix_apply]
        split_ifs <;> ring
      have hrhs_entry :
          (∑ idx : Fin q → Fin M, H.pmrTerm Δt q idx) y z =
            ∑ idx : Fin q → Fin M,
              (if H.permWord idx z = y then H.hoppingProd idx z else 0) *
                expDividedDiff Δt (H.energyPath idx z) := by
        unfold pmrTerm
        rw [Matrix.sum_apply]
        refine Finset.sum_congr rfl fun idx _ ↦ ?_
        rw [Matrix.mul_diagonal, permMatrix_apply]
        split_ifs <;> ring
      simp_rw [hterm_entry]
      rw [hrhs_entry]
      refine hasSum_sum fun idx _ ↦ ?_
      exact (expDividedDiff_hasSum_completeHomogeneous Δt (H.energyPath idx z)).mul_left _
    exact tendsto_pi_nhds.mpr fun y ↦ tendsto_pi_nhds.mpr fun z ↦ by
      simpa only [HasSum, Matrix.sum_apply] using hrow_entry y z
  -- 2. Summing along anti-diagonals `q + m = n` gives `H.timeEvolution Δt`
  let e : (Σ n : ℕ, Fin (n + 1)) ≃ ℕ × ℕ :=
    { toFun := fun p ↦ (p.2.1, p.1 - p.2.1)
      invFun := fun p ↦ ⟨p.1 + p.2, ⟨p.1, by omega⟩⟩
      left_inv := fun ⟨n, q⟩ ↦ by
        have h : ∀ (m : ℕ) (hm : m = n),
            (⟨m, ⟨q.1, by omega⟩⟩ : Σ k : ℕ, Fin (k + 1)) = ⟨n, q⟩ := by
          rintro _ rfl; rfl
        exact h (q.1 + (n - q.1)) (by omega)
      right_inv := fun ⟨q, m⟩ ↦ Prod.ext rfl (Nat.add_sub_cancel_left q m) }
  have hsum_sigma : Summable fun p : Σ n : ℕ, Fin (n + 1) ↦ H.pmrDoubleTerm Δt (e p).1 (e p).2 :=
    hsum_prod.comp_injective e.injective
  have hdiag_sum :
      HasSum (fun n : ℕ ↦ ∑ q : Fin (n + 1), H.pmrDoubleTerm Δt q.1 (n - q.1))
        (H.timeEvolution Δt) := by
    have hexp := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) ((-Complex.I * (Δt : ℂ)) • H.matrix)
    refine hexp.congr_fun fun n ↦ ?_
    rw [smul_pow, smul_smul, H.matrix_pow_eq_sum_pmrHomogBlock n, Finset.smul_sum,
      ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    unfold pmrDoubleTerm
    have hqn : q.1 + (n - q.1) = n := by omega
    rw [hqn, div_eq_inv_mul]
  have htotal : HasSum (fun p : ℕ × ℕ ↦ H.pmrDoubleTerm Δt p.1 p.2) (H.timeEvolution Δt) := by
    rw [← e.hasSum_iff]
    have hsig : HasSum (fun n : ℕ ↦ ∑ q : Fin (n + 1), H.pmrDoubleTerm Δt q.1 (n - q.1))
        (∑' p : Σ n : ℕ, Fin (n + 1), H.pmrDoubleTerm Δt (e p).1 (e p).2) :=
      hsum_sigma.hasSum.sigma fun n ↦ hasSum_fintype _
    have heq := hdiag_sum.unique hsig
    rw [heq]
    exact hsum_sigma.hasSum
  exact htotal.prod_fiberwise fun q ↦ hrow q

/-- Normalized Eq. `eq:Uod` form of the PMR series expansion for `Δt ≠ 0`. -/
theorem hasSum_pmrExpansion_AOp (H : PMRHamiltonian ι M) {Δt : ℝ} (hΔt : Δt ≠ 0) :
    HasSum
      (fun q : ℕ ↦
        ((Δt : ℂ) ^ q / (q.factorial : ℂ)) •
          ∑ idx : Fin q → Fin M,
            (H.gammaProd idx : ℂ) • (permMatrix (H.permWord idx) * H.AOp Δt idx))
      (H.timeEvolution Δt) := by
  refine (H.hasSum_pmrExpansion Δt).congr_fun fun q ↦ ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  rw [H.pmrTerm_eq_AOp hΔt q idx, smul_smul]

/-! ### Phase-sum approximation `\hat{U}`, truncation `\widetilde{U}`, and select unitaries -/

/-- Phase-approximated `q`-th order PMR term using `\hat{e}_K` (Section 3.2, Eq. `eq:Uod-hat`). -/
noncomputable def approxTerm (H : PMRHamiltonian ι M) (K : ℕ) (Δt : ℝ)
    (q : ℕ) (idx : Fin q → Fin M) : Matrix ι ι ℂ :=
  permMatrix (H.permWord idx) *
    Matrix.diagonal fun z ↦ H.hoppingProd idx z * expDividedDiffApprox K Δt (H.energyPath idx z)

theorem approxTerm_eq_mul_diagonal (H : PMRHamiltonian ι M) (K : ℕ) (Δt : ℝ)
    (q : ℕ) (idx : Fin q → Fin M) :
    H.approxTerm K Δt q idx =
      permMatrix (H.permWord idx) *
        Matrix.diagonal fun z ↦
          H.hoppingProd idx z * expDividedDiffApprox K Δt (H.energyPath idx z) := by
  rfl

/-- The phase-sum approximated evolution operator `\hat{U}` (Section 3.2, Eq. `eq:Uod-hat`). -/
noncomputable def approxEvolution (H : PMRHamiltonian ι M) (K : ℕ) (Δt : ℝ) : Matrix ι ι ℂ :=
  ∑' q : ℕ, ∑ idx : Fin q → Fin M, H.approxTerm K Δt q idx

/-- The order-`Q` truncated phase-sum operator `\widetilde{U}` (Section 3.2, Eq. `eq:Uod-hat2`). -/
noncomputable def truncEvolution (H : PMRHamiltonian ι M) (Q K : ℕ) (Δt : ℝ) : Matrix ι ι ℂ :=
  ∑ q ∈ Finset.range (Q + 1), ∑ idx : Fin q → Fin M, H.approxTerm K Δt q idx

theorem truncEvolution_eq_sum (H : PMRHamiltonian ι M) (Q K : ℕ) (Δt : ℝ) :
    H.truncEvolution Q K Δt =
      ∑ q ∈ Finset.range (Q + 1), ∑ idx : Fin q → Fin M, H.approxTerm K Δt q idx := by
  rfl

/-- Single interleaved step unitary `U_{(i, α)} = (-i) e^{-i δ α D_0} P_i` (Section 3.3.2,
Eq. `eq:Uik`). -/
noncomputable def stepUnitary (H : PMRHamiltonian ι M) (δ : ℝ) (i : Fin M) (α : ℝ) :
    Matrix ι ι ℂ :=
  (-Complex.I) •
    (Matrix.diagonal (fun z ↦ Complex.exp (-Complex.I * (δ : ℂ) * (α : ℂ) * (H.diag0 z : ℂ))) *
      permMatrix (H.perm i))

theorem stepUnitary_mem_unitaryGroup (H : PMRHamiltonian ι M) (δ : ℝ) (i : Fin M) (α : ℝ) :
    H.stepUnitary δ i α ∈ Matrix.unitaryGroup ι ℂ := by
  unfold stepUnitary
  have h1 : (-Complex.I) • (1 : Matrix ι ι ℂ) ∈ Matrix.unitaryGroup ι ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
      RCLike.star_def, map_neg, Complex.conj_I, neg_neg]
    have : Complex.I * -Complex.I = 1 := by simp [Complex.I_mul_I]
    rw [this, one_smul]
  have h2 : Matrix.diagonal
      (fun z ↦ Complex.exp (-Complex.I * (δ : ℂ) * (α : ℂ) * (H.diag0 z : ℂ))) ∈
      Matrix.unitaryGroup ι ℂ := by
    have hfn : (fun z ↦ Complex.exp (-Complex.I * (δ : ℂ) * (α : ℂ) * (H.diag0 z : ℂ))) =
        (fun z ↦ Complex.exp (Complex.I * ((-(δ * α * H.diag0 z) : ℝ) : ℂ))) := by
      ext z; congr 1; push_cast; ring
    rw [hfn]
    exact diagonal_exp_mem_unitaryGroup _
  have h3 := permMatrix_mem_unitaryGroup (H.perm i)
  have hmul : (-Complex.I) • (Matrix.diagonal
      (fun z ↦ Complex.exp (-Complex.I * (δ : ℂ) * (α : ℂ) * (H.diag0 z : ℂ))) *
      permMatrix (H.perm i)) =
      ((-Complex.I) • (1 : Matrix ι ι ℂ)) *
        (Matrix.diagonal (fun z ↦ Complex.exp (-Complex.I * (δ : ℂ) * (α : ℂ) * (H.diag0 z : ℂ))) *
          permMatrix (H.perm i)) := by
    rw [Matrix.smul_mul, Matrix.one_mul]
  rw [hmul]
  exact Submonoid.mul_mem _ h1 (Submonoid.mul_mem _ h2 h3)

/-- Select unitary `V_{(i, k)} = (-i)^q P_i ∑_z e^{-i (Δt/K) ∑_s \alpha_s E_{z_s}} |z⟩⟨z|`
(Section 3.2, Eq. `eq:V`). -/
noncomputable def selectUnitary (H : PMRHamiltonian ι M) (K : ℕ) (Δt : ℝ)
    {q : ℕ} (idx : Fin q → Fin M) (k : Fin q → Fin K) : Matrix ι ι ℂ :=
  (-Complex.I) ^ q •
    (permMatrix (H.permWord idx) *
      Matrix.diagonal fun z ↦
        Complex.exp (-Complex.I * ((Δt / K : ℝ) : ℂ) *
          ((∑ s : Fin (q + 1), phaseWeight k s * H.energyPath idx z s : ℝ) : ℂ)))

theorem selectUnitary_eq_smul (H : PMRHamiltonian ι M) (K : ℕ) (Δt : ℝ)
    {q : ℕ} (idx : Fin q → Fin M) (k : Fin q → Fin K) :
    H.selectUnitary K Δt idx k =
      (-Complex.I) ^ q •
        (permMatrix (H.permWord idx) *
          Matrix.diagonal fun z ↦
            Complex.exp (-Complex.I * ((Δt / K : ℝ) : ℂ) *
              ((∑ s : Fin (q + 1), phaseWeight k s * H.energyPath idx z s : ℝ) : ℂ))) := by
  rfl

theorem selectUnitary_mem_unitaryGroup (H : PMRHamiltonian ι M) (K : ℕ) (Δt : ℝ)
    {q : ℕ} (idx : Fin q → Fin M) (k : Fin q → Fin K) :
    H.selectUnitary K Δt idx k ∈ Matrix.unitaryGroup ι ℂ := by
  unfold selectUnitary
  have h1 : ((-Complex.I) ^ q) • (1 : Matrix ι ι ℂ) ∈ Matrix.unitaryGroup ι ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
      RCLike.star_def, map_pow, map_neg, Complex.conj_I, neg_neg, ← mul_pow]
    have : Complex.I * -Complex.I = 1 := by simp [Complex.I_mul_I]
    rw [this, one_pow, one_smul]
  have h2 := permMatrix_mem_unitaryGroup (H.permWord idx)
  have h3 : Matrix.diagonal (fun z ↦
      Complex.exp (-Complex.I * ((Δt / K : ℝ) : ℂ) *
        ((∑ s : Fin (q + 1), phaseWeight k s * H.energyPath idx z s : ℝ) : ℂ))) ∈
      Matrix.unitaryGroup ι ℂ := by
    have hfn : (fun z ↦ Complex.exp (-Complex.I * ((Δt / K : ℝ) : ℂ) *
          ((∑ s : Fin (q + 1), phaseWeight k s * H.energyPath idx z s : ℝ) : ℂ))) =
        (fun z ↦ Complex.exp (Complex.I *
          ((-(Δt / K * ∑ s : Fin (q + 1), phaseWeight k s * H.energyPath idx z s) : ℝ) : ℂ))) := by
      ext z; congr 1; push_cast; ring
    rw [hfn]
    exact diagonal_exp_mem_unitaryGroup _
  have hmul : ((-Complex.I) ^ q) • (permMatrix (H.permWord idx) *
        Matrix.diagonal fun z ↦
          Complex.exp (-Complex.I * ((Δt / K : ℝ) : ℂ) *
            ((∑ s : Fin (q + 1), phaseWeight k s * H.energyPath idx z s : ℝ) : ℂ))) =
      (((-Complex.I) ^ q) • (1 : Matrix ι ι ℂ)) * (permMatrix (H.permWord idx) *
        Matrix.diagonal fun z ↦
          Complex.exp (-Complex.I * ((Δt / K : ℝ) : ℂ) *
            ((∑ s : Fin (q + 1), phaseWeight k s * H.energyPath idx z s : ℝ) : ℂ))) := by
    rw [Matrix.smul_mul, Matrix.one_mul]
  rw [hmul]
  exact Submonoid.mul_mem _ h1 (Submonoid.mul_mem _ h2 h3)

/-- Ordered product `U_{(i_q, α_q)} ⋯ U_{(i_1, α_1)}` of interleaved step unitaries
(Section 3.3.2, Eq. (24)). -/
noncomputable def interleavedProd (H : PMRHamiltonian ι M) (δ : ℝ) :
    {q : ℕ} → (Fin q → Fin M) → (Fin q → ℝ) → Matrix ι ι ℂ
  | 0, _, _ => 1
  | _ + 1, idx, α =>
      H.interleavedProd δ (idx ∘ Fin.succ) (α ∘ Fin.succ) * H.stepUnitary δ (idx 0) (α 0)

/-- **Interleaved CNOT/phase factorization of `V_{({\bf i}_q, {\bf k}_q)}`** (Section 3.3.2,
Eqs. `eq:Uik`–(25)):
`U_{(i_q, {\bf k}_q)} ⋯ U_{(i_1, {\bf k}_q)} e^{-i δ \alpha_0 D_0} = V_{({\bf i}_q, {\bf k}_q)}`. -/
theorem selectUnitary_eq_interleaved_prod (H : PMRHamiltonian ι M) (K : ℕ) (Δt : ℝ)
    {q : ℕ} (idx : Fin q → Fin M) (k : Fin q → Fin K) :
    H.interleavedProd (Δt / K) idx (fun s : Fin q ↦ phaseWeight k s.succ) *
        Matrix.diagonal (fun z ↦
          Complex.exp (-Complex.I * ((Δt / K : ℝ) : ℂ) *
            (phaseWeight k 0 : ℂ) * (H.diag0 z : ℂ))) =
      H.selectUnitary K Δt idx k := by
  suffices hgen : ∀ (m : ℕ) (idx : Fin m → Fin M) (α : Fin (m + 1) → ℝ) (δ : ℝ),
      H.interleavedProd δ idx (α ∘ Fin.succ) *
          Matrix.diagonal (fun z ↦
            Complex.exp (-Complex.I * (δ : ℂ) * (α 0 : ℂ) * (H.diag0 z : ℂ))) =
        (-Complex.I) ^ m •
          (permMatrix (H.permWord idx) *
            Matrix.diagonal fun z ↦
              Complex.exp (-Complex.I * (δ : ℂ) *
                ((∑ s : Fin (m + 1), α s * H.energyPath idx z s : ℝ) : ℂ))) by
    exact hgen q idx (phaseWeight k) (Δt / K)
  intro m
  induction m with
  | zero =>
    intro idx α δ
    simp only [interleavedProd, Matrix.one_mul, pow_zero, one_smul, permWord_zero, permMatrix_one]
    congr 1; ext z
    rw [show (∑ s : Fin (0 + 1), α s * H.energyPath idx z s) = α 0 * H.diag0 z by
      rw [Fin.sum_univ_one, energyPath_zero]]
    congr 1; push_cast; ring
  | succ m ih =>
    intro idx α δ
    dsimp only [interleavedProd]
    unfold stepUnitary
    rw [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc,
      Matrix.mul_assoc (H.interleavedProd δ _ _), ← Matrix.mul_assoc (H.interleavedProd δ _ _)]
    have hih := ih (idx ∘ Fin.succ) (α ∘ Fin.succ) δ
    -- `hih` gives `interleavedProd δ (idx ∘ succ) (α ∘ succ ∘ succ) * diag(α 1) = ...`
    have hcomp : (α ∘ Fin.succ) ∘ Fin.succ = (α ∘ Fin.succ) ∘ Fin.succ := rfl
    rw [Matrix.mul_assoc (H.interleavedProd δ _ _), ← Matrix.mul_assoc (H.interleavedProd δ _ _)]
    calc
      (-Complex.I) •
          ((H.interleavedProd δ (idx ∘ Fin.succ) ((α ∘ Fin.succ) ∘ Fin.succ) *
            Matrix.diagonal (fun z ↦
              Complex.exp (-Complex.I * (δ : ℂ) * ((α ∘ Fin.succ) 0 : ℂ) * (H.diag0 z : ℂ)))) *
          permMatrix (H.perm (idx 0)) *
          Matrix.diagonal (fun z ↦
            Complex.exp (-Complex.I * (δ : ℂ) * (α 0 : ℂ) * (H.diag0 z : ℂ))))
        = (-Complex.I) •
            (((-Complex.I) ^ m •
              (permMatrix (H.permWord (idx ∘ Fin.succ)) *
                Matrix.diagonal fun z ↦
                  Complex.exp (-Complex.I * (δ : ℂ) *
                    ((∑ s : Fin (m + 1), (α ∘ Fin.succ) s *
                      H.energyPath (idx ∘ Fin.succ) z s : ℝ) : ℂ)))) *
            permMatrix (H.perm (idx 0)) *
            Matrix.diagonal (fun z ↦
              Complex.exp (-Complex.I * (δ : ℂ) * (α 0 : ℂ) * (H.diag0 z : ℂ)))) := by
          rw [hih]
      _ = (-Complex.I) ^ (m + 1) •
            (permMatrix (H.permWord idx) *
              Matrix.diagonal fun z ↦
                Complex.exp (-Complex.I * (δ : ℂ) *
                  ((∑ s : Fin (m + 2), α s * H.energyPath idx z s : ℝ) : ℂ))) := by
          rw [Matrix.smul_mul, Matrix.smul_mul, smul_smul, ← pow_succ',
            Matrix.mul_assoc (permMatrix _), diagonal_mul_permMatrix,
            ← Matrix.mul_assoc (permMatrix _), ← permMatrix_mul]
          congr 1
          change permMatrix (H.permWord idx) * _ * _ = _
          rw [Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
          congr 1
          ext y z
          simp only [Matrix.diagonal_apply]
          split_ifs with hyz
          · subst hyz
            rw [← Complex.exp_add]
            congr 1
            have hcons : Fin.cons (idx 0) (idx ∘ Fin.succ) = idx := by
              ext j; refine Fin.cases ?_ ?_ j <;> simp
            have htail : ∀ s : Fin (m + 1),
                H.energyPath (idx ∘ Fin.succ) (H.perm (idx 0) y) s =
                  H.energyPath idx y s.succ := by
              intro s
              have := congrFun (H.energyPath_cons_succ (idx 0) (idx ∘ Fin.succ) y) s
              rw [hcons] at this
              exact this.symm
            have hsum_eq :
                (∑ s : Fin (m + 1),
                  (α ∘ Fin.succ) s * H.energyPath (idx ∘ Fin.succ) (H.perm (idx 0) y) s) =
                ∑ s : Fin (m + 1), α s.succ * H.energyPath idx y s.succ :=
              Finset.sum_congr rfl fun s _ ↦ by simp only [Function.comp_apply, htail]
            have hsum_full :
                (∑ s : Fin (m + 2), α s * H.energyPath idx y s) =
                α 0 * H.diag0 y + ∑ s : Fin (m + 1), α s.succ * H.energyPath idx y s.succ := by
              rw [Fin.sum_univ_succ, H.energyPath_zero idx y]
            rw [hsum_eq, hsum_full]
            push_cast; ring
          · rfl

/-- Exact LCU expansion of `approxTerm` in terms of `selectUnitary` when `d_i(z) = Γ_i`
is `z`-independent (Section 3.2, Eq. `eq:Uod-hat`). -/
theorem approxTerm_eq_sum_selectUnitary (H : PMRHamiltonian ι M) (K : ℕ) (Δt : ℝ)
    (hconst : ∀ (i : Fin M) (z : ι), H.diagOff i z = (H.gamma i : ℂ))
    (q : ℕ) (idx : Fin q → Fin M) :
    H.approxTerm K Δt q idx =
      (((Δt / K : ℝ) : ℂ) ^ q / (q.factorial : ℂ) * (H.gammaProd idx : ℂ)) •
        ∑ k : Fin q → Fin K, H.selectUnitary K Δt idx k := by
  have hhop (z : ι) : H.hoppingProd idx z = (H.gammaProd idx : ℂ) := by
    unfold hoppingProd gammaProd
    rw [Complex.ofReal_prod]
    exact Finset.prod_congr rfl fun j _ ↦ hconst (idx j) _
  unfold approxTerm selectUnitary
  rw [← Finset.smul_sum, smul_smul, ← Finset.mul_sum, ← Matrix.mul_smul]
  congr 1
  ext y z
  rw [Matrix.smul_apply, Matrix.sum_apply, Matrix.diagonal_apply, smul_eq_mul]
  split_ifs with hyz
  · subst hyz
    simp only [hhop, expDividedDiffApprox_eq_phase_sum, Matrix.diagonal_apply, ↓reduceIte, mul_pow]
    ring
  · simp [hyz]

/-! ### Sharp unconditional operator-norm error bounds (Section 3.4, Eqs. (28)–(29)) -/

/-- Spectral norm bound on each exact PMR term: `‖pmrTerm Δt q idx‖ ≤ Γ_{{\bf i}_q} |Δt|^q / q!`. -/
theorem l2_opNorm_pmrTerm_le (H : PMRHamiltonian ι M) (Δt : ℝ) (q : ℕ) (idx : Fin q → Fin M) :
    ‖H.pmrTerm Δt q idx‖ ≤ H.gammaProd idx * (|Δt| ^ q / (q.factorial : ℝ)) := by
  unfold pmrTerm
  rw [l2_opNorm_unitary_mul (permMatrix_mem_unitaryGroup _), Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg
    (mul_nonneg (H.gammaProd_nonneg idx) (by positivity))).mpr fun z ↦ ?_
  rw [norm_mul]
  exact mul_le_mul (H.norm_hoppingProd_le idx z) (norm_expDividedDiff_le Δt _)
    (norm_nonneg _) (H.gammaProd_nonneg idx)

/-- Spectral norm bound on each phase-approximated PMR term (`K ≥ 1`):
`‖approxTerm K Δt q idx‖ ≤ Γ_{{\bf i}_q} |Δt|^q / q!`. -/
theorem l2_opNorm_approxTerm_le (H : PMRHamiltonian ι M) {K : ℕ} (hK : 0 < K) (Δt : ℝ)
    (q : ℕ) (idx : Fin q → Fin M) :
    ‖H.approxTerm K Δt q idx‖ ≤ H.gammaProd idx * (|Δt| ^ q / (q.factorial : ℝ)) := by
  unfold approxTerm
  rw [l2_opNorm_unitary_mul (permMatrix_mem_unitaryGroup _), Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg
    (mul_nonneg (H.gammaProd_nonneg idx) (by positivity))).mpr fun z ↦ ?_
  rw [norm_mul]
  exact mul_le_mul (H.norm_hoppingProd_le idx z) (norm_expDividedDiffApprox_le hK Δt _)
    (norm_nonneg _) (H.gammaProd_nonneg idx)

theorem summable_approxTerm_sum (H : PMRHamiltonian ι M) {K : ℕ} (hK : 0 < K) (Δt : ℝ) :
    Summable fun q : ℕ ↦ ∑ idx : Fin q → Fin M, H.approxTerm K Δt q idx := by
  refine Summable.of_norm ?_
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun q ↦ ?_)
    (Real.summable_pow_div_factorial (H.offDiagNorm * |Δt|))
  calc
    ‖∑ idx : Fin q → Fin M, H.approxTerm K Δt q idx‖
      ≤ ∑ idx : Fin q → Fin M, ‖H.approxTerm K Δt q idx‖ := norm_sum_le _ _
    _ ≤ ∑ idx : Fin q → Fin M, H.gammaProd idx * (|Δt| ^ q / (q.factorial : ℝ)) :=
        Finset.sum_le_sum fun idx _ ↦ H.l2_opNorm_approxTerm_le hK Δt q idx
    _ = (H.offDiagNorm * |Δt|) ^ q / (q.factorial : ℝ) := by
        rw [← Finset.sum_mul, H.sum_gammaProd, mul_pow, mul_div_assoc]

theorem hasSum_approxEvolution (H : PMRHamiltonian ι M) {K : ℕ} (hK : 0 < K) (Δt : ℝ) :
    HasSum (fun q : ℕ ↦ ∑ idx : Fin q → Fin M, H.approxTerm K Δt q idx)
      (H.approxEvolution K Δt) :=
  (H.summable_approxTerm_sum hK Δt).hasSum

/-- **Sharp unconditional spectral error bound for `\hat{U} - U(Δt)`** (general `Δt`, `K ≥ 1`,
and arbitrary `z`-dependent hopping `D_i`):
if every single hop changes the diagonal energy by at most `ΔE`, then
`‖\hat{U} - U(Δt)‖ ≤ (Γ |Δt| e^{Γ |Δt|} / 24) (Δt ΔE / K)^2`. -/
theorem l2_opNorm_approxEvolution_sub_timeEvolution_le (H : PMRHamiltonian ι M)
    {K : ℕ} (hK : 0 < K) (Δt : ℝ) {ΔE : ℝ}
    (hΔE : ∀ (i : Fin M) (z : ι), |H.diag0 (H.perm i z) - H.diag0 z| ≤ ΔE) :
    ‖H.approxEvolution K Δt - H.timeEvolution Δt‖ ≤
      (H.offDiagNorm * |Δt| * Real.exp (H.offDiagNorm * |Δt|) / 24) *
        (Δt * ΔE / (K : ℝ)) ^ 2 := by
  have hhas : HasSum
      (fun q : ℕ ↦
        (∑ idx : Fin q → Fin M, H.approxTerm K Δt q idx) -
          (∑ idx : Fin q → Fin M, H.pmrTerm Δt q idx))
      (H.approxEvolution K Δt - H.timeEvolution Δt) :=
    (H.hasSum_approxEvolution hK Δt).sub (H.hasSum_pmrExpansion Δt)
  set C : ℝ := (Δt * ΔE / (2 * (K : ℝ))) ^ 2 / 6
  have hC : 0 ≤ C := by positivity
  have hq_bound (q : ℕ) :
      ‖(∑ idx : Fin q → Fin M, H.approxTerm K Δt q idx) -
          (∑ idx : Fin q → Fin M, H.pmrTerm Δt q idx)‖ ≤
      ((H.offDiagNorm * |Δt|) ^ q / (q.factorial : ℝ)) * ((q : ℝ) * C) := by
    rw [← Finset.sum_sub_distrib]
    calc
      ‖∑ idx : Fin q → Fin M, (H.approxTerm K Δt q idx - H.pmrTerm Δt q idx)‖
        ≤ ∑ idx : Fin q → Fin M, ‖H.approxTerm K Δt q idx - H.pmrTerm Δt q idx‖ :=
          norm_sum_le _ _
      _ ≤ ∑ idx : Fin q → Fin M,
            H.gammaProd idx * (|Δt| ^ q / (q.factorial : ℝ) * ((q : ℝ) * C)) := by
          refine Finset.sum_le_sum fun idx _ ↦ ?_
          rw [norm_sub_rev]
          unfold pmrTerm approxTerm
          rw [← Matrix.mul_sub]
          have hdiag_sub :
              (Matrix.diagonal fun z ↦
                H.hoppingProd idx z * expDividedDiff Δt (H.energyPath idx z)) -
              (Matrix.diagonal fun z ↦
                H.hoppingProd idx z * expDividedDiffApprox K Δt (H.energyPath idx z)) =
              Matrix.diagonal fun z ↦
                H.hoppingProd idx z *
                  (expDividedDiff Δt (H.energyPath idx z) -
                    expDividedDiffApprox K Δt (H.energyPath idx z)) := by
            ext y z
            simp only [Matrix.sub_apply, Matrix.diagonal_apply]
            split_ifs with hyz
            · ring
            · simp
          rw [hdiag_sub, l2_opNorm_unitary_mul (permMatrix_mem_unitaryGroup _),
            Matrix.l2_opNorm_diagonal]
          refine (pi_norm_le_iff_of_nonneg
            (mul_nonneg (H.gammaProd_nonneg idx) (by positivity))).mpr fun z ↦ ?_
          rw [norm_mul]
          have hstep : ∀ j : Fin q,
              |H.energyPath idx z j.succ - H.energyPath idx z j.castSucc| ≤ ΔE := fun j ↦ by
            simp only [energyPath, H.statePath_step]
            exact hΔE (idx j) (H.statePath idx z j.castSucc)
          have herr := norm_expDividedDiff_sub_approx_le hK Δt hstep
          refine mul_le_mul (H.norm_hoppingProd_le idx z) ?_
            (norm_nonneg _) (H.gammaProd_nonneg idx)
          refine herr.trans_eq ?_
          dsimp only [C]; ring
      _ = ((H.offDiagNorm * |Δt|) ^ q / (q.factorial : ℝ)) * ((q : ℝ) * C) := by
          rw [← Finset.sum_mul, H.sum_gammaProd, mul_pow]; ring
  -- Sum `∑_{q=0}^∞ (x^q / q!) * (q * C) = x * e^x * C`
  set x : ℝ := H.offDiagNorm * |Δt|
  have hsum_rhs :
      HasSum (fun q : ℕ ↦ (x ^ q / (q.factorial : ℝ)) * ((q : ℝ) * C))
        (x * Real.exp x * C) := by
    have hshift :
        HasSum (fun m : ℕ ↦ (x ^ (m + 1) / ((m + 1).factorial : ℝ)) * (((m + 1 : ℕ) : ℝ) * C))
          (x * Real.exp x * C) := by
      have hexp := (Real.exp_eq_exp_ℝ ▸ NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) x)
      have hscaled := (hexp.mul_left x).mul_right C
      refine hscaled.congr_fun fun m ↦ ?_
      simp only [smul_eq_mul]
      rw [Nat.factorial_succ, pow_succ']
      have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      push_cast
      field_simp [hm1, hmf]
    have h0 : (x ^ 0 / ((0 : ℕ).factorial : ℝ)) * (((0 : ℕ) : ℝ) * C) = 0 := by simp
    rw [← zero_add (x * Real.exp x * C), ← h0]
    exact hasSum_nat_add_iff' 1 |>.mp (by simpa using hshift)
  have hnorm_le : ‖H.approxEvolution K Δt - H.timeEvolution Δt‖ ≤ x * Real.exp x * C := by
    have hsum_n : Summable fun q : ℕ ↦
        ‖(∑ idx : Fin q → Fin M, H.approxTerm K Δt q idx) -
          (∑ idx : Fin q → Fin M, H.pmrTerm Δt q idx)‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hq_bound hsum_rhs.summable
    calc
      ‖H.approxEvolution K Δt - H.timeEvolution Δt‖
        = ‖∑' q : ℕ, ((∑ idx : Fin q → Fin M, H.approxTerm K Δt q idx) -
            (∑ idx : Fin q → Fin M, H.pmrTerm Δt q idx))‖ := by rw [hhas.tsum_eq]
      _ ≤ ∑' q : ℕ, ‖(∑ idx : Fin q → Fin M, H.approxTerm K Δt q idx) -
            (∑ idx : Fin q → Fin M, H.pmrTerm Δt q idx)‖ :=
          norm_tsum_le_tsum_norm hsum_n
      _ ≤ ∑' q : ℕ, (x ^ q / (q.factorial : ℝ)) * ((q : ℝ) * C) :=
          Summable.tsum_le_tsum hq_bound hsum_n hsum_rhs.summable
      _ = x * Real.exp x * C := hsum_rhs.tsum_eq
  refine hnorm_le.trans_eq ?_
  dsimp only [x, C]; ring

/-- **Headline spectral error bound at `Γ Δt = ln 2`** (Section 3.4, Eq. (29)):
at the optimal short-time step `Δt = ln 2 / Γ`,
`‖\hat{U} - U(Δt)‖ ≤ (ln 2 / 12) (Δt ΔE / K)^2 ≤ (1 / 2) (Δt ΔE / K)^2`. -/
theorem l2_opNorm_approxEvolution_sub_timeEvolution_le_ln2 (H : PMRHamiltonian ι M)
    {K : ℕ} (hK : 0 < K) {Δt ΔE : ℝ} (hΔt : 0 ≤ Δt)
    (hstep : H.offDiagNorm * Δt = Real.log 2)
    (hΔE : ∀ (i : Fin M) (z : ι), |H.diag0 (H.perm i z) - H.diag0 z| ≤ ΔE) :
    ‖H.approxEvolution K Δt - H.timeEvolution Δt‖ ≤
        (Real.log 2 / 12) * (Δt * ΔE / (K : ℝ)) ^ 2 ∧
      ‖H.approxEvolution K Δt - H.timeEvolution Δt‖ ≤
        (1 / 2) * (Δt * ΔE / (K : ℝ)) ^ 2 := by
  have hmain := H.l2_opNorm_approxEvolution_sub_timeEvolution_le hK Δt hΔE
  rw [abs_of_nonneg hΔt, hstep, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hmain
  have h1 : ‖H.approxEvolution K Δt - H.timeEvolution Δt‖ ≤
      (Real.log 2 / 12) * (Δt * ΔE / (K : ℝ)) ^ 2 := by
    refine hmain.trans_eq ?_; ring
  have hlog2 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    linarith
  have h2 : ‖H.approxEvolution K Δt - H.timeEvolution Δt‖ ≤
      (1 / 2) * (Δt * ΔE / (K : ℝ)) ^ 2 := by
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    linarith
  exact ⟨h1, h2⟩

/-- **Truncation error bound** (Section 3.4):
`‖\widetilde{U} - \hat{U}‖ ≤ e^{Γ |Δt|} - ∑_{q=0}^Q (Γ |Δt|)^q / q!`. -/
theorem l2_opNorm_truncEvolution_sub_approxEvolution_le (H : PMRHamiltonian ι M)
    (Q : ℕ) {K : ℕ} (hK : 0 < K) (Δt : ℝ) :
    ‖H.truncEvolution Q K Δt - H.approxEvolution K Δt‖ ≤
      Real.exp (H.offDiagNorm * |Δt|) -
        ∑ q ∈ Finset.range (Q + 1), (H.offDiagNorm * |Δt|) ^ q / (q.factorial : ℝ) := by
  set f : ℕ → Matrix ι ι ℂ := fun q ↦ ∑ idx : Fin q → Fin M, H.approxTerm K Δt q idx
  have hf_sum : Summable f := H.summable_approxTerm_sum hK Δt
  have htail : H.approxEvolution K Δt - H.truncEvolution Q K Δt =
      ∑' q : ℕ, f (q + (Q + 1)) := by
    unfold approxEvolution truncEvolution
    have hsplit := hf_sum.sum_add_tsum_nat_add (Q + 1)
    exact (eq_sub_of_add_eq' hsplit).symm
  rw [norm_sub_rev, htail]
  set x : ℝ := H.offDiagNorm * |Δt|
  have hterm (q : ℕ) : ‖f q‖ ≤ x ^ q / (q.factorial : ℝ) := by
    calc
      ‖f q‖ ≤ ∑ idx : Fin q → Fin M, ‖H.approxTerm K Δt q idx‖ := norm_sum_le _ _
      _ ≤ ∑ idx : Fin q → Fin M, H.gammaProd idx * (|Δt| ^ q / (q.factorial : ℝ)) :=
          Finset.sum_le_sum fun idx _ ↦ H.l2_opNorm_approxTerm_le hK Δt q idx
      _ = x ^ q / (q.factorial : ℝ) := by
          rw [← Finset.sum_mul, H.sum_gammaProd, mul_pow, mul_div_assoc]
  have hsum_exp : HasSum (fun q : ℕ ↦ x ^ q / (q.factorial : ℝ)) (Real.exp x) := by
    have := (Real.exp_eq_exp_ℝ ▸ NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) x)
    refine this.congr_fun fun q ↦ ?_
    simp [smul_eq_mul, div_eq_inv_mul]
  have hsum_exp_shift :
      HasSum (fun q : ℕ ↦ x ^ (q + (Q + 1)) / ((q + (Q + 1)).factorial : ℝ))
        (Real.exp x - ∑ q ∈ Finset.range (Q + 1), x ^ q / (q.factorial : ℝ)) := by
    have hsplit := hsum_exp.summable.sum_add_tsum_nat_add (Q + 1)
    rw [hsum_exp.tsum_eq] at hsplit
    have hs : HasSum (fun q : ℕ ↦ x ^ (q + (Q + 1)) / ((q + (Q + 1)).factorial : ℝ))
        (∑' q : ℕ, x ^ (q + (Q + 1)) / ((q + (Q + 1)).factorial : ℝ)) :=
      (hsum_exp.summable.comp_injective (add_left_injective (Q + 1))).hasSum
    rwa [eq_sub_of_add_eq' hsplit] at hs
  have hnorm_sum : Summable fun q : ℕ ↦ ‖f (q + (Q + 1))‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun q ↦ hterm _) hsum_exp_shift.summable
  calc
    ‖∑' q : ℕ, f (q + (Q + 1))‖
      ≤ ∑' q : ℕ, ‖f (q + (Q + 1))‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' q : ℕ, x ^ (q + (Q + 1)) / ((q + (Q + 1)).factorial : ℝ) :=
        Summable.tsum_le_tsum (fun q ↦ hterm _) hnorm_sum hsum_exp_shift.summable
    _ = Real.exp x - ∑ q ∈ Finset.range (Q + 1), x ^ q / (q.factorial : ℝ) :=
        hsum_exp_shift.tsum_eq

/-- Combined single-step spectral error bound for `\widetilde{U} - U(Δt)` at `Γ Δt = ln 2`
(Section 3.4). -/
theorem l2_opNorm_truncEvolution_sub_timeEvolution_le_ln2 (H : PMRHamiltonian ι M)
    (Q : ℕ) {K : ℕ} (hK : 0 < K) {Δt ΔE : ℝ} (hΔt : 0 ≤ Δt)
    (hstep : H.offDiagNorm * Δt = Real.log 2)
    (hΔE : ∀ (i : Fin M) (z : ι), |H.diag0 (H.perm i z) - H.diag0 z| ≤ ΔE) :
    ‖H.truncEvolution Q K Δt - H.timeEvolution Δt‖ ≤
      (2 - ∑ q ∈ Finset.range (Q + 1), (Real.log 2) ^ q / (q.factorial : ℝ)) +
        (1 / 2) * (Δt * ΔE / (K : ℝ)) ^ 2 := by
  have htri : H.truncEvolution Q K Δt - H.timeEvolution Δt =
      (H.truncEvolution Q K Δt - H.approxEvolution K Δt) +
        (H.approxEvolution K Δt - H.timeEvolution Δt) := by abel
  rw [htri]
  have h1 := H.l2_opNorm_truncEvolution_sub_approxEvolution_le Q hK Δt
  rw [abs_of_nonneg hΔt, hstep, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at h1
  have h2 := (H.l2_opNorm_approxEvolution_sub_timeEvolution_le_ln2 hK hΔt hstep hΔE).2
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

/-! ### Near-optimal precision scaling of `Q` and `K = 2^κ` (Section 3.4) -/

/-- Elementary exponential tail bound: for `0 ≤ x ≤ 1`,
`e^x - ∑_{q=0}^Q x^q / q! ≤ 2 * x^{Q+1} / (Q+1)!`. -/
theorem exp_tail_le_two_mul_next {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (Q : ℕ) :
    Real.exp x - ∑ q ∈ Finset.range (Q + 1), x ^ q / (q.factorial : ℝ) ≤
      2 * (x ^ (Q + 1) / ((Q + 1).factorial : ℝ)) := by
  have hsum_exp : HasSum (fun q : ℕ ↦ x ^ q / (q.factorial : ℝ)) (Real.exp x) := by
    have := (Real.exp_eq_exp_ℝ ▸ NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) x)
    refine this.congr_fun fun q ↦ ?_
    simp [smul_eq_mul, div_eq_inv_mul]
  have hsplit := hsum_exp.summable.sum_add_tsum_nat_add (Q + 1)
  rw [hsum_exp.tsum_eq] at hsplit
  rw [← eq_sub_of_add_eq' hsplit]
  have hgeom : HasSum (fun j : ℕ ↦ (x ^ (Q + 1) / ((Q + 1).factorial : ℝ)) * (1 / 2 : ℝ) ^ j)
      (2 * (x ^ (Q + 1) / ((Q + 1).factorial : ℝ))) := by
    have hg := hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    have hmul := hg.mul_left (x ^ (Q + 1) / ((Q + 1).factorial : ℝ))
    have hval : (x ^ (Q + 1) / ((Q + 1).factorial : ℝ)) * (1 - 1 / 2 : ℝ)⁻¹ =
        2 * (x ^ (Q + 1) / ((Q + 1).factorial : ℝ)) := by norm_num; ring
    rwa [hval] at hmul
  have hterm (j : ℕ) :
      x ^ (j + (Q + 1)) / ((j + (Q + 1)).factorial : ℝ) ≤
        (x ^ (Q + 1) / ((Q + 1).factorial : ℝ)) * (1 / 2 : ℝ) ^ j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hstep : x ^ (j + 1 + (Q + 1)) / ((j + 1 + (Q + 1)).factorial : ℝ) =
          (x ^ (j + (Q + 1)) / ((j + (Q + 1)).factorial : ℝ)) *
            (x / ((j + (Q + 1) + 1 : ℕ) : ℝ)) := by
        have hadd : j + 1 + (Q + 1) = (j + (Q + 1)) + 1 := by omega
        rw [hadd, pow_succ, Nat.factorial_succ]
        have hf : ((j + (Q + 1)).factorial : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have h1 : (((j + (Q + 1) + 1 : ℕ) : ℝ)) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
        push_cast at h1 ⊢
        field_simp [hf, h1]
      rw [hstep, pow_succ]
      have hdiv : x / ((j + (Q + 1) + 1 : ℕ) : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have hge2 : (2 : ℝ) ≤ ((j + (Q + 1) + 1 : ℕ) : ℝ) := by
          exact_mod_cast (show 2 ≤ j + (Q + 1) + 1 by omega)
        nlinarith
      calc
        x ^ (j + (Q + 1)) / ((j + (Q + 1)).factorial : ℝ) * (x / ((j + (Q + 1) + 1 : ℕ) : ℝ))
          ≤ ((x ^ (Q + 1) / ((Q + 1).factorial : ℝ)) * (1 / 2 : ℝ) ^ j) * (1 / 2 : ℝ) :=
            mul_le_mul ih hdiv (by positivity) (by positivity)
        _ = (x ^ (Q + 1) / ((Q + 1).factorial : ℝ)) * ((1 / 2 : ℝ) ^ j * (1 / 2 : ℝ)) := by ring
  have hsum_l := hsum_exp.summable.comp_injective (add_left_injective (Q + 1))
  calc
    ∑' j : ℕ, x ^ (j + (Q + 1)) / ((j + (Q + 1)).factorial : ℝ)
      ≤ ∑' j : ℕ, (x ^ (Q + 1) / ((Q + 1).factorial : ℝ)) * (1 / 2 : ℝ) ^ j :=
        Summable.tsum_le_tsum hterm hsum_l hgeom.summable
    _ = 2 * (x ^ (Q + 1) / ((Q + 1).factorial : ℝ)) := hgeom.tsum_eq

/-- Elementary lower bound `(2 k)! ≥ k ^ k` for all `k : ℕ`. -/
private theorem pow_le_factorial_two_mul (k : ℕ) : k ^ k ≤ (2 * k).factorial := by
  have hprod : ∀ m : ℕ, k ^ m ≤ ((k + m).factorial / k.factorial) * 1 := by
    intro m
    induction m with
    | zero => simp [Nat.div_self (Nat.factorial_pos k)]
    | succ m ih =>
      have hdvd : k.factorial ∣ (k + m).factorial :=
        Nat.factorial_dvd_factorial (Nat.le_add_right k m)
      have hstep : (k + (m + 1)).factorial / k.factorial =
          (k + m + 1) * ((k + m).factorial / k.factorial) := by
        have h1 : k + (m + 1) = (k + m) + 1 := by omega
        rw [h1, Nat.factorial_succ, Nat.mul_div_assoc _ hdvd]
      rw [mul_one] at ih ⊢
      rw [pow_succ, hstep]
      calc
        k ^ m * k ≤ ((k + m).factorial / k.factorial) * (k + m + 1) :=
          Nat.mul_le_mul ih (by omega)
        _ = (k + m + 1) * ((k + m).factorial / k.factorial) := Nat.mul_comm _ _
  have hk := hprod k
  rw [mul_one, show k + k = 2 * k by omega] at hk
  exact hk.trans (Nat.div_le_self _ _)

/-- **Near-optimal truncation order `Q = O(log(1 / δ) / log log(1 / δ))`** (Section 3.4):
for any target single-step tail tolerance `0 < δ ≤ 1 / 2` and `L = Real.log (4 / δ)` (`L > 2`),
there exists `Q : ℕ` with `Q ≤ ⌈4 * L / Real.log L⌉₊ + 1` such that
`2 - ∑_{q=0}^Q (ln 2)^q / q! ≤ δ`. -/
theorem exists_Q_truncation_bound {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    ∃ Q : ℕ,
      (Q : ℝ) ≤ 4 * Real.log (4 / δ) / Real.log (Real.log (4 / δ)) + 2 ∧
      2 - ∑ q ∈ Finset.range (Q + 1), (Real.log 2) ^ q / (q.factorial : ℝ) ≤ δ := by
  set L : ℝ := Real.log (4 / δ)
  have h8 : (8 : ℝ) ≤ 4 / δ := by
    rw [le_div_iff₀ hδ0]; linarith
  have hL_gt : 2 < L := by
    have h1 : Real.log 8 ≤ L := Real.log_le_log (by norm_num) h8
    have h2 : (2 : ℝ) < Real.log 8 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      have he : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add]; norm_num
      rw [he2]
      nlinarith [Real.exp_pos 1]
    linarith
  have hlogL_pos : 0 < Real.log L := Real.log_pos (by linarith)
  set k : ℕ := Nat.ceil (2 * L / Real.log L)
  have hk_ge : 2 * L / Real.log L ≤ (k : ℝ) := Nat.le_ceil _
  have hk_pos : 0 < k := by
    have : (0 : ℝ) < 2 * L / Real.log L := by positivity
    exact_mod_cast lt_of_lt_of_le this hk_ge
  have hk_le : (k : ℝ) ≤ 2 * L / Real.log L + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  -- Prove `Real.log L ≤ 2 * Real.log k` (in fact `Real.sqrt L ≤ k`)
  have hlogL_le_sqrt : Real.log L ≤ 2 * Real.sqrt L := by
    have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by linarith : 0 < L))
    have hsq : Real.log (Real.sqrt L) = Real.log L / 2 := by
      rw [Real.log_sqrt (by linarith)]
    linarith
  have hsqrt_le_k : Real.sqrt L ≤ (k : ℝ) := by
    have h1 : Real.sqrt L ≤ 2 * L / Real.log L := by
      rw [le_div_iff₀ hlogL_pos]
      have hsq : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt (by linarith)
      nlinarith [Real.sqrt_nonneg L]
    exact h1.trans hk_ge
  have hlogk_ge : Real.log L / 2 ≤ Real.log (k : ℝ) := by
    have h := Real.log_le_log (Real.sqrt_pos.mpr (by linarith)) hsqrt_le_k
    rwa [Real.log_sqrt (by linarith)] at h
  have hklogk : L ≤ (k : ℝ) * Real.log (k : ℝ) := by
    have h1 : L = (2 * L / Real.log L) * (Real.log L / 2) := by
      field_simp [hlogL_pos.ne']
    rw [h1]
    exact mul_le_mul hk_ge hlogk_ge (by positivity) (by positivity)
  have hpow_ge : 4 / δ ≤ ((k : ℝ) ^ k) := by
    have hexp := Real.exp_le_exp.mpr hklogk
    rw [Real.exp_log (by positivity)] at hexp
    have hkk : Real.exp ((k : ℝ) * Real.log (k : ℝ)) = (k : ℝ) ^ k := by
      rw [mul_comm, ← Real.rpow_def_of_pos (Nat.cast_pos.mpr hk_pos), Real.rpow_natCast]
    rwa [hkk] at hexp
  refine ⟨2 * k - 1, ?_, ?_⟩
  · have hQle : ((2 * k - 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by
      exact_mod_cast (show 2 * k - 1 ≤ 2 * k by omega)
    have h4 : 4 * L / Real.log L = 2 * (2 * L / Real.log L) := by ring
    linarith
  · have hQ1 : 2 * k - 1 + 1 = 2 * k := by omega
    rw [hQ1]
    have hlog2_pos : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hlog2_le : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have htail := exp_tail_le_two_mul_next hlog2_pos hlog2_le (2 * k - 1)
    rw [Real.exp_log (by norm_num : (0 : ℝ) < 2), hQ1] at htail
    have hpow1 : (Real.log 2) ^ (2 * k) ≤ 1 := pow_le_one₀ hlog2_pos hlog2_le
    have hfac_ge : (k : ℝ) ^ k ≤ ((2 * k).factorial : ℝ) := by
      exact_mod_cast pow_le_factorial_two_mul k
    have hfac_pos : (0 : ℝ) < ((2 * k).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hstep1 : 2 * ((Real.log 2) ^ (2 * k) / ((2 * k).factorial : ℝ)) ≤
        2 / ((2 * k).factorial : ℝ) := by
      rw [mul_div_assoc']
      gcongr; linarith
    have hstep2 : 2 / ((2 * k).factorial : ℝ) ≤ δ := by
      rw [div_le_iff₀ hfac_pos]
      have h4 : 4 ≤ δ * (k : ℝ) ^ k := by
        rwa [div_le_iff₀ hδ0, mul_comm] at hpow_ge
      nlinarith
    exact htail.trans (hstep1.trans hstep2)

/-- **Near-optimal power-of-two subdivision `K = 2^κ = O(μ √(r / ε))`** (Section 3.4):
for any `Δt ≥ 0`, `ΔE ≥ 0`, and `δ > 0`, choosing `κ = Nat.clog 2 ⌈Δt ΔE / √(2 δ)⌉₊`
yields `K = 2 ^ κ` satisfying `(1 / 2) (Δt ΔE / K)^2 ≤ δ` and
`K ≤ max 1 (2 * (Δt ΔE / √(2 δ) + 1))`. -/
theorem exists_K_pow_two_approx_bound {Δt ΔE δ : ℝ}
    (hΔt : 0 ≤ Δt) (hΔE : 0 ≤ ΔE) (hδ : 0 < δ) :
    ∃ κ : ℕ,
      let K : ℕ := 2 ^ κ
      ((K : ℝ) ≤ max 1 (2 * (Δt * ΔE / Real.sqrt (2 * δ) + 1))) ∧
        (1 / 2 : ℝ) * (Δt * ΔE / (K : ℝ)) ^ 2 ≤ δ := by
  set n : ℕ := Nat.ceil (Δt * ΔE / Real.sqrt (2 * δ))
  set κ : ℕ := Nat.clog 2 n
  refine ⟨κ, ?_, ?_⟩
  · have hK_le : 2 ^ κ ≤ max 1 (2 * n) := by
      cases hn : n with
      | zero => simp [κ, hn]
      | succ m =>
        by_cases hm : m = 0
        · subst hm; simp [κ, hn]
        · have hlt : 1 < m + 1 := by omega
          have hκ_pos : 0 < Nat.clog 2 (m + 1) := Nat.clog_pos (by norm_num) hlt
          have hprev : 2 ^ (Nat.clog 2 (m + 1) - 1) < m + 1 :=
            (Nat.lt_clog_iff_pow_lt (by norm_num)).mp (by omega)
          have h2 : 2 ^ Nat.clog 2 (m + 1) = 2 * 2 ^ (Nat.clog 2 (m + 1) - 1) := by
            conv_lhs => rw [show Nat.clog 2 (m + 1) = (Nat.clog 2 (m + 1) - 1) + 1 by omega]
            rw [pow_succ']
          have hbound : 2 ^ Nat.clog 2 (m + 1) ≤ 2 * (m + 1) := by omega
          exact le_trans (by simpa [κ, hn] using hbound) (le_max_right 1 _)
    have hK_real : ((2 ^ κ : ℕ) : ℝ) ≤ max 1 (2 * (n : ℝ)) := by
      rcases le_max_iff.mp hK_le with h1 | h2
      · exact le_max_of_le_left (by exact_mod_cast h1)
      · exact le_max_of_le_right (by exact_mod_cast h2)
    have hn_le : (n : ℝ) ≤ Δt * ΔE / Real.sqrt (2 * δ) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    exact hK_real.trans (max_le_max_left 1 (by linarith))
  · have hK_ge_n : n ≤ 2 ^ κ := Nat.le_pow_clog (by norm_num) n
    have hK_pos : (0 : ℝ) < ((2 ^ κ : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos (by norm_num) κ)
    have hK_ge : Δt * ΔE / Real.sqrt (2 * δ) ≤ ((2 ^ κ : ℕ) : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hK_ge_n)
    have hprod : Δt * ΔE / ((2 ^ κ : ℕ) : ℝ) ≤ Real.sqrt (2 * δ) := by
      rw [div_le_iff₀ hK_pos]
      have h1 := (div_le_iff₀ (Real.sqrt_pos.mpr (by linarith))).mp hK_ge
      linarith
    have hsq : (Δt * ΔE / ((2 ^ κ : ℕ) : ℝ)) ^ 2 ≤ 2 * δ := by
      have h := pow_le_pow_left₀ (by positivity) hprod 2
      rwa [Real.sq_sqrt (by linarith)] at h
    linarith

end PMRHamiltonian

end Papers.arxiv_2412_10667
