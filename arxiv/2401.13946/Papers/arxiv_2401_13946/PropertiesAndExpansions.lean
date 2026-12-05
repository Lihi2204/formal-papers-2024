module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhong-Xia Shang, Zi-Han Chen, Chao-Yang Lu,
   Jian-Wei Pan, Ming-Cheng Chen, "A polynomial-time dissipation-based quantum algorithm for
   solving the ground states of a class of classically hard Hamiltonians", arXiv:2401.13946,
   https://arxiv.org/abs/2401.13946. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_13946.VectorizationMeasurement
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Data.Matrix.Block
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Properties of `Lᴴ L`, Concrete Expansion, Generalizations & Emerging Non-Linearity

This module formalizes Section II.A (ground-state correspondence), Section IV.A–C, Appendix C,
and Appendix F of Shang–Chen–Lu–Pan–Chen (`arXiv:2401.13946`):

- **Spectrum and ground-state correspondence (`Sec. II.A`, `Sec. IV.A (a)`, `Appendix F (i)`)**:
  `Lᴴ L` is Hermitian and positive semidefinite, its zero-energy ground-state subspace coincides
  identically with `ker L` (even with degeneracy), `0` is always an eigenvalue of `Lᴴ L` on any
  nonempty finite Hilbert space, and `(U L)ᴴ (U L) = Lᴴ L` for any unitary `U`.
- **Exchange time-reversal symmetry (`Sec. IV.A (b)`, `Appendix F (ii)`, `Eqs. (p1)`–`(p2)`)**:
  defining `ST` (`exchangeTimeReversal`) by `(ST v)_{i,j} = star (v_{j,i})`, we prove
  unconditionally (without assuming diagonalizability) that `ST` commutes with `L`, `Lᴴ`, and
  `Lᴴ L`, preserves `⟨ψ | Lᴴ L | ψ⟩`, and that every right eigenvector of `L` with nonzero
  eigenvalue is traceless (`Appendix F L823`).
- **Concrete expanded form of `Lᴴ L` (`Appendix C Eqs. (633)`–`(643)`)**: exact algebraic identity
  expanding `ℒ.groundHamiltonian` into Hamiltonian, cross, and double-dissipator sums.
- **Generalizations (`Sec. IV.B`)**: negative Hermitian Liouvillian `-L`, polynomials `q(Lᴴ L)`
  minimized uniquely at `0`, Clifford/unitary conjugation `U Lᴴ L Uᴴ` with observable transfer,
  and the block off-diagonal Hamiltonian `[[0, L], [Lᴴ, 0]]` (`Eq. (fff)`).
- **Emerging "non-linearity" (`Sec. IV.C`, `Eq. (y4)`)**: exact transformation law of the
  virtual normalized operation `K_I = f ∘ K_D ∘ f⁻¹` and an explicit 1-qubit CPTP witness showing
  that `K_I` is not linear.

## Main definitions

* `Papers.arxiv_2401_13946.exchangeTimeReversal`: the antiunitary involution `ST`.
* `Papers.arxiv_2401_13946.groundHamiltonianExpanded`: the expanded formula of Appendix C.
* `Papers.arxiv_2401_13946.blockOffDiagHamiltonian`: the block Hamiltonian `Eq. (fff)`.
* `Papers.arxiv_2401_13946.inducedDMMap`: the virtual state map `K_I` of Section IV.C.

## Main results

* `Papers.arxiv_2401_13946.groundHamiltonian_posSemidef`,
  `groundHamiltonian_mulVec_eq_zero_iff`, `exists_nonzero_ker_liouvillian`: Sec. II.A & IV.A (a).
* `Papers.arxiv_2401_13946.exchangeTimeReversal_comm_liouvillian`,
  `exchangeTimeReversal_comm_groundHamiltonian`,
  `expect_groundHamiltonian_exchangeTimeReversal`: Sec. IV.A (b) & Appendix F `Eqs. (p1)`–`(p2)`.
* `Papers.arxiv_2401_13946.groundHamiltonian_eq_expanded`: Appendix C `Eqs. (633)`–`(643)`.
* `Papers.arxiv_2401_13946.clifford_expect_transfer`,
  `blockOffDiagHamiltonian_mulVec_inr`, `blockOffDiagHamiltonian_exists_neg_expect`: Sec. IV.B.
* `Papers.arxiv_2401_13946.inducedDMMap_linear_comb`,
  `exists_cptp_inducedDMMap_not_linear`: Sec. IV.C `Eq. (y4)` and non-linearity witness.
-/

public section

namespace Papers.arxiv_2401_13946

open Matrix Finset Cslib.Quantum
open scoped Kronecker ComplexOrder

variable {ι κ : Type*}

/-! ### Spectrum and ground-state correspondence (`Sec. II.A`, `Sec. IV.A (a)`, `Appendix F (i)`) -/

/-- `Lᴴ L` is Hermitian. -/
theorem groundHamiltonian_isHermitian [Fintype ι] [DecidableEq ι] [Fintype κ]
    (ℒ : Lindbladian ι κ) : ℒ.groundHamiltonian.IsHermitian := by
  rw [Lindbladian.groundHamiltonian_eq]
  exact Matrix.isHermitian_conjTranspose_mul_self ℒ.liouvillian

/-- Property (a) (Sec. IV.A): `Lᴴ L` is positive semidefinite (hence its spectrum is
nonnegative). -/
theorem groundHamiltonian_posSemidef [Fintype ι] [DecidableEq ι] [Fintype κ]
    (ℒ : Lindbladian ι κ) : ℒ.groundHamiltonian.PosSemidef := by
  rw [Lindbladian.groundHamiltonian_eq]
  exact Matrix.posSemidef_conjTranspose_mul_self ℒ.liouvillian

/-- Every eigenvalue of `Lᴴ L` is nonnegative (Sec. IV.A Property (a)). -/
theorem groundHamiltonian_eigenvalues_nonneg [Fintype ι] [DecidableEq ι] [Fintype κ]
    (ℒ : Lindbladian ι κ) (p : ι × ι) :
    0 ≤ (groundHamiltonian_isHermitian ℒ).eigenvalues p :=
  (groundHamiltonian_posSemidef ℒ).eigenvalues_nonneg p

/-- Energy expectation identity: `⟨v | Lᴴ L | v⟩ = ‖L v‖²`. -/
theorem groundHamiltonian_expect_eq_norm_sq [Fintype ι] [DecidableEq ι] [Fintype κ]
    (ℒ : Lindbladian ι κ) (v : EuclideanSpace ℂ (ι × ι)) :
    inner ℂ v (Matrix.toEuclideanCLM (𝕜 := ℂ) ℒ.groundHamiltonian v) =
      ((‖Matrix.toEuclideanCLM (𝕜 := ℂ) ℒ.liouvillian v‖ ^ 2 : ℝ) : ℂ) := by
  have hmul : Matrix.toEuclideanCLM (𝕜 := ℂ) ℒ.groundHamiltonian =
      (Matrix.toEuclideanCLM (𝕜 := ℂ) ℒ.liouvillian).adjoint *
        Matrix.toEuclideanCLM (𝕜 := ℂ) ℒ.liouvillian := by
    rw [Lindbladian.groundHamiltonian_eq, map_mul]
    congr 1
    exact map_star (Matrix.toEuclideanCLM (𝕜 := ℂ)) ℒ.liouvillian
  rw [hmul]
  change inner ℂ v ((Matrix.toEuclideanCLM (𝕜 := ℂ) ℒ.liouvillian).adjoint
    (Matrix.toEuclideanCLM (𝕜 := ℂ) ℒ.liouvillian v)) = _
  rw [ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
  simp

/-- **Ground-state / steady-state correspondence (`Sec. II.A L103`)**:
`Lᴴ L v = 0 ↔ L v = 0`, so the zero-energy ground-state subspace of `Lᴴ L` coincides identically
with the vectorized steady-state subspace of `L` even in degenerate cases. -/
theorem groundHamiltonian_mulVec_eq_zero_iff [Fintype ι] [DecidableEq ι] [Fintype κ]
    (ℒ : Lindbladian ι κ) (v : ι × ι → ℂ) :
    ℒ.groundHamiltonian *ᵥ v = 0 ↔ ℒ.liouvillian *ᵥ v = 0 := by
  constructor
  · intro h
    set w : EuclideanSpace ℂ (ι × ι) := WithLp.toLp 2 v
    have h0 : Matrix.toEuclideanCLM (𝕜 := ℂ) ℒ.groundHamiltonian w = 0 := by
      rw [Matrix.toEuclideanCLM_toLp, h]
      rfl
    have hexp := groundHamiltonian_expect_eq_norm_sq ℒ w
    rw [h0, inner_zero_right] at hexp
    have hnorm0 : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) ℒ.liouvillian w‖ = 0 := by
      have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) ℒ.liouvillian w‖ ^ 2 = 0 := by
        exact_mod_cast hexp.symm
      exact sq_eq_zero_iff.mp hsq
    have hLw : Matrix.toEuclideanCLM (𝕜 := ℂ) ℒ.liouvillian w = 0 :=
      norm_eq_zero.mp hnorm0
    rw [Matrix.toEuclideanCLM_toLp] at hLw
    exact congrArg WithLp.ofLp hLw
  · intro h
    rw [Lindbladian.groundHamiltonian_eq, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]

/-- `ρ` is a steady state of `ℒ` iff `vecRow ρ` is a zero-energy ground state of `Lᴴ L`. -/
theorem isSteadyState_iff_groundHamiltonian_mulVec_eq_zero [Fintype ι] [DecidableEq ι]
    [Fintype κ] (ℒ : Lindbladian ι κ) (ρ : Matrix ι ι ℂ) :
    ℒ.IsSteadyState ρ ↔ ℒ.groundHamiltonian *ᵥ (vecRow ρ).ofLp = 0 := by
  rw [ℒ.isSteadyState_iff_liouvillian_mulVec_eq_zero, groundHamiltonian_mulVec_eq_zero_iff]

/-- The vectorized identity matrix lies in `ker(Lᴴ)`, reflecting trace annihilation
`Tr(ℒ[ρ]) = 0`. -/
theorem liouvillian_conjTranspose_mulVec_one [Fintype ι] [DecidableEq ι] [Fintype κ]
    (ℒ : Lindbladian ι κ) :
    ℒ.liouvillianᴴ *ᵥ (vecRow (1 : Matrix ι ι ℂ)).ofLp = 0 := by
  have hinner : ∀ ρ : Matrix ι ι ℂ,
      inner ℂ (Matrix.toEuclideanCLM (𝕜 := ℂ) ℒ.liouvillianᴴ (vecRow (1 : Matrix ι ι ℂ)))
        (vecRow ρ) = 0 := by
    intro ρ
    have hadj : Matrix.toEuclideanCLM (𝕜 := ℂ) ℒ.liouvillianᴴ =
        (Matrix.toEuclideanCLM (𝕜 := ℂ) ℒ.liouvillian).adjoint :=
      map_star (Matrix.toEuclideanCLM (𝕜 := ℂ)) ℒ.liouvillian
    rw [hadj, ContinuousLinearMap.adjoint_inner_left]
    have hL : Matrix.toEuclideanCLM (𝕜 := ℂ) ℒ.liouvillian (vecRow ρ) = vecRow (ℒ.apply ρ) := by
      ext p
      rw [toEuclideanCLM_apply_ofLp, ℒ.liouvillian_mulVec_vecRow]
    rw [hL, inner_vecRow, Matrix.conjTranspose_one, Matrix.one_mul, ℒ.trace_apply]
  have hv0 : Matrix.toEuclideanCLM (𝕜 := ℂ) ℒ.liouvillianᴴ (vecRow (1 : Matrix ι ι ℂ)) = 0 := by
    set u := Matrix.toEuclideanCLM (𝕜 := ℂ) ℒ.liouvillianᴴ (vecRow (1 : Matrix ι ι ℂ))
    have hself : inner ℂ u u = 0 := by
      simpa only [vecRow_unvecRow] using hinner (unvecRow u)
    exact inner_self_eq_zero.mp hself
  have hL1 : (Matrix.toEuclideanCLM (𝕜 := ℂ) ℒ.liouvillianᴴ (vecRow (1 : Matrix ι ι ℂ))).ofLp =
      ℒ.liouvillianᴴ *ᵥ (vecRow (1 : Matrix ι ι ℂ)).ofLp := by
    ext p
    exact toEuclideanCLM_apply_ofLp _ _ p
  rw [← hL1, hv0]
  rfl

/-- Every finite-dimensional Lindbladian on a nonempty Hilbert space has a nontrivial kernel
(`det L = 0`), so the ground-state energy of `Lᴴ L` is unconditionally `0` (Sec. IV.A (a)). -/
theorem exists_nonzero_ker_liouvillian [Fintype ι] [Nonempty ι] [DecidableEq ι] [Fintype κ]
    (ℒ : Lindbladian ι κ) :
    ∃ v : ι × ι → ℂ, v ≠ 0 ∧ ℒ.liouvillian *ᵥ v = 0 := by
  have h1ne : (vecRow (1 : Matrix ι ι ℂ)).ofLp ≠ 0 := by
    intro h0
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have hi := congrFun h0 (i₀, i₀)
    simp [vecRow_apply] at hi
  have hdetH : ℒ.liouvillianᴴ.det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp ⟨(vecRow (1 : Matrix ι ι ℂ)).ofLp, h1ne,
      liouvillian_conjTranspose_mulVec_one ℒ⟩
  have hdet : ℒ.liouvillian.det = 0 := by
    rw [Matrix.det_conjTranspose] at hdetH
    exact star_eq_zero.mp hdetH
  exact Matrix.exists_mulVec_eq_zero_iff.mpr hdet

/-- Left unitary ambiguity of `Lᴴ L` (`Appendix F (i) L783`): `(U L)ᴴ (U L) = Lᴴ L` for every
unitary `U`. -/
theorem unitary_left_mul_groundHamiltonian [Fintype ι] [DecidableEq ι] [Fintype κ]
    (ℒ : Lindbladian ι κ) {U : Matrix (ι × ι) (ι × ι) ℂ} (hU : U ∈ unitaryGroup (ι × ι) ℂ) :
    (U * ℒ.liouvillian)ᴴ * (U * ℒ.liouvillian) = ℒ.groundHamiltonian := by
  have hU' : Uᴴ * U = 1 := by
    simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  rw [Lindbladian.groundHamiltonian_eq, Matrix.conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc Uᴴ U, hU', Matrix.one_mul]

/-! ### Exchange time-reversal symmetry (`Sec. IV.A (b)`, `Appendix F (ii) Eqs. (p1)`–`(p2)`) -/

/-- The **exchange time-reversal operator** `ST` (`Sec. IV.A (b)`, `Appendix F (ii)`), defined
by `(ST v)_{i,j} = star (v_{j,i})` (swapping row and column subsystems followed by complex
conjugation). -/
noncomputable def exchangeTimeReversal (v : EuclideanSpace ℂ (ι × ι)) :
    EuclideanSpace ℂ (ι × ι) :=
  WithLp.toLp 2 fun p : ι × ι ↦ star (v.ofLp p.swap)

/-- Coordinate formula for `exchangeTimeReversal`. -/
theorem exchangeTimeReversal_apply (v : EuclideanSpace ℂ (ι × ι)) (i j : ι) :
    (exchangeTimeReversal v).ofLp (i, j) = star (v.ofLp (j, i)) := by rfl

/-- `ST` is an involution: `(ST)(ST v) = v`. -/
theorem exchangeTimeReversal_involutive (v : EuclideanSpace ℂ (ι × ι)) :
    exchangeTimeReversal (exchangeTimeReversal v) = v := by
  ext ⟨i, j⟩
  simp [exchangeTimeReversal_apply]

/-- On vectorized matrices, `ST` coincides with matrix conjugate transpose:
`ST (vecRow ρ) = vecRow ρᴴ` (`Appendix F L786`). -/
theorem exchangeTimeReversal_vecRow (ρ : Matrix ι ι ℂ) :
    exchangeTimeReversal (vecRow ρ) = vecRow ρᴴ := by
  ext ⟨i, j⟩
  simp [exchangeTimeReversal_apply, vecRow_apply, Matrix.conjTranspose_apply]

/-- Antiunitarity of `ST`: `⟨ST u, ST v⟩ = star ⟨u, v⟩`. -/
theorem inner_exchangeTimeReversal [Fintype ι] (u v : EuclideanSpace ℂ (ι × ι)) :
    inner ℂ (exchangeTimeReversal u) (exchangeTimeReversal v) = star (inner ℂ u v) := by
  rw [PiLp.inner_apply, PiLp.inner_apply, star_sum, Fintype.sum_prod_type, Fintype.sum_prod_type,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [exchangeTimeReversal_apply, RCLike.inner_apply, Complex.star_def,
    RingHomCompTriple.comp_apply, RingHom.id_apply, map_mul]

/-- **Unconditional commutation `[ST, L] = 0` (`Appendix F Eq. (p1)` of `arXiv:2401.13946`)**:
holds for every Lindbladian without requiring diagonalizability. -/
theorem exchangeTimeReversal_comm_liouvillian [Fintype ι] [DecidableEq ι] [Fintype κ]
    (ℒ : Lindbladian ι κ) (v : EuclideanSpace ℂ (ι × ι)) :
    exchangeTimeReversal (Matrix.toEuclideanCLM (𝕜 := ℂ) ℒ.liouvillian v) =
      Matrix.toEuclideanCLM (𝕜 := ℂ) ℒ.liouvillian (exchangeTimeReversal v) := by
  set ρ := unvecRow v
  have hv : v = vecRow ρ := (vecRow_unvecRow v).symm
  have hL : ∀ σ : Matrix ι ι ℂ,
      Matrix.toEuclideanCLM (𝕜 := ℂ) ℒ.liouvillian (vecRow σ) = vecRow (ℒ.apply σ) := fun σ ↦ by
    ext p
    rw [toEuclideanCLM_apply_ofLp, ℒ.liouvillian_mulVec_vecRow]
  rw [hv, hL, exchangeTimeReversal_vecRow, exchangeTimeReversal_vecRow, hL, ℒ.apply_conjTranspose]

/-- Matrix form of `[ST, L] = 0`: `S * L.map star * S = L`. -/
theorem swapMatrix_mul_liouvillian_conj_mul_swapMatrix [Fintype ι] [DecidableEq ι] [Fintype κ]
    (ℒ : Lindbladian ι κ) :
    swapMatrix ι * ℒ.liouvillian.map star * swapMatrix ι = ℒ.liouvillian := by
  have hcomm : ∀ p q : ι × ι,
      (ℒ.liouvillian.map star) p.swap q.swap = ℒ.liouvillian p q := by
    intro p q
    have h' := congrArg (fun w : EuclideanSpace ℂ (ι × ι) ↦ w.ofLp p)
      (exchangeTimeReversal_comm_liouvillian ℒ (ket q.swap))
    have hL2 : (exchangeTimeReversal
        (Matrix.toEuclideanCLM (𝕜 := ℂ) ℒ.liouvillian (ket q.swap))).ofLp p =
        star (ℒ.liouvillian p.swap q.swap) := by
      have hp : p = (p.1, p.2) := rfl
      rw [hp, exchangeTimeReversal_apply, toEuclideanCLM_apply_ofLp]
      simp [mulVec, dotProduct, ket_apply, Prod.swap]
    have hR2 : (Matrix.toEuclideanCLM (𝕜 := ℂ) ℒ.liouvillian
        (exchangeTimeReversal (ket q.swap))).ofLp p = ℒ.liouvillian p q := by
      have hST : exchangeTimeReversal (ket q.swap) = ket q := by
        ext ⟨i, j⟩
        simp only [exchangeTimeReversal_apply, ket_apply, Prod.swap]
        by_cases h1 : (j, i) = (q.2, q.1)
        · have h2 : (i, j) = q := by rcases q with ⟨q1, q2⟩; cases h1; rfl
          simp [h1, h2]
        · have h2 : (i, j) ≠ q := fun h2 ↦ h1 (by subst h2; rfl)
          simp [h1, h2]
      rw [hST, toEuclideanCLM_apply_ofLp]
      simp [mulVec, dotProduct, ket_apply]
    rw [hL2, hR2] at h'
    simpa [Matrix.map_apply] using h'
  ext p q
  simp only [Matrix.mul_apply, swapMatrix_apply_prod]
  rw [Finset.sum_eq_single q.swap]
  · rw [Finset.sum_eq_single p.swap]
    · simpa [Prod.swap_swap] using hcomm p q
    · intro r _ hr
      have hne : p ≠ r.swap := fun hp ↦ hr (by rw [hp, Prod.swap_swap])
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro r _ hr
    simp [hr]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `ST` also commutes unconditionally with `Lᴴ`. -/
theorem exchangeTimeReversal_comm_liouvillian_conjTranspose [Fintype ι] [DecidableEq ι] [Fintype κ]
    (ℒ : Lindbladian ι κ) (v : EuclideanSpace ℂ (ι × ι)) :
    exchangeTimeReversal (Matrix.toEuclideanCLM (𝕜 := ℂ) ℒ.liouvillianᴴ v) =
      Matrix.toEuclideanCLM (𝕜 := ℂ) ℒ.liouvillianᴴ (exchangeTimeReversal v) := by
  have hL := swapMatrix_mul_liouvillian_conj_mul_swapMatrix ℒ
  have hLH : swapMatrix ι * ℒ.liouvillianᴴ.map star * swapMatrix ι = ℒ.liouvillianᴴ := by
    have hconj := congrArg Matrix.conjTranspose hL
    simp only [Matrix.conjTranspose_mul, swapMatrix_isHermitian.eq, Matrix.mul_assoc] at hconj
    have hmap : (ℒ.liouvillian.map star)ᴴ = ℒ.liouvillianᴴ.map star := by
      ext p q; simp [Matrix.conjTranspose_apply, Matrix.map_apply]
    rw [hmap] at hconj
    simpa only [Matrix.mul_assoc] using hconj
  have hentry : ∀ p q : ι × ι, star (ℒ.liouvillianᴴ p.swap q.swap) = ℒ.liouvillianᴴ p q := by
    intro p q
    have h := congrFun (congrFun hLH p) q
    simp only [Matrix.mul_apply, swapMatrix_apply_prod] at h
    rw [Finset.sum_eq_single q.swap] at h
    · rw [Finset.sum_eq_single p.swap] at h
      · simpa [Prod.swap_swap, Matrix.map_apply] using h
      · intro r _ hr
        have hne : p ≠ r.swap := fun hp ↦ hr (by rw [hp, Prod.swap_swap])
        simp [hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro r _ hr; simp [hr]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  ext ⟨i, j⟩
  rw [exchangeTimeReversal_apply]
  have hclm1 : (Matrix.toEuclideanCLM (𝕜 := ℂ) ℒ.liouvillianᴴ v).ofLp (j, i) =
      ∑ q : ι × ι, ℒ.liouvillianᴴ (j, i) q * v.ofLp q := by
    rw [toEuclideanCLM_apply_ofLp]
    simp [mulVec, dotProduct]
  have hclm2 : (Matrix.toEuclideanCLM (𝕜 := ℂ) ℒ.liouvillianᴴ (exchangeTimeReversal v)).ofLp
      (i, j) = ∑ q : ι × ι, ℒ.liouvillianᴴ (i, j) q * star (v.ofLp q.swap) := by
    rw [toEuclideanCLM_apply_ofLp]
    simp [mulVec, dotProduct, exchangeTimeReversal]
  rw [hclm1, hclm2, star_sum, Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  rw [star_mul']
  have he := hentry (i, j) (b, a)
  simp only [Prod.swap] at he ⊢
  rw [he, mul_comm]

/-- **Exchange time-reversal symmetry `[Lᴴ L, ST] = 0` (`Sec. IV.A (b)`, `Appendix F (ii)`)**:
`ST` commutes unconditionally with `Lᴴ L`. -/
theorem exchangeTimeReversal_comm_groundHamiltonian [Fintype ι] [DecidableEq ι] [Fintype κ]
    (ℒ : Lindbladian ι κ) (v : EuclideanSpace ℂ (ι × ι)) :
    exchangeTimeReversal (Matrix.toEuclideanCLM (𝕜 := ℂ) ℒ.groundHamiltonian v) =
      Matrix.toEuclideanCLM (𝕜 := ℂ) ℒ.groundHamiltonian (exchangeTimeReversal v) := by
  rw [Lindbladian.groundHamiltonian_eq, map_mul]
  change exchangeTimeReversal (Matrix.toEuclideanCLM (𝕜 := ℂ) ℒ.liouvillianᴴ
      (Matrix.toEuclideanCLM (𝕜 := ℂ) ℒ.liouvillian v)) =
    Matrix.toEuclideanCLM (𝕜 := ℂ) ℒ.liouvillianᴴ
      (Matrix.toEuclideanCLM (𝕜 := ℂ) ℒ.liouvillian (exchangeTimeReversal v))
  rw [exchangeTimeReversal_comm_liouvillian_conjTranspose,
    exchangeTimeReversal_comm_liouvillian]

/-- Matrix form of `[Lᴴ L, ST] = 0`: `S * (Lᴴ L).map star * S = Lᴴ L`. -/
theorem swapMatrix_mul_groundHamiltonian_conj_mul_swapMatrix [Fintype ι] [DecidableEq ι]
    [Fintype κ] (ℒ : Lindbladian ι κ) :
    swapMatrix ι * ℒ.groundHamiltonian.map star * swapMatrix ι = ℒ.groundHamiltonian := by
  have hL := swapMatrix_mul_liouvillian_conj_mul_swapMatrix ℒ
  have hLH : swapMatrix ι * ℒ.liouvillianᴴ.map star * swapMatrix ι = ℒ.liouvillianᴴ := by
    have hconj := congrArg Matrix.conjTranspose hL
    simp only [Matrix.conjTranspose_mul, swapMatrix_isHermitian.eq, Matrix.mul_assoc] at hconj
    have hmap : (ℒ.liouvillian.map star)ᴴ = ℒ.liouvillianᴴ.map star := by
      ext p q; simp [Matrix.conjTranspose_apply, Matrix.map_apply]
    rw [hmap] at hconj
    simpa only [Matrix.mul_assoc] using hconj
  have hmapMul : (ℒ.liouvillianᴴ * ℒ.liouvillian).map star =
      ℒ.liouvillianᴴ.map star * ℒ.liouvillian.map star := by
    ext p q
    simp [Matrix.map_apply, Matrix.mul_apply, mul_comm]
  rw [Lindbladian.groundHamiltonian_eq, hmapMul]
  calc swapMatrix ι * (ℒ.liouvillianᴴ.map star * ℒ.liouvillian.map star) * swapMatrix ι
      = (swapMatrix ι * ℒ.liouvillianᴴ.map star * swapMatrix ι) *
          (swapMatrix ι * ℒ.liouvillian.map star * swapMatrix ι) := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (swapMatrix ι) (swapMatrix ι), swapMatrix_mul_self, Matrix.one_mul]
    _ = ℒ.liouvillianᴴ * ℒ.liouvillian := by rw [hLH, hL]

/-- **Expectation-value invariance (`Appendix F Eq. (p2)` of `arXiv:2401.13946`)**:
`⟨ST ψ | Lᴴ L | ST ψ⟩ = ⟨ψ | Lᴴ L | ψ⟩`. -/
theorem expect_groundHamiltonian_exchangeTimeReversal [Fintype ι] [DecidableEq ι] [Fintype κ]
    (ℒ : Lindbladian ι κ) (ψ : EuclideanSpace ℂ (ι × ι)) :
    inner ℂ (exchangeTimeReversal ψ)
        (Matrix.toEuclideanCLM (𝕜 := ℂ) ℒ.groundHamiltonian (exchangeTimeReversal ψ)) =
      inner ℂ ψ (Matrix.toEuclideanCLM (𝕜 := ℂ) ℒ.groundHamiltonian ψ) := by
  rw [← exchangeTimeReversal_comm_groundHamiltonian, inner_exchangeTimeReversal,
    groundHamiltonian_expect_eq_norm_sq]
  simp

/-- **Tracelessness of decaying right eigenvectors (`Appendix F L823`)**:
every right eigenvector `vecRow ρ` of `L` with eigenvalue `e ≠ 0` satisfies `Tr(ρ) = 0`. -/
theorem trace_eq_zero_of_liouvillian_eigenvector [Fintype ι] [DecidableEq ι] [Fintype κ]
    (ℒ : Lindbladian ι κ) {ρ : Matrix ι ι ℂ} {e : ℂ} (he : e ≠ 0)
    (heig : ℒ.liouvillian *ᵥ (vecRow ρ).ofLp = e • (vecRow ρ).ofLp) :
    ρ.trace = 0 := by
  rw [ℒ.liouvillian_mulVec_vecRow] at heig
  have happly : ℒ.apply ρ = e • ρ := by
    apply vecRow_injective
    ext ⟨i, j⟩
    have hp := congrFun heig (i, j)
    simpa [vecRow_apply] using hp
  have htr : e * ρ.trace = 0 := by
    have h := congrArg Matrix.trace happly
    rw [ℒ.trace_apply, Matrix.trace_smul, smul_eq_mul] at h
    exact h.symm
  exact (mul_eq_zero.mp htr).resolve_left he

/-! ### Concrete expanded form of `Lᴴ L` (`Appendix C Eqs. (633)`–`(643)`) -/

/-- Explicit expanded formula for `Lᴴ L` from Appendix C (`main.tex:633-643`). -/
noncomputable def groundHamiltonianExpanded [Fintype ι] [DecidableEq ι] [Fintype κ]
    (ℒ : Lindbladian ι κ) : Matrix (ι × ι) (ι × ι) ℂ :=
  let H := ℒ.hamiltonian
  let Hs := H.map star
  let I : Matrix ι ι ℂ := 1
  let hPart :=
    (H * H) ⊗ₖ I + I ⊗ₖ (Hs * Hs) - H ⊗ₖ Hs - H ⊗ₖ Hs
  let crossPart := ∑ α : κ, (ℒ.rate α : ℂ) • (
    let F := ℒ.jumpOp α
    let Fs := F.map star
    Complex.I • ((H * F) ⊗ₖ Fs) -
    Complex.I • ((Fᴴ * H) ⊗ₖ Fᵀ) +
    Complex.I • (Fᴴ ⊗ₖ (Fᵀ * Hᵀ)) -
    Complex.I • (F ⊗ₖ (Hs * Fs)) +
    (Complex.I / 2) • ((Fᴴ * F * H - H * (Fᴴ * F)) ⊗ₖ I) +
    (Complex.I / 2) • (I ⊗ₖ (Hs * (Fᵀ * Fs) - Fᵀ * Fs * Hs)))
  let dissPart := ∑ α : κ, ∑ β : κ, ((ℒ.rate α : ℂ) * (ℒ.rate β : ℂ)) • (
    let Fa := ℒ.jumpOp α
    let Fb := ℒ.jumpOp β
    let Fas := Fa.map star
    let Fbs := Fb.map star
    (Faᴴ * Fb) ⊗ₖ (Faᵀ * Fbs) -
    ((2 : ℂ)⁻¹) • (Faᴴ ⊗ₖ (Faᵀ * Fbᵀ * Fbs)) -
    ((2 : ℂ)⁻¹) • (Fb ⊗ₖ (Faᵀ * Fas * Fbs)) -
    ((2 : ℂ)⁻¹) • ((Faᴴ * Fbᴴ * Fb) ⊗ₖ Faᵀ) -
    ((2 : ℂ)⁻¹) • ((Faᴴ * Fa * Fb) ⊗ₖ Fbs) +
    ((4 : ℂ)⁻¹) • ((Faᴴ * Fa) ⊗ₖ (Fbᵀ * Fbs)) +
    ((4 : ℂ)⁻¹) • ((Fbᴴ * Fb) ⊗ₖ (Faᵀ * Fas)) +
    ((4 : ℂ)⁻¹) • (I ⊗ₖ (Faᵀ * Fas * Fbᵀ * Fbs)) +
    ((4 : ℂ)⁻¹) • ((Faᴴ * Fa * Fbᴴ * Fb) ⊗ₖ I))
  hPart + crossPart + dissPart

/-- **Appendix C identity (`main.tex:633-643`)**: `Lᴴ L` equals `groundHamiltonianExpanded ℒ`. -/
theorem groundHamiltonian_eq_expanded [Fintype ι] [DecidableEq ι] [Fintype κ]
    (ℒ : Lindbladian ι κ) :
    ℒ.groundHamiltonian = groundHamiltonianExpanded ℒ := by
  have hH : ℒ.hamiltonianᴴ = ℒ.hamiltonian := ℒ.hamiltonian_isHermitian.eq
  have hHT_eq_Hs : ℒ.hamiltonianᵀ = ℒ.hamiltonian.map star := by
    ext i j
    have hij := congrFun (congrFun hH j) i
    simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply, Matrix.map_apply] using hij.symm
  have hHsH : (ℒ.hamiltonian.map star)ᴴ = ℒ.hamiltonian.map star := by
    rw [← hHT_eq_Hs]
    ext i j
    have hij := congrFun (congrFun hH j) i
    simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using hij
  have hD_conj : ∀ F : Matrix ι ι ℂ, (Lindbladian.dissipatorMatrix F)ᴴ =
      Fᴴ ⊗ₖ Fᵀ -
        ((2 : ℂ)⁻¹) • ((Fᴴ * F) ⊗ₖ (1 : Matrix ι ι ℂ)) -
        ((2 : ℂ)⁻¹) • ((1 : Matrix ι ι ℂ) ⊗ₖ (Fᵀ * F.map star)) := by
    intro F
    have hFsH : (F.map star)ᴴ = Fᵀ := by ext i j; simp [Matrix.conjTranspose_apply]
    have hFTH : Fᵀᴴ = F.map star := by ext i j; rfl
    have hFFH : (Fᴴ * F)ᴴ = Fᴴ * F := by simp [Matrix.conjTranspose_mul]
    have hFTFsH : (Fᵀ * F.map star)ᴴ = Fᵀ * F.map star := by
      rw [Matrix.conjTranspose_mul, hFsH, hFTH]
    rw [Lindbladian.dissipatorMatrix_eq]
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, kronecker_conjTranspose,
      hFsH, hFFH, hFTFsH, Matrix.conjTranspose_one]
    have hhalf : star ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by norm_num
    rw [hhalf]
  set A := (-Complex.I) • (ℒ.hamiltonian ⊗ₖ (1 : Matrix ι ι ℂ) -
    (1 : Matrix ι ι ℂ) ⊗ₖ ℒ.hamiltonian.map star)
  set B := ∑ k : κ, (ℒ.rate k : ℂ) • Lindbladian.dissipatorMatrix (ℒ.jumpOp k)
  have hL : ℒ.liouvillian = A + B := by
    rw [Lindbladian.liouvillian_eq, hHT_eq_Hs]
  have hAH : Aᴴ = Complex.I • (ℒ.hamiltonian ⊗ₖ (1 : Matrix ι ι ℂ) -
      (1 : Matrix ι ι ℂ) ⊗ₖ ℒ.hamiltonian.map star) := by
    simp only [A, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, kronecker_conjTranspose,
      Matrix.conjTranspose_one, hH, hHsH, star_neg]
    have hI : star Complex.I = -Complex.I := by simp
    rw [hI, neg_neg]
  have hBH : Bᴴ = ∑ k : κ, (ℒ.rate k : ℂ) • (Lindbladian.dissipatorMatrix (ℒ.jumpOp k))ᴴ := by
    simp only [B, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Complex.star_def,
      Complex.conj_ofReal]
  have hAA : Aᴴ * A =
      (ℒ.hamiltonian * ℒ.hamiltonian) ⊗ₖ (1 : Matrix ι ι ℂ) +
        (1 : Matrix ι ι ℂ) ⊗ₖ (ℒ.hamiltonian.map star * ℒ.hamiltonian.map star) -
        ℒ.hamiltonian ⊗ₖ ℒ.hamiltonian.map star -
        ℒ.hamiltonian ⊗ₖ ℒ.hamiltonian.map star := by
    rw [hAH]
    simp only [A, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hI : (-Complex.I) * Complex.I = 1 := by simp
    rw [hI, one_smul]
    simp only [sub_mul, mul_sub, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    abel
  have hcross : Aᴴ * B + Bᴴ * A =
      ∑ α : κ, (ℒ.rate α : ℂ) • (
        let H := ℒ.hamiltonian
        let Hs := H.map star
        let F := ℒ.jumpOp α
        let Fs := F.map star
        Complex.I • ((H * F) ⊗ₖ Fs) -
        Complex.I • ((Fᴴ * H) ⊗ₖ Fᵀ) +
        Complex.I • (Fᴴ ⊗ₖ (Fᵀ * Hᵀ)) -
        Complex.I • (F ⊗ₖ (Hs * Fs)) +
        (Complex.I / 2) • ((Fᴴ * F * H - H * (Fᴴ * F)) ⊗ₖ (1 : Matrix ι ι ℂ)) +
        (Complex.I / 2) • ((1 : Matrix ι ι ℂ) ⊗ₖ (Hs * (Fᵀ * Fs) - Fᵀ * Fs * Hs))) := by
    rw [hAH, hBH]
    simp only [A, B, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    set H := ℒ.hamiltonian
    set Hs := H.map star
    set F := ℒ.jumpOp α
    set Fs := F.map star
    have hsmul : ∀ (X Y : Matrix (ι × ι) (ι × ι) ℂ),
        (Complex.I • X) * ((ℒ.rate α : ℂ) • Y) +
          ((ℒ.rate α : ℂ) • Yᴴ) * ((-Complex.I) • X) =
        (ℒ.rate α : ℂ) • (Complex.I • (X * Y - Yᴴ * X)) := fun X Y ↦ by
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_sub, mul_neg, neg_smul]
      rw [mul_comm Complex.I (ℒ.rate α : ℂ), sub_eq_add_neg]
    rw [hsmul]
    congr 1
    rw [hD_conj F, Lindbladian.dissipatorMatrix_eq]
    simp only [sub_mul, mul_sub, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, Matrix.one_mul, hHT_eq_Hs]
    ext ⟨i, j⟩ ⟨k, l⟩
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, kroneckerMap_apply,
      smul_eq_mul]
    ring
  have hBB : Bᴴ * B =
      ∑ α : κ, ∑ β : κ, ((ℒ.rate α : ℂ) * (ℒ.rate β : ℂ)) • (
        let Fa := ℒ.jumpOp α
        let Fb := ℒ.jumpOp β
        let Fas := Fa.map star
        let Fbs := Fb.map star
        (Faᴴ * Fb) ⊗ₖ (Faᵀ * Fbs) -
        ((2 : ℂ)⁻¹) • (Faᴴ ⊗ₖ (Faᵀ * Fbᵀ * Fbs)) -
        ((2 : ℂ)⁻¹) • (Fb ⊗ₖ (Faᵀ * Fas * Fbs)) -
        ((2 : ℂ)⁻¹) • ((Faᴴ * Fbᴴ * Fb) ⊗ₖ Faᵀ) -
        ((2 : ℂ)⁻¹) • ((Faᴴ * Fa * Fb) ⊗ₖ Fbs) +
        ((4 : ℂ)⁻¹) • ((Faᴴ * Fa) ⊗ₖ (Fbᵀ * Fbs)) +
        ((4 : ℂ)⁻¹) • ((Fbᴴ * Fb) ⊗ₖ (Faᵀ * Fas)) +
        ((4 : ℂ)⁻¹) • ((1 : Matrix ι ι ℂ) ⊗ₖ (Faᵀ * Fas * Fbᵀ * Fbs)) +
        ((4 : ℂ)⁻¹) • ((Faᴴ * Fa * Fbᴴ * Fb) ⊗ₖ (1 : Matrix ι ι ℂ))) := by
    rw [hBH]
    simp only [B]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hD_conj (ℒ.jumpOp α),
      Lindbladian.dissipatorMatrix_eq]
    congr 1
    simp only [sub_mul, mul_sub, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
    ext ⟨i, j⟩ ⟨k, l⟩
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, kroneckerMap_apply,
      smul_eq_mul]
    ring
  rw [Lindbladian.groundHamiltonian_eq, hL, Matrix.conjTranspose_add, add_mul, mul_add, mul_add]
  have hreassoc : Aᴴ * A + Aᴴ * B + (Bᴴ * A + Bᴴ * B) = Aᴴ * A + (Aᴴ * B + Bᴴ * A) + Bᴴ * B := by
    abel
  rw [hreassoc, hAA, hcross, hBB]
  rfl

/-! ### Generalizations to other Hamiltonians (`Sec. IV.B`) -/

/-- Generalization 1 (Sec. IV.B): when `L` is Hermitian with nonpositive spectrum, `-L` is
positive semidefinite and its zero-energy ground-state subspace equals `ker L`. -/
theorem neg_liouvillian_posSemidef_of_hermitian [Fintype ι] [DecidableEq ι] [Fintype κ]
    (ℒ : Lindbladian ι κ) (hH : ℒ.liouvillian.IsHermitian)
    (hneg : ∀ p : ι × ι, hH.eigenvalues p ≤ 0) :
    (-ℒ.liouvillian).PosSemidef ∧
      ∀ v : ι × ι → ℂ, (-ℒ.liouvillian) *ᵥ v = 0 ↔ ℒ.liouvillian *ᵥ v = 0 := by
  refine ⟨?_, fun v ↦ by simp [Matrix.neg_mulVec]⟩
  have hspec' : ℒ.liouvillian = (hH.eigenvectorUnitary : Matrix _ _ ℂ) *
      diagonal (fun q ↦ (hH.eigenvalues q : ℂ)) *
      (hH.eigenvectorUnitary : Matrix _ _ ℂ)ᴴ := by
    have hspec := hH.spectral_theorem
    simpa [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def, mul_assoc] using
      hspec
  have hLneg : -ℒ.liouvillian =
      (hH.eigenvectorUnitary : Matrix _ _ ℂ) *
        diagonal (fun q ↦ ((-hH.eigenvalues q : ℝ) : ℂ)) *
        (hH.eigenvectorUnitary : Matrix _ _ ℂ)ᴴ := by
    calc -ℒ.liouvillian
        = -((hH.eigenvectorUnitary : Matrix _ _ ℂ) *
            diagonal (fun q ↦ (hH.eigenvalues q : ℂ)) *
            (hH.eigenvectorUnitary : Matrix _ _ ℂ)ᴴ) := congrArg Neg.neg hspec'
      _ = (hH.eigenvectorUnitary : Matrix _ _ ℂ) *
            (-(diagonal (fun q ↦ (hH.eigenvalues q : ℂ)))) *
            (hH.eigenvectorUnitary : Matrix _ _ ℂ)ᴴ := by
          rw [← Matrix.neg_mul, ← Matrix.mul_neg]
      _ = (hH.eigenvectorUnitary : Matrix _ _ ℂ) *
            diagonal (fun q ↦ ((-hH.eigenvalues q : ℝ) : ℂ)) *
            (hH.eigenvectorUnitary : Matrix _ _ ℂ)ᴴ := by
          congr 2; ext p q; by_cases hpq : p = q <;> simp [hpq]
  have hdiag : (diagonal (fun q ↦ ((-hH.eigenvalues q : ℝ) : ℂ))).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro q
    have hq : 0 ≤ -hH.eigenvalues q := by linarith [hneg q]
    exact_mod_cast hq
  rw [hLneg]
  exact hdiag.mul_mul_conjTranspose_same _

/-- Generalization 2 (Sec. IV.B): for any polynomial `q ∈ ℝ[X]` achieving a strict global minimum
on `[0, ∞)` at `0`, the shifted operator `q(Lᴴ L) - q(0) I` is positive semidefinite and its
ground-state subspace equals `ker L`. -/
theorem poly_groundHamiltonian_ground_subspace [Fintype ι] [DecidableEq ι] [Fintype κ]
    (ℒ : Lindbladian ι κ) (q : Polynomial ℝ)
    (hmin : ∀ x : ℝ, 0 ≤ x → q.eval 0 ≤ q.eval x)
    (hstrict : ∀ x : ℝ, 0 < x → q.eval 0 < q.eval x) :
    let Hq : Matrix (ι × ι) (ι × ι) ℂ :=
      Polynomial.aeval ℒ.groundHamiltonian (q.map Complex.ofRealHom)
    (Hq - ((q.eval 0 : ℝ) : ℂ) • (1 : Matrix (ι × ι) (ι × ι) ℂ)).PosSemidef ∧
      ∀ v : ι × ι → ℂ,
        Hq *ᵥ v = ((q.eval 0 : ℝ) : ℂ) • v ↔ ℒ.liouvillian *ᵥ v = 0 := by
  intro Hq
  have hH := groundHamiltonian_isHermitian ℒ
  set U : Matrix (ι × ι) (ι × ι) ℂ := hH.eigenvectorUnitary.1
  set D : Matrix (ι × ι) (ι × ι) ℂ := diagonal (fun p ↦ (hH.eigenvalues p : ℂ))
  have hU1 : Uᴴ * U = 1 := by
    simpa [U, star_eq_conjTranspose] using
      (mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.prop)
  have hU2 : U * Uᴴ = 1 := by
    simpa [U, star_eq_conjTranspose] using
      (mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.prop)
  have hspec : ℒ.groundHamiltonian = U * D * Uᴴ := by
    simpa [U, D, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def,
      mul_assoc] using hH.spectral_theorem
  have hpow : ∀ k : ℕ, ℒ.groundHamiltonian ^ k = U * D ^ k * Uᴴ := by
    intro k
    induction k with
    | zero => simp [hU2]
    | succ k ih =>
      rw [pow_succ, pow_succ, ih, hspec]
      calc U * D ^ k * Uᴴ * (U * D * Uᴴ)
          = U * D ^ k * (Uᴴ * U) * D * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = U * (D ^ k * D) * Uᴴ := by rw [hU1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have haeval : Hq = U * diagonal (fun p ↦ ((q.eval (hH.eigenvalues p) : ℝ) : ℂ)) * Uᴴ := by
    have hdiag_pow : ∀ k : ℕ, D ^ k = diagonal (fun p ↦ (hH.eigenvalues p : ℂ) ^ k) := by
      intro k
      induction k with
      | zero => simp [Matrix.diagonal_one]
      | succ k ih =>
        rw [pow_succ, ih, Matrix.diagonal_mul_diagonal]
        congr 1
    simp only [Hq, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Polynomial.coeff_map,
      Complex.ofRealHom_eq_coe, hpow, hdiag_pow, ← Algebra.smul_def]
    have hsum : ∑ i ∈ Finset.range ((q.map Complex.ofRealHom).natDegree + 1),
        (q.coeff i : ℂ) • (U * diagonal (fun p ↦ (hH.eigenvalues p : ℂ) ^ i) * Uᴴ) =
        U * diagonal (fun p ↦ ∑ i ∈ Finset.range ((q.map Complex.ofRealHom).natDegree + 1),
          (q.coeff i : ℂ) * (hH.eigenvalues p : ℂ) ^ i) * Uᴴ := by
      calc ∑ i ∈ Finset.range ((q.map Complex.ofRealHom).natDegree + 1),
            (q.coeff i : ℂ) • (U * diagonal (fun p ↦ (hH.eigenvalues p : ℂ) ^ i) * Uᴴ)
          = ∑ i ∈ Finset.range ((q.map Complex.ofRealHom).natDegree + 1),
              U * ((q.coeff i : ℂ) • diagonal (fun p ↦ (hH.eigenvalues p : ℂ) ^ i)) * Uᴴ := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [← Matrix.smul_mul, ← Matrix.mul_smul]
        _ = U * (∑ i ∈ Finset.range ((q.map Complex.ofRealHom).natDegree + 1),
              (q.coeff i : ℂ) • diagonal (fun p ↦ (hH.eigenvalues p : ℂ) ^ i)) * Uᴴ := by
              rw [Finset.mul_sum, Finset.sum_mul]
        _ = U * diagonal (fun p ↦ ∑ i ∈ Finset.range ((q.map Complex.ofRealHom).natDegree + 1),
              (q.coeff i : ℂ) * (hH.eigenvalues p : ℂ) ^ i) * Uᴴ := by
              congr 2; ext p r
              by_cases hpr : p = r
              · subst hpr; simp [Matrix.sum_apply]
              · simp [Matrix.sum_apply, hpr]
    rw [hsum]
    congr 2
    ext p r
    by_cases hpr : p = r
    · subst hpr
      simp only [Matrix.diagonal_apply_eq]
      have hev : ((q.eval (hH.eigenvalues p) : ℝ) : ℂ) =
          (q.map Complex.ofRealHom).eval (hH.eigenvalues p : ℂ) := by
        simpa using (Polynomial.eval_map_apply Complex.ofRealHom (hH.eigenvalues p)).symm
      rw [hev, Polynomial.eval_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Complex.ofRealHom_eq_coe]
    · simp [hpr]
  have hshift : Hq - ((q.eval 0 : ℝ) : ℂ) • (1 : Matrix (ι × ι) (ι × ι) ℂ) =
      U * diagonal (fun p ↦ ((q.eval (hH.eigenvalues p) - q.eval 0 : ℝ) : ℂ)) * Uᴴ := by
    rw [haeval]
    have h1 : ((q.eval 0 : ℝ) : ℂ) • (1 : Matrix (ι × ι) (ι × ι) ℂ) =
        U * diagonal (fun _ : ι × ι ↦ ((q.eval 0 : ℝ) : ℂ)) * Uᴴ := by
      have hdiag1 : diagonal (fun _ : ι × ι ↦ ((q.eval 0 : ℝ) : ℂ)) =
          ((q.eval 0 : ℝ) : ℂ) • (1 : Matrix (ι × ι) (ι × ι) ℂ) := by
        ext p r; by_cases hpr : p = r <;> simp [hpr]
      rw [hdiag1, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU2]
    rw [h1, ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2
    ext p r
    by_cases hpr : p = r
    · subst hpr; simp
    · simp [hpr]
  have hdiag_psd :
      (diagonal (fun p ↦ ((q.eval (hH.eigenvalues p) - q.eval 0 : ℝ) : ℂ))).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro p
    have hge : 0 ≤ q.eval (hH.eigenvalues p) - q.eval 0 :=
      sub_nonneg.mpr (hmin _ (groundHamiltonian_eigenvalues_nonneg ℒ p))
    exact_mod_cast hge
  refine ⟨by rw [hshift]; exact hdiag_psd.mul_mul_conjTranspose_same U, ?_⟩
  intro v
  rw [← groundHamiltonian_mulVec_eq_zero_iff]
  set w := Uᴴ *ᵥ v
  have hv : v = U *ᵥ w := by
    rw [Matrix.mulVec_mulVec, hU2, Matrix.one_mulVec]
  have hL : ℒ.groundHamiltonian *ᵥ v = 0 ↔ ∀ p, hH.eigenvalues p = 0 ∨ w p = 0 := by
    have hGv : ℒ.groundHamiltonian *ᵥ v = U *ᵥ (D *ᵥ w) := by
      rw [hspec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rw [hGv]
    have hUinj : Function.Injective (U.mulVec) := fun x y hxy ↦ by
      have := congrArg (Uᴴ.mulVec) hxy
      simpa [Matrix.mulVec_mulVec, hU1] using this
    constructor
    · intro h p
      have hDw : D *ᵥ w = 0 := hUinj (by simpa [Matrix.mulVec_zero] using h)
      have hp := congrFun hDw p
      simp only [D, Matrix.mulVec_diagonal, Pi.zero_apply, mul_eq_zero, Complex.ofReal_eq_zero]
        at hp
      exact hp
    · intro hall
      have hDw : D *ᵥ w = 0 := by
        ext p
        simp only [D, Matrix.mulVec_diagonal, Pi.zero_apply, mul_eq_zero, Complex.ofReal_eq_zero]
        exact hall p
      rw [hDw, Matrix.mulVec_zero]
  have hQ : Hq *ᵥ v = ((q.eval 0 : ℝ) : ℂ) • v ↔
      ∀ p, q.eval (hH.eigenvalues p) = q.eval 0 ∨ w p = 0 := by
    have hiff : Hq *ᵥ v = ((q.eval 0 : ℝ) : ℂ) • v ↔
        (Hq - ((q.eval 0 : ℝ) : ℂ) • (1 : Matrix (ι × ι) (ι × ι) ℂ)) *ᵥ v = 0 := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero]
    rw [hiff, hshift, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hUinj : Function.Injective (U.mulVec) := fun x y hxy ↦ by
      have := congrArg (Uᴴ.mulVec) hxy
      simpa [Matrix.mulVec_mulVec, hU1] using this
    constructor
    · intro h p
      have hDw : diagonal (fun p ↦ ((q.eval (hH.eigenvalues p) - q.eval 0 : ℝ) : ℂ)) *ᵥ w = 0 :=
        hUinj (by simpa [w, Matrix.mulVec_zero] using h)
      have hp := congrFun hDw p
      simp only [Matrix.mulVec_diagonal, Pi.zero_apply, mul_eq_zero, Complex.ofReal_eq_zero,
        sub_eq_zero] at hp
      exact hp
    · intro hall
      have hDw : diagonal (fun p ↦ ((q.eval (hH.eigenvalues p) - q.eval 0 : ℝ) : ℂ)) *ᵥ w = 0 := by
        ext p
        simp only [Matrix.mulVec_diagonal, Pi.zero_apply, mul_eq_zero, Complex.ofReal_eq_zero,
          sub_eq_zero]
        exact hall p
      rw [hDw, Matrix.mulVec_zero]
  rw [hQ, hL]
  refine forall_congr' fun p ↦ ?_
  have heig0 : 0 ≤ hH.eigenvalues p := groundHamiltonian_eigenvalues_nonneg ℒ p
  constructor
  · rintro (heq | hw)
    · left
      by_contra hne
      have hpos : 0 < hH.eigenvalues p := lt_of_le_of_ne heig0 (Ne.symm hne)
      exact ne_of_gt (hstrict _ hpos) heq
    · exact Or.inr hw
  · rintro (h0 | hw)
    · left; rw [h0]
    · exact Or.inr hw

/-- Generalization 3 (Sec. IV.B): Clifford / unitary conjugation `H_c = U Lᴴ L Uᴴ` preserves
positive semidefiniteness, maps the ground-state subspace to `U (ker L)`, and transfers
expectation values of `A` to `Uᴴ A U` measured via `substituteOp` (`Eq. (5)`). -/
theorem clifford_conjugated_groundHamiltonian [Fintype ι] [Nonempty ι] [DecidableEq ι] [Fintype κ]
    (ℒ : Lindbladian ι κ) {U : Matrix (ι × ι) (ι × ι) ℂ} (hU : U ∈ unitaryGroup (ι × ι) ℂ)
    (A : Matrix (ι × ι) (ι × ι) ℂ) {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    (U * ℒ.groundHamiltonian * Uᴴ).PosSemidef ∧
    (∀ v : ι × ι → ℂ, (U * ℒ.groundHamiltonian * Uᴴ) *ᵥ (U *ᵥ v) = 0 ↔
      ℒ.liouvillian *ᵥ v = 0) ∧
    inner ℂ (Matrix.toEuclideanCLM (𝕜 := ℂ) U (dmState ρ))
      (Matrix.toEuclideanCLM (𝕜 := ℂ) A (Matrix.toEuclideanCLM (𝕜 := ℂ) U (dmState ρ))) =
      (substituteOp (Uᴴ * A * U) * (ρ ⊗ₖ ρ)).trace / (ρ * ρ).trace := by
  have hU1 : Uᴴ * U = 1 := by
    simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  refine ⟨(groundHamiltonian_posSemidef ℒ).mul_mul_conjTranspose_same U, ?_, ?_⟩
  · intro v
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc (U * ℒ.groundHamiltonian), hU1,
      Matrix.mul_one, ← Matrix.mulVec_mulVec]
    constructor
    · intro h
      have h1 := congrArg (Uᴴ.mulVec) h
      rw [Matrix.mulVec_mulVec, hU1, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
      exact (groundHamiltonian_mulVec_eq_zero_iff ℒ v).mp h1
    · intro h
      rw [(groundHamiltonian_mulVec_eq_zero_iff ℒ v).mpr h, Matrix.mulVec_zero]
  · have hadj : (Matrix.toEuclideanCLM (𝕜 := ℂ) U).adjoint =
        Matrix.toEuclideanCLM (𝕜 := ℂ) Uᴴ :=
      (map_star (Matrix.toEuclideanCLM (𝕜 := ℂ)) U).symm
    have hcomp : Matrix.toEuclideanCLM (𝕜 := ℂ) Uᴴ
        (Matrix.toEuclideanCLM (𝕜 := ℂ) A (Matrix.toEuclideanCLM (𝕜 := ℂ) U (dmState ρ))) =
        Matrix.toEuclideanCLM (𝕜 := ℂ) (Uᴴ * A * U) (dmState ρ) := by
      rw [map_mul, map_mul]
      rfl
    rw [← ContinuousLinearMap.adjoint_inner_right, hadj, hcomp,
      expect_dmState_of_isDensityMatrix (Uᴴ * A * U) hρ]

/-- Block off-diagonal Hamiltonian `H = [[0, L], [Lᴴ, 0]]` (`Sec. IV.B Eq. (fff)`). -/
def blockOffDiagHamiltonian {n : Type*} (L : Matrix n n ℂ) : Matrix (n ⊕ n) (n ⊕ n) ℂ :=
  Matrix.fromBlocks 0 L Lᴴ 0

/-- The block off-diagonal Hamiltonian `Eq. (fff)` is Hermitian. -/
theorem blockOffDiagHamiltonian_isHermitian {n : Type*} (L : Matrix n n ℂ) :
    (blockOffDiagHamiltonian L).IsHermitian := by
  rw [Matrix.IsHermitian, blockOffDiagHamiltonian, Matrix.fromBlocks_conjTranspose,
    Matrix.conjTranspose_zero, Matrix.conjTranspose_conjTranspose]

/-- Any steady state `v ∈ ker L` yields a zero-energy eigenstate `(0, v)` of
`blockOffDiagHamiltonian L` (`Sec. IV.B Eq. (fff)`). -/
theorem blockOffDiagHamiltonian_mulVec_inr {n : Type*} [Fintype n] (L : Matrix n n ℂ)
    {v : n → ℂ} (hv : L *ᵥ v = 0) :
    blockOffDiagHamiltonian L *ᵥ Sum.elim 0 v = 0 := by
  rw [blockOffDiagHamiltonian, Matrix.fromBlocks_mulVec]
  simp [hv]

/-- Square of the block off-diagonal Hamiltonian: `H² = blockDiag(L Lᴴ, Lᴴ L)`. -/
theorem blockOffDiagHamiltonian_sq {n : Type*} [Fintype n] (L : Matrix n n ℂ) :
    blockOffDiagHamiltonian L * blockOffDiagHamiltonian L =
      Matrix.fromBlocks (L * Lᴴ) 0 0 (Lᴴ * L) := by
  rw [blockOffDiagHamiltonian, Matrix.fromBlocks_multiply]
  simp

/-- Whenever `L ≠ 0`, `0` is NOT the ground energy of `blockOffDiagHamiltonian L`: there exists a
state with strictly negative expectation value (`Sec. IV.B L274`). -/
theorem blockOffDiagHamiltonian_exists_neg_expect {n : Type*} [Fintype n] [DecidableEq n]
    {L : Matrix n n ℂ} (hL : L ≠ 0) :
    ∃ w : EuclideanSpace ℂ (n ⊕ n),
      (inner ℂ w (Matrix.toEuclideanCLM (𝕜 := ℂ) (blockOffDiagHamiltonian L) w)).re < 0 := by
  have hex : ∃ i j : n, L i j ≠ 0 := by
    by_contra hall; push Not at hall
    exact hL (Matrix.ext hall)
  rcases hex with ⟨i, j, hij⟩
  set c : ℂ := star (L i j)
  set w : EuclideanSpace ℂ (n ⊕ n) :=
    WithLp.toLp 2 (Sum.elim (fun a ↦ if a = i then -1 else 0) (fun b ↦ if b = j then c else 0))
  refine ⟨w, ?_⟩
  have hHw : (Matrix.toEuclideanCLM (𝕜 := ℂ) (blockOffDiagHamiltonian L) w).ofLp =
      blockOffDiagHamiltonian L *ᵥ w.ofLp := by
    change (Matrix.toEuclideanCLM (𝕜 := ℂ) _ (WithLp.toLp 2 w.ofLp)).ofLp = _
    rw [Matrix.toEuclideanCLM_toLp]
  rw [PiLp.inner_apply, hHw]
  simp only [w, blockOffDiagHamiltonian, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, zero_add,
    add_zero, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Sum.elim_comp_inl,
    Sum.elim_comp_inr, RCLike.inner_apply]
  have h1 : ∑ a : n, (L *ᵥ fun b ↦ if b = j then c else 0) a *
      (starRingEnd ℂ) (if a = i then (-1 : ℂ) else 0) = -(L i j * c) := by
    rw [Finset.sum_eq_single i]
    · simp [mulVec, dotProduct]
    · intro a _ hai; simp [hai]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h2 : ∑ b : n, (Lᴴ *ᵥ fun a ↦ if a = i then (-1 : ℂ) else 0) b *
      (starRingEnd ℂ) (if b = j then c else 0) = -(star (L i j) * star c) := by
    rw [Finset.sum_eq_single j]
    · simp [mulVec, dotProduct, Matrix.conjTranspose_apply]
    · intro b _ hbj; simp [hbj]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h1, h2]
  have hpos : 0 < Complex.normSq (L i j) := Complex.normSq_pos.mpr hij
  have hcalc : (-(L i j * c) + -(star (L i j) * star c)).re = -2 * Complex.normSq (L i j) := by
    simp only [c, Complex.star_def, Complex.mul_conj, starRingEnd_self_apply, Complex.add_re,
      Complex.neg_re, Complex.ofReal_re, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.normSq_apply]
    ring
  rw [hcalc]
  linarith

/-! ### Emerging "non-linearity" (`Sec. IV.C`, `Eq. (y4)`) -/

/-- Virtual normalized operation `K_I = f ∘ K_D ∘ f⁻¹` induced on DM-states by a linear map
`K_D` on matrices (`Sec. IV.C` of `arXiv:2401.13946`). -/
noncomputable def inducedDMMap [Fintype ι] (K : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)
    (v : EuclideanSpace ℂ (ι × ι)) : EuclideanSpace ℂ (ι × ι) :=
  dmState (K (unvecRow v))

/-- On a DM-state `dmState ρ` with `ρ ≠ 0`, `inducedDMMap K (dmState ρ) = dmState (K ρ)`. -/
theorem inducedDMMap_dmState [Fintype ι] (K : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)
    {ρ : Matrix ι ι ℂ} (hρ : ρ ≠ 0) :
    inducedDMMap K (dmState ρ) = dmState (K ρ) := by
  have hc : 0 < ‖vecRow ρ‖ := norm_pos_iff.mpr ((vecRow_eq_zero_iff ρ).not.mpr hρ)
  have hunvec : unvecRow (dmState ρ) = ((‖vecRow ρ‖⁻¹ : ℝ) : ℂ) • ρ := by
    ext i j; simp [unvecRow_apply, dmState_apply]
  rw [inducedDMMap, hunvec, map_smul, dmState_eq_smul_vecRow, dmState_eq_smul_vecRow, vecRow_smul,
    norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hc)), mul_inv,
    inv_inv, smul_smul]
  congr 1
  have hne : (‖vecRow ρ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hc)
  simp only [Complex.ofReal_mul, Complex.ofReal_inv]
  field_simp [hne]

/-- **Emerging non-linearity identity (`Sec. IV.C Eq. (y4)` of `arXiv:2401.13946`)**:
for `ρ₃ = c₁ ρ₁ + c₂ ρ₂` and `ρᵢ' = K(ρᵢ)` (all nonzero),
`K_I((c₁ C_{ρ₁} / C_{ρ₃}) |ρ₁⟩ + (c₂ C_{ρ₂} / C_{ρ₃}) |ρ₂⟩) =`
`(c₁ C_{ρ₁'} / C_{ρ₃'}) K_I(|ρ₁⟩) + (c₂ C_{ρ₂'} / C_{ρ₃'}) K_I(|ρ₂⟩)`. -/
theorem inducedDMMap_linear_comb [Fintype ι] (K : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)
    {ρ₁ ρ₂ : Matrix ι ι ℂ} {c₁ c₂ : ℂ}
    (h1 : ρ₁ ≠ 0) (h2 : ρ₂ ≠ 0) (h3 : c₁ • ρ₁ + c₂ • ρ₂ ≠ 0)
    (h1' : K ρ₁ ≠ 0) (h2' : K ρ₂ ≠ 0) :
    let ρ₃ := c₁ • ρ₁ + c₂ • ρ₂
    inducedDMMap K
      ((c₁ * ((‖vecRow ρ₁‖ / ‖vecRow ρ₃‖ : ℝ) : ℂ)) • dmState ρ₁ +
       (c₂ * ((‖vecRow ρ₂‖ / ‖vecRow ρ₃‖ : ℝ) : ℂ)) • dmState ρ₂) =
      (c₁ * ((‖vecRow (K ρ₁)‖ / ‖vecRow (K ρ₃)‖ : ℝ) : ℂ)) • inducedDMMap K (dmState ρ₁) +
      (c₂ * ((‖vecRow (K ρ₂)‖ / ‖vecRow (K ρ₃)‖ : ℝ) : ℂ)) • inducedDMMap K (dmState ρ₂) := by
  intro ρ₃
  have hn1 : (‖vecRow ρ₁‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ((vecRow_eq_zero_iff _).not.mpr h1))
  have hn2 : (‖vecRow ρ₂‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ((vecRow_eq_zero_iff _).not.mpr h2))
  have hn3 : (‖vecRow ρ₃‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ((vecRow_eq_zero_iff _).not.mpr h3))
  have hn1' : (‖vecRow (K ρ₁)‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ((vecRow_eq_zero_iff _).not.mpr h1'))
  have hn2' : (‖vecRow (K ρ₂)‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ((vecRow_eq_zero_iff _).not.mpr h2'))
  have harg :
      (c₁ * ((‖vecRow ρ₁‖ / ‖vecRow ρ₃‖ : ℝ) : ℂ)) • dmState ρ₁ +
      (c₂ * ((‖vecRow ρ₂‖ / ‖vecRow ρ₃‖ : ℝ) : ℂ)) • dmState ρ₂ = dmState ρ₃ := by
    simp only [dmState_eq_smul_vecRow, smul_smul, Complex.ofReal_div, Complex.ofReal_inv]
    have hs1 : c₁ * ((‖vecRow ρ₁‖ : ℂ) / (‖vecRow ρ₃‖ : ℂ)) * (‖vecRow ρ₁‖ : ℂ)⁻¹ =
        (‖vecRow ρ₃‖ : ℂ)⁻¹ * c₁ := by field_simp [hn1, hn3]
    have hs2 : c₂ * ((‖vecRow ρ₂‖ : ℂ) / (‖vecRow ρ₃‖ : ℂ)) * (‖vecRow ρ₂‖ : ℂ)⁻¹ =
        (‖vecRow ρ₃‖ : ℂ)⁻¹ * c₂ := by field_simp [hn2, hn3]
    rw [hs1, hs2, ← smul_smul, ← smul_smul, ← smul_add, ← vecRow_smul, ← vecRow_smul, ← vecRow_add]
  rw [harg, inducedDMMap_dmState K h3, inducedDMMap_dmState K h1, inducedDMMap_dmState K h2]
  simp only [dmState_eq_smul_vecRow, smul_smul, Complex.ofReal_div, Complex.ofReal_inv, ρ₃, map_add,
    map_smul, vecRow_add, vecRow_smul, smul_add]
  have hr1 : c₁ * ((‖vecRow (K ρ₁)‖ : ℂ) / (‖c₁ • vecRow (K ρ₁) + c₂ • vecRow (K ρ₂)‖ : ℂ)) *
      (‖vecRow (K ρ₁)‖ : ℂ)⁻¹ =
      (‖c₁ • vecRow (K ρ₁) + c₂ • vecRow (K ρ₂)‖ : ℂ)⁻¹ * c₁ := by field_simp [hn1']
  have hr2 : c₂ * ((‖vecRow (K ρ₂)‖ : ℂ) / (‖c₁ • vecRow (K ρ₁) + c₂ • vecRow (K ρ₂)‖ : ℂ)) *
      (‖vecRow (K ρ₂)‖ : ℂ)⁻¹ =
      (‖c₁ • vecRow (K ρ₁) + c₂ • vecRow (K ρ₂)‖ : ℂ)⁻¹ * c₂ := by field_simp [hn2']
  rw [hr1, hr2]

/-- Concrete witness of Section IV.C: there exists a 1-qubit trace-preserving completely positive
linear map `K_D` (maximal amplitude damping to `|0⟩⟨0|`) whose induced map `K_I = inducedDMMap K_D`
is strictly non-linear on normalized DM-states. -/
theorem exists_cptp_inducedDMMap_not_linear :
    ∃ K : Matrix Bool Bool ℂ →ₗ[ℂ] Matrix Bool Bool ℂ,
      (∀ ρ, IsDensityMatrix ρ → IsDensityMatrix (K ρ)) ∧
      ∃ ρ₁ ρ₂ : Matrix Bool Bool ℂ, IsDensityMatrix ρ₁ ∧ IsDensityMatrix ρ₂ ∧
        inducedDMMap K (((1 / Real.sqrt 2 : ℝ) : ℂ) • dmState ρ₁ +
            ((1 / Real.sqrt 2 : ℝ) : ℂ) • dmState ρ₂) ≠
          ((1 / Real.sqrt 2 : ℝ) : ℂ) • inducedDMMap K (dmState ρ₁) +
            ((1 / Real.sqrt 2 : ℝ) : ℂ) • inducedDMMap K (dmState ρ₂) := by
  let K : Matrix Bool Bool ℂ →ₗ[ℂ] Matrix Bool Bool ℂ :=
    { toFun := fun ρ ↦ ρ.trace • pureState (ket false)
      map_add' := fun ρ σ ↦ by simp [add_smul]
      map_smul' := fun c ρ ↦ by simp [smul_smul] }
  refine ⟨K, ?_, pureState (ket false), pureState (ket true),
    isDensityMatrix_pureState (norm_ket false), isDensityMatrix_pureState (norm_ket true), ?_⟩
  · intro ρ hρ
    simp only [K, LinearMap.coe_mk, AddHom.coe_mk, hρ.trace_eq_one, one_smul]
    exact isDensityMatrix_pureState (norm_ket false)
  · intro heq
    have hρ1 : pureState (ket (false : Bool)) ≠ 0 :=
      isDensityMatrix_ne_zero (isDensityMatrix_pureState (norm_ket false))
    have hρ2 : pureState (ket (true : Bool)) ≠ 0 :=
      isDensityMatrix_ne_zero (isDensityMatrix_pureState (norm_ket true))
    have hn1 : ‖vecRow (pureState (ket (false : Bool)))‖ = 1 := by
      have hsq : ‖vecRow (pureState (ket (false : Bool)))‖ ^ 2 = 1 := by
        rw [norm_vecRow_sq]
        simp [Matrix.trace, Matrix.mul_apply, pureState_apply, ket_apply]
      nlinarith [norm_nonneg (vecRow (pureState (ket (false : Bool))))]
    have hn2 : ‖vecRow (pureState (ket (true : Bool)))‖ = 1 := by
      have hsq : ‖vecRow (pureState (ket (true : Bool)))‖ ^ 2 = 1 := by
        rw [norm_vecRow_sq]
        simp [Matrix.trace, Matrix.mul_apply, pureState_apply, ket_apply]
      nlinarith [norm_nonneg (vecRow (pureState (ket (true : Bool))))]
    have hK1 : inducedDMMap K (dmState (pureState (ket (false : Bool)))) =
        dmState (pureState (ket false)) := by
      rw [inducedDMMap_dmState K hρ1]
      simp [K, (isDensityMatrix_pureState (norm_ket false)).trace_eq_one]
    have hK2 : inducedDMMap K (dmState (pureState (ket (true : Bool)))) =
        dmState (pureState (ket false)) := by
      rw [inducedDMMap_dmState K hρ2]
      simp [K, (isDensityMatrix_pureState (norm_ket true)).trace_eq_one]
    have hL : inducedDMMap K (((1 / Real.sqrt 2 : ℝ) : ℂ) • dmState (pureState (ket false)) +
        ((1 / Real.sqrt 2 : ℝ) : ℂ) • dmState (pureState (ket true))) =
        dmState (pureState (ket false)) := by
      have hsum_in : unvecRow (((1 / Real.sqrt 2 : ℝ) : ℂ) • dmState (pureState (ket false)) +
          ((1 / Real.sqrt 2 : ℝ) : ℂ) • dmState (pureState (ket true))) =
          ((1 / Real.sqrt 2 : ℝ) : ℂ) • (pureState (ket false) + pureState (ket true)) := by
        ext a b
        cases a <;> cases b <;> simp [unvecRow_apply, dmState_apply, hn1, hn2]
      have htr : (((1 / Real.sqrt 2 : ℝ) : ℂ) •
          (pureState (ket (false : Bool)) + pureState (ket true))).trace =
          ((Real.sqrt 2 : ℝ) : ℂ) := by
        rw [Matrix.trace_smul, Matrix.trace_add,
          (isDensityMatrix_pureState (norm_ket false)).trace_eq_one,
          (isDensityMatrix_pureState (norm_ket true)).trace_eq_one, smul_eq_mul]
        have hr : (1 / Real.sqrt 2 : ℝ) * (1 + 1) = Real.sqrt 2 := by
          have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
          have hne : Real.sqrt 2 ≠ 0 := by positivity
          field_simp; linarith
        simpa using congrArg Complex.ofReal hr
      rw [inducedDMMap, hsum_in]
      simp only [K, LinearMap.coe_mk, AddHom.coe_mk, htr, dmState_eq_smul_vecRow, vecRow_smul,
        norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2), hn1, mul_one,
        smul_smul]
      have hne : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
      simp only [Complex.ofReal_inv, inv_mul_cancel₀ hne, one_smul, inv_one, Complex.ofReal_one]
    rw [hL, hK1, hK2] at heq
    have hcoord := congrArg (fun v : EuclideanSpace ℂ (Bool × Bool) ↦ v.ofLp (false, false)) heq
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, dmState_apply, hn1, inv_one,
      Complex.ofReal_one, pureState_apply, ket_apply, ↓reduceIte, star_one, mul_one]
      at hcoord
    have hre := congrArg Complex.re hcoord
    simp only [Complex.one_re, Complex.add_re, Complex.ofReal_re] at hre
    have hsqrt2 : (1 : ℝ) < Real.sqrt 2 := by
      have : (1 : ℝ) ^ 2 < (Real.sqrt 2) ^ 2 := by norm_num [Real.sq_sqrt]
      nlinarith [Real.sqrt_nonneg 2]
    have hsum2 : (1 / Real.sqrt 2 : ℝ) + 1 / Real.sqrt 2 = Real.sqrt 2 := by
      have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hne : Real.sqrt 2 ≠ 0 := by positivity
      field_simp; linarith
    linarith

end Papers.arxiv_2401_13946
