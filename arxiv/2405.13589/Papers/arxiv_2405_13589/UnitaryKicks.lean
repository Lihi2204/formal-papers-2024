module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kasra Rajabzadeh Dizaji, Ariq Haqq, Alicia
   B. Magann, Christian Arenz, "Hamiltonian simulation in Zeno subspaces", arXiv:2405.13589,
   https://arxiv.org/abs/2405.13589. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Bipartite
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Order.Filter.Basic
public import Mathlib.Topology.Basic
public import Papers.arxiv_2405_13589.Defs
public import Papers.arxiv_2405_13589.Identities

import CslibFrontier.Foundations.LinearAlgebra.Matrix.Kronecker
import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Tactic
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Zeno-Based Hamiltonian Simulation Through Unitary Kicks

Formalizes Section 2.1 (lines 231–235) and Appendix D (lines 645–667) of *Hamiltonian simulation
in Zeno subspaces* (`arXiv:2405.13589`), including a complete unconditional proof under standard
Lean axioms of the unitary-kick Zeno error bound (Burgarth et al., *Quantum* 6, 837 (2022),
Corollary 4; Eq. `eq:errorboundKicks`).

## Main definitions

* `Papers.arxiv_2405_13589.kickUnitary`: spectral unitary kick operator `U_Z = ∑ μ_l P_l`.
* `Papers.arxiv_2405_13589.zenoEffectiveHamiltonian`: projected Zeno Hamiltonian
  `H_Z = ∑ P_l H P_l`.
* `Papers.arxiv_2405_13589.extendedComplementProj`: complementary projector
  `P̃₂ = 1 ⊗ (1 - P) = 1 - P̃`.

## Main results

* `Papers.arxiv_2405_13589.unitaryKicks_general_error_bound`: unconditional proof of the
  unitary-kick Zeno error bound `(2/N)(√m / η + 1) t ‖H‖ (1 + 2 t ‖H‖)` (Eq.
  `eq:errorboundKicks`).
* `Papers.arxiv_2405_13589.unitaryKicks_zeno_error_bound`: specialization to `R̃ = P̃₁ - P̃₂`
  yielding `(2/N)(1/√2 + 1) λ t (1 + 2 λ t)` (Appendix D, Eq. 665).
* `Papers.arxiv_2405_13589.unitaryKicks_zeno_state_error_bound`,
  `Papers.arxiv_2405_13589.tendsto_unitaryKicks_zeno_state`: convergence
  `lim_{N → ∞} (R̃ Ũ(t/N))^N (|ψ₀⟩ ⊗ |φ⟩) = (e^{-i H t} |ψ₀⟩) ⊗ |φ⟩` (Section 2.1, Eq. 233;
  Appendix D, Eqs. 657–660).
* `Papers.arxiv_2405_13589.rankOne_perp_hamiltonian_eq`: exact formula for `H^⊥` when
  `1 - P = |φ⊥⟩⟨φ⊥|` is rank-1 (e.g. `L = 2`; Appendix D, line 662).
* `Papers.arxiv_2405_13589.complementProj_ne_pureState_of_three_le_card`: witness that
  `1 - P` cannot be rank-1 when `L ≥ 3` (Formalization Note for Appendix D, lines 654–662).
-/

public section

namespace Papers.arxiv_2405_13589

open scoped Matrix Matrix.Norms.L2Operator Kronecker Topology

/-! ### General Unitary-Kick Zeno Error Bound (Appendix D, Eq. `eq:errorboundKicks`) -/

/-- Spectral unitary kick operator `U_Z = ∑_l μ_l P_l` (Appendix D, line 646). -/
def kickUnitary {n κ : Type*} [Fintype κ] (μ : κ → ℂ) (P : κ → Matrix n n ℂ) : Matrix n n ℂ :=
  ∑ l : κ, μ l • P l

/-- Zeno effective Hamiltonian `H_Z = ∑_l P_l H P_l` (Appendix D, line 646). -/
def zenoEffectiveHamiltonian {n κ : Type*} [Fintype n] [Fintype κ]
    (P : κ → Matrix n n ℂ) (H : Matrix n n ℂ) : Matrix n n ℂ :=
  ∑ l : κ, P l * H * P l

/-- Orthogonal decomposition of squared Euclidean norms under a complete family of mutually
orthogonal projections. -/
private theorem sum_norm_sq_proj_eq {n κ : Type*} [Fintype n] [DecidableEq n]
    [Fintype κ] {P : κ → Matrix n n ℂ}
    (hP_proj : ∀ l, IsOrthogonalProj (P l))
    (hP_orth : ∀ j l, j ≠ l → P j * P l = 0)
    (hP_sum : ∑ l : κ, P l = 1) (v : EuclideanSpace ℂ n) :
    ∑ l : κ, ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (P l) v‖ ^ 2 = ‖v‖ ^ 2 := by
  have horth : ∀ j l : κ, j ≠ l →
      inner ℂ (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (P j) v)
        (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (P l) v) = 0 := by
    intro j l hjl
    have hadj := ContinuousLinearMap.adjoint_inner_right
      (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (P j)) v
      (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (P l) v)
    have hself : ContinuousLinearMap.adjoint (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (P j)) =
        Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (P j) := by
      rw [adjoint_toEuclideanCLM, (hP_proj j).isHermitian.eq]
    rw [← hadj, hself, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul,
      hP_orth j l hjl, map_zero, zero_apply, inner_zero_right]
  have hsum_v : ∑ l : κ, Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (P l) v = v := by
    have h := congrArg (fun M => Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) M v) hP_sum
    simpa [map_sum] using h
  have hsq : (‖v‖ ^ 2 : ℂ) =
      ∑ l : κ, (‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (P l) v‖ ^ 2 : ℂ) := by
    calc (‖v‖ ^ 2 : ℂ)
        = inner ℂ v v := (inner_self_eq_norm_sq_to_K v).symm
      _ = inner ℂ (∑ j : κ, Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (P j) v)
            (∑ l : κ, Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (P l) v) := by rw [hsum_v]
      _ = ∑ j : κ, ∑ l : κ,
            inner ℂ (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (P j) v)
              (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (P l) v) := by
          rw [sum_inner]
          refine Finset.sum_congr rfl fun j _ => inner_sum _ _ _
      _ = ∑ j : κ, inner ℂ (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (P j) v)
            (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (P j) v) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_eq_single j]
          · intro l _ hlj; exact horth j l hlj.symm
          · intro hj; exact absurd (Finset.mem_univ j) hj
      _ = ∑ j : κ, (‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (P j) v‖ ^ 2 : ℂ) := by
          refine Finset.sum_congr rfl fun j _ => inner_self_eq_norm_sq_to_K _
  have hre := congrArg Complex.re hsq
  simp only [Complex.re_sum, ← Complex.ofReal_pow, Complex.ofReal_re] at hre
  exact hre.symm

/-- Pythagorean identity for sums of vectors in mutually orthogonal projection ranges. -/
private theorem norm_sq_sum_proj_eq {n κ : Type*} [Fintype n] [DecidableEq n]
    [Fintype κ] {P : κ → Matrix n n ℂ}
    (hP_proj : ∀ l, IsOrthogonalProj (P l))
    (hP_orth : ∀ j l, j ≠ l → P j * P l = 0)
    (w : κ → EuclideanSpace ℂ n) :
    ‖∑ l : κ, Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (P l) (w l)‖ ^ 2 =
      ∑ l : κ, ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (P l) (w l)‖ ^ 2 := by
  have horth : ∀ j l : κ, j ≠ l →
      inner ℂ (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (P j) (w j))
        (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (P l) (w l)) = 0 := by
    intro j l hjl
    have hadj := ContinuousLinearMap.adjoint_inner_right
      (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (P j)) (w j)
      (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (P l) (w l))
    have hself : ContinuousLinearMap.adjoint (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (P j)) =
        Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (P j) := by
      rw [adjoint_toEuclideanCLM, (hP_proj j).isHermitian.eq]
    rw [← hadj, hself, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul,
      hP_orth j l hjl, map_zero, zero_apply, inner_zero_right]
  set s := ∑ l : κ, Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (P l) (w l)
  have hsq : (‖s‖ ^ 2 : ℂ) =
      ∑ l : κ, (‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (P l) (w l)‖ ^ 2 : ℂ) := by
    calc (‖s‖ ^ 2 : ℂ)
        = inner ℂ s s := (inner_self_eq_norm_sq_to_K s).symm
      _ = ∑ j : κ, ∑ l : κ,
            inner ℂ (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (P j) (w j))
              (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (P l) (w l)) := by
          simp only [s]
          rw [sum_inner]
          refine Finset.sum_congr rfl fun j _ => inner_sum _ _ _
      _ = ∑ j : κ, inner ℂ (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (P j) (w j))
            (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (P j) (w j)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_eq_single j]
          · intro l _ hlj; exact horth j l hlj.symm
          · intro hj; exact absurd (Finset.mem_univ j) hj
      _ = ∑ j : κ, (‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (P j) (w j)‖ ^ 2 : ℂ) := by
          refine Finset.sum_congr rfl fun j _ => inner_self_eq_norm_sq_to_K _
  have hre := congrArg Complex.re hsq
  simp only [Complex.re_sum, ← Complex.ofReal_pow, Complex.ofReal_re] at hre
  exact hre

/-- Spectral norm of `H_Z = ∑ P_l H P_l` is bounded by `‖H‖`. -/
private theorem norm_zenoEffectiveHamiltonian_le {n κ : Type*} [Fintype n] [DecidableEq n]
    [Fintype κ] {P : κ → Matrix n n ℂ}
    (hP_proj : ∀ l, IsOrthogonalProj (P l))
    (hP_orth : ∀ j l, j ≠ l → P j * P l = 0)
    (hP_sum : ∑ l : κ, P l = 1) (H : Matrix n n ℂ) :
    ‖zenoEffectiveHamiltonian P H‖ ≤ ‖H‖ := by
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg H) fun v => ?_
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  have happly : Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (zenoEffectiveHamiltonian P H) v =
      ∑ l : κ, Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (P l)
        (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) H
          (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (P l) v)) := by
    simp only [zenoEffectiveHamiltonian, map_sum, map_mul, sum_apply,
      ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
  rw [happly, norm_sq_sum_proj_eq hP_proj hP_orth, mul_pow,
    ← sum_norm_sq_proj_eq hP_proj hP_orth hP_sum v, Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  have hle : ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (P l)
      (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) H
        (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (P l) v))‖ ≤
      ‖H‖ * ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (P l) v‖ := by
    calc _ ≤ ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (P l)‖ *
            ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) H
              (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (P l) v)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * (‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) H‖ *
            ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (P l) v‖) := by
          gcongr
          · rw [Matrix.l2_opNorm_toEuclideanCLM]; exact (hP_proj l).norm_le_one
          · exact ContinuousLinearMap.le_opNorm _ _
      _ = ‖H‖ * ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (P l) v‖ := by
          rw [one_mul, Matrix.l2_opNorm_toEuclideanCLM]
  simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hle 2

/-- Unitary-kick Zeno error bound (Burgarth et al., *Quantum* 6, 837 (2022), Corollary 4;
Appendix D, Eq. `eq:errorboundKicks`):
`‖(U_Z e^{-i H (t/N)})^N - U_Z^N e^{-i H_Z t}‖ ≤ (2/N) (√m / η + 1) t ‖H‖ (1 + 2 t ‖H‖)`. -/
theorem unitaryKicks_general_error_bound {n κ : Type*} [Fintype n] [DecidableEq n]
    [Fintype κ] {μ : κ → ℂ} {P : κ → Matrix n n ℂ} {H : Matrix n n ℂ}
    (hμ_unit : ∀ l, ‖μ l‖ = 1)
    (hP_proj : ∀ l, IsOrthogonalProj (P l))
    (hP_orth : ∀ j l, j ≠ l → P j * P l = 0)
    (hP_sum : ∑ l : κ, P l = 1)
    (hH : H.IsHermitian)
    {η : ℝ} (hη : 0 < η) (hgap : ∀ j l, j ≠ l → η ≤ ‖μ j - μ l‖)
    {t : ℝ} (ht : 0 ≤ t) {N : ℕ} (hN : 0 < N) :
    ‖(kickUnitary μ P * NormedSpace.exp ((-Complex.I * ((t / (N : ℝ) : ℝ) : ℂ)) • H)) ^ N -
        kickUnitary μ P ^ N *
          NormedSpace.exp ((-Complex.I * (t : ℂ)) • zenoEffectiveHamiltonian P H)‖ ≤
      (2 / (N : ℝ)) * (Real.sqrt (Fintype.card κ : ℝ) / η + 1) *
        (t * ‖H‖) * (1 + 2 * t * ‖H‖) := by
  classical
  let _ : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal
  set Δt : ℝ := t / (N : ℝ)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  have hΔt : 0 ≤ Δt := div_nonneg ht hNpos.le
  set UZ := kickUnitary μ P
  set HZ := zenoEffectiveHamiltonian P H
  -- Step 1: Unitarity of `UZ`, Hermiticity of `HZ`, and commutativity `Commute UZ HZ`.
  have hUZ_unit : UZ ∈ Matrix.unitaryGroup n ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    simp only [UZ, kickUnitary, Matrix.conjTranspose_sum, Matrix.sum_mul, Matrix.mul_sum]
    rw [← hP_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single j]
    · rw [Matrix.conjTranspose_smul, (hP_proj j).isHermitian.eq, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, (hP_proj j).mul_self]
      have h1 : star (μ j) * μ j = 1 := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hμ_unit j]
        simp
      rw [h1, one_smul]
    · intro l _ hlj
      rw [Matrix.conjTranspose_smul, (hP_proj l).isHermitian.eq, Matrix.smul_mul, Matrix.mul_smul,
        hP_orth l j hlj, smul_zero, smul_zero]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hHZ_herm : HZ.IsHermitian := by
    rw [Matrix.IsHermitian, show HZ = ∑ l : κ, P l * H * P l from rfl, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, (hP_proj l).isHermitian.eq, hH.eq,
      Matrix.mul_assoc]
  have hUZ_P : ∀ l : κ, UZ * P l = μ l • P l := fun l => by
    simp only [UZ, kickUnitary, Matrix.sum_mul]
    rw [Finset.sum_eq_single l]
    · rw [Matrix.smul_mul, (hP_proj l).mul_self]
    · intro j _ hjl; rw [Matrix.smul_mul, hP_orth j l hjl, smul_zero]
    · intro hl; exact absurd (Finset.mem_univ l) hl
  have hP_UZ : ∀ l : κ, P l * UZ = μ l • P l := fun l => by
    simp only [UZ, kickUnitary, Matrix.mul_sum]
    rw [Finset.sum_eq_single l]
    · rw [Matrix.mul_smul, (hP_proj l).mul_self]
    · intro j _ hjl; rw [Matrix.mul_smul, hP_orth l j hjl.symm, smul_zero]
    · intro hl; exact absurd (Finset.mem_univ l) hl
  have hcomm_UHZ : Commute UZ HZ := by
    rw [Commute, SemiconjBy, show HZ = ∑ l : κ, P l * H * P l from rfl, Matrix.mul_sum,
      Matrix.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Matrix.mul_assoc UZ, ← Matrix.mul_assoc UZ, hUZ_P l, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.mul_assoc (P l * H), hP_UZ l, Matrix.mul_smul]
  -- Step 2: Define the discrete Sylvester operator `X` solving `UZ X - X UZ = UZ (H - HZ)`.
  let c : κ → κ → ℂ := fun j l => if j = l then 0 else μ j / (μ j - μ l)
  let X : Matrix n n ℂ := ∑ j : κ, ∑ l : κ, c j l • (P j * H * P l)
  have hcomm_X : UZ * X - X * UZ = UZ * (H - HZ) := by
    have hUX : UZ * X = ∑ j : κ, ∑ l : κ, (μ j * c j l) • (P j * H * P l) := by
      simp only [X, Matrix.mul_sum]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
      rw [Matrix.mul_smul, ← Matrix.mul_assoc UZ, ← Matrix.mul_assoc UZ, hUZ_P j, Matrix.smul_mul,
        Matrix.smul_mul, smul_smul, mul_comm]
    have hXU : X * UZ = ∑ j : κ, ∑ l : κ, (c j l * μ l) • (P j * H * P l) := by
      simp only [X, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
      rw [Matrix.smul_mul, Matrix.mul_assoc (P j * H), hP_UZ l, Matrix.mul_smul, smul_smul]
    have hH_decomp : H = ∑ j : κ, ∑ l : κ, P j * H * P l := by
      calc H = (∑ j : κ, P j) * H * (∑ l : κ, P l) := by rw [hP_sum, Matrix.one_mul, Matrix.mul_one]
        _ = ∑ j : κ, ∑ l : κ, P j * H * P l := by
            simp only [Matrix.sum_mul, Matrix.mul_sum]
            exact Finset.sum_comm
    have hUZ_diff : UZ * (H - HZ) =
        ∑ j : κ, ∑ l : κ, (if j = l then (0 : ℂ) else μ j) • (P j * H * P l) := by
      have hdiff : H - HZ =
          ∑ j : κ, ∑ l : κ, (if j = l then (0 : ℂ) else 1) • (P j * H * P l) := by
        conv_lhs => lhs; rw [hH_decomp]
        rw [show HZ = ∑ j : κ, P j * H * P j from rfl, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hdiag : P j * H * P j = ∑ l : κ, (if j = l then (1 : ℂ) else 0) • (P j * H * P l) := by
          rw [Finset.sum_eq_single j]
          · simp
          · intro l _ hlj; simp [hlj.symm]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        conv_lhs => rhs; rw [hdiag]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        split_ifs <;> simp
      rw [hdiff, Matrix.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Matrix.mul_smul, ← Matrix.mul_assoc UZ, ← Matrix.mul_assoc UZ, hUZ_P j, Matrix.smul_mul,
        Matrix.smul_mul, smul_smul]
      split_ifs <;> simp
    rw [hUX, hXU, hUZ_diff, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← sub_smul]
    congr 1
    by_cases hjl : j = l
    · simp [c, hjl]
    · have hne : μ j - μ l ≠ 0 := by
        intro h0
        have hle := hgap j l hjl
        rw [h0, norm_zero] at hle
        linarith
      simp only [c, hjl, ↓reduceIte]
      field_simp [hne]
  -- Step 3: Spectral norm bound `‖X‖ ≤ (√m / η) * ‖H‖`.
  have hX_norm : ‖X‖ ≤ Real.sqrt (Fintype.card κ : ℝ) / η * ‖H‖ := by
    rw [Matrix.cstar_norm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    let u : κ → EuclideanSpace ℂ n := fun j =>
      ∑ l : κ, Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (P l) (c j l • v)
    have hXv : Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) X v =
        ∑ j : κ, Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (P j)
          (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) H (u j)) := by
      simp only [X, u, map_sum, sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [map_smul, map_mul, smul_apply, ContinuousLinearMap.mul_def,
        ContinuousLinearMap.comp_apply]
    rw [hXv, norm_sq_sum_proj_eq hP_proj hP_orth]
    have hu_sq : ∀ j : κ, ‖u j‖ ^ 2 ≤ (1 / η ^ 2) * ‖v‖ ^ 2 := by
      intro j
      rw [show u j = ∑ l : κ, Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (P l) (c j l • v) from rfl,
        norm_sq_sum_proj_eq hP_proj hP_orth, ← sum_norm_sq_proj_eq hP_proj hP_orth hP_sum v,
        Finset.mul_sum]
      refine Finset.sum_le_sum fun l _ => ?_
      rw [map_smul, norm_smul, mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      by_cases hjl : j = l
      · simp only [c, hjl, ↓reduceIte, norm_zero, zero_pow (by norm_num : 2 ≠ 0)]
        positivity
      · simp only [c, hjl, ↓reduceIte, norm_div, hμ_unit j]
        have hle : 1 / ‖μ j - μ l‖ ≤ 1 / η := one_div_le_one_div_of_le hη (hgap j l hjl)
        simpa [one_div, inv_pow] using pow_le_pow_left₀ (by positivity) hle 2
    calc ∑ j : κ, ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (P j)
            (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) H (u j))‖ ^ 2
        ≤ ∑ j : κ, ‖H‖ ^ 2 * ‖u j‖ ^ 2 := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hle : ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (P j)
              (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) H (u j))‖ ≤ ‖H‖ * ‖u j‖ := by
            calc _ ≤ ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (P j)‖ *
                    ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) H (u j)‖ :=
                  ContinuousLinearMap.le_opNorm _ _
              _ ≤ 1 * (‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) H‖ * ‖u j‖) := by
                  gcongr
                  · rw [Matrix.l2_opNorm_toEuclideanCLM]; exact (hP_proj j).norm_le_one
                  · exact ContinuousLinearMap.le_opNorm _ _
              _ = ‖H‖ * ‖u j‖ := by rw [one_mul, Matrix.l2_opNorm_toEuclideanCLM]
          simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hle 2
      _ ≤ ∑ _j : κ, ‖H‖ ^ 2 * ((1 / η ^ 2) * ‖v‖ ^ 2) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hu_sq j) (sq_nonneg _)
      _ = (Fintype.card κ : ℝ) * (‖H‖ ^ 2 * ((1 / η ^ 2) * ‖v‖ ^ 2)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = (Real.sqrt (Fintype.card κ : ℝ) / η * ‖H‖ * ‖v‖) ^ 2 := by
          rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
          ring
  -- Step 4: Telescoping and summation by parts.
  set U := NormedSpace.exp ((-Complex.I * (Δt : ℂ)) • H)
  set Uinv := NormedSpace.exp ((Complex.I * (Δt : ℂ)) • H)
  set UZ_exp := NormedSpace.exp ((-Complex.I * (Δt : ℂ)) • HZ)
  set UZ_exp_inv := NormedSpace.exp ((Complex.I * (Δt : ℂ)) • HZ)
  let V : ℕ → Matrix n n ℂ := fun k => (UZ * U) ^ k
  let W : ℕ → Matrix n n ℂ := fun k => (UZ * UZ_exp) ^ k
  have hU_unit : U ∈ Matrix.unitaryGroup n ℂ := exp_neg_I_smul_mem_unitaryGroup hH Δt
  have hUZ_exp_unit : UZ_exp ∈ Matrix.unitaryGroup n ℂ :=
    exp_neg_I_smul_mem_unitaryGroup hHZ_herm Δt
  have hV_norm : ∀ k : ℕ, ‖V k‖ ≤ 1 := fun k => by
    have hVU : UZ * U ∈ Matrix.unitaryGroup n ℂ :=
      (Matrix.unitaryGroup n ℂ).mul_mem hUZ_unit hU_unit
    exact norm_le_one_of_mem_unitaryGroup ((Matrix.unitaryGroup n ℂ).pow_mem hVU k)
  have hW_norm : ∀ k : ℕ, ‖W k‖ ≤ 1 := fun k => by
    have hWU : UZ * UZ_exp ∈ Matrix.unitaryGroup n ℂ :=
      (Matrix.unitaryGroup n ℂ).mul_mem hUZ_unit hUZ_exp_unit
    exact norm_le_one_of_mem_unitaryGroup ((Matrix.unitaryGroup n ℂ).pow_mem hWU k)
  have hcomm_U_exp : Commute UZ UZ_exp := (hcomm_UHZ.smul_right _).exp_right
  have hWN : W N = UZ ^ N * NormedSpace.exp ((-Complex.I * (t : ℂ)) • HZ) := by
    rw [show W N = (UZ * UZ_exp) ^ N from rfl, hcomm_U_exp.mul_pow N, ← matrix_exp_nsmul,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    congr 2
    have hNneC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    simp only [Δt]
    push_cast; field_simp [hNneC]
  have hU_mul_inv : U * Uinv = 1 := by
    have hneg : (Complex.I * (Δt : ℂ)) • H = -((-Complex.I * (Δt : ℂ)) • H) := by
      rw [← neg_smul, neg_mul, neg_neg]
    rw [show Uinv = NormedSpace.exp (-((-Complex.I * (Δt : ℂ)) • H)) from by rw [← hneg]]
    exact Matrix.exp_mul_exp_neg _
  have hUZ_exp_inv_mul : UZ_exp_inv * UZ_exp = 1 := by
    have hneg : (Complex.I * (Δt : ℂ)) • HZ = -((-Complex.I * (Δt : ℂ)) • HZ) := by
      rw [← neg_smul, neg_mul, neg_neg]
    rw [show UZ_exp_inv = NormedSpace.exp (-((-Complex.I * (Δt : ℂ)) • HZ)) from by rw [← hneg]]
    exact Matrix.exp_neg_mul_exp _
  -- Remainder `RΔ := (U - UZ_exp) - (-i Δt) • (H - HZ)` satisfies `‖RΔ‖ ≤ Δt^2 ‖H‖^2`.
  set RΔ : Matrix n n ℂ := (U - UZ_exp) - (-Complex.I * (Δt : ℂ)) • (H - HZ)
  have hHZ_norm : ‖HZ‖ ≤ ‖H‖ := norm_zenoEffectiveHamiltonian_le hP_proj hP_orth hP_sum H
  have hRΔ_norm : ‖RΔ‖ ≤ Δt ^ 2 * ‖H‖ ^ 2 := by
    have hs1 : Δt • ((-Complex.I) • H) = (-Complex.I * (Δt : ℂ)) • H := by
      ext r c; simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul]; ring
    have hs2 : Δt • ((-Complex.I) • HZ) = (-Complex.I * (Δt : ℂ)) • HZ := by
      ext r c; simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul]; ring
    have hsplit : RΔ =
        (NormedSpace.exp (Δt • ((-Complex.I) • H)) -
          ((1 : Matrix n n ℂ) + Δt • ((-Complex.I) • H))) -
        (NormedSpace.exp (Δt • ((-Complex.I) • HZ)) -
          ((1 : Matrix n n ℂ) + Δt • ((-Complex.I) • HZ))) := by
      rw [hs1, hs2]; simp only [RΔ, U, UZ_exp, smul_sub]; abel
    have h1 : ‖NormedSpace.exp (Δt • ((-Complex.I) • H)) -
        ((1 : Matrix n n ℂ) + Δt • ((-Complex.I) • H))‖ ≤ Δt ^ 2 / 2 * ‖H‖ ^ 2 := by
      have hbd := norm_exp_sub_taylorSum_le ((-Complex.I) • H) Δt 1 (M := ‖H‖ ^ 2) (fun s _ => by
        have hsc : s • ((-Complex.I) • H) = (-Complex.I * (s : ℂ)) • H := by
          ext r c; simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul]; ring
        rw [hsc]
        calc ‖((-Complex.I) • H) ^ 2 * NormedSpace.exp ((-Complex.I * (s : ℂ)) • H)‖
            ≤ ‖((-Complex.I) • H) ^ 2‖ * ‖NormedSpace.exp ((-Complex.I * (s : ℂ)) • H)‖ :=
              Matrix.l2_opNorm_mul _ _
          _ ≤ ‖(-Complex.I) • H‖ ^ 2 * 1 := by
              gcongr
              · exact norm_pow_le' _ (by omega)
              · exact norm_exp_neg_I_smul_le_one hH s
          _ = ‖H‖ ^ 2 := by rw [norm_smul, norm_neg, Complex.norm_I, one_mul, mul_one])
      simpa [Finset.sum_range_succ, sq_abs] using hbd
    have h2 : ‖NormedSpace.exp (Δt • ((-Complex.I) • HZ)) -
        ((1 : Matrix n n ℂ) + Δt • ((-Complex.I) • HZ))‖ ≤ Δt ^ 2 / 2 * ‖H‖ ^ 2 := by
      have hbd := norm_exp_sub_taylorSum_le ((-Complex.I) • HZ) Δt 1 (M := ‖H‖ ^ 2) (fun s _ => by
        have hsc : s • ((-Complex.I) • HZ) = (-Complex.I * (s : ℂ)) • HZ := by
          ext r c; simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul]; ring
        rw [hsc]
        calc ‖((-Complex.I) • HZ) ^ 2 * NormedSpace.exp ((-Complex.I * (s : ℂ)) • HZ)‖
            ≤ ‖((-Complex.I) • HZ) ^ 2‖ * ‖NormedSpace.exp ((-Complex.I * (s : ℂ)) • HZ)‖ :=
              Matrix.l2_opNorm_mul _ _
          _ ≤ ‖(-Complex.I) • HZ‖ ^ 2 * 1 := by
              gcongr
              · exact norm_pow_le' _ (by omega)
              · exact norm_exp_neg_I_smul_le_one hHZ_herm s
          _ ≤ ‖H‖ ^ 2 := by rw [norm_smul, norm_neg, Complex.norm_I, one_mul, mul_one]; gcongr)
      simpa [Finset.sum_range_succ, sq_abs] using hbd
    rw [hsplit]
    linarith [norm_sub_le
      (NormedSpace.exp (Δt • ((-Complex.I) • H)) - ((1 : Matrix n n ℂ) + Δt • ((-Complex.I) • H)))
      (NormedSpace.exp (Δt • ((-Complex.I) • HZ)) -
        ((1 : Matrix n n ℂ) + Δt • ((-Complex.I) • HZ)))]
  -- Order-0 bounds `‖Uinv - 1‖ ≤ Δt ‖H‖` and `‖UZ_exp_inv - 1‖ ≤ Δt ‖H‖`.
  have hUinv_sub : ‖Uinv - 1‖ ≤ Δt * ‖H‖ := by
    have hsc : Δt • (Complex.I • H) = (Complex.I * (Δt : ℂ)) • H := by
      ext r c; simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul]; ring
    rw [show Uinv = NormedSpace.exp (Δt • (Complex.I • H)) from by rw [hsc]]
    have hbd := norm_exp_sub_taylorSum_le (Complex.I • H) Δt 0 (M := ‖H‖) (fun s _ => by
      have hscs : s • (Complex.I • H) = (Complex.I * (s : ℂ)) • H := by
        ext r c; simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul]; ring
      rw [pow_one, hscs]
      calc ‖(Complex.I • H) * NormedSpace.exp ((Complex.I * (s : ℂ)) • H)‖
          ≤ ‖Complex.I • H‖ * ‖NormedSpace.exp ((Complex.I * (s : ℂ)) • H)‖ :=
            Matrix.l2_opNorm_mul _ _
        _ ≤ ‖H‖ * 1 := by
            rw [norm_smul, Complex.norm_I, one_mul]
            gcongr
            exact norm_le_one_of_mem_unitaryGroup (exp_I_smul_mem_unitaryGroup hH s)
        _ = ‖H‖ := mul_one _)
    simpa [Finset.sum_range_succ, abs_of_nonneg hΔt] using hbd
  have hUZ_exp_inv_sub : ‖UZ_exp_inv - 1‖ ≤ Δt * ‖H‖ := by
    have hsc : Δt • (Complex.I • HZ) = (Complex.I * (Δt : ℂ)) • HZ := by
      ext r c; simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul]; ring
    rw [show UZ_exp_inv = NormedSpace.exp (Δt • (Complex.I • HZ)) from by rw [hsc]]
    have hbd := norm_exp_sub_taylorSum_le (Complex.I • HZ) Δt 0 (M := ‖H‖) (fun s _ => by
      have hscs : s • (Complex.I • HZ) = (Complex.I * (s : ℂ)) • HZ := by
        ext r c; simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul]; ring
      rw [pow_one, hscs]
      calc ‖(Complex.I • HZ) * NormedSpace.exp ((Complex.I * (s : ℂ)) • HZ)‖
          ≤ ‖Complex.I • HZ‖ * ‖NormedSpace.exp ((Complex.I * (s : ℂ)) • HZ)‖ :=
            Matrix.l2_opNorm_mul _ _
        _ ≤ ‖H‖ * 1 := by
            rw [norm_smul, Complex.norm_I, one_mul]
            gcongr
            exact norm_le_one_of_mem_unitaryGroup (exp_I_smul_mem_unitaryGroup hHZ_herm s)
        _ = ‖H‖ := mul_one _)
    simpa [Finset.sum_range_succ, abs_of_nonneg hΔt] using hbd
  -- Telescoping expansion of `V N - W N`.
  have hVN_sub_WN : V N - W N =
      (-Complex.I * (Δt : ℂ)) •
        (∑ k ∈ Finset.range N, V k * (UZ * X - X * UZ) * W (N - 1 - k)) +
      ∑ k ∈ Finset.range N, V k * (UZ * RΔ) * W (N - 1 - k) := by
    have htele := pow_sub_pow_eq_sum (UZ * U) (UZ * UZ_exp) N
    rw [show V N = (UZ * U) ^ N from rfl, show W N = (UZ * UZ_exp) ^ N from rfl, htele,
      Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hstep : UZ * U - UZ * UZ_exp =
        (-Complex.I * (Δt : ℂ)) • (UZ * X - X * UZ) + UZ * RΔ := by
      rw [hcomm_X, show RΔ = (U - UZ_exp) - (-Complex.I * (Δt : ℂ)) • (H - HZ) from rfl]
      simp only [mul_sub, Matrix.mul_smul]
      abel
    rw [hstep, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul]
  -- Summation by parts on `∑_{k=0}^{N-1} V k * (UZ * X - X * UZ) * W (N - 1 - k)`.
  have hsum_parts :
      ∑ k ∈ Finset.range N, V k * (UZ * X - X * UZ) * W (N - 1 - k) =
        (V N * X - X * W N) +
        ∑ k ∈ Finset.range N, V (k + 1) * (Uinv - 1) * X * W (N - 1 - k) -
        ∑ k ∈ Finset.range N, V k * X * (UZ_exp_inv - 1) * W (N - k) := by
    have hVkUZ : ∀ k : ℕ, V k * UZ = V (k + 1) + V (k + 1) * (Uinv - 1) := fun k => by
      have h1 : V (k + 1) * Uinv = V k * UZ := by
        simp only [V, pow_succ, Matrix.mul_assoc, hU_mul_inv, Matrix.mul_one]
      rw [mul_sub, Matrix.mul_one, h1]; abel
    have hUZW : ∀ k : ℕ, k < N →
        UZ * W (N - 1 - k) = W (N - k) + (UZ_exp_inv - 1) * W (N - k) := fun k hk => by
      have hexp : N - k = (N - 1 - k) + 1 := by omega
      have h1 : UZ_exp_inv * W (N - k) = UZ * W (N - 1 - k) := by
        rw [hexp]
        simp only [W, pow_succ']
        have hcomm2 : Commute UZ_exp_inv UZ := (hcomm_UHZ.symm.smul_left _).exp_left
        calc UZ_exp_inv * (UZ * UZ_exp * (UZ * UZ_exp) ^ (N - 1 - k))
            = (UZ_exp_inv * UZ) * UZ_exp * (UZ * UZ_exp) ^ (N - 1 - k) := by
              simp only [Matrix.mul_assoc]
          _ = (UZ * UZ_exp_inv) * UZ_exp * (UZ * UZ_exp) ^ (N - 1 - k) := by rw [hcomm2.eq]
          _ = UZ * (UZ_exp_inv * UZ_exp) * (UZ * UZ_exp) ^ (N - 1 - k) := by
              simp only [Matrix.mul_assoc]
          _ = UZ * (UZ * UZ_exp) ^ (N - 1 - k) := by rw [hUZ_exp_inv_mul, Matrix.mul_one]
      rw [sub_mul, Matrix.one_mul, h1]; abel
    have htelesum :
        ∑ k ∈ Finset.range N, (V (k + 1) * X * W (N - 1 - k) - V k * X * W (N - k)) =
          V N * X - X * W N := by
      let f : ℕ → Matrix n n ℂ := fun k => V k * X * W (N - k)
      have hcongr : ∀ k ∈ Finset.range N,
          V (k + 1) * X * W (N - 1 - k) - V k * X * W (N - k) = f (k + 1) - f k := fun k hk => by
        have hk' : k < N := Finset.mem_range.mp hk
        have : N - (k + 1) = N - 1 - k := by omega
        simp only [f, this]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_range_sub f N]
      simp [f, V, W]
    rw [← htelesum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k < N := Finset.mem_range.mp hk
    calc V k * (UZ * X - X * UZ) * W (N - 1 - k)
        = (V k * UZ) * X * W (N - 1 - k) - V k * X * (UZ * W (N - 1 - k)) := by
          simp only [mul_sub, sub_mul, Matrix.mul_assoc]
      _ = (V (k + 1) + V (k + 1) * (Uinv - 1)) * X * W (N - 1 - k) -
          V k * X * (W (N - k) + (UZ_exp_inv - 1) * W (N - k)) := by
          rw [hVkUZ k, hUZW k hk']
      _ = V (k + 1) * X * W (N - 1 - k) - V k * X * W (N - k) +
          V (k + 1) * (Uinv - 1) * X * W (N - 1 - k) -
          V k * X * (UZ_exp_inv - 1) * W (N - k) := by
          simp only [add_mul, mul_add, Matrix.mul_assoc]
          abel
  -- Bound each piece of `‖V N - W N‖`.
  have hparts_norm :
      ‖∑ k ∈ Finset.range N, V k * (UZ * X - X * UZ) * W (N - 1 - k)‖ ≤
        2 * ‖X‖ + 2 * t * ‖H‖ * ‖X‖ := by
    rw [hsum_parts]
    have h1 : ‖V N * X - X * W N‖ ≤ 2 * ‖X‖ := by
      refine (norm_sub_le _ _).trans ?_
      have ha : ‖V N * X‖ ≤ ‖X‖ := by
        calc ‖V N * X‖ ≤ ‖V N‖ * ‖X‖ := Matrix.l2_opNorm_mul _ _
          _ ≤ 1 * ‖X‖ := mul_le_mul_of_nonneg_right (hV_norm N) (norm_nonneg _)
          _ = ‖X‖ := one_mul _
      have hb : ‖X * W N‖ ≤ ‖X‖ := by
        calc ‖X * W N‖ ≤ ‖X‖ * ‖W N‖ := Matrix.l2_opNorm_mul _ _
          _ ≤ ‖X‖ * 1 := mul_le_mul_of_nonneg_left (hW_norm N) (norm_nonneg _)
          _ = ‖X‖ := mul_one _
      linarith
    have h2 : ‖∑ k ∈ Finset.range N, V (k + 1) * (Uinv - 1) * X * W (N - 1 - k)‖ ≤
        t * ‖H‖ * ‖X‖ := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ k ∈ Finset.range N, ‖V (k + 1) * (Uinv - 1) * X * W (N - 1 - k)‖
          ≤ ∑ _k ∈ Finset.range N, Δt * ‖H‖ * ‖X‖ := by
            refine Finset.sum_le_sum fun k _ => ?_
            calc ‖V (k + 1) * (Uinv - 1) * X * W (N - 1 - k)‖
                ≤ ‖V (k + 1) * (Uinv - 1) * X‖ * ‖W (N - 1 - k)‖ := Matrix.l2_opNorm_mul _ _
              _ ≤ (‖V (k + 1) * (Uinv - 1)‖ * ‖X‖) * ‖W (N - 1 - k)‖ := by
                  gcongr; exact Matrix.l2_opNorm_mul _ _
              _ ≤ ((‖V (k + 1)‖ * ‖Uinv - 1‖) * ‖X‖) * ‖W (N - 1 - k)‖ := by
                  gcongr; exact Matrix.l2_opNorm_mul _ _
              _ ≤ ((1 * (Δt * ‖H‖)) * ‖X‖) * 1 := by
                  gcongr
                  · exact hV_norm (k + 1)
                  · exact hW_norm (N - 1 - k)
              _ = Δt * ‖H‖ * ‖X‖ := by ring
        _ = (N : ℝ) * (Δt * ‖H‖ * ‖X‖) := by simp
        _ = t * ‖H‖ * ‖X‖ := by simp only [Δt]; field_simp [hNne]
    have h3 : ‖∑ k ∈ Finset.range N, V k * X * (UZ_exp_inv - 1) * W (N - k)‖ ≤
        t * ‖H‖ * ‖X‖ := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ k ∈ Finset.range N, ‖V k * X * (UZ_exp_inv - 1) * W (N - k)‖
          ≤ ∑ _k ∈ Finset.range N, Δt * ‖H‖ * ‖X‖ := by
            refine Finset.sum_le_sum fun k _ => ?_
            calc ‖V k * X * (UZ_exp_inv - 1) * W (N - k)‖
                ≤ ‖V k * X * (UZ_exp_inv - 1)‖ * ‖W (N - k)‖ := Matrix.l2_opNorm_mul _ _
              _ ≤ (‖V k * X‖ * ‖UZ_exp_inv - 1‖) * ‖W (N - k)‖ := by
                  gcongr; exact Matrix.l2_opNorm_mul _ _
              _ ≤ ((‖V k‖ * ‖X‖) * ‖UZ_exp_inv - 1‖) * ‖W (N - k)‖ := by
                  gcongr; exact Matrix.l2_opNorm_mul _ _
              _ ≤ ((1 * ‖X‖) * (Δt * ‖H‖)) * 1 := by
                  gcongr
                  · exact hV_norm k
                  · exact hW_norm (N - k)
              _ = Δt * ‖H‖ * ‖X‖ := by ring
        _ = (N : ℝ) * (Δt * ‖H‖ * ‖X‖) := by simp
        _ = t * ‖H‖ * ‖X‖ := by simp only [Δt]; field_simp [hNne]
    calc ‖(V N * X - X * W N) +
            ∑ k ∈ Finset.range N, V (k + 1) * (Uinv - 1) * X * W (N - 1 - k) -
            ∑ k ∈ Finset.range N, V k * X * (UZ_exp_inv - 1) * W (N - k)‖
        ≤ ‖(V N * X - X * W N) +
            ∑ k ∈ Finset.range N, V (k + 1) * (Uinv - 1) * X * W (N - 1 - k)‖ +
          ‖∑ k ∈ Finset.range N, V k * X * (UZ_exp_inv - 1) * W (N - k)‖ := norm_sub_le _ _
      _ ≤ ‖V N * X - X * W N‖ +
            ‖∑ k ∈ Finset.range N, V (k + 1) * (Uinv - 1) * X * W (N - 1 - k)‖ +
            ‖∑ k ∈ Finset.range N, V k * X * (UZ_exp_inv - 1) * W (N - k)‖ := by
          gcongr; exact norm_add_le _ _
      _ ≤ 2 * ‖X‖ + t * ‖H‖ * ‖X‖ + t * ‖H‖ * ‖X‖ := by linarith
      _ = 2 * ‖X‖ + 2 * t * ‖H‖ * ‖X‖ := by ring
  have hrem_sum_norm :
      ‖∑ k ∈ Finset.range N, V k * (UZ * RΔ) * W (N - 1 - k)‖ ≤ t ^ 2 * ‖H‖ ^ 2 / (N : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ k ∈ Finset.range N, ‖V k * (UZ * RΔ) * W (N - 1 - k)‖
        ≤ ∑ _k ∈ Finset.range N, Δt ^ 2 * ‖H‖ ^ 2 := by
          refine Finset.sum_le_sum fun k _ => ?_
          calc ‖V k * (UZ * RΔ) * W (N - 1 - k)‖
              ≤ ‖V k * (UZ * RΔ)‖ * ‖W (N - 1 - k)‖ := Matrix.l2_opNorm_mul _ _
            _ ≤ (‖V k‖ * ‖UZ * RΔ‖) * ‖W (N - 1 - k)‖ := by
                gcongr; exact Matrix.l2_opNorm_mul _ _
            _ = (‖V k‖ * ‖RΔ‖) * ‖W (N - 1 - k)‖ := by rw [norm_mul_unitary_left hUZ_unit]
            _ ≤ (1 * (Δt ^ 2 * ‖H‖ ^ 2)) * 1 := by
                gcongr
                · exact hV_norm k
                · exact hW_norm (N - 1 - k)
            _ = Δt ^ 2 * ‖H‖ ^ 2 := by ring
      _ = (N : ℝ) * (Δt ^ 2 * ‖H‖ ^ 2) := by simp
      _ = t ^ 2 * ‖H‖ ^ 2 / (N : ℝ) := by simp only [Δt]; field_simp [hNne]
  -- Combine bounds and compare to `(2/N)(√m / η + 1) t ‖H‖ (1 + 2 t ‖H‖)`.
  rw [show (UZ * U) ^ N = V N from rfl, ← hWN, hVN_sub_WN]
  have hfinal : ‖(-Complex.I * (Δt : ℂ)) •
        (∑ k ∈ Finset.range N, V k * (UZ * X - X * UZ) * W (N - 1 - k)) +
        ∑ k ∈ Finset.range N, V k * (UZ * RΔ) * W (N - 1 - k)‖ ≤
      Δt * (2 * ‖X‖ + 2 * t * ‖H‖ * ‖X‖) + t ^ 2 * ‖H‖ ^ 2 / (N : ℝ) := by
    refine (norm_add_le _ _).trans (add_le_add ?_ hrem_sum_norm)
    rw [norm_smul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hΔt]
    exact mul_le_mul_of_nonneg_left hparts_norm hΔt
  refine hfinal.trans ?_
  have hstepX : Δt * (2 * ‖X‖ + 2 * t * ‖H‖ * ‖X‖) ≤
      (2 / (N : ℝ)) * (Real.sqrt (Fintype.card κ : ℝ) / η) * (t * ‖H‖) * (1 + t * ‖H‖) := by
    have hfac : Δt * (2 * ‖X‖ + 2 * t * ‖H‖ * ‖X‖) = (2 * Δt * (1 + t * ‖H‖)) * ‖X‖ := by ring
    rw [hfac]
    calc (2 * Δt * (1 + t * ‖H‖)) * ‖X‖
        ≤ (2 * Δt * (1 + t * ‖H‖)) * (Real.sqrt (Fintype.card κ : ℝ) / η * ‖H‖) := by
          refine mul_le_mul_of_nonneg_left hX_norm (by positivity)
      _ = (2 / (N : ℝ)) * (Real.sqrt (Fintype.card κ : ℝ) / η) * (t * ‖H‖) * (1 + t * ‖H‖) := by
          simp only [Δt]; ring
  have hcomp :
      (2 / (N : ℝ)) * (Real.sqrt (Fintype.card κ : ℝ) / η) * (t * ‖H‖) * (1 + t * ‖H‖) +
        t ^ 2 * ‖H‖ ^ 2 / (N : ℝ) ≤
      (2 / (N : ℝ)) * (Real.sqrt (Fintype.card κ : ℝ) / η + 1) * (t * ‖H‖) * (1 + 2 * t * ‖H‖) := by
    have hdiff_eq :
        (2 / (N : ℝ)) * (Real.sqrt (Fintype.card κ : ℝ) / η + 1) * (t * ‖H‖) * (1 + 2 * t * ‖H‖) -
          ((2 / (N : ℝ)) * (Real.sqrt (Fintype.card κ : ℝ) / η) * (t * ‖H‖) * (1 + t * ‖H‖) +
            t ^ 2 * ‖H‖ ^ 2 / (N : ℝ)) =
        (2 / (N : ℝ)) * (Real.sqrt (Fintype.card κ : ℝ) / η) * (t * ‖H‖) ^ 2 +
          (2 / (N : ℝ)) * (t * ‖H‖) + (3 / (N : ℝ)) * (t * ‖H‖) ^ 2 := by ring
    have hdiff_nonneg :
        0 ≤ (2 / (N : ℝ)) * (Real.sqrt (Fintype.card κ : ℝ) / η) * (t * ‖H‖) ^ 2 +
            (2 / (N : ℝ)) * (t * ‖H‖) + (3 / (N : ℝ)) * (t * ‖H‖) ^ 2 := by positivity
    linarith
  linarith

/-! ### Application to `R̃ = P̃₁ - P̃₂` (Section 2.1, lines 231–235; Appendix D, lines 653–666) -/

/-- Complementary orthogonal projector `P̃₂ = 1 - P̃ = 1 ⊗ (1 - P)` (Appendix D, line 654). -/
noncomputable def extendedComplementProj {ι α : Type*} [DecidableEq ι] [Fintype α] [DecidableEq α]
    (h : α → ℝ) : Matrix (ι × α) (ι × α) ℂ :=
  (1 : Matrix (ι × α) (ι × α) ℂ) - extendedProj h

/-- Unitary-kick Zeno error bound for `R̃ = P̃₁ - P̃₂` (Appendix D, Eq. 665):
`‖(R̃ Ũ(t/N))^N - R̃^N exp(-i λ t (P̃₁ H̃ P̃₁ + P̃₂ H̃ P̃₂))‖ ≤`
`(2/N)(1/√2 + 1) λ t (1 + 2 λ t)`. -/
theorem unitaryKicks_zeno_error_bound {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] {h : α → ℝ} (hh : ∀ j, 0 ≤ h j) (hlam : 0 < totalWeight h)
    {H : α → Matrix ι ι ℂ} (hH : ∀ j, (H j).IsHermitian) (hnorm : ∀ j, ‖H j‖ ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) {N : ℕ} (hN : 0 < N) :
    let P1 := extendedProj (ι := ι) h
    let P2 := extendedComplementProj (ι := ι) h
    ‖(extendedReflection h * selectUnitary h H (t / (N : ℝ))) ^ N -
        extendedReflection h ^ N *
          NormedSpace.exp ((-Complex.I * (t : ℂ)) •
            ((totalWeight h : ℂ) • (P1 * extendedHamiltonian H * P1 +
              P2 * extendedHamiltonian H * P2)))‖ ≤
      (2 / (N : ℝ)) * (1 / Real.sqrt 2 + 1) * (totalWeight h * t) *
        (1 + 2 * totalWeight h * t) := by
  intro P1 P2
  have hP1 : IsOrthogonalProj P1 := isOrthogonalProj_extendedProj hh hlam
  have hP2 : IsOrthogonalProj P2 := by
    rw [isOrthogonalProj_iff]
    refine ⟨?_, ?_⟩
    · rw [Matrix.IsHermitian, show P2 = 1 - P1 from rfl, Matrix.conjTranspose_sub,
        Matrix.conjTranspose_one, hP1.isHermitian.eq]
    · simp only [P2, P1, extendedComplementProj, sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one,
        hP1.mul_self]
      abel
  let μ : Bool → ℂ := fun b => if b then 1 else -1
  let P : Bool → Matrix (ι × α) (ι × α) ℂ := fun b => if b then P1 else P2
  have hμ_unit : ∀ b : Bool, ‖μ b‖ = 1 := fun b => by cases b <;> simp [μ]
  have hP_proj : ∀ b : Bool, IsOrthogonalProj (P b) := fun b => by cases b <;> assumption
  have hP_orth : ∀ b₁ b₂ : Bool, b₁ ≠ b₂ → P b₁ * P b₂ = 0 := fun b₁ b₂ hne => by
    cases b₁ <;> cases b₂
    · exact absurd rfl hne
    · simp only [P, P2, P1, extendedComplementProj, Bool.false_eq_true, ↓reduceIte, sub_mul,
        Matrix.one_mul, hP1.mul_self, sub_self]
    · simp only [P, P2, P1, extendedComplementProj, Bool.false_eq_true, ↓reduceIte, mul_sub,
        Matrix.mul_one, hP1.mul_self, sub_self]
    · exact absurd rfl hne
  have hP_sum : ∑ b : Bool, P b = 1 := by
    simp only [Fintype.sum_bool, P, P2, P1, extendedComplementProj, ↓reduceIte, Bool.false_eq_true]
    abel
  have hUZ_eq : kickUnitary μ P = extendedReflection h := by
    simp only [kickUnitary, Fintype.sum_bool, μ, P, P2, P1, extendedComplementProj, ↓reduceIte,
      Bool.false_eq_true, one_smul, neg_one_smul, extendedReflection_eq_two_mul_sub_one, two_smul]
    abel
  have hlamH_herm : ((totalWeight h : ℂ) • extendedHamiltonian H).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, (extendedHamiltonian_isHermitian hH).eq]
    simp
  have hHZ_eq : zenoEffectiveHamiltonian P ((totalWeight h : ℂ) • extendedHamiltonian H) =
      (totalWeight h : ℂ) •
        (P1 * extendedHamiltonian H * P1 + P2 * extendedHamiltonian H * P2) := by
    simp only [zenoEffectiveHamiltonian, Fintype.sum_bool, P, ↓reduceIte, Bool.false_eq_true,
      Matrix.mul_smul, Matrix.smul_mul, smul_add]
  have hgap : ∀ b₁ b₂ : Bool, b₁ ≠ b₂ → (2 : ℝ) ≤ ‖μ b₁ - μ b₂‖ := fun b₁ b₂ hne => by
    cases b₁ <;> cases b₂
    · exact absurd rfl hne
    · simp only [μ, Bool.false_eq_true, ↓reduceIte]
      have hsub : (-1 : ℂ) - 1 = (-2 : ℂ) := by norm_num
      rw [hsub]; norm_num
    · simp only [μ, Bool.false_eq_true, ↓reduceIte]
      have hsub : (1 : ℂ) - (-1) = (2 : ℂ) := by norm_num
      rw [hsub]; norm_num
    · exact absurd rfl hne
  have hgen := unitaryKicks_general_error_bound hμ_unit hP_proj hP_orth hP_sum hlamH_herm
    (by norm_num : (0 : ℝ) < 2) hgap ht hN
  have hsel : selectUnitary h H (t / (N : ℝ)) =
      NormedSpace.exp ((-Complex.I * ((t / (N : ℝ) : ℝ) : ℂ)) •
        ((totalWeight h : ℂ) • extendedHamiltonian H)) := by
    rw [selectUnitary_eq_exp, smul_smul]
    have hc : -Complex.I * ((totalWeight h * (t / (N : ℝ)) : ℝ) : ℂ) =
        (-Complex.I * ((t / (N : ℝ) : ℝ) : ℂ)) * (totalWeight h : ℂ) := by
      push_cast; ring
    rw [hc]
  rw [← hUZ_eq, hsel, ← hHZ_eq]
  refine hgen.trans ?_
  have hsqrt : Real.sqrt (Fintype.card Bool : ℝ) / 2 = 1 / Real.sqrt 2 := by
    simp only [Fintype.card_bool, Nat.cast_ofNat]
    have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hs]
    rw [Real.sq_sqrt (by norm_num)]
  rw [hsqrt]
  have hnorm_lam : ‖(totalWeight h : ℂ) • extendedHamiltonian H‖ ≤ totalWeight h := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hlam.le]
    simpa using mul_le_mul_of_nonneg_left (l2_opNorm_extendedHamiltonian_le hnorm) hlam.le
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hc1 : 0 ≤ (2 / (N : ℝ)) * (1 / Real.sqrt 2 + 1) := by positivity
  have hprod : t * ‖(totalWeight h : ℂ) • extendedHamiltonian H‖ ≤ totalWeight h * t := by
    calc t * ‖(totalWeight h : ℂ) • extendedHamiltonian H‖ ≤ t * totalWeight h :=
          mul_le_mul_of_nonneg_left hnorm_lam ht
      _ = totalWeight h * t := mul_comm _ _
  have h12 : 1 + 2 * t * ‖(totalWeight h : ℂ) • extendedHamiltonian H‖ ≤
      1 + 2 * totalWeight h * t := by
    nlinarith
  have hmul :
      (t * ‖(totalWeight h : ℂ) • extendedHamiltonian H‖) *
        (1 + 2 * t * ‖(totalWeight h : ℂ) • extendedHamiltonian H‖) ≤
      (totalWeight h * t) * (1 + 2 * totalWeight h * t) :=
    mul_le_mul hprod h12 (by positivity) (by positivity)
  nlinarith

/-- Action of the effective unitary-kick evolution on the Zeno subspace state `|ψ₀⟩ ⊗ |φ⟩`
(Appendix D, Eqs. 657–660):
`R̃^N exp(-i λ t (P̃₁ H̃ P̃₁ + P̃₂ H̃ P̃₂)) (|ψ₀⟩ ⊗ |φ⟩) = (e^{-i H t} |ψ₀⟩) ⊗ |φ⟩`. -/
theorem unitaryKicks_target_action {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] {h : α → ℝ} (hh : ∀ j, 0 ≤ h j) (hlam : 0 < totalWeight h)
    (H : α → Matrix ι ι ℂ) (t : ℝ) (N : ℕ) (ψ₀ : EuclideanSpace ℂ ι) :
    let P1 := extendedProj (ι := ι) h
    let P2 := extendedComplementProj (ι := ι) h
    Matrix.toEuclideanCLM (n := ι × α) (𝕜 := ℂ)
        (extendedReflection h ^ N *
          NormedSpace.exp ((-Complex.I * (t : ℂ)) •
            ((totalWeight h : ℂ) • (P1 * extendedHamiltonian H * P1 +
              P2 * extendedHamiltonian H * P2))))
        (Cslib.Quantum.prodState ψ₀ (prepareState h)) =
      Cslib.Quantum.prodState
        (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)
          (NormedSpace.exp ((-Complex.I * (t : ℂ)) • totalHamiltonian h H)) ψ₀)
        (prepareState h) := by
  intro P1 P2
  have hP1 : IsOrthogonalProj P1 := isOrthogonalProj_extendedProj hh hlam
  have hP1P2 : P1 * P2 = 0 := by
    simp only [P2, P1, extendedComplementProj, mul_sub, Matrix.mul_one, hP1.mul_self, sub_self]
  have hP2P1 : P2 * P1 = 0 := by
    simp only [P2, P1, extendedComplementProj, sub_mul, Matrix.one_mul, hP1.mul_self, sub_self]
  set A1 := (-Complex.I * (t : ℂ)) • ((totalWeight h : ℂ) • (P1 * extendedHamiltonian H * P1))
  set A2 := (-Complex.I * (t : ℂ)) • ((totalWeight h : ℂ) • (P2 * extendedHamiltonian H * P2))
  have hcomm12 : Commute A1 A2 := by
    have h12 : (P1 * extendedHamiltonian H * P1) * (P2 * extendedHamiltonian H * P2) = 0 := by
      calc _ = P1 * extendedHamiltonian H * (P1 * P2) * extendedHamiltonian H * P2 := by
            simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hP1P2]; simp
    have h21 : (P2 * extendedHamiltonian H * P2) * (P1 * extendedHamiltonian H * P1) = 0 := by
      calc _ = P2 * extendedHamiltonian H * (P2 * P1) * extendedHamiltonian H * P1 := by
            simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hP2P1]; simp
    rw [Commute, SemiconjBy]
    simp only [A1, A2, Matrix.smul_mul, Matrix.mul_smul, h12, h21, smul_zero]
  have hexp_split : NormedSpace.exp (A1 + A2) = NormedSpace.exp A1 * NormedSpace.exp A2 :=
    matrix_exp_add_of_commute hcomm12
  -- Show `exp A2 * P1 = P1`.
  have hexp2_P1 : NormedSpace.exp A2 * P1 = P1 := by
    have hA2P1 : A2 * P1 = 0 := by
      simp only [A2, Matrix.smul_mul, Matrix.mul_assoc, hP2P1, Matrix.mul_zero, smul_zero]
    have hpow : ∀ k : ℕ, A2 ^ k * P1 = if k = 0 then P1 else 0 := by
      intro k
      cases k with
      | zero => simp
      | succ k => rw [pow_succ, Matrix.mul_assoc, hA2P1, Matrix.mul_zero]; simp
    have hsumL : HasSum (fun k : ℕ => ((k.factorial : ℂ)⁻¹ • A2 ^ k) * P1)
        (NormedSpace.exp A2 * P1) := by
      have h := (NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) A2).mul_right P1
      refine h.congr_fun fun k => ?_
      simp [NormedSpace.expSeries_apply_eq]
    have hsumR : HasSum (fun k : ℕ => if k = 0 then P1 else 0) P1 :=
      hasSum_ite_eq 0 P1
    have hsumL' : HasSum (fun k : ℕ => if k = 0 then P1 else 0) (NormedSpace.exp A2 * P1) := by
      refine hsumL.congr_fun fun k => ?_
      rw [Matrix.smul_mul, hpow k]
      cases k <;> simp
    exact hsumL'.unique hsumR
  -- Show `R̃^N * P1 = P1`.
  have hRN_P1 : extendedReflection h ^ N * P1 = P1 := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [pow_succ', Matrix.mul_assoc, ih]
      exact extendedReflection_mul_extendedProj hh hlam
  -- Show `exp A1 * P1 = exp(-i H t) ⊗ P`.
  have hexp1_P1 : NormedSpace.exp A1 * P1 =
      NormedSpace.exp ((-Complex.I * (t : ℂ)) • totalHamiltonian h H) ⊗ₖ ancillaProj h := by
    have hA1_eq : A1 = ((-Complex.I * (t : ℂ)) • totalHamiltonian h H) ⊗ₖ ancillaProj h := by
      simp only [A1, P1,
        totalWeight_smul_extendedProj_mul_extendedHamiltonian_mul_extendedProj hh hlam H,
        Matrix.smul_kronecker]
    rw [hA1_eq, show P1 = (1 : Matrix ι ι ℂ) ⊗ₖ ancillaProj h from extendedProj_eq_kronecker h]
    exact exp_kronecker_idem_mul _ (isOrthogonalProj_ancillaProj hh hlam).mul_self
  have hmat :
      extendedReflection h ^ N * NormedSpace.exp (A1 + A2) * P1 =
        NormedSpace.exp ((-Complex.I * (t : ℂ)) • totalHamiltonian h H) ⊗ₖ ancillaProj h := by
    rw [hexp_split, Matrix.mul_assoc, Matrix.mul_assoc, hexp2_P1, ← Matrix.mul_assoc,
      Matrix.mul_assoc (extendedReflection h ^ N), hexp1_P1]
    have hRP_eq : extendedReflection h ^ N *
        (NormedSpace.exp ((-Complex.I * (t : ℂ)) • totalHamiltonian h H) ⊗ₖ ancillaProj h) =
        NormedSpace.exp ((-Complex.I * (t : ℂ)) • totalHamiltonian h H) ⊗ₖ ancillaProj h := by
      have hcommR : Commute (extendedReflection h ^ N)
          (NormedSpace.exp ((-Complex.I * (t : ℂ)) • totalHamiltonian h H) ⊗ₖ
            (1 : Matrix α α ℂ)) := by
        have h1 : Commute (extendedReflection h)
            (NormedSpace.exp ((-Complex.I * (t : ℂ)) • totalHamiltonian h H) ⊗ₖ
              (1 : Matrix α α ℂ)) := by
          rw [Commute, SemiconjBy, extendedReflection_eq_kronecker, ← Matrix.mul_kronecker_mul,
            ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one,
            Matrix.one_mul]
        exact h1.pow_left N
      have hfact :
          NormedSpace.exp ((-Complex.I * (t : ℂ)) • totalHamiltonian h H) ⊗ₖ ancillaProj h =
          (NormedSpace.exp ((-Complex.I * (t : ℂ)) • totalHamiltonian h H) ⊗ₖ (1 : Matrix α α ℂ)) *
            P1 := by
        rw [show P1 = (1 : Matrix ι ι ℂ) ⊗ₖ ancillaProj h from extendedProj_eq_kronecker h,
          ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
      rw [hfact, ← Matrix.mul_assoc, hcommR.eq, Matrix.mul_assoc, hRN_P1]
    exact hRP_eq
  set v := Cslib.Quantum.prodState ψ₀ (prepareState h)
  have hPv : Matrix.toEuclideanCLM (n := ι × α) (𝕜 := ℂ) P1 v = v :=
    extendedProj_toEuclideanCLM_prodState hh hlam ψ₀
  have hsum_A : (-Complex.I * (t : ℂ)) •
      ((totalWeight h : ℂ) • (P1 * extendedHamiltonian H * P1 +
        P2 * extendedHamiltonian H * P2)) = A1 + A2 := by
    simp only [A1, A2, smul_add]
  rw [hsum_A]
  calc Matrix.toEuclideanCLM (n := ι × α) (𝕜 := ℂ)
          (extendedReflection h ^ N * NormedSpace.exp (A1 + A2)) v
      = Matrix.toEuclideanCLM (n := ι × α) (𝕜 := ℂ)
          (extendedReflection h ^ N * NormedSpace.exp (A1 + A2))
          (Matrix.toEuclideanCLM (n := ι × α) (𝕜 := ℂ) P1 v) := by rw [hPv]
    _ = Matrix.toEuclideanCLM (n := ι × α) (𝕜 := ℂ)
          (extendedReflection h ^ N * NormedSpace.exp (A1 + A2) * P1) v := by
        conv_rhs => rw [map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    _ = Matrix.toEuclideanCLM (n := ι × α) (𝕜 := ℂ)
          (NormedSpace.exp ((-Complex.I * (t : ℂ)) • totalHamiltonian h H) ⊗ₖ ancillaProj h) v := by
        rw [hmat]
    _ = Cslib.Quantum.prodState
          (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)
            (NormedSpace.exp ((-Complex.I * (t : ℂ)) • totalHamiltonian h H)) ψ₀)
          (prepareState h) := by
        ext p
        rw [Matrix.ofLp_toEuclideanCLM, Cslib.Quantum.kronecker_mulVec_prodState,
          ancillaProj_mulVec_prepareState hh hlam, Cslib.Quantum.prodState_apply,
          Matrix.ofLp_toEuclideanCLM]

/-- Quantitative state error bound for unitary-kick Hamiltonian simulation (Section 2.1, line 235;
Appendix D, Eq. 665). -/
theorem unitaryKicks_zeno_state_error_bound {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] {h : α → ℝ} (hh : ∀ j, 0 ≤ h j) (hlam : 0 < totalWeight h)
    {H : α → Matrix ι ι ℂ} (hH : ∀ j, (H j).IsHermitian) (hnorm : ∀ j, ‖H j‖ ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) {N : ℕ} (hN : 0 < N) (ψ₀ : EuclideanSpace ℂ ι) :
    ‖Matrix.toEuclideanCLM (n := ι × α) (𝕜 := ℂ)
        ((extendedReflection h * selectUnitary h H (t / (N : ℝ))) ^ N)
        (Cslib.Quantum.prodState ψ₀ (prepareState h)) -
      Cslib.Quantum.prodState
        (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)
          (NormedSpace.exp ((-Complex.I * (t : ℂ)) • totalHamiltonian h H)) ψ₀)
        (prepareState h)‖ ≤
      (2 / (N : ℝ)) * (1 / Real.sqrt 2 + 1) * (totalWeight h * t) *
        (1 + 2 * totalWeight h * t) * ‖ψ₀‖ := by
  rw [← unitaryKicks_target_action hh hlam H t N ψ₀, ← sub_apply, ← map_sub]
  have hv_norm : ‖Cslib.Quantum.prodState ψ₀ (prepareState h)‖ = ‖ψ₀‖ := by
    rw [Cslib.Quantum.norm_prodState, norm_prepareState hh hlam, mul_one]
  calc ‖Matrix.toEuclideanCLM (n := ι × α) (𝕜 := ℂ) _ (Cslib.Quantum.prodState ψ₀ (prepareState h))‖
      ≤ ‖Matrix.toEuclideanCLM (n := ι × α) (𝕜 := ℂ)
          ((extendedReflection h * selectUnitary h H (t / (N : ℝ))) ^ N -
            extendedReflection h ^ N *
              NormedSpace.exp ((-Complex.I * (t : ℂ)) •
                ((totalWeight h : ℂ) •
                  (extendedProj h * extendedHamiltonian H * extendedProj h +
                    extendedComplementProj h * extendedHamiltonian H *
                      extendedComplementProj h))))‖ *
          ‖Cslib.Quantum.prodState ψ₀ (prepareState h)‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ _ := by
        rw [Matrix.l2_opNorm_toEuclideanCLM, hv_norm]
        exact mul_le_mul_of_nonneg_right
          (unitaryKicks_zeno_error_bound hh hlam hH hnorm ht hN) (norm_nonneg _)

/-- Unitary-kick Zeno limit on `|ψ₀⟩ ⊗ |φ⟩` (Section 2.1, Eq. 233; Appendix D, Eqs. 657–660):
`lim_{N → ∞} (R̃ Ũ(t/N))^N (|ψ₀⟩ ⊗ |φ⟩) = (e^{-i H t} |ψ₀⟩) ⊗ |φ⟩`. -/
theorem tendsto_unitaryKicks_zeno_state {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] {h : α → ℝ} (hh : ∀ j, 0 ≤ h j) (hlam : 0 < totalWeight h)
    {H : α → Matrix ι ι ℂ} (hH : ∀ j, (H j).IsHermitian) (hnorm : ∀ j, ‖H j‖ ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (ψ₀ : EuclideanSpace ℂ ι) :
    Filter.Tendsto
      (fun N : ℕ =>
        Matrix.toEuclideanCLM (n := ι × α) (𝕜 := ℂ)
          ((extendedReflection h * selectUnitary h H (t / (N : ℝ))) ^ N)
          (Cslib.Quantum.prodState ψ₀ (prepareState h)))
      Filter.atTop
      (𝓝 (Cslib.Quantum.prodState
        (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)
          (NormedSpace.exp ((-Complex.I * (t : ℂ)) • totalHamiltonian h H)) ψ₀)
        (prepareState h))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  set C : ℝ := 2 * (1 / Real.sqrt 2 + 1) * (totalWeight h * t) *
    (1 + 2 * totalWeight h * t) * ‖ψ₀‖
  refine squeeze_zero_norm' (a := fun N : ℕ => C * ((N : ℝ)⁻¹)) ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop 0] with N hN
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    refine (unitaryKicks_zeno_state_error_bound hh hlam hH hnorm ht hN ψ₀).trans_eq ?_
    simp only [C]; ring
  · simpa using (tendsto_const_nhds (x := C)).mul tendsto_inv_atTop_nhds_zero_nat

/-! ### Rank-1 Complementary Subspace Formula (`L = 2`) and Non-Rank-1 Note (`L ≥ 3`) -/

/-- When the complementary projector `1 - P` is rank-1, i.e., `1 - P = |φ⊥⟩⟨φ⊥|` (as holds for
`L = 2`), `λ P̃₂ H̃ P̃₂ = H^⊥ ⊗ |φ⊥⟩⟨φ⊥|` with `H^⊥ = λ ∑_j |⟨j|φ⊥⟩|^2 H_j`
(Appendix D, lines 658–662). -/
theorem rankOne_perp_hamiltonian_eq {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] (h : α → ℝ) (H : α → Matrix ι ι ℂ)
    {φperp : EuclideanSpace ℂ α}
    (hperp : (1 : Matrix α α ℂ) - ancillaProj h = Cslib.Quantum.pureState φperp) :
    let P2 := extendedComplementProj (ι := ι) h
    let Hperp : Matrix ι ι ℂ :=
      (totalWeight h : ℂ) • ∑ j : α, ((‖φperp.ofLp j‖ ^ 2 : ℝ) : ℂ) • H j
    (totalWeight h : ℂ) • (P2 * extendedHamiltonian H * P2) =
      Hperp ⊗ₖ Cslib.Quantum.pureState φperp := by
  intro P2 Hperp
  have hP2_eq : P2 = (1 : Matrix ι ι ℂ) ⊗ₖ Cslib.Quantum.pureState φperp := by
    rw [← hperp]
    ext ⟨i, a⟩ ⟨i', b⟩
    simp only [P2, extendedComplementProj, extendedProj_eq_kronecker, Matrix.sub_apply,
      Matrix.one_apply, Matrix.kroneckerMap_apply, Prod.mk.injEq]
    by_cases hi : i = i'
    · subst hi; simp
    · simp [hi]
  have hsand : ∀ j : α,
      Cslib.Quantum.pureState φperp * Matrix.single j j (1 : ℂ) * Cslib.Quantum.pureState φperp =
        ((‖φperp.ofLp j‖ ^ 2 : ℝ) : ℂ) • Cslib.Quantum.pureState φperp := by
    intro j
    ext a b
    simp only [Matrix.mul_apply, Cslib.Quantum.pureState_apply, Matrix.single_apply,
      Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single j]
      · simp only [and_self, ↓reduceIte, mul_one]
        have hsq : star (φperp.ofLp j) * φperp.ofLp j = ((‖φperp.ofLp j‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        calc φperp.ofLp a * star (φperp.ofLp j) * (φperp.ofLp j * star (φperp.ofLp b))
            = (star (φperp.ofLp j) * φperp.ofLp j) * (φperp.ofLp a * star (φperp.ofLp b)) := by ring
          _ = ((‖φperp.ofLp j‖ ^ 2 : ℝ) : ℂ) * (φperp.ofLp a * star (φperp.ofLp b)) := by rw [hsq]
      · intro k _ hkj; simp [hkj.symm]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    · intro k _ hkj
      have : ∑ x : α, φperp.ofLp a * star (φperp.ofLp x) *
          (if j = x ∧ j = k then (1 : ℂ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun x _ => ?_
        have : ¬ (j = x ∧ j = k) := fun hx => hkj hx.2.symm
        simp [this]
      rw [this, zero_mul]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  rw [hP2_eq]
  simp only [extendedHamiltonian_eq_sum, extendedTerm_eq_kronecker, Matrix.mul_sum, Matrix.sum_mul,
    Finset.smul_sum]
  rw [show Hperp = ∑ j : α, (totalWeight h : ℂ) • (((‖φperp.ofLp j‖ ^ 2 : ℝ) : ℂ) • H j) by
      simp only [Hperp, Finset.smul_sum],
    sum_kronecker]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    hsand j, Matrix.kronecker_smul, Matrix.smul_kronecker, Matrix.smul_kronecker]

/-- Formalization Note witness (Appendix D, lines 654–662): when `L = |α| ≥ 3`, the complementary
projector `1 - P` has trace `L - 1 ≥ 2` and therefore cannot be written as a rank-1 ket-bra
`|φ⊥⟩⟨φ⊥|` for any ancilla vector `φ⊥`. (The unitary-kick limit and error bound nevertheless hold
for all `L ≥ 1` using `P̃₂ = 1 - P̃`, as proved in `unitaryKicks_zeno_error_bound` and
`tendsto_unitaryKicks_zeno_state`.) -/
theorem complementProj_ne_pureState_of_three_le_card {α : Type*} [Fintype α] [DecidableEq α]
    {h : α → ℝ} (hh : ∀ j, 0 ≤ h j) (hlam : 0 < totalWeight h)
    (hcard : 3 ≤ Fintype.card α) (φperp : EuclideanSpace ℂ α) :
    (1 : Matrix α α ℂ) - ancillaProj h ≠ Cslib.Quantum.pureState φperp := by
  intro heq
  have hP := isOrthogonalProj_ancillaProj hh hlam
  have htrP : (ancillaProj h).trace = 1 := by
    rw [ancillaProj_eq_pureState, Cslib.Quantum.trace_pureState, norm_prepareState hh hlam]; simp
  have htr_sub : ((1 : Matrix α α ℂ) - ancillaProj h).trace = (Fintype.card α : ℂ) - 1 := by
    rw [Matrix.trace_sub, Matrix.trace_one, htrP]
  have htr_eq : (Fintype.card α : ℂ) - 1 = ((‖φperp‖ ^ 2 : ℝ) : ℂ) := by
    rw [← htr_sub, heq, Cslib.Quantum.trace_pureState]
  have hnorm_sq : ‖φperp‖ ^ 2 = (Fintype.card α : ℝ) - 1 := by
    have hre := congrArg Complex.re htr_eq
    simp only [Complex.sub_re, Complex.natCast_re, Complex.one_re, Complex.ofReal_re] at hre
    exact hre.symm
  -- Since `(1 - P)^2 = 1 - P`, `(pureState φperp)^2 = pureState φperp`.
  have hidem : Cslib.Quantum.pureState φperp * Cslib.Quantum.pureState φperp =
      Cslib.Quantum.pureState φperp := by
    rw [← heq]
    simp only [sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, hP.mul_self]
    abel
  -- On the other hand, `(pureState φperp)^2 = ‖φperp‖^2 • pureState φperp`.
  have hsq_pure : Cslib.Quantum.pureState φperp * Cslib.Quantum.pureState φperp =
      ((‖φperp‖ ^ 2 : ℝ) : ℂ) • Cslib.Quantum.pureState φperp := by
    ext a b
    simp only [Matrix.mul_apply, Cslib.Quantum.pureState_apply, Matrix.smul_apply, smul_eq_mul]
    have hsum : ∑ x : α, star (φperp.ofLp x) * φperp.ofLp x = ((‖φperp‖ ^ 2 : ℝ) : ℂ) := by
      rw [EuclideanSpace.norm_sq_eq]
      push_cast
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        ← Complex.ofReal_pow]
    calc ∑ x : α, φperp.ofLp a * star (φperp.ofLp x) * (φperp.ofLp x * star (φperp.ofLp b))
        = (∑ x : α, star (φperp.ofLp x) * φperp.ofLp x) *
            (φperp.ofLp a * star (φperp.ofLp b)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => by ring
      _ = ((‖φperp‖ ^ 2 : ℝ) : ℂ) * (φperp.ofLp a * star (φperp.ofLp b)) := by rw [hsum]
  -- Taking traces gives `‖φperp‖^2 = (‖φperp‖^2)^2`, contradicting `‖φperp‖^2 = L - 1 ≥ 2`.
  have htr2 := congrArg Matrix.trace (hidem.symm.trans hsq_pure)
  rw [Matrix.trace_smul, Cslib.Quantum.trace_pureState, smul_eq_mul] at htr2
  have hre2 := congrArg Complex.re htr2
  simp only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, mul_zero, sub_zero] at hre2
  have hge2 : (2 : ℝ) ≤ ‖φperp‖ ^ 2 := by
    have hc3 : (3 : ℝ) ≤ (Fintype.card α : ℝ) := by exact_mod_cast hcard
    linarith
  nlinarith

end Papers.arxiv_2405_13589
