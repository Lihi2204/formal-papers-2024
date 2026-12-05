module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marvin Richter, Abhishek Y. Dubey, Axel
   Plinge, Christopher Mutschler, Daniel D. Scherer, Michael J. Hartmann, "Quantum Wasserstein
   Compilation: Unitary Compilation using the Quantum Earth Mover's Distance", arXiv:2409.05849,
   https://arxiv.org/abs/2409.05849. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_05849.PauliAndKLocal
import CslibFrontier.Foundations.LinearAlgebra.Matrix.BasicSolution
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discriminator Linear Program and Single-Qubit Euler `U₃` Decomposition

This module formalizes Sections 4.3–4.4 (`main.tex:460-485`) of arXiv:2409.05849:

- **Discriminator linear program (Section 4.4, `main.tex:476-485`)**:
  - Single-qubit Pauli Lipschitz bound `qubitLipschitz_pauliString_le`.
  - Lipschitz soundness `quantumLipschitzNorm_lpHamiltonian_le_one` (`‖H_w‖_L ≤ 1` for every LP
    feasible weight vector `w`) and lower bound `lpW1Dist_le_kLocalW1Dist`.
  - Attainment `isGreatest_lpW1Dist` and existence of an optimal basic feasible solution with at
    most `n` active Pauli operators (`exists_optimal_sparse_lp_solution`, using
    `Matrix.exists_nonneg_mulVec_eq_forall_mulVec_eq_zero` from `CslibFrontier`).
  - Source discrepancy witness `lp_optimal_zero_support_of_eq` showing that `w = 0` is optimal
    with `0 < n` active operators when `ρ = σ` (`n ≥ 1`), clarifying the "only `n` non-zero
    entries" wording in `main.tex:483`.
- **Single-qubit Euler `U₃` decomposition onto `SU(2)` (Section 4.3, `eq:u3-gate`)**:
  `rotZ_mem_specialUnitaryGroup`, `rotY_mem_specialUnitaryGroup`, `u3Gate_mem_specialUnitaryGroup`,
  and surjectivity `exists_u3Gate_eq_of_mem_specialUnitaryGroup`.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only.
-/

public section

namespace Papers.arxiv_2409_05849

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

/-! ### Part 1: Discriminator linear program and `≤ n` sparsity (Section 4.4, `main.tex:476-485`) -/

/-- Single-qubit Lipschitz bound on a Pauli string: `∂ᵢ H_P ≤ 2` if `i ∈ supp P`, and `0`
otherwise. -/
theorem qubitLipschitz_pauliString_le {n : ℕ} (i : Fin n) (P : Fin n → PauliLetter) :
    qubitLipschitz i (pauliString P) ≤ if i ∈ pauliSupport P then (2 : ℝ) else 0 := by
  by_cases hi : i ∈ pauliSupport P
  · simp only [hi, ↓reduceIte]
    have h0 := qubitLipschitz_le i (pauliString P) (K := 0) Matrix.isHermitian_zero
    have hten : tensorIdentityQubit i (0 : Matrix ({j : Fin n // j ≠ i} → Bool) _ ℂ) = 0 := by
      ext x y; simp [tensorIdentityQubit_apply]
    rw [hten, sub_zero] at h0
    linarith [l2_opNorm_pauliString_le_one P]
  · simp only [hi, ↓reduceIte]
    have hPi : P i = .I := by
      by_contra hne
      exact hi (mem_pauliSupport.mpr hne)
    let K : Matrix ({j : Fin n // j ≠ i} → Bool) ({j : Fin n // j ≠ i} → Bool) ℂ :=
      fun u v ↦ ∏ j : {j : Fin n // j ≠ i}, pauliMatrix (P j.1) (u j) (v j)
    have hK : K.IsHermitian := by
      ext u v
      rw [Matrix.conjTranspose_apply]
      dsimp only [K]
      rw [star_prod]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hj := congrFun (congrFun (pauliMatrix_isHermitian (P j.1)).eq (u j)) (v j)
      simpa [Matrix.conjTranspose_apply] using hj
    have hdiff : pauliString P - tensorIdentityQubit i K = 0 := by
      ext x y
      simp only [Matrix.sub_apply, Matrix.zero_apply, pauliString_apply, tensorIdentityQubit_apply]
      dsimp only [K]
      have hsplit : (∏ j : Fin n, pauliMatrix (P j) (x j) (y j)) =
          pauliMatrix (P i) (x i) (y i) *
            ∏ j : {j : Fin n // j ≠ i}, pauliMatrix (P j.1) (x j.1) (y j.1) := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
        congr 1
        symm
        refine Finset.prod_nbij Subtype.val ?_ ?_ ?_ ?_
        · intro m _; exact Finset.mem_erase.mpr ⟨m.2, Finset.mem_univ _⟩
        · intro m₁ _ m₂ _ h; exact Subtype.ext h
        · intro j hj; exact ⟨⟨j, (Finset.mem_erase.mp hj).1⟩, Finset.mem_univ _, rfl⟩
        · intro m _; rfl
      rw [hsplit, hPi, pauliMatrix_I, Matrix.one_apply, sub_self]
    have hle := qubitLipschitz_le i (pauliString P) hK
    rw [hdiff, norm_zero, mul_zero] at hle
    exact hle

/-- **Soundness of the discriminator LP constraint (`main.tex:479`)**:
any feasible weight vector `w` produces a `k`-local Hermitian Hamiltonian with `‖H‖_L ≤ 1`. -/
theorem quantumLipschitzNorm_lpHamiltonian_le_one {n k : ℕ} {w : ActivePauliIndex n k → ℝ}
    (hw : IsLpFeasible w) :
    quantumLipschitzNorm (lpHamiltonian w) ≤ 1 := by
  rw [quantumLipschitzNorm_le_iff _ zero_le_one]
  intro i
  rw [lpHamiltonian_eq]
  have hsub : ∀ s : Finset (ActivePauliIndex n k),
      qubitLipschitz i (∑ P ∈ s, (w P : ℂ) • pauliString P.1) ≤
        ∑ P ∈ s, qubitLipschitz i ((w P : ℂ) • pauliString P.1) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      have h0 := qubitLipschitz_le i (0 : QubitMatrix n) (K := 0) Matrix.isHermitian_zero
      have hten : tensorIdentityQubit i (0 : Matrix ({j : Fin n // j ≠ i} → Bool) _ ℂ) = 0 := by
        ext x y; simp [tensorIdentityQubit_apply]
      rwa [hten, sub_zero, norm_zero, mul_zero] at h0
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (qubitLipschitz_add_le i _ _).trans (add_le_add le_rfl ih)
  have h1 := hsub Finset.univ
  have h2 : ∑ P : ActivePauliIndex n k, qubitLipschitz i ((w P : ℂ) • pauliString P.1) ≤
      2 * ∑ P : ActivePauliIndex n k with i ∈ pauliSupport P.1, |w P| := by
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_le_sum fun P _ ↦ ?_
    rw [qubitLipschitz_smul]
    by_cases hi : i ∈ pauliSupport P.1
    · simp only [hi, ↓reduceIte]
      have hle := qubitLipschitz_pauliString_le i P.1
      simp only [hi, ↓reduceIte] at hle
      nlinarith [abs_nonneg (w P)]
    · simp only [hi, ↓reduceIte]
      have hle := qubitLipschitz_pauliString_le i P.1
      simp only [hi, ↓reduceIte] at hle
      nlinarith [abs_nonneg (w P)]
  have hfeas := (isLpFeasible_iff.mp hw) i
  linarith

/-- Every `lpHamiltonian w` is a `k`-local observable. -/
theorem isKLocalObservable_lpHamiltonian {n k : ℕ} (w : ActivePauliIndex n k → ℝ) :
    IsKLocalObservable k (lpHamiltonian w) := by
  let wFull : (Fin n → PauliLetter) → ℝ := fun P ↦
    if h : 1 ≤ pauliWeight P ∧ pauliWeight P ≤ k then w ⟨P, h⟩ else 0
  refine isKLocalObservable_iff.mpr ⟨wFull, fun P hP ↦ ?_, ?_⟩
  · have hnot : ¬ (1 ≤ pauliWeight P ∧ pauliWeight P ≤ k) := fun h ↦ by omega
    simp [wFull, hnot]
  · rw [lpHamiltonian_eq, pauliHamiltonian_eq]
    symm
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun P : Fin n → PauliLetter ↦ 1 ≤ pauliWeight P ∧ pauliWeight P ≤ k)]
    have hzero : ∑ P ∈ Finset.univ.filter
        (fun P : Fin n → PauliLetter ↦ ¬ (1 ≤ pauliWeight P ∧ pauliWeight P ≤ k)),
        (wFull P : ℂ) • pauliString P = 0 := by
      refine Finset.sum_eq_zero fun P hP ↦ ?_
      have hnot := (Finset.mem_filter.mp hP).2
      simp [wFull, hnot]
    rw [hzero, add_zero]
    symm
    refine Finset.sum_nbij Subtype.val ?_ ?_ ?_ ?_
    · intro P _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, P.2⟩
    · intro P₁ _ P₂ _ h; exact Subtype.ext h
    · intro P hP; exact ⟨⟨P, (Finset.mem_filter.mp hP).2⟩, Finset.mem_univ _, rfl⟩
    · intro P _; simp [wFull, P.2]

/-- The LP objective `∑_P w_P c_P` equals `Re Tr(H_w (ρ - σ))`. -/
theorem re_trace_lpHamiltonian_mul_sub {n k : ℕ} (w : ActivePauliIndex n k → ℝ)
    (ρ σ : QubitMatrix n) :
    (lpHamiltonian w * (ρ - σ)).trace.re =
      ∑ P : ActivePauliIndex n k, w P * pauliExpectDiff ρ σ P := by
  rw [lpHamiltonian_eq, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, pauliExpectDiff_eq, mul_sub, Matrix.trace_sub,
    Complex.sub_re, Matrix.trace_mul_comm (pauliString P.1) ρ,
    Matrix.trace_mul_comm (pauliString P.1) σ]

/-- **Attainment of the discriminator LP optimal value (`main.tex:476-481`)**:
the discriminator LP feasible region is compact and nonempty, so `lpW1Dist k ρ σ` is attained. -/
theorem isGreatest_lpW1Dist {n : ℕ} (k : ℕ) (ρ σ : QubitMatrix n) :
    IsGreatest { r : ℝ | ∃ w : ActivePauliIndex n k → ℝ,
      IsLpFeasible w ∧ r = ∑ P : ActivePauliIndex n k, w P * pauliExpectDiff ρ σ P }
      (lpW1Dist k ρ σ) := by
  let F : Set (ActivePauliIndex n k → ℝ) := { w | IsLpFeasible w }
  have hF_closed : IsClosed F := by
    have heq : F = ⋂ i : Fin n,
        { w : ActivePauliIndex n k → ℝ |
          ∑ P : ActivePauliIndex n k with i ∈ pauliSupport P.1, |w P| ≤ (1 / 2 : ℝ) } := by
      ext w; simp [F, isLpFeasible_iff]
    rw [heq]
    refine isClosed_iInter fun i ↦ isClosed_le ?_ continuous_const
    fun_prop
  have hF_bdd : F ⊆ Metric.closedBall (0 : ActivePauliIndex n k → ℝ) (1 / 2 : ℝ) := by
    intro w hw
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
    intro P
    rw [Real.norm_eq_abs]
    have hne : (pauliSupport P.1).Nonempty := by
      rw [← Finset.card_pos, ← pauliWeight_eq_card]
      exact P.2.1
    obtain ⟨i, hi⟩ := hne
    have hle := (isLpFeasible_iff.mp hw) i
    have hsingle : |w P| ≤ ∑ Q : ActivePauliIndex n k with i ∈ pauliSupport Q.1, |w Q| :=
      Finset.single_le_sum (fun Q _ ↦ abs_nonneg (w Q)) (by simp [hi])
    linarith
  have hF_comp : IsCompact F :=
    IsCompact.of_isClosed_subset (isCompact_closedBall _ _) hF_closed hF_bdd
  have hF_ne : F.Nonempty := ⟨0, isLpFeasible_iff.mpr fun _ ↦ by simp⟩
  let obj : (ActivePauliIndex n k → ℝ) → ℝ :=
    fun w ↦ ∑ P : ActivePauliIndex n k, w P * pauliExpectDiff ρ σ P
  have hobj_cont : Continuous obj := by dsimp only [obj]; fun_prop
  obtain ⟨w₀, hw₀_mem, hw₀_max⟩ := hF_comp.exists_isMaxOn hF_ne hobj_cont.continuousOn
  have hval : lpW1Dist k ρ σ = obj w₀ := by
    rw [lpW1Dist_eq_sSup]
    refine IsGreatest.csSup_eq ⟨⟨w₀, hw₀_mem, rfl⟩, ?_⟩
    rintro r ⟨w, hw, rfl⟩
    exact hw₀_max hw
  rw [hval]
  refine ⟨⟨w₀, hw₀_mem, rfl⟩, ?_⟩
  rintro r ⟨w, hw, rfl⟩
  exact hw₀_max hw

/-- **LP lower bound on `W₁^{(k)}`**: `lpW1Dist k ρ σ ≤ kLocalW1Dist k ρ σ` for all density
matrices `ρ, σ`. -/
theorem lpW1Dist_le_kLocalW1Dist {n : ℕ} (k : ℕ) {ρ σ : QubitMatrix n}
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) (hσ : Cslib.Quantum.IsDensityMatrix σ) :
    lpW1Dist k ρ σ ≤ kLocalW1Dist k ρ σ := by
  obtain ⟨w, hw, hval⟩ := (isGreatest_lpW1Dist k ρ σ).1
  rw [hval, ← re_trace_lpHamiltonian_mul_sub w ρ σ]
  exact (isGreatest_kLocalW1Dist k hρ hσ).2
    ⟨lpHamiltonian w, isKLocalObservable_lpHamiltonian w,
      quantumLipschitzNorm_lpHamiltonian_le_one hw, rfl⟩

/-- **Existence of an optimal `≤ n`-sparse discriminator LP solution (Section 4.4,
`main.tex:476-485`)**: there exists an optimal LP weight vector `w*` attaining `lpW1Dist k ρ σ`
with at most `n` non-zero (active) Pauli operators. -/
theorem exists_optimal_sparse_lp_solution {n : ℕ} (k : ℕ) (ρ σ : QubitMatrix n) :
    ∃ w : ActivePauliIndex n k → ℝ,
      IsLpFeasible w ∧
      (∑ P : ActivePauliIndex n k, w P * pauliExpectDiff ρ σ P = lpW1Dist k ρ σ) ∧
      (Finset.univ.filter fun P : ActivePauliIndex n k ↦ w P ≠ 0).card ≤ n := by
  obtain ⟨w₀, hw₀_feas, hw₀_val⟩ := (isGreatest_lpW1Dist k ρ σ).1
  have hmax := (isGreatest_lpW1Dist k ρ σ).2
  let c : ActivePauliIndex n k → ℝ := fun P ↦ |pauliExpectDiff ρ σ P|
  let x₀ : ActivePauliIndex n k → ℝ := fun P ↦ |w₀ P|
  let s₀ : Fin n → ℝ := fun i ↦
    (1 / 2 : ℝ) - ∑ P : ActivePauliIndex n k with i ∈ pauliSupport P.1, x₀ P
  let M : Matrix (Fin n) (ActivePauliIndex n k ⊕ Fin n) ℝ :=
    fun i j ↦ match j with
      | Sum.inl P => if i ∈ pauliSupport P.1 then 1 else 0
      | Sum.inr i' => if i = i' then 1 else 0
  let b : Fin n → ℝ := fun _ ↦ (1 / 2 : ℝ)
  let z₀ : ActivePauliIndex n k ⊕ Fin n → ℝ := Sum.elim x₀ s₀
  have hz₀_nonneg : 0 ≤ z₀ := by
    intro j
    cases j with
    | inl P => exact abs_nonneg (w₀ P)
    | inr i =>
      change 0 ≤ (1 / 2 : ℝ) - ∑ P : ActivePauliIndex n k with i ∈ pauliSupport P.1, |w₀ P|
      linarith [(isLpFeasible_iff.mp hw₀_feas) i]
  have hMz₀ : M *ᵥ z₀ = b := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, M, z₀, Sum.elim_inl, Sum.elim_inr,
      s₀, b]
    have h1 : ∑ P : ActivePauliIndex n k,
        (if i ∈ pauliSupport P.1 then (1 : ℝ) else 0) * x₀ P =
        ∑ P : ActivePauliIndex n k with i ∈ pauliSupport P.1, x₀ P := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun P _ ↦ by split_ifs <;> ring
    have h2 : ∑ i' : Fin n, (if i = i' then (1 : ℝ) else 0) *
        ((1 / 2 : ℝ) - ∑ P : ActivePauliIndex n k with i' ∈ pauliSupport P.1, x₀ P) =
        (1 / 2 : ℝ) - ∑ P : ActivePauliIndex n k with i ∈ pauliSupport P.1, x₀ P := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro i' _ hi'; simp [Ne.symm hi']
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [h1, h2]
    ring
  obtain ⟨y, hy_nonneg, hMy, hsupp, hbasic⟩ :=
    Matrix.exists_nonneg_mulVec_eq_forall_mulVec_eq_zero hz₀_nonneg hMz₀
  let sgn : ActivePauliIndex n k → ℝ := fun P ↦
    if 0 ≤ pauliExpectDiff ρ σ P then 1 else -1
  have hsgn_abs : ∀ P, |sgn P| = 1 := fun P ↦ by
    dsimp only [sgn]; split_ifs <;> norm_num
  have hsgn_mul : ∀ P, sgn P * pauliExpectDiff ρ σ P = c P := fun P ↦ by
    dsimp only [sgn, c]
    by_cases h : 0 ≤ pauliExpectDiff ρ σ P
    · simp [h, abs_of_nonneg h]
    · simp [h, abs_of_neg (lt_of_not_ge h)]
  have hopt_x : ∀ z : ActivePauliIndex n k ⊕ Fin n → ℝ,
      0 ≤ z → M *ᵥ z = b →
      ∑ P : ActivePauliIndex n k, c P * z (Sum.inl P) ≤
        ∑ P : ActivePauliIndex n k, c P * z₀ (Sum.inl P) := by
    intro z hz hMz
    let wz : ActivePauliIndex n k → ℝ := fun P ↦ sgn P * z (Sum.inl P)
    have hwz_feas : IsLpFeasible wz := by
      rw [isLpFeasible_iff]
      intro i
      have hrow := congrFun hMz i
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, M, b] at hrow
      have h1 : ∑ P : ActivePauliIndex n k,
          (if i ∈ pauliSupport P.1 then (1 : ℝ) else 0) * z (Sum.inl P) =
          ∑ P : ActivePauliIndex n k with i ∈ pauliSupport P.1, |wz P| := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun P _ ↦ ?_
        have hzp : 0 ≤ z (Sum.inl P) := hz (Sum.inl P)
        have hwabs : |wz P| = z (Sum.inl P) := by
          dsimp only [wz]
          rw [abs_mul, hsgn_abs, one_mul, abs_of_nonneg hzp]
        rw [hwabs]
        split_ifs <;> ring
      have h2 : ∑ i' : Fin n, (if i = i' then (1 : ℝ) else 0) * z (Sum.inr i') = z (Sum.inr i) := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro i' _ hi'; simp [Ne.symm hi']
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [h1, h2] at hrow
      have hslack : 0 ≤ z (Sum.inr i) := hz (Sum.inr i)
      linarith
    have hobj_z : ∑ P : ActivePauliIndex n k, wz P * pauliExpectDiff ρ σ P =
        ∑ P : ActivePauliIndex n k, c P * z (Sum.inl P) := by
      refine Finset.sum_congr rfl fun P _ ↦ ?_
      dsimp only [wz]
      calc sgn P * z (Sum.inl P) * pauliExpectDiff ρ σ P
          = z (Sum.inl P) * (sgn P * pauliExpectDiff ρ σ P) := by ring
        _ = c P * z (Sum.inl P) := by rw [hsgn_mul, mul_comm]
    have hle_opt : ∑ P : ActivePauliIndex n k, c P * z (Sum.inl P) ≤ lpW1Dist k ρ σ := by
      rw [← hobj_z]
      exact hmax ⟨wz, hwz_feas, rfl⟩
    have hopt_le_z0 : lpW1Dist k ρ σ ≤ ∑ P : ActivePauliIndex n k, c P * z₀ (Sum.inl P) := by
      rw [hw₀_val]
      refine Finset.sum_le_sum fun P _ ↦ ?_
      change w₀ P * pauliExpectDiff ρ σ P ≤ |pauliExpectDiff ρ σ P| * |w₀ P|
      calc w₀ P * pauliExpectDiff ρ σ P
          ≤ |w₀ P * pauliExpectDiff ρ σ P| := le_abs_self _
        _ = |pauliExpectDiff ρ σ P| * |w₀ P| := by rw [abs_mul, mul_comm]
    linarith
  have hobj_eq : ∑ P : ActivePauliIndex n k, c P * y (Sum.inl P) =
      ∑ P : ActivePauliIndex n k, c P * z₀ (Sum.inl P) := by
    let d : ActivePauliIndex n k ⊕ Fin n → ℝ := y - z₀
    have hMd : M *ᵥ d = 0 := by
      dsimp only [d]; rw [Matrix.mulVec_sub, hMy, hMz₀, sub_self]
    have hd_supp : ∀ j, z₀ j = 0 → d j = 0 := by
      intro j hj
      dsimp only [d]; rw [Pi.sub_apply, hsupp j hj, hj, sub_self]
    have hex_eps : ∃ ε : ℝ, 0 < ε ∧ ∀ j, ε * |d j| ≤ z₀ j := by
      let Spos := Finset.univ.filter fun j : ActivePauliIndex n k ⊕ Fin n ↦ d j ≠ 0
      by_cases hS : Spos.Nonempty
      · obtain ⟨j₁, hj₁_mem, hj₁_min⟩ :=
          Finset.exists_min_image Spos (fun j ↦ z₀ j / |d j|) hS
        have hd1 : d j₁ ≠ 0 := (Finset.mem_filter.mp hj₁_mem).2
        have hz1_pos : 0 < z₀ j₁ := by
          refine lt_of_le_of_ne (hz₀_nonneg j₁) (Ne.symm ?_)
          intro hz0; exact hd1 (hd_supp j₁ hz0)
        refine ⟨z₀ j₁ / |d j₁|, div_pos hz1_pos (abs_pos.mpr hd1), fun j ↦ ?_⟩
        by_cases hdj : d j = 0
        · rw [hdj, abs_zero, mul_zero]; exact hz₀_nonneg j
        · have hj_mem : j ∈ Spos := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hdj⟩
          have hle := hj₁_min j hj_mem
          exact (le_div_iff₀ (abs_pos.mpr hdj)).mp hle
      · rw [Finset.not_nonempty_iff_eq_empty] at hS
        refine ⟨1, zero_lt_one, fun j ↦ ?_⟩
        have hdj : d j = 0 := by
          by_contra hne
          have : j ∈ Spos := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩
          rw [hS] at this; exact Finset.notMem_empty j this
        rw [hdj, abs_zero, mul_zero]; exact hz₀_nonneg j
    obtain ⟨ε, hε_pos, hε_le⟩ := hex_eps
    have hplus_nonneg : 0 ≤ z₀ + ε • d := fun j ↦ by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      have h1 := hε_le j
      have h2 := neg_abs_le (d j)
      nlinarith
    have hminus_nonneg : 0 ≤ z₀ - ε • d := fun j ↦ by
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      have h1 := hε_le j
      have h2 := le_abs_self (d j)
      nlinarith
    have hMplus : M *ᵥ (z₀ + ε • d) = b := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, hMz₀, hMd, smul_zero, add_zero]
    have hMminus : M *ᵥ (z₀ - ε • d) = b := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hMz₀, hMd, smul_zero, sub_zero]
    have hle1 := hopt_x (z₀ + ε • d) hplus_nonneg hMplus
    have hle2 := hopt_x (z₀ - ε • d) hminus_nonneg hMminus
    have hsum1 : ∑ P : ActivePauliIndex n k, c P * (z₀ + ε • d) (Sum.inl P) =
        (∑ P : ActivePauliIndex n k, c P * z₀ (Sum.inl P)) +
          ε * ∑ P : ActivePauliIndex n k, c P * d (Sum.inl P) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun P _ ↦ by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hsum2 : ∑ P : ActivePauliIndex n k, c P * (z₀ - ε • d) (Sum.inl P) =
        (∑ P : ActivePauliIndex n k, c P * z₀ (Sum.inl P)) -
          ε * ∑ P : ActivePauliIndex n k, c P * d (Sum.inl P) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun P _ ↦ by
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hsum1] at hle1
    rw [hsum2] at hle2
    have hcd0 : ∑ P : ActivePauliIndex n k, c P * d (Sum.inl P) = 0 := by nlinarith
    have hdiff_eq : (∑ P : ActivePauliIndex n k, c P * y (Sum.inl P)) -
        (∑ P : ActivePauliIndex n k, c P * z₀ (Sum.inl P)) =
        ∑ P : ActivePauliIndex n k, c P * d (Sum.inl P) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun P _ ↦ by
        simp only [d, Pi.sub_apply]; ring
    linarith
  let w : ActivePauliIndex n k → ℝ := fun P ↦ sgn P * y (Sum.inl P)
  have hw_feas : IsLpFeasible w := by
    rw [isLpFeasible_iff]
    intro i
    have hrow := congrFun hMy i
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, M, b] at hrow
    have h1 : ∑ P : ActivePauliIndex n k,
        (if i ∈ pauliSupport P.1 then (1 : ℝ) else 0) * y (Sum.inl P) =
        ∑ P : ActivePauliIndex n k with i ∈ pauliSupport P.1, |w P| := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun P _ ↦ ?_
      have hwabs : |w P| = y (Sum.inl P) := by
        dsimp only [w]
        rw [abs_mul, hsgn_abs, one_mul, abs_of_nonneg (hy_nonneg (Sum.inl P))]
      rw [hwabs]
      split_ifs <;> ring
    have h2 : ∑ i' : Fin n, (if i = i' then (1 : ℝ) else 0) * y (Sum.inr i') = y (Sum.inr i) := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro i' _ hi'; simp [Ne.symm hi']
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [h1, h2] at hrow
    have hslack : 0 ≤ y (Sum.inr i) := hy_nonneg (Sum.inr i)
    linarith
  have hw_val : ∑ P : ActivePauliIndex n k, w P * pauliExpectDiff ρ σ P = lpW1Dist k ρ σ := by
    have hobj_y : ∑ P : ActivePauliIndex n k, w P * pauliExpectDiff ρ σ P =
        ∑ P : ActivePauliIndex n k, c P * y (Sum.inl P) := by
      refine Finset.sum_congr rfl fun P _ ↦ ?_
      dsimp only [w]
      calc sgn P * y (Sum.inl P) * pauliExpectDiff ρ σ P
          = y (Sum.inl P) * (sgn P * pauliExpectDiff ρ σ P) := by ring
        _ = c P * y (Sum.inl P) := by rw [hsgn_mul, mul_comm]
    apply le_antisymm (hmax ⟨w, hw_feas, rfl⟩)
    rw [hobj_y, hobj_eq, hw₀_val]
    refine Finset.sum_le_sum fun P _ ↦ ?_
    change w₀ P * pauliExpectDiff ρ σ P ≤ |pauliExpectDiff ρ σ P| * |w₀ P|
    calc w₀ P * pauliExpectDiff ρ σ P
        ≤ |w₀ P * pauliExpectDiff ρ σ P| := le_abs_self _
      _ = |pauliExpectDiff ρ σ P| * |w₀ P| := by rw [abs_mul, mul_comm]
  have hcard_le : (Finset.univ.filter fun P : ActivePauliIndex n k ↦ w P ≠ 0).card ≤ n := by
    let S : Finset (ActivePauliIndex n k ⊕ Fin n) := Finset.univ.filter fun j ↦ y j ≠ 0
    let L : (S → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
      { toFun := fun u i ↦ ∑ j : S, M i j.1 * u j
        map_add' := fun u v ↦ by
          funext i; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        map_smul' := fun r u ↦ by
          funext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring }
    have hLinj : Function.Injective L := by
      rw [injective_iff_map_eq_zero]
      intro u hu
      let extu : ActivePauliIndex n k ⊕ Fin n → ℝ :=
        fun j ↦ if h : j ∈ S then u ⟨j, h⟩ else 0
      have hext_supp : ∀ j, y j = 0 → extu j = 0 := by
        intro j hj
        have hnot : j ∉ S := by simp [S, hj]
        simp [extu, hnot]
      have hMext : M *ᵥ extu = 0 := by
        funext i
        have hi := congrFun hu i
        simp only [Pi.zero_apply, L, LinearMap.coe_mk, AddHom.coe_mk] at hi
        change (M *ᵥ extu) i = 0
        rw [← hi, Matrix.mulVec, dotProduct]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ j ∈ S)]
        have hzero : ∑ j ∈ Finset.univ.filter (fun j ↦ j ∉ S), M i j * extu j = 0 := by
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          have hnot := (Finset.mem_filter.mp hj).2
          simp [extu, hnot]
        rw [hzero, add_zero]
        symm
        refine Finset.sum_nbij Subtype.val ?_ ?_ ?_ ?_
        · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩
        · intro j₁ _ j₂ _ h; exact Subtype.ext h
        · intro j hj; exact ⟨⟨j, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩
        · intro j _; simp [extu, j.2]
      have hext0 := hbasic extu hext_supp hMext
      funext j
      have := congrFun hext0 j.1
      simpa [extu, j.2] using this
    have hS_le : S.card ≤ n := by
      have hfr := LinearMap.finrank_le_finrank_of_injective hLinj
      simpa [Module.finrank_pi] using hfr
    have hinj_supp : (Finset.univ.filter fun P : ActivePauliIndex n k ↦ w P ≠ 0).card ≤ S.card := by
      refine Finset.card_le_card_of_injOn Sum.inl ?_ ?_
      · intro P hP
        have hwP : w P ≠ 0 := (Finset.mem_filter.mp hP).2
        have hyP : y (Sum.inl P) ≠ 0 := by
          intro h0; exact hwP (by simp [w, h0])
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyP⟩
      · intro _ _ _ _ h; exact Sum.inl.inj h
    exact hinj_supp.trans hS_le
  exact ⟨w, hw_feas, hw_val, hcard_le⟩

/-- **Source discrepancy witness (`main.tex:483`)**:
`main.tex:483` writes that the LP weights have "only `n` non-zero entries"; in general, an optimal
basic solution has *at most* `n` nonzero entries (and when `ρ = σ` for `n ≥ 1`, the optimal weight
vector `w = 0` has `0 < n` nonzero entries). -/
theorem lp_optimal_zero_support_of_eq {n : ℕ} (hn : 1 ≤ n) (k : ℕ) (ρ : QubitMatrix n) :
    IsLpFeasible (0 : ActivePauliIndex n k → ℝ) ∧
      (∑ P : ActivePauliIndex n k, (0 : ActivePauliIndex n k → ℝ) P * pauliExpectDiff ρ ρ P =
        lpW1Dist k ρ ρ) ∧
      (Finset.univ.filter fun P : ActivePauliIndex n k ↦
        (0 : ActivePauliIndex n k → ℝ) P ≠ 0).card < n := by
  have hdiff0 : ∀ P : ActivePauliIndex n k, pauliExpectDiff ρ ρ P = 0 := fun P ↦ by
    rw [pauliExpectDiff_eq, sub_self]
  have hval0 : lpW1Dist k ρ ρ = 0 := by
    rw [lpW1Dist_eq_sSup]
    have hset : { r : ℝ | ∃ w : ActivePauliIndex n k → ℝ,
        IsLpFeasible w ∧ r = ∑ P : ActivePauliIndex n k, w P * pauliExpectDiff ρ ρ P } = {0} := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨w, -, rfl⟩; simp [hdiff0]
      · rintro rfl; exact ⟨0, isLpFeasible_iff.mpr fun _ ↦ by simp, by simp [hdiff0]⟩
    rw [hset, csSup_singleton]
  refine ⟨isLpFeasible_iff.mpr fun _ ↦ by simp, ?_, ?_⟩
  · rw [hval0]; simp
  · simp; omega

/-! ### Part 2: Single-qubit Euler `U₃` decomposition onto `SU(2)` (Section 4.3, `eq:u3-gate`) -/

private theorem det_matrix_bool (M : Matrix Bool Bool ℂ) :
    M.det = M false false * M true true - M false true * M true false := by
  rw [Matrix.det_apply]
  have hperm : (Finset.univ : Finset (Equiv.Perm Bool)) = {1, Equiv.swap false true} := by decide
  rw [hperm, Finset.sum_pair (by decide)]
  simp only [Equiv.Perm.sign_one, Equiv.Perm.coe_one, id_eq, Fintype.prod_bool,
    Equiv.Perm.sign_swap (by decide : false ≠ true), Equiv.swap_apply_left, Equiv.swap_apply_right,
    Units.smul_def, zsmul_eq_mul, Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg,
    one_mul, neg_one_mul]
  ring

/-- `rotZ α` belongs to `SU(2)`. -/
theorem rotZ_mem_specialUnitaryGroup (α : ℝ) :
    rotZ α ∈ Matrix.specialUnitaryGroup Bool ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff]
  constructor
  · rw [Matrix.mem_unitaryGroup_iff]
    ext b c
    rw [Matrix.mul_apply, Fintype.sum_bool, Matrix.star_eq_conjTranspose, Matrix.one_apply]
    simp only [Matrix.conjTranspose_apply, rotZ_apply]
    have hconj_pos : (starRingEnd ℂ) (Complex.exp ((α / 2 : ℂ) * Complex.I)) =
        Complex.exp (-((α / 2 : ℂ) * Complex.I)) := by
      rw [← Complex.exp_conj, map_mul, Complex.conj_I]
      have hre : (starRingEnd ℂ) (α / 2 : ℂ) = (α / 2 : ℂ) := by
        rw [show (α / 2 : ℂ) = ((α / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.conj_ofReal]
      rw [hre]; congr 1; ring
    have hconj_neg : (starRingEnd ℂ) (Complex.exp (-((α / 2 : ℂ) * Complex.I))) =
        Complex.exp ((α / 2 : ℂ) * Complex.I) := by
      rw [← Complex.exp_conj, map_neg, map_mul, Complex.conj_I]
      have hre : (starRingEnd ℂ) (α / 2 : ℂ) = (α / 2 : ℂ) := by
        rw [show (α / 2 : ℂ) = ((α / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.conj_ofReal]
      rw [hre]; congr 1; ring
    cases b <;> cases c <;>
      simp [neg_mul, hconj_pos, hconj_neg, ← Complex.exp_add]
  · rw [det_matrix_bool]
    simp [rotZ_apply, ← Complex.exp_add]

/-- `rotY β` belongs to `SU(2)`. -/
theorem rotY_mem_specialUnitaryGroup (β : ℝ) :
    rotY β ∈ Matrix.specialUnitaryGroup Bool ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff]
  have hcs : (Real.cos (β / 2) : ℂ) ^ 2 + (Real.sin (β / 2) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (β / 2)
  constructor
  · rw [Matrix.mem_unitaryGroup_iff]
    ext b c
    rw [Matrix.mul_apply, Fintype.sum_bool, Matrix.star_eq_conjTranspose, Matrix.one_apply]
    simp only [Matrix.conjTranspose_apply, rotY_apply]
    cases b <;> cases c
    · simp only [↓reduceIte, Complex.star_def, Complex.conj_ofReal, map_neg]
      linear_combination hcs
    · simp only [Bool.false_eq_true, ↓reduceIte, Complex.star_def, Complex.conj_ofReal]
      ring
    · simp only [Bool.true_eq_false, ↓reduceIte, Complex.star_def, Complex.conj_ofReal, map_neg]
      ring
    · simp only [↓reduceIte, Complex.star_def, Complex.conj_ofReal]
      linear_combination hcs
  · rw [det_matrix_bool]
    simp only [rotY_apply]
    linear_combination hcs

/-- Every `U₃(θ, φ, λ)` gate belongs to `SU(2)` (`eq:u3-gate`). -/
theorem u3Gate_mem_specialUnitaryGroup (θ φ lam : ℝ) :
    u3Gate θ φ lam ∈ Matrix.specialUnitaryGroup Bool ℂ := by
  rw [u3Gate_eq]
  exact (Matrix.specialUnitaryGroup Bool ℂ).mul_mem
    ((Matrix.specialUnitaryGroup Bool ℂ).mul_mem
      (rotZ_mem_specialUnitaryGroup lam) (rotY_mem_specialUnitaryGroup φ))
    (rotZ_mem_specialUnitaryGroup θ)

/-- **Euler ZYZ surjectivity (`eq:u3-gate`, `main.tex:460-464`)**:
every single-qubit special unitary matrix `U ∈ SU(2)` can be written as
`U₃(θ, φ, λ) = R_Z(λ) R_Y(φ) R_Z(θ)` for real angles `θ, φ, λ`. -/
theorem exists_u3Gate_eq_of_mem_specialUnitaryGroup {U : Matrix Bool Bool ℂ}
    (hU : U ∈ Matrix.specialUnitaryGroup Bool ℂ) :
    ∃ θ φ lam : ℝ, u3Gate θ φ lam = U := by
  obtain ⟨hU_unit, hU_det⟩ := Matrix.mem_specialUnitaryGroup_iff.mp hU
  have hUU : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hU_unit
  let a : ℂ := U false false
  let b : ℂ := U true false
  have hcol0 : star a * a + star b * b = 1 := by
    have h := congrFun (congrFun hUU false) false
    rw [Matrix.mul_apply, Fintype.sum_bool, Matrix.one_apply_eq] at h
    simpa [a, b, Matrix.conjTranspose_apply, add_comm] using h
  have hnorm_sq : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1 := by
    have hre := congrArg Complex.re hcol0
    have ha : (star a * a).re = ‖a‖ ^ 2 := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_re]
    have hb : (star b * b).re = ‖b‖ ^ 2 := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_re]
    rw [Complex.add_re, ha, hb, Complex.one_re] at hre
    exact hre
  have hU_tt : U true true = star a := by
    have hdet := hU_det
    rw [det_matrix_bool] at hdet
    have horth := congrFun (congrFun hUU false) true
    rw [Matrix.mul_apply, Fintype.sum_bool, Matrix.one_apply_ne (by decide : false ≠ true)] at horth
    simp only [Matrix.conjTranspose_apply] at horth
    have h1 : star b * U true true + star a * U false true = 0 := horth
    calc U true true = (star a * a + star b * b) * U true true := by rw [hcol0, one_mul]
      _ = star a * (a * U true true - U false true * b) +
            b * (star b * U true true + star a * U false true) := by ring
      _ = star a * 1 + b * 0 := by rw [hdet, h1]
      _ = star a := by ring
  have hU_ft : U false true = -star b := by
    have hdet := hU_det
    rw [det_matrix_bool] at hdet
    have horth := congrFun (congrFun hUU false) true
    rw [Matrix.mul_apply, Fintype.sum_bool, Matrix.one_apply_ne (by decide : false ≠ true)] at horth
    simp only [Matrix.conjTranspose_apply] at horth
    have h1 : star b * U true true + star a * U false true = 0 := horth
    calc U false true = (star a * a + star b * b) * U false true := by rw [hcol0, one_mul]
      _ = a * (star b * U true true + star a * U false true) -
            star b * (a * U true true - U false true * b) := by ring
      _ = a * 0 - star b * 1 := by rw [h1, hdet]
      _ = -star b := by ring
  let φ : ℝ := 2 * Real.arccos ‖a‖
  let α : ℝ := Complex.arg a
  let β : ℝ := Complex.arg b
  let θ : ℝ := -(α + β)
  let lam : ℝ := β - α
  have ha_le : ‖a‖ ≤ 1 := by nlinarith [norm_nonneg a, norm_nonneg b, hnorm_sq]
  have hcos : Real.cos (φ / 2) = ‖a‖ := by
    dsimp only [φ]
    rw [mul_div_cancel_left₀ _ (by norm_num), Real.cos_arccos (by linarith [norm_nonneg a]) ha_le]
  have hsin : Real.sin (φ / 2) = ‖b‖ := by
    dsimp only [φ]
    rw [mul_div_cancel_left₀ _ (by norm_num), Real.sin_arccos]
    have h1 : 1 - ‖a‖ ^ 2 = ‖b‖ ^ 2 := by linarith
    rw [h1, Real.sqrt_sq (norm_nonneg b)]
  have ha_polar : (‖a‖ : ℂ) * Complex.exp ((α : ℂ) * Complex.I) = a :=
    Complex.norm_mul_exp_arg_mul_I a
  have hb_polar : (‖b‖ : ℂ) * Complex.exp ((β : ℂ) * Complex.I) = b :=
    Complex.norm_mul_exp_arg_mul_I b
  have ha_conj : (‖a‖ : ℂ) * Complex.exp (-(α : ℂ) * Complex.I) = star a := by
    have := congrArg star ha_polar
    rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
      Complex.conj_ofReal, Complex.conj_I] at this
    simpa [neg_mul, mul_comm] using this
  have hb_conj : (‖b‖ : ℂ) * Complex.exp (-(β : ℂ) * Complex.I) = star b := by
    have := congrArg star hb_polar
    rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
      Complex.conj_ofReal, Complex.conj_I] at this
    simpa [neg_mul, mul_comm] using this
  refine ⟨θ, φ, lam, ?_⟩
  ext r c
  rw [u3Gate_eq, Matrix.mul_apply, Fintype.sum_bool]
  simp only [Matrix.mul_apply, Fintype.sum_bool, rotZ_apply, rotY_apply]
  cases r <;> cases c
  · simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, mul_zero, zero_mul,
      zero_add, hcos]
    have hexp : -(lam / 2 : ℂ) * Complex.I + -(θ / 2 : ℂ) * Complex.I = (α : ℂ) * Complex.I := by
      dsimp only [lam, θ]; push_cast; ring
    calc Complex.exp (-(lam / 2 : ℂ) * Complex.I) * (‖a‖ : ℂ) *
          Complex.exp (-(θ / 2 : ℂ) * Complex.I)
        = (‖a‖ : ℂ) * (Complex.exp (-(lam / 2 : ℂ) * Complex.I) *
            Complex.exp (-(θ / 2 : ℂ) * Complex.I)) := by ring
      _ = (‖a‖ : ℂ) * Complex.exp ((α : ℂ) * Complex.I) := by rw [← Complex.exp_add, hexp]
      _ = U false false := ha_polar
  · simp only [↓reduceIte, Bool.false_eq_true, mul_zero, zero_mul, add_zero,
      zero_add, hsin]
    have hexp : -(lam / 2 : ℂ) * Complex.I + (θ / 2 : ℂ) * Complex.I = -(β : ℂ) * Complex.I := by
      dsimp only [lam, θ]; push_cast; ring
    calc Complex.exp (-(lam / 2 : ℂ) * Complex.I) * -(‖b‖ : ℂ) *
          Complex.exp ((θ / 2 : ℂ) * Complex.I)
        = -((‖b‖ : ℂ) * (Complex.exp (-(lam / 2 : ℂ) * Complex.I) *
            Complex.exp ((θ / 2 : ℂ) * Complex.I))) := by ring
      _ = -((‖b‖ : ℂ) * Complex.exp (-(β : ℂ) * Complex.I)) := by rw [← Complex.exp_add, hexp]
      _ = U false true := by rw [hb_conj, hU_ft]
  · simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, mul_zero, zero_mul, add_zero,
      zero_add, hsin]
    have hexp : (lam / 2 : ℂ) * Complex.I + -(θ / 2 : ℂ) * Complex.I = (β : ℂ) * Complex.I := by
      dsimp only [lam, θ]; push_cast; ring
    calc Complex.exp ((lam / 2 : ℂ) * Complex.I) * (‖b‖ : ℂ) *
          Complex.exp (-(θ / 2 : ℂ) * Complex.I)
        = (‖b‖ : ℂ) * (Complex.exp ((lam / 2 : ℂ) * Complex.I) *
            Complex.exp (-(θ / 2 : ℂ) * Complex.I)) := by ring
      _ = (‖b‖ : ℂ) * Complex.exp ((β : ℂ) * Complex.I) := by rw [← Complex.exp_add, hexp]
      _ = U true false := hb_polar
  · simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, mul_zero, zero_mul, add_zero,
      hcos]
    have hexp : (lam / 2 : ℂ) * Complex.I + (θ / 2 : ℂ) * Complex.I = -(α : ℂ) * Complex.I := by
      dsimp only [lam, θ]; push_cast; ring
    calc Complex.exp ((lam / 2 : ℂ) * Complex.I) * (‖a‖ : ℂ) *
          Complex.exp ((θ / 2 : ℂ) * Complex.I)
        = (‖a‖ : ℂ) * (Complex.exp ((lam / 2 : ℂ) * Complex.I) *
            Complex.exp ((θ / 2 : ℂ) * Complex.I)) := by ring
      _ = (‖a‖ : ℂ) * Complex.exp (-(α : ℂ) * Complex.I) := by rw [← Complex.exp_add, hexp]
      _ = U true true := by rw [ha_conj, hU_tt]

end Papers.arxiv_2409_05849
