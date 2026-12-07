module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Rudikov, Vladimir Fanaskov,
   Ekaterina Muravleva, Yuri M. Laevsky, Ivan Oseledets, "Neural operators meet conjugate
   gradients: The FCG-NO method for efficient PDE solving", arXiv:2402.05598,
   https://arxiv.org/abs/2402.05598. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.FcgConvergence

/-!
# Flexible Conjugate Gradients, Repaired Notay Convergence, and CG Equivalence

Formalization of the Flexible Conjugate Gradient (FCG) algorithm, the repaired Notay convergence
theorem, and the identification of identity-preconditioned FCG with standard Conjugate Gradients
(CG) from `arXiv:2402.05598` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `fcgAlgorithm1`, `fcgAlgorithm1_zero`, `fcgAlgorithm1_eq`, `fcgAlgorithm1_eq_twenty`,
  `fcgAlgorithm1_residual_eq_sub`.
- `alg1Window_nesting`, `alg1Window_le_mMax`, `alg1Window_le_twenty`, `alg1Window_eq_self`,
  `alg1_orthogonality`, `alg1_energyNorm_antitone`.
- `theorem1_repaired_step`, `theorem1_repaired_ratio`, `theorem1_repaired_ratio_of_div`,
  `theorem1_repaired_precondSymm`, `theorem1_repaired_sharp`, `fcg_multi_step_contraction`,
  `alg1_notay_step`, `alg1_notay_convergence`, `theorem1_exact_precond_step`.
- `fcg_full_id_eq_cg`, `fcg_alg1_id_eq_cg`, `fcgAlgorithm1_id_eq_cg`.
- `exists_alg1_notay_and_cg_fin_two`.

## Source correspondence

- `main_parts/preconditioner.tex`:
  - Algorithm 1 (`alg:algorithm_1`): `fcgAlgorithm1`, `fcgAlgorithm1_eq`, `fcgAlgorithm1_eq_twenty`,
    `alg1Window_nesting`, `alg1Window_le_mMax`, `alg1Window_le_twenty`, `alg1Window_eq_self`,
    `alg1_orthogonality`, `alg1_energyNorm_antitone`.
  - Theorem 2.1 (`thm:theorem_1`), Eq. (4) (`eq:theorem`): `theorem1_repaired_step`,
    `theorem1_repaired_ratio`, `theorem1_repaired_ratio_of_div`, `theorem1_repaired_precondSymm`,
    `theorem1_repaired_sharp`, `fcg_multi_step_contraction`, `alg1_notay_step`,
    `alg1_notay_convergence`, `theorem1_exact_precond_step`.
- `main_parts/experiments.tex` (Sections 3.3.1--3.3.2):
  - `fcg_full_id_eq_cg`, `fcg_alg1_id_eq_cg`, `fcgAlgorithm1_id_eq_cg`.
  - Parameter specialization `m_max = 20` (`sub:notay_vs_l2`): `fcgAlgorithm1_eq_twenty`,
    `alg1Window_le_twenty`.

## Formalization Notes

- In `main_parts/preconditioner.tex`, the statement quantifies over an
  arbitrary nonnegative integer truncation sequence `{m_i}` without imposing Notay's nesting
  requirements `m_0 = 0` and `m_{k+1} ≤ m_k + 1`. Without `m_{k+1} ≤ m_k + 1`, the energy-norm
  contraction inequality can fail (for example on a 3-by-3 diagonal SPD system with `m_2 = 2`,
  `m_1 = 0`). The repaired theorems here state the explicit hypotheses `m 0 = 0` and
  `∀ k, m (k + 1) ≤ m k + 1`, and prove that the cyclic window `min i (max 1 (i % (mMax + 1)))`
  from Algorithm 1 (`alg:algorithm_1`) satisfies both conditions unconditionally.
-/

public section

namespace Papers.arxiv_2402_05598

open Matrix
open scoped Matrix InnerProductSpace MatrixOrder

/-! ### 1. Flexible Conjugate Gradient Algorithm and Truncation Window -/

section Algorithm1

variable {I : Type*} [Fintype I] [DecidableEq I]

private noncomputable def fcgAlg1State (A : Matrix I I ℝ)
    (P : EuclideanSpace ℝ I → EuclideanSpace ℝ I) (f u₀ : EuclideanSpace ℝ I) (mMax : ℕ) :
    ℕ → EuclideanSpace ℝ I × EuclideanSpace ℝ I × (ℕ → EuclideanSpace ℝ I) ×
      (ℕ → EuclideanSpace ℝ I)
  | 0 => (u₀, f - A.toEuclideanLin u₀, fun _ ↦ 0, fun _ ↦ 0)
  | i + 1 =>
    let st := fcgAlg1State A P f u₀ mMax i
    let u := st.1
    let r := st.2.1
    let histP := st.2.2.1
    let histS := st.2.2.2
    let w := P r
    let m := min i (max 1 (i % (mMax + 1)))
    let p := w - ∑ k ∈ Finset.Ico (i - m) i,
      (⟪w, histS k⟫_ℝ / ⟪histP k, histS k⟫_ℝ) • histP k
    let s := A.toEuclideanLin p
    let α := ⟪p, r⟫_ℝ / ⟪p, s⟫_ℝ
    (u + α • p, r - α • s, fun k ↦ if k = i then p else histP k,
      fun k ↦ if k = i then s else histS k)

/-- Executes `iter` iterations of the Flexible Conjugate Gradient loop on `(A, P, f, u₀)` with
cyclic truncation bound `mMax`, returning the pair `(u_iter, r_iter)`. -/
noncomputable def fcgAlgorithm1 (A : Matrix I I ℝ)
    (P : EuclideanSpace ℝ I → EuclideanSpace ℝ I) (f u₀ : EuclideanSpace ℝ I)
    (mMax iter : ℕ) : EuclideanSpace ℝ I × EuclideanSpace ℝ I :=
  let st := fcgAlg1State A P f u₀ mMax iter
  (st.1, st.2.1)

/-- At `iter = 0`, `fcgAlgorithm1` returns the initial iterate and residual `(u₀, f - A u₀)`. -/
@[simp, grind =] theorem fcgAlgorithm1_zero (A : Matrix I I ℝ)
    (P : EuclideanSpace ℝ I → EuclideanSpace ℝ I) (f u₀ : EuclideanSpace ℝ I) (mMax : ℕ) :
    fcgAlgorithm1 A P f u₀ mMax 0 = (u₀, f - A.toEuclideanLin u₀) := by rfl

private lemma fcgAlg1State_eq (A : Matrix I I ℝ)
    (P : EuclideanSpace ℝ I → EuclideanSpace ℝ I) (f u₀ : EuclideanSpace ℝ I) (mMax : ℕ) :
    ∀ k : ℕ,
      (fcgAlg1State A P f u₀ mMax k).1 =
          A.fcgIterate P f u₀ (Matrix.fcgTruncWindow mMax) k ∧
        (fcgAlg1State A P f u₀ mMax k).2.1 =
          A.fcgResidual P f u₀ (Matrix.fcgTruncWindow mMax) k ∧
        (∀ j < k, (fcgAlg1State A P f u₀ mMax k).2.2.1 j =
          A.fcgDir P f u₀ (Matrix.fcgTruncWindow mMax) j) ∧
        (∀ j < k, (fcgAlg1State A P f u₀ mMax k).2.2.2 j =
          A.toEuclideanLin (A.fcgDir P f u₀ (Matrix.fcgTruncWindow mMax) j))
  | 0 => ⟨(A.fcgIterate_zero P f u₀ _).symm, (A.fcgResidual_zero P f u₀ _).symm,
      fun _ hj ↦ absurd hj (Nat.not_lt_zero _), fun _ hj ↦ absurd hj (Nat.not_lt_zero _)⟩
  | k + 1 => by
    obtain ⟨ihu, ihr, ihp, ihs⟩ := fcgAlg1State_eq A P f u₀ mMax k
    let st := fcgAlg1State A P f u₀ mMax k
    let m : ℕ → ℕ := Matrix.fcgTruncWindow mMax
    have hm_eq : min k (max 1 (k % (mMax + 1))) = m k :=
      (Matrix.fcgTruncWindow_def mMax k).symm
    have hdir :
        P st.2.1 - ∑ j ∈ Finset.Ico (k - min k (max 1 (k % (mMax + 1)))) k,
          (⟪P st.2.1, st.2.2.2 j⟫_ℝ / ⟪st.2.2.1 j, st.2.2.2 j⟫_ℝ) • st.2.2.1 j =
        A.fcgDir P f u₀ m k := by
      rw [hm_eq, ihr, Matrix.fcgDir_eq]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_lt : j < k := (Finset.mem_Ico.mp hj).2
      rw [ihp j hj_lt, ihs j hj_lt]
    refine ⟨?_, ?_, ?_, ?_⟩
    · change st.1 + _ = A.fcgIterate P f u₀ m (k + 1)
      rw [Matrix.fcgIterate_succ, ← ihu, ← ihr, ← hdir]
    · change st.2.1 - _ = A.fcgResidual P f u₀ m (k + 1)
      rw [Matrix.fcgResidual_succ, ← ihr, ← hdir]
    · intro j hj
      change (if j = k then _ else st.2.2.1 j) = A.fcgDir P f u₀ m j
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt.ne, ihp j hlt]
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, hdir]
    · intro j hj
      change (if j = k then _ else st.2.2.2 j) = A.toEuclideanLin (A.fcgDir P f u₀ m j)
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt.ne, ihs j hlt]
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, hdir]

/-- Exact equivalence between `fcgAlgorithm1` and the canonical FCG iterate and residual with
cyclic window schedule `Matrix.fcgTruncWindow mMax` for every iteration `iter : ℕ`. -/
theorem fcgAlgorithm1_eq (A : Matrix I I ℝ)
    (P : EuclideanSpace ℝ I → EuclideanSpace ℝ I) (f u₀ : EuclideanSpace ℝ I)
    (mMax iter : ℕ) :
    fcgAlgorithm1 A P f u₀ mMax iter =
      (A.fcgIterate P f u₀ (Matrix.fcgTruncWindow mMax) iter,
       A.fcgResidual P f u₀ (Matrix.fcgTruncWindow mMax) iter) := by
  obtain ⟨hu, hr, _⟩ := fcgAlg1State_eq A P f u₀ mMax iter
  exact Prod.ext hu hr

/-- Specialization of `fcgAlgorithm1_eq` to the cyclic truncation bound `mMax = 20`. -/
theorem fcgAlgorithm1_eq_twenty (A : Matrix I I ℝ)
    (P : EuclideanSpace ℝ I → EuclideanSpace ℝ I) (f u₀ : EuclideanSpace ℝ I) (iter : ℕ) :
    fcgAlgorithm1 A P f u₀ 20 iter =
      (A.fcgIterate P f u₀ (Matrix.fcgTruncWindow 20) iter,
       A.fcgResidual P f u₀ (Matrix.fcgTruncWindow 20) iter) :=
  fcgAlgorithm1_eq A P f u₀ 20 iter

/-- Exact residual invariant `r_iter = f - A u_iter` for `fcgAlgorithm1`. -/
theorem fcgAlgorithm1_residual_eq_sub (A : Matrix I I ℝ)
    (P : EuclideanSpace ℝ I → EuclideanSpace ℝ I) (f u₀ : EuclideanSpace ℝ I)
    (mMax iter : ℕ) :
    (fcgAlgorithm1 A P f u₀ mMax iter).2 =
      f - A.toEuclideanLin (fcgAlgorithm1 A P f u₀ mMax iter).1 := by
  rw [fcgAlgorithm1_eq]
  exact A.fcgResidual_eq_sub P f u₀ (Matrix.fcgTruncWindow mMax) iter

/-- Unconditional nesting and positivity properties of the cyclic truncation window
`Matrix.fcgTruncWindow mMax`: `m 0 = 0`, `m i ≤ i`, `m (i + 1) ≤ m i + 1`, and `1 ≤ m i`
whenever `1 ≤ i`. -/
theorem alg1Window_nesting (mMax : ℕ) :
    Matrix.fcgTruncWindow mMax 0 = 0 ∧
      (∀ i : ℕ, Matrix.fcgTruncWindow mMax i ≤ i) ∧
      (∀ i : ℕ, Matrix.fcgTruncWindow mMax (i + 1) ≤ Matrix.fcgTruncWindow mMax i + 1) ∧
      (∀ i : ℕ, 1 ≤ i → 1 ≤ Matrix.fcgTruncWindow mMax i) := by
  refine ⟨Matrix.fcgTruncWindow_zero mMax, Matrix.fcgTruncWindow_le mMax,
    Matrix.fcgTruncWindow_succ_le mMax, fun i hi ↦ ?_⟩
  rw [Matrix.fcgTruncWindow_def]
  exact le_min hi (le_max_left 1 _)

/-- Whenever `0 < mMax`, the cyclic truncation window is bounded above by `mMax` at every step. -/
theorem alg1Window_le_mMax {mMax : ℕ} (hm : 0 < mMax) (i : ℕ) :
    Matrix.fcgTruncWindow mMax i ≤ mMax := by
  rw [Matrix.fcgTruncWindow_def]
  exact (min_le_right _ _).trans (max_le hm (Nat.le_of_lt_succ (Nat.mod_lt i (Nat.succ_pos _))))

/-- For `mMax = 20`, at most `20` prior search directions are stored at any step. -/
theorem alg1Window_le_twenty (i : ℕ) : Matrix.fcgTruncWindow 20 i ≤ 20 :=
  alg1Window_le_mMax (by decide) i

/-- Up to step `i ≤ mMax`, the cyclic truncation window performs full orthogonalization
(`Matrix.fcgTruncWindow mMax i = i`). -/
theorem alg1Window_eq_self {mMax i : ℕ} (hi : i ≤ mMax) :
    Matrix.fcgTruncWindow mMax i = i :=
  Matrix.fcgTruncWindow_eq_self hi

/-- Local $A$-conjugacy and residual orthogonality for the cyclic truncation window of FCG
when `A.PosDef`. -/
theorem alg1_orthogonality {A : Matrix I I ℝ} (hA : A.PosDef)
    (P : EuclideanSpace ℝ I → EuclideanSpace ℝ I) (f u₀ : EuclideanSpace ℝ I)
    (mMax k : ℕ) :
    ∀ j ∈ Finset.Ico (k - Matrix.fcgTruncWindow mMax k) k,
      ⟪A.fcgDir P f u₀ (Matrix.fcgTruncWindow mMax) j,
          A.toEuclideanLin (A.fcgDir P f u₀ (Matrix.fcgTruncWindow mMax) k)⟫_ℝ = 0 ∧
        ⟪A.fcgDir P f u₀ (Matrix.fcgTruncWindow mMax) j,
          A.fcgResidual P f u₀ (Matrix.fcgTruncWindow mMax) k⟫_ℝ = 0 := by
  obtain ⟨hm0, _, hmsucc, _⟩ := alg1Window_nesting mMax
  intro j hj
  exact ⟨A.inner_fcgDir_toEuclideanLin_fcgDir_eq_zero hA P f u₀ hm0 hmsucc k j hj,
    A.inner_fcgDir_fcgResidual_eq_zero hA P f u₀ hm0 hmsucc k j hj⟩

/-- Monotone $A$-energy error descent for `fcgAlgorithm1` when `A.PosDef`. -/
theorem alg1_energyNorm_antitone {A : Matrix I I ℝ} (hA : A.PosDef)
    (P : EuclideanSpace ℝ I → EuclideanSpace ℝ I) (f u₀ : EuclideanSpace ℝ I) (mMax : ℕ) :
    Antitone (fun k ↦
      A.energyNorm ((fcgAlgorithm1 A P f u₀ mMax k).1 - A⁻¹.toEuclideanLin f)) := by
  intro a b hab
  simp only [fcgAlgorithm1_eq]
  exact A.energyNorm_fcgIterate_sub_antitone hA P f u₀ (Matrix.fcgTruncWindow mMax) hab

end Algorithm1

/-! ### 2. Repaired Notay FCG Convergence Theorem -/

section RepairedTheorem1

private lemma energyNorm_sub_comm {I : Type*} [Fintype I] [DecidableEq I] {A : Matrix I I ℝ}
    (x y : EuclideanSpace ℝ I) : A.energyNorm (x - y) = A.energyNorm (y - x) := by
  rw [← neg_sub y x, Matrix.energyNorm_neg]

private lemma toEuclideanLin_mul_apply {I : Type*} [Fintype I] [DecidableEq I]
    {X Y : Matrix I I ℝ} (v : EuclideanSpace ℝ I) :
    (X * Y).toEuclideanLin v = X.toEuclideanLin (Y.toEuclideanLin v) :=
  WithLp.ofLp_injective 2 (by rw [toLpLin_apply, toLpLin_apply, toLpLin_apply, mulVec_mulVec])

private lemma residual_ne_zero_of_iterate_ne {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℝ} (hA : A.PosDef) (P : EuclideanSpace ℝ I → EuclideanSpace ℝ I)
    (f u₀ : EuclideanSpace ℝ I) (m : ℕ → ℕ) (i : ℕ)
    (hne : A.fcgIterate P f u₀ m i ≠ A⁻¹.toEuclideanLin f) :
    A.fcgResidual P f u₀ m i ≠ 0 := by
  intro hr0
  have hAe : A.toEuclideanLin (A⁻¹.toEuclideanLin f - A.fcgIterate P f u₀ m i) = 0 := by
    rwa [← A.fcgResidual_eq_mulVec_sub hA P f u₀ m i]
  have hdet : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA.isUnit
  have hdiff : A⁻¹.toEuclideanLin f - A.fcgIterate P f u₀ m i = 0 := by
    have h := congr_arg A⁻¹.toEuclideanLin hAe
    rw [map_zero, ← toEuclideanLin_mul_apply, nonsing_inv_mul A hdet, toLpLin_one] at h
    simpa using h
  exact hne (sub_eq_zero.mp hdiff).symm

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

/-- Repaired single-step $A$-energy contraction bound in terms of
$\kappa_2(B^{-1} A) \gamma(\varepsilon)$ under `m 0 = 0` and `∀ k, m (k + 1) ≤ m k + 1`. -/
theorem theorem1_repaired_step {A B : Matrix I I ℝ} (hA : A.PosDef) (hB : B.PosDef)
    (P : EuclideanSpace ℝ I → EuclideanSpace ℝ I) (f u₀ : EuclideanSpace ℝ I) {m : ℕ → ℕ}
    (hm0 : m 0 = 0) (hmsucc : ∀ k, m (k + 1) ≤ m k + 1) {i : ℕ} {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (happrox : B.energyNorm (A.fcgPrecondDir P f u₀ m i -
        B⁻¹.toEuclideanLin (A.fcgResidual P f u₀ m i)) ≤
      ε * B.energyNorm (B⁻¹.toEuclideanLin (A.fcgResidual P f u₀ m i))) :
    let u := A⁻¹.toEuclideanLin f
    let K := (B⁻¹ * A).l2CondNumber * Matrix.notayGamma ε
    A.energyNorm (u - A.fcgIterate P f u₀ m (i + 1)) ≤
      ((K - 1) / (K + 1)) * A.energyNorm (u - A.fcgIterate P f u₀ m i) := by
  dsimp only
  rw [energyNorm_sub_comm, energyNorm_sub_comm (A⁻¹.toEuclideanLin f)]
  exact A.fcg_energyNorm_sub_le_l2CondNumber hA hB P f u₀ hm0 hmsucc hε0 hε1 happrox

/-- Repaired single-step ratio form of the $A$-energy contraction bound when `u_i ≠ A⁻¹ f`. -/
theorem theorem1_repaired_ratio {A B : Matrix I I ℝ} (hA : A.PosDef) (hB : B.PosDef)
    (P : EuclideanSpace ℝ I → EuclideanSpace ℝ I) (f u₀ : EuclideanSpace ℝ I) {m : ℕ → ℕ}
    (hm0 : m 0 = 0) (hmsucc : ∀ k, m (k + 1) ≤ m k + 1) {i : ℕ} {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hne : A.fcgIterate P f u₀ m i ≠ A⁻¹.toEuclideanLin f)
    (happrox : B.energyNorm (A.fcgPrecondDir P f u₀ m i -
        B⁻¹.toEuclideanLin (A.fcgResidual P f u₀ m i)) ≤
      ε * B.energyNorm (B⁻¹.toEuclideanLin (A.fcgResidual P f u₀ m i))) :
    let u := A⁻¹.toEuclideanLin f
    let K := (B⁻¹ * A).l2CondNumber * Matrix.notayGamma ε
    A.energyNorm (u - A.fcgIterate P f u₀ m (i + 1)) /
      A.energyNorm (u - A.fcgIterate P f u₀ m i) ≤ (K - 1) / (K + 1) := by
  have hei_pos : 0 < A.energyNorm (A⁻¹.toEuclideanLin f - A.fcgIterate P f u₀ m i) :=
    lt_of_le_of_ne (A.energyNorm_nonneg _)
      (Ne.symm (mt (Matrix.energyNorm_eq_zero_iff hA).mp (sub_ne_zero.mpr hne.symm)))
  exact (div_le_iff₀ hei_pos).mpr
    (theorem1_repaired_step hA hB P f u₀ hm0 hmsucc hε0 hε1 happrox)

/-- Repaired single-step ratio bound directly from the quotient relative $B$-energy accuracy
condition `‖P(r_i) - B⁻¹ r_i‖_B / ‖B⁻¹ r_i‖_B ≤ ε` when `u_i ≠ A⁻¹ f`. -/
theorem theorem1_repaired_ratio_of_div {A B : Matrix I I ℝ} (hA : A.PosDef) (hB : B.PosDef)
    (P : EuclideanSpace ℝ I → EuclideanSpace ℝ I) (f u₀ : EuclideanSpace ℝ I) {m : ℕ → ℕ}
    (hm0 : m 0 = 0) (hmsucc : ∀ k, m (k + 1) ≤ m k + 1) {i : ℕ} {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hne : A.fcgIterate P f u₀ m i ≠ A⁻¹.toEuclideanLin f)
    (happrox_div : B.energyNorm (P (A.fcgResidual P f u₀ m i) -
        B⁻¹.toEuclideanLin (A.fcgResidual P f u₀ m i)) /
      B.energyNorm (B⁻¹.toEuclideanLin (A.fcgResidual P f u₀ m i)) ≤ ε) :
    let u := A⁻¹.toEuclideanLin f
    let K := (B⁻¹ * A).l2CondNumber * Matrix.notayGamma ε
    A.energyNorm (u - A.fcgIterate P f u₀ m (i + 1)) /
      A.energyNorm (u - A.fcgIterate P f u₀ m i) ≤ (K - 1) / (K + 1) := by
  have hr_ne := residual_ne_zero_of_iterate_ne hA P f u₀ m i hne
  have hB_det : IsUnit B.det := B.isUnit_iff_isUnit_det.mp hB.isUnit
  have hBr_ne : B⁻¹.toEuclideanLin (A.fcgResidual P f u₀ m i) ≠ 0 := by
    intro h0
    have h := congr_arg B.toEuclideanLin h0
    rw [map_zero, ← toEuclideanLin_mul_apply, mul_nonsing_inv B hB_det, toLpLin_one] at h
    exact hr_ne (by simpa using h)
  have hBr_pos : 0 < B.energyNorm (B⁻¹.toEuclideanLin (A.fcgResidual P f u₀ m i)) :=
    lt_of_le_of_ne (B.energyNorm_nonneg _)
      (Ne.symm (mt (Matrix.energyNorm_eq_zero_iff hB).mp hBr_ne))
  have happrox : B.energyNorm (A.fcgPrecondDir P f u₀ m i -
      B⁻¹.toEuclideanLin (A.fcgResidual P f u₀ m i)) ≤
      ε * B.energyNorm (B⁻¹.toEuclideanLin (A.fcgResidual P f u₀ m i)) := by
    rw [A.fcgPrecondDir_def]
    exact (div_le_iff₀ hBr_pos).mp happrox_div
  exact theorem1_repaired_ratio hA hB P f u₀ hm0 hmsucc hε0 hε1 hne happrox

/-- Sharper repaired single-step contraction bound in terms of the symmetrically preconditioned
matrix `Matrix.precondSymm A B = B⁻¹/² A B⁻¹/²` and `Matrix.notayGamma ε`. -/
theorem theorem1_repaired_precondSymm {A B : Matrix I I ℝ} (hA : A.PosDef) (hB : B.PosDef)
    (P : EuclideanSpace ℝ I → EuclideanSpace ℝ I) (f u₀ : EuclideanSpace ℝ I) {m : ℕ → ℕ}
    (hm0 : m 0 = 0) (hmsucc : ∀ k, m (k + 1) ≤ m k + 1) {i : ℕ} {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (happrox : B.energyNorm (A.fcgPrecondDir P f u₀ m i -
        B⁻¹.toEuclideanLin (A.fcgResidual P f u₀ m i)) ≤
      ε * B.energyNorm (B⁻¹.toEuclideanLin (A.fcgResidual P f u₀ m i))) :
    let u := A⁻¹.toEuclideanLin f
    let K := (Matrix.precondSymm A B).l2CondNumber * Matrix.notayGamma ε
    A.energyNorm (u - A.fcgIterate P f u₀ m (i + 1)) ≤
      ((K - 1) / (K + 1)) * A.energyNorm (u - A.fcgIterate P f u₀ m i) := by
  dsimp only
  rw [energyNorm_sub_comm, energyNorm_sub_comm (A⁻¹.toEuclideanLin f)]
  exact A.fcg_energyNorm_sub_le_notay hA hB P f u₀ hm0 hmsucc hε0 hε1 happrox

/-- Sharpest repaired single-step contraction bound using `Matrix.precondSymm A B` and the
sharp distortion factor `Matrix.notayGammaSharp ε = (1 + ε) / (1 - ε)`. -/
theorem theorem1_repaired_sharp {A B : Matrix I I ℝ} (hA : A.PosDef) (hB : B.PosDef)
    (P : EuclideanSpace ℝ I → EuclideanSpace ℝ I) (f u₀ : EuclideanSpace ℝ I) {m : ℕ → ℕ}
    (hm0 : m 0 = 0) (hmsucc : ∀ k, m (k + 1) ≤ m k + 1) {i : ℕ} {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (happrox : B.energyNorm (A.fcgPrecondDir P f u₀ m i -
        B⁻¹.toEuclideanLin (A.fcgResidual P f u₀ m i)) ≤
      ε * B.energyNorm (B⁻¹.toEuclideanLin (A.fcgResidual P f u₀ m i))) :
    let u := A⁻¹.toEuclideanLin f
    let K := (Matrix.precondSymm A B).l2CondNumber * Matrix.notayGammaSharp ε
    A.energyNorm (u - A.fcgIterate P f u₀ m (i + 1)) ≤
      ((K - 1) / (K + 1)) * A.energyNorm (u - A.fcgIterate P f u₀ m i) := by
  dsimp only
  rw [energyNorm_sub_comm, energyNorm_sub_comm (A⁻¹.toEuclideanLin f)]
  exact A.fcg_energyNorm_sub_le hA hB P f u₀ hm0 hmsucc hε0 hε1 happrox

/-- Iterated multi-step $A$-energy contraction of FCG across `k` steps whenever uniform relative
$B$-energy accuracy `ε < 1` holds at every step `i < k`. -/
theorem fcg_multi_step_contraction {A B : Matrix I I ℝ} (hA : A.PosDef) (hB : B.PosDef)
    (P : EuclideanSpace ℝ I → EuclideanSpace ℝ I) (f u₀ : EuclideanSpace ℝ I) {m : ℕ → ℕ}
    (hm0 : m 0 = 0) (hmsucc : ∀ t, m (t + 1) ≤ m t + 1) (k : ℕ) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (happrox : ∀ i < k, B.energyNorm (A.fcgPrecondDir P f u₀ m i -
        B⁻¹.toEuclideanLin (A.fcgResidual P f u₀ m i)) ≤
      ε * B.energyNorm (B⁻¹.toEuclideanLin (A.fcgResidual P f u₀ m i))) :
    let u := A⁻¹.toEuclideanLin f
    let K := (B⁻¹ * A).l2CondNumber * Matrix.notayGamma ε
    A.energyNorm (u - A.fcgIterate P f u₀ m k) ≤
      ((K - 1) / (K + 1)) ^ k * A.energyNorm (u - u₀) := by
  dsimp only
  have hK_ge : 1 ≤ (B⁻¹ * A).l2CondNumber * Matrix.notayGamma ε :=
    one_le_mul_of_one_le_of_one_le
      ((hA.precondSymm hB).one_le_l2CondNumber.trans
        (Matrix.PosDef.l2CondNumber_precondSymm_le_l2CondNumber_inv_mul hA hB))
      (Matrix.one_le_notayGamma hε0 hε1)
  have hrate_nn : 0 ≤ ((B⁻¹ * A).l2CondNumber * Matrix.notayGamma ε - 1) /
      ((B⁻¹ * A).l2CondNumber * Matrix.notayGamma ε + 1) :=
    div_nonneg (by linarith) (by linarith)
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := theorem1_repaired_step hA hB P f u₀ hm0 hmsucc hε0 hε1
      (happrox k (Nat.lt_succ_self k))
    have hprev := ih fun i hi ↦ happrox i (Nat.lt_succ_of_lt hi)
    dsimp only at hstep hprev
    calc A.energyNorm (A⁻¹.toEuclideanLin f - A.fcgIterate P f u₀ m (k + 1))
        ≤ (((B⁻¹ * A).l2CondNumber * Matrix.notayGamma ε - 1) /
            ((B⁻¹ * A).l2CondNumber * Matrix.notayGamma ε + 1)) *
            A.energyNorm (A⁻¹.toEuclideanLin f - A.fcgIterate P f u₀ m k) := hstep
      _ ≤ (((B⁻¹ * A).l2CondNumber * Matrix.notayGamma ε - 1) /
            ((B⁻¹ * A).l2CondNumber * Matrix.notayGamma ε + 1)) *
            ((((B⁻¹ * A).l2CondNumber * Matrix.notayGamma ε - 1) /
              ((B⁻¹ * A).l2CondNumber * Matrix.notayGamma ε + 1)) ^ k *
              A.energyNorm (A⁻¹.toEuclideanLin f - u₀)) :=
          mul_le_mul_of_nonneg_left hprev hrate_nn
      _ = (((B⁻¹ * A).l2CondNumber * Matrix.notayGamma ε - 1) /
            ((B⁻¹ * A).l2CondNumber * Matrix.notayGamma ε + 1)) ^ (k + 1) *
            A.energyNorm (A⁻¹.toEuclideanLin f - u₀) := by ring

/-- Single-step Notay convergence specialization directly for `fcgAlgorithm1` with no external
window-nesting assumption required. -/
theorem alg1_notay_step {A B : Matrix I I ℝ} (hA : A.PosDef) (hB : B.PosDef)
    (P : EuclideanSpace ℝ I → EuclideanSpace ℝ I) (f u₀ : EuclideanSpace ℝ I)
    (mMax i : ℕ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (happrox : let r := (fcgAlgorithm1 A P f u₀ mMax i).2
      B.energyNorm (P r - B⁻¹.toEuclideanLin r) ≤ ε * B.energyNorm (B⁻¹.toEuclideanLin r)) :
    let u := A⁻¹.toEuclideanLin f
    let K := (B⁻¹ * A).l2CondNumber * Matrix.notayGamma ε
    A.energyNorm (u - (fcgAlgorithm1 A P f u₀ mMax (i + 1)).1) ≤
      ((K - 1) / (K + 1)) * A.energyNorm (u - (fcgAlgorithm1 A P f u₀ mMax i).1) := by
  dsimp only at happrox ⊢
  rw [fcgAlgorithm1_eq, fcgAlgorithm1_eq, energyNorm_sub_comm,
    energyNorm_sub_comm (A⁻¹.toEuclideanLin f)]
  have happrox' : B.energyNorm (A.fcgPrecondDir P f u₀ (Matrix.fcgTruncWindow mMax) i -
      B⁻¹.toEuclideanLin (A.fcgResidual P f u₀ (Matrix.fcgTruncWindow mMax) i)) ≤
      ε * B.energyNorm
        (B⁻¹.toEuclideanLin (A.fcgResidual P f u₀ (Matrix.fcgTruncWindow mMax) i)) := by
    rw [A.fcgPrecondDir_def]
    simpa only [fcgAlgorithm1_eq] using happrox
  exact A.fcg_trunc_energyNorm_sub_le_notay hA hB P f u₀ mMax i hε0 hε1 happrox'

/-- Multi-step Notay convergence theorem directly for `fcgAlgorithm1` with no external
window-nesting assumption needed, using the unconditional cyclic-window nesting properties. -/
theorem alg1_notay_convergence {A B : Matrix I I ℝ} (hA : A.PosDef) (hB : B.PosDef)
    (P : EuclideanSpace ℝ I → EuclideanSpace ℝ I) (f u₀ : EuclideanSpace ℝ I)
    (mMax k : ℕ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (happrox : ∀ i < k, let r := (fcgAlgorithm1 A P f u₀ mMax i).2
      B.energyNorm (P r - B⁻¹.toEuclideanLin r) ≤ ε * B.energyNorm (B⁻¹.toEuclideanLin r)) :
    let u := A⁻¹.toEuclideanLin f
    let K := (B⁻¹ * A).l2CondNumber * Matrix.notayGamma ε
    A.energyNorm (u - (fcgAlgorithm1 A P f u₀ mMax k).1) ≤
      ((K - 1) / (K + 1)) ^ k * A.energyNorm (u - u₀) := by
  obtain ⟨hm0, _, hmsucc, _⟩ := alg1Window_nesting mMax
  dsimp only
  rw [fcgAlgorithm1_eq]
  refine fcg_multi_step_contraction hA hB P f u₀ hm0 hmsucc k hε0 hε1 fun i hi ↦ ?_
  rw [A.fcgPrecondDir_def]
  simpa only [fcgAlgorithm1_eq] using happrox i hi

/-- When the preconditioner is exact (`P = B⁻¹.toEuclideanLin`, `ε = 0`), the repaired bound
recovers the classical Kantorovich contraction rate `(κ₂(B⁻¹ A) - 1) / (κ₂(B⁻¹ A) + 1)`. -/
theorem theorem1_exact_precond_step {A B : Matrix I I ℝ} (hA : A.PosDef) (hB : B.PosDef)
    (f u₀ : EuclideanSpace ℝ I) {m : ℕ → ℕ}
    (hm0 : m 0 = 0) (hmsucc : ∀ k, m (k + 1) ≤ m k + 1) (i : ℕ) :
    let u := A⁻¹.toEuclideanLin f
    let κ := (B⁻¹ * A).l2CondNumber
    A.energyNorm (u - A.fcgIterate B⁻¹.toEuclideanLin f u₀ m (i + 1)) ≤
      ((κ - 1) / (κ + 1)) * A.energyNorm (u - A.fcgIterate B⁻¹.toEuclideanLin f u₀ m i) := by
  have happrox : B.energyNorm (A.fcgPrecondDir B⁻¹.toEuclideanLin f u₀ m i -
      B⁻¹.toEuclideanLin (A.fcgResidual B⁻¹.toEuclideanLin f u₀ m i)) ≤
      (0 : ℝ) * B.energyNorm
        (B⁻¹.toEuclideanLin (A.fcgResidual B⁻¹.toEuclideanLin f u₀ m i)) := by
    rw [A.fcgPrecondDir_def, sub_self, Matrix.energyNorm_zero_right, zero_mul]
  have h := theorem1_repaired_step hA hB B⁻¹.toEuclideanLin f u₀ hm0 hmsucc le_rfl zero_lt_one
    happrox
  simpa only [Matrix.notayGamma_zero, mul_one] using h

end RepairedTheorem1

/-! ### 3. Equivalence of Identity-Preconditioned FCG (Full and Truncated) with CG -/

section CgEquivalence

variable {I : Type*} [Fintype I] [DecidableEq I]

private lemma krylovSubspace_map_le_succ (A : Matrix I I ℝ) (r₀ : EuclideanSpace ℝ I) (n : ℕ) :
    (Module.End.krylovSubspace A.toEuclideanLin r₀ n).map A.toEuclideanLin ≤
      Module.End.krylovSubspace A.toEuclideanLin r₀ (n + 1) := by
  let fA : Module.End ℝ (EuclideanSpace ℝ I) := A.toEuclideanLin
  rw [Module.End.krylovSubspace_def, Submodule.map_span, Submodule.span_le]
  rintro _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩
  change fA ((fA ^ j) r₀) ∈ Module.End.krylovSubspace fA r₀ (n + 1)
  rw [← mul_apply_eq_comp, ← pow_succ']
  exact Module.End.pow_apply_mem_krylovSubspace fA r₀ (Nat.succ_lt_succ hj)

private lemma fcgResidual_full_mem_krylovSubspace (A : Matrix I I ℝ) (f u₀ : EuclideanSpace ℝ I)
    (t : ℕ) :
    A.fcgResidual id f u₀ (fun n ↦ n) t ∈
      Module.End.krylovSubspace A.toEuclideanLin (f - A.toEuclideanLin u₀) (t + 1) := by
  let r₀ := f - A.toEuclideanLin u₀
  have hsub : A.fcgResidual id f u₀ (fun n ↦ n) t =
      r₀ - A.toEuclideanLin (A.fcgIterate id f u₀ (fun n ↦ n) t - u₀) := by
    rw [A.fcgResidual_eq_sub, map_sub]
    dsimp only [r₀]
    abel
  rw [hsub]
  refine Submodule.sub_mem _
    (Module.End.krylovSubspace_mono _ _ (Nat.succ_le_succ (Nat.zero_le t))
      (Module.End.mem_krylovSubspace_self le_rfl))
    (krylovSubspace_map_le_succ A r₀ t
      (Submodule.mem_map_of_mem (A.fcgIterate_sub_mem_krylovSubspace f u₀ t)))

private lemma toEuclideanLin_fcgDir_full_mem_krylovSubspace {A : Matrix I I ℝ} (hA : A.PosDef)
    (f u₀ : EuclideanSpace ℝ I) (j : ℕ) :
    A.toEuclideanLin (A.fcgDir id f u₀ (fun n ↦ n) j) ∈
      Module.End.krylovSubspace A.toEuclideanLin (f - A.toEuclideanLin u₀) (j + 2) := by
  let p := A.fcgDir id f u₀ (fun n ↦ n)
  let r := A.fcgResidual id f u₀ (fun n ↦ n)
  let K := Module.End.krylovSubspace A.toEuclideanLin (f - A.toEuclideanLin u₀)
  by_cases hrj : r j = 0
  · have hpj : p j = 0 := by
      dsimp only [p]
      rw [A.fcgDir_eq]
      change id (r j) - ∑ l ∈ Finset.Ico (j - j) j,
        (⟪id (r j), A.toEuclideanLin (p l)⟫_ℝ / ⟪p l, A.toEuclideanLin (p l)⟫_ℝ) • p l = 0
      simp [hrj]
    change A.toEuclideanLin (p j) ∈ K (j + 2)
    rw [hpj, map_zero]
    exact Submodule.zero_mem _
  · have hpr_pos : 0 < ⟪p j, r j⟫_ℝ := by
      dsimp only [p, r]
      rw [A.inner_fcgDir_fcgResidual_eq hA id f u₀ (m := fun n ↦ n) rfl (fun _ ↦ le_rfl) j,
        A.fcgPrecondDir_def, id_eq, real_inner_self_eq_norm_sq]
      exact sq_pos_of_pos (norm_pos_iff.mpr hrj)
    have hpj_ne : p j ≠ 0 := fun h0 ↦ by simp [h0] at hpr_pos
    have hpj_ofLp : (p j).ofLp ≠ 0 := fun h0 ↦ hpj_ne (WithLp.ofLp_injective 2 h0)
    have hpAp_pos : 0 < ⟪p j, A.toEuclideanLin (p j)⟫_ℝ := by
      have hdot : ⟪p j, A.toEuclideanLin (p j)⟫_ℝ = star (p j).ofLp ⬝ᵥ (A *ᵥ (p j).ofLp) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
        rfl
      rw [hdot]
      exact hA.dotProduct_mulVec_pos hpj_ofLp
    let α : ℝ := ⟪p j, r j⟫_ℝ / ⟪p j, A.toEuclideanLin (p j)⟫_ℝ
    have hα_ne : α ≠ 0 := div_ne_zero hpr_pos.ne' hpAp_pos.ne'
    have hsucc : r (j + 1) = r j - α • A.toEuclideanLin (p j) :=
      A.fcgResidual_succ id f u₀ (fun n ↦ n) j
    have hAp : A.toEuclideanLin (p j) = α⁻¹ • (r j - r (j + 1)) := by
      have hsub : α • A.toEuclideanLin (p j) = r j - r (j + 1) := by rw [hsucc]; abel
      rw [← hsub, smul_smul, inv_mul_cancel₀ hα_ne, one_smul]
    change A.toEuclideanLin (p j) ∈ K (j + 2)
    rw [hAp]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _
      (Module.End.krylovSubspace_mono _ _ (Nat.le_succ (j + 1))
        (fcgResidual_full_mem_krylovSubspace A f u₀ j))
      (fcgResidual_full_mem_krylovSubspace A f u₀ (j + 1)))

private lemma inner_fcgResidual_full_toEuclideanLin_fcgDir_eq_zero {A : Matrix I I ℝ}
    (hA : A.PosDef) (f u₀ : EuclideanSpace ℝ I) {j k : ℕ} (hjk : j + 1 < k) :
    ⟪A.fcgResidual id f u₀ (fun n ↦ n) k,
      A.toEuclideanLin (A.fcgDir id f u₀ (fun n ↦ n) j)⟫_ℝ = 0 := by
  have hr_eq : A.fcgResidual id f u₀ (fun n ↦ n) k =
      f - A.toEuclideanLin (A.cgIterate f u₀ k) := by
    rw [A.fcgResidual_eq_sub, A.fcgIterate_id_eq_cgIterate hA]
  rw [hr_eq]
  exact A.cgIterate_orthog hA f u₀ k
    (Module.End.krylovSubspace_mono _ _ hjk
      (toEuclideanLin_fcgDir_full_mem_krylovSubspace hA f u₀ j))

/-- Full-window FCG with identity preconditioner coincides with standard Conjugate Gradients at
every iteration `k : ℕ`. -/
theorem fcg_full_id_eq_cg {A : Matrix I I ℝ} (hA : A.PosDef) (f u₀ : EuclideanSpace ℝ I)
    (k : ℕ) :
    A.fcgIterate id f u₀ (fun n ↦ n) k = A.cgIterate f u₀ k :=
  A.fcgIterate_id_eq_cgIterate hA f u₀ k

private lemma fcg_alg1_eq_full_id {A : Matrix I I ℝ} (hA : A.PosDef)
    (f u₀ : EuclideanSpace ℝ I) (mMax : ℕ) :
    ∀ k : ℕ,
      A.fcgIterate id f u₀ (Matrix.fcgTruncWindow mMax) k =
          A.fcgIterate id f u₀ (fun n ↦ n) k ∧
        A.fcgResidual id f u₀ (Matrix.fcgTruncWindow mMax) k =
          A.fcgResidual id f u₀ (fun n ↦ n) k ∧
        A.fcgDir id f u₀ (Matrix.fcgTruncWindow mMax) k =
          A.fcgDir id f u₀ (fun n ↦ n) k := by
  let m := Matrix.fcgTruncWindow mMax
  obtain ⟨_, _, _, hmpos⟩ := alg1Window_nesting mMax
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero =>
      refine ⟨by simp, by simp, ?_⟩
      rw [A.fcgDir_eq, A.fcgDir_eq, A.fcgResidual_zero, A.fcgResidual_zero]
      simp
    | succ k =>
      obtain ⟨ihu, ihr, ihp⟩ := ih k (Nat.lt_succ_self k)
      have hu_succ : A.fcgIterate id f u₀ m (k + 1) =
          A.fcgIterate id f u₀ (fun n ↦ n) (k + 1) := by
        rw [A.fcgIterate_succ, A.fcgIterate_succ, ihu, ihr, ihp]
      have hr_succ : A.fcgResidual id f u₀ m (k + 1) =
          A.fcgResidual id f u₀ (fun n ↦ n) (k + 1) := by
        rw [A.fcgResidual_succ, A.fcgResidual_succ, ihr, ihp]
      refine ⟨hu_succ, hr_succ, ?_⟩
      rw [A.fcgDir_eq, A.fcgDir_eq, hr_succ, Nat.sub_self]
      congr 1
      let rFull := A.fcgResidual id f u₀ (fun n ↦ n) (k + 1)
      let pFull := A.fcgDir id f u₀ (fun n ↦ n)
      let term : ℕ → EuclideanSpace ℝ I := fun j ↦
        (⟪id rFull, A.toEuclideanLin (pFull j)⟫_ℝ /
          ⟪pFull j, A.toEuclideanLin (pFull j)⟫_ℝ) • pFull j
      have hsplit : ∑ j ∈ Finset.Ico 0 (k + 1), term j =
          ∑ j ∈ Finset.Ico 0 (k + 1 - m (k + 1)), term j +
            ∑ j ∈ Finset.Ico (k + 1 - m (k + 1)) (k + 1), term j :=
        (Finset.sum_Ico_consecutive term (Nat.zero_le _) (Nat.sub_le (k + 1) (m (k + 1)))).symm
      have hm_ge1 : 1 ≤ m (k + 1) := hmpos (k + 1) (Nat.succ_pos k)
      have hhead_zero : ∑ j ∈ Finset.Ico 0 (k + 1 - m (k + 1)), term j = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hj_lt : j + 1 < k + 1 := by
          have := (Finset.mem_Ico.mp hj).2
          omega
        simp only [term, id_eq]
        rw [inner_fcgResidual_full_toEuclideanLin_fcgDir_eq_zero hA f u₀ hj_lt,
          zero_div, zero_smul]
      change _ = ∑ j ∈ Finset.Ico 0 (k + 1), term j
      rw [hsplit, hhead_zero, zero_add]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_lt : j < k + 1 := (Finset.mem_Ico.mp hj).2
      simp only [term]
      rw [(ih j hj_lt).2.2]

/-- Truncated FCG with cyclic truncation window `Matrix.fcgTruncWindow mMax` and identity
preconditioner coincides with standard Conjugate Gradients for every `mMax : ℕ` and `k : ℕ`. -/
theorem fcg_alg1_id_eq_cg {A : Matrix I I ℝ} (hA : A.PosDef) (f u₀ : EuclideanSpace ℝ I)
    (mMax k : ℕ) :
    A.fcgIterate id f u₀ (Matrix.fcgTruncWindow mMax) k = A.cgIterate f u₀ k := by
  rw [(fcg_alg1_eq_full_id hA f u₀ mMax k).1, fcg_full_id_eq_cg hA]

/-- Direct `fcgAlgorithm1` specialization with `P = id`: `fcgAlgorithm1 A id f u₀ mMax k` outputs
`(A.cgIterate f u₀ k, f - A (A.cgIterate f u₀ k))` for every `mMax : ℕ` and `k : ℕ`. -/
theorem fcgAlgorithm1_id_eq_cg {A : Matrix I I ℝ} (hA : A.PosDef) (f u₀ : EuclideanSpace ℝ I)
    (mMax k : ℕ) :
    fcgAlgorithm1 A id f u₀ mMax k =
      (A.cgIterate f u₀ k, f - A.toEuclideanLin (A.cgIterate f u₀ k)) := by
  rw [fcgAlgorithm1_eq, fcg_alg1_id_eq_cg hA, A.fcgResidual_eq_sub, fcg_alg1_id_eq_cg hA]

end CgEquivalence

/-! ### 4. Concrete `Fin 2` Non-Vacuity Witness -/

section NonVacuityWitness

/-- Concrete `[Nontrivial]` `Fin 2` witness on `A = diagonal ![4, 1]`, `B = 1`, and a genuinely
nonlinear preconditioner `P ≠ id`: verifies `alg1_notay_convergence` at `mMax = 20` with
contraction factor `12 / 13` per step and `fcg_alg1_id_eq_cg` for every `mMax` and `k`. -/
theorem exists_alg1_notay_and_cg_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![4, 1]
    let B : Matrix (Fin 2) (Fin 2) ℝ := 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let P : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun r ↦ r + ((1 / 2 : ℝ) * min 1 ‖r‖) • e₁
    let f : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![4, 1]
    let u₀ : EuclideanSpace ℝ (Fin 2) := 0
    A.PosDef ∧ B.PosDef ∧ A ≠ 1 ∧ P ≠ id ∧
      (B⁻¹ * A).l2CondNumber = 4 ∧
      Matrix.notayGamma (1 / 2) = 25 / 4 ∧
      u₀ ≠ A⁻¹.toEuclideanLin f ∧
      (∀ k : ℕ,
        A.energyNorm (A⁻¹.toEuclideanLin f - (fcgAlgorithm1 A P f u₀ 20 k).1) ≤
          (12 / 13 : ℝ) ^ k * A.energyNorm (A⁻¹.toEuclideanLin f - u₀)) ∧
      (∀ mMax k : ℕ,
        A.fcgIterate id f u₀ (Matrix.fcgTruncWindow mMax) k = A.cgIterate f u₀ k) ∧
      (fcgAlgorithm1 A id f u₀ 20 2).1 = A⁻¹.toEuclideanLin f := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![4, 1]
  set B : Matrix (Fin 2) (Fin 2) ℝ := 1
  set e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  set P : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun r ↦ r + ((1 / 2 : ℝ) * min 1 ‖r‖) • e₁
  set f : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![4, 1]
  set u₀ : EuclideanSpace ℝ (Fin 2) := 0
  have hA : A.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hB : B.PosDef := Matrix.PosDef.one
  have hA_ne : A ≠ 1 := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0
    simp [A] at h00
  have he₁_norm : ‖e₁‖ = 1 := by
    have hsq : ‖e₁‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [e₁, Fin.sum_univ_two]
    rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_one]
  have hP_ne : P ≠ id := fun h ↦ by
    let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    have hv_norm : ‖v‖ = 1 := by
      have hsq : ‖v‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [v, Fin.sum_univ_two]
      rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_one]
    have hv_eq := congrFun h v
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 1) hv_eq
    simp [P, v, e₁, hv_norm] at h1
  have hBinv : B⁻¹ = 1 := inv_one
  have hcond : (B⁻¹ * A).l2CondNumber = 4 := by
    rw [hBinv, Matrix.one_mul]
    have hquad : ∀ x : EuclideanSpace ℝ (Fin 2),
        ⟪x, A.toEuclideanLin x⟫_ℝ = 4 * x 0 ^ 2 + x 1 ^ 2 := fun x ↦ by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [A, toLpLin_apply, Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_two]
      ring
    have hnorm : ∀ x : EuclideanSpace ℝ (Fin 2), ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := fun x ↦ by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two]
    have hmin_ge : 1 ≤ hA.isHermitian.minEigenvalue :=
      hA.isHermitian.le_minEigenvalue_of_forall_le_re_inner fun x ↦ by
        rw [RCLike.re_to_real, hquad, hnorm]; nlinarith [sq_nonneg (x 0)]
    have hmin_le : hA.isHermitian.minEigenvalue ≤ 1 := by
      have h := hA.isHermitian.minEigenvalue_mul_norm_sq_le_re_inner e₁
      rw [RCLike.re_to_real, hquad, hnorm] at h
      simpa [e₁] using h
    have hmax_le : hA.isHermitian.maxEigenvalue ≤ 4 :=
      hA.isHermitian.maxEigenvalue_le_of_forall_re_inner_le fun x ↦ by
        rw [RCLike.re_to_real, hquad, hnorm]; nlinarith [sq_nonneg (x 1)]
    have hmax_ge : 4 ≤ hA.isHermitian.maxEigenvalue := by
      let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
      have h := hA.isHermitian.re_inner_le_maxEigenvalue_mul_norm_sq e₀
      rw [RCLike.re_to_real, hquad, hnorm] at h
      simpa [e₀] using h
    rw [hA.l2CondNumber_eq_div_eigenvalues, le_antisymm hmin_le hmin_ge,
      le_antisymm hmax_ge hmax_le, div_one]
  have hgamma : Matrix.notayGamma (1 / 2) = 25 / 4 := by
    rw [Matrix.notayGamma_def]
    norm_num
  have hu0_ne : u₀ ≠ A⁻¹.toEuclideanLin f := by
    intro h0
    have hdet : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA.isUnit
    have hf0 : f = 0 := by
      have hmul : A.toEuclideanLin (A⁻¹.toEuclideanLin f) = f :=
        WithLp.ofLp_injective 2 (by
          change A *ᵥ (A⁻¹ *ᵥ f.ofLp) = f.ofLp
          rw [mulVec_mulVec, mul_nonsing_inv A hdet, one_mulVec])
      rw [← hmul, ← h0, show u₀ = 0 from rfl, map_zero]
    simpa [f] using congrFun (congrArg WithLp.ofLp hf0) 0
  have hB_enorm : ∀ v : EuclideanSpace ℝ (Fin 2), B.energyNorm v = ‖v‖ := fun v ↦ by
    rw [B.energyNorm_def, RCLike.re_to_real]
    have h1 : B.toEuclideanLin v = v := WithLp.ofLp_injective 2 (by simp [B])
    rw [h1, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  have happrox : ∀ r : EuclideanSpace ℝ (Fin 2),
      B.energyNorm (P r - B⁻¹.toEuclideanLin r) ≤
        (1 / 2 : ℝ) * B.energyNorm (B⁻¹.toEuclideanLin r) := fun r ↦ by
    have hBr : B⁻¹.toEuclideanLin r = r := by
      rw [hBinv]
      exact WithLp.ofLp_injective 2 (by simp)
    rw [hBr, hB_enorm, hB_enorm, show P r - r = ((1 / 2 : ℝ) * min 1 ‖r‖) • e₁ by
      simp only [P]; abel, norm_smul, he₁_norm, mul_one,
      Real.norm_of_nonneg (mul_nonneg (by norm_num) (le_min zero_le_one (norm_nonneg _)))]
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
  have hconv : ∀ k : ℕ,
      A.energyNorm (A⁻¹.toEuclideanLin f - (fcgAlgorithm1 A P f u₀ 20 k).1) ≤
        (12 / 13 : ℝ) ^ k * A.energyNorm (A⁻¹.toEuclideanLin f - u₀) := fun k ↦ by
    have hk := alg1_notay_convergence hA hB P f u₀ 20 k (by norm_num) (by norm_num)
      fun i _ ↦ happrox _
    dsimp only at hk
    rw [hcond, hgamma] at hk
    norm_num at hk
    exact hk
  have hcg : ∀ mMax k : ℕ,
      A.fcgIterate id f u₀ (Matrix.fcgTruncWindow mMax) k = A.cgIterate f u₀ k :=
    fun mMax k ↦ fcg_alg1_id_eq_cg hA f u₀ mMax k
  have hterm : (fcgAlgorithm1 A id f u₀ 20 2).1 = A⁻¹.toEuclideanLin f := by
    rw [(fcgAlgorithm1_id_eq_cg hA f u₀ 20 2)]
    exact A.cgIterate_eq_of_card_le hA f u₀ (by simp)
  exact ⟨hA, hB, hA_ne, hP_ne, hcond, hgamma, hu0_ne, hconv, hcg, hterm⟩

end NonVacuityWitness

end Papers.arxiv_2402_05598
