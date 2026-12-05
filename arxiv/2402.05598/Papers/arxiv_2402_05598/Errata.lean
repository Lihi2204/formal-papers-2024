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
# Errata Analysis for `thm:theorem_1`: Unconstrained Truncation Windows and Repair

Formalizes the literal unguarded statement of `thm:theorem_1` from
`main_parts/preconditioner.tex` (`arXiv:2402.05598`) over arbitrary nonnegative integer
truncation sequences $\{m_i\}_{i \ge 0}$ — both pointwise (`Theorem1LiteralClaim`) and
universal-in-$j$ with nonzero residual and error (`Theorem1LiteralUniversalClaim`) — and refutes
both on an explicit `Fin 3` SPD diagonal system under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`). We then record the minimal repair
(`theorem1_repaired_from_errata`, `theorem1_repaired_ratio_from_errata`) via Notay's nesting
conditions $m_0 = 0$ and $m_{k+1} \le m_k + 1$.

## Source correspondence & errata

- `main_parts/preconditioner.tex`:
  - `thm:theorem_1` quantifies over an arbitrary sequence `{m_i}_{i=0,1,...}` without Notay's
    nesting conditions `m_0 = 0` and `∀ k, m_{k+1} ≤ m_k + 1`. On `Fin 3` with
    `A = diagonal ![1, 2, 10]`, `B = 1`, `P = id`, `f = (1, 1, 1)`, `u₀ = 0`, and
    `m = fun k ↦ if k = 2 then 2 else 0` (which satisfies `m 0 = 0` and `∀ k, m k ≤ k`), every
    step `j : ℕ` has `r_j ≠ 0` and relative $B$-energy error `0 < 1`, yet step `i = 2` violates
    Notay's contraction ratio `9 / 11`.
-/

public section

namespace Papers.arxiv_2402_05598

open Matrix
open scoped Matrix InnerProductSpace MatrixOrder

/-! ### 1. Literal Statements of `thm:theorem_1` -/

section LiteralClaims

/-- Literal pointwise ("for any `i`") reading of `thm:theorem_1` (`main_parts/preconditioner.tex`)
over an arbitrary nonnegative integer sequence `m : ℕ → ℕ`, without Notay's nesting hypothesis
`m 0 = 0 ∧ ∀ k, m (k + 1) ≤ m k + 1`. -/
def Theorem1LiteralClaim : Prop :=
  ∀ {n : ℕ} [NeZero n] (A B : Matrix (Fin n) (Fin n) ℝ),
    A.PosDef → B.PosDef →
    ∀ (P : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (f u₀ : EuclideanSpace ℝ (Fin n)) (m : ℕ → ℕ) (i : ℕ) (ε : ℝ),
      0 ≤ ε → ε < 1 →
      B.energyNorm (P (A.fcgResidual P f u₀ m i) -
          B⁻¹.toEuclideanLin (A.fcgResidual P f u₀ m i)) /
        B.energyNorm (B⁻¹.toEuclideanLin (A.fcgResidual P f u₀ m i)) ≤ ε →
      A.energyNorm (A⁻¹.toEuclideanLin f - A.fcgIterate P f u₀ m (i + 1)) /
        A.energyNorm (A⁻¹.toEuclideanLin f - A.fcgIterate P f u₀ m i) ≤
        ((B⁻¹ * A).l2CondNumber * Matrix.notayGamma ε - 1) /
          ((B⁻¹ * A).l2CondNumber * Matrix.notayGamma ε + 1)

/-- Definitional characterization of `Theorem1LiteralClaim`. -/
theorem theorem1LiteralClaim_iff :
    Theorem1LiteralClaim ↔
      ∀ {n : ℕ} [NeZero n] (A B : Matrix (Fin n) (Fin n) ℝ),
        A.PosDef → B.PosDef →
        ∀ (P : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
          (f u₀ : EuclideanSpace ℝ (Fin n)) (m : ℕ → ℕ) (i : ℕ) (ε : ℝ),
          0 ≤ ε → ε < 1 →
          B.energyNorm (P (A.fcgResidual P f u₀ m i) -
              B⁻¹.toEuclideanLin (A.fcgResidual P f u₀ m i)) /
            B.energyNorm (B⁻¹.toEuclideanLin (A.fcgResidual P f u₀ m i)) ≤ ε →
          A.energyNorm (A⁻¹.toEuclideanLin f - A.fcgIterate P f u₀ m (i + 1)) /
            A.energyNorm (A⁻¹.toEuclideanLin f - A.fcgIterate P f u₀ m i) ≤
            ((B⁻¹ * A).l2CondNumber * Matrix.notayGamma ε - 1) /
              ((B⁻¹ * A).l2CondNumber * Matrix.notayGamma ε + 1) :=
  Iff.rfl

/-- Literal universal-in-`j` reading of `thm:theorem_1` (`main_parts/preconditioner.tex`) where
relative $B$-energy accuracy `0 ≤ ε j < 1` is assumed for every step `j : ℕ`, together with
nonzero residual `r_i ≠ 0` and nonzero error `u_i ≠ A⁻¹ f` at the target step `i`. -/
def Theorem1LiteralUniversalClaim : Prop :=
  ∀ {n : ℕ} [NeZero n] (A B : Matrix (Fin n) (Fin n) ℝ),
    A.PosDef → B.PosDef →
    ∀ (P : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (f u₀ : EuclideanSpace ℝ (Fin n)) (m : ℕ → ℕ) (ε : ℕ → ℝ),
      (∀ j : ℕ, 0 ≤ ε j ∧ ε j < 1) →
      (∀ j : ℕ,
        B.energyNorm (P (A.fcgResidual P f u₀ m j) -
            B⁻¹.toEuclideanLin (A.fcgResidual P f u₀ m j)) ≤
          ε j * B.energyNorm (B⁻¹.toEuclideanLin (A.fcgResidual P f u₀ m j))) →
      ∀ i : ℕ,
        A.fcgResidual P f u₀ m i ≠ 0 →
        A.fcgIterate P f u₀ m i ≠ A⁻¹.toEuclideanLin f →
        A.energyNorm (A⁻¹.toEuclideanLin f - A.fcgIterate P f u₀ m (i + 1)) /
          A.energyNorm (A⁻¹.toEuclideanLin f - A.fcgIterate P f u₀ m i) ≤
          ((B⁻¹ * A).l2CondNumber * Matrix.notayGamma (ε i) - 1) /
            ((B⁻¹ * A).l2CondNumber * Matrix.notayGamma (ε i) + 1)

/-- Definitional characterization of `Theorem1LiteralUniversalClaim`. -/
theorem theorem1LiteralUniversalClaim_iff :
    Theorem1LiteralUniversalClaim ↔
      ∀ {n : ℕ} [NeZero n] (A B : Matrix (Fin n) (Fin n) ℝ),
        A.PosDef → B.PosDef →
        ∀ (P : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
          (f u₀ : EuclideanSpace ℝ (Fin n)) (m : ℕ → ℕ) (ε : ℕ → ℝ),
          (∀ j : ℕ, 0 ≤ ε j ∧ ε j < 1) →
          (∀ j : ℕ,
            B.energyNorm (P (A.fcgResidual P f u₀ m j) -
                B⁻¹.toEuclideanLin (A.fcgResidual P f u₀ m j)) ≤
              ε j * B.energyNorm (B⁻¹.toEuclideanLin (A.fcgResidual P f u₀ m j))) →
          ∀ i : ℕ,
            A.fcgResidual P f u₀ m i ≠ 0 →
            A.fcgIterate P f u₀ m i ≠ A⁻¹.toEuclideanLin f →
            A.energyNorm (A⁻¹.toEuclideanLin f - A.fcgIterate P f u₀ m (i + 1)) /
              A.energyNorm (A⁻¹.toEuclideanLin f - A.fcgIterate P f u₀ m i) ≤
              ((B⁻¹ * A).l2CondNumber * Matrix.notayGamma (ε i) - 1) /
                ((B⁻¹ * A).l2CondNumber * Matrix.notayGamma (ε i) + 1) :=
  Iff.rfl

end LiteralClaims

/-! ### 2. Explicit `Fin 3` Counterexample and Refutations -/

section Counterexample

private lemma energyNorm_sub_comm {I : Type*} [Fintype I] [DecidableEq I] {A : Matrix I I ℝ}
    (x y : EuclideanSpace ℝ I) : A.energyNorm (x - y) = A.energyNorm (y - x) := by
  rw [← neg_sub y x, Matrix.energyNorm_neg]

private lemma toEuclideanLin_mul_apply {I : Type*} [Fintype I] [DecidableEq I]
    {X Y : Matrix I I ℝ} (v : EuclideanSpace ℝ I) :
    (X * Y).toEuclideanLin v = X.toEuclideanLin (Y.toEuclideanLin v) :=
  WithLp.ofLp_injective 2 (by rw [toLpLin_apply, toLpLin_apply, toLpLin_apply, mulVec_mulVec])

private lemma fin3_vec_step (x y z α : ℝ) :
    WithLp.toLp 2 ![x, y, z] - α • WithLp.toLp 2 ![x, 2 * y, 10 * z] =
      WithLp.toLp 2 ![(1 - α) * x, (1 - 2 * α) * y, (1 - 10 * α) * z] := by
  apply WithLp.ofLp_injective 2
  ext i; fin_cases i <;> simp <;> ring

private lemma fin3_steepest_step_nonzero {x : ℝ} (y : ℝ) {z : ℝ} (hx : x ≠ 0) (hz : z ≠ 0) :
    let α := (x ^ 2 + y ^ 2 + z ^ 2) / (x ^ 2 + 2 * y ^ 2 + 10 * z ^ 2)
    (1 - α) * x ≠ 0 ∧ (1 - 10 * α) * z ≠ 0 := by
  intro α
  have hden : 0 < x ^ 2 + 2 * y ^ 2 + 10 * z ^ 2 := by
    nlinarith [sq_pos_of_ne_zero hx, sq_nonneg y, sq_pos_of_ne_zero hz]
  have h1a : 1 - α ≠ 0 := by
    intro h0
    have heq := (div_eq_one_iff_eq hden.ne').mp (sub_eq_zero.mp h0).symm
    have hz_sq : 9 * z ^ 2 = 0 := by nlinarith [sq_nonneg y, sq_nonneg z]
    exact hz (sq_eq_zero_iff.mp (by linarith))
  have h10a : 1 - 10 * α ≠ 0 := by
    intro h0
    have h1 : 10 * (x ^ 2 + y ^ 2 + z ^ 2) / (x ^ 2 + 2 * y ^ 2 + 10 * z ^ 2) = 1 := by
      simpa [α, mul_div_assoc] using (sub_eq_zero.mp h0).symm
    have heq := (div_eq_one_iff_eq hden.ne').mp h1
    have hx_sq : 9 * x ^ 2 = 0 := by nlinarith [sq_nonneg y, sq_nonneg x]
    exact hx (sq_eq_zero_iff.mp (by linarith))
  exact ⟨mul_ne_zero h1a hx, mul_ne_zero h10a hz⟩

private lemma fin3_diag_l2CondNumber :
    let A : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![1, 2, 10]
    (1⁻¹ * A).l2CondNumber = 10 := by
  intro A
  have hA : A.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hquad : ∀ x : EuclideanSpace ℝ (Fin 3),
      ⟪x, A.toEuclideanLin x⟫_ℝ = x 0 ^ 2 + 2 * x 1 ^ 2 + 10 * x 2 ^ 2 := fun x ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [A, toLpLin_apply, Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_three]
    ring
  have hnorm : ∀ x : EuclideanSpace ℝ (Fin 3), ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := fun x ↦ by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three]
  have hmin_ge : 1 ≤ hA.isHermitian.minEigenvalue :=
    hA.isHermitian.le_minEigenvalue_of_forall_le_re_inner fun x ↦ by
      rw [RCLike.re_to_real, hquad, hnorm]; nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]
  have hmin_le : hA.isHermitian.minEigenvalue ≤ 1 := by
    have h := hA.isHermitian.minEigenvalue_mul_norm_sq_le_re_inner (WithLp.toLp 2 ![1, 0, 0])
    rw [RCLike.re_to_real, hquad, hnorm] at h; simpa using h
  have hmax_le : hA.isHermitian.maxEigenvalue ≤ 10 :=
    hA.isHermitian.maxEigenvalue_le_of_forall_re_inner_le fun x ↦ by
      rw [RCLike.re_to_real, hquad, hnorm]; nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  have hmax_ge : 10 ≤ hA.isHermitian.maxEigenvalue := by
    have h := hA.isHermitian.re_inner_le_maxEigenvalue_mul_norm_sq (WithLp.toLp 2 ![0, 0, 1])
    rw [RCLike.re_to_real, hquad, hnorm] at h; simpa using h
  rw [inv_one, Matrix.one_mul, hA.l2CondNumber_eq_div_eigenvalues,
    le_antisymm hmin_le hmin_ge, le_antisymm hmax_ge hmax_le, div_one]

/-- Explicit `Fin 3` counterexample verifying every hypothesis of `thm:theorem_1` (including
`m 0 = 0`, `∀ k, m k ≤ k`, `P = id`, `B = 1` giving relative $B$-energy error `0` at every
step `j : ℕ`, and non-vanishing residuals/errors at `i = 2` and all `j : ℕ`) while violating
Notay's contraction ratio `9 / 11` at step `i = 2`. -/
theorem theorem1_counterexample_fin_three :
    let A : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![1, 2, 10]
    let B : Matrix (Fin 3) (Fin 3) ℝ := 1
    let P : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := id
    let f : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, 1]
    let u₀ : EuclideanSpace ℝ (Fin 3) := 0
    let m : ℕ → ℕ := fun k ↦ if k = 2 then 2 else 0
    A.PosDef ∧ B.PosDef ∧ m 0 = 0 ∧ (∀ k : ℕ, m k ≤ k) ∧
      A.fcgResidual P f u₀ m 2 ≠ 0 ∧
      A.fcgIterate P f u₀ m 2 ≠ A⁻¹.toEuclideanLin f ∧
      B.energyNorm (B⁻¹.toEuclideanLin (A.fcgResidual P f u₀ m 2)) ≠ 0 ∧
      A.energyNorm (A.fcgIterate P f u₀ m 2 - A⁻¹.toEuclideanLin f) ≠ 0 ∧
      (∀ j : ℕ,
        B.energyNorm (P (A.fcgResidual P f u₀ m j) -
          B⁻¹.toEuclideanLin (A.fcgResidual P f u₀ m j)) = 0) ∧
      (∀ j : ℕ, A.fcgResidual P f u₀ m j ≠ 0) ∧
      ((B⁻¹ * A).l2CondNumber * Matrix.notayGamma 0 - 1) /
          ((B⁻¹ * A).l2CondNumber * Matrix.notayGamma 0 + 1) <
        A.energyNorm (A⁻¹.toEuclideanLin f - A.fcgIterate P f u₀ m 3) /
          A.energyNorm (A⁻¹.toEuclideanLin f - A.fcgIterate P f u₀ m 2) := by
  dsimp only
  set A : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![1, 2, 10]
  set B : Matrix (Fin 3) (Fin 3) ℝ := 1
  set P : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := id
  set f : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, 1]
  set u₀ : EuclideanSpace ℝ (Fin 3) := 0
  set m : ℕ → ℕ := fun k ↦ if k = 2 then 2 else 0
  have hA : A.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hB : B.PosDef := Matrix.PosDef.one
  have hm0 : m 0 = 0 := rfl
  have hm_le : ∀ k : ℕ, m k ≤ k := fun k ↦ by by_cases hk : k = 2 <;> simp [m, hk]
  have hBinv_apply : ∀ v : EuclideanSpace ℝ (Fin 3), B⁻¹.toEuclideanLin v = v := fun v ↦ by
    rw [show B⁻¹ = (1 : Matrix (Fin 3) (Fin 3) ℝ) from inv_one]
    exact WithLp.ofLp_injective 2 (by simp)
  have happrox_zero : ∀ j : ℕ,
      B.energyNorm (P (A.fcgResidual P f u₀ m j) -
        B⁻¹.toEuclideanLin (A.fcgResidual P f u₀ m j)) = 0 := fun j ↦ by
    rw [hBinv_apply]; simp [P]
  let vec3 : ℝ → ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun x y z ↦ WithLp.toLp 2 ![x, y, z]
  have hAvec : ∀ x y z : ℝ, A.toEuclideanLin (vec3 x y z) = vec3 x (2 * y) (10 * z) := by
    intro x y z; apply WithLp.ofLp_injective 2; ext i
    fin_cases i <;> simp [A, vec3, toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hinner3 : ∀ x₁ y₁ z₁ x₂ y₂ z₂ : ℝ,
      ⟪vec3 x₁ y₁ z₁, vec3 x₂ y₂ z₂⟫_ℝ = x₁ * x₂ + y₁ * y₂ + z₁ * z₂ := by
    intro x₁ y₁ z₁ x₂ y₂ z₂
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [vec3, dotProduct, Fin.sum_univ_three]; ring
  have henorm3 : ∀ x y z : ℝ,
      A.energyNorm (vec3 x y z) ^ 2 = x ^ 2 + 2 * y ^ 2 + 10 * z ^ 2 := by
    intro x y z
    rw [A.energyNorm_def, RCLike.re_to_real, Real.sq_sqrt (by
      rw [hAvec, hinner3]; nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]), hAvec, hinner3]
    ring
  have hvec3_sub : ∀ x₁ y₁ z₁ x₂ y₂ z₂ : ℝ,
      vec3 x₁ y₁ z₁ - vec3 x₂ y₂ z₂ = vec3 (x₁ - x₂) (y₁ - y₂) (z₁ - z₂) := by
    intro x₁ y₁ z₁ x₂ y₂ z₂; apply WithLp.ofLp_injective 2
    ext i; fin_cases i <;> simp [vec3]
  have hr0 : A.fcgResidual P f u₀ m 0 = vec3 1 1 1 := by
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp [fcgResidual_zero, u₀, f, vec3]
  have hp0 : A.fcgDir P f u₀ m 0 = vec3 1 1 1 := by
    rw [fcgDir_eq, show (0 : ℕ) - m 0 = 0 from rfl, Finset.Ico_self, Finset.sum_empty, sub_zero]
    exact hr0
  have hu1 : A.fcgIterate P f u₀ m 1 = vec3 (3 / 13) (3 / 13) (3 / 13) := by
    rw [fcgIterate_succ, fcgIterate_zero, zero_add, hp0, hr0, hAvec, hinner3, hinner3]
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp [vec3] <;> norm_num
  have hr1 : A.fcgResidual P f u₀ m 1 = vec3 (10 / 13) (7 / 13) (-17 / 13) := by
    rw [fcgResidual_eq_sub, hu1, hAvec]
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp [f, vec3] <;> norm_num
  have hp1 : A.fcgDir P f u₀ m 1 = vec3 (10 / 13) (7 / 13) (-17 / 13) := by
    rw [fcgDir_eq, show m 1 = 0 from rfl, Nat.sub_zero, Finset.Ico_self, Finset.sum_empty,
      sub_zero]
    exact hr1
  have hu2 : A.fcgIterate P f u₀ m 2 = vec3 (3411 / 10036) (6165 / 20072) (909 / 20072) := by
    rw [fcgIterate_succ, hu1, hp1, hr1, hAvec, hinner3, hinner3]
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp [vec3] <;> norm_num
  have hr2 : A.fcgResidual P f u₀ m 2 = vec3 (6625 / 10036) (3871 / 10036) (5491 / 10036) := by
    rw [fcgResidual_eq_sub, hu2, hAvec]
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp [f, vec3] <;> norm_num
  have hp2 : A.fcgDir P f u₀ m 2 =
      vec3 (3033077 / 7747792) (594439 / 15495584) (-6660593 / 15495584) := by
    rw [fcgDir_eq, show m 2 = 2 from rfl, Nat.sub_self, show Finset.Ico 0 2 = {0, 1} by decide]
    rw [Finset.sum_pair (by decide), show P (A.fcgResidual P f u₀ m 2) =
        vec3 (6625 / 10036) (3871 / 10036) (5491 / 10036) from hr2,
      hp0, hp1, hAvec, hAvec, hinner3, hinner3, hinner3, hinner3]
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp [vec3] <;> norm_num
  have hu3 : A.fcgIterate P f u₀ m 3 = vec3 (7839369927 / 22571773828)
      (180679981869 / 586866119528) (21788328933 / 586866119528) := by
    rw [fcgIterate_succ, hu2, hp2, hr2, hAvec, hinner3, hinner3]
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp [vec3] <;> norm_num
  have hxstar : A⁻¹.toEuclideanLin f = vec3 1 (1 / 2) (1 / 10) := by
    have hinv : A.toEuclideanLin (vec3 1 (1 / 2) (1 / 10)) = f := by
      rw [hAvec]; apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp [f, vec3]
    have h := congr_arg A⁻¹.toEuclideanLin hinv
    rw [← toEuclideanLin_mul_apply, nonsing_inv_mul A (A.isUnit_iff_isUnit_det.mp hA.isUnit),
      toLpLin_one, LinearMap.id_apply] at h
    exact h.symm
  have hr2_ne : A.fcgResidual P f u₀ m 2 ≠ 0 := fun h0 ↦ by
    have hc := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 0) h0
    rw [hr2] at hc; norm_num [vec3] at hc
  have hu2_ne : A.fcgIterate P f u₀ m 2 ≠ A⁻¹.toEuclideanLin f := fun h0 ↦ by
    have hc := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 0) h0
    rw [hu2, hxstar] at hc; norm_num [vec3] at hc
  have hBr2_ne : B.energyNorm (B⁻¹.toEuclideanLin (A.fcgResidual P f u₀ m 2)) ≠ 0 := by
    rw [hBinv_apply]; exact mt (Matrix.energyNorm_eq_zero_iff hB).mp hr2_ne
  have he2_sq : A.energyNorm (A.fcgIterate P f u₀ m 2 - A⁻¹.toEuclideanLin f) ^ 2 =
      352319 / 652340 := by rw [hu2, hxstar, hvec3_sub, henorm3]; norm_num
  have he2_ne : A.energyNorm (A.fcgIterate P f u₀ m 2 - A⁻¹.toEuclideanLin f) ≠ 0 := fun h0 ↦ by
    rw [h0] at he2_sq; norm_num at he2_sq
  have he3_sq : A.energyNorm (A.fcgIterate P f u₀ m 3 - A⁻¹.toEuclideanLin f) ^ 2 =
      10287345234911 / 19073148884660 := by rw [hu3, hxstar, hvec3_sub, henorm3]; norm_num
  have hres_all_ne : ∀ j : ℕ, A.fcgResidual P f u₀ m j ≠ 0 := by
    have htail : ∀ k : ℕ,
        (A.fcgResidual P f u₀ m (k + 3)).ofLp 0 ≠ 0 ∧
          (A.fcgResidual P f u₀ m (k + 3)).ofLp 2 ≠ 0 := fun k ↦ by
      induction k with
      | zero =>
        rw [zero_add, fcgResidual_eq_sub, hu3, hAvec]
        exact ⟨by simp [f, vec3]; norm_num, by simp [f, vec3]; norm_num⟩
      | succ k ih =>
        obtain ⟨hx_ne, hz_ne⟩ := ih
        have hp_eq : A.fcgDir P f u₀ m (k + 3) = A.fcgResidual P f u₀ m (k + 3) := by
          rw [fcgDir_eq, show m (k + 3) = 0 from by simp [m], Nat.sub_zero, Finset.Ico_self,
            Finset.sum_empty, sub_zero]; rfl
        set r : EuclideanSpace ℝ (Fin 3) := A.fcgResidual P f u₀ m (k + 3)
        set x : ℝ := r.ofLp 0
        set y : ℝ := r.ofLp 1
        set z : ℝ := r.ofLp 2
        have hr_vec : r = vec3 x y z := by
          apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> rfl
        have hnum_eq : ⟪r, r⟫_ℝ = x ^ 2 + y ^ 2 + z ^ 2 := by rw [hr_vec, hinner3]; ring
        have hden_eq : ⟪r, A.toEuclideanLin r⟫_ℝ = x ^ 2 + 2 * y ^ 2 + 10 * z ^ 2 := by
          rw [hr_vec, hAvec, hinner3]; ring
        have hsucc : A.fcgResidual P f u₀ m (k + 4) =
            vec3 ((1 - (x ^ 2 + y ^ 2 + z ^ 2) / (x ^ 2 + 2 * y ^ 2 + 10 * z ^ 2)) * x)
              ((1 - 2 * ((x ^ 2 + y ^ 2 + z ^ 2) / (x ^ 2 + 2 * y ^ 2 + 10 * z ^ 2))) * y)
              ((1 - 10 * ((x ^ 2 + y ^ 2 + z ^ 2) / (x ^ 2 + 2 * y ^ 2 + 10 * z ^ 2))) * z) := by
          rw [show k + 4 = (k + 3) + 1 from rfl, fcgResidual_succ, hp_eq]
          change r - (⟪r, r⟫_ℝ / ⟪r, A.toEuclideanLin r⟫_ℝ) • A.toEuclideanLin r = _
          rw [hnum_eq, hden_eq, hr_vec, hAvec]
          exact fin3_vec_step x y z _
        have hnz := fin3_steepest_step_nonzero y hx_ne hz_ne
        rw [hsucc]; exact ⟨by simpa [vec3] using hnz.1, by simpa [vec3] using hnz.2⟩
    intro j
    rcases lt_or_ge j 3 with hj | hj
    · interval_cases j
      · intro h0; have hc := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 0) h0
        rw [hr0] at hc; norm_num [vec3] at hc
      · intro h0; have hc := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 0) h0
        rw [hr1] at hc; norm_num [vec3] at hc
      · exact hr2_ne
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
      intro h0; have hc := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 0) h0
      simp only [WithLp.ofLp_zero, Pi.zero_apply] at hc; exact (htail k).1 hc
  have he2_pos : 0 < A.energyNorm (A.fcgIterate P f u₀ m 2 - A⁻¹.toEuclideanLin f) :=
    lt_of_le_of_ne (A.energyNorm_nonneg _) he2_ne.symm
  have hlt : ((B⁻¹ * A).l2CondNumber * Matrix.notayGamma 0 - 1) /
        ((B⁻¹ * A).l2CondNumber * Matrix.notayGamma 0 + 1) <
      A.energyNorm (A⁻¹.toEuclideanLin f - A.fcgIterate P f u₀ m 3) /
        A.energyNorm (A⁻¹.toEuclideanLin f - A.fcgIterate P f u₀ m 2) := by
    rw [show (B⁻¹ * A).l2CondNumber = 10 from fin3_diag_l2CondNumber, Matrix.notayGamma_zero,
      mul_one, show ((10 : ℝ) - 1) / (10 + 1) = 9 / 11 by norm_num,
      energyNorm_sub_comm (A⁻¹.toEuclideanLin f), energyNorm_sub_comm (A⁻¹.toEuclideanLin f),
      lt_div_iff₀ he2_pos]
    have hsq_lt : ((9 / 11 : ℝ) *
        A.energyNorm (A.fcgIterate P f u₀ m 2 - A⁻¹.toEuclideanLin f)) ^ 2 <
        A.energyNorm (A.fcgIterate P f u₀ m 3 - A⁻¹.toEuclideanLin f) ^ 2 := by
      rw [mul_pow, he2_sq, he3_sq]; norm_num
    have h1 : (9 / 11 : ℝ) * A.energyNorm (A.fcgIterate P f u₀ m 2 - A⁻¹.toEuclideanLin f) =
        Real.sqrt (((9 / 11 : ℝ) *
          A.energyNorm (A.fcgIterate P f u₀ m 2 - A⁻¹.toEuclideanLin f)) ^ 2) :=
      (Real.sqrt_sq (mul_nonneg (by norm_num) (A.energyNorm_nonneg _))).symm
    have h2 : A.energyNorm (A.fcgIterate P f u₀ m 3 - A⁻¹.toEuclideanLin f) =
        Real.sqrt (A.energyNorm (A.fcgIterate P f u₀ m 3 - A⁻¹.toEuclideanLin f) ^ 2) :=
      (Real.sqrt_sq (A.energyNorm_nonneg _)).symm
    rw [h1, h2]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt
  exact ⟨hA, hB, hm0, hm_le, hr2_ne, hu2_ne, hBr2_ne, he2_ne, happrox_zero, hres_all_ne, hlt⟩

/-- Refutation of the pointwise literal reading `Theorem1LiteralClaim` of `thm:theorem_1`. -/
theorem theorem1_literal_false : ¬ Theorem1LiteralClaim := by
  intro hclaim
  obtain ⟨hA, hB, _, _, _, _, _, _, _, _, hlt⟩ := theorem1_counterexample_fin_three
  have hbound := (theorem1LiteralClaim_iff.mp hclaim) (diagonal ![1, 2, 10]) 1 hA hB id
    (WithLp.toLp 2 ![1, 1, 1]) 0 (fun k ↦ if k = 2 then 2 else 0) 2 0 le_rfl zero_lt_one
    (by simp)
  exact not_lt_of_ge hbound hlt

/-- Refutation of the universal-in-`j` literal reading `Theorem1LiteralUniversalClaim` of
`thm:theorem_1`, even with explicit nonzero residual and error hypotheses at the target step. -/
theorem theorem1_literal_universal_false : ¬ Theorem1LiteralUniversalClaim := by
  intro hclaim
  obtain ⟨hA, hB, _, _, hr2_ne, hu2_ne, _, _, _, _, hlt⟩ :=
    theorem1_counterexample_fin_three
  have hbound := (theorem1LiteralUniversalClaim_iff.mp hclaim) (diagonal ![1, 2, 10]) 1 hA hB id
    (WithLp.toLp 2 ![1, 1, 1]) 0 (fun k ↦ if k = 2 then 2 else 0) (fun _ ↦ 0)
    (fun _ ↦ ⟨le_rfl, zero_lt_one⟩) (fun _ ↦ by simp)
    2 hr2_ne hu2_ne
  exact not_lt_of_ge hbound hlt

end Counterexample

/-! ### 3. Minimal Repair via Notay's Nesting Condition -/

section Repaired

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

/-- **Minimal repair of `thm:theorem_1`**: adding Notay's window-nesting hypothesis
`m 0 = 0 ∧ ∀ k, m (k + 1) ≤ m k + 1` restores both the one-step $A$-energy contraction inequality
(`Matrix.fcg_energyNorm_sub_le_l2CondNumber`) and the energy-error ratio contraction bounds
(`Matrix.fcg_energyNorm_ratio_le_notay` and its $\kappa_2(B^{-1} A)$ consequence) whenever
`u_i ≠ A⁻¹ f`. -/
theorem theorem1_repaired_from_errata {A B : Matrix I I ℝ} (hA : A.PosDef) (hB : B.PosDef)
    (P : EuclideanSpace ℝ I → EuclideanSpace ℝ I) (f u₀ : EuclideanSpace ℝ I) {m : ℕ → ℕ}
    (hm : m 0 = 0 ∧ ∀ k, m (k + 1) ≤ m k + 1) {i : ℕ} {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (happrox : B.energyNorm (P (A.fcgResidual P f u₀ m i) -
        B⁻¹.toEuclideanLin (A.fcgResidual P f u₀ m i)) ≤
      ε * B.energyNorm (B⁻¹.toEuclideanLin (A.fcgResidual P f u₀ m i))) :
    let u := A⁻¹.toEuclideanLin f
    let K := (B⁻¹ * A).l2CondNumber * Matrix.notayGamma ε
    let Ksym := (Matrix.precondSymm A B).l2CondNumber * Matrix.notayGamma ε
    A.energyNorm (u - A.fcgIterate P f u₀ m (i + 1)) ≤
        ((K - 1) / (K + 1)) * A.energyNorm (u - A.fcgIterate P f u₀ m i) ∧
      (A.fcgIterate P f u₀ m i ≠ u →
        A.energyNorm (u - A.fcgIterate P f u₀ m (i + 1)) /
            A.energyNorm (u - A.fcgIterate P f u₀ m i) ≤ (Ksym - 1) / (Ksym + 1) ∧
          A.energyNorm (u - A.fcgIterate P f u₀ m (i + 1)) /
            A.energyNorm (u - A.fcgIterate P f u₀ m i) ≤ (K - 1) / (K + 1)) := by
  have happrox' : B.energyNorm (A.fcgPrecondDir P f u₀ m i -
      B⁻¹.toEuclideanLin (A.fcgResidual P f u₀ m i)) ≤
      ε * B.energyNorm (B⁻¹.toEuclideanLin (A.fcgResidual P f u₀ m i)) := by
    simpa only [Matrix.fcgPrecondDir_def] using happrox
  have hstep : A.energyNorm (A⁻¹.toEuclideanLin f - A.fcgIterate P f u₀ m (i + 1)) ≤
      (((B⁻¹ * A).l2CondNumber * Matrix.notayGamma ε - 1) /
        ((B⁻¹ * A).l2CondNumber * Matrix.notayGamma ε + 1)) *
        A.energyNorm (A⁻¹.toEuclideanLin f - A.fcgIterate P f u₀ m i) := by
    rw [energyNorm_sub_comm, energyNorm_sub_comm (A⁻¹.toEuclideanLin f)]
    exact A.fcg_energyNorm_sub_le_l2CondNumber hA hB P f u₀ hm.1 hm.2 hε0 hε1 happrox'
  refine ⟨hstep, fun hne ↦ ⟨?_, ?_⟩⟩
  · rw [energyNorm_sub_comm, energyNorm_sub_comm (A⁻¹.toEuclideanLin f)]
    exact A.fcg_energyNorm_ratio_le_notay hA hB P f u₀ hm.1 hm.2 hε0 hε1 hne happrox'
  · have hei_pos : 0 < A.energyNorm (A⁻¹.toEuclideanLin f - A.fcgIterate P f u₀ m i) :=
      lt_of_le_of_ne (A.energyNorm_nonneg _)
        (Ne.symm (mt (Matrix.energyNorm_eq_zero_iff hA).mp (sub_ne_zero.mpr hne.symm)))
    exact (div_le_iff₀ hei_pos).mpr hstep

/-- Ratio-hypothesis form of `theorem1_repaired_from_errata` matching `eq:theorem` directly when
`u_i ≠ A⁻¹ f`. -/
theorem theorem1_repaired_ratio_from_errata {A B : Matrix I I ℝ} (hA : A.PosDef) (hB : B.PosDef)
    (P : EuclideanSpace ℝ I → EuclideanSpace ℝ I) (f u₀ : EuclideanSpace ℝ I) {m : ℕ → ℕ}
    (hm : m 0 = 0 ∧ ∀ k, m (k + 1) ≤ m k + 1) {i : ℕ} {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hne : A.fcgIterate P f u₀ m i ≠ A⁻¹.toEuclideanLin f)
    (happrox_div : B.energyNorm (P (A.fcgResidual P f u₀ m i) -
        B⁻¹.toEuclideanLin (A.fcgResidual P f u₀ m i)) /
      B.energyNorm (B⁻¹.toEuclideanLin (A.fcgResidual P f u₀ m i)) ≤ ε) :
    let u := A⁻¹.toEuclideanLin f
    let K := (B⁻¹ * A).l2CondNumber * Matrix.notayGamma ε
    A.energyNorm (u - A.fcgIterate P f u₀ m (i + 1)) /
      A.energyNorm (u - A.fcgIterate P f u₀ m i) ≤ (K - 1) / (K + 1) := by
  have hr_ne : A.fcgResidual P f u₀ m i ≠ 0 := by
    intro hr0
    have hAe : A.toEuclideanLin (A⁻¹.toEuclideanLin f - A.fcgIterate P f u₀ m i) = 0 := by
      rwa [← A.fcgResidual_eq_mulVec_sub hA P f u₀ m i]
    have hdet : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA.isUnit
    have hdiff : A⁻¹.toEuclideanLin f - A.fcgIterate P f u₀ m i = 0 := by
      have h := congr_arg A⁻¹.toEuclideanLin hAe
      rw [map_zero, ← toEuclideanLin_mul_apply, nonsing_inv_mul A hdet, toLpLin_one] at h
      simpa using h
    exact hne (sub_eq_zero.mp hdiff).symm
  have hB_det : IsUnit B.det := B.isUnit_iff_isUnit_det.mp hB.isUnit
  have hBr_ne : B⁻¹.toEuclideanLin (A.fcgResidual P f u₀ m i) ≠ 0 := by
    intro h0
    have h := congr_arg B.toEuclideanLin h0
    rw [map_zero, ← toEuclideanLin_mul_apply, mul_nonsing_inv B hB_det, toLpLin_one] at h
    exact hr_ne (by simpa using h)
  have hBr_pos : 0 < B.energyNorm (B⁻¹.toEuclideanLin (A.fcgResidual P f u₀ m i)) :=
    lt_of_le_of_ne (B.energyNorm_nonneg _)
      (Ne.symm (mt (Matrix.energyNorm_eq_zero_iff hB).mp hBr_ne))
  have happrox : B.energyNorm (P (A.fcgResidual P f u₀ m i) -
      B⁻¹.toEuclideanLin (A.fcgResidual P f u₀ m i)) ≤
      ε * B.energyNorm (B⁻¹.toEuclideanLin (A.fcgResidual P f u₀ m i)) :=
    (div_le_iff₀ hBr_pos).mp happrox_div
  exact ((theorem1_repaired_from_errata hA hB P f u₀ hm hε0 hε1 happrox).2 hne).2

end Repaired

end Papers.arxiv_2402_05598
