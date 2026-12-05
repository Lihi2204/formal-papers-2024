module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Wembe, Christian Offen, Sofya
   Maslovskaya, Sina Ober-Blöbaum, Pranav Singh, "Commutator-free Cayley methods",
   arXiv:2408.13043, https://arxiv.org/abs/2408.13043, DOI:
   https://doi.org/10.1016/j.cam.2025.117184. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_2408_13043.CayleyMagnus

/-!
# Shifted Legendre Expansions and Quadrature (`arXiv:2408.13043`, Section 2.3 & Appendix B)

Formalizes Section 2.3 and Appendix B of B. Wembe, C. Offen, S. Maslovskaya, S. Ober-Blöbaum,
and P. Singh, *"Commutator-free Cayley methods"* (`arXiv:2408.13043`):

- Shifted Legendre polynomials $P_0, \dots, P_4$ (`main_arxiv.tex:402–410`), reflection symmetry,
  orthogonality to lower-degree monomials on $[0, 1]$, and exact double/triple/product integrals.
- **Proposition 2.1** (`prop:1`, `main_arxiv.tex:453–472`): closed-form evaluations of
  $\Omega_1^{[2]}, \Omega_2^{[2]}, \Omega_3^{[2]}$, counterexample to the extra
  $-\frac{1}{120} A_2^3$ term printed at `main_arxiv.tex:461`, and $O(\delta t^4)$ approximation.
- **Remark 3** (`rmk:2`, `main_arxiv.tex:474–477`): asymptotic order
  $A_k(\delta t) = O(\delta t^k)$.
- **2-point Gauss–Legendre quadrature** (Eq. (14), `main_arxiv.tex:482–490`), sharpness
  counterexample showing the $A_2$ quadrature error is $O(\delta t^4)$ rather than $O(\delta t^5)$,
  and **Proposition 2.2** (`prop:2`, `main_arxiv.tex:494–519`), both locally and globally.
- **Remark 4 & Appendix B** (Eq. (B.1), `main_arxiv.tex:521–524, 995–1005`): symmetry,
  degree-3 exactness, and $O(\delta t^5)$ error of the 3-point quadrature rule `altQuadratureRule`.
-/

public section

namespace Papers.arxiv_2408_13043

open Matrix Polynomial MeasureTheory Asymptotics Filter
open scoped Matrix ComplexOrder Matrix.Norms.Operator Topology

private noncomputable local instance instTopologicalSpaceMatrixNormedLeg {m n : Type*} [Fintype m]
    [Fintype n] : TopologicalSpace (Matrix m n ℂ) :=
  Matrix.linftyOpNormedAddCommGroup.toUniformSpace.toTopologicalSpace

private noncomputable local instance instUniformSpaceMatrixNormedLeg {m n : Type*} [Fintype m]
    [Fintype n] : UniformSpace (Matrix m n ℂ) :=
  Matrix.linftyOpNormedAddCommGroup.toUniformSpace

private noncomputable local instance instENormedAddMonoidMatrixLeg {m n : Type*} [Fintype m]
    [Fintype n] : ENormedAddMonoid (Matrix m n ℂ) :=
  @NormedAddGroup.toENormedAddMonoid (Matrix m n ℂ)
    Matrix.linftyOpNormedAddCommGroup.toNormedAddGroup

/-! ### Private Polynomial Integral and Asymptotic Helpers -/

private lemma hasDerivAt_poly5 (c₀ c₁ c₂ c₃ c₄ c₅ x : ℝ) :
    HasDerivAt (fun t : ℝ => c₀ * t + c₁ / 2 * t ^ 2 + c₂ / 3 * t ^ 3 + c₃ / 4 * t ^ 4 +
      c₄ / 5 * t ^ 5 + c₅ / 6 * t ^ 6)
      (c₀ + c₁ * x + c₂ * x ^ 2 + c₃ * x ^ 3 + c₄ * x ^ 4 + c₅ * x ^ 5) x := by
  have h1 : HasDerivAt (fun t : ℝ => c₀ * t) (c₀ * 1) x := by
    simpa using (hasDerivAt_id x).const_mul c₀
  convert (((((h1.add ((hasDerivAt_pow 2 x).const_mul (c₁ / 2))).add ((hasDerivAt_pow 3 x).const_mul
    (c₂ / 3))).add ((hasDerivAt_pow 4 x).const_mul (c₃ / 4))).add ((hasDerivAt_pow 5 x).const_mul
    (c₄ / 5))).add ((hasDerivAt_pow 6 x).const_mul (c₅ / 6))) using 1
  push_cast; ring

private lemma integral_poly5 (c₀ c₁ c₂ c₃ c₄ c₅ a b : ℝ) :
    (∫ x in a..b, (c₀ + c₁ * x + c₂ * x ^ 2 + c₃ * x ^ 3 + c₄ * x ^ 4 + c₅ * x ^ 5)) =
      (c₀ * b + c₁ / 2 * b ^ 2 + c₂ / 3 * b ^ 3 + c₃ / 4 * b ^ 4 + c₄ / 5 * b ^ 5 +
        c₅ / 6 * b ^ 6) -
      (c₀ * a + c₁ / 2 * a ^ 2 + c₂ / 3 * a ^ 3 + c₃ / 4 * a ^ 4 + c₄ / 5 * a ^ 5 +
        c₅ / 6 * a ^ 6) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_poly5 c₀ c₁ c₂ c₃ c₄ c₅ x)
    ((by fun_prop : Continuous fun x : ℝ =>
      c₀ + c₁ * x + c₂ * x ^ 2 + c₃ * x ^ 3 + c₄ * x ^ 4 + c₅ * x ^ 5).intervalIntegrable a b)

private lemma integral_zero_one_poly5 (c₀ c₁ c₂ c₃ c₄ c₅ : ℝ) {f : ℝ → ℝ}
    (hf : ∀ x, f x = c₀ + c₁ * x + c₂ * x ^ 2 + c₃ * x ^ 3 + c₄ * x ^ 4 + c₅ * x ^ 5) :
    (∫ x in (0 : ℝ)..1, f x) = c₀ + c₁ / 2 + c₂ / 3 + c₃ / 4 + c₄ / 5 + c₅ / 6 := by
  rw [funext hf, integral_poly5]; ring

private lemma uIcc_zero_abs_le {t ξ : ℝ} (hξ : ξ ∈ Set.uIcc 0 t) : |ξ| ≤ |t| := by
  rcases Set.mem_uIcc.mp hξ with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [abs_of_nonneg h1, abs_of_nonneg (h1.trans h2)]; exact h2
  · rw [abs_of_nonpos h2, abs_of_nonpos (h1.trans h2)]; linarith

private lemma isBigO_congr_left {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {f₁ f₂ : ℝ → E} {g : ℝ → F} (h : f₁ =O[nhds 0] g) (heq : ∀ t, f₂ t = f₁ t) :
    f₂ =O[nhds 0] g := by
  rwa [show f₂ = f₁ from funext heq]

private lemma isBigO_pow_of_norm_le_near_zero {E : Type*} [NormedAddCommGroup E] {F : ℝ → E} {m : ℕ}
    (C : ℝ) {r : ℝ} (hr : 0 < r) (hF : ∀ t : ℝ, |t| ≤ r → ‖F t‖ ≤ C * |t| ^ m) :
    F =O[nhds 0] fun t : ℝ => t ^ m := by
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) hr] with t ht
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at ht
  simpa [Real.norm_eq_abs] using hF t ht

private lemma exists_norm_le_near_zero_of_isBigO_pow {E : Type*} [NormedAddCommGroup E] {F : ℝ → E}
    {m : ℕ} (hF : F =O[nhds 0] fun t : ℝ => t ^ m) :
    ∃ C > 0, ∃ r > 0, r ≤ 1 ∧ ∀ t : ℝ, |t| ≤ r → ‖F t‖ ≤ C * |t| ^ m := by
  rcases hF.bound with ⟨c, hc⟩
  rcases Metric.eventually_nhds_iff.mp hc with ⟨ε, hε, hball⟩
  refine ⟨max c 1, by positivity, min (ε / 2) 1, by positivity, min_le_right _ _, fun t ht => ?_⟩
  have h1 := hball (by
    rw [Real.dist_eq, sub_zero]
    exact lt_of_le_of_lt (ht.trans (min_le_left _ _)) (half_lt_self hε))
  simp only [norm_pow, Real.norm_eq_abs] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left c 1) (by positivity))

private lemma isBigO_pow_le {E : Type*} [NormedAddCommGroup E] {F : ℝ → E} {m k : ℕ} (hmk : m ≤ k)
    (hF : F =O[nhds 0] fun t : ℝ => t ^ k) : F =O[nhds 0] fun t : ℝ => t ^ m := by
  rcases exists_norm_le_near_zero_of_isBigO_pow hF with ⟨C, _, r, hr, hr1, hbound⟩
  refine isBigO_pow_of_norm_le_near_zero C hr fun t ht => (hbound t ht).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (abs_nonneg t) (ht.trans hr1) hmk)
      (by positivity))

private lemma isBigO_continuousAt_zero {E : Type*} [NormedAddCommGroup E] {F : ℝ → E}
    (hF : ContinuousAt F 0) : F =O[nhds 0] fun t : ℝ => t ^ 0 := by
  rcases Metric.eventually_nhds_iff.mp (hF.norm (Iio_mem_nhds (lt_add_one ‖F 0‖))) with
    ⟨ε, hε, hball⟩
  refine isBigO_pow_of_norm_le_near_zero (‖F 0‖ + 1) (half_pos hε) fun t ht => ?_
  simpa using le_of_lt (hball (by
    rw [Real.dist_eq, sub_zero]
    exact lt_of_le_of_lt ht (half_lt_self hε)))

private lemma isBigO_intervalIntegral_pow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → E} {m : ℕ} (hF : F =O[nhds 0] fun t : ℝ => t ^ m) :
    (fun t : ℝ => ∫ ξ in (0 : ℝ)..t, F ξ) =O[nhds 0] fun t : ℝ => t ^ (m + 1) := by
  rcases exists_norm_le_near_zero_of_isBigO_pow hF with ⟨C, hC, r, hr, _, hbound⟩
  refine isBigO_pow_of_norm_le_near_zero C hr fun t ht => ?_
  have hconst : ∀ ξ ∈ Set.uIoc 0 t, ‖F ξ‖ ≤ C * |t| ^ m := fun ξ hξ => by
    have hsub := uIcc_zero_abs_le (Set.uIoc_subset_uIcc hξ)
    exact (hbound ξ (hsub.trans ht)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (abs_nonneg ξ) hsub m) hC.le)
  simpa [sub_zero, pow_succ, mul_assoc] using
    intervalIntegral.norm_integral_le_of_norm_le_const hconst

private lemma isBigO_matrix_mul_pow {n : Type*} [Fintype n] {F G : ℝ → Matrix n n ℂ} {j k : ℕ}
    (hF : F =O[nhds 0] fun t : ℝ => t ^ j) (hG : G =O[nhds 0] fun t : ℝ => t ^ k) :
    (fun t : ℝ => F t * G t) =O[nhds 0] fun t : ℝ => t ^ (j + k) := by
  rcases exists_norm_le_near_zero_of_isBigO_pow hF with ⟨C₁, _, r₁, hr₁, _, hb₁⟩
  rcases exists_norm_le_near_zero_of_isBigO_pow hG with ⟨C₂, _, r₂, hr₂, _, hb₂⟩
  refine isBigO_pow_of_norm_le_near_zero (C₁ * C₂) (lt_min hr₁ hr₂) fun t ht => ?_
  calc ‖F t * G t‖ ≤ ‖F t‖ * ‖G t‖ := norm_mul_le (F t) (G t)
    _ ≤ (C₁ * |t| ^ j) * (C₂ * |t| ^ k) := mul_le_mul (hb₁ t (ht.trans (min_le_left _ _)))
        (hb₂ t (ht.trans (min_le_right _ _))) (norm_nonneg _) (by positivity)
    _ = (C₁ * C₂) * |t| ^ (j + k) := by rw [pow_add]; ring

private lemma isBigO_matrixCommutator_pow {n : Type*} [Fintype n] {F G : ℝ → Matrix n n ℂ}
    {j k : ℕ} (hF : F =O[nhds 0] fun t : ℝ => t ^ j) (hG : G =O[nhds 0] fun t : ℝ => t ^ k) :
    (fun t : ℝ => matrixCommutator (F t) (G t)) =O[nhds 0] fun t : ℝ => t ^ (j + k) := by
  have h1 := isBigO_matrix_mul_pow hF hG
  have h2 := isBigO_matrix_mul_pow hG hF
  rw [add_comm k j] at h2
  simpa [← funext fun t => matrixCommutator_apply (F t) (G t)] using h1.sub h2

private lemma isBigO_finset_sum {ι E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {s : Finset ι} {f : ι → ℝ → E} {g : ℝ → F} (hf : ∀ i ∈ s, f i =O[nhds 0] g) :
    (fun t : ℝ => ∑ i ∈ s, f i t) =O[nhds 0] g := by
  have h := Asymptotics.IsBigO.sum hf
  rwa [show (∑ i ∈ s, f i) = (fun t : ℝ => ∑ i ∈ s, f i t) by ext t; simp] at h

private lemma continuous_comm {n : Type*} [Fintype n] {F G : ℝ → Matrix n n ℂ}
    (hF : Continuous F) (hG : Continuous G) :
    Continuous (fun s => matrixCommutator (F s) (G s)) := by
  simp_rw [matrixCommutator_apply]
  exact (hF.mul hG).sub (hG.mul hF)

/-! ### Section 2.3: Shifted Legendre Polynomials and Fundamental Integrals -/

/-- Explicit formula $P_0(X) = 1$ (Eq. (11), `main_arxiv.tex:402`). -/
theorem shiftedLegendrePoly_zero : shiftedLegendrePoly 0 = 1 := by
  rw [shiftedLegendrePoly_def, Polynomial.shiftedLegendre]; simp

/-- Explicit formula $P_1(X) = 2X - 1$ (Eq. (11), `main_arxiv.tex:402`). -/
theorem shiftedLegendrePoly_one : shiftedLegendrePoly 1 = 2 * X - 1 := by
  rw [shiftedLegendrePoly_def, Polynomial.shiftedLegendre]; simp [Finset.sum_range_succ]; ring

/-- Explicit formula $P_2(X) = 6X^2 - 6X + 1$ (`main_arxiv.tex:409`). -/
theorem shiftedLegendrePoly_two : shiftedLegendrePoly 2 = 6 * X ^ 2 - 6 * X + 1 := by
  rw [shiftedLegendrePoly_def, Polynomial.shiftedLegendre]
  simp [Finset.sum_range_succ, Nat.choose]; ring

/-- Explicit formula $P_3(X) = 20X^3 - 30X^2 + 12X - 1$ (`main_arxiv.tex:409`). -/
theorem shiftedLegendrePoly_three :
    shiftedLegendrePoly 3 = 20 * X ^ 3 - 30 * X ^ 2 + 12 * X - 1 := by
  rw [shiftedLegendrePoly_def, Polynomial.shiftedLegendre]
  simp [Finset.sum_range_succ, Nat.choose]; ring

/-- Explicit formula $P_4(X) = 70X^4 - 140X^3 + 90X^2 - 20X + 1$ (`main_arxiv.tex:409`). -/
theorem shiftedLegendrePoly_four :
    shiftedLegendrePoly 4 = 70 * X ^ 4 - 140 * X ^ 3 + 90 * X ^ 2 - 20 * X + 1 := by
  rw [shiftedLegendrePoly_def, Polynomial.shiftedLegendre]
  simp [Finset.sum_range_succ, Nat.choose]; ring

theorem eval_shiftedLegendrePoly_zero (x : ℝ) : (shiftedLegendrePoly 0).eval x = 1 := by
  simp [shiftedLegendrePoly_zero]

theorem eval_shiftedLegendrePoly_one (x : ℝ) : (shiftedLegendrePoly 1).eval x = 2 * x - 1 := by
  simp [shiftedLegendrePoly_one]

theorem eval_shiftedLegendrePoly_two (x : ℝ) :
    (shiftedLegendrePoly 2).eval x = 6 * x ^ 2 - 6 * x + 1 := by
  simp [shiftedLegendrePoly_two]

theorem eval_shiftedLegendrePoly_three (x : ℝ) :
    (shiftedLegendrePoly 3).eval x = 20 * x ^ 3 - 30 * x ^ 2 + 12 * x - 1 := by
  simp [shiftedLegendrePoly_three]

theorem eval_shiftedLegendrePoly_four (x : ℝ) :
    (shiftedLegendrePoly 4).eval x = 70 * x ^ 4 - 140 * x ^ 3 + 90 * x ^ 2 - 20 * x + 1 := by
  simp [shiftedLegendrePoly_four]

/-- Counterexample showing that the printed recurrence at `main_arxiv.tex:402`
($\frac{2n+1}{n+1} P_n(x) - \frac{n}{n+1} P_{n-1}(x)$, omitting the factor $2x - 1$) fails at
$n = 1, x = 0$, whereas the standard three-term recurrence
$(n + 1) P_{n+1}(x) = (2n + 1)(2x - 1) P_n(x) - n P_{n-1}(x)$ holds for $n = 1, 2, 3$. -/
theorem shiftedLegendre_printed_recurrence_counterexample :
    (shiftedLegendrePoly 2).eval 0 ≠
      (3 / 2 : ℝ) * (shiftedLegendrePoly 1).eval 0 - (1 / 2 : ℝ) * (shiftedLegendrePoly 0).eval 0 ∧
    (2 : ℝ[X]) * shiftedLegendrePoly 2 =
      3 * (2 * X - 1) * shiftedLegendrePoly 1 - 1 * shiftedLegendrePoly 0 ∧
    (3 : ℝ[X]) * shiftedLegendrePoly 3 =
      5 * (2 * X - 1) * shiftedLegendrePoly 2 - 2 * shiftedLegendrePoly 1 ∧
    (4 : ℝ[X]) * shiftedLegendrePoly 4 =
      7 * (2 * X - 1) * shiftedLegendrePoly 3 - 3 * shiftedLegendrePoly 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [eval_shiftedLegendrePoly_two, eval_shiftedLegendrePoly_one, eval_shiftedLegendrePoly_zero]
    norm_num
  · rw [shiftedLegendrePoly_two, shiftedLegendrePoly_one, shiftedLegendrePoly_zero]; ring
  · rw [shiftedLegendrePoly_three, shiftedLegendrePoly_two, shiftedLegendrePoly_one]; ring
  · rw [shiftedLegendrePoly_four, shiftedLegendrePoly_three, shiftedLegendrePoly_two]; ring

/-- Symmetry $P_k(1 - x) = (-1)^k P_k(x)$ (`main_arxiv.tex:405, 430`). -/
theorem shiftedLegendrePoly_eval_one_sub (k : ℕ) (x : ℝ) :
    (shiftedLegendrePoly k).eval (1 - x) = (-1 : ℝ) ^ k * (shiftedLegendrePoly k).eval x := by
  have hsymm := Polynomial.shiftedLegendre_eval_symm k (1 - x)
  rw [sub_sub_cancel] at hsymm
  have haeval : ∀ y : ℝ, ((Polynomial.shiftedLegendre k).map (Int.castRingHom ℝ)).eval y =
      aeval y (Polynomial.shiftedLegendre k) := fun y => by simp [aeval_def, eval_map]
  rw [shiftedLegendrePoly_def]
  simp only [eval_mul, eval_pow, eval_neg, eval_one, haeval]
  rw [hsymm, mul_left_comm]

private lemma continuous_eval_poly (q : ℝ[X]) : Continuous (fun x : ℝ => q.eval x) :=
  continuous_iff_continuousAt.mpr fun x => (q.hasDerivAt x).continuousAt

private noncomputable def rodriguesDerivReal (k j : ℕ) : ℝ[X] :=
  derivative^[j] (X ^ k * (1 - (X : ℝ[X])) ^ k)

private lemma map_iterate_derivative_int (n : ℕ) (P : ℤ[X]) :
    (derivative^[n] P).map (Int.castRingHom ℝ) = derivative^[n] (P.map (Int.castRingHom ℝ)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← Polynomial.derivative_map, ih]

private lemma rodriguesDerivReal_eval_zero_and_one {k j : ℕ} (hjk : j < k) :
    (rodriguesDerivReal k j).eval 0 = 0 ∧ (rodriguesDerivReal k j).eval 1 = 0 := by
  have h0 : (rodriguesDerivReal k j).eval 0 = 0 := by
    rw [rodriguesDerivReal, ← coeff_zero_eq_eval_zero, coeff_iterate_derivative, zero_add,
      coeff_X_pow_mul']
    simp [not_le.mpr hjk]
  have hcomp : (-1 : ℝ[X]) ^ j * (rodriguesDerivReal k j).comp (1 - X) = rodriguesDerivReal k j :=
    by dsimp [rodriguesDerivReal]; rw [← iterate_derivative_comp_one_sub_X]; simp [mul_comm]
  have h1_mul : (-1 : ℝ) ^ j * (rodriguesDerivReal k j).eval 1 = 0 := by
    simpa [eval_mul, eval_pow, eval_comp] using (congr_arg (eval 0) hcomp).trans h0
  exact ⟨h0, (mul_eq_zero.mp h1_mul).resolve_left (pow_ne_zero j (by norm_num))⟩

private lemma integral_poly_mul_rodriguesDerivReal_eq_zero (k : ℕ) :
    ∀ j ≤ k, ∀ p : ℝ[X], derivative^[j] p = 0 →
      (∫ x in (0 : ℝ)..1, p.eval x * (rodriguesDerivReal k j).eval x) = 0 := fun j => by
  induction j with
  | zero => intro _ p hp; rw [Function.iterate_zero_apply] at hp; simp [hp]
  | succ j ih =>
    intro hjk p hp
    rw [Function.iterate_succ_apply] at hp
    have h01 := rodriguesDerivReal_eval_zero_and_one (Nat.lt_of_succ_le hjk)
    have hdQ : derivative (rodriguesDerivReal k j) = rodriguesDerivReal k (j + 1) :=
      (Function.iterate_succ_apply' derivative j _).symm
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ => (p *
      rodriguesDerivReal k j).eval x) (f' := fun x : ℝ => (derivative p * rodriguesDerivReal k j + p
      * rodriguesDerivReal k (j + 1)).eval x) (a := 0) (b := 1) (fun x _ => by
        have h := (p * rodriguesDerivReal k j).hasDerivAt x; rwa [derivative_mul, hdQ] at h)
      ((continuous_eval_poly _).intervalIntegrable 0 1)
    simp only [eval_mul, eval_add, h01.1, h01.2, mul_zero, sub_self] at hftc
    have hI : ∀ q r : ℝ[X], IntervalIntegrable (fun x : ℝ => q.eval x * r.eval x) volume 0 1 :=
      fun q r => ((continuous_eval_poly q).mul (continuous_eval_poly r)).intervalIntegrable 0 1
    rwa [intervalIntegral.integral_add (hI _ _) (hI _ _), ih (by omega) (derivative p) hp,
      zero_add] at hftc

/-- Orthogonality of `shiftedLegendrePoly k` on $[0, 1]$ to $x^m$ ($m < k$) (`main_arxiv.tex:405,
421, 474–477`). -/
theorem integral_pow_mul_shiftedLegendrePoly_eq_zero {m k : ℕ} (hmk : m < k) :
    (∫ x in (0 : ℝ)..1, x ^ m * (shiftedLegendrePoly k).eval x) = 0 := by
  have hrod := congr_arg (Polynomial.map (Int.castRingHom ℝ))
    (Polynomial.factorial_mul_shiftedLegendre_eq k)
  rw [Polynomial.map_mul, Polynomial.map_natCast, map_iterate_derivative_int] at hrod
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_one,
    Polynomial.map_X] at hrod
  have hpoint : ∀ x : ℝ, (k.factorial : ℝ) * (x ^ m * (shiftedLegendrePoly k).eval x) = (-1 : ℝ) ^ k
      * (((X : ℝ[X]) ^ m).eval x * (rodriguesDerivReal k k).eval x) := fun x => by
    have hev := congr_arg (eval x) hrod
    simp only [eval_mul, eval_natCast] at hev
    rw [shiftedLegendrePoly_def, eval_mul, eval_pow, eval_neg, eval_one, eval_pow, eval_X]
    dsimp [rodriguesDerivReal]
    linear_combination ((-1 : ℝ) ^ k * x ^ m) * hev
  have hmul : (k.factorial : ℝ) * (∫ x in (0 : ℝ)..1, x ^ m * (shiftedLegendrePoly k).eval x) =
      (-1 : ℝ) ^ k * ∫ x in (0 : ℝ)..1,
        ((X : ℝ[X]) ^ m).eval x * (rodriguesDerivReal k k).eval x := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ => hpoint x
  rw [integral_poly_mul_rodriguesDerivReal_eq_zero k k (le_refl k) ((X : ℝ[X]) ^ m)
    (iterate_derivative_eq_zero (by rw [natDegree_X_pow]; exact hmk)), mul_zero] at hmul
  exact (mul_eq_zero.mp hmul).resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))

private lemma integral_zero_to_poly2 (c₀ c₁ c₂ x₁ : ℝ) {f : ℝ → ℝ}
    (hf : ∀ x, f x = c₀ + c₁ * x + c₂ * x ^ 2) :
    (∫ x₂ in (0 : ℝ)..x₁, f x₂) = c₀ * x₁ + c₁ / 2 * x₁ ^ 2 + c₂ / 3 * x₁ ^ 3 := by
  rw [show f = fun x₂ : ℝ => c₀ + c₁ * x₂ + c₂ * x₂ ^ 2 + 0 * x₂ ^ 3 + 0 * x₂ ^ 4 + 0 * x₂ ^ 5 from
    funext fun x => by rw [hf x]; ring, integral_poly5]
  ring

private alias eP0 := eval_shiftedLegendrePoly_zero
private alias eP1 := eval_shiftedLegendrePoly_one
private alias eP2 := eval_shiftedLegendrePoly_two

theorem integral_zero_to_shiftedLegendrePoly_zero (x₁ : ℝ) :
    (∫ x₂ in (0 : ℝ)..x₁, (shiftedLegendrePoly 0).eval x₂) = x₁ := by
  rw [integral_zero_to_poly2 1 0 0 x₁ (fun _ => by rw [eP0]; ring)]; ring

theorem integral_zero_to_shiftedLegendrePoly_one (x₁ : ℝ) :
    (∫ x₂ in (0 : ℝ)..x₁, (shiftedLegendrePoly 1).eval x₂) = x₁ ^ 2 - x₁ := by
  rw [integral_zero_to_poly2 (-1) 2 0 x₁ (fun _ => by rw [eP1]; ring)]; ring

theorem integral_zero_to_shiftedLegendrePoly_two (x₁ : ℝ) :
    (∫ x₂ in (0 : ℝ)..x₁, (shiftedLegendrePoly 2).eval x₂) = 2 * x₁ ^ 3 - 3 * x₁ ^ 2 + x₁ := by
  rw [integral_zero_to_poly2 1 (-6) 6 x₁ (fun _ => by rw [eP2]; ring)]; ring

/-- Fundamental integral $\int_0^1 P_0(x)\,dx = 1$ (`main_arxiv.tex:430`). -/
@[simp] theorem integral_shiftedLegendrePoly_zero :
    (∫ x in (0 : ℝ)..1, (shiftedLegendrePoly 0).eval x) = 1 := by
  rw [integral_zero_to_shiftedLegendrePoly_zero]

/-- Fundamental integral $\int_0^1 P_1(x)\,dx = 0$ (`main_arxiv.tex:430`). -/
@[simp] theorem integral_shiftedLegendrePoly_one :
    (∫ x in (0 : ℝ)..1, (shiftedLegendrePoly 1).eval x) = 0 := by
  rw [integral_zero_to_shiftedLegendrePoly_one]; ring

/-- Fundamental integral $\int_0^1 P_2(x)\,dx = 0$ (`main_arxiv.tex:430`). -/
@[simp] theorem integral_shiftedLegendrePoly_two :
    (∫ x in (0 : ℝ)..1, (shiftedLegendrePoly 2).eval x) = 0 := by
  rw [integral_zero_to_shiftedLegendrePoly_two]; ring

private alias iP0 := integral_zero_to_shiftedLegendrePoly_zero
private alias iP1 := integral_zero_to_shiftedLegendrePoly_one
private alias iP2 := integral_zero_to_shiftedLegendrePoly_two

private lemma iiP01 (x₁ : ℝ) :
    (∫ x₂ in (0 : ℝ)..x₁, (∫ x₃ in (0 : ℝ)..x₂, (shiftedLegendrePoly 0).eval x₃) *
      (shiftedLegendrePoly 1).eval x₂) = 2 / 3 * x₁ ^ 3 - 1 / 2 * x₁ ^ 2 := by
  rw [integral_zero_to_poly2 0 (-1) 2 x₁ (fun _ => by rw [iP0, eP1]; ring)]; ring

private lemma iiP10 (x₁ : ℝ) :
    (∫ x₂ in (0 : ℝ)..x₁, (∫ x₃ in (0 : ℝ)..x₂, (shiftedLegendrePoly 1).eval x₃) *
      (shiftedLegendrePoly 0).eval x₂) = 1 / 3 * x₁ ^ 3 - 1 / 2 * x₁ ^ 2 := by
  rw [integral_zero_to_poly2 0 (-1) 1 x₁ (fun _ => by rw [iP1, eP0]; ring)]; ring

/-! ### Double and Triple Iterated Integrals on $[0, 1]$ (`main_arxiv.tex:435–448`) -/

private lemma int01_eval {f : ℝ → ℝ} (c₀ c₁ c₂ c₃ c₄ c₅ v : ℝ)
    (hf : ∀ x, f x = c₀ + c₁ * x + c₂ * x ^ 2 + c₃ * x ^ 3 + c₄ * x ^ 4 + c₅ * x ^ 5)
    (hv : c₀ + c₁ / 2 + c₂ / 3 + c₃ / 4 + c₄ / 5 + c₅ / 6 = v) :
    (∫ x in (0 : ℝ)..1, f x) = v := by
  rw [integral_zero_one_poly5 c₀ c₁ c₂ c₃ c₄ c₅ hf, hv]

theorem double_integral_shiftedLegendrePoly_zero_one :
    (∫ x₁ in (0 : ℝ)..1, (∫ x₂ in (0 : ℝ)..x₁, (shiftedLegendrePoly 0).eval x₂) *
      (shiftedLegendrePoly 1).eval x₁) = 1 / 6 := by
  rw [iiP01]; ring

theorem double_integral_shiftedLegendrePoly_one_zero :
    (∫ x₁ in (0 : ℝ)..1, (∫ x₂ in (0 : ℝ)..x₁, (shiftedLegendrePoly 1).eval x₂) *
      (shiftedLegendrePoly 0).eval x₁) = -1 / 6 := by
  rw [iiP10]; ring

theorem double_integral_shiftedLegendrePoly_zero_two :
    (∫ x₁ in (0 : ℝ)..1, (∫ x₂ in (0 : ℝ)..x₁, (shiftedLegendrePoly 0).eval x₂) *
      (shiftedLegendrePoly 2).eval x₁) = 0 :=
  int01_eval 0 1 (-6) 6 0 0 _ (fun _ => by rw [iP0, eP2]; ring) (by ring)

theorem double_integral_shiftedLegendrePoly_two_zero :
    (∫ x₁ in (0 : ℝ)..1, (∫ x₂ in (0 : ℝ)..x₁, (shiftedLegendrePoly 2).eval x₂) *
      (shiftedLegendrePoly 0).eval x₁) = 0 :=
  int01_eval 0 1 (-3) 2 0 0 _ (fun _ => by rw [iP2, eP0]; ring) (by ring)

theorem double_integral_shiftedLegendrePoly_one_two :
    (∫ x₁ in (0 : ℝ)..1, (∫ x₂ in (0 : ℝ)..x₁, (shiftedLegendrePoly 1).eval x₂) *
      (shiftedLegendrePoly 2).eval x₁) = 1 / 30 :=
  int01_eval 0 (-1) 7 (-12) 6 0 _ (fun _ => by rw [iP1, eP2]; ring) (by ring)

theorem double_integral_shiftedLegendrePoly_two_one :
    (∫ x₁ in (0 : ℝ)..1, (∫ x₂ in (0 : ℝ)..x₁, (shiftedLegendrePoly 2).eval x₂) *
      (shiftedLegendrePoly 1).eval x₁) = -1 / 30 :=
  int01_eval 0 (-1) 5 (-8) 4 0 _ (fun _ => by rw [iP2, eP1]; ring) (by ring)

theorem triple_integral_shiftedLegendrePoly_zero_one_zero :
    (∫ x₁ in (0 : ℝ)..1, (∫ x₂ in (0 : ℝ)..x₁,
      (∫ x₃ in (0 : ℝ)..x₂, (shiftedLegendrePoly 0).eval x₃) *
        (shiftedLegendrePoly 1).eval x₂) * (shiftedLegendrePoly 0).eval x₁) = 0 :=
  int01_eval 0 0 (-1 / 2) (2 / 3) 0 0 _ (fun _ => by rw [iiP01, eP0]; ring) (by ring)

theorem triple_integral_shiftedLegendrePoly_one_zero_zero :
    (∫ x₁ in (0 : ℝ)..1, (∫ x₂ in (0 : ℝ)..x₁,
      (∫ x₃ in (0 : ℝ)..x₂, (shiftedLegendrePoly 1).eval x₃) *
        (shiftedLegendrePoly 0).eval x₂) * (shiftedLegendrePoly 0).eval x₁) = -1 / 12 :=
  int01_eval 0 0 (-1 / 2) (1 / 3) 0 0 _ (fun _ => by rw [iiP10, eP0]; ring) (by ring)

theorem triple_integral_shiftedLegendrePoly_zero_one_one :
    (∫ x₁ in (0 : ℝ)..1, (∫ x₂ in (0 : ℝ)..x₁,
      (∫ x₃ in (0 : ℝ)..x₂, (shiftedLegendrePoly 0).eval x₃) *
        (shiftedLegendrePoly 1).eval x₂) * (shiftedLegendrePoly 1).eval x₁) = 1 / 60 :=
  int01_eval 0 0 (1 / 2) (-5 / 3) (4 / 3) 0 _ (fun _ => by rw [iiP01, eP1]; ring) (by ring)

theorem triple_integral_shiftedLegendrePoly_one_zero_one :
    (∫ x₁ in (0 : ℝ)..1, (∫ x₂ in (0 : ℝ)..x₁,
      (∫ x₃ in (0 : ℝ)..x₂, (shiftedLegendrePoly 1).eval x₃) *
        (shiftedLegendrePoly 0).eval x₂) * (shiftedLegendrePoly 1).eval x₁) = -1 / 30 :=
  int01_eval 0 0 (1 / 2) (-4 / 3) (2 / 3) 0 _ (fun _ => by rw [iiP10, eP1]; ring) (by ring)

theorem product_integral_shiftedLegendrePoly_000 :
    (∫ x₁ in (0 : ℝ)..1, (∫ x₂ in (0 : ℝ)..x₁, (shiftedLegendrePoly 0).eval x₂) *
      (shiftedLegendrePoly 0).eval x₁ * (∫ x₂ in (0 : ℝ)..x₁, (shiftedLegendrePoly 0).eval x₂)) =
      1 / 3 :=
  int01_eval 0 0 1 0 0 0 _ (fun _ => by rw [iP0, eP0]; ring) (by ring)

theorem product_integral_shiftedLegendrePoly_010 :
    (∫ x₁ in (0 : ℝ)..1, (∫ x₂ in (0 : ℝ)..x₁, (shiftedLegendrePoly 0).eval x₂) *
      (shiftedLegendrePoly 1).eval x₁ * (∫ x₂ in (0 : ℝ)..x₁, (shiftedLegendrePoly 0).eval x₂)) =
      1 / 6 :=
  int01_eval 0 0 (-1) 2 0 0 _ (fun _ => by rw [iP0, eP1]; ring) (by ring)

theorem product_integral_shiftedLegendrePoly_001 :
    (∫ x₁ in (0 : ℝ)..1, (∫ x₂ in (0 : ℝ)..x₁, (shiftedLegendrePoly 0).eval x₂) *
      (shiftedLegendrePoly 0).eval x₁ * (∫ x₂ in (0 : ℝ)..x₁, (shiftedLegendrePoly 1).eval x₂)) =
      -1 / 12 :=
  int01_eval 0 0 (-1) 1 0 0 _ (fun _ => by rw [iP0, iP1, eP0]; ring) (by ring)

theorem product_integral_shiftedLegendrePoly_100 :
    (∫ x₁ in (0 : ℝ)..1, (∫ x₂ in (0 : ℝ)..x₁, (shiftedLegendrePoly 1).eval x₂) *
      (shiftedLegendrePoly 0).eval x₁ * (∫ x₂ in (0 : ℝ)..x₁, (shiftedLegendrePoly 0).eval x₂)) =
      -1 / 12 :=
  int01_eval 0 0 (-1) 1 0 0 _ (fun _ => by rw [iP0, iP1, eP0]; ring) (by ring)

theorem product_integral_shiftedLegendrePoly_011 :
    (∫ x₁ in (0 : ℝ)..1, (∫ x₂ in (0 : ℝ)..x₁, (shiftedLegendrePoly 0).eval x₂) *
      (shiftedLegendrePoly 1).eval x₁ * (∫ x₂ in (0 : ℝ)..x₁, (shiftedLegendrePoly 1).eval x₂)) =
      -1 / 60 :=
  int01_eval 0 0 1 (-3) 2 0 _ (fun _ => by rw [iP0, iP1, eP1]; ring) (by ring)

theorem product_integral_shiftedLegendrePoly_110 :
    (∫ x₁ in (0 : ℝ)..1, (∫ x₂ in (0 : ℝ)..x₁, (shiftedLegendrePoly 1).eval x₂) *
      (shiftedLegendrePoly 1).eval x₁ * (∫ x₂ in (0 : ℝ)..x₁, (shiftedLegendrePoly 0).eval x₂)) =
      -1 / 60 :=
  int01_eval 0 0 1 (-3) 2 0 _ (fun _ => by rw [iP0, iP1, eP1]; ring) (by ring)

theorem product_integral_shiftedLegendrePoly_101 :
    (∫ x₁ in (0 : ℝ)..1, (∫ x₂ in (0 : ℝ)..x₁, (shiftedLegendrePoly 1).eval x₂) *
      (shiftedLegendrePoly 0).eval x₁ * (∫ x₂ in (0 : ℝ)..x₁, (shiftedLegendrePoly 1).eval x₂)) =
      1 / 30 :=
  int01_eval 0 0 1 (-2) 1 0 _ (fun _ => by rw [iP1, eP0]; ring) (by ring)

theorem product_integral_shiftedLegendrePoly_111 :
    (∫ x₁ in (0 : ℝ)..1, (∫ x₂ in (0 : ℝ)..x₁, (shiftedLegendrePoly 1).eval x₂) *
      (shiftedLegendrePoly 1).eval x₁ * (∫ x₂ in (0 : ℝ)..x₁, (shiftedLegendrePoly 1).eval x₂)) =
      0 :=
  int01_eval 0 0 (-1) 4 (-5) 2 _ (fun _ => by rw [iP1, eP1]; ring) (by ring)

/-! ### Remark 3 and Proposition 2.1: Closed-Form Evaluations (`main_arxiv.tex:453–477`) -/

private lemma finset_Icc_one_two : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
private lemma finset_Icc_one_three : Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) := by decide

/-- First identity of Proposition 2.1 (`prop:1`, `main_arxiv.tex:460`):
$\Omega_1^{[2]}(\delta t) = A_1$. -/
theorem prop_one_cayleyMagnusLegendre1 {n : Type*} (Acoeff : ℕ → Matrix n n ℂ) :
    cayleyMagnusLegendre1 Acoeff 2 = Acoeff 1 := by
  rw [cayleyMagnusLegendre1_def, finset_Icc_one_two]; simp

/-- Also for $N = 3$, $\Omega_1^{[3]}(\delta t) = A_1$ (`main_arxiv.tex:430, 455`). -/
theorem prop_one_cayleyMagnusLegendre1_three {n : Type*} (Acoeff : ℕ → Matrix n n ℂ) :
    cayleyMagnusLegendre1 Acoeff 3 = Acoeff 1 := by
  rw [cayleyMagnusLegendre1_def, finset_Icc_one_three]; simp

/-- Exact identity $A_1(\delta t) = \Omega_1(\delta t)$ (`main_arxiv.tex:430, 460`). -/
theorem legendreMatrixCoeff_one_eq_cayleyMagnusTerm_one {n : Type*} [Fintype n]
    (A : ℝ → Matrix n n ℂ) (δt : ℝ) :
    legendreMatrixCoeff A 0 δt 1 = cayleyMagnusTerm A 1 δt := by
  rw [legendreMatrixCoeff_def, cayleyMagnusTerm_one]
  by_cases hδt : δt = 0
  · subst hδt; simp
  · simp only [Nat.sub_self, eval_shiftedLegendrePoly_zero, Complex.ofReal_one, one_smul, zero_add]
    rw [intervalIntegral.integral_comp_mul_right (a := (0 : ℝ)) (b := (1 : ℝ)) A hδt, zero_mul,
      one_mul]
    ext i j
    simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
    push_cast
    have hne : (δt : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδt
    field_simp; ring

/-- Corollary of `prop_one_cayleyMagnusLegendre1` and
`legendreMatrixCoeff_one_eq_cayleyMagnusTerm_one` (`main_arxiv.tex:460`). -/
theorem prop_one_cayleyMagnusLegendre1_eq_cayleyMagnusTerm_one {n : Type*} [Fintype n]
    (A : ℝ → Matrix n n ℂ) (δt : ℝ) :
    cayleyMagnusLegendre1 (legendreMatrixCoeff A 0 δt) 2 = cayleyMagnusTerm A 1 δt := by
  rw [prop_one_cayleyMagnusLegendre1, legendreMatrixCoeff_one_eq_cayleyMagnusTerm_one]

/-- Second identity of Proposition 2.1 (`prop:1`, `main_arxiv.tex:460`):
$\Omega_2^{[2]}(\delta t) = -\frac{1}{6}[A_1, A_2]$. -/
theorem prop_one_cayleyMagnusLegendre2 {n : Type*} [Fintype n] (Acoeff : ℕ → Matrix n n ℂ) :
    cayleyMagnusLegendre2 Acoeff 2 = -(6⁻¹ : ℂ) • matrixCommutator (Acoeff 1) (Acoeff 2) := by
  rw [cayleyMagnusLegendre2_def, finset_Icc_one_two]
  simp only [Finset.sum_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, not_false_eq_true,
    Finset.sum_singleton, Nat.sub_self, double_integral_shiftedLegendrePoly_zero_one,
    double_integral_shiftedLegendrePoly_one_zero]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, matrixCommutator_apply,
    smul_eq_mul]
  push_cast; ring

/-- Evaluation of $\Omega_2^{[3]}(\delta t) = -\frac{1}{6}[A_1, A_2] - \frac{1}{30}[A_2, A_3]$
(`main_arxiv.tex:455, 460`). -/
theorem prop_one_cayleyMagnusLegendre2_three {n : Type*} [Fintype n] (Acoeff : ℕ → Matrix n n ℂ) :
    cayleyMagnusLegendre2 Acoeff 3 =
      -(6⁻¹ : ℂ) • matrixCommutator (Acoeff 1) (Acoeff 2) -
      (30⁻¹ : ℂ) • matrixCommutator (Acoeff 2) (Acoeff 3) := by
  rw [cayleyMagnusLegendre2_def, finset_Icc_one_three]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton, Nat.sub_self,
    Nat.reduceSub, double_integral_shiftedLegendrePoly_zero_one,
    double_integral_shiftedLegendrePoly_one_zero, double_integral_shiftedLegendrePoly_zero_two,
    double_integral_shiftedLegendrePoly_two_zero, double_integral_shiftedLegendrePoly_one_two,
    double_integral_shiftedLegendrePoly_two_one]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, matrixCommutator_apply,
    smul_eq_mul]
  push_cast; ring

/-- Third identity of Proposition 2.1 (`prop:1`, `main_arxiv.tex:444–446, 461`): exact evaluation of
$\Omega_3^{[2]}(\delta t)$ from its defining Legendre integral sum. -/
theorem prop_one_cayleyMagnusLegendre3_eq_explicit {n : Type*} [Fintype n] [DecidableEq n]
    (Acoeff : ℕ → Matrix n n ℂ) :
    cayleyMagnusLegendre3 Acoeff 2 = cayleyMagnusLegendre3Explicit (Acoeff 1) (Acoeff 2) := by
  rw [cayleyMagnusLegendre3_def, cayleyMagnusLegendre3Explicit_def, finset_Icc_one_two]
  simp only [Finset.sum_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, not_false_eq_true,
    Finset.sum_singleton, Nat.sub_self, triple_integral_shiftedLegendrePoly_zero_one_zero,
    triple_integral_shiftedLegendrePoly_one_zero_zero,
    triple_integral_shiftedLegendrePoly_zero_one_one,
    triple_integral_shiftedLegendrePoly_one_zero_one, product_integral_shiftedLegendrePoly_000,
    product_integral_shiftedLegendrePoly_010, product_integral_shiftedLegendrePoly_001,
    product_integral_shiftedLegendrePoly_100, product_integral_shiftedLegendrePoly_011,
    product_integral_shiftedLegendrePoly_110, product_integral_shiftedLegendrePoly_101,
    product_integral_shiftedLegendrePoly_111]
  simp only [pow_three, pow_two, matrixCommutator_apply, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.mul_assoc]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
  push_cast; ring

/-- Difference between the printed formula in Proposition 2.1 (`main_arxiv.tex:461`) and the exact
integral evaluation `cayleyMagnusLegendre3Explicit`. -/
theorem cayleyMagnusLegendre3PaperDisplay_sub_explicit {n : Type*} [Fintype n] [DecidableEq n]
    (A₁ A₂ : Matrix n n ℂ) :
    cayleyMagnusLegendre3PaperDisplay A₁ A₂ - cayleyMagnusLegendre3Explicit A₁ A₂ =
      -(120⁻¹ : ℂ) • A₂ ^ 3 := by
  rw [cayleyMagnusLegendre3PaperDisplay_def, cayleyMagnusLegendre3Explicit_def]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Concrete counterexample on $\mathfrak{u}_2(\mathbb{C})$ showing that `cayleyMagnusLegendre3` and
`cayleyMagnusLegendre3PaperDisplay` differ (`main_arxiv.tex:444–461`). -/
theorem prop_one_paperDisplay_ne_cayleyMagnusLegendre3_counterexample :
    ∃ A : ℝ → Matrix (Fin 2) (Fin 2) ℂ,
      (∀ t : ℝ, IsQuadraticLieAlgebraElem 1 (A t)) ∧
      cayleyMagnusLegendre3 (legendreMatrixCoeff A 0 1) 2 = 0 ∧
      cayleyMagnusLegendre3 (legendreMatrixCoeff A 0 1) 2 ≠
        cayleyMagnusLegendre3PaperDisplay (legendreMatrixCoeff A 0 1 1)
          (legendreMatrixCoeff A 0 1 2) := by
  let M : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![Complex.I, -Complex.I]
  let A : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun t => ((2 * t - 1 : ℝ) : ℂ) • M
  have hA1 : legendreMatrixCoeff A 0 1 1 = 0 := by
    rw [legendreMatrixCoeff_def]
    simp only [Nat.sub_self, eval_shiftedLegendrePoly_zero, Complex.ofReal_one, one_smul, zero_add,
      mul_one, A, intervalIntegral.integral_smul_const, intervalIntegral.integral_ofReal,
      ← funext eval_shiftedLegendrePoly_one, integral_shiftedLegendrePoly_one, Complex.ofReal_zero,
      zero_smul, smul_zero]
  refine ⟨A, fun t => ?_, ?_, fun hEq => ?_⟩
  · rw [isQuadraticLieAlgebraElem_iff]; ext i j
    fin_cases i <;> fin_cases j <;> simp [A, M, Matrix.diagonal, Matrix.conjTranspose_apply]
  · rw [prop_one_cayleyMagnusLegendre3_eq_explicit, hA1, cayleyMagnusLegendre3Explicit_def]
    simp [pow_three]
  · have hA2 : legendreMatrixCoeff A 0 1 2 = M := by
      rw [legendreMatrixCoeff_def]
      simp only [show 2 - 1 = 1 by rfl, eval_shiftedLegendrePoly_one, zero_add, mul_one, A,
        smul_smul, ← Complex.ofReal_mul, intervalIntegral.integral_smul_const,
        intervalIntegral.integral_ofReal]
      rw [integral_zero_one_poly5 1 (-4) 4 0 0 0 (fun _ => by ring)]
      ext i j; simp; ring
    rw [prop_one_cayleyMagnusLegendre3_eq_explicit, hA1, hA2] at hEq
    have hsub := cayleyMagnusLegendre3PaperDisplay_sub_explicit (0 : Matrix (Fin 2) (Fin 2) ℂ) M
    rw [← hEq, sub_self] at hsub
    have h00 := congr_fun (congr_fun hsub 0) 0
    simp [M, pow_three] at h00

/-! ### 2-Point Gauss–Legendre Quadrature and Appendix B 3-Point Rule -/

/-- The first 2-point Gauss–Legendre node $c_1$ is a root of $P_2(x)$ (`main_arxiv.tex:409, 482`).
-/
theorem eval_shiftedLegendrePoly_two_gaussNode1 :
    (shiftedLegendrePoly 2).eval gaussNode1 = 0 := by
  rw [eval_shiftedLegendrePoly_two, gaussNode1_def]
  linear_combination (1 / 6 : ℝ) * (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3))

/-- The second 2-point Gauss–Legendre node $c_2$ is a root of $P_2(x)$ (`main_arxiv.tex:409, 482`).
-/
theorem eval_shiftedLegendrePoly_two_gaussNode2 :
    (shiftedLegendrePoly 2).eval gaussNode2 = 0 := by
  rw [eval_shiftedLegendrePoly_two, gaussNode2_def]
  linear_combination (1 / 6 : ℝ) * (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3))

/-- Symmetry of the 2-point Gauss–Legendre nodes on $[0, 1]$: $c_1 + c_2 = 1$
(`main_arxiv.tex:482`). -/
theorem gaussNode1_add_gaussNode2 : gaussNode1 + gaussNode2 = 1 := by
  rw [gaussNode1_def, gaussNode2_def]; ring

private lemma poly_eval_of_natDegree_le_three (p : ℝ[X]) (hp : p.natDegree ≤ 3) (x : ℝ) :
    p.eval x = p.coeff 0 + p.coeff 1 * x + p.coeff 2 * x ^ 2 + p.coeff 3 * x ^ 3 +
      0 * x ^ 4 + 0 * x ^ 5 := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp)]
  simp [Finset.sum_range_succ]

/-- The 2-point Gauss–Legendre quadrature rule on $[0, 1]$ is exact for degree $\le 3$
(`main_arxiv.tex:479–490`). -/
theorem gaussLegendre_exact_of_natDegree_le_three (p : ℝ[X]) (hp : p.natDegree ≤ 3) :
    (2⁻¹ : ℝ) * (p.eval gaussNode1 + p.eval gaussNode2) = ∫ x in (0 : ℝ)..1, p.eval x := by
  rw [integral_zero_one_poly5 (p.coeff 0) (p.coeff 1) (p.coeff 2) (p.coeff 3) 0 0
    (poly_eval_of_natDegree_le_three p hp), poly_eval_of_natDegree_le_three p hp gaussNode1,
    poly_eval_of_natDegree_le_three p hp gaussNode2, gaussNode1_def, gaussNode2_def]
  linear_combination (p.coeff 2 / 36 + p.coeff 3 / 24) * (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3))

/-- Symmetry of the alternative 3-point quadrature rule on $[a, a + \delta t]$ under reflection
(Remark 4 & Appendix B, Eq. (B.1), `main_arxiv.tex:521–524, 1001`). -/
theorem altQuadratureRule_symm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E)
    (a δt : ℝ) :
    altQuadratureRule (fun t => f (2 * a + δt - t)) a δt = altQuadratureRule f a δt := by
  rw [altQuadratureRule_def, altQuadratureRule_def,
    show 2 * a + δt - (a + δt / 4) = a + 3 * δt / 4 by ring,
    show 2 * a + δt - (a + δt / 2) = a + δt / 2 by ring,
    show 2 * a + δt - (a + 3 * δt / 4) = a + δt / 4 by ring]
  congr 1; abel

/-- The alternative 3-point symmetric quadrature rule `altQuadratureRule` is exact for degree $\le
3$ (Remark 4 & Appendix B, Eq. (B.1), `main_arxiv.tex:521–524, 1001`). -/
theorem altQuadratureRule_exact_of_natDegree_le_three (p : ℝ[X]) (hp : p.natDegree ≤ 3)
    (a δt : ℝ) :
    altQuadratureRule (fun t => p.eval t) a δt = ∫ t in a..(a + δt), p.eval t := by
  rw [funext (poly_eval_of_natDegree_le_three p hp), integral_poly5, altQuadratureRule_def]
  simp only [smul_eq_mul]; ring

/-- Counterexample showing that the unscaled formula printed in Appendix B, Eq. (B.1)
(`main_arxiv.tex:1001`), omitting the leading factor $\delta t$, fails to integrate the constant
function $f(t) = 1$ on $[0, 2]$ (giving $1 \ne 2$), whereas `altQuadratureRule` restores $\delta t$.
-/
theorem altQuadratureRule_unscaled_counterexample :
    (1 / 3 : ℝ) * (2 * (1 : ℝ) - 1 + 2 * 1) ≠ ∫ _t in (0 : ℝ)..(0 + 2), (1 : ℝ) ∧
    altQuadratureRule (fun _ : ℝ => (1 : ℝ)) 0 2 = ∫ _t in (0 : ℝ)..(0 + 2), (1 : ℝ) := by
  refine ⟨?_, ?_⟩
  · simp; norm_num
  · rw [altQuadratureRule_def]; simp; ring

/-! ### Asymptotic Order of Legendre Coefficients and Propositions 2.1–2.2 -/

private lemma isBigO_const_pow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (M : E) (c : ℝ)
    (m : ℕ) : (fun t : ℝ => ((c * t ^ m : ℝ) : ℂ) • M) =O[nhds 0] fun t : ℝ => t ^ m :=
  isBigO_pow_of_norm_le_near_zero (|c| * ‖M‖) zero_lt_one fun t _ => by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_pow]
    exact le_of_eq (by ring)

private lemma isBigO_comp_mul_pow {E : Type*} [NormedAddCommGroup E] {R : ℝ → E} {m : ℕ}
    (hR : R =O[nhds 0] fun s : ℝ => s ^ m) (c : ℝ) :
    (fun δt : ℝ => R (c * δt)) =O[nhds 0] fun δt : ℝ => δt ^ m := by
  rcases exists_norm_le_near_zero_of_isBigO_pow hR with ⟨C, _, r, hr, _, hb⟩
  refine isBigO_pow_of_norm_le_near_zero (C * (|c| + 1) ^ m)
    (div_pos hr (by positivity : 0 < |c| + 1)) fun δt hδt => ?_
  have hc : |c * δt| ≤ (|c| + 1) * |δt| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg δt)
  refine (hb (c * δt) (hc.trans ((le_div_iff₀' (by positivity : 0 < |c| + 1)).mp hδt))).trans ?_
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hc m) (by positivity)

private lemma isBigO_scaled_unit_integral_pow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] {R : ℝ → E} {m : ℕ} (hR : R =O[nhds 0] fun s : ℝ => s ^ m) {w : ℝ → ℝ}
    (hw : Continuous w) :
    (fun δt : ℝ => (δt : ℂ) • ∫ x in (0 : ℝ)..1, (w x : ℂ) • R (x * δt)) =O[nhds 0]
      fun δt : ℝ => δt ^ (m + 1) := by
  rcases exists_norm_le_near_zero_of_isBigO_pow hR with ⟨C, _, r, hr, _, hb⟩
  rcases (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hw.continuousOn with
    ⟨W, hW⟩
  let W' := max W 0
  refine isBigO_pow_of_norm_le_near_zero (W' * C) hr fun δt hδt => ?_
  have hconst : ∀ x ∈ Set.uIoc (0 : ℝ) 1, ‖(w x : ℂ) • R (x * δt)‖ ≤ W' * C * |δt| ^ m :=
      fun x hx => by
    have hxIcc : x ∈ Set.Icc (0 : ℝ) 1 := by
      rw [Set.uIoc_of_le zero_le_one] at hx; exact Set.Ioc_subset_Icc_self hx
    have hxδt : |x * δt| ≤ |δt| := by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _)
        (by rw [abs_of_nonneg hxIcc.1]; exact hxIcc.2)
    rw [norm_smul, Complex.norm_real]
    calc ‖w x‖ * ‖R (x * δt)‖ ≤ W' * (C * |x * δt| ^ m) :=
          mul_le_mul ((hW x hxIcc).trans (le_max_left W 0)) (hb (x * δt) (hxδt.trans hδt))
            (norm_nonneg _) (le_max_right W 0)
      _ ≤ W' * (C * |δt| ^ m) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hxδt m) (by positivity))
          (le_max_right W 0)
      _ = W' * C * |δt| ^ m := by ring
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hconst
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, pow_succ, ← mul_assoc,
    mul_comm (W' * C * |δt| ^ m)]
  exact mul_le_mul_of_nonneg_left (by simpa using hint) (abs_nonneg δt)

/-- **Remark 3 (polynomial / Taylor expansion form)** (`rmk:2`, `main_arxiv.tex:474–477`): for
$A(t) = \sum_{m=1}^M t^{m-1} a_m$ and $k \ge 1$, the lower terms $m < k$ vanish by orthogonality of
$P_{k-1}$ to $x^{m-1}$ on $[0, 1]$, leaving only powers $\delta t^m$ with $m \ge k$. -/
theorem remark_three_legendreMatrixCoeff_poly_eq {n : Type*} [Fintype n] (a : ℕ → Matrix n n ℂ)
    (M k : ℕ) (hk : 1 ≤ k) (δt : ℝ) :
    legendreMatrixCoeff
      (fun t => ∑ m ∈ Finset.Icc 1 M, ((t ^ (m - 1) : ℝ) : ℂ) • a m) 0 δt k =
      ((2 * (k : ℝ) - 1 : ℝ) : ℂ) • ∑ m ∈ Finset.Icc k M,
        (((∫ x in (0 : ℝ)..1, x ^ (m - 1) * (shiftedLegendrePoly (k - 1)).eval x) *
          δt ^ m : ℝ) : ℂ) • a m := by
  rw [legendreMatrixCoeff_def, Complex.ofReal_mul, ← smul_smul]; congr 1
  have hpoint : (fun x : ℝ => (((shiftedLegendrePoly (k - 1)).eval x : ℝ) : ℂ) • ∑ m ∈ Finset.Icc 1
    M, (((0 + x * δt) ^ (m - 1) : ℝ) : ℂ) • a m) = fun x : ℝ => ∑ m ∈ Finset.Icc 1 M, (((x ^ (m - 1)
    * (shiftedLegendrePoly (k - 1)).eval x) * δt ^ (m - 1) : ℝ) : ℂ) • a m := by
    funext x; rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun m _ => ?_
    rw [zero_add, mul_pow, smul_smul, ← Complex.ofReal_mul]; congr 2; ring
  have hint : ∀ m ∈ Finset.Icc 1 M, IntervalIntegrable (fun x : ℝ => (((x ^ (m - 1) *
    (shiftedLegendrePoly (k - 1)).eval x) * δt ^ (m - 1) : ℝ) : ℂ) • a m) volume 0 1 := fun m _ =>
    ((Complex.continuous_ofReal.comp (((continuous_pow (m - 1)).mul (continuous_eval_poly _)).mul
    continuous_const)).smul continuous_const).intervalIntegrable 0 1
  rw [hpoint, intervalIntegral.integral_finsetSum hint, Finset.smul_sum]
  have hterm : ∀ m ∈ Finset.Icc 1 M, (δt : ℂ) • (∫ x in (0 : ℝ)..1, (((x ^ (m - 1) *
    (shiftedLegendrePoly (k - 1)).eval x) * δt ^ (m - 1) : ℝ) : ℂ) • a m) = (((∫ x in (0 : ℝ)..1, x
    ^ (m - 1) * (shiftedLegendrePoly (k - 1)).eval x) * δt ^ m : ℝ) : ℂ) • a m := fun m hm => by
    rw [intervalIntegral.integral_smul_const, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_mul_const, smul_smul, ← Complex.ofReal_mul]; congr 2
    rw [mul_comm δt, mul_assoc, ← pow_succ, Nat.sub_add_cancel (Finset.mem_Icc.mp hm).1]
  rw [Finset.sum_congr rfl hterm]
  refine (Finset.sum_subset (Finset.Icc_subset_Icc_left hk) fun m hm hnot => ?_).symm
  have hlt : m - 1 < k - 1 := by simp only [Finset.mem_Icc, not_and] at hm hnot; omega
  rw [integral_pow_mul_shiftedLegendrePoly_eq_zero hlt, zero_mul, Complex.ofReal_zero, zero_smul]

/-- **Remark 3 (asymptotic order for polynomial / Taylor expansions)** (`rmk:2`,
`main_arxiv.tex:474–477`): for $A(t) = \sum_{m=1}^M t^{m-1} a_m$ and $k \ge 1$,
$A_k(\delta t) = O(\delta t^k)$. -/
theorem legendreMatrixCoeff_poly_isBigO {n : Type*} [Fintype n] (a : ℕ → Matrix n n ℂ) (M k : ℕ)
    (hk : 1 ≤ k) :
    (fun δt : ℝ => legendreMatrixCoeff
      (fun t => ∑ m ∈ Finset.Icc 1 M, ((t ^ (m - 1) : ℝ) : ℂ) • a m) 0 δt k) =O[nhds 0]
      fun δt : ℝ => δt ^ k := by
  rw [funext (remark_three_legendreMatrixCoeff_poly_eq a M k hk)]
  exact (isBigO_finset_sum fun m hm => isBigO_pow_le (Finset.mem_Icc.mp hm).1
    (isBigO_const_pow (a m) _ m)).const_smul_left ((2 * (k : ℝ) - 1 : ℝ) : ℂ)

/-- **Remark 3 ($k = 1$)** (`rmk:2`, `main_arxiv.tex:474–477`): for continuous $A(t)$,
$A_1(\delta t) = O(\delta t)$. -/
theorem legendreMatrixCoeff_one_isBigO {n : Type*} [Fintype n] {A : ℝ → Matrix n n ℂ}
    (hA : Continuous A) (t₀ : ℝ) :
    (fun δt : ℝ => legendreMatrixCoeff A t₀ δt 1) =O[nhds 0] fun δt : ℝ => δt ^ 1 := by
  have hR : (fun s : ℝ => A (t₀ + s)) =O[nhds 0] fun s : ℝ => s ^ 0 :=
    isBigO_continuousAt_zero (hA.comp (by fun_prop : Continuous fun s => t₀ + s)).continuousAt
  refine isBigO_congr_left ((isBigO_scaled_unit_integral_pow hR
    (continuous_eval_poly (shiftedLegendrePoly 0))).const_smul_left ((2 * (1 : ℝ) - 1 : ℝ) : ℂ))
    fun δt => by rw [legendreMatrixCoeff_def, Complex.ofReal_mul, ← smul_smul]; norm_num

/-- **Remark 3 ($k = 2$)** (`rmk:2`, `main_arxiv.tex:474–477`): for continuous $A(t)$ with
$A(t_0 + s) - A(t_0) = O(s)$, $A_2(\delta t) = O(\delta t^2)$. -/
theorem legendreMatrixCoeff_two_isBigO {n : Type*} [Fintype n] {A : ℝ → Matrix n n ℂ}
    (hA : Continuous A) (t₀ : ℝ)
    (hA_lip : (fun s : ℝ => A (t₀ + s) - A t₀) =O[nhds 0] fun s : ℝ => s ^ 1) :
    (fun δt : ℝ => legendreMatrixCoeff A t₀ δt 2) =O[nhds 0] fun δt : ℝ => δt ^ 2 := by
  refine isBigO_congr_left ((isBigO_scaled_unit_integral_pow hA_lip
    (continuous_eval_poly (shiftedLegendrePoly 1))).const_smul_left ((2 * (2 : ℝ) - 1 : ℝ) : ℂ))
    fun δt => ?_
  rw [legendreMatrixCoeff_def, show 2 - 1 = 1 by rfl, Complex.ofReal_mul, ← smul_smul]; congr 2
  have h1 : IntervalIntegrable (fun x : ℝ => (((shiftedLegendrePoly 1).eval x : ℝ) : ℂ) • A (t₀ +
      x * δt)) volume 0 1 := ((Complex.continuous_ofReal.comp (continuous_eval_poly _)).smul
    (hA.comp (by fun_prop))).intervalIntegrable 0 1
  have h2 : IntervalIntegrable (fun x : ℝ => (((shiftedLegendrePoly 1).eval x : ℝ) : ℂ) • A t₀)
      volume 0 1 := ((Complex.continuous_ofReal.comp (continuous_eval_poly _)).smul
    continuous_const).intervalIntegrable 0 1
  simp_rw [smul_sub]
  rw [intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_smul_const,
    intervalIntegral.integral_ofReal, integral_shiftedLegendrePoly_one, Complex.ofReal_zero,
    zero_smul, sub_zero]

private lemma isBigO_real_const_smul_pow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → E} {m : ℕ} (hF : F =O[nhds 0] fun t : ℝ => t ^ m) (c : ℝ) :
    (fun t : ℝ => (c * t) • F t) =O[nhds 0] fun t : ℝ => t ^ (m + 1) := by
  rcases exists_norm_le_near_zero_of_isBigO_pow hF with ⟨C, _, r, hr, _, hb⟩
  refine isBigO_pow_of_norm_le_near_zero (|c| * C) hr fun t ht => ?_
  rw [norm_smul, Real.norm_eq_abs, abs_mul, pow_succ,
    show |c| * C * (|t| ^ m * |t|) = (|c| * |t|) * (C * |t| ^ m) by ring]
  exact mul_le_mul_of_nonneg_left (hb t ht) (by positivity)

private lemma integral_zero_to_taylor3_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f₀ f₁ f₂ f₃ : E) (t : ℝ) :
    (∫ s in (0 : ℝ)..t, (f₀ + s • f₁ + (s ^ 2 / 2) • f₂ + (s ^ 3 / 6) • f₃)) =
      t • f₀ + (t ^ 2 / 2) • f₁ + (t ^ 3 / 6) • f₂ + (t ^ 4 / 24) • f₃ := by
  have hd : ∀ s ∈ Set.uIcc 0 t, HasDerivAt (fun u : ℝ => u • f₀ + (u ^ 2 / 2) • f₁ + (u ^ 3 / 6) •
      f₂ + (u ^ 4 / 24) • f₃) (f₀ + s • f₁ + (s ^ 2 / 2) • f₂ + (s ^ 3 / 6) • f₃) s := fun s _ => by
    have h : HasDerivAt (fun u : ℝ => u • f₀ + (u ^ 2 / 2) • f₁ + (u ^ 3 / 6) • f₂ + (u ^ 4 / 24) •
        f₃) ((1 : ℝ) • f₀ + ((2 : ℕ) * s ^ (2 - 1) / 2) • f₁ + ((3 : ℕ) * s ^ (3 - 1) / 6) • f₂ +
        ((4 : ℕ) * s ^ (4 - 1) / 24) • f₃) s :=
      ((((hasDerivAt_id s).smul_const f₀).add (((hasDerivAt_pow 2 s).div_const 2).smul_const
        f₁)).add (((hasDerivAt_pow 3 s).div_const 6).smul_const f₂)).add
        (((hasDerivAt_pow 4 s).div_const 24).smul_const f₃)
    rwa [show (1 : ℝ) • f₀ + ((2 : ℕ) * s ^ (2 - 1) / 2) • f₁ + ((3 : ℕ) * s ^ (3 - 1) / 6) • f₂ +
      ((4 : ℕ) * s ^ (4 - 1) / 24) • f₃ = f₀ + s • f₁ + (s ^ 2 / 2) • f₂ + (s ^ 3 / 6) • f₃ by
      norm_num; module] at h
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun s : ℝ =>
      f₀ + s • f₁ + (s ^ 2 / 2) • f₂ + (s ^ 3 / 6) • f₃).intervalIntegrable 0 t)

/-- **Remark 4 & Appendix B (asymptotic quadrature error)** (Eq. (B.1), `main_arxiv.tex:521–524,
1001–1005`): for any continuous function $f : \mathbb{R} \to E$ with a cubic Taylor expansion around
$a$ with $O(s^4)$ remainder, the 3-point symmetric quadrature rule `altQuadratureRule f a δt`
approximates $\int_a^{a+\delta t} f(t)\,dt$ to order $O(\delta t^5)$. -/
theorem altQuadratureRule_error_isBigO {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℝ → E} (hf : Continuous f) (a : ℝ) (f₀ f₁ f₂ f₃ : E)
    (h_taylor : (fun s : ℝ => f (a + s) - (f₀ + s • f₁ + (s ^ 2 / 2) • f₂ + (s ^ 3 / 6) • f₃))
      =O[nhds 0] fun s : ℝ => s ^ 4) :
    (fun δt : ℝ => (∫ t in a..(a + δt), f t) - altQuadratureRule f a δt) =O[nhds 0]
      fun δt : ℝ => δt ^ 5 := by
  let P : ℝ → E := fun s => f₀ + s • f₁ + (s ^ 2 / 2) • f₂ + (s ^ 3 / 6) • f₃
  let R : ℝ → E := fun s => f (a + s) - P s
  have hR_cont : Continuous R := (hf.comp (by fun_prop)).sub (by fun_prop)
  have hq := ((isBigO_comp_mul_pow h_taylor (1 / 4)).const_smul_left (2 : ℝ)).sub
    (isBigO_comp_mul_pow h_taylor (1 / 2)) |>.add ((isBigO_comp_mul_pow h_taylor (3 / 4))
    |>.const_smul_left (2 : ℝ))
  refine isBigO_congr_left ((isBigO_intervalIntegral_pow h_taylor).sub
    (isBigO_real_const_smul_pow hq (1 / 3))) fun δt => ?_
  have hcomp : (∫ t in a..(a + δt), f t) = ∫ s in (0 : ℝ)..δt, (R s + P s) := by
    have h1 := intervalIntegral.integral_comp_add_right f a (a := 0) (b := δt)
    rw [zero_add, add_comm δt a] at h1; rw [← h1]
    exact intervalIntegral.integral_congr fun s _ => by dsimp [R, P]; abel_nf
  have hRP : ∀ s : ℝ, f (a + s) = R s + P s := fun s => by dsimp [R]; abel
  rw [hcomp, intervalIntegral.integral_add (hR_cont.intervalIntegrable 0 δt) ((by fun_prop :
    Continuous P).intervalIntegrable 0 δt), integral_zero_to_taylor3_smul f₀ f₁ f₂ f₃ δt,
    altQuadratureRule_def, hRP (δt / 4), hRP (δt / 2), hRP (3 * δt / 4),
    show δt / 4 = 1 / 4 * δt by ring, show δt / 2 = 1 / 2 * δt by ring,
    show 3 * δt / 4 = 3 / 4 * δt by ring, show δt / 3 = 1 / 3 * δt by ring]
  dsimp [R, P]; module

private lemma integral_unit_taylor3 {n : Type*} [Fintype n] {R : ℝ → Matrix n n ℂ}
    (hR : Continuous R) {w : ℝ → ℝ} (hw : Continuous w) (A₀ A₁ A₂ A₃ : Matrix n n ℂ) (δt : ℝ) :
    (∫ x in (0 : ℝ)..1, (w x : ℂ) • (R (x * δt) + (A₀ + ((x * δt : ℝ) : ℂ) • A₁ +
      (((x * δt) ^ 2 / 2 : ℝ) : ℂ) • A₂ + (((x * δt) ^ 3 / 6 : ℝ) : ℂ) • A₃))) =
      (∫ x in (0 : ℝ)..1, (w x : ℂ) • R (x * δt)) +
      (((∫ x in (0 : ℝ)..1, w x : ℝ) : ℂ) • A₀ +
        (((∫ x in (0 : ℝ)..1, w x * x : ℝ) * δt : ℝ) : ℂ) • A₁ +
        (((∫ x in (0 : ℝ)..1, w x * x ^ 2 : ℝ) * (δt ^ 2 / 2) : ℝ) : ℂ) • A₂ +
        (((∫ x in (0 : ℝ)..1, w x * x ^ 3 : ℝ) * (δt ^ 3 / 6) : ℝ) : ℂ) • A₃) := by
  have hRx : IntervalIntegrable (fun x : ℝ => (w x : ℂ) • R (x * δt)) volume 0 1 :=
    ((Complex.continuous_ofReal.comp hw).smul (hR.comp (by fun_prop))).intervalIntegrable 0 1
  have hi0 : IntervalIntegrable (fun x : ℝ => (w x : ℂ) • A₀) volume 0 1 :=
    (by fun_prop : Continuous _).intervalIntegrable 0 1
  have hi1 : IntervalIntegrable (fun x : ℝ => (((w x * x) * δt : ℝ) : ℂ) • A₁) volume 0 1 :=
    (by fun_prop : Continuous _).intervalIntegrable 0 1
  have hi2 : IntervalIntegrable (fun x : ℝ => (((w x * x ^ 2) * (δt ^ 2 / 2) : ℝ) : ℂ) • A₂) volume
    0 1 := (by fun_prop : Continuous _).intervalIntegrable 0 1
  have hi3 : IntervalIntegrable (fun x : ℝ => (((w x * x ^ 3) * (δt ^ 3 / 6) : ℝ) : ℂ) • A₃) volume
    0 1 := (by fun_prop : Continuous _).intervalIntegrable 0 1
  have hpt : (fun x : ℝ => (w x : ℂ) • (R (x * δt) + (A₀ + ((x * δt : ℝ) : ℂ) • A₁ + (((x * δt) ^ 2
    / 2 : ℝ) : ℂ) • A₂ + (((x * δt) ^ 3 / 6 : ℝ) : ℂ) • A₃))) = fun x : ℝ => (w x : ℂ) • R (x * δt)
    + (((w x : ℂ) • A₀ + (((w x * x) * δt : ℝ) : ℂ) • A₁ + (((w x * x ^ 2) * (δt ^ 2 / 2) : ℝ) : ℂ)
    • A₂) + (((w x * x ^ 3) * (δt ^ 3 / 6) : ℝ) : ℂ) • A₃) := by
    funext x; ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; ring
  rw [hpt, intervalIntegral.integral_add hRx (((hi0.add hi1).add hi2).add hi3),
    intervalIntegral.integral_add ((hi0.add hi1).add hi2) hi3, intervalIntegral.integral_add
    (hi0.add hi1) hi2, intervalIntegral.integral_add hi0 hi1, intervalIntegral.integral_smul_const,
    intervalIntegral.integral_smul_const, intervalIntegral.integral_smul_const,
    intervalIntegral.integral_smul_const, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]

/-- **2-point Gauss–Legendre quadrature approximation of $A_1(\delta t)$** (Eq. (14),
`eq:Gauss-Legendre`, `main_arxiv.tex:489, 504`): for continuous $A(t)$ with a cubic Taylor expansion
around $t_n$ with $O(s^4)$ remainder,
$A_1(\delta t) - \frac{\delta t}{2}(A^1 + A^2) = O(\delta t^5)$. -/
theorem gaussLegendreA1_approx_isBigO {n : Type*} [Fintype n] {A : ℝ → Matrix n n ℂ}
    (hA : Continuous A) (t_n : ℝ) (A₀ A₁ A₂ A₃ : Matrix n n ℂ)
    (h_taylor : (fun s : ℝ => A (t_n + s) - (A₀ + (s : ℂ) • A₁ + ((s ^ 2 / 2 : ℝ) : ℂ) • A₂ +
      ((s ^ 3 / 6 : ℝ) : ℂ) • A₃)) =O[nhds 0] fun s : ℝ => s ^ 4) :
    (fun δt : ℝ => legendreMatrixCoeff A t_n δt 1 - gaussLegendreA1 A t_n δt) =O[nhds 0]
      fun δt : ℝ => δt ^ 5 := by
  let P : ℝ → Matrix n n ℂ := fun s => A₀ + (s : ℂ) • A₁ + ((s ^ 2 / 2 : ℝ) : ℂ) • A₂ +
    ((s ^ 3 / 6 : ℝ) : ℂ) • A₃
  let R : ℝ → Matrix n n ℂ := fun s => A (t_n + s) - P s
  have hR_cont : Continuous R := (hA.comp (by fun_prop)).sub (by fun_prop)
  have hR : R =O[nhds 0] fun s : ℝ => s ^ 4 := h_taylor
  refine isBigO_congr_left ((isBigO_scaled_unit_integral_pow hR
    (continuous_eval_poly (shiftedLegendrePoly 0))).sub (isBigO_real_const_smul_pow
    ((isBigO_comp_mul_pow hR gaussNode1).add (isBigO_comp_mul_pow hR gaussNode2))
    (1 / 2))) fun δt => ?_
  have hRP : ∀ s : ℝ, A (t_n + s) = R s + P s := fun s => by dsimp [R]; abel
  rw [legendreMatrixCoeff_def, gaussLegendreA1_def, gaussEval1_def, gaussEval2_def, Nat.sub_self]
  simp_rw [hRP]
  rw [integral_unit_taylor3 hR_cont (continuous_eval_poly _) A₀ A₁ A₂ A₃ δt,
    integral_zero_one_poly5 1 0 0 0 0 0 (fun _ => by rw [eP0]; ring),
    integral_zero_one_poly5 0 1 0 0 0 0 (fun _ => by rw [eP0]; ring),
    integral_zero_one_poly5 0 0 1 0 0 0 (fun _ => by rw [eP0]; ring),
    integral_zero_one_poly5 0 0 0 1 0 0 (fun _ => by rw [eP0]; ring)]
  have hsq : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num)
  ext i j
  simp only [P, gaussNode1_def, gaussNode2_def, Matrix.sub_apply, Matrix.add_apply,
    Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
  push_cast
  linear_combination -((((δt : ℂ) ^ 3 / 72) * A₂ i j + ((δt : ℂ) ^ 4 / 144) * A₃ i j)) * hsq

/-- **2-point Gauss–Legendre quadrature approximation of $A_2(\delta t)$** (Eq. (14),
`eq:Gauss-Legendre`, `main_arxiv.tex:489, 504`): for continuous $A(t)$ with a quadratic Taylor
expansion around $t_n$ with $O(s^3)$ remainder,
$A_2(\delta t) - \frac{\delta t \sqrt{3}}{2}(A^2 - A^1) = O(\delta t^4)$. -/
theorem gaussLegendreA2_approx_isBigO {n : Type*} [Fintype n] {A : ℝ → Matrix n n ℂ}
    (hA : Continuous A) (t_n : ℝ) (A₀ A₁ A₂ : Matrix n n ℂ)
    (h_taylor : (fun s : ℝ => A (t_n + s) - (A₀ + (s : ℂ) • A₁ + ((s ^ 2 / 2 : ℝ) : ℂ) • A₂))
      =O[nhds 0] fun s : ℝ => s ^ 3) :
    (fun δt : ℝ => legendreMatrixCoeff A t_n δt 2 - gaussLegendreA2 A t_n δt) =O[nhds 0]
      fun δt : ℝ => δt ^ 4 := by
  let P : ℝ → Matrix n n ℂ := fun s => A₀ + (s : ℂ) • A₁ + ((s ^ 2 / 2 : ℝ) : ℂ) • A₂ +
    ((s ^ 3 / 6 : ℝ) : ℂ) • 0
  let R : ℝ → Matrix n n ℂ := fun s => A (t_n + s) - P s
  have hR_cont : Continuous R := (hA.comp (by fun_prop)).sub (by fun_prop)
  have hR : R =O[nhds 0] fun s : ℝ => s ^ 3 := by simpa [R, P] using h_taylor
  refine isBigO_congr_left (((isBigO_scaled_unit_integral_pow hR (continuous_eval_poly
    (shiftedLegendrePoly 1))).const_smul_left (3 : ℂ)).sub (isBigO_real_const_smul_pow
    ((isBigO_comp_mul_pow hR gaussNode2).sub (isBigO_comp_mul_pow hR gaussNode1))
    (Real.sqrt 3 / 2))) fun δt => ?_
  have hRP : ∀ s : ℝ, A (t_n + s) = R s + P s := fun s => by dsimp [R]; abel
  rw [legendreMatrixCoeff_def, gaussLegendreA2_def, gaussEval1_def, gaussEval2_def,
    show 2 - 1 = 1 by rfl]
  simp_rw [hRP]
  rw [integral_unit_taylor3 hR_cont (continuous_eval_poly _) A₀ A₁ A₂ 0 δt,
    integral_zero_one_poly5 (-1) 2 0 0 0 0 (fun _ => by rw [eP1]; ring),
    integral_zero_one_poly5 0 (-1) 2 0 0 0 (fun _ => by rw [eP1]; ring),
    integral_zero_one_poly5 0 0 (-1) 2 0 0 (fun _ => by rw [eP1]; ring)]
  have hsq : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num)
  ext i j
  simp only [P, Pi.smul_apply, gaussNode1_def, gaussNode2_def, Matrix.sub_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.zero_apply, Complex.real_smul, smul_eq_mul]
  push_cast
  linear_combination -((((δt : ℂ) ^ 2 / 6) * A₁ i j + ((δt : ℂ) ^ 3 / 12) * A₂ i j)) * hsq

/-- Sharpness counterexample for Eq. (14) (`eq:Gauss-Legendre`, `main_arxiv.tex:489`):
for the smooth skew-Hermitian generator $A(t) = t^3 \cdot \mathrm{diag}(i, -i) \in
\mathfrak{u}_2(\mathbb{C})$, the difference between the exact Legendre coefficient $A_2(\delta t)$
and its 2-point Gauss–Legendre approximation equals $\frac{1}{30} \delta t^4 \cdot
\mathrm{diag}(i, -i)$, hence is $O(\delta t^4)$ and **not** $O(\delta t^5)$.
Proposition 2.2 nevertheless retains $O(\delta t^5)$ accuracy because $A_2$ enters only through
$[A_1, A_2]$ with $A_1 = O(\delta t)$. -/
theorem gaussLegendreA2_approx_not_isBigO_five :
    ∃ A : ℝ → Matrix (Fin 2) (Fin 2) ℂ,
      (∀ t : ℝ, IsQuadraticLieAlgebraElem 1 (A t)) ∧
      (∀ δt : ℝ, legendreMatrixCoeff A 0 δt 2 - gaussLegendreA2 A 0 δt =
        ((δt ^ 4 / 30 : ℝ) : ℂ) • Matrix.diagonal ![Complex.I, -Complex.I]) ∧
      ¬ ((fun δt : ℝ => legendreMatrixCoeff A 0 δt 2 - gaussLegendreA2 A 0 δt) =O[nhds 0]
          fun δt : ℝ => δt ^ 5) := by
  let M : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![Complex.I, -Complex.I]
  let A : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun t => ((t ^ 3 : ℝ) : ℂ) • M
  have hdiff : ∀ δt : ℝ, legendreMatrixCoeff A 0 δt 2 - gaussLegendreA2 A 0 δt =
      ((δt ^ 4 / 30 : ℝ) : ℂ) • M := fun δt => by
    rw [legendreMatrixCoeff_def, gaussLegendreA2_def, gaussEval1_def, gaussEval2_def,
      show 2 - 1 = 1 by rfl]
    have hpt : (fun x : ℝ => (((shiftedLegendrePoly 1).eval x : ℝ) : ℂ) • A (0 + x * δt)) =
        fun x : ℝ => (((2 * x - 1) * (x * δt) ^ 3 : ℝ) : ℂ) • M := by
      funext x
      simp only [A, eP1, zero_add, smul_smul]
      congr 1; push_cast; ring
    rw [hpt, intervalIntegral.integral_smul_const, intervalIntegral.integral_ofReal]
    have hint : (∫ x in (0 : ℝ)..1, (2 * x - 1) * (x * δt) ^ 3) = (3 / 20 : ℝ) * δt ^ 3 := by
      rw [integral_zero_one_poly5 0 0 0 (-δt ^ 3) (2 * δt ^ 3) 0 (fun _ => by ring)]; ring
    rw [hint]
    have hsq : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num)
    have hsq4 : (Real.sqrt 3 : ℂ) ^ 4 = 9 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq]; norm_num
    ext i j
    simp only [A, gaussNode1_def, gaussNode2_def, zero_add, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul]
    push_cast
    linear_combination -((1 / 8 : ℂ) * (δt : ℂ) ^ 4 * M i j) * hsq -
      ((1 / 216 : ℂ) * (δt : ℂ) ^ 4 * M i j) * hsq4
  refine ⟨A, fun t => ?_, hdiff, fun hO => ?_⟩
  · rw [isQuadraticLieAlgebraElem_iff]; ext i j
    fin_cases i <;> fin_cases j <;> simp [A, M, Matrix.diagonal, Matrix.conjTranspose_apply]
  · rcases exists_norm_le_near_zero_of_isBigO_pow hO with ⟨C, hC, r, hr, _, hb⟩
    let δt : ℝ := min r (1 / (60 * C))
    have hδt_pos : 0 < δt := lt_min hr (by positivity)
    have hδt_le_r : |δt| ≤ r := by rw [abs_of_pos hδt_pos]; exact min_le_left _ _
    have hδt_le_C : δt ≤ 1 / (60 * C) := min_le_right _ _
    have hle := hb δt hδt_le_r
    rw [hdiff δt, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδt_pos,
      abs_of_pos (by positivity : 0 < δt ^ 4 / 30)] at hle
    have hM_ge : (1 : ℝ) ≤ ‖M‖ := by
      have h2 := Matrix.linfty_opNorm_def M
      have hrow : ∑ j : Fin 2, ‖M 0 j‖ = 1 := by
        simp [Fin.sum_univ_two, M]
      rw [h2]
      calc (1 : ℝ) = ∑ j : Fin 2, ‖M 0 j‖ := hrow.symm
        _ ≤ Finset.univ.sup (fun i : Fin 2 => (∑ j : Fin 2, ‖M i j‖₊ : NNReal)) := by
            have := Finset.le_sup (f := fun i : Fin 2 => ∑ j : Fin 2, ‖M i j‖₊)
              (Finset.mem_univ (0 : Fin 2))
            exact_mod_cast this
    have h1 : δt ^ 4 / 30 ≤ C * δt ^ 5 :=
      (le_mul_of_one_le_right (by positivity) hM_ge).trans hle
    have h2 : δt ^ 4 * (1 / 30 - C * δt) ≤ 0 := by
      linarith [show C * δt ^ 5 = δt ^ 4 * (C * δt) by ring]
    have h3 : 0 < 1 / 30 - C * δt := by
      have hmul : C * δt ≤ C * (1 / (60 * C)) := mul_le_mul_of_nonneg_left hδt_le_C hC.le
      have hsimp : C * (1 / (60 * C)) = 1 / 60 := by field_simp
      linarith
    have h4 : 0 < δt ^ 4 * (1 / 30 - C * δt) := mul_pos (pow_pos hδt_pos 4) h3
    linarith

private lemma isBigO_div_pow {n : Type*} [Fintype n] (M : Matrix n n ℂ) (d : ℝ) (m : ℕ) :
    (fun t : ℝ => ((t ^ m / d : ℝ) : ℂ) • M) =O[nhds 0] fun t : ℝ => t ^ m := by
  simpa [div_eq_inv_mul] using isBigO_const_pow M d⁻¹ m

private lemma isBigO_integral_sub_taylor3 {n : Type*} [Fintype n] {F : ℝ → Matrix n n ℂ} {m : ℕ}
    (hF : Continuous F) (M₀ M₁ M₂ M₃ : Matrix n n ℂ)
    (hFG : (fun s : ℝ => F s - (M₀ + (s : ℂ) • M₁ + ((s ^ 2 / 2 : ℝ) : ℂ) • M₂ +
      ((s ^ 3 / 6 : ℝ) : ℂ) • M₃)) =O[nhds 0] fun s : ℝ => s ^ m) :
    (fun t : ℝ => (∫ s in (0 : ℝ)..t, F s) - ((t : ℂ) • M₀ + ((t ^ 2 / 2 : ℝ) : ℂ) • M₁ +
      ((t ^ 3 / 6 : ℝ) : ℂ) • M₂ + ((t ^ 4 / 24 : ℝ) : ℂ) • M₃)) =O[nhds 0]
      fun t : ℝ => t ^ (m + 1) := by
  let P : ℝ → Matrix n n ℂ := fun s => M₀ + (s : ℂ) • M₁ + ((s ^ 2 / 2 : ℝ) : ℂ) • M₂ + ((s ^ 3 / 6
    : ℝ) : ℂ) • M₃
  have hsmul : ∀ (c : ℝ) (M : Matrix n n ℂ), (c : ℂ) • M = c • M :=
    fun c M => by ext; simp [Complex.real_smul]
  refine isBigO_congr_left (isBigO_intervalIntegral_pow hFG) fun t => ?_
  have hQ : (∫ s in (0 : ℝ)..t, P s) = (t : ℂ) • M₀ + ((t ^ 2 / 2 : ℝ) : ℂ) • M₁ + ((t ^ 3 / 6 : ℝ)
    : ℂ) • M₂ + ((t ^ 4 / 24 : ℝ) : ℂ) • M₃ := by
    simpa only [P, hsmul] using integral_zero_to_taylor3_smul M₀ M₁ M₂ M₃ t
  rw [← hQ, ← intervalIntegral.integral_sub (hF.intervalIntegrable 0 t) ((by fun_prop : Continuous
    P).intervalIntegrable 0 t)]

private lemma isBigO_matrixCommutator_approx {n : Type*} [Fintype n] {X X₀ Y Y₀ : ℝ → Matrix n n ℂ}
    {j₁ k₁ j₂ k₂ m : ℕ} (hX : (fun s : ℝ => X s - X₀ s) =O[nhds 0] fun s : ℝ => s ^ j₁)
    (hX₀ : X₀ =O[nhds 0] fun s : ℝ => s ^ k₁)
    (hY : (fun s : ℝ => Y s - Y₀ s) =O[nhds 0] fun s : ℝ => s ^ j₂)
    (hY_ord : Y =O[nhds 0] fun s : ℝ => s ^ k₂) (hm1 : m ≤ j₁ + k₂) (hm2 : m ≤ k₁ + j₂) :
    (fun s : ℝ => matrixCommutator (X s) (Y s) - matrixCommutator (X₀ s) (Y₀ s)) =O[nhds 0]
      fun s : ℝ => s ^ m :=
  isBigO_congr_left ((isBigO_pow_le hm1 (isBigO_matrixCommutator_pow hX hY_ord)).add (isBigO_pow_le
    hm2 (isBigO_matrixCommutator_pow hX₀ hY))) fun s => by
    simp only [matrixCommutator_apply, Matrix.sub_mul, Matrix.mul_sub]; abel

private lemma isBigO_triple_mul_approx {n : Type*} [Fintype n] {X X₀ Y Y₀ : ℝ → Matrix n n ℂ}
    {j₁ k₁ j₂ k₂ m : ℕ} (hX : (fun s : ℝ => X s - X₀ s) =O[nhds 0] fun s : ℝ => s ^ j₁)
    (hX_ord : X =O[nhds 0] fun s : ℝ => s ^ k₁) (hX₀ : X₀ =O[nhds 0] fun s : ℝ => s ^ k₁)
    (hY : (fun s : ℝ => Y s - Y₀ s) =O[nhds 0] fun s : ℝ => s ^ j₂)
    (hY_ord : Y =O[nhds 0] fun s : ℝ => s ^ k₂) (hY₀ : Y₀ =O[nhds 0] fun s : ℝ => s ^ k₂)
    (hm1 : m ≤ j₁ + k₂ + k₁) (hm2 : m ≤ k₁ + j₂ + k₁) :
    (fun s : ℝ => X s * Y s * X s - X₀ s * Y₀ s * X₀ s) =O[nhds 0] fun s : ℝ => s ^ m :=
  isBigO_congr_left (((isBigO_pow_le hm1 (isBigO_matrix_mul_pow (isBigO_matrix_mul_pow hX hY_ord)
    hX_ord)).add (isBigO_pow_le hm2 (isBigO_matrix_mul_pow (isBigO_matrix_mul_pow hX₀ hY)
    hX_ord))).add (isBigO_pow_le (by omega : m ≤ k₁ + k₂ + j₁) (isBigO_matrix_mul_pow
    (isBigO_matrix_mul_pow hX₀ hY₀) hX))) fun s => by
    simp only [Matrix.sub_mul, Matrix.mul_sub]; abel

/-- Asymptotic order $A_2(\delta t) = O(\delta t^2)$ from a quadratic Taylor expansion. -/
theorem legendreMatrixCoeff_two_isBigO_of_taylor {n : Type*} [Fintype n] {A : ℝ → Matrix n n ℂ}
    (hA : Continuous A) (t_n : ℝ) (A₀ A₁ A₂ : Matrix n n ℂ)
    (h_taylor : (fun s : ℝ => A (t_n + s) - (A₀ + (s : ℂ) • A₁ + ((s ^ 2 / 2 : ℝ) : ℂ) • A₂))
      =O[nhds 0] fun s : ℝ => s ^ 3) :
    (fun δt : ℝ => legendreMatrixCoeff A t_n δt 2) =O[nhds 0] fun δt : ℝ => δt ^ 2 := by
  have h0 : A t_n = A₀ := by
    rcases exists_norm_le_near_zero_of_isBigO_pow h_taylor with ⟨C, _, r, hr, _, hb⟩
    exact sub_eq_zero.mp (by simpa using hb 0 (by simp [hr.le]))
  have hBA0 : (fun s : ℝ => A (t_n + s) - A t_n) =O[nhds 0] fun s : ℝ => s ^ 1 := isBigO_congr_left
    (((isBigO_pow_le (by omega) h_taylor).add (isBigO_div_pow A₁ 1 1)).add (isBigO_pow_le (by omega)
    (isBigO_div_pow A₂ 2 2))) fun s => by rw [h0]; simp only [pow_one, div_one]; abel
  exact legendreMatrixCoeff_two_isBigO hA t_n hBA0

private lemma cayleyMagnus_sub_cmtGenerator_isBigO_local {n : Type*} [Fintype n] [DecidableEq n]
    {B Ω : ℝ → Matrix n n ℂ} (hB : Continuous B) {r : ℝ} (hr : 0 < r)
    (hΩ_cont : ContinuousOn Ω (Set.Icc (-r) r))
    (hΩ : ∀ t : ℝ, |t| ≤ r → Ω t = ∫ ξ in (0 : ℝ)..t, cayleyOdeRhs (B ξ) (Ω ξ))
    (A₀ A₁ A₂ : Matrix n n ℂ)
    (h_taylor : (fun s : ℝ => B s - (A₀ + (s : ℂ) • A₁ + ((s ^ 2 / 2 : ℝ) : ℂ) • A₂))
      =O[nhds 0] fun s : ℝ => s ^ 3) :
    (fun δt : ℝ => Ω δt - cmtGenerator (legendreMatrixCoeff B 0 δt 1)
      (legendreMatrixCoeff B 0 δt 2)) =O[nhds 0] fun δt : ℝ => δt ^ 5 := by
  let P₁ : ℝ → Matrix n n ℂ := fun s => A₀ + (s : ℂ) • A₁
  let P₂ : ℝ → Matrix n n ℂ := fun s => P₁ s + ((s ^ 2 / 2 : ℝ) : ℂ) • A₂
  let Q₁₁ : ℝ → Matrix n n ℂ := fun t => (t : ℂ) • A₀ + ((t ^ 2 / 2 : ℝ) : ℂ) • A₁
  let Q₁ : ℝ → Matrix n n ℂ := fun t => Q₁₁ t + ((t ^ 3 / 6 : ℝ) : ℂ) • A₂
  let Q₂₁ : ℝ → Matrix n n ℂ := fun t => ((t ^ 3 / -12 : ℝ) : ℂ) • matrixCommutator A₀ A₁
  let Q₂ : ℝ → Matrix n n ℂ := fun t => Q₂₁ t + ((t ^ 4 / -24 : ℝ) : ℂ) • matrixCommutator A₀ A₂
  let M₃ : Matrix n n ℂ := A₀ ^ 2 * A₁ + A₀ * A₁ * A₀ + A₁ * A₀ ^ 2
  let Q₃₁ : ℝ → Matrix n n ℂ := fun t => ((t ^ 3 / -12 : ℝ) : ℂ) • A₀ ^ 3
  let Q₃ : ℝ → Matrix n n ℂ := fun t => Q₃₁ t + ((t ^ 4 / -24 : ℝ) : ℂ) • M₃
  let QA₂ : ℝ → Matrix n n ℂ := fun t => ((t ^ 2 / 2 : ℝ) : ℂ) • A₁ + ((t ^ 3 / 4 : ℝ) : ℂ) • A₂
  have hB0 : B =O[nhds 0] fun s : ℝ => s ^ 0 := isBigO_continuousAt_zero hB.continuousAt
  have hP1_0 : P₁ =O[nhds 0] fun s : ℝ => s ^ 0 :=
    isBigO_continuousAt_zero (by fun_prop : Continuous P₁).continuousAt
  have hBP1 : (fun s : ℝ => B s - P₁ s) =O[nhds 0] fun s : ℝ => s ^ 2 := isBigO_congr_left
    ((isBigO_pow_le (by omega) h_taylor).add (isBigO_div_pow A₂ 2 2))
    fun s => by dsimp [P₁, P₂]; abel
  have hBA0 : (fun s : ℝ => B s - A₀) =O[nhds 0] fun s : ℝ => s ^ 1 := isBigO_congr_left
    ((isBigO_pow_le (by omega) hBP1).add (isBigO_div_pow A₁ 1 1))
    fun s => by dsimp [P₁]; simp only [pow_one, div_one]; abel
  have h0_A0 : (fun t : ℝ => (t : ℂ) • A₀) =O[nhds 0] fun s : ℝ => s ^ 1 := by
    simpa using isBigO_div_pow A₀ 1 1
  have hQ11_1 : Q₁₁ =O[nhds 0] fun s : ℝ => s ^ 1 :=
    h0_A0.add (isBigO_pow_le (by omega) (isBigO_div_pow A₁ 2 2))
  have hQ1_1 : Q₁ =O[nhds 0] fun s : ℝ => s ^ 1 :=
    hQ11_1.add (isBigO_pow_le (by omega) (isBigO_div_pow A₂ 6 3))
  have hΩ1_1 : cayleyMagnusTerm B 1 =O[nhds 0] fun s : ℝ => s ^ 1 := cayleyMagnusTerm_isBigO hB 1
  have hΩ1_Q1 : (fun t : ℝ => cayleyMagnusTerm B 1 t - Q₁ t) =O[nhds 0] fun t : ℝ => t ^ 4 := by
    simpa [cayleyMagnusTerm_one, Q₁, Q₁₁] using
      isBigO_integral_sub_taylor3 hB A₀ A₁ A₂ 0 (m := 3) (by simpa [P₂, P₁] using h_taylor)
  have hΩ1_Q11 : (fun t : ℝ => cayleyMagnusTerm B 1 t - Q₁₁ t) =O[nhds 0] fun t : ℝ => t ^ 3 :=
    isBigO_congr_left ((isBigO_pow_le (by omega) hΩ1_Q1).add (isBigO_div_pow A₂ 6 3))
      fun t => by dsimp [Q₁, Q₁₁]; abel
  have hΩ2_Q2 : (fun t : ℝ => cayleyMagnusTerm B 2 t - Q₂ t) =O[nhds 0] fun t : ℝ => t ^ 5 := by
    have hcomm : (fun s : ℝ => matrixCommutator (cayleyMagnusTerm B 1 s) (B s) - (0 + (s : ℂ) • 0 +
      ((s ^ 2 / 2 : ℝ) : ℂ) • matrixCommutator A₀ A₁ + ((s ^ 3 / 6 : ℝ) : ℂ) • ((2 : ℂ) •
      matrixCommutator A₀ A₂))) =O[nhds 0] fun s : ℝ => s ^ 4 := isBigO_congr_left
      ((isBigO_matrixCommutator_approx hΩ1_Q1 hQ1_1 h_taylor hB0 (m := 4) (by omega) (by omega)).add
      (isBigO_div_pow (matrixCommutator A₁ A₂) 12 4)) fun s => by
        simp only [Q₁, Q₁₁, matrixCommutator_apply, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
          Matrix.mul_smul, smul_add, smul_sub, smul_smul]; ext i j
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply,
          smul_eq_mul]; push_cast; ring
    refine isBigO_congr_left ((isBigO_integral_sub_taylor3
      (continuous_comm (continuous_cayleyMagnusTerm hB 1) hB) 0 0 (matrixCommutator A₀ A₁)
      ((2 : ℂ) • matrixCommutator A₀ A₂) hcomm).const_smul_left (-(2⁻¹ : ℂ))) fun t => ?_
    rw [cayleyMagnusTerm_two]; ext i j; simp only [Q₂, Q₂₁, Pi.smul_apply, Matrix.sub_apply,
      Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]; push_cast; ring
  have hQ21_3 : Q₂₁ =O[nhds 0] fun s : ℝ => s ^ 3 := isBigO_div_pow (matrixCommutator A₀ A₁) (-12) 3
  have hΩ2_Q21 : (fun t : ℝ => cayleyMagnusTerm B 2 t - Q₂₁ t) =O[nhds 0] fun t : ℝ => t ^ 4 :=
    isBigO_congr_left ((isBigO_pow_le (by omega) hΩ2_Q2).add
      (isBigO_div_pow (matrixCommutator A₀ A₂) (-24) 4)) fun t => by dsimp [Q₂, Q₂₁]; abel
  have hΩ2_3 : cayleyMagnusTerm B 2 =O[nhds 0] fun s : ℝ => s ^ 3 :=
    isBigO_congr_left ((isBigO_pow_le (by omega) hΩ2_Q21).add hQ21_3) fun s => by abel
  have hA2_QA2 : (fun t : ℝ => legendreMatrixCoeff B 0 t 2 - QA₂ t) =O[nhds 0] fun t : ℝ => t ^ 4 :=
    by
    let R : ℝ → Matrix n n ℂ := fun s => B s - (P₂ s + ((s ^ 3 / 6 : ℝ) : ℂ) • 0)
    have hR_cont : Continuous R := hB.sub (by fun_prop)
    refine isBigO_congr_left ((isBigO_scaled_unit_integral_pow
      (by simpa [R, P₂, P₁] using h_taylor : R =O[nhds 0] fun s : ℝ => s ^ 3)
      (continuous_eval_poly (shiftedLegendrePoly 1))).const_smul_left (3 : ℂ)) fun t => ?_
    have hRP : ∀ s : ℝ, B (0 + s) = R s + (A₀ + (s : ℂ) • A₁ + ((s ^ 2 / 2 : ℝ) : ℂ) • A₂ +
        ((s ^ 3 / 6 : ℝ) : ℂ) • 0) := fun s => by dsimp [R, P₂, P₁]; simp
    rw [legendreMatrixCoeff_def, show 2 - 1 = 1 by rfl]; simp_rw [hRP]
    rw [integral_unit_taylor3 hR_cont (continuous_eval_poly _) A₀ A₁ A₂ 0 t,
      integral_zero_one_poly5 (-1) 2 0 0 0 0 (fun _ => by rw [eP1]; ring),
      integral_zero_one_poly5 0 (-1) 2 0 0 0 (fun _ => by rw [eP1]; ring),
      integral_zero_one_poly5 0 0 (-1) 2 0 0 (fun _ => by rw [eP1]; ring)]
    ext i j; simp only [QA₂, Pi.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.zero_apply, smul_eq_mul]; push_cast; ring
  have hL2_Q2 : (fun t : ℝ => -(6⁻¹ : ℂ) • matrixCommutator (cayleyMagnusTerm B 1 t)
    (legendreMatrixCoeff B 0 t 2) - Q₂ t) =O[nhds 0] fun t : ℝ => t ^ 5 := isBigO_congr_left
    (((isBigO_matrixCommutator_approx hΩ1_Q11 hQ11_1 hA2_QA2
      (legendreMatrixCoeff_two_isBigO_of_taylor hB 0 A₀ A₁ A₂ (by simpa using h_taylor)) (m := 5)
      (by omega) (by omega)).const_smul_left (-(6⁻¹ : ℂ))).add
      (isBigO_div_pow (matrixCommutator A₁ A₂) (-48) 5)) fun t => by
      simp only [Q₁₁, QA₂, Q₂, Q₂₁, Pi.smul_apply, matrixCommutator_apply, Matrix.add_mul,
        Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_sub, smul_smul]; ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      push_cast; ring
  have hL3_Q3 : (fun t : ℝ => -(12⁻¹ : ℂ) • cayleyMagnusTerm B 1 t ^ 3 - Q₃ t) =O[nhds 0] fun t : ℝ
    => t ^ 5 := isBigO_congr_left (((isBigO_triple_mul_approx hΩ1_Q11 hΩ1_1 hQ11_1 hΩ1_Q11 hΩ1_1
    hQ11_1 (m := 5) (by omega) (by omega)).const_smul_left (-(12⁻¹ : ℂ))).add ((isBigO_div_pow (A₀ *
    A₁ ^ 2 + A₁ * A₀ * A₁ + A₁ ^ 2 * A₀) (-48) 5).add (isBigO_pow_le (by omega) (isBigO_div_pow
    (A₁ ^ 3) (-96) 6)))) fun t => by
      simp only [Q₁₁, Q₃, Q₃₁, M₃, Pi.smul_apply, pow_three, pow_two, Matrix.add_mul,
        Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul, Matrix.mul_assoc]
      ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      push_cast; ring
  have hΩ3_Q3 : (fun t : ℝ => cayleyMagnusTerm B 3 t - Q₃ t) =O[nhds 0] fun t : ℝ => t ^ 5 := by
    let F₃ : ℝ → Matrix n n ℂ := fun s => -(2⁻¹ : ℂ) • matrixCommutator (cayleyMagnusTerm B 2 s) (B
      s) - (4⁻¹ : ℂ) • (cayleyMagnusTerm B 1 s * B s * cayleyMagnusTerm B 1 s)
    have hc2 := continuous_comm (continuous_cayleyMagnusTerm hB 2) hB
    have hc1 := ((continuous_cayleyMagnusTerm hB 1).mul hB).mul (continuous_cayleyMagnusTerm hB 1)
    have hF3_cont : Continuous F₃ := (hc2.const_smul (-(2⁻¹ : ℂ))).sub (hc1.const_smul (4⁻¹ : ℂ))
    have hF3_taylor : (fun s : ℝ => F₃ s - (0 + (s : ℂ) • 0 + ((s ^ 2 / 2 : ℝ) : ℂ) • (-(2⁻¹ : ℂ) •
      A₀ ^ 3) + ((s ^ 3 / 6 : ℝ) : ℂ) • (-M₃))) =O[nhds 0] fun s : ℝ => s ^ 4 := isBigO_congr_left
      ((((isBigO_matrixCommutator_approx hΩ2_Q21 hQ21_3 hBA0 hB0 (m := 4) (by omega)
        (by omega)).const_smul_left (-(2⁻¹ : ℂ))).sub ((isBigO_triple_mul_approx hΩ1_Q11 hΩ1_1
        hQ11_1 hBP1 hB0 hP1_0 (m := 4) (by omega) (by omega)).const_smul_left (4⁻¹ : ℂ))).add
        (((isBigO_div_pow (A₀ * A₁ ^ 2 + A₁ ^ 2 * A₀) (-8) 4).add (isBigO_div_pow (A₁ * A₀ * A₁)
        (-16) 4)).add (isBigO_pow_le (by omega) (isBigO_div_pow (A₁ ^ 3) (-16) 5)))) fun s => by
          simp only [F₃, Q₂₁, Q₁₁, P₁, M₃, Pi.smul_apply, matrixCommutator_apply, pow_three,
            pow_two, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
            Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_sub, smul_smul, neg_smul,
            Matrix.mul_assoc]; ext i j
          simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
            Matrix.zero_apply, smul_eq_mul]; push_cast; ring
    refine isBigO_congr_left
      (isBigO_integral_sub_taylor3 hF3_cont 0 0 (-(2⁻¹ : ℂ) • A₀ ^ 3) (-M₃) hF3_taylor) fun t => ?_
    have h3 := cayleyMagnusTerm_add_three B 0 t
    simp only [Nat.zero_add, Finset.Icc_self, Finset.sum_singleton, Nat.reduceSub] at h3
    have hi1 : IntervalIntegrable (fun s => -(2⁻¹ : ℂ) • matrixCommutator (cayleyMagnusTerm B 2 s)
        (B s)) volume 0 t := (hc2.const_smul (-(2⁻¹ : ℂ))).intervalIntegrable 0 t
    have hi2 : IntervalIntegrable (fun s => (4⁻¹ : ℂ) • (cayleyMagnusTerm B 1 s * B s *
        cayleyMagnusTerm B 1 s)) volume 0 t := (hc1.const_smul (4⁻¹ : ℂ)).intervalIntegrable 0 t
    rw [h3, ← intervalIntegral.integral_smul, ← intervalIntegral.integral_smul,
      ← intervalIntegral.integral_sub hi1 hi2]
    congr 1; dsimp only [Q₃, Q₃₁]; ext i j; simp only [Matrix.add_apply, Matrix.neg_apply,
      Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]; push_cast; ring
  have hΩ4_5 : cayleyMagnusTerm B 4 =O[nhds 0] fun t : ℝ => t ^ 5 := by
    have hΩ3_Q31 : (fun t : ℝ => cayleyMagnusTerm B 3 t - Q₃₁ t) =O[nhds 0] fun t : ℝ => t ^ 4 :=
      isBigO_congr_left ((isBigO_pow_le (by omega) hΩ3_Q3).add (isBigO_div_pow M₃ (-24) 4))
        fun t => by dsimp [Q₃, Q₃₁]; abel
    have hc4 := isBigO_matrixCommutator_approx hΩ3_Q31 (isBigO_div_pow (A₀ ^ 3) (-12) 3) hBA0 hB0
      (m := 4) (by omega) (by omega)
    have hcomm0 : ∀ s : ℝ, matrixCommutator (Q₃₁ s) A₀ = 0 := fun s => by
      dsimp [Q₃₁]; rw [matrixCommutator_apply, Matrix.smul_mul, Matrix.mul_smul, ← pow_succ,
        ← pow_succ', sub_self]
    simp only [hcomm0, sub_zero] at hc4
    have hm1 := isBigO_matrix_mul_pow (isBigO_matrix_mul_pow hΩ2_3 hB0) hΩ1_1
    have hm2 := isBigO_matrix_mul_pow (isBigO_matrix_mul_pow hΩ1_1 hB0) hΩ2_3
    refine isBigO_congr_left (((isBigO_intervalIntegral_pow hc4).const_smul_left (-(2⁻¹ : ℂ))).sub
      (((isBigO_intervalIntegral_pow hm1).add (isBigO_intervalIntegral_pow hm2)).const_smul_left
        (4⁻¹ : ℂ))) fun t => ?_
    simpa [finset_Icc_one_two] using cayleyMagnusTerm_add_three B 1 t
  refine isBigO_congr_left ((((lemma_two_cayleyMagnusTrunc_isBigO_local hB hr hΩ_cont hΩ 4).add
    hΩ4_5).add (hΩ2_Q2.sub hL2_Q2)).add (hΩ3_Q3.sub hL3_Q3)) fun t => ?_
  have htr : cayleyMagnusTrunc B 4 t = cayleyMagnusTerm B 1 t + cayleyMagnusTerm B 2 t +
    cayleyMagnusTerm B 3 t + cayleyMagnusTerm B 4 t := by
    rw [cayleyMagnusTrunc_succ B 3 t, cayleyMagnusTrunc_succ B 2 t, cayleyMagnusTrunc_succ B 1 t,
      cayleyMagnusTrunc_succ B 0 t,
      show cayleyMagnusTrunc B 0 t = 0 by simp [cayleyMagnusTrunc_def], zero_add]
  rw [cmtGenerator_def, legendreMatrixCoeff_one_eq_cayleyMagnusTerm_one, htr]; module

/-- **Proposition 2.1 (Eq. (13), fourth-order Cayley–Magnus–Legendre approximation)** (`prop:1`,
`eq:true-approx`, `main_arxiv.tex:453–472`): for any continuous $A(t)$ with a quadratic Taylor
expansion around $0$ with $O(s^3)$ remainder and any local continuous solution $\Omega(t)$ of the
Cayley ODE integral equation on $[-r, r]$ ($r > 0$) with $\Omega(0) = 0$, both the exact integral
evaluation `cayleyMagnusLegendre3` and the printed formula `cayleyMagnusLegendre3PaperDisplay`
yield $\Omega(\delta t) = \Omega_1(\delta t) + \Omega_2^{[2]}(\delta t) + \Omega_3^{[2]}(\delta t)
+ O(\delta t^4)$ (in fact $O(\delta t^5)$). -/
theorem prop_one_cayleyMagnus_approx_isBigO {n : Type*} [Fintype n] [DecidableEq n]
    {A Ω : ℝ → Matrix n n ℂ} (hA : Continuous A) {r : ℝ} (hr : 0 < r)
    (hΩ_cont : ContinuousOn Ω (Set.Icc (-r) r))
    (hΩ : ∀ t : ℝ, |t| ≤ r → Ω t = ∫ ξ in (0 : ℝ)..t, cayleyOdeRhs (A ξ) (Ω ξ))
    (A₀ A₁ A₂ : Matrix n n ℂ)
    (h_taylor : (fun s : ℝ => A s - (A₀ + (s : ℂ) • A₁ + ((s ^ 2 / 2 : ℝ) : ℂ) • A₂))
      =O[nhds 0] fun s : ℝ => s ^ 3) :
    ((fun δt : ℝ => Ω δt - (cayleyMagnusTerm A 1 δt +
        cayleyMagnusLegendre2 (legendreMatrixCoeff A 0 δt) 2 +
        cayleyMagnusLegendre3 (legendreMatrixCoeff A 0 δt) 2)) =O[nhds 0]
      fun δt : ℝ => δt ^ 4) ∧
    ((fun δt : ℝ => Ω δt - (cayleyMagnusTerm A 1 δt +
        cayleyMagnusLegendre2 (legendreMatrixCoeff A 0 δt) 2 +
        cayleyMagnusLegendre3PaperDisplay (legendreMatrixCoeff A 0 δt 1)
          (legendreMatrixCoeff A 0 δt 2))) =O[nhds 0]
      fun δt : ℝ => δt ^ 4) := by
  have hcmt := cayleyMagnus_sub_cmtGenerator_isBigO_local hA hr hΩ_cont hΩ A₀ A₁ A₂ h_taylor
  have hA1 := legendreMatrixCoeff_one_isBigO hA 0
  have hA2 := legendreMatrixCoeff_two_isBigO_of_taylor hA 0 A₀ A₁ A₂ (by simpa using h_taylor)
  have hA2_sq : (fun δt : ℝ => legendreMatrixCoeff A 0 δt 2 ^ 2) =O[nhds 0]
      fun δt : ℝ => δt ^ 4 := by simpa [pow_two] using isBigO_matrix_mul_pow hA2 hA2
  have hrem := (((isBigO_matrix_mul_pow hA1 hA2_sq).const_smul_left (60⁻¹ : ℂ)).sub
    ((isBigO_matrix_mul_pow (isBigO_matrix_mul_pow hA2 hA1) hA2).const_smul_left (30⁻¹ : ℂ))).add
    ((isBigO_matrix_mul_pow hA2_sq hA1).const_smul_left (60⁻¹ : ℂ))
  have h1 : (fun δt : ℝ => Ω δt - (cayleyMagnusTerm A 1 δt + cayleyMagnusLegendre2
    (legendreMatrixCoeff A 0 δt) 2 + cayleyMagnusLegendre3 (legendreMatrixCoeff A 0 δt) 2)) =O[nhds
    0] fun δt : ℝ => δt ^ 5 := isBigO_congr_left (hcmt.sub hrem) fun δt => by
      dsimp only [Pi.smul_apply]
      rw [prop_one_cayleyMagnusLegendre2, prop_one_cayleyMagnusLegendre3_eq_explicit,
        cayleyMagnusLegendre3Explicit_def, cmtGenerator_def,
        legendreMatrixCoeff_one_eq_cayleyMagnusTerm_one]
      module
  have h2 : (fun δt : ℝ => Ω δt - (cayleyMagnusTerm A 1 δt + cayleyMagnusLegendre2
    (legendreMatrixCoeff A 0 δt) 2 + cayleyMagnusLegendre3PaperDisplay (legendreMatrixCoeff A 0 δt
    1) (legendreMatrixCoeff A 0 δt 2))) =O[nhds 0] fun δt : ℝ => δt ^ 5 := by
    have hA2_3 := isBigO_pow_le (by omega : 5 ≤ 4 + 2) ((isBigO_matrix_mul_pow hA2_sq
      hA2).const_smul_left (120⁻¹ : ℂ))
    refine isBigO_congr_left (h1.add hA2_3) fun δt => ?_
    dsimp only [Pi.smul_apply]
    have hsub := sub_eq_iff_eq_add.mp (cayleyMagnusLegendre3PaperDisplay_sub_explicit
      (legendreMatrixCoeff A 0 δt 1) (legendreMatrixCoeff A 0 δt 2))
    rw [prop_one_cayleyMagnusLegendre3_eq_explicit, hsub, pow_three, pow_two, Matrix.mul_assoc]
    module
  exact ⟨isBigO_pow_le (by omega) h1, isBigO_pow_le (by omega) h2⟩

/-- **Proposition 2.2 (local neighborhood form, Eq. (15))** (`prop:2`, `eq:simplify-approx`,
`main_arxiv.tex:494–519`): if $\Omega$ is continuous on $[-r, r]$ ($r > 0$) and solves the local
Cayley ODE integral equation for $|t| \le r$, then
$\Omega(\delta t) = A_1 - \frac{1}{6}[A_1, A_2] - \frac{1}{12}A_1^3 + O(\delta t^5)$ with the
2-point Gauss–Legendre approximations $A_1, A_2$ of Eq. (14). -/
theorem prop_two_cmtGenerator_approx_isBigO_local {n : Type*} [Fintype n] [DecidableEq n]
    {A Ω : ℝ → Matrix n n ℂ} (hA : Continuous A) (t_n : ℝ) {r : ℝ} (hr : 0 < r)
    (hΩ_cont : ContinuousOn Ω (Set.Icc (-r) r))
    (hΩ : ∀ δt : ℝ, |δt| ≤ r → Ω δt = ∫ ξ in (0 : ℝ)..δt, cayleyOdeRhs (A (t_n + ξ)) (Ω ξ))
    (A₀ A₁ A₂ A₃ : Matrix n n ℂ)
    (h_taylor : (fun s : ℝ => A (t_n + s) - (A₀ + (s : ℂ) • A₁ + ((s ^ 2 / 2 : ℝ) : ℂ) • A₂ +
      ((s ^ 3 / 6 : ℝ) : ℂ) • A₃)) =O[nhds 0] fun s : ℝ => s ^ 4) :
    (fun δt : ℝ => Ω δt - cmtGenerator (gaussLegendreA1 A t_n δt) (gaussLegendreA2 A t_n δt))
      =O[nhds 0] fun δt : ℝ => δt ^ 5 := by
  let B : ℝ → Matrix n n ℂ := fun s => A (t_n + s)
  have hB : Continuous B := hA.comp (by fun_prop)
  have h_taylor2 : (fun s : ℝ => B s - (A₀ + (s : ℂ) • A₁ + ((s ^ 2 / 2 : ℝ) : ℂ) • A₂)) =O[nhds 0]
      fun s : ℝ => s ^ 3 := isBigO_congr_left ((isBigO_pow_le (by omega) h_taylor).add
    (isBigO_div_pow A₃ 6 3)) fun s => by dsimp [B]; abel
  have hcmt := cayleyMagnus_sub_cmtGenerator_isBigO_local hB hr hΩ_cont hΩ A₀ A₁ A₂ h_taylor2
  have hcoeff : ∀ k δt, legendreMatrixCoeff B 0 δt k = legendreMatrixCoeff A t_n δt k :=
    fun k δt => by simp [legendreMatrixCoeff_def, B]
  simp_rw [hcoeff] at hcmt
  have hGL1 := gaussLegendreA1_approx_isBigO hA t_n A₀ A₁ A₂ A₃ h_taylor
  have hGL2 := gaussLegendreA2_approx_isBigO hA t_n A₀ A₁ A₂ h_taylor2
  have hA1 := legendreMatrixCoeff_one_isBigO hA t_n
  have hA2 := legendreMatrixCoeff_two_isBigO_of_taylor hA t_n A₀ A₁ A₂ h_taylor2
  have hGL1_1 : (fun δt : ℝ => gaussLegendreA1 A t_n δt) =O[nhds 0] fun δt : ℝ => δt ^ 1 :=
    isBigO_congr_left (hA1.sub (isBigO_pow_le (by omega) hGL1)) fun δt => by abel
  have hcomm := (isBigO_matrixCommutator_approx hGL1 hGL1_1 hGL2 hA2 (m := 5) (by omega) (by
    omega)).const_smul_left (6⁻¹ : ℂ)
  have hcube := (isBigO_triple_mul_approx hGL1 hA1 hGL1_1 hGL1 hA1 hGL1_1 (m := 5) (by omega) (by
    omega)).const_smul_left (12⁻¹ : ℂ)
  refine isBigO_congr_left (hcmt.add ((hGL1.sub hcomm).sub hcube)) fun δt => ?_
  simp only [cmtGenerator_def, Pi.smul_apply, pow_three, Matrix.mul_assoc]; module

/-- **Proposition 2.2 (Eq. (15), fourth-order CMT generator approximation)** (`prop:2`,
`eq:simplify-approx`, `main_arxiv.tex:494–519`): for any continuous $A(t)$ with a cubic Taylor
expansion around $t_n$ with $O(s^4)$ remainder and any continuous solution $\Omega(\delta t)$ of the
local Cayley ODE integral equation on $[t_n, t_n + \delta t]$, $\Omega(\delta t) = A_1 -
\frac{1}{6}[A_1, A_2] - \frac{1}{12}A_1^3 + O(\delta t^5)$ where $A_1 = \frac{\delta t}{2}(A^1 +
A^2)$ and $A_2 = \frac{\delta t \sqrt{3}}{2}(A^2 - A^1)$ are the 2-point Gauss–Legendre quadrature
approximations of Eq. (14). -/
theorem prop_two_cmtGenerator_approx_isBigO {n : Type*} [Fintype n] [DecidableEq n]
    {A Ω : ℝ → Matrix n n ℂ} (hA : Continuous A) (t_n : ℝ) (hΩ_cont : Continuous Ω)
    (hΩ : ∀ δt : ℝ, Ω δt = ∫ ξ in (0 : ℝ)..δt, cayleyOdeRhs (A (t_n + ξ)) (Ω ξ))
    (A₀ A₁ A₂ A₃ : Matrix n n ℂ)
    (h_taylor : (fun s : ℝ => A (t_n + s) - (A₀ + (s : ℂ) • A₁ + ((s ^ 2 / 2 : ℝ) : ℂ) • A₂ +
      ((s ^ 3 / 6 : ℝ) : ℂ) • A₃)) =O[nhds 0] fun s : ℝ => s ^ 4) :
    (fun δt : ℝ => Ω δt - cmtGenerator (gaussLegendreA1 A t_n δt) (gaussLegendreA2 A t_n δt))
      =O[nhds 0] fun δt : ℝ => δt ^ 5 :=
  prop_two_cmtGenerator_approx_isBigO_local hA t_n zero_lt_one hΩ_cont.continuousOn
    (fun δt _ => hΩ δt) A₀ A₁ A₂ A₃ h_taylor

end Papers.arxiv_2408_13043
