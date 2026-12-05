module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Didier Henrion, Adrien Le Franc, Victor
   Magron, "Slow convergence of the moment-SOS hierarchy for an elementary polynomial
   optimization problem", arXiv:2403.08329 (v2), https://arxiv.org/abs/2403.08329, DOI:
   https://doi.org/10.1137/24m1645942. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.SumOfSquares.GramMatrix
public import Papers.arxiv_2403_08329.Defs

import PaperLib.Algebra.Order.QuadraticModule.Archimedean
import Papers.arxiv_2403_08329.CompactnessDuality
import Papers.arxiv_2403_08329.HigherRelaxations
import Papers.arxiv_2403_08329.LowerRelaxations

/-!
# Finite Convergence, Saturation, Stability, Stengle's Cubic, and Multivariate Extensions

Finite convergence of the Lasserre moment–SOS hierarchy, saturation and stability of the
quadratic module $\mathcal{M}(S_\varepsilon)$, equivalence with the natural description
$h = X(1 - X)$, Stengle's non-saturated non-stable cubic counterexample $\{(1 - X^2)^3\}$,
multivariate extensions, and the $\varepsilon = 1/10$ benchmark in `arXiv:2403.08329v2`:

1. **Proposition 1 and $d = 0$ degenerate boundary**:
   for $d \ge 1$, $v_d(0) = \mathrm{mom}_d(0) = -1$ and `IsExactRelaxation d 0`, whereas at $d = 0$
   both `sosFeasibleSet 0 ε` and `stepFeasibleSet 0` are empty so `relaxationVal 0 0 = 0 ≠ -1`;
   for $\varepsilon \in (0, 1]$, $v_k(\varepsilon) = 0$ and exactness holds for all sufficiently
   large $k \ge d$, with arbitrarily delayed exactness (`exists_finite_convergence_not_exact_le`).
2. **Natural description $h = X(1 - X)$, saturation, and stability**:
   general saturation/stability consequences, order-$1$ exactness on $\{X(1 - X)\}$ and
   $\{X, 1 - X\}$, exact degree-$2\lceil m/2\rceil$ Markov–Lukács representation on
   $\{X(1 - X)\}$, equality $\mathcal{M}(S_\varepsilon) = \mathcal{M}(\{X(1 - X)\})$, and
   saturation and stability of $\mathcal{M}(S_\varepsilon)$ for $\varepsilon \in (0, 1]$.
3. **Stengle's cubic $\{(1 - X^2)^3\}$**:
   `semialgebraicSet {(1 - X ^ 2) ^ 3} = Set.Icc (-1) 1`, failure of saturation
   ($1 - X^2 \notin \mathcal{M}(\{(1 - X^2)^3\})$), Archimedean Putinar membership of
   $1 - X^2 + \varepsilon$ for all $\varepsilon > 0$, closedness-based unboundedness of
   truncation orders, and failure of stability.
4. **Multivariate moment–SOS extensions**:
   general `mvTruncatedQuadraticModule`, bivariate SOS lift to `bivParaConstraintSet` (`poppara`),
   and $n$-variate separable equivalence on `sepUnivConstraintSet`.
5. **Joint benchmark at $\varepsilon = 1 / 10$**:
   joint verification of feasibility, optimal value, $v_1(1/10) = -9/10$, inexactness at
   orders $1, 2$, exactness at order $3$, saturation, and stability.

## Main declarations

- `relaxationVal_zero_of_one_le`, `momVal_zero_of_one_le`, `isExactRelaxation_zero_of_one_le`,
  `sosFeasibleSet_zero_eq_empty`, `stepFeasibleSet_zero_eq_empty`, `relaxationVal_zero_zero`,
  `not_isExactRelaxation_zero_zero`, `exists_relaxationVal_eq_zero_of_mem_Ioc`,
  `exists_isExactRelaxation_of_mem_Icc`, `exists_finite_convergence_not_exact_le`.
- `mem_genQuadraticModule_of_isSaturated`, `exists_uniform_order_of_isSaturated_and_isStable`,
  `semialgebraicSet_X_mul_one_sub_X`, `semialgebraicSet_X_pair_one_sub_X`,
  `X_mem_truncatedQuadraticModule_X_mul_one_sub_X`,
  `X_mem_truncatedQuadraticModule_X_pair_one_sub_X`,
  `mem_truncatedQuadraticModule_X_mul_one_sub_X_of_eval_nonneg`,
  `isSaturatedQuadraticModule_X_mul_one_sub_X`, `isStableQuadraticModule_X_mul_one_sub_X`,
  `X_mul_one_sub_X_mem_truncatedQuadraticModule_univConstraintSet`,
  `genQuadraticModule_univConstraintSet_eq`, `isSaturatedQuadraticModule_univConstraintSet`,
  `isStableQuadraticModule_univConstraintSet`.
- `semialgebraicSet_stengleCubic`, `one_sub_X_sq_not_mem_genQuadraticModule_stengleCubic`,
  `not_isSaturatedQuadraticModule_stengleCubic`,
  `one_sub_X_sq_add_C_mem_genQuadraticModule_stengleCubic`,
  `exists_pos_not_mem_truncatedQuadraticModule_stengleCubic`,
  `not_isStableQuadraticModule_stengleCubic`.
- `mvTruncatedQuadraticModule`, `bivParaConstraintSet`,
  `mvX_zero_mem_mvTruncatedQuadraticModule_bivParaConstraintSet`, `sepUnivConstraintSet`,
  `sum_mvX_mem_mvTruncatedQuadraticModule_iff`.
- `slow_convergence_benchmark_one_tenth`.

## Source correspondence (`revision_slowuniv3.tex`)

- `\label{prop:finitecvg}` (Section 3.1, lines 410–432): `relaxationVal_zero_of_one_le`,
  `momVal_zero_of_one_le`, `isExactRelaxation_zero_of_one_le`, `sosFeasibleSet_zero_eq_empty`,
  `stepFeasibleSet_zero_eq_empty`, `relaxationVal_zero_zero`, `not_isExactRelaxation_zero_zero`,
  `exists_relaxationVal_eq_zero_of_mem_Ioc`, `exists_isExactRelaxation_of_mem_Icc`,
  `exists_finite_convergence_not_exact_le`.
- Section 3.1 (423–426) & Section 4 (1219–1237, 1286–1288):
  `mem_genQuadraticModule_of_isSaturated`, `exists_uniform_order_of_isSaturated_and_isStable`,
  `semialgebraicSet_X_mul_one_sub_X`, `semialgebraicSet_X_pair_one_sub_X`,
  `X_mem_truncatedQuadraticModule_X_mul_one_sub_X`,
  `X_mem_truncatedQuadraticModule_X_pair_one_sub_X`,
  `mem_truncatedQuadraticModule_X_mul_one_sub_X_of_eval_nonneg`,
  `isSaturatedQuadraticModule_X_mul_one_sub_X`, `isStableQuadraticModule_X_mul_one_sub_X`,
  `X_mul_one_sub_X_mem_truncatedQuadraticModule_univConstraintSet`,
  `genQuadraticModule_univConstraintSet_eq`, `isSaturatedQuadraticModule_univConstraintSet`,
  `isStableQuadraticModule_univConstraintSet`.
- Section 4 (1247–1252, Stengle's cubic): `semialgebraicSet_stengleCubic`,
  `one_sub_X_sq_not_mem_genQuadraticModule_stengleCubic`,
  `not_isSaturatedQuadraticModule_stengleCubic`,
  `one_sub_X_sq_add_C_mem_genQuadraticModule_stengleCubic`,
  `exists_pos_not_mem_truncatedQuadraticModule_stengleCubic`,
  `not_isStableQuadraticModule_stengleCubic`.
- Section 4 (1277–1282, multivariate extensions): `mvTruncatedQuadraticModule`,
  `bivParaConstraintSet`, `mvX_zero_mem_mvTruncatedQuadraticModule_bivParaConstraintSet`,
  `sepUnivConstraintSet`, `sum_mvX_mem_mvTruncatedQuadraticModule_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2403_08329

open Polynomial Optimization.SumOfSquares

section FiniteConvergenceAndBoundary

/-- For every relaxation order $d \ge 1$ at $\varepsilon = 0$, the dual SOS relaxation value is
$v_d(0) = -1$. -/
theorem relaxationVal_zero_of_one_le {d : ℕ} (hd : 1 ≤ d) : relaxationVal d 0 = -1 := by
  have h1 : relaxationVal 1 0 = -1 := by
    rw [isExactRelaxation_iff.mp isExactRelaxation_one_zero, univOptVal_zero]
  exact le_antisymm (by rw [relaxationVal_def, ← univOptVal_zero]; exact sosVal_le_univOptVal hd 0)
    (by rw [← h1, relaxationVal_def, relaxationVal_def]; exact sosVal_mono le_rfl hd 0)

/-- For every relaxation order $d \ge 1$ at $\varepsilon = 0$, the primal moment relaxation value
is $\mathrm{mom}_d(0) = -1$. -/
theorem momVal_zero_of_one_le {d : ℕ} (hd : 1 ≤ d) : momVal d 0 = -1 := by
  rw [momVal_eq_relaxationVal hd zero_le_one, relaxationVal_zero_of_one_le hd]

/-- For every relaxation order $d \ge 1$ at $\varepsilon = 0$, the moment–SOS relaxation is
exact. -/
theorem isExactRelaxation_zero_of_one_le {d : ℕ} (hd : 1 ≤ d) : IsExactRelaxation d 0 := by
  rw [isExactRelaxation_iff, relaxationVal_zero_of_one_le hd, univOptVal_zero]

/-- At the degenerate relaxation order $d = 0$, the dual SOS feasible set is empty for every
$\varepsilon \in \mathbb{R}$. -/
theorem sosFeasibleSet_zero_eq_empty (ε : ℝ) : sosFeasibleSet 0 ε = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun ⟨q, r, s, v⟩ hmem ↦ ?_
  rcases mem_sosFeasibleSet_iff.mp hmem with ⟨hq, hr, hs, hEq⟩
  exact not_mem_truncatedQuadraticModule_zero_X_sub_C ε v
    (mem_truncatedQuadraticModule_univConstraintSet_iff.mpr ⟨q, r, s, hq, hr, hs, hEq⟩)

/-- At the degenerate relaxation order $d = 0$, `stepFeasibleSet 0` is empty. -/
theorem stepFeasibleSet_zero_eq_empty : stepFeasibleSet 0 = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun ⟨ε, q, r, s⟩ hmem ↦ ?_
  rcases mem_stepFeasibleSet_iff.mp hmem with ⟨_, hq, hr, hs, hEq⟩
  refine not_mem_truncatedQuadraticModule_zero_X_sub_C ε 0
    (mem_truncatedQuadraticModule_univConstraintSet_iff.mpr ⟨q, r, s, hq, hr, hs, ?_⟩)
  simpa only [map_zero, sub_zero] using hEq

/-- At $d = 0$ and $\varepsilon = 0$, emptiness of `sosFeasibleSet 0 0` yields the totalized
supremum `relaxationVal 0 0 = 0`. -/
theorem relaxationVal_zero_zero : relaxationVal 0 0 = 0 := by
  rw [relaxationVal_def, sosVal_def, sosFeasibleSet_zero_eq_empty, Set.image_empty, Real.sSup_empty]

/-- The degenerate order-$0$ relaxation is not exact at $\varepsilon = 0$. -/
theorem not_isExactRelaxation_zero_zero : ¬ IsExactRelaxation 0 0 := by
  rw [isExactRelaxation_iff, relaxationVal_zero_zero, univOptVal_zero]; norm_num

/-- For every $\varepsilon \in (0, 1]$, there exists a finite relaxation order $d \ge 1$ such that
for all $k \ge d$, $v_k(\varepsilon) = 0$ and the order-$k$ relaxation is exact. -/
theorem exists_relaxationVal_eq_zero_of_mem_Ioc {ε : ℝ} (hε : ε ∈ Set.Ioc 0 1) :
    ∃ d ≥ 1, ∀ k ≥ d, relaxationVal k ε = 0 ∧ IsExactRelaxation k ε := by
  obtain ⟨_, _, hex⟩ := paulynomial_one_ineq_and_isExactRelaxation hε
  set d₀ := Nat.ceil (Real.log ε⁻¹ / (2 * Real.log 2))
  refine ⟨d₀ + 1, by omega, fun k hk ↦ ?_⟩
  have hstep_d := (isExactRelaxation_iff_stepThreshold_le (by omega) hε).mp hex
  have hex_k := (isExactRelaxation_iff_stepThreshold_le (by omega) hε).mpr
    ((stepThreshold_anti (by omega) hk).trans hstep_d)
  exact ⟨(isExactRelaxation_iff.mp hex_k).trans (univOptVal_eq_zero hε.1), hex_k⟩

/-- For every $\varepsilon \in [0, 1]$, the moment–SOS hierarchy converges in finitely many steps:
there exists $d \ge 1$ such that every relaxation of order $k \ge d$ is exact. -/
theorem exists_isExactRelaxation_of_mem_Icc {ε : ℝ} (hε : ε ∈ Set.Icc 0 1) :
    ∃ d ≥ 1, ∀ k ≥ d, IsExactRelaxation k ε := by
  rcases eq_or_lt_of_le hε.1 with rfl | hpos
  · exact ⟨1, le_rfl, fun k hk ↦ isExactRelaxation_zero_of_one_le hk⟩
  · exact let ⟨d, hd, h⟩ := exists_relaxationVal_eq_zero_of_mem_Ioc ⟨hpos, hε.2⟩
      ⟨d, hd, fun k hk ↦ (h k hk).2⟩

/-- **Staircase arbitrarily slow finite convergence**: for every $N \in \mathbb{N}$, there exists
$\varepsilon \in (0, 1]$ such that no relaxation of order $1 \le d \le N$ is exact, yet all
relaxations of order $k \ge d_0$ for some $d_0 > N$ are exact. -/
theorem exists_finite_convergence_not_exact_le (N : ℕ) :
    ∃ ε ∈ Set.Ioc 0 1,
      (∀ d, 1 ≤ d → d ≤ N → ¬ IsExactRelaxation d ε) ∧
      ∃ d > N, ∀ k ≥ d, IsExactRelaxation k ε := by
  set M : ℝ := 1 + 2 * (N : ℝ) * (4 * Real.exp 1) ^ (2 * N)
  have hM_ge : 1 ≤ M := by
    dsimp only [M]; linarith [show 0 ≤ 2 * (N : ℝ) * (4 * Real.exp 1) ^ (2 * N) by positivity]
  set ε : ℝ := (M + 1)⁻¹
  have hε : ε ∈ Set.Ioc 0 1 := ⟨inv_pos.mpr (by linarith), inv_le_one_of_one_le₀ (by linarith)⟩
  have hlt_succ : ε < stepThreshold (N + 1) :=
    (inv_strictAnti₀ (by linarith) (by linarith) : ε < M⁻¹).trans_le (inv_le_stepThreshold_succ N)
  refine ⟨ε, hε, fun d hd1 hdN hex ↦ ?_, ?_⟩
  · have hstep_d := (isExactRelaxation_iff_stepThreshold_le hd1 hε).mp hex
    linarith [stepThreshold_anti hd1 (by omega : d ≤ N + 1)]
  · obtain ⟨_, _, hex_ceil⟩ := paulynomial_one_ineq_and_isExactRelaxation hε
    set m := Nat.ceil (Real.log ε⁻¹ / (2 * Real.log 2))
    have hstep_m := (isExactRelaxation_iff_stepThreshold_le (by omega) hε).mp hex_ceil
    refine ⟨max (m + 1) (N + 1), lt_of_lt_of_le (Nat.lt_succ_self N) (le_max_right _ _),
      fun k hk ↦ (isExactRelaxation_iff_stepThreshold_le (by omega) hε).mpr ?_⟩
    exact (stepThreshold_anti (by omega) ((le_max_left (m + 1) (N + 1)).trans hk)).trans hstep_m

end FiniteConvergenceAndBoundary

section NaturalDescriptionSaturationStability

private lemma mul_mem_truncatedQuadraticModule_of_isUniBoundedSOS {S : Set ℝ[X]} {k d : ℕ}
    {σ p : ℝ[X]} (hσ : IsUniBoundedSOS k σ) (hp : p ∈ truncatedQuadraticModule S d) :
    σ * p ∈ truncatedQuadraticModule S (k + d) := by
  rw [mem_truncatedQuadraticModule_iff] at hp ⊢
  rcases hp with ⟨σ₀, m, g, τ, hσ₀, hg, hτ, rfl⟩
  refine ⟨σ * σ₀, m, g, fun j ↦ σ * τ j, hσ.mul hσ₀, hg, fun j ↦ ⟨hσ.mul (hτ j).1, ?_⟩, ?_⟩
  · rw [mul_assoc]
    have hdeg_σ : σ.degree ≤ (2 * k : ℕ) := natDegree_le_iff_degree_le.mp hσ.natDegree_le
    exact (degree_mul_le σ (τ j * g j)).trans
      ((add_le_add hdeg_σ (hτ j).2).trans (by norm_cast; omega))
  · rw [mul_add, Finset.mul_sum]
    exact congrArg (σ * σ₀ + ·) (Finset.sum_congr rfl fun j _ ↦ by ring)

/-- If $\mathcal{M}(S)$ is saturated, then for every polynomial $f \in \mathbb{R}[X]$ bounded
below by $v$ on $K(S)$, $f - C(v)$ belongs to $\mathcal{M}(S)$. -/
theorem mem_genQuadraticModule_of_isSaturated {S : Set ℝ[X]}
    (hsat : IsSaturatedQuadraticModule S) (f : ℝ[X]) {v : ℝ}
    (hv : ∀ x ∈ semialgebraicSet S, v ≤ f.eval x) :
    f - C v ∈ genQuadraticModule S :=
  isSaturatedQuadraticModule_iff.mp hsat (f - C v) fun x hx ↦ by
    rw [eval_sub, eval_C]; exact sub_nonneg.mpr (hv x hx)

/-- If $\mathcal{M}(S)$ is both saturated and stable, then for every degree bound `deg`, there
exists a uniform relaxation order $k \in \mathbb{N}$ such that $f - C(v) \in \mathcal{M}(S)_{2k}$
for all $f \in \mathbb{R}[X]$ of degree at most `deg` and all $v \in \mathbb{R}$ bounded above by
$f$ on $K(S)$. -/
theorem exists_uniform_order_of_isSaturated_and_isStable {S : Set ℝ[X]}
    (hsat : IsSaturatedQuadraticModule S) (hstab : IsStableQuadraticModule S) (deg : ℕ) :
    ∃ k : ℕ, ∀ (f : ℝ[X]) (v : ℝ), f.natDegree ≤ deg →
      (∀ x ∈ semialgebraicSet S, v ≤ f.eval x) → f - C v ∈ truncatedQuadraticModule S k := by
  obtain ⟨k, hk⟩ := isStableQuadraticModule_iff.mp hstab deg
  exact ⟨k, fun f v hdeg hv ↦ hk (f - C v) (mem_genQuadraticModule_of_isSaturated hsat f hv)
    ((natDegree_sub_le f (C v)).trans (by simpa using hdeg))⟩

/-- The semialgebraic set defined by $X(1 - X) \ge 0$ is $[0, 1]$. -/
theorem semialgebraicSet_X_mul_one_sub_X :
    semialgebraicSet {X * (1 - X)} = Set.Icc 0 1 := by
  ext x
  simp only [mem_semialgebraicSet_iff, Set.mem_singleton_iff, forall_eq, eval_mul, eval_X,
    eval_sub, eval_one, Set.mem_Icc]
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hx0, hx1⟩ ↦ mul_nonneg hx0 (sub_nonneg.mpr hx1)⟩
  · by_contra hx; push Not at hx; nlinarith
  · by_contra hx; push Not at hx; nlinarith

/-- The semialgebraic set defined by $\{X, 1 - X\}$ is $[0, 1]$. -/
theorem semialgebraicSet_X_pair_one_sub_X :
    semialgebraicSet {X, 1 - X} = Set.Icc 0 1 := by
  ext x
  simp only [mem_semialgebraicSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_Icc]
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hx0, hx1⟩ g hg ↦ ?_⟩
  · simpa using h X (Or.inl rfl)
  · have h1 := h (1 - X) (Or.inr rfl)
    simp only [eval_sub, eval_one, eval_X] at h1; linarith
  · rcases hg with rfl | rfl <;> simp <;> linarith

/-- Order-$1$ exactness on the single-generator natural description $\{X(1 - X)\}$:
$X = X^2 + 1 \cdot (X(1 - X)) \in \mathcal{M}(\{X(1 - X)\})_2$. -/
theorem X_mem_truncatedQuadraticModule_X_mul_one_sub_X :
    (X : ℝ[X]) ∈ truncatedQuadraticModule {X * (1 - X)} 1 := by
  rw [mem_truncatedQuadraticModule_iff]
  refine ⟨X ^ 2, 1, fun _ ↦ X * (1 - X), fun _ ↦ 1, IsUniBoundedSOS.sq (by simp),
    fun _ ↦ rfl, fun _ ↦ ⟨IsUniBoundedSOS.one 1, ?_⟩, ?_⟩
  · dsimp only; rw [one_mul]; exact natDegree_le_iff_degree_le.mp (by compute_degree)
  · rw [Fin.sum_univ_one]; ring

/-- Order-$1$ exactness on the linear natural description $\{X, 1 - X\}$:
$X \in \mathcal{M}(\{X, 1 - X\})_2$. -/
theorem X_mem_truncatedQuadraticModule_X_pair_one_sub_X :
    (X : ℝ[X]) ∈ truncatedQuadraticModule {X, 1 - X} 1 := by
  rw [mem_truncatedQuadraticModule_iff]
  refine ⟨0, 1, fun _ ↦ X, fun _ ↦ 1, IsUniBoundedSOS.zero 1,
    fun _ ↦ Set.mem_insert _ _,
    fun _ ↦ ⟨IsUniBoundedSOS.one 1, natDegree_le_iff_degree_le.mp (by simp)⟩, ?_⟩
  rw [Fin.sum_univ_one]; ring

/-- **Sharp Markov–Lukács representation on $\{X(1 - X)\}$**: every polynomial $p \in \mathbb{R}[X]$
with $\deg p \le m$ and $p(x) \ge 0$ on $[0, 1]$ belongs to
$\mathcal{M}(\{X(1 - X)\})_{2\lceil m / 2\rceil}$. -/
theorem mem_truncatedQuadraticModule_X_mul_one_sub_X_of_eval_nonneg {m : ℕ} {p : ℝ[X]}
    (hp_deg : p.natDegree ≤ m) (hp_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ p.eval x) :
    p ∈ truncatedQuadraticModule {X * (1 - X)} ((m + 1) / 2) := by
  have hp_cone : p ∈ intervalSOSCone 0 1 m :=
    (mem_intervalSOSCone_iff (zero_lt_one : (0 : ℝ) < 1)).mpr ⟨hp_deg, hp_nn⟩
  rcases m with _ | n
  · have hs0 : IsUniBoundedSOS 0 p := (mem_intervalSOSCone_zero_iff 0 1 p).mp hp_cone
    rw [mem_truncatedQuadraticModule_iff]
    exact ⟨p, 0, Fin.elim0, Fin.elim0, hs0, fun j ↦ j.elim0, fun j ↦ j.elim0, by simp⟩
  · rcases Nat.even_or_odd (n + 1) with ⟨r, hr⟩ | ⟨k, hk⟩
    · rcases r with _ | k
      · omega
      · have hk_eq : n + 1 = 2 * (k + 1) := by omega
        have hdiv : (n + 1 + 1) / 2 = k + 1 := by omega
        rw [hk_eq] at hp_cone
        obtain ⟨s₀, s₁, hs₀, hs₁, hEq⟩ :=
          (mem_intervalSOSCone_two_mul_succ_iff 0 1 k p).mp hp_cone
        rw [hdiv, mem_truncatedQuadraticModule_iff]
        refine ⟨s₀, 1, fun _ ↦ X * (1 - X), fun _ ↦ s₁, hs₀, fun _ ↦ rfl,
          fun _ ↦ ⟨hs₁.mono (Nat.le_succ k), natDegree_le_iff_degree_le.mp ?_⟩, ?_⟩
        · dsimp only
          have := hs₁.natDegree_le
          have : (X * (1 - X) : ℝ[X]).natDegree ≤ 2 := by compute_degree
          exact natDegree_mul_le.trans (by omega)
        · rw [Fin.sum_univ_one]; simp only [map_zero, map_one, sub_zero] at hEq
          linear_combination hEq
    · have hdiv : (n + 1 + 1) / 2 = k + 1 := by omega
      rw [hk] at hp_cone
      obtain ⟨s₀, s₁, hs₀, hs₁, hEq⟩ :=
        (mem_intervalSOSCone_two_mul_add_one_iff 0 1 k p).mp hp_cone
      have hX2 : IsUniBoundedSOS 1 (X ^ 2 : ℝ[X]) := IsUniBoundedSOS.sq (by simp)
      have h1X2 : IsUniBoundedSOS 1 ((1 - X : ℝ[X]) ^ 2) :=
        IsUniBoundedSOS.sq (by compute_degree)
      have hσ₀ : IsUniBoundedSOS (k + 1) (X ^ 2 * s₀ + (1 - X) ^ 2 * s₁) := by
        rw [show k + 1 = 1 + k by omega]
        exact (hX2.mul hs₀).add (h1X2.mul hs₁)
      rw [hdiv, mem_truncatedQuadraticModule_iff]
      refine ⟨X ^ 2 * s₀ + (1 - X) ^ 2 * s₁, 1, fun _ ↦ X * (1 - X), fun _ ↦ s₀ + s₁, hσ₀,
        fun _ ↦ rfl, fun _ ↦ ⟨(hs₀.add hs₁).mono (Nat.le_succ k),
          natDegree_le_iff_degree_le.mp ?_⟩, ?_⟩
      · dsimp only
        have := (hs₀.add hs₁).natDegree_le
        have : (X * (1 - X) : ℝ[X]).natDegree ≤ 2 := by compute_degree
        exact natDegree_mul_le.trans (by omega)
      · rw [Fin.sum_univ_one]; simp only [map_zero, map_one, sub_zero] at hEq
        linear_combination hEq

/-- The quadratic module generated by $\{X(1 - X)\}$ is saturated. -/
theorem isSaturatedQuadraticModule_X_mul_one_sub_X :
    IsSaturatedQuadraticModule {X * (1 - X)} := by
  intro p hp
  rw [semialgebraicSet_X_mul_one_sub_X] at hp
  exact mem_genQuadraticModule_iff.mpr
    ⟨(p.natDegree + 1) / 2, mem_truncatedQuadraticModule_X_mul_one_sub_X_of_eval_nonneg le_rfl hp⟩

/-- The quadratic module generated by $\{X(1 - X)\}$ is stable. -/
theorem isStableQuadraticModule_X_mul_one_sub_X :
    IsStableQuadraticModule {X * (1 - X)} := by
  intro deg
  refine ⟨(deg + 1) / 2, fun p hp hdeg ↦ ?_⟩
  have hnn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ p.eval x := fun x hx ↦
    eval_nonneg_of_mem_genQuadraticModule hp (semialgebraicSet_X_mul_one_sub_X ▸ hx)
  exact mem_truncatedQuadraticModule_X_mul_one_sub_X_of_eval_nonneg hdeg hnn

/-- Lifting a membership $X \in \mathcal{M}(S_\varepsilon)_{2d_0}$ ($d_0 \ge 1$) to
$X(1 - X) \in \mathcal{M}(S_\varepsilon)_{2(d_0 + 1)}$ via the identity
$X(1 - X) = (1 - X)^2 X + \tfrac{1}{2} (X(1 - X))^2 + (\tfrac{1}{2} X^2)(1 - X^2)$. -/
theorem X_mul_one_sub_X_mem_truncatedQuadraticModule_univConstraintSet {d₀ : ℕ} (hd₀ : 1 ≤ d₀)
    {ε : ℝ} (hmem : (X : ℝ[X]) ∈ truncatedQuadraticModule (univConstraintSet ε) d₀) :
    X * (1 - X) ∈ truncatedQuadraticModule (univConstraintSet ε) (d₀ + 1) := by
  have h1X2 : IsUniBoundedSOS 1 ((1 - X : ℝ[X]) ^ 2) := IsUniBoundedSOS.sq (by compute_degree)
  have hterm1 : (1 - X) ^ 2 * X ∈ truncatedQuadraticModule (univConstraintSet ε) (d₀ + 1) := by
    rw [show d₀ + 1 = 1 + d₀ by omega]
    exact mul_mem_truncatedQuadraticModule_of_isUniBoundedSOS h1X2 hmem
  have hterm2 : (1 / 2 : ℝ) • (X * (1 - X)) ^ 2 ∈
      truncatedQuadraticModule (univConstraintSet ε) (d₀ + 1) := by
    rw [mem_truncatedQuadraticModule_iff]
    have hdeg_le : (X * (1 - X) : ℝ[X]).natDegree ≤ d₀ + 1 :=
      (by compute_degree : (X * (1 - X) : ℝ[X]).natDegree ≤ 2).trans (by omega)
    have hsq : IsUniBoundedSOS (d₀ + 1) ((1 / 2 : ℝ) • (X * (1 - X)) ^ 2) :=
      (IsUniBoundedSOS.sq hdeg_le).smul_of_nonneg (by norm_num)
    exact ⟨_, 0, Fin.elim0, Fin.elim0, hsq, fun j ↦ j.elim0, fun j ↦ j.elim0, by simp⟩
  have hterm3 : ((1 / 2 : ℝ) • X ^ 2) * (1 - X ^ 2) ∈
      truncatedQuadraticModule (univConstraintSet ε) (d₀ + 1) := by
    rw [mem_truncatedQuadraticModule_iff]
    have hsos : IsUniBoundedSOS (d₀ + 1) ((1 / 2 : ℝ) • X ^ 2) :=
      (IsUniBoundedSOS.sq (by simp only [natDegree_X]; omega :
        (X : ℝ[X]).natDegree ≤ d₀ + 1)).smul_of_nonneg (by norm_num)
    refine ⟨0, 1, fun _ ↦ circleConstraintPoly, fun _ ↦ (1 / 2 : ℝ) • X ^ 2,
      IsUniBoundedSOS.zero _, fun _ ↦ by simp,
      fun _ ↦ ⟨hsos, natDegree_le_iff_degree_le.mp ?_⟩, ?_⟩
    · dsimp only
      have : ((1 / 2 : ℝ) • X ^ 2 : ℝ[X]).natDegree ≤ 2 := by compute_degree
      have : circleConstraintPoly.natDegree = 2 := natDegree_circleConstraintPoly
      exact natDegree_mul_le.trans (by omega)
    · rw [Fin.sum_univ_one, circleConstraintPoly_def, zero_add]
  have hid : (X : ℝ[X]) * (1 - X) = (1 - X) ^ 2 * X + (1 / 2 : ℝ) • (X * (1 - X)) ^ 2 +
      ((1 / 2 : ℝ) • X ^ 2) * (1 - X ^ 2) := by
    have hhalf : C (1 / 2 : ℝ) * 2 = 1 := by rw [← map_ofNat C 2, ← map_mul]; norm_num
    simp only [smul_eq_C_mul]
    linear_combination -X ^ 2 * hhalf + X ^ 3 * hhalf
  rw [hid]
  exact add_mem_truncatedQuadraticModule (add_mem_truncatedQuadraticModule hterm1 hterm2) hterm3

/-- For every $\varepsilon \in (0, 1]$, the quadratic module generated by $S_\varepsilon$ equals
that generated by $\{X(1 - X)\}$. -/
theorem genQuadraticModule_univConstraintSet_eq {ε : ℝ} (hε : ε ∈ Set.Ioc 0 1) :
    genQuadraticModule (univConstraintSet ε) = genQuadraticModule {X * (1 - X)} := by
  rw [genQuadraticModule_eq_quadraticModuleClosure, genQuadraticModule_eq_quadraticModuleClosure]
  apply Set.Subset.antisymm
  · change AddSubmonoid.quadraticModuleClosure (univConstraintSet ε) ≤
      AddSubmonoid.quadraticModuleClosure {(X : ℝ[X]) * (1 - X)}
    rw [AddSubmonoid.quadraticModuleClosure_le_iff
      (AddSubmonoid.isQuadraticModule_quadraticModuleClosure _)]
    intro g hg
    rw [← genQuadraticModule_eq_quadraticModuleClosure]
    refine isSaturatedQuadraticModule_X_mul_one_sub_X g fun x hx ↦ ?_
    rw [semialgebraicSet_X_mul_one_sub_X] at hx
    rcases mem_univConstraintSet_iff.mp hg with rfl | rfl
    · simp only [eval_circleConstraintPoly]; nlinarith [hx.1, hx.2]
    · simp only [eval_parabolaConstraintPoly]; nlinarith [hx.1, hε.2, sq_nonneg x]
  · change AddSubmonoid.quadraticModuleClosure {(X : ℝ[X]) * (1 - X)} ≤
      AddSubmonoid.quadraticModuleClosure (univConstraintSet ε)
    rw [AddSubmonoid.quadraticModuleClosure_le_iff
      (AddSubmonoid.isQuadraticModule_quadraticModuleClosure _)]
    rintro g rfl
    rw [← genQuadraticModule_eq_quadraticModuleClosure]
    obtain ⟨_, hX_mem, _⟩ := paulynomial_one_ineq_and_isExactRelaxation hε
    exact mem_genQuadraticModule_iff.mpr
      ⟨_, X_mul_one_sub_X_mem_truncatedQuadraticModule_univConstraintSet (by omega) hX_mem⟩

/-- For every $\varepsilon \in (0, 1]$, the quadratic module $\mathcal{M}(S_\varepsilon)$ is
saturated. -/
theorem isSaturatedQuadraticModule_univConstraintSet {ε : ℝ} (hε : ε ∈ Set.Ioc 0 1) :
    IsSaturatedQuadraticModule (univConstraintSet ε) := by
  intro p hp
  rw [← univFeasibleSet_def, univFeasibleSet_eq_Icc hε] at hp
  rw [genQuadraticModule_univConstraintSet_eq hε]
  exact isSaturatedQuadraticModule_X_mul_one_sub_X p (semialgebraicSet_X_mul_one_sub_X ▸ hp)

/-- For every $\varepsilon \in (0, 1]$, the quadratic module $\mathcal{M}(S_\varepsilon)$ is
stable. -/
theorem isStableQuadraticModule_univConstraintSet {ε : ℝ} (hε : ε ∈ Set.Ioc 0 1) :
    IsStableQuadraticModule (univConstraintSet ε) := by
  obtain ⟨_, hX_mem, _⟩ := paulynomial_one_ineq_and_isExactRelaxation hε
  set d₀ := Nat.ceil (Real.log ε⁻¹ / (2 * Real.log 2)) + 1
  have hgen_mem : X * (1 - X) ∈ truncatedQuadraticModule (univConstraintSet ε) (d₀ + 1) :=
    X_mul_one_sub_X_mem_truncatedQuadraticModule_univConstraintSet (by omega) hX_mem
  intro deg
  refine ⟨(deg + 1) / 2 + (d₀ + 1), fun p hp hdeg ↦ ?_⟩
  rw [genQuadraticModule_univConstraintSet_eq hε] at hp
  have hp_nat : p ∈ truncatedQuadraticModule {X * (1 - X)} ((deg + 1) / 2) :=
    mem_truncatedQuadraticModule_X_mul_one_sub_X_of_eval_nonneg hdeg fun x hx ↦
      eval_nonneg_of_mem_genQuadraticModule hp (semialgebraicSet_X_mul_one_sub_X ▸ hx)
  rw [mem_truncatedQuadraticModule_iff] at hp_nat
  rcases hp_nat with ⟨σ₀, m, g, σ, hσ₀, hg, hσ, rfl⟩
  have hσ₀_mem : σ₀ ∈ truncatedQuadraticModule (univConstraintSet ε) ((deg + 1) / 2 + (d₀ + 1)) :=
    truncatedQuadraticModule_mono (Nat.le_add_right _ _) (mem_truncatedQuadraticModule_iff.mpr
      ⟨σ₀, 0, Fin.elim0, Fin.elim0, hσ₀, fun j ↦ j.elim0, fun j ↦ j.elim0, by simp⟩)
  have hsum_mem : ∀ s : Finset (Fin m),
      (∑ j ∈ s, σ j * g j) ∈ truncatedQuadraticModule (univConstraintSet ε)
        ((deg + 1) / 2 + (d₀ + 1)) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Set.mem_singleton_iff.mp (hg a)]
      exact add_mem_truncatedQuadraticModule
        (mul_mem_truncatedQuadraticModule_of_isUniBoundedSOS (hσ a).1 hgen_mem) ih
  exact add_mem_truncatedQuadraticModule hσ₀_mem (hsum_mem Finset.univ)

end NaturalDescriptionSaturationStability

section StengleCubicCounterexample

/-- The semialgebraic set defined by Stengle's cubic $(1 - X^2)^3 \ge 0$ is $[-1, 1]$. -/
theorem semialgebraicSet_stengleCubic :
    semialgebraicSet {(1 - X ^ 2) ^ 3} = Set.Icc (-1) 1 := by
  ext x
  simp only [mem_semialgebraicSet_iff, Set.mem_singleton_iff, forall_eq, eval_pow, eval_sub,
    eval_one, eval_X, Set.mem_Icc]
  rw [Odd.pow_nonneg_iff (by decide : Odd 3)]
  exact ⟨fun h ↦ ⟨by nlinarith, by nlinarith⟩, fun ⟨h1, h2⟩ ↦ by nlinarith⟩

/-- Stengle's non-saturation witness: $1 - X^2 \notin \mathcal{M}(\{(1 - X^2)^3\})$. -/
theorem one_sub_X_sq_not_mem_genQuadraticModule_stengleCubic :
    (1 - X ^ 2 : ℝ[X]) ∉ genQuadraticModule {(1 - X ^ 2) ^ 3} := by
  intro hmem
  rcases mem_genQuadraticModule_iff.mp hmem with ⟨d, hp⟩
  rcases mem_truncatedQuadraticModule_iff.mp hp with ⟨σ₀, m, g, σ, hσ₀, hg, _, hEq⟩
  set σ₁ : ℝ[X] := ∑ j : Fin m, σ j
  have hEq' : 1 - X ^ 2 = σ₀ + σ₁ * (1 - X ^ 2) ^ 3 := by
    calc 1 - X ^ 2 = σ₀ + ∑ j, σ j * g j := hEq
      _ = σ₀ + σ₁ * (1 - X ^ 2) ^ 3 := by
          congr 1; rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [Set.mem_singleton_iff.mp (hg j)]
  obtain ⟨u, v, _, _, hσ₀_sq⟩ := isUniBoundedSOS_iff_exists_sq_add_sq.mp hσ₀
  have hev1 := congr_arg (fun p : ℝ[X] ↦ p.eval 1) hEq'
  simp only [eval_sub, eval_one, eval_pow, eval_X, eval_add, eval_mul] at hev1
  rw [hσ₀_sq, eval_add, eval_pow, eval_pow] at hev1
  obtain ⟨u₁, hu₁⟩ := dvd_iff_isRoot.mpr (show u.eval 1 = 0 by
    nlinarith [sq_nonneg (u.eval 1), sq_nonneg (v.eval 1)])
  obtain ⟨v₁, hv₁⟩ := dvd_iff_isRoot.mpr (show v.eval 1 = 0 by
    nlinarith [sq_nonneg (u.eval 1), sq_nonneg (v.eval 1)])
  have hσ₀_dvd : (X - 1 : ℝ[X]) ^ 2 ∣ σ₀ :=
    ⟨u₁ ^ 2 + v₁ ^ 2, by rw [hσ₀_sq, hu₁, hv₁, map_one]; ring⟩
  have hcub_dvd : (X - 1 : ℝ[X]) ^ 2 ∣ (1 - X ^ 2) ^ 3 := ⟨-(X - 1) * (X + 1) ^ 3, by ring⟩
  obtain ⟨w, hw⟩ := dvd_add hσ₀_dvd (dvd_mul_of_dvd_right hcub_dvd σ₁)
  have hfac : (X - C 1 : ℝ[X]) * (-(X + 1)) = (X - C 1) * ((X - 1) * w) := by
    calc (X - C 1 : ℝ[X]) * (-(X + 1)) = 1 - X ^ 2 := by rw [map_one]; ring
      _ = (X - 1) ^ 2 * w := hEq' ▸ hw
      _ = (X - C 1) * ((X - 1) * w) := by rw [map_one]; ring
  have hev_cancel := congr_arg (fun p : ℝ[X] ↦ p.eval 1)
    (mul_left_cancel₀ (X_sub_C_ne_zero 1 : (X - C 1 : ℝ[X]) ≠ 0) hfac)
  simp only [eval_neg, eval_add, eval_X, eval_one, eval_mul, eval_sub] at hev_cancel; linarith

/-- The quadratic module generated by Stengle's cubic $(1 - X^2)^3$ is not saturated. -/
theorem not_isSaturatedQuadraticModule_stengleCubic :
    ¬ IsSaturatedQuadraticModule {(1 - X ^ 2) ^ 3} := fun hsat ↦
  one_sub_X_sq_not_mem_genQuadraticModule_stengleCubic (hsat (1 - X ^ 2) fun x hx ↦ by
    rw [semialgebraicSet_stengleCubic, Set.mem_Icc] at hx
    simp only [eval_sub, eval_one, eval_pow, eval_X]; nlinarith [hx.1, hx.2])

/-- For every $\varepsilon > 0$, $1 - X^2 + C(\varepsilon)$ belongs to the full quadratic module
$\mathcal{M}(\{(1 - X^2)^3\})$ via Archimedean Putinar positivity. -/
theorem one_sub_X_sq_add_C_mem_genQuadraticModule_stengleCubic {ε : ℝ} (hε : 0 < ε) :
    1 - X ^ 2 + C ε ∈ genQuadraticModule {(1 - X ^ 2) ^ 3} := by
  rw [genQuadraticModule_eq_quadraticModuleClosure]
  set Q := AddSubmonoid.quadraticModuleClosure {(1 - X ^ 2 : ℝ[X]) ^ 3}
  have hQ_qm : Q.IsQuadraticModule := AddSubmonoid.isQuadraticModule_quadraticModuleClosure _
  have h2_mem : (2 : ℝ[X]) - X ^ 2 ∈ Q := by
    have hs23 : C (Real.sqrt (2 / 3)) ^ 2 = C (2 / 3 : ℝ) := by
      rw [← map_pow, Real.sq_sqrt (by norm_num)]
    have hs43 : C (Real.sqrt (4 / 3)) ^ 2 = C (4 / 3 : ℝ) := by
      rw [← map_pow, Real.sq_sqrt (by norm_num)]
    have h1 : C (2 / 3 : ℝ) + C (4 / 3 : ℝ) = (2 : ℝ[X]) := by
      rw [← map_add]; norm_num; exact map_ofNat C 2
    have h2 : C (4 / 3 : ℝ) * C (3 / 2 : ℝ) ^ 2 - 3 * C (4 / 3 : ℝ) = (-1 : ℝ[X]) := by
      rw [← map_pow, ← map_mul, ← map_ofNat C 3, ← map_mul, ← map_sub]; norm_num
    have h3 : 3 * C (4 / 3 : ℝ) - 2 * C (4 / 3 : ℝ) * C (3 / 2 : ℝ) = (0 : ℝ[X]) := by
      rw [← map_ofNat C 3, ← map_ofNat C 2, ← map_mul, ← map_mul, ← map_mul, ← map_sub]; norm_num
    have hid : (2 : ℝ[X]) - X ^ 2 = C (Real.sqrt (2 / 3)) ^ 2 +
        (C (Real.sqrt (4 / 3)) * (X ^ 3 - C (3 / 2) * X)) ^ 2 +
        C (Real.sqrt (4 / 3)) ^ 2 * (1 - X ^ 2) ^ 3 := by
      rw [mul_pow, hs23, hs43]
      linear_combination -h1 - X ^ 2 * h2 - X ^ 4 * h3
    rw [hid]
    exact Q.add_mem (Q.add_mem (hQ_qm.sq_mem _) (hQ_qm.sq_mem _))
      (hQ_qm.sq_mul_mem _ (AddSubmonoid.subset_quadraticModuleClosure _ rfl))
  have hArch : Q.IsArchimedeanOn :=
    (AddSubmonoid.isArchimedeanOn_iff_of_adjoin_eq_top Polynomial.adjoin_X).mpr
      ⟨hQ_qm, fun g hg ↦ by rw [Set.mem_singleton_iff.mp hg]; exact ⟨2, by simpa using h2_mem⟩⟩
  refine hArch.mem_of_forall_eval_pos_of_finiteType fun α hα ↦ ?_
  rw [AlgHom.realCharacterLocus_quadraticModuleClosure, AlgHom.mem_realCharacterLocus_iff] at hα
  have hcub : 0 ≤ (1 - (α X) ^ 2) ^ 3 := by
    simpa only [map_pow, map_sub, map_one] using hα ((1 - X ^ 2) ^ 3) rfl
  have h1x2 : 0 ≤ 1 - (α X) ^ 2 := (Odd.pow_nonneg_iff (by decide : Odd 3)).mp hcub
  have hCε : α (C ε) = ε := α.commutes ε
  simp only [map_add, map_sub, map_one, map_pow, hCε]; linarith

/-- For every truncation order $k \in \mathbb{N}$, there exists $\varepsilon > 0$ such that
$1 - X^2 + C(\varepsilon) \notin \mathcal{M}(\{(1 - X^2)^3\})_{2k}$. -/
theorem exists_pos_not_mem_truncatedQuadraticModule_stengleCubic (k : ℕ) :
    ∃ ε > 0, 1 - X ^ 2 + C ε ∉ truncatedQuadraticModule {(1 - X ^ 2) ^ 3} k := by
  by_contra hall
  push Not at hall
  let _ : TopologicalSpace ℝ[X] := moduleTopology ℝ ℝ[X]
  have : IsModuleTopology ℝ ℝ[X] := ⟨rfl⟩
  have : ContinuousAdd ℝ[X] := ModuleTopology.continuousAdd ℝ ℝ[X]
  have hclosed : IsClosed (truncatedQuadraticModule {(1 - X ^ 2) ^ 3} k) :=
    isClosed_truncatedQuadraticModule_of_Icc_subset (Set.finite_singleton _)
      (by norm_num : (-1 : ℝ) < 1) (semialgebraicSet_stengleCubic ▸ Set.Subset.rfl) k
  let f : ℝ → ℝ[X] := fun ε ↦ 1 - X ^ 2 + (Algebra.linearMap ℝ ℝ[X]) ε
  have hf_cont : Continuous f :=
    continuous_const.add (IsModuleTopology.continuous_of_linearMap (Algebra.linearMap ℝ ℝ[X]))
  have htend : Filter.Tendsto (fun n : ℕ ↦ f (1 / ((n : ℝ) + 1))) Filter.atTop (nhds (f 0)) :=
    (hf_cont.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
  have hmem0 : f 0 ∈ truncatedQuadraticModule {(1 - X ^ 2) ^ 3} k :=
    hclosed.mem_of_tendsto htend (Filter.Eventually.of_forall fun n ↦ hall _ (by positivity))
  have hf0 : f 0 = 1 - X ^ 2 := by dsimp only [f]; rw [map_zero, add_zero]
  rw [hf0] at hmem0
  exact one_sub_X_sq_not_mem_genQuadraticModule_stengleCubic
    (mem_genQuadraticModule_iff.mpr ⟨k, hmem0⟩)

/-- The quadratic module generated by Stengle's cubic $(1 - X^2)^3$ is not stable. -/
theorem not_isStableQuadraticModule_stengleCubic :
    ¬ IsStableQuadraticModule {(1 - X ^ 2) ^ 3} := by
  intro hstab
  obtain ⟨k, hk⟩ := hstab 2
  obtain ⟨ε, hε_pos, hnot⟩ := exists_pos_not_mem_truncatedQuadraticModule_stengleCubic k
  exact hnot (hk _ (one_sub_X_sq_add_C_mem_genQuadraticModule_stengleCubic hε_pos)
    (by compute_degree : (1 - X ^ 2 + C ε : ℝ[X]).natDegree ≤ 2))

end StengleCubicCounterexample

section MultivariateExtensions

/-- Multivariate truncated quadratic module $\mathcal{M}(S)_{2d} \subseteq \mathbb{R}[X_1, \dots]$
generated by $S$ at relaxation order $d$. -/
def mvTruncatedQuadraticModule {σ : Type*} (S : Set (MvPolynomial σ ℝ)) (d : ℕ) :
    Set (MvPolynomial σ ℝ) :=
  {p : MvPolynomial σ ℝ |
    ∃ (σ₀ : MvPolynomial σ ℝ) (m : ℕ) (g : Fin m → MvPolynomial σ ℝ)
      (s : Fin m → MvPolynomial σ ℝ),
      IsBoundedDegreeSOS d σ₀ ∧ (∀ j, g j ∈ S) ∧
        (∀ j, IsBoundedDegreeSOS d (s j) ∧ (s j * g j).totalDegree ≤ 2 * d) ∧
        p = σ₀ + ∑ j, s j * g j}

lemma mvTruncatedQuadraticModule_def {σ : Type*} (S : Set (MvPolynomial σ ℝ)) (d : ℕ) :
    mvTruncatedQuadraticModule S d =
      {p : MvPolynomial σ ℝ |
        ∃ (σ₀ : MvPolynomial σ ℝ) (m : ℕ) (g : Fin m → MvPolynomial σ ℝ)
          (s : Fin m → MvPolynomial σ ℝ),
          IsBoundedDegreeSOS d σ₀ ∧ (∀ j, g j ∈ S) ∧
            (∀ j, IsBoundedDegreeSOS d (s j) ∧ (s j * g j).totalDegree ≤ 2 * d) ∧
            p = σ₀ + ∑ j, s j * g j} := rfl

/-- Membership characterization for `mvTruncatedQuadraticModule`. -/
theorem mem_mvTruncatedQuadraticModule_iff {σ : Type*} {S : Set (MvPolynomial σ ℝ)} {d : ℕ}
    {p : MvPolynomial σ ℝ} :
    p ∈ mvTruncatedQuadraticModule S d ↔
      ∃ (σ₀ : MvPolynomial σ ℝ) (m : ℕ) (g : Fin m → MvPolynomial σ ℝ)
        (s : Fin m → MvPolynomial σ ℝ),
        IsBoundedDegreeSOS d σ₀ ∧ (∀ j, g j ∈ S) ∧
          (∀ j, IsBoundedDegreeSOS d (s j) ∧ (s j * g j).totalDegree ≤ 2 * d) ∧
          p = σ₀ + ∑ j, s j * g j := Iff.rfl

private lemma zero_mem_mvTruncatedQuadraticModule {σ : Type*} (S : Set (MvPolynomial σ ℝ))
    (d : ℕ) : (0 : MvPolynomial σ ℝ) ∈ mvTruncatedQuadraticModule S d :=
  ⟨0, 0, Fin.elim0, Fin.elim0, isBoundedDegreeSOS_zero d, fun j ↦ j.elim0,
    fun j ↦ j.elim0, by simp⟩

private lemma add_mem_mvTruncatedQuadraticModule {σ : Type*} {S : Set (MvPolynomial σ ℝ)}
    {d : ℕ} {p q : MvPolynomial σ ℝ} (hp : p ∈ mvTruncatedQuadraticModule S d)
    (hq : q ∈ mvTruncatedQuadraticModule S d) :
    p + q ∈ mvTruncatedQuadraticModule S d := by
  rcases mem_mvTruncatedQuadraticModule_iff.mp hp with ⟨σ₀₁, m₁, g₁, s₁, hσ₀₁, hg₁, hs₁, rfl⟩
  rcases mem_mvTruncatedQuadraticModule_iff.mp hq with ⟨σ₀₂, m₂, g₂, s₂, hσ₀₂, hg₂, hs₂, rfl⟩
  refine mem_mvTruncatedQuadraticModule_iff.mpr
    ⟨σ₀₁ + σ₀₂, m₁ + m₂, Fin.addCases g₁ g₂, Fin.addCases s₁ s₂, hσ₀₁.add hσ₀₂, ?_, ?_, ?_⟩
  · exact fun j ↦ Fin.addCases (fun i ↦ by simpa only [Fin.addCases_left] using hg₁ i)
      (fun i ↦ by simpa only [Fin.addCases_right] using hg₂ i) j
  · exact fun j ↦ Fin.addCases (fun i ↦ by simpa only [Fin.addCases_left] using hs₁ i)
      (fun i ↦ by simpa only [Fin.addCases_right] using hs₂ i) j
  · rw [Fin.sum_univ_add]
    have hL : ∑ i : Fin m₁, Fin.addCases s₁ s₂ (Fin.castAdd m₂ i) *
        Fin.addCases g₁ g₂ (Fin.castAdd m₂ i) = ∑ i, s₁ i * g₁ i :=
      Finset.sum_congr rfl fun i _ ↦ by simp [Fin.addCases_left]
    have hR : ∑ i : Fin m₂, Fin.addCases s₁ s₂ (Fin.natAdd m₁ i) *
        Fin.addCases g₁ g₂ (Fin.natAdd m₁ i) = ∑ i, s₂ i * g₂ i :=
      Finset.sum_congr rfl fun i _ ↦ by simp [Fin.addCases_right]
    rw [hL, hR]; ring

private lemma totalDegree_aeval_mvX_le {σ : Type*} (i : σ) (p : ℝ[X]) :
    (Polynomial.aeval (MvPolynomial.X i : MvPolynomial σ ℝ) p).totalDegree ≤ p.natDegree := by
  have hsum : p = ∑ k ∈ Finset.range (p.natDegree + 1), Polynomial.monomial k (p.coeff k) :=
    p.as_sum_range' (p.natDegree + 1) (Nat.lt_succ_self _)
  conv_lhs => rw [hsum, map_sum]
  refine MvPolynomial.totalDegree_finsetSum_le fun k hk ↦ ?_
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_X,
    Polynomial.aeval_C, MvPolynomial.algebraMap_eq]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  exact (MvPolynomial.totalDegree_X_pow i k).le.trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))

private lemma isBoundedDegreeSOS_aeval_mvX {σ : Type*} (i : σ) {k : ℕ} {p : ℝ[X]}
    (hp : IsUniBoundedSOS k p) :
    IsBoundedDegreeSOS k (Polynomial.aeval (MvPolynomial.X i : MvPolynomial σ ℝ) p) := by
  rcases isUniBoundedSOS_iff.mp hp with ⟨m, f, hf, rfl⟩
  exact ⟨m, fun j ↦ Polynomial.aeval (MvPolynomial.X i) (f j),
    fun j ↦ (totalDegree_aeval_mvX_le i (f j)).trans (hf j),
    by rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [map_pow]⟩

private lemma isBoundedDegreeSOS_aeval_mvX_mul_mvX_sq {σ : Type*} (i j : σ) {k : ℕ} {p : ℝ[X]}
    (hp : IsUniBoundedSOS k p) :
    IsBoundedDegreeSOS (k + 1)
      (Polynomial.aeval (MvPolynomial.X i : MvPolynomial σ ℝ) p * MvPolynomial.X j ^ 2) := by
  rcases isUniBoundedSOS_iff.mp hp with ⟨m, f, hf, rfl⟩
  refine ⟨m, fun a ↦ Polynomial.aeval (MvPolynomial.X i) (f a) * MvPolynomial.X j, fun a ↦ ?_, ?_⟩
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_X]
    exact Nat.add_le_add_right ((totalDegree_aeval_mvX_le i (f a)).trans (hf a)) 1
  · rw [map_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ ↦ by rw [map_pow]; ring

private lemma totalDegree_neg_le {σ : Type*} (p : MvPolynomial σ ℝ) :
    (-p).totalDegree ≤ p.totalDegree := by
  rw [← neg_one_smul ℝ p]; exact MvPolynomial.totalDegree_smul_le _ _

private lemma totalDegree_sub_le {σ : Type*} (p q : MvPolynomial σ ℝ) :
    (p - q).totalDegree ≤ max p.totalDegree q.totalDegree := by
  rw [sub_eq_add_neg]
  exact (MvPolynomial.totalDegree_add p (-q)).trans (max_le_max_left _ (totalDegree_neg_le q))

private lemma aeval_mvX_C {σ : Type*} (i : σ) (c : ℝ) :
    Polynomial.aeval (MvPolynomial.X i : MvPolynomial σ ℝ) (C c) = MvPolynomial.C c := by
  change Polynomial.aeval (MvPolynomial.X i) (algebraMap ℝ ℝ[X] c) = MvPolynomial.C c
  rw [AlgHom.commutes, MvPolynomial.algebraMap_eq]

private lemma totalDegree_mul_le_two_mul {σ : Type*} {d : ℕ} {t g : MvPolynomial σ ℝ}
    (ht : IsBoundedDegreeSOS (d - 1) t) (hg : g.totalDegree ≤ 2) (hd : 1 ≤ d) :
    (t * g).totalDegree ≤ 2 * d := by
  refine (MvPolynomial.totalDegree_mul t g).trans ?_
  have := ht.totalDegree_le; omega

/-- Constraint set $S_\varepsilon^2 = \{\pm(1 - X_0^2 - X_1^2),\; 1 - \varepsilon + X_0 -
(1 - \varepsilon) X_1^2\}$ of the bivariate circle-and-parabola POP (`poppara`). -/
noncomputable def bivParaConstraintSet (ε : ℝ) : Set (MvPolynomial (Fin 2) ℝ) :=
  {1 - MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2,
    -(1 - MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2),
    MvPolynomial.C (1 - ε) + MvPolynomial.X 0 - MvPolynomial.C (1 - ε) * MvPolynomial.X 1 ^ 2}

lemma bivParaConstraintSet_def (ε : ℝ) : bivParaConstraintSet ε =
    {1 - MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2,
      -(1 - MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2),
      MvPolynomial.C (1 - ε) + MvPolynomial.X 0 - MvPolynomial.C (1 - ε) * MvPolynomial.X 1 ^ 2} :=
  rfl

@[simp, grind =] theorem mem_bivParaConstraintSet_iff {ε : ℝ} {g : MvPolynomial (Fin 2) ℝ} :
    g ∈ bivParaConstraintSet ε ↔
      g = 1 - MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2 ∨
      g = -(1 - MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2) ∨
      g = MvPolynomial.C (1 - ε) + MvPolynomial.X 0 -
        MvPolynomial.C (1 - ε) * MvPolynomial.X 1 ^ 2 := by
  simp [bivParaConstraintSet_def]

/-- **Bivariate `poppara` SOS lift**: for $d \ge 1$ and $\varepsilon \le 1$, any univariate
certificate $X \in \mathcal{M}(S_\varepsilon)_{2d}$ lifts explicitly to
$X_0 \in \mathcal{M}(S_\varepsilon^2)_{2d}$. -/
theorem mvX_zero_mem_mvTruncatedQuadraticModule_bivParaConstraintSet {d : ℕ} (hd : 1 ≤ d)
    {ε : ℝ} (hε : ε ≤ 1)
    (hmem : (X : ℝ[X]) ∈ truncatedQuadraticModule (univConstraintSet ε) d) :
    MvPolynomial.X 0 ∈ mvTruncatedQuadraticModule (bivParaConstraintSet ε) d := by
  obtain ⟨q, r, s, hq, hr, hs, hEq⟩ := mem_truncatedQuadraticModule_univConstraintSet_iff.mp hmem
  let φ : ℝ[X] →ₐ[ℝ] MvPolynomial (Fin 2) ℝ := Polynomial.aeval (MvPolynomial.X 0)
  have hq_sos : IsBoundedDegreeSOS d (φ q) :=
    isBoundedDegreeSOS_aeval_mvX 0 ((isIntBoundedSOS_natCast d q).mp hq)
  have hr_sos : IsBoundedDegreeSOS (d - 1) (φ r) :=
    isBoundedDegreeSOS_aeval_mvX 0 ((isIntBoundedSOS_sub_one_of_pos hd).mp hr)
  have hs_sos : IsBoundedDegreeSOS (d - 1) (φ s) :=
    isBoundedDegreeSOS_aeval_mvX 0 ((isIntBoundedSOS_sub_one_of_pos hd).mp hs)
  have hrX1_sos : IsBoundedDegreeSOS d (φ r * MvPolynomial.X 1 ^ 2) :=
    (show d = (d - 1) + 1 by omega) ▸
      isBoundedDegreeSOS_aeval_mvX_mul_mvX_sq 0 1 ((isIntBoundedSOS_sub_one_of_pos hd).mp hr)
  have hs_smul := hs_sos.smul (sub_nonneg.mpr hε)
  let g₀ : MvPolynomial (Fin 2) ℝ := 1 - MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2
  let g₁ : MvPolynomial (Fin 2) ℝ := -(1 - MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2)
  let g₂ : MvPolynomial (Fin 2) ℝ :=
    MvPolynomial.C (1 - ε) + MvPolynomial.X 0 - MvPolynomial.C (1 - ε) * MvPolynomial.X 1 ^ 2
  have hg₀_deg : g₀.totalDegree ≤ 2 := (totalDegree_sub_le _ _).trans
    (max_le ((totalDegree_sub_le _ _).trans (max_le (by simp) (by simp))) (by simp))
  have hg₁_deg : g₁.totalDegree ≤ 2 := (totalDegree_neg_le g₀).trans hg₀_deg
  have hg₂_deg : g₂.totalDegree ≤ 2 := by
    refine (totalDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact (MvPolynomial.totalDegree_add _ _).trans
        (max_le (by rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le _) (by simp))
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add, MvPolynomial.totalDegree_X_pow]
  refine mem_mvTruncatedQuadraticModule_iff.mpr
    ⟨φ q + φ r * MvPolynomial.X 1 ^ 2, 3, ![g₀, g₁, g₂], ![φ r, (1 - ε) • φ s, φ s],
      hq_sos.add hrX1_sos, ?_, ?_, ?_⟩
  · intro j; fin_cases j <;> simp [g₀, g₁, g₂]
  · intro j; fin_cases j
    · exact ⟨hr_sos.mono (Nat.sub_le d 1), totalDegree_mul_le_two_mul hr_sos hg₀_deg hd⟩
    · exact ⟨hs_smul.mono (Nat.sub_le d 1), totalDegree_mul_le_two_mul hs_smul hg₁_deg hd⟩
    · exact ⟨hs_sos.mono (Nat.sub_le d 1), totalDegree_mul_le_two_mul hs_sos hg₂_deg hd⟩
  · have hφ := congr_arg φ hEq
    have hφX : φ X = MvPolynomial.X 0 := Polynomial.aeval_X _
    have hφC : ∀ c : ℝ, φ (C c) = MvPolynomial.C c := aeval_mvX_C 0
    simp only [map_add, map_mul, map_sub, map_one, map_pow, hφX, hφC] at hφ
    rw [Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, g₀, g₁, g₂]
    rw [MvPolynomial.smul_eq_C_mul, map_sub, map_one]
    linear_combination hφ

/-- Separable $n$-variate constraint set $\{1 - X_i^2,\; X_i + (1 - \varepsilon) X_i^2 :
i \in \mathrm{Fin}\,n\}$ in $\mathbb{R}[X_0, \dots, X_{n-1}]$. -/
noncomputable def sepUnivConstraintSet (n : ℕ) (ε : ℝ) : Set (MvPolynomial (Fin n) ℝ) :=
  {p | ∃ i : Fin n, p = 1 - MvPolynomial.X i ^ 2 ∨
    p = MvPolynomial.X i + MvPolynomial.C (1 - ε) * MvPolynomial.X i ^ 2}

lemma sepUnivConstraintSet_def (n : ℕ) (ε : ℝ) : sepUnivConstraintSet n ε =
    {p | ∃ i : Fin n, p = 1 - MvPolynomial.X i ^ 2 ∨
      p = MvPolynomial.X i + MvPolynomial.C (1 - ε) * MvPolynomial.X i ^ 2} := rfl

@[simp, grind =] theorem mem_sepUnivConstraintSet_iff {n : ℕ} {ε : ℝ} {p : MvPolynomial (Fin n) ℝ} :
    p ∈ sepUnivConstraintSet n ε ↔ ∃ i : Fin n, p = 1 - MvPolynomial.X i ^ 2 ∨
      p = MvPolynomial.X i + MvPolynomial.C (1 - ε) * MvPolynomial.X i ^ 2 := Iff.rfl

private lemma natDegree_aeval_const_X_le {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    (MvPolynomial.aeval (fun _ : Fin n ↦ (X : ℝ[X])) p).natDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  refine (Polynomial.natDegree_sum_le p.support _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun e he ↦ ?_⟩
  rw [Function.comp_apply, MvPolynomial.aeval_monomial, algebraMap_eq]
  have hprod : (e.prod fun _ k ↦ (X : ℝ[X]) ^ k) = X ^ (e.sum fun _ k ↦ k) := by
    rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum]; rfl
  rw [hprod]
  exact natDegree_C_mul_X_pow_le (p.coeff e) _ |>.trans (MvPolynomial.le_totalDegree he)

private lemma isUniBoundedSOS_aeval_const_X {n d : ℕ} {q : MvPolynomial (Fin n) ℝ}
    (hq : IsBoundedDegreeSOS d q) :
    IsUniBoundedSOS d (MvPolynomial.aeval (fun _ : Fin n ↦ (X : ℝ[X])) q) := by
  rcases isBoundedDegreeSOS_iff.mp hq with ⟨k, h, hk, rfl⟩
  exact ⟨k, fun j ↦ MvPolynomial.aeval (fun _ : Fin n ↦ (X : ℝ[X])) (h j),
    fun j ↦ (natDegree_aeval_const_X_le (h j)).trans (hk j),
    by rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [map_pow]⟩

/-- **Separable $n$-variate POP equivalence**: for $n \ge 1$, the sum $X_0 + \dots + X_{n-1}$
belongs to the order-$d$ multivariate truncated quadratic module generated by
`sepUnivConstraintSet n ε` if and only if $X \in \mathcal{M}(S_\varepsilon)_{2d}$. -/
theorem sum_mvX_mem_mvTruncatedQuadraticModule_iff {n d : ℕ} (hn : 1 ≤ n) {ε : ℝ} :
    (∑ i : Fin n, MvPolynomial.X i : MvPolynomial (Fin n) ℝ) ∈
        mvTruncatedQuadraticModule (sepUnivConstraintSet n ε) d ↔
      (X : ℝ[X]) ∈ truncatedQuadraticModule (univConstraintSet ε) d := by
  refine ⟨fun hmem ↦ ?_, fun hmem ↦ ?_⟩
  · rcases mem_mvTruncatedQuadraticModule_iff.mp hmem with ⟨σ₀, m, g, s, hσ₀, hg, hs, hEq⟩
    let ψ : MvPolynomial (Fin n) ℝ →ₐ[ℝ] ℝ[X] := MvPolynomial.aeval (fun _ : Fin n ↦ (X : ℝ[X]))
    have hψC : ∀ c : ℝ, ψ (MvPolynomial.C c) = C c := fun c ↦ by
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]; rfl
    have hsum_eq : ψ (∑ i : Fin n, MvPolynomial.X i) = (n : ℝ) • X := by
      rw [map_sum]
      simp only [ψ, MvPolynomial.aeval_X, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
        smul_eq_C_mul, map_natCast]
    have hψ_Eq := congr_arg ψ hEq
    rw [hsum_eq, map_add, map_sum] at hψ_Eq
    have hg_mem : ∀ j, ψ (g j) ∈ univConstraintSet ε := fun j ↦ by
      rcases mem_sepUnivConstraintSet_iff.mp (hg j) with ⟨i, hi | hi⟩
      · rw [hi]; simp [ψ, circleConstraintPoly_def]
      · rw [hi]; simp [ψ, hψC, parabolaConstraintPoly_def]
    have hmul_mem : (n : ℝ) • X ∈ truncatedQuadraticModule (univConstraintSet ε) d := by
      rw [mem_truncatedQuadraticModule_iff]
      refine ⟨ψ σ₀, m, fun j ↦ ψ (g j), fun j ↦ ψ (s j),
        isUniBoundedSOS_aeval_const_X hσ₀, hg_mem, fun j ↦ ?_, ?_⟩
      · refine ⟨isUniBoundedSOS_aeval_const_X (hs j).1, natDegree_le_iff_degree_le.mp ?_⟩
        rw [← map_mul]; exact (natDegree_aeval_const_X_le _).trans (hs j).2
      · rw [hψ_Eq]; congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [map_mul]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hscaled := smul_mem_truncatedQuadraticModule (inv_nonneg.mpr hn_pos.le) hmul_mem
    rwa [smul_smul, inv_mul_cancel₀ hn_pos.ne', one_smul] at hscaled
  · have hd : 1 ≤ d := by
      by_contra hd0
      have hd_eq : d = 0 := by omega
      subst hd_eq
      exact not_mem_truncatedQuadraticModule_zero_X_sub_C ε 0 (by simpa using hmem)
    obtain ⟨q, r, s, hq, hr, hs, hEq⟩ := mem_truncatedQuadraticModule_univConstraintSet_iff.mp hmem
    have hcomp : ∀ i : Fin n,
        MvPolynomial.X i ∈ mvTruncatedQuadraticModule (sepUnivConstraintSet n ε) d := by
      intro i
      let φ : ℝ[X] →ₐ[ℝ] MvPolynomial (Fin n) ℝ := Polynomial.aeval (MvPolynomial.X i)
      have hφ_Eq := congr_arg φ hEq
      have hφX : φ X = MvPolynomial.X i := Polynomial.aeval_X _
      have hφC : ∀ c : ℝ, φ (C c) = MvPolynomial.C c := aeval_mvX_C i
      simp only [map_add, map_mul, map_sub, map_one, map_pow, hφX, hφC] at hφ_Eq
      let g₁ : MvPolynomial (Fin n) ℝ := 1 - MvPolynomial.X i ^ 2
      let g₂ : MvPolynomial (Fin n) ℝ :=
        MvPolynomial.X i + MvPolynomial.C (1 - ε) * MvPolynomial.X i ^ 2
      have hg₁_deg : g₁.totalDegree ≤ 2 :=
        (totalDegree_sub_le _ _).trans (max_le (by simp) (by simp))
      have hg₂_deg : g₂.totalDegree ≤ 2 := by
        refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [MvPolynomial.totalDegree_C, zero_add, MvPolynomial.totalDegree_X_pow]
      have hq_sos : IsBoundedDegreeSOS d (φ q) :=
        isBoundedDegreeSOS_aeval_mvX i ((isIntBoundedSOS_natCast d q).mp hq)
      have hr_sos : IsBoundedDegreeSOS (d - 1) (φ r) :=
        isBoundedDegreeSOS_aeval_mvX i ((isIntBoundedSOS_sub_one_of_pos hd).mp hr)
      have hs_sos : IsBoundedDegreeSOS (d - 1) (φ s) :=
        isBoundedDegreeSOS_aeval_mvX i ((isIntBoundedSOS_sub_one_of_pos hd).mp hs)
      refine mem_mvTruncatedQuadraticModule_iff.mpr
        ⟨φ q, 2, ![g₁, g₂], ![φ r, φ s], hq_sos, ?_, ?_, ?_⟩
      · intro j; fin_cases j <;> exact mem_sepUnivConstraintSet_iff.mpr ⟨i, by simp [g₁, g₂]⟩
      · intro j; fin_cases j
        · exact ⟨hr_sos.mono (Nat.sub_le d 1), totalDegree_mul_le_two_mul hr_sos hg₁_deg hd⟩
        · exact ⟨hs_sos.mono (Nat.sub_le d 1), totalDegree_mul_le_two_mul hs_sos hg₂_deg hd⟩
      · rw [Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, g₁, g₂, map_sub, map_one]
        linear_combination hφ_Eq
    exact Finset.sum_induction MvPolynomial.X
      (fun p ↦ p ∈ mvTruncatedQuadraticModule (sepUnivConstraintSet n ε) d)
      (fun _ _ hp hq ↦ add_mem_mvTruncatedQuadraticModule hp hq)
      (zero_mem_mvTruncatedQuadraticModule _ _) fun i _ ↦ hcomp i

end MultivariateExtensions

section JointBenchmark

/-- **Joint intended-domain benchmark at $\varepsilon = 1/10$**: at $\varepsilon = 1/10 \in (0, 1]$,
the univariate feasible set is $[0, 1]$, the optimal value is $0$, $v_1(1/10) = -9/10$, orders
$d = 1$ and $d = 2$ are strictly inexact while order $d = 3$ is exact, and $\mathcal{M}(S_{1/10})$
is both saturated and stable. -/
theorem slow_convergence_benchmark_one_tenth :
    univFeasibleSet (1 / 10) = Set.Icc 0 1 ∧
    univOptVal (1 / 10) = 0 ∧
    relaxationVal 1 (1 / 10) = -9 / 10 ∧
    ¬ IsExactRelaxation 1 (1 / 10) ∧
    ¬ IsExactRelaxation 2 (1 / 10) ∧
    IsExactRelaxation 3 (1 / 10) ∧
    IsSaturatedQuadraticModule (univConstraintSet (1 / 10)) ∧
    IsStableQuadraticModule (univConstraintSet (1 / 10)) := by
  have hε_Ioc : (1 / 10 : ℝ) ∈ Set.Ioc 0 1 := ⟨by norm_num, by norm_num⟩
  have hsqrt3 : Real.sqrt 3 < 9 / 5 := by
    rw [show (9 / 5 : ℝ) = Real.sqrt ((9 / 5) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hnot2 : ¬ IsExactRelaxation 2 (1 / 10) := by
    rw [isExactRelaxation_iff_stepThreshold_le (by omega) hε_Ioc, stepThreshold_two]; linarith
  have hex3 : IsExactRelaxation 3 (1 / 10) :=
    (isExactRelaxation_iff_stepThreshold_le (by omega) hε_Ioc).mpr
      ((stepThreshold_succ_le_inv_pow 2).trans (by norm_num))
  refine ⟨univFeasibleSet_eq_Icc hε_Ioc, univOptVal_eq_zero hε_Ioc.1, ?_,
    not_isExactRelaxation_one ⟨by norm_num, by norm_num⟩, hnot2, hex3,
    isSaturatedQuadraticModule_univConstraintSet hε_Ioc,
    isStableQuadraticModule_univConstraintSet hε_Ioc⟩
  rw [relaxationVal_one_eq ⟨by norm_num, by norm_num⟩]; norm_num

end JointBenchmark

end Papers.arxiv_2403_08329

