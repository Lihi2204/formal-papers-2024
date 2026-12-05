module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Bovier, Lisa Hartung, Frank den
   Hollander, "Self-repellent branching random walk", arXiv:2407.15533,
   https://arxiv.org/abs/2407.15533. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2407_15533.OddDirichlet
public import Papers.arxiv_2407_15533.Repulsion
public import Papers.arxiv_2407_15533.UpperBound

/-!
# Self-Repellent Branching Random Walk: Concrete Source Discrepancy Counterexamples

Genuine counterexample configurations on the deterministic binary branching tree `binGen`
demonstrating the compiled source discrepancies identified in `arXiv:2407.15533`
(`explosion-arxiv.tex`). Formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2407_15533.erratum_lisa_104_counterexample`: concrete harmonic configuration at
  $M = 1, n = 1, z = [1]$ showing that equation `\label{lisa.104}` with exponent $2^{M-n} - 1$
  evaluates to $0 \ne 1 = S(z)$, whereas the corrected exponent $2^{M-n+1} - 1$ yields $1$.
* `Papers.arxiv_2407_15533.erratum_solution_1_counterexample`: witnesses refuting Lemma
  `\label{solution.1}` (`\label{solution.2}` at $M = 2, n = 1$ and `\label{solution.22}` at
  $M = 3, n = 2$, plus the denominator vanishing $2^{M-M}-1 = 0$ in $b_M$).
* `Papers.arxiv_2407_15533.erratum_error_1_counterexample`: nonnegative boundary data at
  $M = 4, n = 3$ showing $\mathrm{dirichletSol}\ u\ 4\ z = \frac{2}{35} < \frac{37}{420} =
  \mathrm{dirichletApprox}\ u\ 4\ z$ and $\frac{37}{420} > (1 + 2^{-1})\frac{2}{35}$, refuting
  both the direction and the $1 + 2^{-M+n}$ factor in `\label{error.1}`.
* `Papers.arxiv_2407_15533.erratum_direxpl_branch_false_counterexample`: witness on the
  negative branch $z = [0]$ showing unbounded deviation from `\label{solution.100}` and relative
  error $> 2$ against `\label{solution.100extra}`, confirming `\label{Direxpl}` requires
  $z_1 = 1$.
* `Papers.arxiv_2407_15533.erratum_direxpl_ray_counterexample`: ray witness at $n = 2$ showing
  that for all $M \ge 5$ and $\varepsilon > 0$, $h^{\mathrm{Dir}}([1, 1]) \le \varepsilon
  2^{M-2} + 2\varepsilon$, separating its leading coefficient $\frac{1}{2}\varepsilon 2^{M-1}$
  from the simplified formula $\frac{3}{4}\varepsilon 2^{M-1}$ in `\label{Direxpl}`.
* `Papers.arxiv_2407_15533.erratum_cost_101_counterexample`: exact evaluation at $M = 2,
  \varepsilon = 1$ showing $S_{\mathrm{spr}}(h^{\mathrm{Dir}}, \mathbb{T}^{(2)}) = \frac{7}{6} <
  4 = \varepsilon^2 2^{2M-4} / (1 - 2^{-M+1})^2$, refuting the lower bound in `\label{cost.101}`.
* `Papers.arxiv_2407_15533.erratum_conjecture_1_half_factor_counterexample`: asymptotic
  refutation of `\label{conjecture.2}` showing that at $\varepsilon = 1$ the deviation
  $|S_{\mathrm{spr}}(h^{\mathrm{Dir}}, \mathbb{T}^{(M)}) - 2^{2M-3}|$ eventually exceeds
  $C M^2 2^M$ for every $C \in \mathbb{R}$, due to the omitted $\frac{1}{2}$ factor in
  `\label{anton.2}`.
* `Papers.arxiv_2407_15533.erratum_flat_1_unscaled_counterexample`: concrete generation-$1$
  configuration in $[0, 1]$ of unscaled length $2^K = 1$ with $\varepsilon = 1/2$ having $0 < 2$
  collisions, showing that `\label{flat.1}` requires the scale factor $\varepsilon$ in the
  confinement width $\varepsilon 2^K$.
* `Papers.arxiv_2407_15533.erratum_flat_1_closed_interval_counterexample`: concrete generation-$1$
  configuration in the closed interval $[0, \varepsilon 2^K] = [0, 1]$ at $\varepsilon = 1, K = 0$
  having $0 < 2$ collisions, showing that `\label{flat.1}` requires excluding the right endpoint
  (half-open confinement $[a, a + \varepsilon 2^K)$ or strict spread $L_n < \varepsilon 2^K$).
* `Papers.arxiv_2407_15533.erratum_lowerbound_20_counterexample`: explicit frozen-Dirichlet
  construction for all $\beta, \varepsilon > 0$ and all sufficiently large $N$ achieving
  $S(h, \mathbb{T}^{(N)}) \le \frac{33}{32}(\beta\varepsilon)^{2/3} 2^{4N/3}$ with
  $\frac{33}{32} + \frac{1}{64} < \frac{2}{3} 2^{2/3}$, refuting `\label{lowerbound.20}`.
* `Papers.arxiv_2407_15533.erratum_main_1_unrestricted_beta_counterexample`: explicit family at
  $N = 1, \varepsilon = 1$ showing that without restricting $\beta / \varepsilon^2 \le C_0 2^N$
  (or taking $N \ge N_0(\beta, \varepsilon)$), for every $c > 0$ there exists $\beta > 0$ whose
  global minimizer has total cost strictly below $c (\beta \varepsilon)^{2/3} 2^{4N/3}$.
* `Papers.arxiv_2407_15533.erratum_main_3_unrooted_counterexample`: translation-shift witness
  showing that for every $\beta \ge 0$, $\varepsilon$, $R$, and $N$, there exists an unrooted
  global cost minimizer with $|h(z)| > R$ for every $z \in \mathbb{T}^{(N)}$, confirming that
  Theorem `\label{main.3}(ii)`–`(iii)` requires the root normalization $h(\emptyset) = 0$.

## Source correspondence

* `\label{lisa.104}` (line 617 of `explosion-arxiv.tex`): `erratum_lisa_104_counterexample`.
* `\label{solution.1}`, `\label{solution.22}` (lines 659–672):
  `erratum_solution_1_counterexample`.
* `\label{error.1}` (lines 727–734): `erratum_error_1_counterexample`.
* `\label{Direxpl}`, `\label{solution.100extra}` (lines 753–879):
  `erratum_direxpl_branch_false_counterexample`, `erratum_direxpl_ray_counterexample`.
* `\label{cost.101}`, `\label{up-low.101}` (lines 912–919): `erratum_cost_101_counterexample`.
* `\label{conjecture.1}`, `\label{anton.2}` (lines 959, 969, 989):
  `erratum_conjecture_1_half_factor_counterexample`.
* `\label{flat.1}` (lines 1039–1045 of `explosion-arxiv.tex`):
  `erratum_flat_1_unscaled_counterexample`, `erratum_flat_1_closed_interval_counterexample`.
* `\label{lowerbound.1}`, `\label{lowerbound.20}` (lines 1052–1061):
  `erratum_lowerbound_20_counterexample`.
* `\label{main.1}` (lines 407–410 of `explosion-arxiv.tex`):
  `erratum_main_1_unrestricted_beta_counterexample`.
* `\label{main.3}(ii)`–`(iii)` (lines 427–438 of `explosion-arxiv.tex`):
  `erratum_main_3_unrooted_counterexample`.
-/

public section

namespace Papers.arxiv_2407_15533

private lemma binGen_one_eq : binGen 1 = {[false], [true]} := by
  ext w
  rw [mem_binGen_iff]
  cases w with
  | nil => simp
  | cons b ws => cases ws <;> cases b <;> simp

private lemma collisionCountAt_one_eq_zero_of_abs_ge {h : List Bool → ℝ} {ε : ℝ}
    (hdist : ε ≤ |h [false] - h [true]|) :
    collisionCountAt h ε 1 = 0 := by
  rw [collisionCountAt_eq_zero_iff, binGen_one_eq]
  intro z hz y hy hne
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz hy
  rcases hz with rfl | rfl <;> rcases hy with rfl | rfl
  · exact False.elim (hne rfl)
  · exact hdist
  · rwa [abs_sub_comm]
  · exact False.elim (hne rfl)

/-- Counterexample to the unadjusted exponent $2^{M-n} - 1$ in `\label{lisa.104}` and
`\label{solution.1}` (lines 617, 660 of `explosion-arxiv.tex`): at $M = 1$, $n = 1$, and
$z = [\mathrm{true}]$, the harmonic configuration $h = u = \mathbf{1}_{\{[\mathrm{true}]\}}$ has
`descendantBoundarySum u 1 [true] = 1` and `treeIncr h [true] = 1`, whereas the source formula
with exponent $1 - 1 = 0$ evaluates to $0 \ne 1$ and the corrected exponent $1 - 1 + 1 = 1$
evaluates to $1$. -/
theorem erratum_lisa_104_counterexample :
    ∃ h u : List Bool → ℝ,
      h [] = 0 ∧ h [false] = 0 ∧ h [true] = 1 ∧
      IsTreeHarmonic h 1 u ∧
      descendantBoundarySum u 1 [true] = 1 ∧
      treeIncr h [true] = 1 ∧
      (2 : ℝ) ^ (1 - 1) * (∑ j ∈ Finset.Icc 1 0, treeIncr h ([true].take j)) +
          ((2 : ℝ) ^ (1 - 1) - 1) * treeIncr h [true] = 0 ∧
      (2 : ℝ) ^ (1 - 1) * (∑ j ∈ Finset.Icc 1 0, treeIncr h ([true].take j)) +
          ((2 : ℝ) ^ (1 - 1 + 1) - 1) * treeIncr h [true] = 1 := by
  let u : List Bool → ℝ := fun w ↦ if w = [true] then 1 else 0
  refine ⟨u, u, by simp [u], by simp [u], by simp [u], ?_, ?_, ?_, ?_, ?_⟩
  · rw [isTreeHarmonic_iff]
    refine ⟨by simp [u], fun _ _ ↦ rfl, fun n hn ↦ ?_⟩
    simp at hn
  · rw [descendantBoundarySum_of_length_eq u (M := 1) (z := [true]) rfl]
    simp [u]
  · rw [treeIncr_apply]
    simp [u]
  · simp
  · simp [treeIncr_apply, u]
    norm_num

private lemma nat_sq_add_one_le_two_pow_succ (n : ℕ) : n ^ 2 + 1 ≤ 2 ^ (n + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn1
    · norm_num
    · have hcase : n = 1 ∨ 2 ≤ n := by omega
      rcases hcase with rfl | hn2
      · norm_num
      · have hsq : (n + 1) ^ 2 + 1 ≤ 2 * (n ^ 2 + 1) := by nlinarith
        have hp : 2 ^ (n + 1 + 1) = 2 * 2 ^ (n + 1) := pow_succ' 2 (n + 1)
        omega

/-- Counterexample to the omitted $\frac{1}{2}$ factor in `\label{anton.2}` and
`\label{conjecture.2}` (`explosion-arxiv.tex` lines 959, 969, 989): at $\varepsilon = 1$, for
every $C \in \mathbb{R}$ there exists $M \ge 1$ such that the deviation
$|S_{\mathrm{spr}}(h^{\mathrm{Dir}}, \mathbb{T}^{(M)}) - 2^{2M-3}|$ strictly exceeds
$C M^2 2^M$, refuting $S_{\mathrm{spr}}(h^{\mathrm{Dir}}, \mathbb{T}^{(M)}) =
2^{2M-3} + O(M^2 2^M)$. -/
theorem erratum_conjecture_1_half_factor_counterexample (C : ℝ) :
    ∃ M : ℕ, 1 ≤ M ∧
      C * (M : ℝ) ^ 2 * (2 : ℝ) ^ M <
        |spreadCost (oddDirichletSol M 1) M - (2 : ℝ) ^ (2 * M - 3)| := by
  obtain ⟨K, hK⟩ := exists_nat_gt (max C 0 + 4)
  let M : ℕ := 2 * K + 14
  have hM1 : 1 ≤ M := by omega
  have hM14 : 14 ≤ M := by omega
  refine ⟨M, hM1, ?_⟩
  have hsq : M ^ 2 + 1 ≤ 2 ^ (K + 10) := by
    have h1 := nat_sq_add_one_le_two_pow_succ (K + 7)
    have h2 : M ^ 2 + 1 ≤ 4 * ((K + 7) ^ 2 + 1) := by
      dsimp [M]
      nlinarith
    have h3 : 4 * 2 ^ (K + 7 + 1) = 2 ^ (K + 10) := by
      rw [show K + 10 = (K + 7 + 1) + 2 by omega, pow_add]
      ring
    omega
  have hKpow : K < 2 ^ K := Nat.lt_two_pow_self
  have hM_bound_nat : K * (M ^ 2 + 1) < 2 ^ (M - 4) := by
    have h1 : K * (M ^ 2 + 1) ≤ K * 2 ^ (K + 10) := Nat.mul_le_mul_left K hsq
    have h2 : K * 2 ^ (K + 10) < 2 ^ K * 2 ^ (K + 10) :=
      Nat.mul_lt_mul_of_pos_right hKpow (by positivity)
    have h3 : 2 ^ K * 2 ^ (K + 10) = 2 ^ (M - 4) := by
      rw [← pow_add]
      congr 1
      omega
    omega
  have hM_bound : (max C 0 + 4) * ((M : ℝ) ^ 2 + 1) < (2 : ℝ) ^ (M - 4) := by
    have hnat_real : (K : ℝ) * ((M : ℝ) ^ 2 + 1) < (2 : ℝ) ^ (M - 4) := by
      exact_mod_cast hM_bound_nat
    have hpos : (0 : ℝ) < (M : ℝ) ^ 2 + 1 := by positivity
    exact (mul_lt_mul_of_pos_right hK hpos).trans hnat_real
  have hasymp := spreadCost_oddDirichletSol_asymptotic hM1 (1 : ℝ)
  rw [one_pow, one_mul, mul_one] at hasymp
  have hpow_split : (2 : ℝ) ^ (2 * M - 3) - (2 : ℝ) ^ (2 * M - 4) = (2 : ℝ) ^ (2 * M - 4) := by
    have h1 : (2 : ℝ) ^ (2 * M - 3) = 2 * (2 : ℝ) ^ (2 * M - 4) := by
      rw [show 2 * M - 3 = (2 * M - 4) + 1 by omega, pow_succ']
    linarith
  have hpow_fac : (2 : ℝ) ^ (2 * M - 4) = (2 : ℝ) ^ (M - 4) * (2 : ℝ) ^ M := by
    rw [← pow_add]
    congr 1
    omega
  have htri : (2 : ℝ) ^ (2 * M - 4) -
      |spreadCost (oddDirichletSol M 1) M - (2 : ℝ) ^ (2 * M - 4)| ≤
      |spreadCost (oddDirichletSol M 1) M - (2 : ℝ) ^ (2 * M - 3)| := by
    have hsub := abs_sub_abs_le_abs_sub ((2 : ℝ) ^ (2 * M - 3) - (2 : ℝ) ^ (2 * M - 4))
      (spreadCost (oddDirichletSol M 1) M - (2 : ℝ) ^ (2 * M - 4))
    have heq : (2 : ℝ) ^ (2 * M - 3) - (2 : ℝ) ^ (2 * M - 4) -
        (spreadCost (oddDirichletSol M 1) M - (2 : ℝ) ^ (2 * M - 4)) =
        -((spreadCost (oddDirichletSol M 1) M - (2 : ℝ) ^ (2 * M - 3))) := by ring
    rw [heq, abs_neg, hpow_split, abs_of_pos (by positivity)] at hsub
    exact hsub
  have h2M_pos : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
  have hmul_bound : (max C 0 + 4) * ((M : ℝ) ^ 2 + 1) * (2 : ℝ) ^ M < (2 : ℝ) ^ (2 * M - 4) := by
    rw [hpow_fac]
    exact mul_lt_mul_of_pos_right hM_bound h2M_pos
  have hC_le : C * (M : ℝ) ^ 2 * (2 : ℝ) ^ M ≤
      max C 0 * ((M : ℝ) ^ 2 + 1) * (2 : ℝ) ^ M := by
    have hCmax : C ≤ max C 0 := le_max_left C 0
    have hmax_nn : 0 ≤ max C 0 := le_max_right C 0
    have hsq_le : (M : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 + 1 := by linarith
    have h1 : C * (M : ℝ) ^ 2 ≤ max C 0 * ((M : ℝ) ^ 2 + 1) := by nlinarith
    exact mul_le_mul_of_nonneg_right h1 h2M_pos.le
  linarith

/-- Ray witness refuting the simplified all-ones formula $1 - n 2^{-n-1}$ in `\label{Direxpl}`
(`explosion-arxiv.tex` lines 765 and 873): at $n = 2$ along `[true, true]`, for every $M \ge 5$
and $\varepsilon > 0$, `oddDirichletApprox M ε [true, true]` equals
$\frac{1}{2} \varepsilon 2^{M-1}$ (using $1 - (n+2) 2^{-n-1}$) rather than
$\frac{3}{4} \varepsilon 2^{M-1}$ (using $1 - n 2^{-n-1}$), and the exact Dirichlet solution
satisfies $h^{\mathrm{Dir}}([1, 1]) \le \frac{1}{2}\varepsilon 2^{M-1} + 2\varepsilon <
\frac{3}{4}\varepsilon 2^{M-1}$. -/
theorem erratum_direxpl_ray_counterexample {M : ℕ} (hM : 5 ≤ M) {ε : ℝ} (hε : 0 < ε) :
    oddDirichletApprox M ε [true, true] =
      ε * (2 : ℝ) ^ (M - 1) * (1 - ((2 : ℝ) + 2) * (2 : ℝ) ^ (-((2 : ℤ) + 1))) ∧
    oddDirichletApprox M ε [true, true] = (1 / 2 : ℝ) * (ε * (2 : ℝ) ^ (M - 1)) ∧
    oddDirichletSol M ε [true, true] ≤ (1 / 2 : ℝ) * (ε * (2 : ℝ) ^ (M - 1)) + 2 * ε ∧
    (1 / 2 : ℝ) * (ε * (2 : ℝ) ^ (M - 1)) + 2 * ε <
      ε * (2 : ℝ) ^ (M - 1) * (1 - (2 : ℝ) * (2 : ℝ) ^ (-((2 : ℤ) + 1))) := by
  have hrep := oddDirichletApprox_replicate_true M ε (n := 2) (by omega)
  have hrep1 := oddDirichletApprox_replicate_true M 1 (n := 2) (by omega)
  have hval_src : (1 : ℝ) - (2 : ℝ) * (2 : ℝ) ^ (-((2 : ℤ) + 1)) = 3 / 4 := by norm_num
  have heq_list : List.replicate 2 true = [true, true] := rfl
  rw [heq_list] at hrep hrep1
  have hrep_exact : oddDirichletApprox M ε [true, true] =
      ε * (2 : ℝ) ^ (M - 1) * (1 - ((2 : ℝ) + 2) * (2 : ℝ) ^ (-((2 : ℤ) + 1))) := by
    simpa using hrep
  have hhalf : oddDirichletApprox M ε [true, true] = (1 / 2 : ℝ) * (ε * (2 : ℝ) ^ (M - 1)) := by
    rw [hrep_exact]
    norm_num
    ring
  have hhalf1 : oddDirichletApprox M 1 [true, true] = (2 : ℝ) ^ (M - 2) := by
    have hrep1_exact : oddDirichletApprox M 1 [true, true] =
        1 * (2 : ℝ) ^ (M - 1) * (1 - ((2 : ℝ) + 2) * (2 : ℝ) ^ (-((2 : ℤ) + 1))) := by
      simpa using hrep1
    rw [hrep1_exact]
    have hp : (2 : ℝ) ^ (M - 1) = 2 * (2 : ℝ) ^ (M - 2) := by
      rw [show M - 1 = (M - 2) + 1 by omega, pow_succ']
    norm_num
    rw [hp]
    ring
  have happrox := oddDirichletSol_approx (M := M) (n := 2) ε (by omega) (by omega)
    (mem_binGen_iff.mpr (rfl : ([true, true] : List Bool).length = 2)) rfl
  rw [hhalf, hhalf1, abs_of_pos hε] at happrox
  have herr : 2 * (2 : ℝ) ^ (-((M : ℤ) - ((2 : ℕ) : ℤ))) * ε * (2 : ℝ) ^ (M - 2) = 2 * ε := by
    rw [← zpow_natCast (2 : ℝ) (M - 2),
      show ((M - 2 : ℕ) : ℤ) = (M : ℤ) - ((2 : ℕ) : ℤ) by omega]
    calc 2 * (2 : ℝ) ^ (-((M : ℤ) - ((2 : ℕ) : ℤ))) * ε *
          (2 : ℝ) ^ ((M : ℤ) - ((2 : ℕ) : ℤ))
        = 2 * ε * ((2 : ℝ) ^ (-((M : ℤ) - ((2 : ℕ) : ℤ))) *
            (2 : ℝ) ^ ((M : ℤ) - ((2 : ℕ) : ℤ))) := by ring
      _ = 2 * ε * 1 := by
          rw [← zpow_add₀ (by norm_num), neg_add_cancel, zpow_zero]
      _ = 2 * ε := mul_one _
  rw [herr] at happrox
  have hsol_le : oddDirichletSol M ε [true, true] ≤
      (1 / 2 : ℝ) * (ε * (2 : ℝ) ^ (M - 1)) + 2 * ε := by
    linarith [(abs_le.mp happrox).2]
  have hgap : (16 : ℝ) ≤ (2 : ℝ) ^ (M - 1) := by
    have h1 : (2 : ℝ) ^ 4 ≤ (2 : ℝ) ^ (M - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    norm_num at h1 ⊢
    exact h1
  refine ⟨hrep_exact, hhalf, hsol_le, ?_⟩
  rw [hval_src]
  nlinarith

/-- Counterexample to the unscaled confinement width "$2^K$" in `\label{flat.1}` (lines 1039–1045
of `explosion-arxiv.tex`): for $N = 1$, $n = 1$, $K = 0$, $\beta = 1$, and $\varepsilon = 1/2$,
the configuration $h = \mathbf{1}_{\{[\mathrm{true}]\}}$ places all generation-$1$ particles in
$[0, 1]$ of length $2^0 = 1$, yet incurs `0` collisions instead of at least
$2^0 \cdot 2^1 (2^1 - 1) = 2$. -/
theorem erratum_flat_1_unscaled_counterexample :
    ∃ h : List Bool → ℝ,
      h [] = 0 ∧ h [false] = 0 ∧ h [true] = 1 ∧
      (∀ z ∈ binGen 1, h z ∈ Set.Icc (0 : ℝ) ((2 : ℝ) ^ 0)) ∧
      collisionCountAt h (1 / 2) 1 = 0 ∧
      collisionCountAt h (1 / 2) 1 < 2 ^ 0 * (2 ^ (1 - 0) * (2 ^ (1 - 0) - 1)) := by
  let h : List Bool → ℝ := fun z ↦ if z = [true] then 1 else 0
  have hcol : collisionCountAt h (1 / 2) 1 = 0 :=
    collisionCountAt_one_eq_zero_of_abs_ge (by norm_num [h])
  refine ⟨h, by simp [h], by simp [h], by simp [h], ?_, hcol, ?_⟩
  · intro z hz
    rw [binGen_one_eq] at hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> simp [h]
  · rw [hcol]
    norm_num

/-- Counterexample to closed-interval confinement $[0, \varepsilon 2^K]$ in `\label{flat.1}`
(lines 1039–1045 of `explosion-arxiv.tex`): for $N = 1$, $n = 1$, $K = 0$, $\beta = 1$, and
$\varepsilon = 1$, the configuration $h = \mathbf{1}_{\{[\mathrm{true}]\}}$ places all
generation-$1$ particles in the closed interval $[0, 1 \cdot 2^0] = [0, 1]$, yet incurs `0`
collisions instead of at least $2^0 \cdot 2^1 (2^1 - 1) = 2$. -/
theorem erratum_flat_1_closed_interval_counterexample :
    ∃ h : List Bool → ℝ,
      h [] = 0 ∧ h [false] = 0 ∧ h [true] = 1 ∧
      (∀ z ∈ binGen 1, h z ∈ Set.Icc (0 : ℝ) (1 * (2 : ℝ) ^ 0)) ∧
      collisionCountAt h 1 1 = 0 ∧
      collisionCountAt h 1 1 < 2 ^ 0 * (2 ^ (1 - 0) * (2 ^ (1 - 0) - 1)) := by
  let h : List Bool → ℝ := fun z ↦ if z = [true] then 1 else 0
  have hcol : collisionCountAt h 1 1 = 0 :=
    collisionCountAt_one_eq_zero_of_abs_ge (by norm_num [h])
  refine ⟨h, by simp [h], by simp [h], by simp [h], ?_, hcol, ?_⟩
  · intro z hz
    rw [binGen_one_eq] at hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> simp [h]
  · rw [hcol]
    norm_num

/-- Counterexample to dropping the parameter-regime restriction
$\beta / \varepsilon^2 \le C_0 2^N$ in Theorem `\label{main.1}` (lines 407–410 of
`explosion-arxiv.tex`): at $N = 1$ and $\varepsilon = 1$, for every $c > 0$, choosing
$\beta = \max(1, (1/(4c))^3 + 1)$ yields $\beta > 0$ and a configuration $h$ (hence every global
minimizer) with total cost at most $1/4 < c (\beta \varepsilon)^{2/3} 2^{4N/3}$. -/
theorem erratum_main_1_unrestricted_beta_counterexample {c : ℝ} (hc : 0 < c) :
    ∃ β : ℝ, 0 < β ∧
      ∃ h : List Bool → ℝ,
        h [] = 0 ∧ h [false] = -(1 / 2) ∧ h [true] = 1 / 2 ∧
        totalCost h β 1 1 = 1 / 4 ∧
        totalCost h β 1 1 <
          c * (β * 1) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ ((4 : ℝ) * (1 : ℝ) / 3) ∧
        ∀ hMin : List Bool → ℝ, IsCostMinimizer hMin β 1 1 →
          totalCost hMin β 1 1 <
            c * (β * 1) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ ((4 : ℝ) * (1 : ℝ) / 3) := by
  let β : ℝ := max 1 ((1 / (4 * c)) ^ 3 + 1)
  let h : List Bool → ℝ := fun z ↦
    if z = [false] then -(1 / 2 : ℝ) else if z = [true] then 1 / 2 else 0
  have hβ_one : 1 ≤ β := le_max_left _ _
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one hβ_one
  have hcost : totalCost h β 1 1 = 1 / 4 := by
    have hspr : spreadCost h 1 = 1 / 4 := by
      rw [spreadCost_def, Finset.sum_range_one, genSpreadCost_def, binGen_zero,
        Finset.sum_singleton]
      norm_num [h]
    have hcol : collisionCountAt h 1 1 = 0 :=
      collisionCountAt_one_eq_zero_of_abs_ge (by norm_num [h])
    rw [totalCost_def, hspr, repulsionCost_def, totalCollisionTime_def]
    have hIcc : Finset.Icc 1 1 = {1} := rfl
    rw [hIcc, Finset.sum_singleton, hcol]
    norm_num
  have hlt : (1 / 4 : ℝ) < c * (β * 1) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ ((4 : ℝ) * (1 : ℝ) / 3) := by
    have htwo_ge : 1 ≤ (2 : ℝ) ^ ((4 : ℝ) * (1 : ℝ) / 3) :=
      Real.one_le_rpow (by norm_num) (by norm_num)
    have hβ_rpow_ge : 1 ≤ (β * 1) ^ ((2 : ℝ) / 3) :=
      Real.one_le_rpow (by linarith) (by norm_num)
    by_cases hc4 : 1 / 4 < c
    · have h1 : c ≤ c * (β * 1) ^ ((2 : ℝ) / 3) := by nlinarith
      nlinarith
    · push Not at hc4
      have hinv_pos : 0 < 1 / (4 * c) := by positivity
      have hinv_ge : 1 ≤ 1 / (4 * c) := (one_le_div (by positivity)).mpr (by linarith)
      have hcube_lt : (1 / (4 * c)) ^ 3 < β * 1 := by
        have h1 : (1 / (4 * c)) ^ 3 + 1 ≤ β := le_max_right _ _
        linarith
      have hrpow_lt : ((1 / (4 * c)) ^ 3) ^ ((2 : ℝ) / 3) < (β * 1) ^ ((2 : ℝ) / 3) :=
        Real.rpow_lt_rpow (by positivity) hcube_lt (by norm_num)
      have hrpow_eq : ((1 / (4 * c)) ^ 3) ^ ((2 : ℝ) / 3) = (1 / (4 * c)) ^ 2 := by
        rw [← Real.rpow_natCast (1 / (4 * c)) 3, ← Real.rpow_mul hinv_pos.le]
        norm_num
      rw [hrpow_eq] at hrpow_lt
      have hsq_ge : 1 / (4 * c) ≤ (1 / (4 * c)) ^ 2 := by nlinarith
      have hquarter : c * (1 / (4 * c)) = 1 / 4 := by field_simp [hc.ne']
      have hmul1 : 1 / 4 ≤ c * (1 / (4 * c)) ^ 2 := by nlinarith
      have hmul2 : c * (1 / (4 * c)) ^ 2 < c * (β * 1) ^ ((2 : ℝ) / 3) :=
        mul_lt_mul_of_pos_left hrpow_lt hc
      nlinarith
  refine ⟨β, hβ_pos, h, by simp [h], by simp [h], by simp [h], hcost, ?_, ?_⟩
  · rwa [hcost]
  · intro hMin hMin_opt
    exact (isCostMinimizer_iff.mp hMin_opt h).trans_lt (hcost ▸ hlt)

/-- Counterexample to unrooted origin-centered spatial bounds in Theorem
`\label{main.3}(ii)`–`(iii)` (lines 427–438 of `explosion-arxiv.tex`): by translation invariance
`totalCost_add_const`, for every $\beta \ge 0$, $\varepsilon \in \mathbb{R}$, $R \in \mathbb{R}$,
and $N \in \mathbb{N}$, there exists a global cost minimizer $h$ satisfying $|h(z)| > R$ for all
$z \in \mathbb{T}^{(N)}$. -/
theorem erratum_main_3_unrooted_counterexample {β : ℝ} (hβ : 0 ≤ β) (ε R : ℝ) (N : ℕ) :
    ∃ h : List Bool → ℝ, IsCostMinimizer h β ε N ∧ ∀ z ∈ binGen N, R < |h z| := by
  obtain ⟨h₀, _, hmin₀⟩ := exists_isCostMinimizer_root_zero N hβ
  let M : ℝ := ((binGen N).image (fun z ↦ |h₀ z|)).max' ((binGen_nonempty N).image _)
  let c₀ : ℝ := max 0 R + M + 1
  refine ⟨fun z ↦ h₀ z + c₀, hmin₀.add_const c₀, fun z hz ↦ ?_⟩
  have hmem : |h₀ z| ∈ (binGen N).image (fun w ↦ |h₀ w|) := Finset.mem_image_of_mem _ hz
  have hleM : |h₀ z| ≤ M := Finset.le_max' _ _ hmem
  have hnegM : -M ≤ h₀ z := (abs_le.mp hleM).1
  have hR : R ≤ max 0 R := le_max_right 0 R
  have hpos : R < h₀ z + c₀ := by dsimp only [c₀]; linarith
  exact lt_of_lt_of_le hpos (le_abs_self _)

/-- Counterexample to Lemma `\label{solution.1}` (`explosion-arxiv.tex` lines 659–672):
the source coefficients $b_n = (2^{M-n} - 1)^{-1}$ vanish in the denominator at $n = M$, fail for
`\label{solution.2}` even at $M = 2, n = 1$ ($1 \ne 1/3$), and fail for `\label{solution.22}` even
when all denominators are nonzero at $M = 3, n = 2$ ($2/3 \ne 5/21$). -/
theorem erratum_solution_1_counterexample :
    ((2 : ℝ) ^ (1 - 1) - 1 = 0) ∧
    (∃ u₂ : List Bool → ℝ, IsTreeHarmonic (dirichletSol u₂ 2) 2 u₂ ∧
      descendantBoundarySum u₂ 2 [true] = 1 ∧
      dirichletSol u₂ 2 [true] = 1 / 3 ∧
      ((2 : ℝ) ^ (2 - 1) - 1)⁻¹ * descendantBoundarySum u₂ 2 [true] = 1) ∧
    (∃ u₃ : List Bool → ℝ, IsTreeHarmonic (dirichletSol u₃ 3) 3 u₃ ∧
      descendantBoundarySum u₃ 3 [true] = 1 ∧
      descendantBoundarySum u₃ 3 [true, true] = 1 ∧
      treeIncr (dirichletSol u₃ 3) [true, true] = 5 / 21 ∧
      ((2 : ℝ) ^ (3 - 2) - 1)⁻¹ * descendantBoundarySum u₃ 3 [true, true] -
        (1 / ((2 : ℝ) ^ 1 - (2 : ℝ) ^ (-(3 : ℤ) + 2 + 1))) *
          ((2 : ℝ) ^ (3 - 1) - 1)⁻¹ * descendantBoundarySum u₃ 3 [true] = 2 / 3) := by
  refine ⟨by norm_num, ?_, ?_⟩
  · let u₂ : List Bool → ℝ := fun w ↦ if w = [true, true] then 1 else 0
    have hS : descendantBoundarySum u₂ 2 [true] = 1 := by simp [u₂]
    have hsol : dirichletSol u₂ 2 [true] = 1 / 3 := by
      rw [dirichletSol_apply_of_length_le u₂ (by simp) (by simp), hS]
      simp [dirichletCoeff_def]
      norm_num
    refine ⟨u₂, isTreeHarmonic_dirichletSol u₂ (by omega), hS, hsol, ?_⟩
    rw [hS]
    norm_num
  · let u₃ : List Bool → ℝ := fun w ↦ if w = [true, true, true] then 1 else 0
    have hS1 : descendantBoundarySum u₃ 3 [true] = 1 := by simp [u₃]
    have hS2 : descendantBoundarySum u₃ 3 [true, true] = 1 := by simp [u₃]
    have hincr : treeIncr (dirichletSol u₃ 3) [true, true] = 5 / 21 := by
      have h := treeIncr_eq_of_isTreeHarmonic (isTreeHarmonic_dirichletSol u₃ (M := 3) (by omega))
        (n := 2) (by omega) (by omega)
        (mem_binGen_iff.mpr (rfl : ([true, true] : List Bool).length = 2))
      simp only [Nat.reduceSub, Finset.Icc_self, Finset.sum_singleton, List.take_succ_cons,
        List.take_zero, dirichletCoeff_def] at h
      rw [h, hS1, hS2]
      norm_num
    refine ⟨u₃, isTreeHarmonic_dirichletSol u₃ (by omega), hS1, hS2, hincr, ?_⟩
    rw [hS1, hS2]
    norm_num

/-- Counterexample to `\label{error.1}` (`explosion-arxiv.tex` lines 727–734): for nonnegative
boundary data $u = \mathbf{1}_{\{[1, 1, 0, 0]\}}$ at $M = 4$ and $z = [1, 1, 1]$ ($n = 3$),
$\mathrm{dirichletSol}\ u\ 4\ z = \frac{2}{35} < \frac{37}{420} = \mathrm{dirichletApprox}\ u\ 4\ z$
(reversing $\bar{h} \le h$) and $(1 + 2^{-M+n}) h(z) = \frac{36}{420} < \frac{37}{420} =
\bar{h}(z)$. -/
theorem erratum_error_1_counterexample :
    ∃ u : List Bool → ℝ, (∀ w ∈ binGen 4, 0 ≤ u w) ∧
      dirichletSol u 4 [true, true, true] = 2 / 35 ∧
      dirichletApprox u 4 [true, true, true] = 37 / 420 ∧
      dirichletSol u 4 [true, true, true] < dirichletApprox u 4 [true, true, true] ∧
      (1 + (2 : ℝ) ^ (-(4 : ℤ) + 3)) * dirichletSol u 4 [true, true, true] <
        dirichletApprox u 4 [true, true, true] := by
  let u : List Bool → ℝ := fun w ↦ if w = [true, true, false, false] then 1 else 0
  have hS1 : descendantBoundarySum u 4 [true] = 1 := by simp [u]
  have hS2 : descendantBoundarySum u 4 [true, true] = 1 := by simp [u]
  have hS3 : descendantBoundarySum u 4 [true, true, true] = 0 := by simp [u]
  have hsol : dirichletSol u 4 [true, true, true] = 2 / 35 := by
    rw [dirichletSol_apply_of_length_le u (by simp) (by simp)]
    simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub]
    rw [Finset.sum_Icc_succ_top (by decide : 1 ≤ 2), Finset.Icc_self, Finset.sum_singleton]
    simp only [List.take_succ_cons, List.take_zero, dirichletCoeff_def]
    rw [hS1, hS2, hS3]
    norm_num
  have happrox : dirichletApprox u 4 [true, true, true] = 37 / 420 := by
    rw [dirichletApprox_def]
    simp only [List.length_cons, List.length_nil, Nat.reduceAdd]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add]
    simp only [Nat.sub_zero, Nat.reduceSub, List.take_succ_cons, List.take_zero,
      dirichletCoeff_def]
    rw [hS1, hS2, hS3]
    norm_num
  refine ⟨u, fun w _ ↦ by dsimp only [u]; split_ifs <;> norm_num, hsol, happrox, ?_, ?_⟩
  · rw [hsol, happrox]; norm_num
  · rw [hsol, happrox]; norm_num

/-- Counterexample on the $z_1 = 0$ branch to Lemma `\label{Direxpl}` (`\label{solution.100}` and
`\label{solution.100extra}`, `explosion-arxiv.tex` lines 753–763): without $z_1 = 1$, at
$z = [\mathrm{false}]$ ($n = 1$) the increment error against `\label{solution.100}` is unbounded as
$M \to \infty$, and `|oddDirichletSol M ε [false] - oddDirichletApprox M ε [false]|` exceeds both
`ε * 2 ^ (M - 2)` and `2 * oddDirichletApprox M ε [false]` for all $M \ge 3$ and
$\varepsilon > 0$. -/
theorem erratum_direxpl_branch_false_counterexample :
    (∀ C : ℝ, ∃ M : ℕ, 2 ≤ M ∧
      C < |treeIncr (oddDirichletSol M 1) [false] -
        (1 : ℝ) * (2 : ℝ) ^ ((M : ℤ) - 1 - 2) * (2 - (1 : ℝ))|) ∧
    (∀ M : ℕ, 3 ≤ M → ∀ ε : ℝ, 0 < ε →
      ε * (2 : ℝ) ^ (M - 2) < |oddDirichletSol M ε [false] - oddDirichletApprox M ε [false]| ∧
      2 * oddDirichletApprox M ε [false] <
        |oddDirichletSol M ε [false] - oddDirichletApprox M ε [false]|) := by
  have hsol_eval : ∀ {M : ℕ}, 2 ≤ M → ∀ ε : ℝ,
      oddDirichletSol M ε [false] = -(((2 : ℝ) ^ M - 1)⁻¹ * (ε * (2 : ℝ) ^ (2 * M - 3))) := by
    intro M hM ε
    have hincr := treeIncr_eq_of_isTreeHarmonic (isTreeHarmonic_oddDirichletSol M ε) (n := 1)
      le_rfl (by omega) (mem_binGen_iff.mpr (rfl : ([false] : List Bool).length = 1))
    rw [treeIncr_apply, show ([false] : List Bool).dropLast = [] by rfl, oddDirichletSol_nil,
      sub_zero, Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 1 - 1), Finset.sum_empty, mul_zero,
      sub_zero, dirichletCoeff_def, descendantBoundarySum_oddLatticeBoundary_cons_false ε M [],
      descendantBoundarySum_oddLatticeBoundary_singleton_true hM ε,
      Nat.sub_add_cancel (by omega : 1 ≤ M)] at hincr
    rw [hincr]
    ring
  have happrox_eval : ∀ {M : ℕ}, 3 ≤ M → ∀ ε : ℝ,
      oddDirichletApprox M ε [false] = ε * (2 : ℝ) ^ (M - 3) := by
    intro M hM ε
    rw [oddDirichletApprox_def]
    simp only [List.length_singleton, Nat.cast_one, Finset.Icc_eq_empty (by decide : ¬ 2 ≤ 1),
      Finset.sum_empty, mul_zero, add_zero]
    rw [show (2 : ℝ) ^ (-((1 : ℤ) + 1)) = (2 : ℝ) ^ (-2 : ℤ) by norm_num,
      show (2 : ℝ) ^ (M - 1) = (2 : ℝ) ^ (M - 3) * (2 : ℝ) ^ (2 : ℤ) by
        rw [← zpow_natCast (2 : ℝ) (M - 1), ← zpow_natCast (2 : ℝ) (M - 3),
          ← zpow_add₀ (by norm_num)]
        congr 1; omega]
    calc ε * ((2 : ℝ) ^ (M - 3) * (2 : ℝ) ^ (2 : ℤ)) * (1 * (2 : ℝ) ^ (-2 : ℤ))
        = ε * (2 : ℝ) ^ (M - 3) * ((2 : ℝ) ^ (2 : ℤ) * (2 : ℝ) ^ (-2 : ℤ)) := by ring
      _ = ε * (2 : ℝ) ^ (M - 3) := by
          rw [← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero, mul_one]
  have hmain : ∀ {M : ℕ}, 3 ≤ M → ∀ ε : ℝ, 0 < ε →
      ε * (2 : ℝ) ^ (M - 2) <
        |oddDirichletSol M ε [false] - ε * (2 : ℝ) ^ (M - 3)| := by
    intro M hM ε hε
    rw [hsol_eval (by omega : 2 ≤ M) ε]
    have hden_pos : (0 : ℝ) < (2 : ℝ) ^ M - 1 := by
      have : (1 : ℝ) < (2 : ℝ) ^ M := one_lt_pow₀ (by norm_num) (by omega)
      linarith
    have hpow1 : (2 : ℝ) ^ (2 * M - 3) = (2 : ℝ) ^ M * (2 : ℝ) ^ (M - 3) := by
      rw [← pow_add, show M + (M - 3) = 2 * M - 3 by omega]
    have hpow2 : (2 : ℝ) ^ (M - 2) = 2 * (2 : ℝ) ^ (M - 3) := by
      conv_lhs => rw [show M - 2 = (M - 3) + 1 by omega, pow_succ']
    have hfrac_gt : (2 : ℝ) ^ (M - 3) < ((2 : ℝ) ^ M - 1)⁻¹ * (2 : ℝ) ^ (2 * M - 3) := by
      rw [mul_comm, ← div_eq_mul_inv, lt_div_iff₀ hden_pos, hpow1]
      have hpos3 : (0 : ℝ) < (2 : ℝ) ^ (M - 3) := by positivity
      nlinarith
    have hneg : -(((2 : ℝ) ^ M - 1)⁻¹ * (ε * (2 : ℝ) ^ (2 * M - 3))) - ε * (2 : ℝ) ^ (M - 3) <
        -(ε * (2 : ℝ) ^ (M - 2)) := by
      have h1 : ε * (2 : ℝ) ^ (M - 3) <
          ((2 : ℝ) ^ M - 1)⁻¹ * (ε * (2 : ℝ) ^ (2 * M - 3)) := by
        have h2 := mul_lt_mul_of_pos_left hfrac_gt hε
        linarith
      rw [hpow2]
      linarith
    have hneg_lt : -(((2 : ℝ) ^ M - 1)⁻¹ * (ε * (2 : ℝ) ^ (2 * M - 3))) -
        ε * (2 : ℝ) ^ (M - 3) < 0 := by
      have hpos : 0 < ε * (2 : ℝ) ^ (M - 2) := by positivity
      linarith
    rw [abs_of_neg hneg_lt]
    linarith
  refine ⟨fun C ↦ ?_, fun M hM ε hε ↦ ?_⟩
  · obtain ⟨k, hk⟩ := exists_nat_gt C
    let M : ℕ := k + 3
    refine ⟨M, by omega, ?_⟩
    have hm_gt : C < (2 : ℝ) ^ (M - 2) := by
      have hnat : k < 2 ^ (k + 1) := lt_trans Nat.lt_two_pow_self
        (pow_lt_pow_right₀ (by norm_num) (by omega))
      have hreal : (k : ℝ) < (2 : ℝ) ^ (k + 1) := by exact_mod_cast hnat
      rw [show M - 2 = k + 1 by omega]
      linarith
    have hincr_eq : treeIncr (oddDirichletSol M 1) [false] = oddDirichletSol M 1 [false] := by
      rw [treeIncr_apply, show ([false] : List Bool).dropLast = [] by rfl, oddDirichletSol_nil,
        sub_zero]
    have hpow_z : (1 : ℝ) * (2 : ℝ) ^ ((M : ℤ) - 1 - 2) * (2 - (1 : ℝ)) =
        (1 : ℝ) * (2 : ℝ) ^ (M - 3) := by
      rw [show (M : ℤ) - 1 - 2 = ((M - 3 : ℕ) : ℤ) by omega, zpow_natCast]
      ring
    rw [hincr_eq, hpow_z]
    have h1 := hmain (by omega : 3 ≤ M) 1 zero_lt_one
    rw [one_mul] at h1
    exact hm_gt.trans h1
  · have h1 := hmain hM ε hε
    rw [← happrox_eval hM ε] at h1
    refine ⟨h1, ?_⟩
    rw [happrox_eval hM ε] at h1 ⊢
    have hp : (2 : ℝ) ^ (M - 2) = 2 * (2 : ℝ) ^ (M - 3) := by
      conv_lhs => rw [show M - 2 = (M - 3) + 1 by omega, pow_succ']
    linarith [show 2 * (ε * (2 : ℝ) ^ (M - 3)) = ε * (2 : ℝ) ^ (M - 2) by rw [hp]; ring]

/-- Counterexample to the lower bound in Lemma `\label{cost.101}` (`\label{up-low.101}`,
`explosion-arxiv.tex` line 917): at $M = 2$ and $\varepsilon = 1$,
$S_{\mathrm{spr}}(h^{\mathrm{Dir}}, \mathbb{T}^{(2)}) = \frac{7}{6} < 4 =
\frac{2^{2M-4}}{(1 - 2^{-M+1})^2}$. -/
theorem erratum_cost_101_counterexample :
    spreadCost (oddDirichletSol 2 1) 2 = 7 / 6 ∧
    spreadCost (oddDirichletSol 2 1) 2 <
      (1 : ℝ) ^ 2 * ((2 : ℝ) ^ (2 * (2 : ℤ) - 4) / (1 - (2 : ℝ) ^ (-(2 : ℤ) + 1)) ^ 2) := by
  have hex : spreadCost (oddDirichletSol 2 1) 2 = 7 / 6 := by
    rw [spreadCost_oddDirichletSol_eq_linear, spreadCost_linearDirichletSol_exact]
    simp only [Finset.sum_Icc_succ_top (by decide : 1 ≤ 2), Finset.Icc_self, Finset.sum_singleton]
    norm_num
  refine ⟨hex, ?_⟩
  rw [hex]
  norm_num

private lemma rpow_scale_cubed_err {β ε : ℝ} (hβ : 0 < β) (hε : 0 < ε) (N : ℕ) :
    ((β / ε ^ 2) ^ ((1 : ℝ) / 3) * (2 : ℝ) ^ ((2 : ℝ) * (N : ℝ) / 3)) ^ 3 =
      (β / ε ^ 2) * (2 : ℝ) ^ (2 * N) := by
  have h1 : ((β / ε ^ 2) ^ ((1 : ℝ) / 3)) ^ 3 = β / ε ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have h2 : ((2 : ℝ) ^ ((2 : ℝ) * (N : ℝ) / 3)) ^ 3 = (2 : ℝ) ^ (2 * N) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have hexp : (2 : ℝ) * (N : ℝ) / 3 * ((3 : ℕ) : ℝ) = ((2 * N : ℕ) : ℝ) := by push_cast; ring
    rw [hexp, Real.rpow_natCast]
  rw [mul_pow, h1, h2]

private lemma eps_sq_mul_rpow_scale_sq_err {β ε : ℝ} (hβ : 0 < β) (hε : 0 < ε) (N : ℕ) :
    ε ^ 2 * ((β / ε ^ 2) ^ ((1 : ℝ) / 3) * (2 : ℝ) ^ ((2 : ℝ) * (N : ℝ) / 3)) ^ 2 =
      (β * ε) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ ((4 : ℝ) * (N : ℝ) / 3) := by
  have hpow2 : ((2 : ℝ) ^ ((2 : ℝ) * (N : ℝ) / 3)) ^ 2 = (2 : ℝ) ^ ((4 : ℝ) * (N : ℝ) / 3) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1; push_cast; ring
  rw [mul_pow, hpow2, ← mul_assoc]
  congr 1
  apply (Odd.strictMono_pow (by decide : Odd 3)).injective
  have hlhs : (ε ^ 2 * ((β / ε ^ 2) ^ ((1 : ℝ) / 3)) ^ 2) ^ 3 = (β * ε) ^ 2 := by
    have hcube : ((β / ε ^ 2) ^ ((1 : ℝ) / 3)) ^ 3 = β / ε ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    calc (ε ^ 2 * ((β / ε ^ 2) ^ ((1 : ℝ) / 3)) ^ 2) ^ 3
        = (ε ^ 2) ^ 3 * (((β / ε ^ 2) ^ ((1 : ℝ) / 3)) ^ 3) ^ 2 := by ring
      _ = (ε ^ 2) ^ 3 * (β / ε ^ 2) ^ 2 := by rw [hcube]
      _ = (β * ε) ^ 2 := by field_simp [hε.ne']
  have hrhs : ((β * ε) ^ ((2 : ℝ) / 3)) ^ 3 = (β * ε) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    have hexp : (2 : ℝ) / 3 * ((3 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
    rw [hexp, Real.rpow_natCast]
  dsimp only
  rw [hlhs, hrhs]

private lemma const_lt_lowerbound_20_const :
    (33 / 32 : ℝ) + 1 / 64 < (2 / 3 : ℝ) * (2 : ℝ) ^ ((2 : ℝ) / 3) := by
  apply (Odd.strictMono_pow (by decide : Odd 3)).lt_iff_lt.mp
  have hcube : ((2 / 3 : ℝ) * (2 : ℝ) ^ ((2 : ℝ) / 3)) ^ 3 = 32 / 27 := by
    have h2 : ((2 : ℝ) ^ ((2 : ℝ) / 3)) ^ 3 = (2 : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      have hexp : (2 : ℝ) / 3 * ((3 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
      rw [hexp, Real.rpow_natCast]
    rw [mul_pow, h2]
    norm_num
  rw [hcube]
  norm_num

private lemma exists_freeze_level_between {x : ℝ} {N : ℕ}
    (hx_le : (3 / 2 : ℝ) * x ≤ (2 : ℝ) ^ N) (hx_lt : 2 < (3 / 2 : ℝ) * x) :
    ∃ M : ℕ, 2 ≤ M ∧ M ≤ N ∧ (3 / 2 : ℝ) * x ≤ (2 : ℝ) ^ M ∧ (2 : ℝ) ^ M < 3 * x := by
  classical
  have hN1 : 1 ≤ N := by
    by_contra hN0
    have hNeq : N = 0 := by omega
    rw [hNeq, pow_zero] at hx_le
    linarith
  have hex : ∃ m : ℕ, 1 ≤ m ∧ (3 / 2 : ℝ) * x ≤ (2 : ℝ) ^ m := ⟨N, hN1, hx_le⟩
  have hM1 : 1 ≤ Nat.find hex := (Nat.find_spec hex).1
  have h3x_le : (3 / 2 : ℝ) * x ≤ (2 : ℝ) ^ Nat.find hex := (Nat.find_spec hex).2
  have hMN : Nat.find hex ≤ N := Nat.find_min' hex ⟨hN1, hx_le⟩
  have hM2 : 2 ≤ Nat.find hex := by
    by_contra hlt
    have heq : Nat.find hex = 1 := by omega
    rw [heq, pow_one] at h3x_le
    linarith
  have hnot := Nat.find_min hex (by omega : Nat.find hex - 1 < Nat.find hex)
  push Not at hnot
  have hpred : (2 : ℝ) ^ (Nat.find hex - 1) < (3 / 2 : ℝ) * x := hnot (by omega)
  have hp : (2 : ℝ) ^ Nat.find hex = 2 * (2 : ℝ) ^ (Nat.find hex - 1) := by
    conv_lhs => rw [show Nat.find hex = (Nat.find hex - 1) + 1 by omega, pow_succ']
  exact ⟨Nat.find hex, hM2, hMN, h3x_le, by linarith⟩

private lemma freeze_poly_le {y : ℝ} (hy_ge : 3 / 2 ≤ y) (hy_lt : y < 3) :
    y ^ 2 / 16 + 4 / (3 * y) ≤ 593 / 576 := by
  have hy_pos : 0 < y := by linarith
  have hnum_le : (2 * y - 3) * (18 * y ^ 2 + 27 * y - 256) ≤ 0 := by
    have h1 : 0 ≤ 2 * y - 3 := by linarith
    have h2 : 18 * y ^ 2 + 27 * y - 256 ≤ 0 := by nlinarith
    exact mul_nonpos_of_nonneg_of_nonpos h1 h2
  have hdiff : 593 / 576 - (y ^ 2 / 16 + 4 / (3 * y)) =
      -((2 * y - 3) * (18 * y ^ 2 + 27 * y - 256)) / (576 * y) := by
    field_simp [hy_pos.ne']
    ring
  have hnonneg : 0 ≤ 593 / 576 - (y ^ 2 / 16 + 4 / (3 * y)) := by
    rw [hdiff]
    exact div_nonneg (neg_nonneg.mpr hnum_le) (by positivity)
  linarith

private lemma freeze_rem_bound {β ε x : ℝ} (hβ : 0 < β) (hε : 0 < ε)
    {K M N : ℕ} (hN3K : 3 * K ≤ N) (hMN : M ≤ N)
    (hK : (442368 : ℝ) * (ε ^ 2 / β) ^ ((1 : ℝ) / 3) < (K : ℝ))
    (hx_eq : x = (β / ε ^ 2) ^ ((1 : ℝ) / 3) * (2 : ℝ) ^ ((2 : ℝ) * (N : ℝ) / 3))
    (hM_lt_3x : (2 : ℝ) ^ M < 3 * x) :
    4 * ((M : ℝ) ^ 2 + 1) * (2 : ℝ) ^ M ≤ (1 / 576 : ℝ) * x ^ 2 := by
  have hqK : K ≤ N / 3 := by omega
  have hN_le_q : N ≤ 3 * (N / 3) + 2 := by omega
  have hN_sq : N ^ 2 + 1 ≤ 64 * 2 ^ (N / 3) := by
    have h1 := nat_sq_add_one_le_two_pow_succ (N / 3 + 1)
    have h2 : N ^ 2 + 1 ≤ 16 * ((N / 3 + 1) ^ 2 + 1) := by nlinarith
    have h3 : 16 * 2 ^ (N / 3 + 1 + 1) = 64 * 2 ^ (N / 3) := by
      rw [show N / 3 + 1 + 1 = N / 3 + 2 by omega, pow_add]; ring
    omega
  have hM_sq : (M : ℝ) ^ 2 + 1 ≤ 64 * (2 : ℝ) ^ (N / 3) := by
    have h1 : M ^ 2 + 1 ≤ 64 * 2 ^ (N / 3) := le_trans (by nlinarith) hN_sq
    exact_mod_cast h1
  have h2q_rpow : (2 : ℝ) ^ (2 * (N / 3)) ≤ (2 : ℝ) ^ ((2 : ℝ) * (N : ℝ) / 3) := by
    have h1 : ((2 : ℝ) ^ (2 * (N / 3))) ^ 3 ≤ ((2 : ℝ) ^ ((2 : ℝ) * (N : ℝ) / 3)) ^ 3 := by
      have hcube_r : ((2 : ℝ) ^ ((2 : ℝ) * (N : ℝ) / 3)) ^ 3 = (2 : ℝ) ^ (2 * N) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        have hexp : (2 : ℝ) * (N : ℝ) / 3 * ((3 : ℕ) : ℝ) = ((2 * N : ℕ) : ℝ) := by
          push_cast; ring
        rw [hexp, Real.rpow_natCast]
      rw [← pow_mul, hcube_r]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    exact (Odd.strictMono_pow (by decide : Odd 3)).le_iff_le.mp h1
  have hK_le_qpow : (442368 : ℝ) * (ε ^ 2 / β) ^ ((1 : ℝ) / 3) ≤ (2 : ℝ) ^ (N / 3) := by
    have hnat : K ≤ 2 ^ (N / 3) := le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
      (Nat.pow_le_pow_right (by omega) hqK)
    have hreal : (K : ℝ) ≤ (2 : ℝ) ^ (N / 3) := by exact_mod_cast hnat
    linarith
  have hinv_cancel : (ε ^ 2 / β) ^ ((1 : ℝ) / 3) * (β / ε ^ 2) ^ ((1 : ℝ) / 3) = 1 := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    have heq : (ε ^ 2 / β) * (β / ε ^ 2) = 1 := by field_simp [hβ.ne', hε.ne']
    rw [heq, Real.one_rpow]
  have hx_big : (442368 : ℝ) * (2 : ℝ) ^ (N / 3) ≤ x := by
    calc (442368 : ℝ) * (2 : ℝ) ^ (N / 3)
        = 442368 * ((ε ^ 2 / β) ^ ((1 : ℝ) / 3) * (β / ε ^ 2) ^ ((1 : ℝ) / 3)) *
            (2 : ℝ) ^ (N / 3) := by rw [hinv_cancel, mul_one]
      _ = (442368 : ℝ) * (ε ^ 2 / β) ^ ((1 : ℝ) / 3) *
            ((β / ε ^ 2) ^ ((1 : ℝ) / 3) * (2 : ℝ) ^ (N / 3)) := by ring
      _ ≤ (2 : ℝ) ^ (N / 3) * ((β / ε ^ 2) ^ ((1 : ℝ) / 3) * (2 : ℝ) ^ (N / 3)) := by gcongr
      _ = (β / ε ^ 2) ^ ((1 : ℝ) / 3) * (2 : ℝ) ^ (2 * (N / 3)) := by
          rw [show 2 * (N / 3) = N / 3 + N / 3 by omega, pow_add]; ring
      _ ≤ x := by rw [hx_eq]; gcongr
  have hx_nn : 0 ≤ x := by
    rw [hx_eq]
    exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by norm_num) _)
  calc 4 * ((M : ℝ) ^ 2 + 1) * (2 : ℝ) ^ M
      ≤ 4 * (64 * (2 : ℝ) ^ (N / 3)) * (3 * x) := by gcongr
    _ = (1 / 576 : ℝ) * ((442368 : ℝ) * (2 : ℝ) ^ (N / 3)) * x := by ring
    _ ≤ (1 / 576 : ℝ) * x * x := by gcongr
    _ = (1 / 576 : ℝ) * x ^ 2 := by ring

private lemma totalCost_freezeConfig_le_593_576 {β ε x : ℝ} (hβ : 0 < β) (hε : 0 < ε)
    {M N : ℕ} (hM2 : 2 ≤ M) (hMN : M ≤ N)
    (hx_pos : 0 < x) (hx3 : x ^ 3 = (β / ε ^ 2) * (2 : ℝ) ^ (2 * N))
    (h3x_le_M : (3 / 2 : ℝ) * x ≤ (2 : ℝ) ^ M) (hM_lt_3x : (2 : ℝ) ^ M < 3 * x)
    (hrem : 4 * ((M : ℝ) ^ 2 + 1) * (2 : ℝ) ^ M ≤ (1 / 576 : ℝ) * x ^ 2) :
    totalCost (freezeConfig (linearBoundary M ε) M) β ε N ≤
      (33 / 32 : ℝ) * (ε ^ 2 * x ^ 2) := by
  have hM1 : 1 ≤ M := by omega
  have hasymp := totalCost_freezeConfig_linearBoundary_asymptotic hM1 hMN β hε
  have hcost_le :
      totalCost (freezeConfig (linearBoundary M ε) M) β ε N ≤
        ε ^ 2 * (2 : ℝ) ^ (2 * M - 4) +
          β * (2 / 3 : ℝ) * ((2 : ℝ) ^ (2 * N - M + 1) + (2 : ℝ) ^ M - 3 * (2 : ℝ) ^ N) +
          4 * ε ^ 2 * ((M : ℝ) ^ 2 + 1) * (2 : ℝ) ^ M := by
    linarith [(abs_le.mp hasymp).2]
  have h2M_pos : 0 < (2 : ℝ) ^ M := by positivity
  have hy_ge : 3 / 2 ≤ (2 : ℝ) ^ M / x := (le_div_iff₀ hx_pos).mpr h3x_le_M
  have hy_lt : (2 : ℝ) ^ M / x < 3 := (div_lt_iff₀ hx_pos).mpr hM_lt_3x
  have hpoly_le := freeze_poly_le hy_ge hy_lt
  have hspr_eq : ε ^ 2 * (2 : ℝ) ^ (2 * M - 4) =
      (ε ^ 2 * x ^ 2) * (((2 : ℝ) ^ M / x) ^ 2 / 16) := by
    have hp : (2 : ℝ) ^ (2 * M - 4) = ((2 : ℝ) ^ M) ^ 2 / 16 := by
      have hp' : ((2 : ℝ) ^ M) ^ 2 = 16 * (2 : ℝ) ^ (2 * M - 4) := by
        rw [← pow_mul, show M * 2 = (2 * M - 4) + 4 by omega, pow_add]; norm_num; ring
      linarith
    rw [hp]
    field_simp [hx_pos.ne']
  have hrep_le :
      β * (2 / 3 : ℝ) * ((2 : ℝ) ^ (2 * N - M + 1) + (2 : ℝ) ^ M - 3 * (2 : ℝ) ^ N) ≤
        (ε ^ 2 * x ^ 2) * (4 / (3 * ((2 : ℝ) ^ M / x))) := by
    have h2M_le_N : (2 : ℝ) ^ M ≤ (2 : ℝ) ^ N := pow_le_pow_right₀ (by norm_num) hMN
    have hN_nn : (0 : ℝ) ≤ (2 : ℝ) ^ N := by positivity
    have hp_succ : (2 : ℝ) ^ (2 * N - M + 1) = 2 * (2 : ℝ) ^ (2 * N - M) := pow_succ' 2 _
    have hbracket : (2 : ℝ) ^ (2 * N - M + 1) + (2 : ℝ) ^ M - 3 * (2 : ℝ) ^ N ≤
        2 * (2 : ℝ) ^ (2 * N - M) := by linarith
    have hprod_2N : (2 : ℝ) ^ (2 * N - M) * (2 : ℝ) ^ M = (2 : ℝ) ^ (2 * N) := by
      rw [← pow_add, Nat.sub_add_cancel (by omega : M ≤ 2 * N)]
    have h2NM_eq : (2 : ℝ) ^ (2 * N - M) = (2 : ℝ) ^ (2 * N) / (2 : ℝ) ^ M := by
      rw [eq_div_iff h2M_pos.ne']
      exact hprod_2N
    have hbx : β * (2 : ℝ) ^ (2 * N) = ε ^ 2 * x ^ 3 := by
      rw [hx3]; field_simp [hε.ne']
    have hval : β * (2 / 3 : ℝ) * (2 * (2 : ℝ) ^ (2 * N - M)) =
        (ε ^ 2 * x ^ 2) * (4 / (3 * ((2 : ℝ) ^ M / x))) := by
      rw [h2NM_eq]
      calc β * (2 / 3 : ℝ) * (2 * ((2 : ℝ) ^ (2 * N) / (2 : ℝ) ^ M))
          = (4 / (3 * ((2 : ℝ) ^ M / x))) * ((β * (2 : ℝ) ^ (2 * N)) / x) := by
              field_simp [hx_pos.ne', h2M_pos.ne']; norm_num
        _ = (4 / (3 * ((2 : ℝ) ^ M / x))) * ((ε ^ 2 * x ^ 3) / x) := by rw [hbx]
        _ = (ε ^ 2 * x ^ 2) * (4 / (3 * ((2 : ℝ) ^ M / x))) := by field_simp [hx_pos.ne']
    have hmul := mul_le_mul_of_nonneg_left hbracket (by positivity : 0 ≤ β * (2 / 3 : ℝ))
    linarith
  have hrem_ε : 4 * ε ^ 2 * ((M : ℝ) ^ 2 + 1) * (2 : ℝ) ^ M ≤
      (1 / 576 : ℝ) * (ε ^ 2 * x ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_left hrem (sq_nonneg ε)
    linarith
  have hmain_bound :
      (ε ^ 2 * x ^ 2) * (((2 : ℝ) ^ M / x) ^ 2 / 16) +
        (ε ^ 2 * x ^ 2) * (4 / (3 * ((2 : ℝ) ^ M / x))) ≤
        (593 / 576 : ℝ) * (ε ^ 2 * x ^ 2) := by
    have hnn : 0 ≤ ε ^ 2 * x ^ 2 := by positivity
    calc (ε ^ 2 * x ^ 2) * (((2 : ℝ) ^ M / x) ^ 2 / 16) +
          (ε ^ 2 * x ^ 2) * (4 / (3 * ((2 : ℝ) ^ M / x)))
        = (ε ^ 2 * x ^ 2) * (((2 : ℝ) ^ M / x) ^ 2 / 16 + 4 / (3 * ((2 : ℝ) ^ M / x))) := by ring
      _ ≤ (ε ^ 2 * x ^ 2) * (593 / 576) := mul_le_mul_of_nonneg_left hpoly_le hnn
      _ = (593 / 576 : ℝ) * (ε ^ 2 * x ^ 2) := by ring
  linarith

/-- Counterexample refuting the leading constant $\frac{2}{3} 2^{2/3}$ in Lemma
`\label{lowerbound.1}` (`\label{lowerbound.20}`, `explosion-arxiv.tex` lines 1052–1061): for
every $\beta > 0$ and $\varepsilon > 0$, for all sufficiently large $N$, the frozen equispaced
Dirichlet configuration achieves total cost at most
$\frac{33}{32}(\beta\varepsilon)^{2/3} 2^{4N/3}$, strictly below
$(\frac{2}{3} 2^{2/3} - \frac{1}{64})(\beta\varepsilon)^{2/3} 2^{4N/3}$. -/
theorem erratum_lowerbound_20_counterexample {β ε : ℝ} (hβ : 0 < β) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ h : List Bool → ℝ, h [] = 0 ∧
      totalCost h β ε N ≤
        (33 / 32 : ℝ) * (β * ε) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ ((4 : ℝ) * (N : ℝ) / 3) ∧
      (33 / 32 : ℝ) + 1 / 64 < (2 / 3 : ℝ) * (2 : ℝ) ^ ((2 : ℝ) / 3) := by
  obtain ⟨M₁, hM₁⟩ := exists_nat_gt ((27 / 8 : ℝ) * (β / ε ^ 2))
  obtain ⟨M₂, hM₂⟩ := exists_nat_gt ((64 / 27 : ℝ) * (β / ε ^ 2)⁻¹)
  obtain ⟨K, hK⟩ := exists_nat_gt ((442368 : ℝ) * (ε ^ 2 / β) ^ ((1 : ℝ) / 3))
  refine ⟨max 6 (max M₁ (max M₂ (3 * K))), fun N hN ↦ ?_⟩
  have hN6 : 6 ≤ N := le_trans (le_max_left _ _) hN
  have hNM₁ : M₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hNM₂ : M₂ ≤ N := le_trans (le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _))) hN
  have hN3K : 3 * K ≤ N := le_trans (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _))) hN
  set x : ℝ := (β / ε ^ 2) ^ ((1 : ℝ) / 3) * (2 : ℝ) ^ ((2 : ℝ) * (N : ℝ) / 3) with hx_eq
  have hx_pos : 0 < x := mul_pos (Real.rpow_pos_of_pos (by positivity) _)
    (Real.rpow_pos_of_pos (by norm_num) _)
  have hx3 : x ^ 3 = (β / ε ^ 2) * (2 : ℝ) ^ (2 * N) := rpow_scale_cubed_err hβ hε N
  have hx_le_two_N : (3 / 2 : ℝ) * x ≤ (2 : ℝ) ^ N := by
    have h1 : ((3 / 2 : ℝ) * x) ^ 3 ≤ ((2 : ℝ) ^ N) ^ 3 := by
      have hr_pow : (27 / 8 : ℝ) * (β / ε ^ 2) ≤ (2 : ℝ) ^ N := by
        have hnat : M₁ ≤ 2 ^ N :=
          le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_right (by omega) hNM₁)
        have hreal : (M₁ : ℝ) ≤ (2 : ℝ) ^ N := by exact_mod_cast hnat
        linarith
      calc ((3 / 2 : ℝ) * x) ^ 3 = (27 / 8 : ℝ) * (β / ε ^ 2) * (2 : ℝ) ^ (2 * N) := by
            rw [mul_pow, hx3]; ring
        _ ≤ (2 : ℝ) ^ N * (2 : ℝ) ^ (2 * N) :=
            mul_le_mul_of_nonneg_right hr_pow (by positivity)
        _ = ((2 : ℝ) ^ N) ^ 3 := by
            rw [← pow_add, ← pow_mul]; congr 1; omega
    exact (Odd.strictMono_pow (by decide : Odd 3)).le_iff_le.mp h1
  have htwo_lt_x : 2 < (3 / 2 : ℝ) * x := by
    have h1 : (2 : ℝ) ^ 3 < ((3 / 2 : ℝ) * x) ^ 3 := by
      have hpow2 : (64 / 27 : ℝ) * (β / ε ^ 2)⁻¹ < (2 : ℝ) ^ (2 * N) := by
        have hnat : M₂ ≤ 2 ^ (2 * N) := le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
          (Nat.pow_le_pow_right (by omega) (by omega))
        have hreal : (M₂ : ℝ) ≤ (2 : ℝ) ^ (2 * N) := by exact_mod_cast hnat
        linarith
      have hlt : 8 < (27 / 8 : ℝ) * (β / ε ^ 2) * (2 : ℝ) ^ (2 * N) := by
        have hmul := mul_lt_mul_of_pos_left hpow2
          (show (0 : ℝ) < (27 / 8 : ℝ) * (β / ε ^ 2) by positivity)
        have hcancel : (27 / 8 : ℝ) * (β / ε ^ 2) * ((64 / 27 : ℝ) * (β / ε ^ 2)⁻¹) = 8 := by
          have hne : β / ε ^ 2 ≠ 0 := (by positivity : 0 < β / ε ^ 2).ne'
          field_simp [hne]; norm_num
        linarith
      have hcube : ((3 / 2 : ℝ) * x) ^ 3 = (27 / 8 : ℝ) * (β / ε ^ 2) * (2 : ℝ) ^ (2 * N) := by
        rw [mul_pow, hx3]; ring
      norm_num
      linarith
    exact (Odd.strictMono_pow (by decide : Odd 3)).lt_iff_lt.mp h1
  obtain ⟨M, hM2, hMN, h3x_le_M, hM_lt_3x⟩ := exists_freeze_level_between hx_le_two_N htwo_lt_x
  have hrem := freeze_rem_bound hβ hε hN3K hMN hK hx_eq hM_lt_3x
  have hbound := totalCost_freezeConfig_le_593_576 hβ hε hM2 hMN hx_pos hx3 h3x_le_M hM_lt_3x hrem
  have hscale : ε ^ 2 * x ^ 2 = (β * ε) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ ((4 : ℝ) * (N : ℝ) / 3) :=
    eps_sq_mul_rpow_scale_sq_err hβ hε N
  rw [hscale, ← mul_assoc] at hbound
  exact ⟨freezeConfig (linearBoundary M ε) M, freezeConfig_nil _ _, hbound,
    const_lt_lowerbound_20_const⟩

end Papers.arxiv_2407_15533
