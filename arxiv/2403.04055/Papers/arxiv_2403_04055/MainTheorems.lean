module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Blake Bates, Zhanar Berikkyzy, Nick Chiem,
   Gabriel Elvin, Risa Fines, Maja Lie, Hanna Mikulás, Isaac Reiter, Kevin Zhou, "Bounds for
   Rainbow-uncommon Graphs", arXiv:2403.04055v1, https://arxiv.org/abs/2403.04055v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Papers.arxiv_2403_04055.Blowup
public import Papers.arxiv_2403_04055.ParallelColoring
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Theorems for Rainbow-uncommon Graphs (arXiv:2403.04055)

This file formalizes Proposition 1 (`prop-K3`), Theorem 4 (Section 2 main theorem), Theorem 3
(`thm-weak`), and Theorem 2 (`thm-exact`) from Bates et al., *Bounds for Rainbow-uncommon Graphs*
(`arXiv:2403.04055`), together with exact positivity thresholds and counterexamples documenting
the substitution discrepancy on lines 451–452 of the source preprint
(`README.md#formalization-notes`).

* `prop_K3_blowup_bound` and `prop_K3`: Proposition 1 ($K_3$ is $r$-rainbow-uncommon for all
  $r \ge 3$).
* `semifinalPoly`: the polynomial left-hand side of Equation (`ineq_semifinal`).
* `ineq_complicated_iff_semifinalPoly_pos`: equivalence of Equations (`ineq_complicated`) and
  (`ineq_semifinal`).
* `semifinalPoly_coeff_top_eq_zero`, `semifinalPoly_coeff_eq`, `exists_semifinalPoly_pos`:
  cancellation of the $r^{2 + \binom{t}{2}}$ term and leading-coefficient identity
  $t(t-1)(t-3)/2 > 0$ (Equation `ineq_final`).
* `theorem_main` (Theorem 4): for every $t \ge 4$, there exists $r_t \ge \binom{t}{2}$ such that
  $K_t$ is $r$-rainbow-uncommon for all $r \ge r_t$.
* `theorem_weak` (Theorem 3): for every $t \ge 6$, there exists $r_t$ such that $K_t$ is
  $r$-rainbow-uncommon for all $r \ge r_t$.
* `semifinalPoly_four_six_neg`, `semifinalPoly_five_neg_of_le_twentyOne`,
  `semifinalPoly_four_pos_of_ge_seven`, `semifinalPoly_five_pos_of_ge_twentyTwo`: exact sign
  analysis of Equation (`ineq_semifinal`) for $t = 4$ and $t = 5$.
* `theorem_exact` (Theorem 2): $K_t$ is $r$-rainbow-uncommon for all $r \ge \binom{t}{2}$ when
  $t \in \{3, 4, 5\}$.
-/

namespace Papers.arxiv_2403_04055

open SimpleGraph Finset Filter Topology Polynomial

public section

/-! ### Proposition 1 (`prop-K3`): $K_3$ is $r$-rainbow-uncommon for all $r \ge 3$ -/

/-- Explicit blow-up lower bound in the proof of Proposition 1 (line 398): the iterated blow-up of
a parallel `r`-coloring of `K_r` yields at least `((r - 2) / (6 * (r + 1))) * ((r^k)^3 - r^k)`
rainbow triangles. -/
theorem prop_K3_blowup_bound {r : ℕ} (hr : 3 ≤ r)
    {c : SimpleGraph.TopEdgeLabeling (Fin r) (Fin r)} (hc : IsParallelColoring r c) (k : ℕ) :
    (((r : ℝ) - 2) / (6 * ((r : ℝ) + 1))) *
        ((((r ^ k : ℕ) : ℝ) ^ 3) - ((r ^ k : ℕ) : ℝ)) ≤
      (rainbowCopyCount (⊤ : SimpleGraph (Fin 3)) (iteratedBlowup c k) : ℝ) := by
  have hclosed :=
    blowup_rainbowCopyCount_closed_form (⊤ : SimpleGraph (Fin 3))
      (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; exact hr) c k
  rw [Fintype.card_fin, parallelColoring_rainbowCopyCount_completeThree r c hc] at hclosed
  have hchoose : (r.choose 3 : ℝ) = (r : ℝ) * ((r : ℝ) - 1) * ((r : ℝ) - 2) / 6 := by
    have hnat : r.choose 3 * 6 = r * (r - 1) * (r - 2) := by
      have hdesc := Nat.descFactorial_eq_factorial_mul_choose r 3
      have hfac : (3 : ℕ).factorial = 6 := by decide
      rw [hfac] at hdesc
      have hdesc' : r.descFactorial 3 = r * (r - 1) * (r - 2) := by
        simp [Nat.descFactorial_succ, mul_assoc]
        ring
      omega
    have hr1 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by simpa using Nat.cast_sub (by omega : 1 ≤ r)
    have hr2 : ((r - 2 : ℕ) : ℝ) = (r : ℝ) - 2 := by simpa using Nat.cast_sub (by omega : 2 ≤ r)
    have hreal : (r.choose 3 : ℝ) * 6 = (r : ℝ) * ((r : ℝ) - 1) * ((r : ℝ) - 2) := by
      have : ((r.choose 3 * 6 : ℕ) : ℝ) = ((r * (r - 1) * (r - 2) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast [hr1, hr2] at this
      exact this
    linarith
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hr1pos : (0 : ℝ) < (r : ℝ) - 1 := by
    have : (1 : ℝ) < (r : ℝ) := by exact_mod_cast (show 1 < r by omega)
    linarith
  have hrp1 : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  have hfac : (r : ℝ) ^ 3 - (r : ℝ) = (r : ℝ) * ((r : ℝ) - 1) * ((r : ℝ) + 1) := by ring
  have hEq :
      ((r.choose 3 : ℝ) * ((((r ^ k : ℕ) : ℝ) ^ 3) - ((r ^ k : ℕ) : ℝ))) /
        ((r : ℝ) ^ 3 - (r : ℝ)) =
      (((r : ℝ) - 2) / (6 * ((r : ℝ) + 1))) *
        ((((r ^ k : ℕ) : ℝ) ^ 3) - ((r ^ k : ℕ) : ℝ)) := by
    rw [hchoose, hfac]
    field_simp [hrpos.ne', hr1pos.ne', hrp1.ne']
  rwa [hEq] at hclosed

/-- Proposition 1 (`prop-K3`, lines 333–335): $K_3$ is $r$-rainbow-uncommon for all $r \ge 3$. -/
theorem prop_K3 {r : ℕ} (hr : 3 ≤ r) :
    IsRainbowUncommon (⊤ : SimpleGraph (Fin 3)) r := by
  let c := parallelColoring r hr
  have hc : IsParallelColoring r c := parallelColoring_isParallelColoring r hr
  have hcnt : rainbowCopyCount (⊤ : SimpleGraph (Fin 3)) c = r.choose 3 :=
    parallelColoring_rainbowCopyCount_completeThree r c hc
  apply isRainbowUncommon_of_blowup_criterion (⊤ : SimpleGraph (Fin 3))
    (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; exact hr) (by omega) c
  rw [Fintype.card_fin, card_edgeFinset_top, natCard_iso_top, hcnt]
  have h32 : (3 : ℕ).choose 2 = 3 := by decide
  have h3f : (3 : ℕ).factorial = 6 := by decide
  rw [h32, h3f]
  have hchoose : (r.choose 3 : ℝ) = (r : ℝ) * ((r : ℝ) - 1) * ((r : ℝ) - 2) / 6 := by
    have hnat : r.choose 3 * 6 = r * (r - 1) * (r - 2) := by
      have hdesc := Nat.descFactorial_eq_factorial_mul_choose r 3
      have hdesc' : r.descFactorial 3 = r * (r - 1) * (r - 2) := by
        simp [Nat.descFactorial_succ, mul_assoc]; ring
      rw [h3f] at hdesc; omega
    have hr1 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by simpa using Nat.cast_sub (by omega : 1 ≤ r)
    have hr2 : ((r - 2 : ℕ) : ℝ) = (r : ℝ) - 2 := by simpa using Nat.cast_sub (by omega : 2 ≤ r)
    have hreal : (r.choose 3 : ℝ) * 6 = (r : ℝ) * ((r : ℝ) - 1) * ((r : ℝ) - 2) := by
      have : ((r.choose 3 * 6 : ℕ) : ℝ) = ((r * (r - 1) * (r - 2) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast [hr1, hr2] at this
      exact this
    linarith
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hdenPos : (0 : ℝ) < (6 : ℝ) * (r : ℝ) ^ 3 := by positivity
  push_cast
  rw [div_lt_iff₀ hdenPos]
  rw [hchoose]
  have hr2pos : (0 : ℝ) < (r : ℝ) - 2 := by
    have : (2 : ℝ) < (r : ℝ) := by exact_mod_cast (show 2 < r by omega)
    linarith
  have hr1pos : (0 : ℝ) < (r : ℝ) - 1 := by linarith
  have hdiff :
      ((r : ℝ) * ((r : ℝ) - 1) * ((r : ℝ) - 2) / 6) * (6 * (r : ℝ) ^ 3) -
        (r : ℝ) * ((r : ℝ) ^ (3 - 1) - 1) *
          ((r : ℝ) * ((r : ℝ) - 1) * ((r : ℝ) - 2) / 6 * 6) =
      (r : ℝ) * ((r : ℝ) - 1) * ((r : ℝ) - 2) * (r : ℝ) := by
    norm_num; ring
  have hpos : (0 : ℝ) < (r : ℝ) * ((r : ℝ) - 1) * ((r : ℝ) - 2) * (r : ℝ) := by positivity
  linarith

/-! ### Polynomial Reduction and Leading Coefficient (Equations `ineq_complicated`–`ineq_final`) -/

/-- The polynomial left-hand side of Equation (`ineq_semifinal`), line 441:
$$P_t(r) = \left((r - 1)(r - 3) - \frac{t!}{8(t-4)!} r\right) r^{\binom{t}{2}}
  - (r - 1)(r - 3) \left(\prod_{l=t}^{\binom{t}{2}-1} (r - l)\right)(r^t - r).$$ -/
noncomputable def semifinalPoly (t : ℕ) : Polynomial ℝ :=
  ((X - C 1) * (X - C 3) - C ((t.factorial : ℝ) / (8 * ((t - 4).factorial : ℝ))) * X) *
      X ^ (t.choose 2) -
    (X - C 1) * (X - C 3) *
      (∏ l ∈ Finset.Ico t (t.choose 2), (X - C (l : ℝ))) * (X ^ t - X)

lemma semifinalPoly_eval (t : ℕ) (r : ℝ) :
    (semifinalPoly t).eval r =
      ((r - 1) * (r - 3) - ((t.factorial : ℝ) / (8 * ((t - 4).factorial : ℝ))) * r) *
          r ^ (t.choose 2) -
        (r - 1) * (r - 3) *
          (∏ l ∈ Finset.Ico t (t.choose 2), (r - (l : ℝ))) * (r ^ t - r) := by
  unfold semifinalPoly
  simp [Polynomial.eval_prod]

private lemma choose_lt_self_false_of_ge_four {t : ℕ} (ht : 4 ≤ t) : t < t.choose 2 := by
  rw [Nat.choose_two_right]
  have hmul : 3 * t ≤ t * (t - 1) := by
    have h := Nat.mul_le_mul_left t (show 3 ≤ t - 1 by omega)
    linarith
  omega

private lemma prod_Ico_sub_mul_factorial {t r : ℕ} (ht : 4 ≤ t) (hr : t.choose 2 ≤ r) :
    (∏ l ∈ Finset.Ico t (t.choose 2), ((r : ℝ) - (l : ℝ))) *
        (((r - t.choose 2).factorial : ℕ) : ℝ) =
      (((r - t).factorial : ℕ) : ℝ) := by
  have hte : t ≤ t.choose 2 := le_of_lt (choose_lt_self_false_of_ge_four ht)
  have hnat : ∀ m : ℕ, t ≤ m → m ≤ r →
      (∏ l ∈ Finset.Ico t m, (r - l)) * (r - m).factorial = (r - t).factorial := by
    intro m htm hmr
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases htm' : t ≤ m
      · rw [Finset.prod_Ico_succ_top htm', mul_assoc]
        have hstep : (r - m) * (r - (m + 1)).factorial = (r - m).factorial := by
          have heq : r - m = (r - (m + 1)) + 1 := by omega
          conv_rhs => rw [heq, Nat.factorial_succ]
          rw [← heq]
        rw [hstep]
        exact ih htm' (by omega)
      · have hteq : t = m + 1 := by omega
        subst hteq
        simp
  have hnat_e := hnat (t.choose 2) hte hr
  have hcast : ((∏ l ∈ Finset.Ico t (t.choose 2), (r - l) : ℕ) : ℝ) =
      ∏ l ∈ Finset.Ico t (t.choose 2), ((r : ℝ) - (l : ℝ)) := by
    rw [Nat.cast_prod]
    refine Finset.prod_congr rfl fun l hl => ?_
    have hlr : l ≤ r := by
      have := (Finset.mem_Ico.1 hl).2
      omega
    exact Nat.cast_sub hlr
  have hreal : ((∏ l ∈ Finset.Ico t (t.choose 2), (r - l) : ℕ) : ℝ) *
      (((r - t.choose 2).factorial : ℕ) : ℝ) = (((r - t).factorial : ℕ) : ℝ) := by
    exact_mod_cast hnat_e
  rwa [hcast] at hreal

/-- Equivalence of Equation (`ineq_complicated`) (line 430) and Equation (`ineq_semifinal`)
(line 441) for `t ≥ 4` and `r ≥ t.choose 2`. -/
theorem ineq_complicated_iff_semifinalPoly_pos {t r : ℕ} (ht : 4 ≤ t) (hr : t.choose 2 ≤ r) :
    ((r : ℝ) * ((r : ℝ) ^ (t - 1) - 1) *
        ((r.choose (t.choose 2) * (t.choose 2).factorial : ℕ) : ℝ)) /
        ((t.factorial : ℝ) * (r : ℝ) ^ (t.choose 2)) <
      (r.choose t : ℝ) *
        (1 - ((r : ℝ) * (t.factorial : ℝ)) /
          (8 * ((t - 4).factorial : ℝ) * ((r : ℝ) - 1) * ((r : ℝ) - 3))) ↔
    0 < (semifinalPoly t).eval (r : ℝ) := by
  have hte : t < t.choose 2 := choose_lt_self_false_of_ge_four ht
  have hr6 : 6 ≤ r := by
    have h42 : (4 : ℕ).choose 2 ≤ t.choose 2 := Nat.choose_le_choose 2 ht
    have h6 : (4 : ℕ).choose 2 = 6 := by decide
    omega
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hr1pos : (0 : ℝ) < (r : ℝ) - 1 := by
    have : (1 : ℝ) < (r : ℝ) := by exact_mod_cast (show 1 < r by omega)
    linarith
  have hr3pos : (0 : ℝ) < (r : ℝ) - 3 := by
    have : (3 : ℝ) < (r : ℝ) := by exact_mod_cast (show 3 < r by omega)
    linarith
  have htfac : (0 : ℝ) < (t.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos t
  have hrtfac : (0 : ℝ) < ((r - t).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos (r - t)
  have hrefac : (0 : ℝ) < ((r - t.choose 2).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos (r - t.choose 2)
  have hrfac : (0 : ℝ) < (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
  have hre : (0 : ℝ) < (r : ℝ) ^ (t.choose 2) := by positivity
  have hchoose_t : (r.choose t : ℝ) =
      (r.factorial : ℝ) / ((t.factorial : ℝ) * ((r - t).factorial : ℝ)) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial (show t ≤ r by omega)
    have hreal : (r.choose t : ℝ) * (t.factorial : ℝ) * ((r - t).factorial : ℝ) =
        (r.factorial : ℝ) := by exact_mod_cast hnat
    field_simp [htfac.ne', hrtfac.ne']
    linarith
  have hchoose_e :
      ((r.choose (t.choose 2) * (t.choose 2).factorial : ℕ) : ℝ) =
        (r.factorial : ℝ) / ((r - t.choose 2).factorial : ℝ) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial hr
    have hreal : ((r.choose (t.choose 2) * (t.choose 2).factorial : ℕ) : ℝ) *
        ((r - t.choose 2).factorial : ℝ) = (r.factorial : ℝ) := by
      push_cast; exact_mod_cast hnat
    field_simp [hrefac.ne']
    linarith
  have hprod := prod_Ico_sub_mul_factorial ht hr
  have hpowt : (r : ℝ) * ((r : ℝ) ^ (t - 1) - 1) = (r : ℝ) ^ t - (r : ℝ) := by
    have h1 : (r : ℝ) * (r : ℝ) ^ (t - 1) = (r : ℝ) ^ t := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ t)]
    linarith
  have hscale :
      (r.choose t : ℝ) *
        (1 - ((r : ℝ) * (t.factorial : ℝ)) /
          (8 * ((t - 4).factorial : ℝ) * ((r : ℝ) - 1) * ((r : ℝ) - 3))) -
      ((r : ℝ) * ((r : ℝ) ^ (t - 1) - 1) *
        ((r.choose (t.choose 2) * (t.choose 2).factorial : ℕ) : ℝ)) /
        ((t.factorial : ℝ) * (r : ℝ) ^ (t.choose 2)) =
      ((r.factorial : ℝ) /
        ((t.factorial : ℝ) * ((r - t).factorial : ℝ) * (r : ℝ) ^ (t.choose 2) *
          ((r : ℝ) - 1) * ((r : ℝ) - 3))) *
        (semifinalPoly t).eval (r : ℝ) := by
    rw [hchoose_t, hchoose_e, hpowt, semifinalPoly_eval]
    have hprod_eq : (∏ l ∈ Finset.Ico t (t.choose 2), ((r : ℝ) - (l : ℝ))) =
        ((r - t).factorial : ℝ) / ((r - t.choose 2).factorial : ℝ) := by
      rw [eq_div_iff hrefac.ne']; exact hprod
    rw [hprod_eq]
    have ht4fac : (0 : ℝ) < ((t - 4).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_pos (t - 4)
    field_simp [htfac.ne', hrtfac.ne', hrefac.ne', hre.ne', hr1pos.ne', hr3pos.ne', ht4fac.ne']
  have hcoeffPos :
      (0 : ℝ) < (r.factorial : ℝ) /
        ((t.factorial : ℝ) * ((r - t).factorial : ℝ) * (r : ℝ) ^ (t.choose 2) *
          ((r : ℝ) - 1) * ((r : ℝ) - 3)) := by
    positivity
  constructor
  · intro hlt
    have hsub : 0 < ((r.factorial : ℝ) /
        ((t.factorial : ℝ) * ((r - t).factorial : ℝ) * (r : ℝ) ^ (t.choose 2) *
          ((r : ℝ) - 1) * ((r : ℝ) - 3))) *
        (semifinalPoly t).eval (r : ℝ) := by linarith
    exact pos_of_mul_pos_right hsub hcoeffPos.le
  · intro hpos
    have hmul : 0 < ((r.factorial : ℝ) /
        ((t.factorial : ℝ) * ((r - t).factorial : ℝ) * (r : ℝ) ^ (t.choose 2) *
          ((r : ℝ) - 1) * ((r : ℝ) - 3))) *
        (semifinalPoly t).eval (r : ℝ) := mul_pos hcoeffPos hpos
    linarith

/-- Whenever `(semifinalPoly t).eval r > 0` for `t ≥ 4` and `r ≥ t.choose 2`, the parallel
`r`-coloring of `K_r` satisfies the blow-up criterion and hence `K_t` is `r`-rainbow-uncommon. -/
theorem isRainbowUncommon_completeGraph_of_semifinalPoly_pos {t r : ℕ}
    (ht : 4 ≤ t) (hr : t.choose 2 ≤ r) (hpos : 0 < (semifinalPoly t).eval (r : ℝ)) :
    IsRainbowUncommon (⊤ : SimpleGraph (Fin t)) r := by
  have hr6 : 6 ≤ r := by
    have h42 : (4 : ℕ).choose 2 ≤ t.choose 2 := Nat.choose_le_choose 2 ht
    have h6 : (4 : ℕ).choose 2 = 6 := by decide
    omega
  have htr : t ≤ r := le_trans (le_of_lt (choose_lt_self_false_of_ge_four ht)) hr
  let c := parallelColoring r (by omega)
  have hc : IsParallelColoring r c := parallelColoring_isParallelColoring r (by omega)
  have hlb := parallel_rainbowCopyCount_lower_bound ht hr hc
  have hineq := (ineq_complicated_iff_semifinalPoly_pos ht hr).2 hpos
  apply isRainbowUncommon_of_blowup_criterion (⊤ : SimpleGraph (Fin t))
    (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; exact htr) (by omega) c
  rw [Fintype.card_fin, card_edgeFinset_top, natCard_iso_top]
  exact lt_of_lt_of_le hineq hlb

/-! ### Degree and Leading Coefficient of `semifinalPoly t` -/

private lemma prod_linear_props (S : Finset ℕ) :
    (∏ l ∈ S, (X - C (l : ℝ))).Monic ∧
    (∏ l ∈ S, (X - C (l : ℝ))).natDegree = S.card ∧
    (1 ≤ S.card → (∏ l ∈ S, (X - C (l : ℝ))).coeff (S.card - 1) = - ∑ l ∈ S, (l : ℝ)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨Polynomial.monic_one, by simp, by simp⟩
  | @insert a T ha ih =>
    rcases ih with ⟨hmonT, hdegT, hsubT⟩
    have hprod : (∏ l ∈ insert a T, (X - C (l : ℝ))) =
        (X - C (a : ℝ)) * ∏ l ∈ T, (X - C (l : ℝ)) := Finset.prod_insert ha
    have hmonA : (X - C (a : ℝ)).Monic := Polynomial.monic_X_sub_C (a : ℝ)
    have hdegA : (X - C (a : ℝ)).natDegree = 1 := Polynomial.natDegree_X_sub_C (a : ℝ)
    refine ⟨by rw [hprod]; exact hmonA.mul hmonT, ?_, fun _ => ?_⟩
    · rw [hprod, hmonA.natDegree_mul hmonT, hdegA, hdegT, Finset.card_insert_of_notMem ha]
      omega
    · rw [Finset.card_insert_of_notMem ha, Nat.add_sub_cancel, hprod, sub_mul,
        Polynomial.coeff_sub, Finset.sum_insert ha]
      by_cases hT0 : T.card = 0
      · have hTe : T = ∅ := Finset.card_eq_zero.1 hT0
        subst hTe
        simp
      · have hT1 : 1 ≤ T.card := by omega
        have hX : (X * ∏ l ∈ T, (X - C (l : ℝ))).coeff T.card =
            (∏ l ∈ T, (X - C (l : ℝ))).coeff (T.card - 1) := by
          have hstep : T.card = (T.card - 1) + 1 := by omega
          conv_lhs => rw [hstep]
          rw [Polynomial.coeff_X_mul]
        have hC : (C (a : ℝ) * ∏ l ∈ T, (X - C (l : ℝ))).coeff T.card = (a : ℝ) := by
          rw [Polynomial.coeff_C_mul, ← hdegT, hmonT.coeff_natDegree, mul_one]
        rw [hX, hsubT hT1, hC]
        ring

private lemma sum_Ico_cast_real (a b : ℕ) (hab : a ≤ b) :
    ∑ l ∈ Finset.Ico a b, (l : ℝ) = ((b : ℝ) * ((b : ℝ) - 1) - (a : ℝ) * ((a : ℝ) - 1)) / 2 := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha
    simp
  | succ b ih =>
    by_cases h : a ≤ b
    · rw [Finset.sum_Ico_succ_top h, ih h]
      push_cast
      ring
    · have ha : a = b + 1 := by omega
      subst ha
      simp

private lemma factorial_div_sub_four (t : ℕ) (ht : 4 ≤ t) :
    (t.factorial : ℝ) / ((t - 4).factorial : ℝ) =
      (t : ℝ) * ((t : ℝ) - 1) * ((t : ℝ) - 2) * ((t : ℝ) - 3) := by
  have hnat : t.factorial = t * (t - 1) * (t - 2) * (t - 3) * (t - 4).factorial := by
    have h1 : t = (t - 1) + 1 := by omega
    have h2 : t - 1 = (t - 2) + 1 := by omega
    have h3 : t - 2 = (t - 3) + 1 := by omega
    have h4 : t - 3 = (t - 4) + 1 := by omega
    conv_lhs => rw [h1, Nat.factorial_succ, h2, Nat.factorial_succ, h3, Nat.factorial_succ,
      h4, Nat.factorial_succ]
    rw [← h4, ← h3, ← h2, ← h1]
    ring
  have hpos : (0 : ℝ) < ((t - 4).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos (t - 4)
  rw [div_eq_iff hpos.ne']
  have h1 : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by simpa using Nat.cast_sub (by omega : 1 ≤ t)
  have h2 : ((t - 2 : ℕ) : ℝ) = (t : ℝ) - 2 := by simpa using Nat.cast_sub (by omega : 2 ≤ t)
  have h3 : ((t - 3 : ℕ) : ℝ) = (t : ℝ) - 3 := by simpa using Nat.cast_sub (by omega : 3 ≤ t)
  have hreal : (t.factorial : ℝ) =
      (t : ℝ) * ((t : ℝ) - 1) * ((t : ℝ) - 2) * ((t : ℝ) - 3) * ((t - 4).factorial : ℝ) := by
    have : (t.factorial : ℝ) =
        ((t * (t - 1) * (t - 2) * (t - 3) * (t - 4).factorial : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast [h1, h2, h3] at this
    exact this
  exact hreal

private lemma semifinalPoly_decomp (t : ℕ) :
    let e := t.choose 2
    let c_t : ℝ := (t.factorial : ℝ) / (8 * ((t - 4).factorial : ℝ))
    let Q : Polynomial ℝ := ∏ l ∈ Finset.Ico t e, (X - C (l : ℝ))
    semifinalPoly t =
      (X ^ (e + 2) - C (4 + c_t) * X ^ (e + 1) + C 3 * X ^ e) -
        ((Q * X ^ (t + 2) - C 4 * (Q * X ^ (t + 1)) + C 3 * (Q * X ^ t)) -
          ((X - C 1) * (X - C 3) * Q * X)) := by
  dsimp only
  unfold semifinalPoly
  simp only [map_add, map_one, map_ofNat]
  ring

private lemma semifinalPoly_tail_natDegree_le {t : ℕ} (ht : 4 ≤ t) :
    ((X - C (1 : ℝ)) * (X - C (3 : ℝ)) *
      (∏ l ∈ Finset.Ico t (t.choose 2), (X - C (l : ℝ))) * X).natDegree ≤ t.choose 2 - 1 := by
  let e := t.choose 2
  let Q : Polynomial ℝ := ∏ l ∈ Finset.Ico t e, (X - C (l : ℝ))
  have hte : t < e := choose_lt_self_false_of_ge_four ht
  have hQdeg : Q.natDegree = e - t := by
    simpa [Q, Nat.card_Ico] using (prod_linear_props (Finset.Ico t e)).2.1
  have h1 : ((X - C (1 : ℝ)) * (X - C (3 : ℝ))).natDegree ≤ 2 := by
    calc ((X - C (1 : ℝ)) * (X - C (3 : ℝ))).natDegree
        ≤ (X - C (1 : ℝ)).natDegree + (X - C (3 : ℝ)).natDegree := Polynomial.natDegree_mul_le
      _ = 2 := by rw [Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C]
  have h2 : ((X - C (1 : ℝ)) * (X - C (3 : ℝ)) * Q).natDegree ≤ 2 + (e - t) := by
    calc ((X - C (1 : ℝ)) * (X - C (3 : ℝ)) * Q).natDegree
        ≤ ((X - C (1 : ℝ)) * (X - C (3 : ℝ))).natDegree + Q.natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ 2 + (e - t) := by omega
  have h3 : (X : Polynomial ℝ).natDegree ≤ 1 := Polynomial.natDegree_X_le
  calc ((X - C (1 : ℝ)) * (X - C (3 : ℝ)) * Q * X).natDegree
      ≤ ((X - C (1 : ℝ)) * (X - C (3 : ℝ)) * Q).natDegree + (X : Polynomial ℝ).natDegree :=
        Polynomial.natDegree_mul_le
    _ ≤ 2 + (e - t) + 1 := by omega
    _ ≤ e - 1 := by omega

/-- All coefficients of `semifinalPoly t` of degree `> 1 + t.choose 2` vanish (in particular, the
`r ^ (2 + t.choose 2)` coefficient cancels to `0`, lines 443–444). -/
theorem semifinalPoly_coeff_gt_eq_zero {t : ℕ} (ht : 4 ≤ t) {d : ℕ}
    (hd : 1 + t.choose 2 < d) :
    (semifinalPoly t).coeff d = 0 := by
  let e := t.choose 2
  let c_t : ℝ := (t.factorial : ℝ) / (8 * ((t - 4).factorial : ℝ))
  let Q : Polynomial ℝ := ∏ l ∈ Finset.Ico t e, (X - C (l : ℝ))
  have hte : t < e := choose_lt_self_false_of_ge_four ht
  have hQprops := prod_linear_props (Finset.Ico t e)
  have hQmon : Q.Monic := hQprops.1
  have hQdeg : Q.natDegree = e - t := by simpa [Q, Nat.card_Ico] using hQprops.2.1
  have hB2_zero : ((X - C (1 : ℝ)) * (X - C (3 : ℝ)) * Q * X).coeff d = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_lt (semifinalPoly_tail_natDegree_le ht) (by omega))
  rw [semifinalPoly_decomp t]
  change ((X ^ (e + 2) - C (4 + c_t) * X ^ (e + 1) + C 3 * X ^ e) -
      ((Q * X ^ (t + 2) - C 4 * (Q * X ^ (t + 1)) + C 3 * (Q * X ^ t)) -
        ((X - C 1) * (X - C 3) * Q * X))).coeff d = 0
  rw [Polynomial.coeff_sub, Polynomial.coeff_sub, hB2_zero, sub_zero, Polynomial.coeff_add,
    Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_sub,
    Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X_pow,
    Polynomial.coeff_X_pow, Polynomial.coeff_mul_X_pow', Polynomial.coeff_mul_X_pow',
    Polynomial.coeff_mul_X_pow']
  by_cases hd2 : d = e + 2
  · subst hd2
    have hq0 : Q.coeff (e + 2 - (t + 2)) = 1 := by
      have : e + 2 - (t + 2) = Q.natDegree := by omega
      rw [this, hQmon.coeff_natDegree]
    have hq1 : Q.coeff (e + 2 - (t + 1)) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hq2 : Q.coeff (e + 2 - t) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hq0, hq1, hq2]
    split_ifs <;> first | omega | ring
  · have hq0 : Q.coeff (d - (t + 2)) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hq1 : Q.coeff (d - (t + 1)) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hq2 : Q.coeff (d - t) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hq0, hq1, hq2]
    split_ifs <;> first | omega | ring

/-- Equation (`ineq_final`, line 446): the coefficient of $r^{1 + \binom{t}{2}}$ in
`semifinalPoly t` equals $t(t - 1)(t - 3) / 2$. -/
theorem semifinalPoly_coeff_eq {t : ℕ} (ht : 4 ≤ t) :
    (semifinalPoly t).coeff (1 + t.choose 2) =
      (t : ℝ) * ((t : ℝ) - 1) * ((t : ℝ) - 3) / 2 := by
  let e := t.choose 2
  let c_t : ℝ := (t.factorial : ℝ) / (8 * ((t - 4).factorial : ℝ))
  let Q : Polynomial ℝ := ∏ l ∈ Finset.Ico t e, (X - C (l : ℝ))
  have hte : t < e := choose_lt_self_false_of_ge_four ht
  have hQprops := prod_linear_props (Finset.Ico t e)
  have hQmon : Q.Monic := hQprops.1
  have hQdeg : Q.natDegree = e - t := by simpa [Q, Nat.card_Ico] using hQprops.2.1
  have hQsub : Q.coeff (e - t - 1) = - ∑ l ∈ Finset.Ico t e, (l : ℝ) := by
    have h1 : 1 ≤ (Finset.Ico t e).card := by rw [Nat.card_Ico]; omega
    simpa [Q, Nat.card_Ico] using hQprops.2.2 h1
  have hB2_zero : ((X - C (1 : ℝ)) * (X - C (3 : ℝ)) * Q * X).coeff (1 + e) = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_lt (semifinalPoly_tail_natDegree_le ht) (by omega))
  rw [semifinalPoly_decomp t]
  change ((X ^ (e + 2) - C (4 + c_t) * X ^ (e + 1) + C 3 * X ^ e) -
      ((Q * X ^ (t + 2) - C 4 * (Q * X ^ (t + 1)) + C 3 * (Q * X ^ t)) -
        ((X - C 1) * (X - C 3) * Q * X))).coeff (1 + e) = _
  rw [Polynomial.coeff_sub, Polynomial.coeff_sub, hB2_zero, sub_zero, Polynomial.coeff_add,
    Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_sub,
    Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X_pow,
    Polynomial.coeff_X_pow, Polynomial.coeff_mul_X_pow', Polynomial.coeff_mul_X_pow',
    Polynomial.coeff_mul_X_pow']
  have hq0 : Q.coeff (1 + e - (t + 2)) = - ∑ l ∈ Finset.Ico t e, (l : ℝ) := by
    have : 1 + e - (t + 2) = e - t - 1 := by omega
    rw [this, hQsub]
  have hq1 : Q.coeff (1 + e - (t + 1)) = 1 := by
    have : 1 + e - (t + 1) = Q.natDegree := by omega
    rw [this, hQmon.coeff_natDegree]
  have hq2 : Q.coeff (1 + e - t) = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hsum : ∑ l ∈ Finset.Ico t e, (l : ℝ) =
      ((e : ℝ) * ((e : ℝ) - 1) - (t : ℝ) * ((t : ℝ) - 1)) / 2 :=
    sum_Ico_cast_real t e (le_of_lt hte)
  have he_val : (e : ℝ) = (t : ℝ) * ((t : ℝ) - 1) / 2 := by
    have hnat : 2 * e = t * (t - 1) := by
      dsimp [e]; rw [Nat.choose_two_right]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self t).two_dvd
    have ht1 : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by simpa using Nat.cast_sub (by omega : 1 ≤ t)
    have hreal : 2 * (e : ℝ) = (t : ℝ) * ((t : ℝ) - 1) := by
      have : ((2 * e : ℕ) : ℝ) = ((t * (t - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast [ht1] at this
      exact this
    linarith
  have hct : c_t = (t : ℝ) * ((t : ℝ) - 1) * ((t : ℝ) - 2) * ((t : ℝ) - 3) / 8 := by
    dsimp [c_t]
    rw [mul_comm (8 : ℝ), ← div_div, factorial_div_sub_four t ht]
  rw [hq0, hq1, hq2, hsum, he_val, hct]
  split_ifs <;> first | omega | ring

/-- For every `t ≥ 4`, `semifinalPoly t` is strictly positive for all sufficiently large integers
`r ≥ t.choose 2`. -/
theorem exists_semifinalPoly_pos {t : ℕ} (ht : 4 ≤ t) :
    ∃ r_t : ℕ, t.choose 2 ≤ r_t ∧ ∀ r : ℕ, r_t ≤ r → 0 < (semifinalPoly t).eval (r : ℝ) := by
  have hcoeffPos : (0 : ℝ) < (semifinalPoly t).coeff (1 + t.choose 2) := by
    rw [semifinalPoly_coeff_eq ht]
    have ht3 : (3 : ℝ) < (t : ℝ) := by exact_mod_cast (show 3 < t by omega)
    have ht1 : (1 : ℝ) < (t : ℝ) := by linarith
    have ht0 : (0 : ℝ) < (t : ℝ) := by linarith
    have hsub3 : (0 : ℝ) < (t : ℝ) - 3 := by linarith
    have hsub1 : (0 : ℝ) < (t : ℝ) - 1 := by linarith
    positivity
  have hdeg : (semifinalPoly t).natDegree = 1 + t.choose 2 := by
    apply le_antisymm
    · exact Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun d hd =>
        semifinalPoly_coeff_gt_eq_zero ht hd
    · exact Polynomial.le_natDegree_of_ne_zero hcoeffPos.ne'
  have hleadPos : 0 < (semifinalPoly t).leadingCoeff := by
    rw [Polynomial.leadingCoeff, hdeg]; exact hcoeffPos
  have hdegPos : 0 < (semifinalPoly t).degree :=
    Polynomial.natDegree_pos_iff_degree_pos.1 (by omega)
  have htend : Tendsto (fun x : ℝ => (semifinalPoly t).eval x) atTop atTop :=
    Polynomial.tendsto_atTop_of_leadingCoeff_nonneg (P := semifinalPoly t) hdegPos hleadPos.le
  rw [Filter.tendsto_atTop_atTop] at htend
  obtain ⟨R, hR⟩ := htend 1
  refine ⟨max (t.choose 2) ⌈R⌉₊, le_max_left _ _, fun r hr => ?_⟩
  have hRle : R ≤ (r : ℝ) := by
    have h1 : ⌈R⌉₊ ≤ r := le_trans (le_max_right _ _) hr
    exact (Nat.le_ceil R).trans (by exact_mod_cast h1)
  have hge := hR (r : ℝ) hRle
  linarith

/-! ### Theorem 4 (Section 2) and Theorem 3 (`thm-weak`) -/

/-- Main Theorem of Section 2 (lines 421–423): for every `t ≥ 4`, there exists `r_t ≥ t.choose 2`
such that `K_t` is `r`-rainbow-uncommon for all `r ≥ r_t`. -/
theorem theorem_main {t : ℕ} (ht : 4 ≤ t) :
    ∃ r_t : ℕ, t.choose 2 ≤ r_t ∧
      ∀ r : ℕ, r_t ≤ r → IsRainbowUncommon (⊤ : SimpleGraph (Fin t)) r := by
  obtain ⟨r_t, hrt, hpos⟩ := exists_semifinalPoly_pos ht
  exact ⟨r_t, hrt, fun r hr =>
    isRainbowUncommon_completeGraph_of_semifinalPoly_pos ht (hrt.trans hr) (hpos r hr)⟩

/-- Theorem 3 (`thm-weak`, lines 146–149): for every `t ≥ 6`, there exists `r_t` such that `K_t`
is `r`-rainbow-uncommon for all `r ≥ r_t`. -/
theorem theorem_weak {t : ℕ} (ht : 6 ≤ t) :
    ∃ r_t : ℕ, ∀ r : ℕ, r_t ≤ r → IsRainbowUncommon (⊤ : SimpleGraph (Fin t)) r := by
  obtain ⟨r_t, _, h⟩ := theorem_main (by omega : 4 ≤ t)
  exact ⟨r_t, h⟩

/-! ### Exact Analysis of `semifinalPoly` for $t = 4, 5$ and Errata Counterexamples -/

private lemma semifinalPoly_four_eval (r : ℝ) :
    (semifinalPoly 4).eval r =
      ((r - 1) * (r - 3) - 3 * r) * r ^ 6 -
        (r - 1) * (r - 3) * (r - 4) * (r - 5) * (r ^ 4 - r) := by
  rw [semifinalPoly_eval]
  have h42 : (4 : ℕ).choose 2 = 6 := by decide
  have hIco : Finset.Ico 4 6 = {4, 5} := by decide
  rw [h42, hIco, Finset.prod_pair (by decide : (4 : ℕ) ≠ 5)]
  have hfac : ((4 : ℕ).factorial : ℝ) / (8 * (((4 - 4 : ℕ).factorial : ℕ) : ℝ)) = 3 := by
    norm_num [Nat.factorial]
  rw [hfac]
  push_cast
  ring

private lemma semifinalPoly_five_eval (r : ℝ) :
    (semifinalPoly 5).eval r =
      ((r - 1) * (r - 3) - 15 * r) * r ^ 10 -
        (r - 1) * (r - 3) * (r - 5) * (r - 6) * (r - 7) * (r - 8) * (r - 9) * (r ^ 5 - r) := by
  rw [semifinalPoly_eval]
  have h52 : (5 : ℕ).choose 2 = 10 := by decide
  have hIco : Finset.Ico 5 10 = {5, 6, 7, 8, 9} := by decide
  rw [h52, hIco]
  have hprod : (∏ l ∈ ({5, 6, 7, 8, 9} : Finset ℕ), (r - (l : ℝ))) =
      (r - 5) * (r - 6) * (r - 7) * (r - 8) * (r - 9) := by
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    push_cast
    ring
  have hfac : ((5 : ℕ).factorial : ℝ) / (8 * (((5 - 4 : ℕ).factorial : ℕ) : ℝ)) = 15 := by
    norm_num [Nat.factorial]
  rw [hprod, hfac]
  ring

/-- Counterexample for the proof remark at lines 451–452: at `t = 4, r = 6`, the left-hand side of
Equation (`ineq_semifinal`) equals `-178668 < 0` rather than being strictly positive. -/
theorem semifinalPoly_four_six_neg : (semifinalPoly 4).eval 6 < 0 := by
  rw [semifinalPoly_four_eval]
  norm_num

/-- Sharp positivity threshold of Equation (`ineq_semifinal`) for `t = 4`: strictly positive for
all `r ≥ 7`. -/
theorem semifinalPoly_four_pos_of_ge_seven {r : ℕ} (hr : 7 ≤ r) :
    0 < (semifinalPoly 4).eval (r : ℝ) := by
  rw [semifinalPoly_four_eval]
  have hshift : (r : ℝ) = ((r - 7 : ℕ) : ℝ) + 7 := by
    have : (r : ℝ) = (((r - 7) + 7 : ℕ) : ℝ) := by congr 1; omega
    simpa [Nat.cast_add] using this
  rw [hshift]
  set s : ℝ := ((r - 7 : ℕ) : ℝ)
  have hs : 0 ≤ s := by positivity
  have hexp :
      ((s + 7 - 1) * (s + 7 - 3) - 3 * (s + 7)) * (s + 7) ^ 6 -
        (s + 7 - 1) * (s + 7 - 3) * (s + 7 - 4) * (s + 7 - 5) * ((s + 7) ^ 4 - (s + 7)) =
      6 * s ^ 7 + 238 * s ^ 6 + 3930 * s ^ 5 + 34577 * s ^ 4 + 170985 * s ^ 3 +
        450952 * s ^ 2 + 497725 * s + 8211 := by ring
  rw [hexp]
  positivity

/-- Counterexample for the proof remark at lines 451–452: for `t = 5`, the left-hand side of
Equation (`ineq_semifinal`) is strictly negative for every `10 ≤ r ≤ 21` (in particular, at
`r = 10` it equals `-870755924400 < 0`). -/
theorem semifinalPoly_five_neg_of_le_twentyOne {r : ℕ} (hr10 : 10 ≤ r) (hr21 : r ≤ 21) :
    (semifinalPoly 5).eval (r : ℝ) < 0 := by
  rw [semifinalPoly_five_eval]
  interval_cases r <;> norm_num

/-- Sharp positivity threshold of Equation (`ineq_semifinal`) for `t = 5`: strictly positive for
all `r ≥ 22`. -/
theorem semifinalPoly_five_pos_of_ge_twentyTwo {r : ℕ} (hr : 22 ≤ r) :
    0 < (semifinalPoly 5).eval (r : ℝ) := by
  rw [semifinalPoly_five_eval]
  have hshift : (r : ℝ) = ((r - 22 : ℕ) : ℝ) + 22 := by
    have : (r : ℝ) = (((r - 22) + 22 : ℕ) : ℝ) := by congr 1; omega
    simpa [Nat.cast_add] using this
  rw [hshift]
  set s : ℝ := ((r - 22 : ℕ) : ℝ)
  have hs : 0 ≤ s := by positivity
  have hexp :
      ((s + 22 - 1) * (s + 22 - 3) - 15 * (s + 22)) * (s + 22) ^ 10 -
        (s + 22 - 1) * (s + 22 - 3) * (s + 22 - 5) * (s + 22 - 6) * (s + 22 - 7) *
          (s + 22 - 8) * (s + 22 - 9) * ((s + 22) ^ 5 - (s + 22)) =
      20 * s ^ 11 + 4215 * s ^ 10 + 400270 * s ^ 9 + 22563132 * s ^ 8 +
        836545704 * s ^ 7 + 21334537798 * s ^ 6 + 379616083566 * s ^ 5 +
        4667363681929 * s ^ 4 + 38200599476985 * s ^ 3 + 191459466492920 * s ^ 2 +
        483344265572260 * s + 305715680609856 := by ring
  rw [hexp]
  positivity

/-! ### Theorem 2 (`thm-exact`): Complete Resolution for $t \in \{3, 4, 5\}$ -/

/-- Theorem 2 (`thm-exact`, lines 140–143): $K_t$ is $r$-rainbow-uncommon for all
$r \ge \binom{t}{2}$ when $t \in \{3, 4, 5\}$.

Because Equation (`ineq_semifinal`) fails for $(t, r) = (4, 6)$ and for $t = 5$,
$10 \le r \le 21$, those remaining finite cases are proved via the blow-up criterion applied to
injective edge-colorings of $K_4$ ($r = 6$), $K_5$ ($10 \le r \le 17$), and $K_6$
($18 \le r \le 21$). -/
theorem theorem_exact {t r : ℕ} (ht : t = 3 ∨ t = 4 ∨ t = 5) (hr : t.choose 2 ≤ r) :
    IsRainbowUncommon (⊤ : SimpleGraph (Fin t)) r := by
  rcases ht with rfl | rfl | rfl
  · have h32 : (3 : ℕ).choose 2 = 3 := by decide
    rw [h32] at hr
    exact prop_K3 hr
  · have h42 : (4 : ℕ).choose 2 = 6 := by decide
    rw [h42] at hr
    by_cases h6 : r = 6
    · subst h6
      exact theorem_erdosHajnal_deSilva (t := 4) (by omega)
    · exact isRainbowUncommon_completeGraph_of_semifinalPoly_pos (t := 4) (by omega)
        (by rw [h42]; omega) (semifinalPoly_four_pos_of_ge_seven (r := r) (by omega))
  · have h52 : (5 : ℕ).choose 2 = 10 := by decide
    rw [h52] at hr
    by_cases h17 : r ≤ 17
    · apply isRainbowUncommon_completeGraph_of_injective_bound (t := 5) (b := 5) (r := r)
        (by omega) (by omega) (by rw [h52]; exact hr)
      rw [h52]
      interval_cases r <;> norm_num [Nat.choose, Nat.factorial]
    · by_cases h21 : r ≤ 21
      · apply isRainbowUncommon_completeGraph_of_injective_bound (t := 5) (b := 6) (r := r)
          (by omega) (by omega) (by norm_num [Nat.choose]; omega)
        rw [h52]
        interval_cases r <;> norm_num [Nat.choose, Nat.factorial]
      · exact isRainbowUncommon_completeGraph_of_semifinalPoly_pos (t := 5) (by omega)
          (by rw [h52]; omega) (semifinalPoly_five_pos_of_ge_twentyTwo (r := r) (by omega))

end

end Papers.arxiv_2403_04055
