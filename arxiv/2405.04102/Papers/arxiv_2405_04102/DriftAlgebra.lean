module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac Grosof, Yige Hong, Mor
   Harchol-Balter, "Analysis of Markovian Arrivals and Service with Applications to Intermittent
   Overload", arXiv:2405.04102 (v1), https://arxiv.org/abs/2405.04102. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_04102.Defs

/-!
# MAMS Drift Simplification and Piecewise-Linear Lyapunov Bounds

This module formalizes the algebraic drift identities for the general MAMS queue in
`arXiv:2405.04102v1` together with the Foster–Lyapunov and Hajek Lyapunov conditions needed for
steady-state existence and finiteness of polynomial moments:

1. **Test-function generator expansion**: decomposition of $G \circ f_{\Delta_A, \Delta_C}$ into
   the arrival drift component $g_A$ and the completion drift component $g_C$.
2. **Exact arrival and completion drift simplifications**: closed-form expressions for
   $g_A(q, i_A, i_C)$ and $g_C(q, i_A, i_C)$ via the relative-event transition identities and
   guarded unused-service indicator algebra.
3. **Quadratic Foster–Lyapunov coercivity**: uniform lower boundedness of $f_{\Delta_A, \Delta_C}$
   and linear negative-drift bound
   $G \circ f_{\Delta_A, \Delta_C}(s) \le -2(\mu - \lambda) q + K$.
4. **Piecewise-linear Hajek Lyapunov function**: $V(q, i_A, i_C) =
   (q + \Delta_A(i_A) - \Delta_C(i_C))^+$, the phase bias bound $\Delta_{\max}$, uniform negative
   drift $G \circ V(s) \le -(\mu - \lambda)$ for $V(s) \ge 1 + 4\Delta_{\max}$, two-sided bounded
   jumps $|V(s') - V(s)| \le 1 + 4\Delta_{\max}$ across active transitions, and polynomial
   domination of $q$ by $V$.

All declarations in this module hold under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2405_04102.MamsQueue.gen_testFunc_eq_add`
* `Papers.arxiv_2405_04102.MamsQueue.arrivalDriftTerm_eq`
* `Papers.arxiv_2405_04102.MamsQueue.completionDriftTerm_eq`
* `Papers.arxiv_2405_04102.MamsQueue.gen_testFunc_eq`
* `Papers.arxiv_2405_04102.MamsQueue.testFunc_bddBelow`
* `Papers.arxiv_2405_04102.MamsQueue.exists_gen_testFunc_drift_bound`
* `Papers.arxiv_2405_04102.MamsQueue.lyapunovFunc`,
  `Papers.arxiv_2405_04102.MamsQueue.relMaxAbs`
* `Papers.arxiv_2405_04102.MamsQueue.gen_lyapunovFunc_le`,
  `Papers.arxiv_2405_04102.MamsQueue.abs_lyapunovFunc_sub_le`,
  `Papers.arxiv_2405_04102.MamsQueue.queue_le_lyapunovFunc_add`

## Source correspondence

* `arXiv:2405.04102v1`, Section 6.1:
  - `\label{lem:generator-expand}` (`main.tex:961-979`): `MamsQueue.gen_testFunc_eq_add`.
  - `\label{lem:arrival-simp}`,
    `\label{eq:g-A-a-term}` (`main.tex:984-1034`): `MamsQueue.arrivalDriftTerm_eq`.
  - `\label{lem:completion-simp}`, `\label{eq:gc-decomp-u-term}`
    (`main.tex:1095-1166`): `MamsQueue.completionDriftTerm_eq`, `MamsQueue.gen_testFunc_eq`.
* `arXiv:2405.04102v1`, Appendix C:
  - Proof of `\label{lem:polynomial-finite-expectation}` (`appendix_lemmas.tex:291-306`):
    `MamsQueue.lyapunovFunc`, `MamsQueue.relMaxAbs`, `MamsQueue.gen_lyapunovFunc_le`,
    `MamsQueue.abs_lyapunovFunc_sub_le`, `MamsQueue.queue_le_lyapunovFunc_add`,
    `MamsQueue.queue_pow_le_mul_one_add_lyapunovFunc_pow`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2405_04102

section DriftAlgebra

variable {A C : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype C] [DecidableEq C] [Nonempty C] (M : MamsQueue A C)

/-! ### 1. Generator expansion and arrival drift simplification -/

/-- The instantaneous generator applied to the quadratic MAMS test function decomposes as the sum
of the arrival drift term $g_A$ and the completion drift term $g_C$. -/
theorem MamsQueue.gen_testFunc_eq_add (q : ℕ) (iA : A) (iC : C) :
    M.gen M.testFunc (q, iA, iC) =
      M.arrivalDriftTerm q iA iC + M.completionDriftTerm q iA iC := by
  rw [M.gen_eq, M.arrivalDriftTerm_def, M.completionDriftTerm_def]
  congr 1
  · refine Finset.sum_congr rfl fun jA _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    rw [M.testFunc_apply, M.testFunc_apply, Nat.cast_add]
  · refine Finset.sum_congr rfl fun jC _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    rw [M.testFunc_apply, M.testFunc_apply, postCompQueue_cast_eq]

private lemma arrival_bracket_eq (q a ΔAi ΔAj ΔCi : ℝ) :
    (q + a) * (q + a + 2 * ΔAj - 2 * ΔCi) - q * (q + 2 * ΔAi - 2 * ΔCi) =
      2 * q * (ΔAj - ΔAi + a) + a * (a - 2 * ΔCi + 2 * ΔAj) := by
  ring

/-- Simplified formula for the MAMS arrival drift component $g_A(q, i_A, i_C)$:
$g_A(q, i_A, i_C) = 2\lambda q + (1 - 2\Delta_C(i_C))\lambda_{i_A} +
2 \sum_{j_A \in A} r_{i_A, j_A, 1} \Delta_A(j_A)$. -/
theorem MamsQueue.arrivalDriftTerm_eq (q : ℕ) (iA : A) (iC : C) :
    M.arrivalDriftTerm q iA iC =
      2 * M.arrRate * (q : ℝ) + (1 - 2 * M.relCompletion iC) * M.arr.instRate iA +
        2 * ∑ jA : A, M.arr.rate iA jA 1 * M.relArrival jA := by
  have hsplit : M.arrivalDriftTerm q iA iC =
      2 * (q : ℝ) * (∑ jA : A, ∑ a : Fin 2,
        M.arr.rate iA jA a * (M.relArrival jA - M.relArrival iA + (a.val : ℝ))) +
      ∑ jA : A, ∑ a : Fin 2, M.arr.rate iA jA a *
        ((a.val : ℝ) * ((a.val : ℝ) - 2 * M.relCompletion iC + 2 * M.relArrival jA)) := by
    rw [M.arrivalDriftTerm_def, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun jA _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [arrival_bracket_eq]
    ring
  rw [hsplit, M.effect_arrival_on_relArrival iA]
  have ha_term : ∑ jA : A, ∑ a : Fin 2, M.arr.rate iA jA a *
        ((a.val : ℝ) * ((a.val : ℝ) - 2 * M.relCompletion iC + 2 * M.relArrival jA)) =
      (1 - 2 * M.relCompletion iC) * M.arr.instRate iA +
        2 * ∑ jA : A, M.arr.rate iA jA 1 * M.relArrival jA := by
    have hbin : ∀ jA : A, ∑ a : Fin 2, M.arr.rate iA jA a *
          ((a.val : ℝ) * ((a.val : ℝ) - 2 * M.relCompletion iC + 2 * M.relArrival jA)) =
        (1 - 2 * M.relCompletion iC) * M.arr.rate iA jA 1 +
          2 * (M.arr.rate iA jA 1 * M.relArrival jA) := fun jA ↦ by
      rw [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one]
      ring
    simp_rw [hbin, Finset.sum_add_distrib, ← Finset.mul_sum, MarkovEventChain.instRate_def]
  rw [ha_term]
  ring

/-! ### 2. Completion drift simplification -/

private lemma completion_bracket_eq (q c u ΔAi ΔCi ΔCj : ℝ) :
    (q - c + u) * (q - c + u + 2 * ΔAi - 2 * ΔCj) - q * (q + 2 * ΔAi - 2 * ΔCi) =
      -2 * q * (ΔCj - ΔCi + c) + c * (c - 2 * ΔAi + 2 * ΔCj) +
        u * (2 * q - 2 * c + u + 2 * ΔAi - 2 * ΔCj) := by
  ring

/-- Simplified formula for the MAMS completion drift component $g_C(q, i_A, i_C)$:
$g_C(q, i_A, i_C) = -2\mu q +
((1 - 2\Delta_A(i_A))\mu_{i_C} + 2 \sum_{j_C \in C} s_{i_C, j_C, 1} \Delta_C(j_C))
\mathbf{1}\{q > 0\}$. -/
theorem MamsQueue.completionDriftTerm_eq (q : ℕ) (iA : A) (iC : C) :
    M.completionDriftTerm q iA iC =
      -2 * M.compRate * (q : ℝ) +
        (if 0 < q then
          (1 - 2 * M.relArrival iA) * M.comp.instRate iC +
            2 * ∑ jC : C, M.comp.rate iC jC 1 * M.relCompletion jC
        else 0) := by
  have hdecomp : M.completionDriftTerm q iA iC =
      -2 * (q : ℝ) * (∑ jC : C, ∑ c : Fin 2,
        M.comp.rate iC jC c * (M.relCompletion jC - M.relCompletion iC + (c.val : ℝ))) +
      (∑ jC : C, ∑ c : Fin 2, M.comp.rate iC jC c *
        ((c.val : ℝ) * ((c.val : ℝ) - 2 * M.relArrival iA + 2 * M.relCompletion jC))) +
      (∑ jC : C, ∑ c : Fin 2, M.comp.rate iC jC c *
        ((unusedService c.val q : ℝ) *
          (2 * (q : ℝ) - 2 * (c.val : ℝ) + (unusedService c.val q : ℝ) +
            2 * M.relArrival iA - 2 * M.relCompletion jC))) := by
    rw [M.completionDriftTerm_def, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun jC _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [completion_bracket_eq]
    ring
  have hc_term : ∑ jC : C, ∑ c : Fin 2, M.comp.rate iC jC c *
        ((c.val : ℝ) * ((c.val : ℝ) - 2 * M.relArrival iA + 2 * M.relCompletion jC)) =
      (1 - 2 * M.relArrival iA) * M.comp.instRate iC +
        2 * ∑ jC : C, M.comp.rate iC jC 1 * M.relCompletion jC := by
    have hbin : ∀ jC : C, ∑ c : Fin 2, M.comp.rate iC jC c *
          ((c.val : ℝ) * ((c.val : ℝ) - 2 * M.relArrival iA + 2 * M.relCompletion jC)) =
        (1 - 2 * M.relArrival iA) * M.comp.rate iC jC 1 +
          2 * (M.comp.rate iC jC 1 * M.relCompletion jC) := fun jC ↦ by
      rw [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one]
      ring
    simp_rw [hbin, Finset.sum_add_distrib, ← Finset.mul_sum, MarkovEventChain.instRate_def]
  have hu_term : ∑ jC : C, ∑ c : Fin 2, M.comp.rate iC jC c *
        ((unusedService c.val q : ℝ) *
          (2 * (q : ℝ) - 2 * (c.val : ℝ) + (unusedService c.val q : ℝ) +
            2 * M.relArrival iA - 2 * M.relCompletion jC)) =
      if 0 < q then 0
      else -((1 - 2 * M.relArrival iA) * M.comp.instRate iC +
        2 * ∑ jC : C, M.comp.rate iC jC 1 * M.relCompletion jC) := by
    by_cases hq : 0 < q
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hq h]
      refine Finset.sum_eq_zero fun jC _ ↦ ?_
      rw [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, unusedService_zero_left,
        unusedService_one_of_pos hq]
      simp
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hq]
      have hq0 : q = 0 := Nat.eq_zero_of_not_pos hq
      subst hq0
      have hbin : ∀ jC : C, ∑ c : Fin 2, M.comp.rate iC jC c *
            ((unusedService c.val 0 : ℝ) *
              (2 * ((0 : ℕ) : ℝ) - 2 * (c.val : ℝ) + (unusedService c.val 0 : ℝ) +
                2 * M.relArrival iA - 2 * M.relCompletion jC)) =
          -((1 - 2 * M.relArrival iA) * M.comp.rate iC jC 1) -
            2 * (M.comp.rate iC jC 1 * M.relCompletion jC) := fun jC ↦ by
        rw [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, unusedService_zero_left,
          unusedService_zero_right, Nat.cast_zero, Nat.cast_one]
        ring
      simp_rw [hbin, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum,
        MarkovEventChain.instRate_def]
      ring
  rw [hdecomp, M.effect_completion_on_relCompletion iC, hc_term, hu_term]
  split_ifs <;> ring

/-! ### 3. Combined quadratic drift and Foster–Lyapunov coercivity -/

/-- Closed-form drift of the quadratic MAMS test function $f_{\Delta_A, \Delta_C}$ at state
$(q, i_A, i_C)$. -/
theorem MamsQueue.gen_testFunc_eq (q : ℕ) (iA : A) (iC : C) :
    M.gen M.testFunc (q, iA, iC) =
      -2 * (M.compRate - M.arrRate) * (q : ℝ) +
        ((1 - 2 * M.relCompletion iC) * M.arr.instRate iA +
          2 * ∑ jA : A, M.arr.rate iA jA 1 * M.relArrival jA) +
        (if 0 < q then
          (1 - 2 * M.relArrival iA) * M.comp.instRate iC +
            2 * ∑ jC : C, M.comp.rate iC jC 1 * M.relCompletion jC
        else 0) := by
  rw [M.gen_testFunc_eq_add, M.arrivalDriftTerm_eq, M.completionDriftTerm_eq]
  ring

/-- The quadratic MAMS test function $f_{\Delta_A, \Delta_C}$ is uniformly bounded below on
$\mathbb{N} \times A \times C$. -/
theorem MamsQueue.testFunc_bddBelow : ∃ B : ℝ, ∀ s : ℕ × A × C, B ≤ M.testFunc s := by
  let bFn : A × C → ℝ := fun p ↦ |2 * M.relArrival p.1 - 2 * M.relCompletion p.2|
  let L : ℝ := Finset.univ.sup' Finset.univ_nonempty bFn
  refine ⟨-(L ^ 2 / 4), fun ⟨q, iA, iC⟩ ↦ ?_⟩
  rw [M.testFunc_apply]
  let b : ℝ := 2 * M.relArrival iA - 2 * M.relCompletion iC
  have hbL : |b| ≤ L := Finset.le_sup' bFn (Finset.mem_univ (iA, iC))
  have hL_nn : 0 ≤ L := (abs_nonneg b).trans hbL
  have hbsq : b ^ 2 ≤ L ^ 2 := by
    rw [← sq_abs b, ← sq_abs L, abs_of_nonneg hL_nn]
    exact pow_le_pow_left₀ (abs_nonneg b) hbL 2
  have hsq : 0 ≤ ((q : ℝ) + b / 2) ^ 2 := sq_nonneg _
  have hid : (q : ℝ) * ((q : ℝ) + 2 * M.relArrival iA - 2 * M.relCompletion iC) =
      ((q : ℝ) + b / 2) ^ 2 - b ^ 2 / 4 := by
    dsimp only [b]
    ring
  linarith

/-- Uniform Foster–Lyapunov drift bound for the quadratic MAMS test function: there exists $K$
such that $G \circ f_{\Delta_A, \Delta_C}(s) \le -2(\mu - \lambda) q + K$ for every state $s$. -/
theorem MamsQueue.exists_gen_testFunc_drift_bound :
    ∃ K : ℝ, ∀ s : ℕ × A × C,
      M.gen M.testFunc s ≤ -2 * (M.compRate - M.arrRate) * (s.1 : ℝ) + K := by
  let remFn : A × C → ℝ := fun p ↦
    |(1 - 2 * M.relCompletion p.2) * M.arr.instRate p.1 +
      2 * ∑ jA : A, M.arr.rate p.1 jA 1 * M.relArrival jA| +
    |(1 - 2 * M.relArrival p.1) * M.comp.instRate p.2 +
      2 * ∑ jC : C, M.comp.rate p.2 jC 1 * M.relCompletion jC|
  refine ⟨Finset.univ.sup' Finset.univ_nonempty remFn, fun ⟨q, iA, iC⟩ ↦ ?_⟩
  rw [M.gen_testFunc_eq]
  have hleK : remFn (iA, iC) ≤ Finset.univ.sup' Finset.univ_nonempty remFn :=
    Finset.le_sup' remFn (Finset.mem_univ (iA, iC))
  have hA : (1 - 2 * M.relCompletion iC) * M.arr.instRate iA +
      2 * ∑ jA : A, M.arr.rate iA jA 1 * M.relArrival jA ≤
    |(1 - 2 * M.relCompletion iC) * M.arr.instRate iA +
      2 * ∑ jA : A, M.arr.rate iA jA 1 * M.relArrival jA| := le_abs_self _
  have hC : (if 0 < q then
      (1 - 2 * M.relArrival iA) * M.comp.instRate iC +
        2 * ∑ jC : C, M.comp.rate iC jC 1 * M.relCompletion jC
    else 0) ≤
    |(1 - 2 * M.relArrival iA) * M.comp.instRate iC +
      2 * ∑ jC : C, M.comp.rate iC jC 1 * M.relCompletion jC| := by
    split_ifs
    · exact le_abs_self _
    · exact abs_nonneg _
  dsimp only [remFn] at hleK
  linarith

/-! ### 4. Piecewise-linear Hajek Lyapunov function and polynomial growth bounds -/

/-- Piecewise-linear MAMS Lyapunov function
$V(q, i_A, i_C) := (q + \Delta_A(i_A) - \Delta_C(i_C))^+$. -/
noncomputable def MamsQueue.lyapunovFunc (s : ℕ × A × C) : ℝ :=
  max ((s.1 : ℝ) + M.relArrival s.2.1 - M.relCompletion s.2.2) 0

theorem MamsQueue.lyapunovFunc_def :
    M.lyapunovFunc = fun s : ℕ × A × C ↦
      max ((s.1 : ℝ) + M.relArrival s.2.1 - M.relCompletion s.2.2) 0 := by rfl

@[simp, grind =] theorem MamsQueue.lyapunovFunc_apply (s : ℕ × A × C) :
    M.lyapunovFunc s = max ((s.1 : ℝ) + M.relArrival s.2.1 - M.relCompletion s.2.2) 0 := by rfl

/-- Nonnegativity $V(s) \ge 0$ of the piecewise-linear Lyapunov function. -/
theorem MamsQueue.lyapunovFunc_nonneg (s : ℕ × A × C) : 0 ≤ M.lyapunovFunc s :=
  le_max_right _ 0

/-- Uniform phase-bias bound $\Delta_{\max} := \max\{\max_{i_A \in A} |\Delta_A(i_A)|,
\max_{i_C \in C} |\Delta_C(i_C)|\}$. -/
noncomputable def MamsQueue.relMaxAbs : ℝ :=
  max (Finset.univ.sup' Finset.univ_nonempty fun iA ↦ |M.relArrival iA|)
    (Finset.univ.sup' Finset.univ_nonempty fun iC ↦ |M.relCompletion iC|)

theorem MamsQueue.relMaxAbs_def :
    M.relMaxAbs =
      max (Finset.univ.sup' Finset.univ_nonempty fun iA ↦ |M.relArrival iA|)
        (Finset.univ.sup' Finset.univ_nonempty fun iC ↦ |M.relCompletion iC|) := by rfl

/-- Pointwise bound $|\Delta_A(i_A)| \le \Delta_{\max}$ for every arrival phase $i_A \in A$. -/
theorem MamsQueue.abs_relArrival_le_relMaxAbs (iA : A) :
    |M.relArrival iA| ≤ M.relMaxAbs :=
  (Finset.le_sup' (fun jA ↦ |M.relArrival jA|) (Finset.mem_univ iA)).trans (le_max_left _ _)

/-- Pointwise bound $|\Delta_C(i_C)| \le \Delta_{\max}$ for every completion phase $i_C \in C$. -/
theorem MamsQueue.abs_relCompletion_le_relMaxAbs (iC : C) :
    |M.relCompletion iC| ≤ M.relMaxAbs :=
  (Finset.le_sup' (fun jC ↦ |M.relCompletion jC|) (Finset.mem_univ iC)).trans (le_max_right _ _)

/-- Nonnegativity $0 \le \Delta_{\max}$ of the maximum absolute phase bias. -/
theorem MamsQueue.relMaxAbs_nonneg : 0 ≤ M.relMaxAbs := by
  obtain ⟨iA⟩ := ‹Nonempty A›
  exact (abs_nonneg (M.relArrival iA)).trans (M.abs_relArrival_le_relMaxAbs iA)

/-- Strict positivity $0 < 1 + 4\Delta_{\max}$ of the Hajek drift threshold and jump bound. -/
theorem MamsQueue.one_add_four_mul_relMaxAbs_pos : 0 < 1 + 4 * M.relMaxAbs := by
  linarith [M.relMaxAbs_nonneg]

/-- Exact drift $G \circ V(s) = -(\mu - \lambda)$ whenever $V(s) \ge 1 + 4\Delta_{\max}$. -/
theorem MamsQueue.gen_lyapunovFunc_eq_of_le {s : ℕ × A × C}
    (hs : 1 + 4 * M.relMaxAbs ≤ M.lyapunovFunc s) :
    M.gen M.lyapunovFunc s = -(M.compRate - M.arrRate) := by
  rcases s with ⟨q, iA, iC⟩
  have hb_pos : 0 < 1 + 4 * M.relMaxAbs := M.one_add_four_mul_relMaxAbs_pos
  have hraw : 1 + 4 * M.relMaxAbs ≤ (q : ℝ) + M.relArrival iA - M.relCompletion iC := by
    rw [M.lyapunovFunc_apply] at hs
    rcases le_max_iff.mp hs with h | h
    · exact h
    · linarith
  have hiA := abs_le.mp (M.abs_relArrival_le_relMaxAbs iA)
  have hiC := abs_le.mp (M.abs_relCompletion_le_relMaxAbs iC)
  have hq_ge : 1 + 2 * M.relMaxAbs ≤ (q : ℝ) := by linarith
  have hq_one : (1 : ℝ) ≤ (q : ℝ) := by linarith [M.relMaxAbs_nonneg]
  have hq_pos : 0 < q := by
    have h1 : 1 ≤ q := by exact_mod_cast hq_one
    omega
  have hV_curr : M.lyapunovFunc (q, iA, iC) = (q : ℝ) + M.relArrival iA - M.relCompletion iC := by
    rw [M.lyapunovFunc_apply]
    exact max_eq_left (by linarith)
  rw [M.gen_eq, hV_curr]
  have hA_diff : ∀ (jA : A) (a : Fin 2),
      M.lyapunovFunc (q + a.val, jA, iC) - ((q : ℝ) + M.relArrival iA - M.relCompletion iC) =
        M.relArrival jA - M.relArrival iA + (a.val : ℝ) := fun jA a ↦ by
    have hjA := abs_le.mp (M.abs_relArrival_le_relMaxAbs jA)
    have ha_nn : (0 : ℝ) ≤ (a.val : ℝ) := Nat.cast_nonneg a.val
    rw [M.lyapunovFunc_apply]
    dsimp only
    rw [Nat.cast_add, max_eq_left (by linarith)]
    ring
  have hC_diff : ∀ (jC : C) (c : Fin 2),
      M.lyapunovFunc (postCompQueue q c.val, iA, jC) -
          ((q : ℝ) + M.relArrival iA - M.relCompletion iC) =
        -(M.relCompletion jC - M.relCompletion iC + (c.val : ℝ)) := fun jC c ↦ by
    have hjC := abs_le.mp (M.abs_relCompletion_le_relMaxAbs jC)
    have hu0 : unusedService c.val q = 0 := by
      fin_cases c
      · exact unusedService_zero_left q
      · exact unusedService_one_of_pos hq_pos
    have hc_le : (c.val : ℝ) ≤ 1 := by
      have hlt : c.val ≤ 1 := Nat.le_of_lt_succ c.isLt
      exact_mod_cast hlt
    rw [M.lyapunovFunc_apply]
    dsimp only
    rw [postCompQueue_cast_eq, hu0, Nat.cast_zero, add_zero, max_eq_left (by linarith)]
    ring
  simp_rw [hA_diff, hC_diff, mul_neg, Finset.sum_neg_distrib,
    M.effect_arrival_on_relArrival iA, M.effect_completion_on_relCompletion iC]
  ring

/-- Uniform negative drift $G \circ V(s) \le -(\mu - \lambda)$ outside the sublevel set
$\{V < 1 + 4\Delta_{\max}\}$. -/
theorem MamsQueue.gen_lyapunovFunc_le {s : ℕ × A × C}
    (hs : 1 + 4 * M.relMaxAbs ≤ M.lyapunovFunc s) :
    M.gen M.lyapunovFunc s ≤ -(M.compRate - M.arrRate) :=
  (M.gen_lyapunovFunc_eq_of_le hs).le

private lemma abs_max_zero_sub_le (u v : ℝ) : |max u 0 - max v 0| ≤ |u - v| := by
  rcases le_total u 0 with hu | hu <;> rcases le_total v 0 with hv | hv
  · rw [max_eq_right hu, max_eq_right hv, sub_self, abs_zero]
    exact abs_nonneg _
  · rw [max_eq_right hu, max_eq_left hv, zero_sub, abs_neg, abs_of_nonneg hv,
      abs_of_nonpos (by linarith)]
    linarith
  · rw [max_eq_left hu, max_eq_right hv, sub_zero, abs_of_nonneg hu,
      abs_of_nonneg (by linarith)]
    linarith
  · rw [max_eq_left hu, max_eq_left hv]

/-- Every active transition $q(s, s') > 0$ of the MAMS pure-jump kernel changes the queue length
by at most $1$: $|q' - q| \le 1$. -/
theorem MamsQueue.abs_queue_sub_le_one_of_jumpKernel_pos {s s' : ℕ × A × C}
    (hpos : 0 < M.jumpKernel s s') : |(s'.1 : ℝ) - (s.1 : ℝ)| ≤ 1 := by
  have hcand : (∃ (jA : A) (a : Fin 2), (s.1 + a.val, jA, s.2.2) = s') ∨
      (∃ (jC : C) (c : Fin 2), (postCompQueue s.1 c.val, s.2.1, jC) = s') := by
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hA, hC⟩
    have hzero : M.jumpKernel s s' = 0 := by
      rw [M.jumpKernel_def]
      split_ifs with hss
      · rfl
      · simp [hA, hC]
    linarith
  rcases hcand with ⟨jA, a, rfl⟩ | ⟨jC, c, rfl⟩
  · dsimp only
    rw [Nat.cast_add, add_sub_cancel_left, abs_of_nonneg (Nat.cast_nonneg a.val)]
    have hlt : a.val ≤ 1 := Nat.le_of_lt_succ a.isLt
    exact_mod_cast hlt
  · dsimp only
    fin_cases c
    · simp
    · dsimp
      by_cases hq : 0 < s.1
      · have h1 : 1 ≤ s.1 := hq
        rw [postCompQueue_one_of_pos hq, Nat.cast_sub h1]
        norm_num
      · have hq0 : s.1 = 0 := Nat.eq_zero_of_not_pos hq
        simp [hq0]

/-- Two-sided bounded jump condition $|V(s') - V(s)| \le 1 + 4\Delta_{\max}$ across every active
transition $q(s, s') > 0$ of the MAMS pure-jump kernel. -/
theorem MamsQueue.abs_lyapunovFunc_sub_le {s s' : ℕ × A × C}
    (hpos : 0 < M.jumpKernel s s') :
    |M.lyapunovFunc s' - M.lyapunovFunc s| ≤ 1 + 4 * M.relMaxAbs := by
  rw [M.lyapunovFunc_apply, M.lyapunovFunc_apply]
  refine (abs_max_zero_sub_le _ _).trans ?_
  have hq := abs_le.mp (M.abs_queue_sub_le_one_of_jumpKernel_pos hpos)
  have hA1 := abs_le.mp (M.abs_relArrival_le_relMaxAbs s'.2.1)
  have hA2 := abs_le.mp (M.abs_relArrival_le_relMaxAbs s.2.1)
  have hC1 := abs_le.mp (M.abs_relCompletion_le_relMaxAbs s'.2.2)
  have hC2 := abs_le.mp (M.abs_relCompletion_le_relMaxAbs s.2.2)
  rw [abs_le]
  constructor <;> linarith

/-- Linear lower comparison $q \le V(q, i_A, i_C) + 2\Delta_{\max}$ bounding queue length in terms
of the piecewise-linear Lyapunov function. -/
theorem MamsQueue.queue_le_lyapunovFunc_add (q : ℕ) (iA : A) (iC : C) :
    (q : ℝ) ≤ M.lyapunovFunc (q, iA, iC) + 2 * M.relMaxAbs := by
  have hmax : (q : ℝ) + M.relArrival iA - M.relCompletion iC ≤ M.lyapunovFunc (q, iA, iC) := by
    rw [M.lyapunovFunc_apply]
    exact le_max_left _ 0
  have hiA := abs_le.mp (M.abs_relArrival_le_relMaxAbs iA)
  have hiC := abs_le.mp (M.abs_relCompletion_le_relMaxAbs iC)
  linarith

/-- Linear upper comparison $V(q, i_A, i_C) \le q + 2\Delta_{\max}$ bounding the piecewise-linear
Lyapunov function by queue length. -/
theorem MamsQueue.lyapunovFunc_le_queue_add (q : ℕ) (iA : A) (iC : C) :
    M.lyapunovFunc (q, iA, iC) ≤ (q : ℝ) + 2 * M.relMaxAbs := by
  rw [M.lyapunovFunc_apply]
  have hiA := abs_le.mp (M.abs_relArrival_le_relMaxAbs iA)
  have hiC := abs_le.mp (M.abs_relCompletion_le_relMaxAbs iC)
  have hq_nn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  exact max_le (by linarith) (by linarith [M.relMaxAbs_nonneg])

/-- Explicit polynomial comparison $q^k \le (1 + 2\Delta_{\max})^k (1 + V(s)^k)$ converting
polynomial growth in queue length $q$ into polynomial growth in $V(s)$. -/
theorem MamsQueue.queue_pow_le_mul_one_add_lyapunovFunc_pow (k : ℕ) (s : ℕ × A × C) :
    (s.1 : ℝ) ^ k ≤ (1 + 2 * M.relMaxAbs) ^ k * (1 + M.lyapunovFunc s ^ k) := by
  rcases s with ⟨q, iA, iC⟩
  have hq_le : (q : ℝ) ≤ M.lyapunovFunc (q, iA, iC) + 2 * M.relMaxAbs :=
    M.queue_le_lyapunovFunc_add q iA iC
  have hV_nn : 0 ≤ M.lyapunovFunc (q, iA, iC) := M.lyapunovFunc_nonneg (q, iA, iC)
  have hR_nn : 0 ≤ 2 * M.relMaxAbs := by linarith [M.relMaxAbs_nonneg]
  have h1R_nn : 0 ≤ (1 + 2 * M.relMaxAbs) ^ k := pow_nonneg (by linarith) k
  have hVk_nn : 0 ≤ M.lyapunovFunc (q, iA, iC) ^ k := pow_nonneg hV_nn k
  rcases le_total (M.lyapunovFunc (q, iA, iC)) 1 with hV1 | hV1
  · have hq1R : (q : ℝ) ≤ 1 + 2 * M.relMaxAbs := by linarith
    have hpow : (q : ℝ) ^ k ≤ (1 + 2 * M.relMaxAbs) ^ k :=
      pow_le_pow_left₀ (Nat.cast_nonneg q) hq1R k
    have hmul : (1 + 2 * M.relMaxAbs) ^ k * 1 ≤
        (1 + 2 * M.relMaxAbs) ^ k * (1 + M.lyapunovFunc (q, iA, iC) ^ k) :=
      mul_le_mul_of_nonneg_left (by linarith) h1R_nn
    linarith
  · have hqVR : (q : ℝ) ≤ (1 + 2 * M.relMaxAbs) * M.lyapunovFunc (q, iA, iC) := by
      nlinarith
    have hpow : (q : ℝ) ^ k ≤ ((1 + 2 * M.relMaxAbs) * M.lyapunovFunc (q, iA, iC)) ^ k :=
      pow_le_pow_left₀ (Nat.cast_nonneg q) hqVR k
    rw [mul_pow] at hpow
    have hmul : (1 + 2 * M.relMaxAbs) ^ k * M.lyapunovFunc (q, iA, iC) ^ k ≤
        (1 + 2 * M.relMaxAbs) ^ k * (1 + M.lyapunovFunc (q, iA, iC) ^ k) :=
      mul_le_mul_of_nonneg_left (by linarith) h1R_nn
    linarith

end DriftAlgebra

end Papers.arxiv_2405_04102
