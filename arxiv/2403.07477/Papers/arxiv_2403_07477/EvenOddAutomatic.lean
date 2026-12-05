module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Błażej Żmija, "$M$-ary partition
   polynomials", arXiv:2403.07477, https://arxiv.org/abs/2403.07477. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_07477.RationalRoots
public import TauCeti.Computability.AutomaticSequence.Kernel

import Mathlib.Data.Nat.Digits.Lemmas
import TauCeti.Data.Nat.Digits

/-!
# Automaticity and Parity Dichotomy of $p_m(n, -1) = e_m(n) - o_m(n)$

This module formalizes the automaticity and odd-$m$ dichotomy at the end of Section 3 of
Błażej Żmija, "$M$-ary partition polynomials" (`arXiv:2403.07477`): for even $m \ge 2$, the
4-element $m$-kernel, $m$-automaticity, and explicit least-significant-digit-first (LSD) and
most-significant-digit-first (MSD) automata for $e_m(n) - o_m(n)$; and for odd $m \ge 3$, the
identity $p_m(n, -1) = (-1)^n p_m(n, 1)$, nonvanishing, unboundedness, and exact sign of
$e_m(n) - o_m(n)$.

## Main declarations

- `Papers.«arxiv-2403.07477».kernel_mryEvenSubOdd_of_even`,
  `Papers.«arxiv-2403.07477».isAutomatic_mryEvenSubOdd_of_even`: exact 4-element $m$-kernel and
  $m$-automaticity of $n \mapsto e_m(n) - o_m(n)$ for even $m \ge 2$.
- `Papers.«arxiv-2403.07477».mryEvenSubOddLSDAutomaton`,
  `Papers.«arxiv-2403.07477».mryEvenSubOddLSDAutomaton_eval`: explicit 4-state LSD `DFAO`
  computing $e_m(n) - o_m(n)$ for even $m \ge 2$.
- `Papers.«arxiv-2403.07477».mryEvenSubOddMSDAutomaton`,
  `Papers.«arxiv-2403.07477».mryEvenSubOddMSDAutomaton_eval`: explicit 3-state MSD `DFAO`
  computing $e_m(n) - o_m(n)$ for even $m \ge 2$.
- `Papers.«arxiv-2403.07477».mryPoly_eval_neg_one_of_odd`,
  `Papers.«arxiv-2403.07477».mryPoly_eval_neg_one_ne_zero_of_odd`,
  `Papers.«arxiv-2403.07477».tendsto_abs_mryPoly_eval_neg_one_of_odd`,
  `Papers.«arxiv-2403.07477».tendsto_abs_mryEvenSubOdd_of_odd`,
  `Papers.«arxiv-2403.07477».neg_one_pow_mul_mryEvenSubOdd_pos_of_odd`: for odd $m \ge 2$,
  $p_m(n, -1) = (-1)^n p_m(n, 1)$, nonvanishing, unboundedness, and positivity of
  $(-1)^n (e_m(n) - o_m(n))$.

## Source correspondence

Source file: `M-ary_partition_polynomials_arxiv.tex`
(`arXiv:2403.07477`), Section 3 (`\label{SectionRationalRoots}`):

- Automaticity corollary and $m$-kernel: `kernel_mryEvenSubOdd_of_even`,
  `isAutomatic_mryEvenSubOdd_of_even`.
- LSD and MSD TikZ automata diagrams: `mryEvenSubOddLSDAutomaton`,
  `mryEvenSubOddLSDAutomaton_eval`, `mryEvenSubOddMSDAutomaton`,
  `mryEvenSubOddMSDAutomaton_eval`.
- Odd-$m$ theorem and remark: `mryPoly_eval_neg_one_of_odd`,
  `mryPoly_eval_neg_one_ne_zero_of_odd`, `tendsto_abs_mryPoly_eval_neg_one_of_odd`,
  `tendsto_abs_mryEvenSubOdd_of_odd`, `neg_one_pow_mul_mryEvenSubOdd_pos_of_odd`.
-/

public section

namespace Papers.arxiv_2403_07477

/-! ### $m$-Automaticity and Explicit Automata for Even $m$ -/

private theorem mryEvenSubOdd_mul_add {m : ℕ} (hm : 2 ≤ m) (n : ℕ) {r : ℕ} (hr : r < m) :
    ((mryEvenPartTotal m hm (m * n + r) : ℤ) - (mryOddPartTotal m hm (m * n + r) : ℤ)) =
      (-1 : ℤ) ^ r *
        ((mryEvenPartTotal m hm (m * n) : ℤ) - (mryOddPartTotal m hm (m * n) : ℤ)) := by
  rw [← mryPoly_eval_neg_one_eq_even_sub_odd, ← mryPoly_eval_neg_one_eq_even_sub_odd,
    eval_neg_one_mul_add_eq hm n hr]

private theorem mryEvenSubOdd_mul_mul_add {m : ℕ} (hm : 2 ≤ m) (heven : Even m) (n : ℕ)
    {r : ℕ} (hr : r < m) :
    ((mryEvenPartTotal m hm (m * (m * n + r)) : ℤ) -
        (mryOddPartTotal m hm (m * (m * n + r)) : ℤ)) =
      ((1 + (-1 : ℤ) ^ r) / 2) *
        ((mryEvenPartTotal m hm (m * n) : ℤ) - (mryOddPartTotal m hm (m * n) : ℤ)) := by
  have hg0 : (fun d : ℕ ↦ (1 + (-1 : ℤ) ^ d) / 2) 0 = 1 := by norm_num
  rw [mryEvenPartTotal_sub_odd_of_even hm heven, mryEvenPartTotal_sub_odd_of_even hm heven]
  have hmod1 : (m * (m * n + r)) % m = 0 := Nat.mul_mod_right m _
  have hmod2 : (m * n) % m = 0 := Nat.mul_mod_right m n
  have hdiv1 : (m * (m * n + r)) / m = m * n + r := Nat.mul_div_right _ (by omega)
  have hdiv2 : (m * n) / m = n := Nat.mul_div_right n (by omega)
  have htail1 : (Nat.digits m (m * (m * n + r))).tail = Nat.digits m (m * n + r) := by
    rcases eq_or_ne (m * n + r) 0 with h0 | h0
    · simp [h0]
    · rw [Nat.digits_def' (by omega : 1 < m) (Nat.mul_pos (by omega) (Nat.pos_of_ne_zero h0)),
        List.tail_cons, hdiv1]
  have htail2 : (Nat.digits m (m * n)).tail = Nat.digits m n := by
    rcases eq_or_ne n 0 with h0 | h0
    · simp [h0]
    · rw [Nat.digits_def' (by omega : 1 < m) (Nat.mul_pos (by omega) (Nat.pos_of_ne_zero h0)),
        List.tail_cons, hdiv2]
  rw [hmod1, hmod2, pow_zero, one_mul, one_mul, htail1, htail2, add_comm (m * n) r,
    Nat.prod_map_digits_add_mul hg0 hr]

/-- For even $m \ge 2$, the $m$-kernel of the sequence $n \mapsto e_m(n) - o_m(n)$ has exact
4-element form $\{p, n \mapsto p(mn), n \mapsto -p(mn), n \mapsto 0\}$. -/
theorem kernel_mryEvenSubOdd_of_even {m : ℕ} (hm : 2 ≤ m) (heven : Even m) :
    let p : ℕ → ℤ := fun n ↦ (mryEvenPartTotal m hm n : ℤ) - (mryOddPartTotal m hm n : ℤ)
    TauCeti.kernel m p = {p, fun n ↦ p (m * n), fun n ↦ -p (m * n), fun _ ↦ 0} := by
  intro p
  refine Set.Subset.antisymm ?_ ?_
  · refine TauCeti.kernel_subset_of_mem_of_forall (Set.mem_insert _ _) ?_
    rintro b (rfl | rfl | rfl | rfl) d hd
    · rcases Nat.even_or_odd d with hd_even | hd_odd
      · have hfun : (fun n ↦ p (m * n + d)) = fun n ↦ p (m * n) := funext fun n ↦ by
          dsimp only [p]; rw [mryEvenSubOdd_mul_add hm n hd, hd_even.neg_one_pow, one_mul]
        rw [hfun]; exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
      · have hfun : (fun n ↦ p (m * n + d)) = fun n ↦ -p (m * n) := funext fun n ↦ by
          dsimp only [p]; rw [mryEvenSubOdd_mul_add hm n hd, hd_odd.neg_one_pow, neg_one_mul]
        rw [hfun]; exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    · rcases Nat.even_or_odd d with hd_even | hd_odd
      · have hfun : (fun n ↦ p (m * (m * n + d))) = fun n ↦ p (m * n) := funext fun n ↦ by
          dsimp only [p]
          rw [mryEvenSubOdd_mul_mul_add hm heven n hd, half_one_add_neg_one_pow_eq_ite,
            ite_eq_left_iff.mpr (fun h ↦ absurd hd_even h), one_mul]
        rw [hfun]; exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
      · have hfun : (fun n ↦ p (m * (m * n + d))) = fun _ ↦ 0 := funext fun n ↦ by
          dsimp only [p]
          rw [mryEvenSubOdd_mul_mul_add hm heven n hd, half_one_add_neg_one_pow_eq_ite,
            ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.not_even_iff_odd.mpr hd_odd)), zero_mul]
        rw [hfun]
        exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
    · rcases Nat.even_or_odd d with hd_even | hd_odd
      · have hfun : (fun n ↦ -p (m * (m * n + d))) = fun n ↦ -p (m * n) := funext fun n ↦ by
          dsimp only [p]
          rw [mryEvenSubOdd_mul_mul_add hm heven n hd, half_one_add_neg_one_pow_eq_ite,
            ite_eq_left_iff.mpr (fun h ↦ absurd hd_even h), one_mul]
        rw [hfun]; exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      · have hfun : (fun n ↦ -p (m * (m * n + d))) = fun _ ↦ 0 := funext fun n ↦ by
          dsimp only [p]
          rw [mryEvenSubOdd_mul_mul_add hm heven n hd, half_one_add_neg_one_pow_eq_ite,
            ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.not_even_iff_odd.mpr hd_odd)),
            zero_mul, neg_zero]
        rw [hfun]
        exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
    · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
  · rintro b (rfl | rfl | rfl | rfl)
    · exact TauCeti.self_mem_kernel m p
    · exact TauCeti.mem_kernel.mpr ⟨1, 0, by simp [show 0 < m by omega], by simp⟩
    · refine TauCeti.mem_kernel.mpr ⟨1, 1, by simp [show 1 < m by omega], funext fun n ↦ ?_⟩
      dsimp only [p]
      rw [pow_one, mryEvenSubOdd_mul_add hm n (by omega : 1 < m)]
      simp
    · refine TauCeti.mem_kernel.mpr ⟨2, m, by nlinarith, funext fun n ↦ ?_⟩
      dsimp only [p]
      rw [show m ^ 2 * n + m = m * (m * n + 1) by ring,
        mryEvenSubOdd_mul_mul_add hm heven n (by omega : 1 < m)]
      norm_num

/-- For even $m \ge 2$, the sequence $n \mapsto e_m(n) - o_m(n)$ is $m$-automatic. -/
theorem isAutomatic_mryEvenSubOdd_of_even {m : ℕ} [NeZero m] (hm : 2 ≤ m) (heven : Even m) :
    TauCeti.IsAutomatic m
      (fun n ↦ (mryEvenPartTotal m hm n : ℤ) - (mryOddPartTotal m hm n : ℤ)) := by
  refine TauCeti.isAutomatic_of_finite_kernel hm ?_
  rw [kernel_mryEvenSubOdd_of_even hm heven]
  exact (((Set.finite_singleton _).insert _).insert _).insert _

/-- Explicit 4-state deterministic finite automaton with output computing $e_m(n) - o_m(n)$ for
even $m \ge 2$ on base-$m$ digits read least significant digit first. State `0` is the initial
state (output `1`), state `1` records an even units digit with all subsequent digits even (output
`1`), state `2` records an odd units digit with all subsequent digits even (output `-1`), and
state `3` is the sink state reached once an odd digit occurs beyond the units place (output `0`).
-/
def mryEvenSubOddLSDAutomaton (m : ℕ) : TauCeti.DFAO (Fin m) (Fin 4) ℤ where
  step q d :=
    if q = 0 then (if Even (d : ℕ) then 1 else 2)
    else if q = 1 then (if Even (d : ℕ) then 1 else 3)
    else if q = 2 then (if Even (d : ℕ) then 2 else 3)
    else 3
  start := 0
  output q :=
    if q = 0 then 1
    else if q = 1 then 1
    else if q = 2 then -1
    else 0

/-- Start state of `mryEvenSubOddLSDAutomaton m`. -/
@[simp]
theorem mryEvenSubOddLSDAutomaton_start (m : ℕ) : (mryEvenSubOddLSDAutomaton m).start = 0 := by
  rfl

/-- Output of `mryEvenSubOddLSDAutomaton m` on state `0`. -/
@[simp]
theorem mryEvenSubOddLSDAutomaton_output_zero (m : ℕ) :
    (mryEvenSubOddLSDAutomaton m).output 0 = 1 := by
  rfl

/-- Output of `mryEvenSubOddLSDAutomaton m` on state `1`. -/
@[simp]
theorem mryEvenSubOddLSDAutomaton_output_one (m : ℕ) :
    (mryEvenSubOddLSDAutomaton m).output 1 = 1 := by
  rfl

/-- Output of `mryEvenSubOddLSDAutomaton m` on state `2`. -/
@[simp]
theorem mryEvenSubOddLSDAutomaton_output_two (m : ℕ) :
    (mryEvenSubOddLSDAutomaton m).output 2 = -1 := by
  rfl

/-- Output of `mryEvenSubOddLSDAutomaton m` on state `3`. -/
@[simp]
theorem mryEvenSubOddLSDAutomaton_output_three (m : ℕ) :
    (mryEvenSubOddLSDAutomaton m).output 3 = 0 := by
  rfl

/-- Transition of `mryEvenSubOddLSDAutomaton m` from state `0`. -/
@[simp]
theorem mryEvenSubOddLSDAutomaton_step_zero (m : ℕ) (d : Fin m) :
    (mryEvenSubOddLSDAutomaton m).step 0 d = if Even (d : ℕ) then 1 else 2 := by
  rfl

/-- Transition of `mryEvenSubOddLSDAutomaton m` from state `1`. -/
@[simp]
theorem mryEvenSubOddLSDAutomaton_step_one (m : ℕ) (d : Fin m) :
    (mryEvenSubOddLSDAutomaton m).step 1 d = if Even (d : ℕ) then 1 else 3 := by
  rfl

/-- Transition of `mryEvenSubOddLSDAutomaton m` from state `2`. -/
@[simp]
theorem mryEvenSubOddLSDAutomaton_step_two (m : ℕ) (d : Fin m) :
    (mryEvenSubOddLSDAutomaton m).step 2 d = if Even (d : ℕ) then 2 else 3 := by
  rfl

/-- Transition of `mryEvenSubOddLSDAutomaton m` from the sink state `3`. -/
@[simp]
theorem mryEvenSubOddLSDAutomaton_step_three (m : ℕ) (d : Fin m) :
    (mryEvenSubOddLSDAutomaton m).step 3 d = 3 := by
  rfl

private theorem evalFrom_three_mryEvenSubOddLSDAutomaton (m : ℕ) (w : List (Fin m)) :
    (mryEvenSubOddLSDAutomaton m).evalFrom 3 w = 3 := by
  induction w with
  | nil => simp
  | cons d w ih => rw [TauCeti.DFAO.evalFrom_cons, mryEvenSubOddLSDAutomaton_step_three, ih]

private theorem evalFrom_one_mryEvenSubOddLSDAutomaton (m : ℕ) (w : List (Fin m)) :
    (mryEvenSubOddLSDAutomaton m).evalFrom 1 w =
      if ∀ d ∈ w, Even (d : ℕ) then 1 else 3 := by
  induction w with
  | nil => simp
  | cons d w ih =>
    rw [TauCeti.DFAO.evalFrom_cons, mryEvenSubOddLSDAutomaton_step_one]
    by_cases hd : Even (d : ℕ)
    · simp [hd, ih]
    · simp [hd, evalFrom_three_mryEvenSubOddLSDAutomaton]

private theorem evalFrom_two_mryEvenSubOddLSDAutomaton (m : ℕ) (w : List (Fin m)) :
    (mryEvenSubOddLSDAutomaton m).evalFrom 2 w =
      if ∀ d ∈ w, Even (d : ℕ) then 2 else 3 := by
  induction w with
  | nil => simp
  | cons d w ih =>
    rw [TauCeti.DFAO.evalFrom_cons, mryEvenSubOddLSDAutomaton_step_two]
    by_cases hd : Even (d : ℕ)
    · simp [hd, ih]
    · simp [hd, evalFrom_three_mryEvenSubOddLSDAutomaton]

/-- For even $m \ge 2$, `mryEvenSubOddLSDAutomaton m` evaluates to $e_m(n) - o_m(n)$ on the
canonical least-significant-digit-first base-$m$ expansion of every $n \in \mathbb{N}$. -/
theorem mryEvenSubOddLSDAutomaton_eval {m : ℕ} [NeZero m] (hm : 2 ≤ m) (heven : Even m)
    (n : ℕ) :
    (mryEvenSubOddLSDAutomaton m).output
        ((mryEvenSubOddLSDAutomaton m).eval ((Nat.digits m n).map (Fin.ofNat m))) =
      (mryEvenPartTotal m hm n : ℤ) - (mryOddPartTotal m hm n : ℤ) := by
  rw [← mryPoly_eval_neg_one_eq_even_sub_odd]
  cases n with
  | zero => simp
  | succ k =>
    set n := k + 1
    have hd_eq : Nat.digits m n = n % m :: (Nat.digits m n).tail := by
      rw [Nat.digits_def' (by omega : 1 < m) (Nat.succ_pos k), List.tail_cons]
    have htail_even :
        (∀ d ∈ (Nat.digits m n).tail.map (Fin.ofNat m), Even (d : ℕ)) ↔
          ∀ d ∈ (Nat.digits m n).tail, Even d := by
      simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      refine ⟨fun h d hd ↦ ?_, fun h d hd ↦ ?_⟩ <;>
        have hlt : d < m :=
          Nat.digits_lt_base (by omega) (by rw [hd_eq]; exact List.mem_cons_of_mem _ hd)
      · have hd' := h d hd; rwa [Fin.val_ofNat, Nat.mod_eq_of_lt hlt] at hd'
      · rw [Fin.val_ofNat, Nat.mod_eq_of_lt hlt]; exact h d hd
    conv_lhs =>
      rw [hd_eq, List.map_cons, TauCeti.DFAO.eval_cons, mryEvenSubOddLSDAutomaton_start,
        mryEvenSubOddLSDAutomaton_step_zero, Fin.val_ofNat,
        Nat.mod_eq_of_lt (Nat.mod_lt n (by omega))]
    by_cases hodd_tail : ∃ d ∈ (Nat.digits m n).tail, ¬ Even d
    · have hnot_all : ¬ ∀ d ∈ (Nat.digits m n).tail.map (Fin.ofNat m), Even (d : ℕ) := by
        rw [htail_even]
        intro hall
        obtain ⟨d, hd, hne⟩ := hodd_tail
        exact hne (hall d hd)
      rw [(mryPoly_eval_neg_one_eq_zero_iff_of_even hm heven n).mpr hodd_tail]
      by_cases ha0 : Even (n % m)
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ha0 h), evalFrom_one_mryEvenSubOddLSDAutomaton,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hnot_all),
          mryEvenSubOddLSDAutomaton_output_three]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h ha0), evalFrom_two_mryEvenSubOddLSDAutomaton,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hnot_all),
          mryEvenSubOddLSDAutomaton_output_three]
    · have hall : ∀ d ∈ (Nat.digits m n).tail, Even d := by
        intro d hd; by_contra hne; exact hodd_tail ⟨d, hd, hne⟩
      have hall_map : ∀ d ∈ (Nat.digits m n).tail.map (Fin.ofNat m), Even (d : ℕ) :=
        htail_even.mpr hall
      have hprod_one :
          (((Nat.digits m n).tail.map (fun d ↦ (1 + (-1 : ℤ) ^ d) / 2)).prod) = 1 := by
        have hmap_one :
            ((Nat.digits m n).tail.map (fun d ↦ (1 + (-1 : ℤ) ^ d) / 2)) =
              ((Nat.digits m n).tail.map (fun _ ↦ (1 : ℤ))) :=
          List.map_congr_left fun d hd ↦ by
            rw [half_one_add_neg_one_pow_eq_ite,
              ite_eq_left_iff.mpr (fun h ↦ absurd (hall d hd) h)]
        rw [hmap_one, List.prod_map_one]
      rw [mryPoly_eval_neg_one_of_even hm heven n, hprod_one, mul_one]
      by_cases ha0 : Even (n % m)
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ha0 h), evalFrom_one_mryEvenSubOddLSDAutomaton,
          ite_eq_left_iff.mpr (fun h ↦ absurd hall_map h),
          mryEvenSubOddLSDAutomaton_output_one, ha0.neg_one_pow]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h ha0), evalFrom_two_mryEvenSubOddLSDAutomaton,
          ite_eq_left_iff.mpr (fun h ↦ absurd hall_map h),
          mryEvenSubOddLSDAutomaton_output_two, (Nat.not_even_iff_odd.mp ha0).neg_one_pow]

/-- Explicit 3-state deterministic finite automaton with output computing $e_m(n) - o_m(n)$ for
even $m \ge 2$ on base-$m$ digits read most significant digit first. State `0` is the initial
state (output `1`), state `1` is reached on the first odd digit (output `-1`), and state `2` is
the sink state reached whenever any subsequent digit follows an odd digit (output `0`), equipped
with a self-loop on all input digits so the `DFAO` transition function is total. -/
def mryEvenSubOddMSDAutomaton (m : ℕ) : TauCeti.DFAO (Fin m) (Fin 3) ℤ where
  step q d :=
    if q = 0 then (if Even (d : ℕ) then 0 else 1)
    else 2
  start := 0
  output q :=
    if q = 0 then 1
    else if q = 1 then -1
    else 0

/-- Start state of `mryEvenSubOddMSDAutomaton m`. -/
@[simp]
theorem mryEvenSubOddMSDAutomaton_start (m : ℕ) : (mryEvenSubOddMSDAutomaton m).start = 0 := by
  rfl

/-- Output of `mryEvenSubOddMSDAutomaton m` on state `0`. -/
@[simp]
theorem mryEvenSubOddMSDAutomaton_output_zero (m : ℕ) :
    (mryEvenSubOddMSDAutomaton m).output 0 = 1 := by
  rfl

/-- Output of `mryEvenSubOddMSDAutomaton m` on state `1`. -/
@[simp]
theorem mryEvenSubOddMSDAutomaton_output_one (m : ℕ) :
    (mryEvenSubOddMSDAutomaton m).output 1 = -1 := by
  rfl

/-- Output of `mryEvenSubOddMSDAutomaton m` on state `2`. -/
@[simp]
theorem mryEvenSubOddMSDAutomaton_output_two (m : ℕ) :
    (mryEvenSubOddMSDAutomaton m).output 2 = 0 := by
  rfl

/-- Transition of `mryEvenSubOddMSDAutomaton m` from state `0`. -/
@[simp]
theorem mryEvenSubOddMSDAutomaton_step_zero (m : ℕ) (d : Fin m) :
    (mryEvenSubOddMSDAutomaton m).step 0 d = if Even (d : ℕ) then 0 else 1 := by
  rfl

/-- Transition of `mryEvenSubOddMSDAutomaton m` from state `1`. -/
@[simp]
theorem mryEvenSubOddMSDAutomaton_step_one (m : ℕ) (d : Fin m) :
    (mryEvenSubOddMSDAutomaton m).step 1 d = 2 := by
  rfl

/-- Transition of `mryEvenSubOddMSDAutomaton m` from the sink state `2`. -/
@[simp]
theorem mryEvenSubOddMSDAutomaton_step_two (m : ℕ) (d : Fin m) :
    (mryEvenSubOddMSDAutomaton m).step 2 d = 2 := by
  rfl

private theorem eval_mryEvenSubOddMSDAutomaton_of_forall_even {m : ℕ} (w : List (Fin m))
    (hw : ∀ d ∈ w, Even (d : ℕ)) :
    (mryEvenSubOddMSDAutomaton m).eval w = 0 := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w a ih =>
    rw [TauCeti.DFAO.eval_append_singleton,
      ih (fun d hd ↦ hw d (List.mem_append_left _ hd))]
    have ha : Even (a : ℕ) := hw a (List.mem_append_right _ (List.mem_singleton_self a))
    simp [ha]

private theorem eval_mryEvenSubOddMSDAutomaton_of_exists_odd {m : ℕ} (w : List (Fin m))
    (hw : ∃ d ∈ w, ¬ Even (d : ℕ)) :
    (mryEvenSubOddMSDAutomaton m).eval w = 1 ∨ (mryEvenSubOddMSDAutomaton m).eval w = 2 := by
  induction w using List.reverseRecOn with
  | nil => simp at hw
  | append_singleton w a ih =>
    rw [TauCeti.DFAO.eval_append_singleton]
    by_cases hw_odd : ∃ d ∈ w, ¬ Even (d : ℕ)
    · rcases ih hw_odd with h1 | h2
      · right; rw [h1, mryEvenSubOddMSDAutomaton_step_one]
      · right; rw [h2, mryEvenSubOddMSDAutomaton_step_two]
    · have hw_even : ∀ d ∈ w, Even (d : ℕ) := by
        intro d hd; by_contra hne; exact hw_odd ⟨d, hd, hne⟩
      obtain ⟨d, hd, hodd⟩ := hw
      have ha_odd : ¬ Even (a : ℕ) := by
        rcases List.mem_append.mp hd with hdw | hda
        · exact absurd (hw_even d hdw) hodd
        · rw [List.mem_singleton] at hda; rwa [← hda]
      left
      rw [eval_mryEvenSubOddMSDAutomaton_of_forall_even w hw_even]
      simp [ha_odd]

/-- For even $m \ge 2$, `mryEvenSubOddMSDAutomaton m` evaluates to $e_m(n) - o_m(n)$ on the
canonical most-significant-digit-first base-$m$ expansion of every $n \in \mathbb{N}$. -/
theorem mryEvenSubOddMSDAutomaton_eval {m : ℕ} [NeZero m] (hm : 2 ≤ m) (heven : Even m)
    (n : ℕ) :
    (mryEvenSubOddMSDAutomaton m).output
        ((mryEvenSubOddMSDAutomaton m).eval (((Nat.digits m n).map (Fin.ofNat m)).reverse)) =
      (mryEvenPartTotal m hm n : ℤ) - (mryOddPartTotal m hm n : ℤ) := by
  rw [← mryPoly_eval_neg_one_eq_even_sub_odd]
  cases n with
  | zero => simp
  | succ k =>
    set n := k + 1
    have hd_eq : Nat.digits m n = n % m :: (Nat.digits m n).tail := by
      rw [Nat.digits_def' (by omega : 1 < m) (Nat.succ_pos k), List.tail_cons]
    have htail_even :
        (∀ d ∈ ((Nat.digits m n).tail.map (Fin.ofNat m)).reverse, Even (d : ℕ)) ↔
          ∀ d ∈ (Nat.digits m n).tail, Even d := by
      simp only [List.mem_reverse, List.mem_map, forall_exists_index, and_imp,
        forall_apply_eq_imp_iff₂]
      refine ⟨fun h d hd ↦ ?_, fun h d hd ↦ ?_⟩ <;>
        have hlt : d < m :=
          Nat.digits_lt_base (by omega) (by rw [hd_eq]; exact List.mem_cons_of_mem _ hd)
      · have hd' := h d hd; rwa [Fin.val_ofNat, Nat.mod_eq_of_lt hlt] at hd'
      · rw [Fin.val_ofNat, Nat.mod_eq_of_lt hlt]; exact h d hd
    conv_lhs =>
      rw [hd_eq, List.map_cons, List.reverse_cons, TauCeti.DFAO.eval_append_singleton]
    by_cases hodd_tail : ∃ d ∈ (Nat.digits m n).tail, ¬ Even d
    · have hodd_rev :
          ∃ d ∈ ((Nat.digits m n).tail.map (Fin.ofNat m)).reverse, ¬ Even (d : ℕ) := by
        by_contra hno
        obtain ⟨d, hd, hne⟩ := hodd_tail
        exact hne (htail_even.mp (fun d' hd' ↦ by by_contra hne'; exact hno ⟨d', hd', hne'⟩) d hd)
      rcases eval_mryEvenSubOddMSDAutomaton_of_exists_odd _ hodd_rev with h1 | h2
      · rw [h1, mryEvenSubOddMSDAutomaton_step_one, mryEvenSubOddMSDAutomaton_output_two,
          (mryPoly_eval_neg_one_eq_zero_iff_of_even hm heven n).mpr hodd_tail]
      · rw [h2, mryEvenSubOddMSDAutomaton_step_two, mryEvenSubOddMSDAutomaton_output_two,
          (mryPoly_eval_neg_one_eq_zero_iff_of_even hm heven n).mpr hodd_tail]
    · have hall : ∀ d ∈ (Nat.digits m n).tail, Even d := by
        intro d hd; by_contra hne; exact hodd_tail ⟨d, hd, hne⟩
      have hall_rev :
          ∀ d ∈ ((Nat.digits m n).tail.map (Fin.ofNat m)).reverse, Even (d : ℕ) :=
        htail_even.mpr hall
      have hprod_one :
          (((Nat.digits m n).tail.map (fun d ↦ (1 + (-1 : ℤ) ^ d) / 2)).prod) = 1 := by
        have hmap_one :
            ((Nat.digits m n).tail.map (fun d ↦ (1 + (-1 : ℤ) ^ d) / 2)) =
              ((Nat.digits m n).tail.map (fun _ ↦ (1 : ℤ))) :=
          List.map_congr_left fun d hd ↦ by
            rw [half_one_add_neg_one_pow_eq_ite,
              ite_eq_left_iff.mpr (fun h ↦ absurd (hall d hd) h)]
        rw [hmap_one, List.prod_map_one]
      rw [eval_mryEvenSubOddMSDAutomaton_of_forall_even _ hall_rev,
        mryPoly_eval_neg_one_of_even hm heven n, hprod_one, mul_one,
        mryEvenSubOddMSDAutomaton_step_zero]
      by_cases ha0 : Even (n % m)
      · simp [ha0, ha0.neg_one_pow]
      · simp [ha0, (Nat.not_even_iff_odd.mp ha0).neg_one_pow]

/-! ### Odd $m$: Nonvanishing, Unboundedness, and Exact Sign -/

/-- For odd $m \ge 2$, $p_m(n, -1) = (-1)^n p_m(n, 1)$ for every $n \in \mathbb{N}$. -/
theorem mryPoly_eval_neg_one_of_odd {m : ℕ} (hm : 2 ≤ m) (hodd : Odd m) (n : ℕ) :
    (mryPoly m hm n).eval (-1) = (-1 : ℤ) ^ n * (mryPoly m hm n).eval 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ k =>
      by_cases hdvd : m ∣ k + 1
      · obtain ⟨q, hq⟩ := hdvd
        have hq1 : 1 ≤ q := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hq
        have ih_prev := ih (m * q - 1) (by omega)
        have ih_q := ih q (by nlinarith)
        have hm_pow : (-1 : ℤ) ^ (m * q) = (-1 : ℤ) ^ q := by
          rw [pow_mul, hodd.neg_one_pow]
        have hm_prev_pow : (-1 : ℤ) * (-1 : ℤ) ^ (m * q - 1) = (-1 : ℤ) ^ (m * q) := by
          have hpos : 1 ≤ m * q := by nlinarith
          calc (-1 : ℤ) * (-1 : ℤ) ^ (m * q - 1)
              = (-1 : ℤ) ^ (m * q - 1 + 1) := by rw [pow_succ']
            _ = (-1 : ℤ) ^ (m * q) := by congr 1; omega
        rw [hq, mryPoly_mul m hm hq1, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
          Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, one_mul, ih_prev, ih_q,
          ← mul_assoc, hm_prev_pow, ← hm_pow, mul_add]
      · have ih_k := ih k (Nat.lt_succ_self k)
        rw [mryPoly_succ_of_not_dvd m hm hdvd, Polynomial.eval_mul, Polynomial.eval_X,
          Polynomial.eval_mul, Polynomial.eval_X, one_mul, ih_k, ← mul_assoc, ← pow_succ']

/-- For odd $m \ge 2$, $p_m(n, -1) \ne 0$ for every $n \in \mathbb{N}$. -/
theorem mryPoly_eval_neg_one_ne_zero_of_odd {m : ℕ} (hm : 2 ≤ m) (hodd : Odd m) (n : ℕ) :
    (mryPoly m hm n).eval (-1) ≠ 0 := by
  rw [mryPoly_eval_neg_one_of_odd hm hodd n, mryPoly_eval_one]
  refine mul_ne_zero (pow_ne_zero n (by norm_num)) ?_
  have hpos := one_le_mryPartTotal m hm n
  omega

private theorem mryPartTotal_mono (m : ℕ) (hm : 2 ≤ m) : Monotone (mryPartTotal m hm) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  have heq : (mryPartTotal m hm n : ℤ) ≤ (mryPartTotal m hm (n + 1) : ℤ) := by
    rw [← mryPoly_eval_one m hm n, ← mryPoly_eval_one m hm (n + 1)]
    by_cases hdvd : m ∣ n + 1
    · obtain ⟨q, hq⟩ := hdvd
      have hq1 : 1 ≤ q := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hq
      have hsub : m * q - 1 = n := by omega
      rw [hq, mryPoly_mul m hm hq1, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
        one_mul, hsub, mryPoly_eval_one, mryPoly_eval_one]
      omega
    · rw [mryPoly_succ_of_not_dvd m hm hdvd, Polynomial.eval_mul, Polynomial.eval_X, one_mul]
  exact Int.ofNat_le.mp heq

private theorem add_one_le_mryPartTotal_mul (m : ℕ) (hm : 2 ≤ m) (k : ℕ) :
    k + 1 ≤ mryPartTotal m hm (m * k) := by
  induction k with
  | zero => simpa using one_le_mryPartTotal m hm 0
  | succ k ih =>
    have heq : (mryPartTotal m hm (m * (k + 1)) : ℤ) =
        (mryPartTotal m hm (m * k) : ℤ) + (mryPartTotal m hm (k + 1) : ℤ) := by
      rw [← mryPoly_eval_one m hm (m * (k + 1)), mryPoly_mul_succ, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, one_pow, one_mul,
        mryPoly_eval_one, mryPoly_eval_one]
    have hpos := one_le_mryPartTotal m hm (k + 1)
    omega

private theorem div_add_one_le_mryPartTotal (m : ℕ) (hm : 2 ≤ m) (n : ℕ) :
    n / m + 1 ≤ mryPartTotal m hm n :=
  (add_one_le_mryPartTotal_mul m hm (n / m)).trans
    (mryPartTotal_mono m hm (Nat.mul_div_le n m))

/-- For odd $m \ge 2$, $|p_m(n, -1)| \to \infty$ as $n \to \infty$. -/
theorem tendsto_abs_mryPoly_eval_neg_one_of_odd {m : ℕ} (hm : 2 ≤ m) (hodd : Odd m) :
    Filter.Tendsto (fun n ↦ |(mryPoly m hm n).eval (-1)|) Filter.atTop Filter.atTop := by
  have heq : (fun n ↦ |(mryPoly m hm n).eval (-1)|) = fun n ↦ (mryPartTotal m hm n : ℤ) := by
    funext n
    rw [mryPoly_eval_neg_one_of_odd hm hodd n, mryPoly_eval_one, abs_mul, abs_pow,
      abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (Int.natCast_nonneg _)]
  rw [heq, Filter.tendsto_atTop]
  intro B
  refine Filter.eventually_atTop.mpr ⟨m * B.toNat, fun n hn ↦ ?_⟩
  have hdiv : B.toNat ≤ n / m :=
    (Nat.le_div_iff_mul_le (by omega : 0 < m)).mpr (by simpa [mul_comm] using hn)
  have hbound := div_add_one_le_mryPartTotal m hm n
  omega

/-- For odd $m \ge 2$, $|e_m(n) - o_m(n)| \to \infty$ as $n \to \infty$. -/
theorem tendsto_abs_mryEvenSubOdd_of_odd {m : ℕ} (hm : 2 ≤ m) (hodd : Odd m) :
    Filter.Tendsto
      (fun n ↦ |(mryEvenPartTotal m hm n : ℤ) - (mryOddPartTotal m hm n : ℤ)|)
      Filter.atTop Filter.atTop := by
  simpa only [mryPoly_eval_neg_one_eq_even_sub_odd] using
    tendsto_abs_mryPoly_eval_neg_one_of_odd hm hodd

/-- For odd $m \ge 2$ and every $n \in \mathbb{N}$, $(-1)^n (e_m(n) - o_m(n)) > 0$. -/
theorem neg_one_pow_mul_mryEvenSubOdd_pos_of_odd {m : ℕ} (hm : 2 ≤ m) (hodd : Odd m) (n : ℕ) :
    0 < (-1 : ℤ) ^ n * ((mryEvenPartTotal m hm n : ℤ) - (mryOddPartTotal m hm n : ℤ)) := by
  rw [← mryPoly_eval_neg_one_eq_even_sub_odd, mryPoly_eval_neg_one_of_odd hm hodd n,
    ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul, mryPoly_eval_one]
  have hpos := one_le_mryPartTotal m hm n
  omega

/-! ### Concrete Non-Vacuity Checks -/

/-- The LSD automaton computes $e_2(5) - o_2(5) = 0$. -/
example :
    (mryEvenSubOddLSDAutomaton 2).output
        ((mryEvenSubOddLSDAutomaton 2).eval ((Nat.digits 2 5).map (Fin.ofNat 2))) = 0 := by
  rw [mryEvenSubOddLSDAutomaton_eval le_rfl even_two 5,
    mryEvenPartTotal_sub_odd_of_even le_rfl even_two 5]
  decide

/-- The MSD automaton computes $e_2(5) - o_2(5) = 0$. -/
example :
    (mryEvenSubOddMSDAutomaton 2).output
        ((mryEvenSubOddMSDAutomaton 2).eval
          (((Nat.digits 2 5).map (Fin.ofNat 2)).reverse)) = 0 := by
  rw [mryEvenSubOddMSDAutomaton_eval le_rfl even_two 5,
    mryEvenPartTotal_sub_odd_of_even le_rfl even_two 5]
  decide

/-- For $m = 3$ and $n = 4$, $(-1)^4 (e_3(4) - o_3(4)) > 0$. -/
example : 0 < (-1 : ℤ) ^ 4 * ((mryEvenPartTotal 3 (by decide) 4 : ℤ) -
    (mryOddPartTotal 3 (by decide) 4 : ℤ)) :=
  neg_one_pow_mul_mryEvenSubOdd_pos_of_odd (by decide) (by decide) 4

end Papers.arxiv_2403_07477
