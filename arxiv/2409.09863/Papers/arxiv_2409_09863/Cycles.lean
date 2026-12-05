module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. Bradley Fox, Nathan H. Fox, Helen G.
   Grundman, Rachel Lynn, Changningphaabi Namoijam, Mary Vanderschoot, "Elated Numbers",
   arXiv:2409.09863, https://arxiv.org/abs/2409.09863. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_09863.Defs
public import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Cycles and Fixed Points of Elated Numbers

This module formalizes Section 2 (Cycles and Fixed Points) and the base-2 elatedness remark from
the introduction of Fox–Fox–Grundman–Lynn–Namoijam–Vanderschoot, *Elated Numbers*
(`arXiv:2409.09863`, `main.tex:89` and `main.tex:150-223`):

- Lemma 4 (`L:E2bounded`): $E_{2,b}(a) < a$ (and hence $S_{2,b}(a) < a$) for all $b \ge 2$ and
  $a \ge b^3$.
- Eventual descent below $b^3$, orbit entry into `elatedCycles b`, finiteness of `elatedCycles b`,
  and the existence of an orbit element below $b^3$ for every cycle element.
- Theorem 5 and Table 1 (`cycletable`): exact fixed points and cycles of $E_{2,b}$ for every base
  $2 \le b \le 10$, verified by structural reduction via `E₂Fuel b 4` under standard Lean axioms.
- Every positive integer is $2$-elated (`isElated_two`).
-/

namespace Papers.arxiv_2409_09863

public section

/-! ### Private arithmetic and digit-sum helpers -/

private lemma ofDigits_eq_sum (b : ℕ) (L : List ℕ) :
    Nat.ofDigits b L = ∑ i ∈ Finset.range L.length, L.getD i 0 * b ^ i := by
  induction L with
  | nil => simp
  | cons d ds ih =>
    simp only [Nat.ofDigits_cons, List.length_cons, Finset.sum_range_succ', pow_zero, mul_one,
      List.getD_cons_zero, List.getD_cons_succ, ih, Finset.mul_sum]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pow_succ']
    ring

private lemma map_sq_sum_eq_sum (L : List ℕ) :
    (L.map (· ^ 2)).sum = ∑ i ∈ Finset.range L.length, (L.getD i 0) ^ 2 := by
  induction L with
  | nil => simp
  | cons d ds ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Finset.sum_range_succ',
      List.getD_cons_zero, List.getD_cons_succ, ih]
    rw [add_comm]

private lemma sum_range_split {n : ℕ} (hn : 3 ≤ n) (f : ℕ → ℕ) :
    ∑ i ∈ Finset.range (n + 1), f i =
      f 0 + f 1 + (∑ i ∈ Finset.Ico 2 n, f i) + f n := by
  rw [Finset.sum_range_succ]
  have hsplit : Finset.range n = insert 0 (insert 1 (Finset.Ico 2 n)) := by
    ext i
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
  ring

private lemma getD_lt_of_forall {L : List ℕ} {b : ℕ} (hb : 0 < b)
    (hL : ∀ d ∈ L, d < b) (i : ℕ) : L.getD i 0 < b := by
  induction L generalizing i with
  | nil => simpa using hb
  | cons x xs ih =>
    cases i with
    | zero => exact hL x (List.mem_cons_self ..)
    | succ i => exact ih (fun d hd => hL d (List.mem_cons_of_mem x hd)) i

private lemma getD_digits_lt {b a i : ℕ} (hb : 2 ≤ b) :
    (Nat.digits b a).getD i 0 < b :=
  getD_lt_of_forall (by omega) (fun _ hd => Nat.digits_lt_base (by omega) hd) i

private lemma getLastD_eq_getD_pred (L : List ℕ) (hL : L ≠ []) :
    L.getLastD 0 = L.getD (L.length - 1) 0 := by
  induction L with
  | nil => exact absurd rfl hL
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      have hne : y :: ys ≠ [] := List.cons_ne_nil y ys
      simpa [List.getLastD] using ih hne

private lemma three_mul_pred_sq_lt_cube {b : ℕ} (hb : 2 ≤ b) :
    3 * (b - 1) ^ 2 < b ^ 3 := by
  have h1 : 1 ≤ b := by omega
  zify [h1]
  nlinarith

private lemma three_mul_pred_cube_lt_pow_four {b : ℕ} (hb : 2 ≤ b) :
    3 * (b - 1) ^ 3 < b ^ 4 := by
  have h1 : 1 ≤ b := by omega
  zify [h1]
  nlinarith [sq_nonneg ((b : ℤ) - 2)]

/-! ### Lemma 4 (`L:E2bounded`), descent, and finiteness of cycles -/

/-- For every base $b \ge 2$ and integer $a \ge b^3$, the $b$-elated function strictly decreases:
$E_{2,b}(a) < a$. -/
theorem E₂_lt_self {b a : ℕ} (hb : 2 ≤ b) (ha : b ^ 3 ≤ a) : E₂ b a < a := by
  have hb0 : 0 < b := by omega
  have ha0 : 0 < a := lt_of_lt_of_le (pow_pos hb0 3) ha
  set d := Nat.digits b a with hd_def
  have hd_ne : d ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (Nat.ne_of_gt ha0)
  have hlen_gt : 3 < d.length := by
    by_contra hle
    have hle' : d.length ≤ 3 := Nat.le_of_not_lt hle
    have hlt : a < b ^ 3 := (Nat.digits_length_le_iff (by omega) a).mp hle'
    omega
  set n := d.length - 1 with hn_def
  have hn3 : 3 ≤ n := by omega
  have hlen_eq : d.length = n + 1 := by omega
  have hlead_eq : leadingDigit b a = d.getD n 0 := by
    rw [leadingDigit_def]
    exact getLastD_eq_getD_pred d hd_ne
  set c := leadingDigit b a with hc_def
  have hc_pos : 0 < c := leadingDigit_pos ha0
  have hc_le : c ≤ b - 1 := Nat.le_sub_one_of_lt (leadingDigit_lt hb ha0)
  have hdig_le : ∀ i, d.getD i 0 ≤ b - 1 := fun i =>
    Nat.le_sub_one_of_lt (getD_digits_lt hb)
  have ha_eq : a = ∑ i ∈ Finset.range (n + 1), d.getD i 0 * b ^ i := by
    have hof := Nat.ofDigits_digits b a
    rw [ofDigits_eq_sum, hlen_eq] at hof
    exact hof.symm
  have hE_eq : E₂ b a = ∑ i ∈ Finset.range (n + 1), c * (d.getD i 0) ^ 2 := by
    rw [E₂_def, S₂_def, ← hd_def, map_sq_sum_eq_sum, hlen_eq, Finset.mul_sum]
  rw [hE_eq, ha_eq, sum_range_split hn3, sum_range_split hn3]
  have hmid :
      ∑ i ∈ Finset.Ico 2 n, c * (d.getD i 0) ^ 2 ≤
        ∑ i ∈ Finset.Ico 2 n, d.getD i 0 * b ^ i := by
    refine Finset.sum_le_sum fun i hi => ?_
    have hi2 : 2 ≤ i := (Finset.mem_Ico.mp hi).1
    have hdi : d.getD i 0 ≤ b - 1 := hdig_le i
    have hcd : c * d.getD i 0 ≤ b ^ 2 := by
      calc c * d.getD i 0 ≤ (b - 1) * (b - 1) := Nat.mul_le_mul hc_le hdi
        _ ≤ b * b := Nat.mul_le_mul (Nat.sub_le b 1) (Nat.sub_le b 1)
        _ = b ^ 2 := (sq b).symm
    have hpow : b ^ 2 ≤ b ^ i := Nat.pow_le_pow_right hb0 hi2
    calc c * (d.getD i 0) ^ 2 = d.getD i 0 * (c * d.getD i 0) := by ring
      _ ≤ d.getD i 0 * b ^ 2 := Nat.mul_le_mul_left _ hcd
      _ ≤ d.getD i 0 * b ^ i := Nat.mul_le_mul_left _ hpow
  have hsq_le : (d.getD 0 0) ^ 2 + (d.getD 1 0) ^ 2 + (d.getD n 0) ^ 2 ≤ 3 * (b - 1) ^ 2 := by
    have h0 : (d.getD 0 0) ^ 2 ≤ (b - 1) ^ 2 := Nat.pow_le_pow_left (hdig_le 0) 2
    have h1 : (d.getD 1 0) ^ 2 ≤ (b - 1) ^ 2 := Nat.pow_le_pow_left (hdig_le 1) 2
    have hn' : (d.getD n 0) ^ 2 ≤ (b - 1) ^ 2 := Nat.pow_le_pow_left (hdig_le n) 2
    omega
  have houter :
      c * (d.getD 0 0) ^ 2 + c * (d.getD 1 0) ^ 2 + c * (d.getD n 0) ^ 2 <
        d.getD 0 0 * b ^ 0 + d.getD 1 0 * b ^ 1 + d.getD n 0 * b ^ n := by
    have hlt3 : 3 * (b - 1) ^ 2 < b ^ 3 := three_mul_pred_sq_lt_cube hb
    have hpow3 : b ^ 3 ≤ b ^ n := Nat.pow_le_pow_right hb0 hn3
    have hlt_n : (d.getD 0 0) ^ 2 + (d.getD 1 0) ^ 2 + (d.getD n 0) ^ 2 < b ^ n := by omega
    have hmul : c * ((d.getD 0 0) ^ 2 + (d.getD 1 0) ^ 2 + (d.getD n 0) ^ 2) < c * b ^ n :=
      Nat.mul_lt_mul_of_pos_left hlt_n hc_pos
    have hdn : d.getD n 0 = c := hlead_eq.symm
    rw [hdn, mul_add, mul_add] at hmul
    rw [hdn]
    omega
  omega

/-- For every base $b \ge 2$ and integer $a \ge b^3$, the $b$-happy function strictly decreases:
$S_{2,b}(a) < a$. -/
theorem S₂_lt_self {b a : ℕ} (hb : 2 ≤ b) (ha : b ^ 3 ≤ a) : S₂ b a < a := by
  have ha0 : 0 < a := lt_of_lt_of_le (pow_pos (by omega) 3) ha
  exact lt_of_le_of_lt (S₂_le_E₂ ha0) (E₂_lt_self hb ha)

/-- For every base $b \ge 2$, the interval $[0, b^4)$ is invariant under $E_{2,b}$. -/
theorem E₂_lt_pow_four {b a : ℕ} (hb : 2 ≤ b) (ha : a < b ^ 4) : E₂ b a < b ^ 4 := by
  by_cases h3 : b ^ 3 ≤ a
  · exact lt_trans (E₂_lt_self hb h3) ha
  · push Not at h3
    rcases Nat.eq_zero_or_pos a with rfl | ha0
    · simp only [E₂_zero]
      exact pow_pos (by omega) 4
    · have hlen : (Nat.digits b a).length ≤ 3 :=
        (Nat.digits_length_le_iff (by omega) a).mpr h3
      have hS_le : S₂ b a ≤ 3 * (b - 1) ^ 2 := by
        rw [S₂_def, map_sq_sum_eq_sum]
        calc ∑ i ∈ Finset.range (Nat.digits b a).length, ((Nat.digits b a).getD i 0) ^ 2
            ≤ ∑ _i ∈ Finset.range (Nat.digits b a).length, (b - 1) ^ 2 := by
              refine Finset.sum_le_sum fun i _ => ?_
              exact Nat.pow_le_pow_left (Nat.le_sub_one_of_lt (getD_digits_lt hb)) 2
          _ = (Nat.digits b a).length * (b - 1) ^ 2 := by simp
          _ ≤ 3 * (b - 1) ^ 2 := Nat.mul_le_mul_right _ hlen
      have hc_le : leadingDigit b a ≤ b - 1 :=
        Nat.le_sub_one_of_lt (leadingDigit_lt hb ha0)
      have hE_le : E₂ b a ≤ 3 * (b - 1) ^ 3 := by
        rw [E₂_def]
        calc leadingDigit b a * S₂ b a
            ≤ (b - 1) * (3 * (b - 1) ^ 2) := Nat.mul_le_mul hc_le hS_le
          _ = 3 * (b - 1) ^ 3 := by ring
      exact lt_of_le_of_lt hE_le (three_mul_pred_cube_lt_pow_four hb)

private lemma iterate_E₂_lt_pow_four {b a : ℕ} (hb : 2 ≤ b) (ha : a < b ^ 4) (k : ℕ) :
    (E₂ b)^[k] a < b ^ 4 := by
  induction k with
  | zero => exact ha
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact E₂_lt_pow_four hb ih

/-- Every positive integer eventually drops below $b^3$ under iteration of $E_{2,b}$. -/
theorem exists_iterate_E₂_lt_cube {b a : ℕ} (hb : 2 ≤ b) (ha : 0 < a) :
    ∃ k : ℕ, (E₂ b)^[k] a < b ^ 3 := by
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    by_cases h : a < b ^ 3
    · exact ⟨0, h⟩
    · have hlt : E₂ b a < a := E₂_lt_self hb (Nat.le_of_not_lt h)
      obtain ⟨k, hk⟩ := ih (E₂ b a) hlt (E₂_pos ha)
      refine ⟨k + 1, ?_⟩
      rwa [Function.iterate_succ_apply]

/-- Every positive integer eventually enters a cycle of $E_{2,b}$. -/
theorem exists_iterate_E₂_mem_elatedCycles {b a : ℕ} (hb : 2 ≤ b) (ha : 0 < a) :
    ∃ k : ℕ, (E₂ b)^[k] a ∈ elatedCycles b := by
  obtain ⟨k₀, hk₀⟩ := exists_iterate_E₂_lt_cube hb ha
  set a₀ := (E₂ b)^[k₀] a with ha₀_def
  have ha₀_pos : 0 < a₀ := iterate_E₂_pos ha k₀
  have h34 : b ^ 3 < b ^ 4 := Nat.pow_lt_pow_right (by omega) (by omega)
  have ha₀_lt : a₀ < b ^ 4 := lt_trans hk₀ h34
  let f : Fin (b ^ 4 + 1) → Fin (b ^ 4) := fun i =>
    ⟨(E₂ b)^[i.1] a₀, iterate_E₂_lt_pow_four hb ha₀_lt i.1⟩
  have hcard : Fintype.card (Fin (b ^ 4)) < Fintype.card (Fin (b ^ 4 + 1)) := by
    simp
  obtain ⟨i, j, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hval : (E₂ b)^[i.1] a₀ = (E₂ b)^[j.1] a₀ := congrArg Fin.val heq
  have hne_nat : i.1 ≠ j.1 := fun h => hne (Fin.ext h)
  rcases Nat.lt_or_gt_of_ne hne_nat with hij | hji
  · refine ⟨i.1 + k₀, (mem_elatedCycles_iff b _).mpr ⟨iterate_E₂_pos ha _, j.1 - i.1, by omega, ?_⟩⟩
    rw [Function.iterate_add_apply, ← ha₀_def, ← Function.iterate_add_apply,
      Nat.sub_add_cancel (Nat.le_of_lt hij)]
    exact hval.symm
  · refine ⟨j.1 + k₀, (mem_elatedCycles_iff b _).mpr ⟨iterate_E₂_pos ha _, i.1 - j.1, by omega, ?_⟩⟩
    rw [Function.iterate_add_apply, ← ha₀_def, ← Function.iterate_add_apply,
      Nat.sub_add_cancel (Nat.le_of_lt hji)]
    exact hval

private lemma iterate_mul_eq_of_iterate_eq {f : ℕ → ℕ} {x m : ℕ}
    (h : f^[m] x = x) (q : ℕ) : f^[q * m] x = x := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, Function.iterate_add_apply, h, ih]

/-- Every element in a cycle of $E_{2,b}$ is strictly less than $b^4$, so `elatedCycles b` is
finite. -/
theorem elatedCycles_finite {b : ℕ} (hb : 2 ≤ b) : (elatedCycles b).Finite := by
  refine (Set.finite_lt_nat (b ^ 4)).subset ?_
  intro x hx
  rw [mem_elatedCycles_iff] at hx
  rcases hx with ⟨hx0, m, hm, hiter⟩
  obtain ⟨k, hk⟩ := exists_iterate_E₂_lt_cube hb hx0
  have h34 : b ^ 3 < b ^ 4 := Nat.pow_lt_pow_right (by omega) (by omega)
  have hkm : k ≤ k * m := Nat.le_mul_of_pos_right k hm
  have hback : (E₂ b)^[k * m - k] ((E₂ b)^[k] x) = x := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hkm]
    exact iterate_mul_eq_of_iterate_eq hiter k
  rw [Set.mem_ofPred_eq, ← hback]
  exact iterate_E₂_lt_pow_four hb (lt_trans hk h34) _

/-- Every cycle of $E_{2,b}$ contains an element strictly less than $b^3$. -/
theorem exists_mem_orbit_lt_cube {b a : ℕ} (hb : 2 ≤ b) (ha : a ∈ elatedCycles b) :
    ∃ k : ℕ, (E₂ b)^[k] a < b ^ 3 :=
  exists_iterate_E₂_lt_cube hb ((mem_elatedCycles_iff b a).mp ha).1

/-! ### Reusable structural cycle-verification engine -/

private lemma E₂_eq_of_fuel {b a y : ℕ} (hb : 2 ≤ b) (ha : a < b ^ 4)
    (h : E₂Fuel b 4 a = y) : E₂ b a = y := by
  rw [← E₂Fuel_eq hb ha, h]

private lemma iterate_mem_of_closed {b : ℕ} {S : List ℕ}
    (hclosed : ∀ x ∈ S, E₂ b x ∈ S) {x : ℕ} (hx : x ∈ S) (r : ℕ) :
    (E₂ b)^[r] x ∈ S := by
  induction r with
  | zero => exact hx
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    exact hclosed _ ih

private def hitsTarget (b target : ℕ) : ℕ → ℕ → Bool
  | 0, x => x == target
  | k + 1, x => (x == target) || hitsTarget b target k (E₂Fuel b 4 x)

private def isValidCycleSet (b : ℕ) (S : List ℕ) : Bool :=
  S.all fun x =>
    decide (0 < x) && decide (x < b ^ 4) && (E₂Fuel b 4 x ∈ S) &&
      hitsTarget b x S.length (E₂Fuel b 4 x)

private def reachesSetOrLt (b : ℕ) (S : List ℕ) (a : ℕ) : ℕ → ℕ → Bool
  | 0, x => decide (x < a) || x ∈ S
  | steps + 1, x =>
    if x < a then true
    else if x ∈ S then true
    else reachesSetOrLt b S a steps (E₂Fuel b 4 x)

private def allReachPow2 (b steps : ℕ) (S : List ℕ) (hi : ℕ) : ℕ → ℕ → Bool
  | 0, lo => if lo < hi then reachesSetOrLt b S lo steps lo else true
  | d + 1, lo =>
    if hi ≤ lo then true
    else allReachPow2 b steps S hi d lo && allReachPow2 b steps S hi d (lo + 2 ^ d)

private lemma hitsTarget_sound {b target k x : ℕ} (hb : 2 ≤ b) (hx : x < b ^ 4)
    (h : hitsTarget b target k x = true) : ∃ j : ℕ, (E₂ b)^[j] x = target := by
  induction k generalizing x with
  | zero =>
    simp only [hitsTarget, beq_iff_eq] at h
    exact ⟨0, h⟩
  | succ k ih =>
    simp only [hitsTarget, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | hrec
    · exact ⟨0, rfl⟩
    · rw [E₂Fuel_eq hb hx] at hrec
      obtain ⟨j, hj⟩ := ih (E₂_lt_pow_four hb hx) hrec
      exact ⟨j + 1, by simpa only [Function.iterate_succ_apply] using hj⟩

private lemma isValidCycleSet_sound {b : ℕ} {S : List ℕ} (hb : 2 ≤ b)
    (h : isValidCycleSet b S = true) :
    (∀ x ∈ S, x ∈ elatedCycles b) ∧ (∀ x ∈ S, E₂ b x ∈ S) := by
  have hall := List.all_eq_true.mp h
  have hinfo : ∀ x ∈ S, 0 < x ∧ x < b ^ 4 ∧ E₂ b x ∈ S ∧
      hitsTarget b x S.length (E₂ b x) = true := by
    intro x hx
    have h1 := hall x hx
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    rcases h1 with ⟨⟨⟨hpos, hlt⟩, hmem⟩, hhit⟩
    rw [E₂Fuel_eq hb hlt] at hmem hhit
    exact ⟨hpos, hlt, hmem, hhit⟩
  refine ⟨fun x hx => ?_, fun x hx => (hinfo x hx).2.2.1⟩
  obtain ⟨hpos, hlt, _, hhit⟩ := hinfo x hx
  obtain ⟨j, hj⟩ := hitsTarget_sound hb (E₂_lt_pow_four hb hlt) hhit
  exact (mem_elatedCycles_iff b x).mpr
    ⟨hpos, j + 1, Nat.succ_pos j, by simpa only [Function.iterate_succ_apply] using hj⟩

private lemma reachesSetOrLt_sound {b a steps x : ℕ} {S : List ℕ}
    (hb : 2 ≤ b) (hx : x < b ^ 4) (h : reachesSetOrLt b S a steps x = true) :
    ∃ k : ℕ, (E₂ b)^[k] x < a ∨ (E₂ b)^[k] x ∈ S := by
  induction steps generalizing x with
  | zero =>
    simp only [reachesSetOrLt, Bool.or_eq_true, decide_eq_true_eq] at h
    exact ⟨0, h⟩
  | succ steps ih =>
    unfold reachesSetOrLt at h
    split_ifs at h with hlt hmem
    · exact ⟨0, Or.inl hlt⟩
    · exact ⟨0, Or.inr hmem⟩
    · rw [E₂Fuel_eq hb hx] at h
      obtain ⟨k, hk⟩ := ih (E₂_lt_pow_four hb hx) h
      exact ⟨k + 1, by simpa only [Function.iterate_succ_apply] using hk⟩

private lemma allReachPow2_mem {b steps hi d lo a : ℕ} {S : List ℕ}
    (h : allReachPow2 b steps S hi d lo = true)
    (hlo : lo ≤ a) (hhi : a < lo + 2 ^ d) (ha : a < hi) :
    reachesSetOrLt b S a steps a = true := by
  induction d generalizing lo with
  | zero =>
    simp only [pow_zero] at hhi
    have heq : lo = a := by omega
    subst heq
    simpa [allReachPow2, ha] using h
  | succ d ih =>
    have hlt : ¬ hi ≤ lo := by omega
    simp only [allReachPow2, hlt, ↓reduceIte, Bool.and_eq_true] at h
    by_cases hmid : a < lo + 2 ^ d
    · exact ih h.1 hlo hmid
    · exact ih h.2 (by omega) (by rw [pow_succ'] at hhi; omega)

private lemma exists_iterate_mem_of_allReachPow2 {b steps d : ℕ} {S : List ℕ}
    (hb : 2 ≤ b) (hd : b ^ 3 ≤ 1 + 2 ^ d)
    (h : allReachPow2 b steps S (b ^ 3) d 1 = true) :
    ∀ a, 0 < a → a < b ^ 3 → ∃ k : ℕ, (E₂ b)^[k] a ∈ S := by
  have h34 : b ^ 3 < b ^ 4 := Nat.pow_lt_pow_right (by omega) (by omega)
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    intro ha0 ha3
    have hreach := allReachPow2_mem h ha0 (lt_of_lt_of_le ha3 hd) ha3
    obtain ⟨k₁, hk₁⟩ := reachesSetOrLt_sound hb (lt_trans ha3 h34) hreach
    rcases hk₁ with hlt | hmem
    · obtain ⟨k₂, hk₂⟩ :=
        ih ((E₂ b)^[k₁] a) hlt (iterate_E₂_pos ha0 k₁) (lt_trans hlt ha3)
      exact ⟨k₂ + k₁, by rwa [Function.iterate_add_apply]⟩
    · exact ⟨k₁, hmem⟩

private lemma elatedCycles_eq_of_check {b steps d : ℕ} {S : List ℕ}
    (hb : 2 ≤ b) (hd : b ^ 3 ≤ 1 + 2 ^ d)
    (hvalid : isValidCycleSet b S = true)
    (hall : allReachPow2 b steps S (b ^ 3) d 1 = true) :
    elatedCycles b = {x : ℕ | x ∈ S} := by
  obtain ⟨hsub, hclosed⟩ := isValidCycleSet_sound hb hvalid
  ext x
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hx
    obtain ⟨k₁, hk₁⟩ := exists_mem_orbit_lt_cube hb hx
    rw [mem_elatedCycles_iff] at hx
    rcases hx with ⟨hx0, m, hm, hiter⟩
    have ha0 : 0 < (E₂ b)^[k₁] x := iterate_E₂_pos hx0 k₁
    obtain ⟨k₂, hk₂⟩ := exists_iterate_mem_of_allReachPow2 hb hd hall _ ha0 hk₁
    rw [← Function.iterate_add_apply] at hk₂
    set t := k₂ + k₁
    have htm : t ≤ t * m := Nat.le_mul_of_pos_right t hm
    have hback : (E₂ b)^[t * m - t] ((E₂ b)^[t] x) = x := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel htm]
      exact iterate_mul_eq_of_iterate_eq hiter t
    rw [← hback]
    exact iterate_mem_of_closed hclosed hk₂ _
  · exact hsub x

/-! ### Explicit cycle step equations and exact cycle sets for bases $2 \le b \le 10$ -/

/-- The unique cycle of $E_{2,2}$ is the fixed point `(1)`. -/
theorem elatedCycles_two : elatedCycles 2 = {1} := by
  have h := elatedCycles_eq_of_check (b := 2) (steps := 2) (d := 3) (S := [1])
    (by omega) (by norm_num) rfl rfl
  rw [h]; ext x; simp

/-- Every positive integer is $2$-elated. -/
theorem isElated_two {a : ℕ} (ha : 0 < a) : IsElated 2 a := by
  obtain ⟨k, hk⟩ := exists_iterate_E₂_mem_elatedCycles (b := 2) (by omega) ha
  rw [elatedCycles_two, Set.mem_singleton_iff] at hk
  exact (isElated_iff 2 a).mpr ⟨ha, k, hk⟩

/-- Fixed point $(12)_3 = 5$ of $E_{2,3}$. -/
theorem E₂_three_5 : E₂ 3 5 = 5 :=
  E₂_eq_of_fuel (by omega) (by norm_num) rfl

/-- Three-cycle $(20, 22, 121)_3 = (6, 8, 16)$ of $E_{2,3}$. -/
theorem E₂_three_cycle : E₂ 3 6 = 8 ∧ E₂ 3 8 = 16 ∧ E₂ 3 16 = 6 :=
  ⟨E₂_eq_of_fuel (by omega) (by norm_num) rfl,
   E₂_eq_of_fuel (by omega) (by norm_num) rfl,
   E₂_eq_of_fuel (by omega) (by norm_num) rfl⟩

/-- The cycles of $E_{2,3}$ are `(1)`, `(5)`, and `(6, 8, 16)`. -/
theorem elatedCycles_three : elatedCycles 3 = {1, 5, 6, 8, 16} := by
  have h := elatedCycles_eq_of_check (b := 3) (steps := 3) (d := 5) (S := [1, 5, 6, 8, 16])
    (by omega) (by norm_num) rfl rfl
  rw [h]; ext x; simp

/-- Fixed point $(20)_4 = 8$ of $E_{2,4}$. -/
theorem E₂_four_8 : E₂ 4 8 = 8 :=
  E₂_eq_of_fuel (by omega) (by norm_num) rfl

/-- The cycles of $E_{2,4}$ are `(1)` and `(8)`. -/
theorem elatedCycles_four : elatedCycles 4 = {1, 8} := by
  have h := elatedCycles_eq_of_check (b := 4) (steps := 8) (d := 6) (S := [1, 8])
    (by omega) (by norm_num) rfl rfl
  rw [h]; ext x; simp

/-- Two-cycle $(13, 20)_5 = (8, 10)$ of $E_{2,5}$. -/
theorem E₂_five_cycle : E₂ 5 8 = 10 ∧ E₂ 5 10 = 8 :=
  ⟨E₂_eq_of_fuel (by omega) (by norm_num) rfl,
   E₂_eq_of_fuel (by omega) (by norm_num) rfl⟩

/-- The cycles of $E_{2,5}$ are `(1)` and `(8, 10)`. -/
theorem elatedCycles_five : elatedCycles 5 = {1, 8, 10} := by
  have h := elatedCycles_eq_of_check (b := 5) (steps := 8) (d := 7) (S := [1, 8, 10])
    (by omega) (by norm_num) rfl rfl
  rw [h]; ext x; simp

/-- Three-cycle $(50, 325, 310)_6 = (30, 125, 114)$ of $E_{2,6}$. -/
theorem E₂_six_cycle3 : E₂ 6 30 = 125 ∧ E₂ 6 125 = 114 ∧ E₂ 6 114 = 30 :=
  ⟨E₂_eq_of_fuel (by omega) (by norm_num) rfl,
   E₂_eq_of_fuel (by omega) (by norm_num) rfl,
   E₂_eq_of_fuel (by omega) (by norm_num) rfl⟩

/-- Four-cycle $(53, 442, 400, 144)_6 = (33, 170, 144, 64)$ of $E_{2,6}$. -/
theorem E₂_six_cycle4 :
    E₂ 6 33 = 170 ∧ E₂ 6 170 = 144 ∧ E₂ 6 144 = 64 ∧ E₂ 6 64 = 33 :=
  ⟨E₂_eq_of_fuel (by omega) (by norm_num) rfl,
   E₂_eq_of_fuel (by omega) (by norm_num) rfl,
   E₂_eq_of_fuel (by omega) (by norm_num) rfl,
   E₂_eq_of_fuel (by omega) (by norm_num) rfl⟩

/-- The cycles of $E_{2,6}$ are `(1)`, `(30, 125, 114)`, and `(33, 170, 144, 64)`. -/
theorem elatedCycles_six : elatedCycles 6 = {1, 30, 125, 114, 33, 170, 144, 64} := by
  have h := elatedCycles_eq_of_check (b := 6) (steps := 12) (d := 8)
    (S := [1, 30, 125, 114, 33, 170, 144, 64]) (by omega) (by norm_num) rfl rfl
  rw [h]; ext x; simp

/-- Fixed point $(13)_7 = 10$ of $E_{2,7}$. -/
theorem E₂_seven_10 : E₂ 7 10 = 10 :=
  E₂_eq_of_fuel (by omega) (by norm_num) rfl

/-- Fixed point $(22)_7 = 16$ of $E_{2,7}$. -/
theorem E₂_seven_16 : E₂ 7 16 = 16 :=
  E₂_eq_of_fuel (by omega) (by norm_num) rfl

/-- Fixed point $(505)_7 = 250$ of $E_{2,7}$. -/
theorem E₂_seven_250 : E₂ 7 250 = 250 :=
  E₂_eq_of_fuel (by omega) (by norm_num) rfl

/-- Two-cycle $(2, 11)_7 = (2, 8)$ of $E_{2,7}$. -/
theorem E₂_seven_cycle2 : E₂ 7 2 = 8 ∧ E₂ 7 8 = 2 :=
  ⟨E₂_eq_of_fuel (by omega) (by norm_num) rfl,
   E₂_eq_of_fuel (by omega) (by norm_num) rfl⟩

/-- The cycles of $E_{2,7}$ are `(1)`, `(10)`, `(16)`, `(250)`, and `(2, 8)`. -/
theorem elatedCycles_seven : elatedCycles 7 = {1, 10, 16, 250, 2, 8} := by
  have h := elatedCycles_eq_of_check (b := 7) (steps := 10) (d := 9)
    (S := [1, 10, 16, 250, 2, 8]) (by omega) (by norm_num) rfl rfl
  rw [h]; ext x; simp

/-- Fixed point $(536)_8 = 350$ of $E_{2,8}$. -/
theorem E₂_eight_350 : E₂ 8 350 = 350 :=
  E₂_eq_of_fuel (by omega) (by norm_num) rfl

/-- Fixed point $(660)_8 = 432$ of $E_{2,8}$. -/
theorem E₂_eight_432 : E₂ 8 432 = 432 :=
  E₂_eq_of_fuel (by omega) (by norm_num) rfl

/-- Three-cycle $(36, 207, 152)_8 = (30, 135, 106)$ of $E_{2,8}$. -/
theorem E₂_eight_cycle3 : E₂ 8 30 = 135 ∧ E₂ 8 135 = 106 ∧ E₂ 8 106 = 30 :=
  ⟨E₂_eq_of_fuel (by omega) (by norm_num) rfl,
   E₂_eq_of_fuel (by omega) (by norm_num) rfl,
   E₂_eq_of_fuel (by omega) (by norm_num) rfl⟩

/-- Five-cycle $(5, 175, 113, 13, 12)_8 = (5, 125, 75, 11, 10)$ of $E_{2,8}$. -/
theorem E₂_eight_cycle5 :
    E₂ 8 5 = 125 ∧ E₂ 8 125 = 75 ∧ E₂ 8 75 = 11 ∧ E₂ 8 11 = 10 ∧ E₂ 8 10 = 5 :=
  ⟨E₂_eq_of_fuel (by omega) (by norm_num) rfl,
   E₂_eq_of_fuel (by omega) (by norm_num) rfl,
   E₂_eq_of_fuel (by omega) (by norm_num) rfl,
   E₂_eq_of_fuel (by omega) (by norm_num) rfl,
   E₂_eq_of_fuel (by omega) (by norm_num) rfl⟩

/-- The cycles of $E_{2,8}$ are `(1)`, `(350)`, `(432)`, `(30, 135, 106)`, and
`(5, 125, 75, 11, 10)`. -/
theorem elatedCycles_eight :
    elatedCycles 8 = {1, 350, 432, 30, 135, 106, 5, 125, 75, 11, 10} := by
  have h := elatedCycles_eq_of_check (b := 8) (steps := 12) (d := 9)
    (S := [1, 350, 432, 30, 135, 106, 5, 125, 75, 11, 10]) (by omega) (by norm_num) rfl rfl
  rw [h]; ext x; simp

/-- Fixed point $(30)_9 = 27$ of $E_{2,9}$. -/
theorem E₂_nine_27 : E₂ 9 27 = 27 :=
  E₂_eq_of_fuel (by omega) (by norm_num) rfl

/-- Fixed point $(646)_9 = 528$ of $E_{2,9}$. -/
theorem E₂_nine_528 : E₂ 9 528 = 528 :=
  E₂_eq_of_fuel (by omega) (by norm_num) rfl

/-- Fixed point $(762)_9 = 623$ of $E_{2,9}$. -/
theorem E₂_nine_623 : E₂ 9 623 = 623 :=
  E₂_eq_of_fuel (by omega) (by norm_num) rfl

/-- The cycles of $E_{2,9}$ are the fixed points `(1)`, `(27)`, `(528)`, and `(623)`. -/
theorem elatedCycles_nine : elatedCycles 9 = {1, 27, 528, 623} := by
  have h := elatedCycles_eq_of_check (b := 9) (steps := 23) (d := 10)
    (S := [1, 27, 528, 623]) (by omega) (by norm_num) rfl rfl
  rw [h]; ext x; simp

/-- Fixed point `298` of $E_{2,10}$. -/
theorem E₂_ten_298 : E₂ 10 298 = 298 :=
  E₂_eq_of_fuel (by omega) (by norm_num) rfl

/-- Three-cycle `(46, 208, 136)` of $E_{2,10}$. -/
theorem E₂_ten_cycle3 : E₂ 10 46 = 208 ∧ E₂ 10 208 = 136 ∧ E₂ 10 136 = 46 :=
  ⟨E₂_eq_of_fuel (by omega) (by norm_num) rfl,
   E₂_eq_of_fuel (by omega) (by norm_num) rfl,
   E₂_eq_of_fuel (by omega) (by norm_num) rfl⟩

/-- Four-cycle `(26, 80, 512, 150)` of $E_{2,10}$. -/
theorem E₂_ten_cycle4 :
    E₂ 10 26 = 80 ∧ E₂ 10 80 = 512 ∧ E₂ 10 512 = 150 ∧ E₂ 10 150 = 26 :=
  ⟨E₂_eq_of_fuel (by omega) (by norm_num) rfl,
   E₂_eq_of_fuel (by omega) (by norm_num) rfl,
   E₂_eq_of_fuel (by omega) (by norm_num) rfl,
   E₂_eq_of_fuel (by omega) (by norm_num) rfl⟩

/-- Seven-cycle `(33, 54, 205, 58, 445, 228, 144)` of $E_{2,10}$. -/
theorem E₂_ten_cycle7 :
    E₂ 10 33 = 54 ∧ E₂ 10 54 = 205 ∧ E₂ 10 205 = 58 ∧ E₂ 10 58 = 445 ∧
      E₂ 10 445 = 228 ∧ E₂ 10 228 = 144 ∧ E₂ 10 144 = 33 :=
  ⟨E₂_eq_of_fuel (by omega) (by norm_num) rfl,
   E₂_eq_of_fuel (by omega) (by norm_num) rfl,
   E₂_eq_of_fuel (by omega) (by norm_num) rfl,
   E₂_eq_of_fuel (by omega) (by norm_num) rfl,
   E₂_eq_of_fuel (by omega) (by norm_num) rfl,
   E₂_eq_of_fuel (by omega) (by norm_num) rfl,
   E₂_eq_of_fuel (by omega) (by norm_num) rfl⟩

/-- The cycles of $E_{2,10}$ are `(1)`, `(298)`, `(46, 208, 136)`, `(26, 80, 512, 150)`, and
`(33, 54, 205, 58, 445, 228, 144)`. -/
theorem elatedCycles_ten :
    elatedCycles 10 =
      {1, 298, 46, 208, 136, 26, 80, 512, 150, 33, 54, 205, 58, 445, 228, 144} := by
  have h := elatedCycles_eq_of_check (b := 10) (steps := 16) (d := 10)
    (S := [1, 298, 46, 208, 136, 26, 80, 512, 150, 33, 54, 205, 58, 445, 228, 144])
    (by omega) (by norm_num) rfl rfl
  rw [h]; ext x; simp

/-- Complete classification of the cycle sets of $E_{2,b}$ for all bases $2 \le b \le 10$. -/
theorem table1_cycles :
    elatedCycles 2 = {1} ∧
    elatedCycles 3 = {1, 5, 6, 8, 16} ∧
    elatedCycles 4 = {1, 8} ∧
    elatedCycles 5 = {1, 8, 10} ∧
    elatedCycles 6 = {1, 30, 125, 114, 33, 170, 144, 64} ∧
    elatedCycles 7 = {1, 10, 16, 250, 2, 8} ∧
    elatedCycles 8 = {1, 350, 432, 30, 135, 106, 5, 125, 75, 11, 10} ∧
    elatedCycles 9 = {1, 27, 528, 623} ∧
    elatedCycles 10 =
      {1, 298, 46, 208, 136, 26, 80, 512, 150, 33, 54, 205, 58, 445, 228, 144} :=
  ⟨elatedCycles_two, elatedCycles_three, elatedCycles_four, elatedCycles_five,
   elatedCycles_six, elatedCycles_seven, elatedCycles_eight, elatedCycles_nine,
   elatedCycles_ten⟩

end

end Papers.arxiv_2409_09863
