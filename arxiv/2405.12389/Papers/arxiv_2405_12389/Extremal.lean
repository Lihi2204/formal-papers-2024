module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayle Sigarreta, Hugo Cruz-Suarez, "Zagreb
   Connection indices on polyomino chains and random polyomino chains", arXiv:2405.12389 (v1),
   https://arxiv.org/abs/2405.12389. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_12389.StepRecurrence

/-!
# Extremal Bounds and Non-Monotonicity Remarks for Polyomino Chains

This module formalizes the global extremal bounds (Propositions 1 and 2, `\label{c1}` and
`\label{c2}`) and the separation/non-monotonicity remark from Section 2
(`L807–852`) of Sigarreta and Cruz-Suárez under standard Lean axioms; single-defect and
fixed-`(n, X_2)` extrema (`L864–943`) are formalized in `Papers.arxiv_2405_12389.SingleDefect`.

## Main declarations

* `Papers.arxiv_2405_12389.zc1Chain_linearLinks`,
  `Papers.arxiv_2405_12389.zc1Chain_zigzagLinks`,
  `Papers.arxiv_2405_12389.zc1Chain_linearLinks_le`,
  `Papers.arxiv_2405_12389.zc1Chain_le_zigzagLinks`,
  `Papers.arxiv_2405_12389.zc1Chain_eq_linearLinks_iff`,
  `Papers.arxiv_2405_12389.zc1Chain_eq_zigzagLinks_iff`: Proposition 1.
* `Papers.arxiv_2405_12389.zc2Chain_linearLinks`,
  `Papers.arxiv_2405_12389.zc2Chain_zigzagLinks`,
  `Papers.arxiv_2405_12389.zc2Chain_linearLinks_le`,
  `Papers.arxiv_2405_12389.zc2Chain_le_zigzagLinks`,
  `Papers.arxiv_2405_12389.zc2Chain_eq_linearLinks_iff`,
  `Papers.arxiv_2405_12389.zc2Chain_eq_zigzagLinks_iff`: Proposition 2.
* `Papers.arxiv_2405_12389.zc1Chain_lt_zc2Chain`,
  `Papers.arxiv_2405_12389.remark_re1_nonmono_zc1`,
  `Papers.arxiv_2405_12389.remark_re1_nonmono_zc2`,
  `Papers.arxiv_2405_12389.remark_re1_equal_zc1`,
  `Papers.arxiv_2405_12389.remark_re1_equal_zc2`: Remark `\label{re1}`.

## Source correspondence

* `template.tex` (`arXiv:2405.12389v1`):
  * Section 2, Proposition `\label{c1}` (`L810–827`): `zc1Chain_linearLinks`,
    `zc1Chain_zigzagLinks`, `zc1Chain_linearLinks_le`, `zc1Chain_le_zigzagLinks`,
    `zc1Chain_eq_linearLinks_iff`, `zc1Chain_eq_zigzagLinks_iff`.
  * Section 2, Proposition `\label{c2}` (`L830–838`): `zc2Chain_linearLinks`,
    `zc2Chain_zigzagLinks`, `zc2Chain_linearLinks_le`, `zc2Chain_le_zigzagLinks`,
    `zc2Chain_eq_linearLinks_iff`, `zc2Chain_eq_zigzagLinks_iff`.
  * Section 2, Remark `\label{re1}` (`L840–852`): `zc1Chain_lt_zc2Chain`,
    `remark_re1_nonmono_zc1`, `remark_re1_nonmono_zc2`, `remark_re1_equal_zc1`,
    `remark_re1_equal_zc2`.

## Formalization Notes

None (single-defect errata for Propositions `\label{p1d}` and `\label{p2d}` are documented in
`Papers.arxiv_2405_12389.SingleDefect`).
-/

public section

namespace Papers.arxiv_2405_12389

/-! ### Helper Decomposition Lemmas for `List.replicate` -/

private lemma replicate_append_singleton {α : Type*} (k : ℕ) (x : α) :
    List.replicate (k + 1) x = List.replicate k x ++ [x] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append]
    exact congrArg (x :: ·) ih

private lemma replicate_add_split {α : Type*} (a b : ℕ) (x : α) :
    List.replicate (a + b) x = List.replicate a x ++ List.replicate b x := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_add, List.replicate_succ, ih, List.replicate_succ, List.cons_append]

private lemma linearLinks_succ {n : ℕ} (hn : 2 ≤ n) :
    linearLinks (n + 1) = linearLinks n ++ [.one] := by
  rw [linearLinks_def, linearLinks_def]
  rw [show n + 1 - 2 = (n - 2) + 1 by omega, replicate_append_singleton]

private lemma zigzagLinks_succ {n : ℕ} (hn : 2 ≤ n) :
    zigzagLinks (n + 1) = zigzagLinks n ++ [.two] := by
  rw [zigzagLinks_def, zigzagLinks_def]
  rw [show n + 1 - 2 = (n - 2) + 1 by omega, replicate_append_singleton]

/-! ### Proposition 1 (`\label{c1}`, `L810–827`): Global Extrema for $ZC_1$ -/

/-- Closed form $ZC_1(Li_n) = 32n - 44$ for $n \ge 3$ (Proposition `\label{c1}`). -/
theorem zc1Chain_linearLinks {n : ℕ} (hn : 3 ≤ n) :
    zc1Chain (linearLinks n) = 32 * n - 44 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction k with
  | zero =>
    rw [linearLinks_def, show List.replicate (3 + 0 - 2) LinkType.one = [.one] from rfl,
      zc1Chain_three_1]
  | succ k ih =>
    cases k with
    | zero =>
      rw [linearLinks_def,
        show List.replicate (3 + (0 + 1) - 2) LinkType.one = [.one, .one] from rfl,
        zc1Chain_four_11]
    | succ k =>
      have hlin : linearLinks (3 + (k + 1 + 1)) =
          List.replicate k .one ++ [.one, .one, .one] := by
        rw [linearLinks_def]
        rw [show 3 + (k + 1 + 1) - 2 = k + 3 by omega, replicate_append_singleton,
          replicate_append_singleton, replicate_append_singleton, List.append_assoc,
          List.append_assoc]
        rfl
      have hprev : linearLinks (3 + (k + 1)) = List.replicate k .one ++ [.one, .one] := by
        rw [linearLinks_def]
        rw [show 3 + (k + 1) - 2 = k + 2 by omega, replicate_append_singleton,
          replicate_append_singleton, List.append_assoc]
        rfl
      rw [hlin, zc1Chain_append, ← hprev, ih (by omega), g1_111]
      omega

/-- Closed form $ZC_1(Z_n) = 50n - 92$ for $n \ge 4$ (Proposition `\label{c1}`). -/
theorem zc1Chain_zigzagLinks {n : ℕ} (hn : 4 ≤ n) :
    zc1Chain (zigzagLinks n) = 50 * n - 92 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction k with
  | zero =>
    rw [zigzagLinks_def,
      show List.replicate (4 + 0 - 2) LinkType.two = [.two, .two] from rfl, zc1Chain_four_22]
  | succ k ih =>
    cases k with
    | zero =>
      rw [zigzagLinks_def,
        show List.replicate (4 + (0 + 1) - 2) LinkType.two = [.two, .two, .two] from rfl,
        zc1Chain_five_222]
    | succ k =>
      have hzig : zigzagLinks (4 + (k + 1 + 1)) =
          List.replicate (k + 1) .two ++ [.two, .two, .two] := by
        rw [zigzagLinks_def]
        rw [show 4 + (k + 1 + 1) - 2 = (k + 1) + 3 by omega, replicate_append_singleton,
          replicate_append_singleton, replicate_append_singleton, List.append_assoc,
          List.append_assoc]
        rfl
      have hprev : zigzagLinks (4 + (k + 1)) =
          List.replicate (k + 1) .two ++ [.two, .two] := by
        rw [zigzagLinks_def]
        rw [show 4 + (k + 1) - 2 = (k + 1) + 2 by omega, replicate_append_singleton,
          replicate_append_singleton, List.append_assoc]
        rfl
      rw [hzig, zc1Chain_append, ← hprev, ih (by omega), g1_222]
      omega

private lemma exists_append_three {α : Type*} :
    ∀ (l : List α), 3 ≤ l.length → ∃ pre x y z, l = pre ++ [x, y, z]
  | [x, y, z], _ => ⟨[], x, y, z, rfl⟩
  | a :: b :: c :: d :: rest, _ => by
      obtain ⟨pre, x, y, z, h⟩ := exists_append_three (b :: c :: d :: rest) (by simp)
      exact ⟨a :: pre, x, y, z, by rw [h]; rfl⟩

private lemma exists_append_four {α : Type*} :
    ∀ (l : List α), 4 ≤ l.length → ∃ pre w x y z, l = pre ++ [w, x, y, z]
  | [w, x, y, z], _ => ⟨[], w, x, y, z, rfl⟩
  | a :: b :: c :: d :: e :: rest, _ => by
      obtain ⟨pre, w, x, y, z, h⟩ := exists_append_four (b :: c :: d :: e :: rest) (by simp)
      exact ⟨a :: pre, w, x, y, z, by rw [h]; rfl⟩

private theorem zc1Chain_extremal_aux :
    ∀ (m : ℕ) (links : List LinkType), links.length = m → 1 ≤ m →
      (zc1Chain (linearLinks (m + 2)) ≤ zc1Chain links ∧
        (zc1Chain links = zc1Chain (linearLinks (m + 2)) ↔ links = linearLinks (m + 2))) ∧
      (zc1Chain links ≤ zc1Chain (zigzagLinks (m + 2)) ∧
        (zc1Chain links = zc1Chain (zigzagLinks (m + 2)) ↔ links = zigzagLinks (m + 2))) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro links hlen hm
    rcases links with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
    · simp at hlen; omega
    · simp only [List.length_singleton] at hlen; subst hlen
      cases a <;>
        simp [linearLinks_def, zigzagLinks_def, zc1Chain_three_1, zc1Chain_three_2]
    · simp only [List.length_cons, List.length_nil] at hlen; subst hlen
      cases a <;> cases b <;>
        simp [linearLinks_def, zigzagLinks_def, zc1Chain_four_11, zc1Chain_four_12,
          zc1Chain_four_21, zc1Chain_four_22]
    · obtain ⟨pre, x, y, z, hsplit⟩ := exists_append_three (a :: b :: c :: rest) (by simp)
      have hm3 : 3 ≤ m := by rw [← hlen]; simp
      rw [hsplit] at hlen ⊢
      have hpre_len : (pre ++ [x, y]).length = m - 1 := by
        simp only [List.length_append, List.length_cons, List.length_nil] at hlen ⊢
        omega
      have hm1 : 1 ≤ m - 1 := by omega
      obtain ⟨⟨hmin_prev, hmin_iff⟩, ⟨hmax_prev, hmax_iff⟩⟩ :=
        ih (m - 1) (by omega) (pre ++ [x, y]) hpre_len hm1
      have hstep := zc1Chain_append pre x y z
      have hlin_step : linearLinks (m + 2) = linearLinks ((m - 1) + 2) ++ [.one] := by
        rw [show m + 2 = ((m - 1) + 2) + 1 by omega]
        exact linearLinks_succ (by omega)
      have hzig_step : zigzagLinks (m + 2) = zigzagLinks ((m - 1) + 2) ++ [.two] := by
        rw [show m + 2 = ((m - 1) + 2) + 1 by omega]
        exact zigzagLinks_succ (by omega)
      have hlin_val : zc1Chain (linearLinks (m + 2)) =
          zc1Chain (linearLinks ((m - 1) + 2)) + 32 := by
        rw [zc1Chain_linearLinks (by omega), zc1Chain_linearLinks (by omega)]
        omega
      have hzig_val : zc1Chain (zigzagLinks (m + 2)) =
          zc1Chain (zigzagLinks ((m - 1) + 2)) + 50 := by
        rw [zc1Chain_zigzagLinks (by omega), zc1Chain_zigzagLinks (by omega)]
        omega
      obtain ⟨hg_lo, hg_hi⟩ := g1_bounds x y z
      have hcat_eq : pre ++ [x, y, z] = (pre ++ [x, y]) ++ [z] := by simp
      refine ⟨⟨by omega, ?_⟩, ⟨by omega, ?_⟩⟩
      · constructor
        · intro heq
          have hp : zc1Chain (pre ++ [x, y]) = zc1Chain (linearLinks ((m - 1) + 2)) := by omega
          have hg : g1 x y z = 32 := by omega
          rw [hcat_eq, hlin_step, hmin_iff.mp hp, ((g1_eq_32_iff x y z).mp hg).2.2]
        · intro heq'
          rw [heq']
      · constructor
        · intro heq
          have hp : zc1Chain (pre ++ [x, y]) = zc1Chain (zigzagLinks ((m - 1) + 2)) := by omega
          have hg : g1 x y z = 50 := by omega
          rw [hcat_eq, hzig_step, hmax_iff.mp hp, ((g1_eq_50_iff x y z).mp hg).2.2]
        · intro heq'
          rw [heq']

/-- Lower extremal bound $ZC_1(Li_n) \le ZC_1(PC_n)$ for $n \ge 3$ (Proposition `\label{c1}`). -/
theorem zc1Chain_linearLinks_le (links : List LinkType) (h : 1 ≤ links.length) :
    zc1Chain (linearLinks (links.length + 2)) ≤ zc1Chain links :=
  (zc1Chain_extremal_aux links.length links rfl h).1.1

/-- Upper extremal bound $ZC_1(PC_n) \le ZC_1(Z_n)$ for $n \ge 3$ (Proposition `\label{c1}`). -/
theorem zc1Chain_le_zigzagLinks (links : List LinkType) (h : 1 ≤ links.length) :
    zc1Chain links ≤ zc1Chain (zigzagLinks (links.length + 2)) :=
  (zc1Chain_extremal_aux links.length links rfl h).2.1

/-- Equality characterization $ZC_1(PC_n) = ZC_1(Li_n) \iff PC_n = Li_n$ (Proposition
`\label{c1}`). -/
theorem zc1Chain_eq_linearLinks_iff (links : List LinkType) (h : 1 ≤ links.length) :
    zc1Chain links = zc1Chain (linearLinks (links.length + 2)) ↔
      links = linearLinks (links.length + 2) :=
  (zc1Chain_extremal_aux links.length links rfl h).1.2

/-- Equality characterization $ZC_1(PC_n) = ZC_1(Z_n) \iff PC_n = Z_n$ (Proposition
`\label{c1}`). -/
theorem zc1Chain_eq_zigzagLinks_iff (links : List LinkType) (h : 1 ≤ links.length) :
    zc1Chain links = zc1Chain (zigzagLinks (links.length + 2)) ↔
      links = zigzagLinks (links.length + 2) :=
  (zc1Chain_extremal_aux links.length links rfl h).2.2

/-! ### Proposition 2 (`\label{c2}`, `L830–838`): Global Extrema for $ZC_2$ -/

/-- Closed form $ZC_2(Li_n) = 48n - 78$ for $n \ge 4$ (Proposition `\label{c2}`). -/
theorem zc2Chain_linearLinks {n : ℕ} (hn : 4 ≤ n) :
    zc2Chain (linearLinks n) = 48 * n - 78 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction k with
  | zero =>
    rw [linearLinks_def,
      show List.replicate (4 + 0 - 2) LinkType.one = [.one, .one] from rfl, zc2Chain_four_11]
  | succ k ih =>
    cases k with
    | zero =>
      rw [linearLinks_def,
        show List.replicate (4 + (0 + 1) - 2) LinkType.one = [.one, .one, .one] from rfl,
        zc2Chain_five_111]
    | succ k =>
      cases k with
      | zero =>
        rw [linearLinks_def,
          show List.replicate (4 + (0 + 1 + 1) - 2) LinkType.one =
            [.one, .one, .one, .one] from rfl, zc2Chain_six_1111]
      | succ k =>
        have hlin : linearLinks (4 + (k + 1 + 1 + 1)) =
            List.replicate (k + 1) .one ++ [.one, .one, .one, .one] := by
          rw [linearLinks_def]
          rw [show 4 + (k + 1 + 1 + 1) - 2 = (k + 1) + 4 by omega,
            replicate_append_singleton, replicate_append_singleton, replicate_append_singleton,
            replicate_append_singleton, List.append_assoc, List.append_assoc, List.append_assoc]
          rfl
        have hprev : linearLinks (4 + (k + 1 + 1)) =
            List.replicate (k + 1) .one ++ [.one, .one, .one] := by
          rw [linearLinks_def]
          rw [show 4 + (k + 1 + 1) - 2 = (k + 1) + 3 by omega, replicate_append_singleton,
            replicate_append_singleton, replicate_append_singleton, List.append_assoc,
            List.append_assoc]
          rfl
        rw [hlin, zc2Chain_append, ← hprev, ih (by omega),
          (g2_eq_48_iff .one .one .one .one).mpr ⟨rfl, rfl, rfl, rfl⟩]
        omega

/-- Closed form $ZC_2(Z_n) = 75n - 159$ for $n \ge 5$ (Proposition `\label{c2}`). -/
theorem zc2Chain_zigzagLinks {n : ℕ} (hn : 5 ≤ n) :
    zc2Chain (zigzagLinks n) = 75 * n - 159 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction k with
  | zero =>
    rw [zigzagLinks_def,
      show List.replicate (5 + 0 - 2) LinkType.two = [.two, .two, .two] from rfl,
      zc2Chain_five_222]
  | succ k ih =>
    cases k with
    | zero =>
      rw [zigzagLinks_def,
        show List.replicate (5 + (0 + 1) - 2) LinkType.two = [.two, .two, .two, .two] from rfl,
        zc2Chain_six_2222]
    | succ k =>
      have hzig : zigzagLinks (5 + (k + 1 + 1)) =
          List.replicate (k + 1) .two ++ [.two, .two, .two, .two] := by
        rw [zigzagLinks_def]
        rw [show 5 + (k + 1 + 1) - 2 = (k + 1) + 4 by omega, replicate_append_singleton,
          replicate_append_singleton, replicate_append_singleton, replicate_append_singleton,
          List.append_assoc, List.append_assoc, List.append_assoc]
        rfl
      have hprev : zigzagLinks (5 + (k + 1)) =
          List.replicate (k + 1) .two ++ [.two, .two, .two] := by
        rw [zigzagLinks_def]
        rw [show 5 + (k + 1) - 2 = (k + 1) + 3 by omega, replicate_append_singleton,
          replicate_append_singleton, replicate_append_singleton, List.append_assoc,
          List.append_assoc]
        rfl
      rw [hzig, zc2Chain_append, ← hprev, ih (by omega),
        (g2_eq_75_iff .two .two .two .two).mpr ⟨rfl, rfl, rfl, rfl⟩]
      omega

private theorem zc2Chain_extremal_aux :
    ∀ (m : ℕ) (links : List LinkType), links.length = m → 1 ≤ m →
      (zc2Chain (linearLinks (m + 2)) ≤ zc2Chain links ∧
        (zc2Chain links = zc2Chain (linearLinks (m + 2)) ↔ links = linearLinks (m + 2))) ∧
      (zc2Chain links ≤ zc2Chain (zigzagLinks (m + 2)) ∧
        (zc2Chain links = zc2Chain (zigzagLinks (m + 2)) ↔ links = zigzagLinks (m + 2))) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro links hlen hm
    rcases links with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩
    · simp at hlen; omega
    · simp only [List.length_singleton] at hlen; subst hlen
      cases a <;>
        simp [linearLinks_def, zigzagLinks_def, zc2Chain_three_1, zc2Chain_three_2]
    · simp only [List.length_cons, List.length_nil] at hlen; subst hlen
      cases a <;> cases b <;>
        simp [linearLinks_def, zigzagLinks_def, zc2Chain_four_11, zc2Chain_four_12,
          zc2Chain_four_21, zc2Chain_four_22]
    · simp only [List.length_cons, List.length_nil] at hlen; subst hlen
      cases a <;> cases b <;> cases c <;>
        simp [linearLinks_def, zigzagLinks_def, zc2Chain_five_111, zc2Chain_five_112,
          zc2Chain_five_121, zc2Chain_five_122, zc2Chain_five_211, zc2Chain_five_212,
          zc2Chain_five_221, zc2Chain_five_222]
    · obtain ⟨pre, w, x, y, z, hsplit⟩ :=
        exists_append_four (a :: b :: c :: d :: rest) (by simp)
      have hm4 : 4 ≤ m := by rw [← hlen]; simp
      rw [hsplit] at hlen ⊢
      have hpre_len : (pre ++ [w, x, y]).length = m - 1 := by
        simp only [List.length_append, List.length_cons, List.length_nil] at hlen ⊢
        omega
      have hm1 : 1 ≤ m - 1 := by omega
      obtain ⟨⟨hmin_prev, hmin_iff⟩, ⟨hmax_prev, hmax_iff⟩⟩ :=
        ih (m - 1) (by omega) (pre ++ [w, x, y]) hpre_len hm1
      have hstep := zc2Chain_append pre w x y z
      have hlin_step : linearLinks (m + 2) = linearLinks ((m - 1) + 2) ++ [.one] := by
        rw [show m + 2 = ((m - 1) + 2) + 1 by omega]
        exact linearLinks_succ (by omega)
      have hzig_step : zigzagLinks (m + 2) = zigzagLinks ((m - 1) + 2) ++ [.two] := by
        rw [show m + 2 = ((m - 1) + 2) + 1 by omega]
        exact zigzagLinks_succ (by omega)
      have hlin_val : zc2Chain (linearLinks (m + 2)) =
          zc2Chain (linearLinks ((m - 1) + 2)) + 48 := by
        rw [zc2Chain_linearLinks (by omega), zc2Chain_linearLinks (by omega)]
        omega
      have hzig_val : zc2Chain (zigzagLinks (m + 2)) =
          zc2Chain (zigzagLinks ((m - 1) + 2)) + 75 := by
        rw [zc2Chain_zigzagLinks (by omega), zc2Chain_zigzagLinks (by omega)]
        omega
      obtain ⟨hg_lo, hg_hi⟩ := g2_bounds w x y z
      have hcat_eq : pre ++ [w, x, y, z] = (pre ++ [w, x, y]) ++ [z] := by simp
      refine ⟨⟨by omega, ?_⟩, ⟨by omega, ?_⟩⟩
      · constructor
        · intro heq
          have hp : zc2Chain (pre ++ [w, x, y]) = zc2Chain (linearLinks ((m - 1) + 2)) := by omega
          have hg : g2 w x y z = 48 := by omega
          rw [hcat_eq, hlin_step, hmin_iff.mp hp, ((g2_eq_48_iff w x y z).mp hg).2.2.2]
        · intro heq'
          rw [heq']
      · constructor
        · intro heq
          have hp : zc2Chain (pre ++ [w, x, y]) = zc2Chain (zigzagLinks ((m - 1) + 2)) := by omega
          have hg : g2 w x y z = 75 := by omega
          rw [hcat_eq, hzig_step, hmax_iff.mp hp, ((g2_eq_75_iff w x y z).mp hg).2.2.2]
        · intro heq'
          rw [heq']

/-- Lower extremal bound $ZC_2(Li_n) \le ZC_2(PC_n)$ for $n \ge 3$ (Proposition `\label{c2}`). -/
theorem zc2Chain_linearLinks_le (links : List LinkType) (h : 1 ≤ links.length) :
    zc2Chain (linearLinks (links.length + 2)) ≤ zc2Chain links :=
  (zc2Chain_extremal_aux links.length links rfl h).1.1

/-- Upper extremal bound $ZC_2(PC_n) \le ZC_2(Z_n)$ for $n \ge 3$ (Proposition `\label{c2}`). -/
theorem zc2Chain_le_zigzagLinks (links : List LinkType) (h : 1 ≤ links.length) :
    zc2Chain links ≤ zc2Chain (zigzagLinks (links.length + 2)) :=
  (zc2Chain_extremal_aux links.length links rfl h).2.1

/-- Equality characterization $ZC_2(PC_n) = ZC_2(Li_n) \iff PC_n = Li_n$ (Proposition
`\label{c2}`). -/
theorem zc2Chain_eq_linearLinks_iff (links : List LinkType) (h : 1 ≤ links.length) :
    zc2Chain links = zc2Chain (linearLinks (links.length + 2)) ↔
      links = linearLinks (links.length + 2) :=
  (zc2Chain_extremal_aux links.length links rfl h).1.2

/-- Equality characterization $ZC_2(PC_n) = ZC_2(Z_n) \iff PC_n = Z_n$ (Proposition
`\label{c2}`). -/
theorem zc2Chain_eq_zigzagLinks_iff (links : List LinkType) (h : 1 ≤ links.length) :
    zc2Chain links = zc2Chain (zigzagLinks (links.length + 2)) ↔
      links = zigzagLinks (links.length + 2) :=
  (zc2Chain_extremal_aux links.length links rfl h).2.2

/-! ### Remark (`\label{re1}`, `L840–852`): Separation and Non-Monotonicity in $X_2$ -/

/-- Strict ordering $ZC_1(PC_n) < ZC_2(PC_n)$ for all $n \ge 2$ (Remark `\label{re1}` (a)). -/
theorem zc1Chain_lt_zc2Chain (links : List LinkType) :
    zc1Chain links < zc2Chain links := by
  obtain ⟨m, hm⟩ : ∃ m, links.length = m := ⟨links.length, rfl⟩
  induction m using Nat.strong_induction_on generalizing links with
  | ind m ih =>
    rcases links with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩
    · simp [zc1Chain_two, zc2Chain_two]
    · cases a <;> simp [zc1Chain_three_1, zc2Chain_three_1, zc1Chain_three_2, zc2Chain_three_2]
    · cases a <;> cases b <;>
        simp [zc1Chain_four_11, zc2Chain_four_11, zc1Chain_four_12, zc2Chain_four_12,
          zc1Chain_four_21, zc2Chain_four_21, zc1Chain_four_22, zc2Chain_four_22]
    · cases a <;> cases b <;> cases c <;>
        simp [zc1Chain_five_111, zc2Chain_five_111, zc1Chain_five_112, zc2Chain_five_112,
          zc1Chain_five_121, zc2Chain_five_121, zc1Chain_five_122, zc2Chain_five_122,
          zc1Chain_five_211, zc2Chain_five_211, zc1Chain_five_212, zc2Chain_five_212,
          zc1Chain_five_221, zc2Chain_five_221, zc1Chain_five_222, zc2Chain_five_222]
    · obtain ⟨pre, w, x, y, z, hsplit⟩ :=
        exists_append_four (a :: b :: c :: d :: rest) (by simp)
      rw [hsplit] at hm ⊢
      have h1 : pre ++ [w, x, y, z] = (pre ++ [w]) ++ [x, y, z] := by simp
      have h2 : (pre ++ [w]) ++ [x, y] = pre ++ [w, x, y] := by simp
      rw [h1, zc1Chain_append, h2, ← h1, zc2Chain_append]
      have hprev := ih (m - 1) (by
        simp only [List.length_append, List.length_cons, List.length_nil] at hm; omega)
        (pre ++ [w, x, y]) (by
        simp only [List.length_append, List.length_cons, List.length_nil] at hm ⊢; omega)
      have hg := g1_lt_g2 w x y z
      omega

/-- Explicit non-monotonicity of $ZC_1$ in $X_2$ at $n = 13$ (`5 > 4` links of type 2, Remark
`\label{re1}` (b)). -/
theorem remark_re1_nonmono_zc1 :
    zc1Chain [.two, .two, .two, .one, .one, .one, .one, .one, .one, .two, .two] <
      zc1Chain [.one, .one, .two, .one, .two, .one, .two, .one, .two, .one, .one] := by
  have h1 : zc1Chain [.two, .two, .two, .one, .one, .one, .one, .one, .one, .two, .two] = 450 := by
    rw [show ([.two, .two, .two, .one, .one, .one, .one, .one, .one, .two, .two] : List LinkType) =
        [.two, .two, .two, .one, .one, .one, .one, .one] ++ [.one, .two, .two] from rfl,
      zc1Chain_append]
    rw [show ([.two, .two, .two, .one, .one, .one, .one, .one] : List LinkType) ++ [.one, .two] =
        [.two, .two, .two, .one, .one, .one, .one] ++ [.one, .one, .two] from rfl,
      zc1Chain_append]
    rw [show ([.two, .two, .two, .one, .one, .one, .one] : List LinkType) ++ [.one, .one] =
        [.two, .two, .two, .one, .one, .one] ++ [.one, .one, .one] from rfl,
      zc1Chain_append]
    rw [show ([.two, .two, .two, .one, .one, .one] : List LinkType) ++ [.one, .one] =
        [.two, .two, .two, .one, .one] ++ [.one, .one, .one] from rfl,
      zc1Chain_append]
    rw [show ([.two, .two, .two, .one, .one] : List LinkType) ++ [.one, .one] =
        [.two, .two, .two, .one] ++ [.one, .one, .one] from rfl,
      zc1Chain_append]
    rw [show ([.two, .two, .two, .one] : List LinkType) ++ [.one, .one] =
        [.two, .two, .two] ++ [.one, .one, .one] from rfl,
      zc1Chain_append]
    rw [show ([.two, .two, .two] : List LinkType) ++ [.one, .one] =
        [.two, .two] ++ [.two, .one, .one] from rfl,
      zc1Chain_append]
    rw [show ([.two, .two] : List LinkType) ++ [.two, .one] =
        [.two] ++ [.two, .two, .one] from rfl,
      zc1Chain_append]
    rw [show ([.two] : List LinkType) ++ [.two, .two] = [.two, .two, .two] from rfl,
      zc1Chain_five_222]
    simp only [g1_def]; decide
  have h2 : zc1Chain [.one, .one, .two, .one, .two, .one, .two, .one, .two, .one, .one] = 452 := by
    rw [show ([.one, .one, .two, .one, .two, .one, .two, .one, .two, .one, .one] : List LinkType) =
        [.one, .one, .two, .one, .two, .one, .two, .one] ++ [.two, .one, .one] from rfl,
      zc1Chain_append]
    rw [show ([.one, .one, .two, .one, .two, .one, .two, .one] : List LinkType) ++ [.two, .one] =
        [.one, .one, .two, .one, .two, .one, .two] ++ [.one, .two, .one] from rfl,
      zc1Chain_append]
    rw [show ([.one, .one, .two, .one, .two, .one, .two] : List LinkType) ++ [.one, .two] =
        [.one, .one, .two, .one, .two, .one] ++ [.two, .one, .two] from rfl,
      zc1Chain_append]
    rw [show ([.one, .one, .two, .one, .two, .one] : List LinkType) ++ [.two, .one] =
        [.one, .one, .two, .one, .two] ++ [.one, .two, .one] from rfl,
      zc1Chain_append]
    rw [show ([.one, .one, .two, .one, .two] : List LinkType) ++ [.one, .two] =
        [.one, .one, .two, .one] ++ [.two, .one, .two] from rfl,
      zc1Chain_append]
    rw [show ([.one, .one, .two, .one] : List LinkType) ++ [.two, .one] =
        [.one, .one, .two] ++ [.one, .two, .one] from rfl,
      zc1Chain_append]
    rw [show ([.one, .one, .two] : List LinkType) ++ [.one, .two] =
        [.one, .one] ++ [.two, .one, .two] from rfl,
      zc1Chain_append]
    rw [show ([.one, .one] : List LinkType) ++ [.two, .one] =
        [.one] ++ [.one, .two, .one] from rfl,
      zc1Chain_append]
    rw [show ([.one] : List LinkType) ++ [.one, .two] = [.one, .one, .two] from rfl,
      zc1Chain_five_112]
    simp only [g1_def]; decide
  omega

/-- Explicit non-monotonicity of $ZC_2$ in $X_2$ at $n = 13$ (`5 > 4` links of type 2, Remark
`\label{re1}` (b)). -/
theorem remark_re1_nonmono_zc2 :
    zc2Chain [.two, .two, .two, .one, .one, .one, .one, .one, .one, .two, .two] <
      zc2Chain [.one, .one, .two, .one, .two, .one, .two, .one, .two, .one, .one] := by
  have h1 : zc2Chain [.two, .two, .two, .one, .one, .one, .one, .one, .one, .two, .two] = 660 := by
    rw [show ([.two, .two, .two, .one, .one, .one, .one, .one, .one, .two, .two] : List LinkType) =
        [.two, .two, .two, .one, .one, .one, .one] ++ [.one, .one, .two, .two] from rfl,
      zc2Chain_append]
    rw [show ([.two, .two, .two, .one, .one, .one, .one] : List LinkType) ++ [.one, .one, .two] =
        [.two, .two, .two, .one, .one, .one] ++ [.one, .one, .one, .two] from rfl,
      zc2Chain_append]
    rw [show ([.two, .two, .two, .one, .one, .one] : List LinkType) ++ [.one, .one, .one] =
        [.two, .two, .two, .one, .one] ++ [.one, .one, .one, .one] from rfl,
      zc2Chain_append]
    rw [show ([.two, .two, .two, .one, .one] : List LinkType) ++ [.one, .one, .one] =
        [.two, .two, .two, .one] ++ [.one, .one, .one, .one] from rfl,
      zc2Chain_append]
    rw [show ([.two, .two, .two, .one] : List LinkType) ++ [.one, .one, .one] =
        [.two, .two, .two] ++ [.one, .one, .one, .one] from rfl,
      zc2Chain_append]
    rw [show ([.two, .two, .two] : List LinkType) ++ [.one, .one, .one] =
        [.two, .two] ++ [.two, .one, .one, .one] from rfl,
      zc2Chain_append]
    rw [show ([.two, .two] : List LinkType) ++ [.two, .one, .one] =
        [.two] ++ [.two, .two, .one, .one] from rfl,
      zc2Chain_append]
    rw [show ([.two] : List LinkType) ++ [.two, .two, .one] = [.two, .two, .two, .one] from rfl,
      zc2Chain_six_2221]
    simp only [g2_def]; decide
  have h2 : zc2Chain [.one, .one, .two, .one, .two, .one, .two, .one, .two, .one, .one] = 680 := by
    rw [show ([.one, .one, .two, .one, .two, .one, .two, .one, .two, .one, .one] : List LinkType) =
        [.one, .one, .two, .one, .two, .one, .two] ++ [.one, .two, .one, .one] from rfl,
      zc2Chain_append]
    rw [show ([.one, .one, .two, .one, .two, .one, .two] : List LinkType) ++ [.one, .two, .one] =
        [.one, .one, .two, .one, .two, .one] ++ [.two, .one, .two, .one] from rfl,
      zc2Chain_append]
    rw [show ([.one, .one, .two, .one, .two, .one] : List LinkType) ++ [.two, .one, .two] =
        [.one, .one, .two, .one, .two] ++ [.one, .two, .one, .two] from rfl,
      zc2Chain_append]
    rw [show ([.one, .one, .two, .one, .two] : List LinkType) ++ [.one, .two, .one] =
        [.one, .one, .two, .one] ++ [.two, .one, .two, .one] from rfl,
      zc2Chain_append]
    rw [show ([.one, .one, .two, .one] : List LinkType) ++ [.two, .one, .two] =
        [.one, .one, .two] ++ [.one, .two, .one, .two] from rfl,
      zc2Chain_append]
    rw [show ([.one, .one, .two] : List LinkType) ++ [.one, .two, .one] =
        [.one, .one] ++ [.two, .one, .two, .one] from rfl,
      zc2Chain_append]
    rw [show ([.one, .one] : List LinkType) ++ [.two, .one, .two] =
        [.one] ++ [.one, .two, .one, .two] from rfl,
      zc2Chain_append]
    rw [show ([.one] : List LinkType) ++ [.one, .two, .one] = [.one, .one, .two, .one] from rfl,
      zc2Chain_six_1121]
    simp only [g2_def]; decide
  omega

/-- Equal $ZC_1$ for distinct $X_2$ (`4` vs `5`) at $n = 12$ (Remark `\label{re1}` (b)). -/
theorem remark_re1_equal_zc1 :
    zc1Chain [.one, .two, .one, .two, .one, .two, .one, .two, .one, .one] =
      zc1Chain [.two, .two, .one, .one, .one, .one, .one, .two, .two, .two] := by
  have h1 : zc1Chain [.one, .two, .one, .two, .one, .two, .one, .two, .one, .one] = 418 := by
    rw [show ([.one, .two, .one, .two, .one, .two, .one, .two, .one, .one] : List LinkType) =
        [.one, .two, .one, .two, .one, .two, .one] ++ [.two, .one, .one] from rfl,
      zc1Chain_append]
    rw [show ([.one, .two, .one, .two, .one, .two, .one] : List LinkType) ++ [.two, .one] =
        [.one, .two, .one, .two, .one, .two] ++ [.one, .two, .one] from rfl,
      zc1Chain_append]
    rw [show ([.one, .two, .one, .two, .one, .two] : List LinkType) ++ [.one, .two] =
        [.one, .two, .one, .two, .one] ++ [.two, .one, .two] from rfl,
      zc1Chain_append]
    rw [show ([.one, .two, .one, .two, .one] : List LinkType) ++ [.two, .one] =
        [.one, .two, .one, .two] ++ [.one, .two, .one] from rfl,
      zc1Chain_append]
    rw [show ([.one, .two, .one, .two] : List LinkType) ++ [.one, .two] =
        [.one, .two, .one] ++ [.two, .one, .two] from rfl,
      zc1Chain_append]
    rw [show ([.one, .two, .one] : List LinkType) ++ [.two, .one] =
        [.one, .two] ++ [.one, .two, .one] from rfl,
      zc1Chain_append]
    rw [show ([.one, .two] : List LinkType) ++ [.one, .two] =
        [.one] ++ [.two, .one, .two] from rfl,
      zc1Chain_append]
    rw [show ([.one] : List LinkType) ++ [.two, .one] = [.one, .two, .one] from rfl,
      zc1Chain_five_121]
    simp only [g1_def]; decide
  have h2 : zc1Chain [.two, .two, .one, .one, .one, .one, .one, .two, .two, .two] = 418 := by
    rw [show ([.two, .two, .one, .one, .one, .one, .one, .two, .two, .two] : List LinkType) =
        [.two, .two, .one, .one, .one, .one, .one] ++ [.two, .two, .two] from rfl,
      zc1Chain_append]
    rw [show ([.two, .two, .one, .one, .one, .one, .one] : List LinkType) ++ [.two, .two] =
        [.two, .two, .one, .one, .one, .one] ++ [.one, .two, .two] from rfl,
      zc1Chain_append]
    rw [show ([.two, .two, .one, .one, .one, .one] : List LinkType) ++ [.one, .two] =
        [.two, .two, .one, .one, .one] ++ [.one, .one, .two] from rfl,
      zc1Chain_append]
    rw [show ([.two, .two, .one, .one, .one] : List LinkType) ++ [.one, .one] =
        [.two, .two, .one, .one] ++ [.one, .one, .one] from rfl,
      zc1Chain_append]
    rw [show ([.two, .two, .one, .one] : List LinkType) ++ [.one, .one] =
        [.two, .two, .one] ++ [.one, .one, .one] from rfl,
      zc1Chain_append]
    rw [show ([.two, .two, .one] : List LinkType) ++ [.one, .one] =
        [.two, .two] ++ [.one, .one, .one] from rfl,
      zc1Chain_append]
    rw [show ([.two, .two] : List LinkType) ++ [.one, .one] =
        [.two] ++ [.two, .one, .one] from rfl,
      zc1Chain_append]
    rw [show ([.two] : List LinkType) ++ [.two, .one] = [.two, .two, .one] from rfl,
      zc1Chain_five_221]
    simp only [g1_def]; decide
  omega

/-- Equal $ZC_2$ for distinct $X_2$ (`2` vs `3`) at $n = 14$ (Remark `\label{re1}` (b)). -/
theorem remark_re1_equal_zc2 :
    zc2Chain [.one, .two, .one, .one, .one, .two, .one, .one, .one, .one, .one, .one] =
      zc2Chain [.two, .two, .one, .one, .one, .one, .one, .one, .one, .one, .one, .two] := by
  have h1 :
      zc2Chain [.one, .two, .one, .one, .one, .two, .one, .one, .one, .one, .one, .one] = 658 := by
    rw [show ([.one, .two, .one, .one, .one, .two, .one, .one, .one, .one, .one, .one] :
        List LinkType) =
        [.one, .two, .one, .one, .one, .two, .one, .one] ++ [.one, .one, .one, .one] from rfl,
      zc2Chain_append]
    rw [show ([.one, .two, .one, .one, .one, .two, .one, .one] : List LinkType) ++
        [.one, .one, .one] =
        [.one, .two, .one, .one, .one, .two, .one] ++ [.one, .one, .one, .one] from rfl,
      zc2Chain_append]
    rw [show ([.one, .two, .one, .one, .one, .two, .one] : List LinkType) ++ [.one, .one, .one] =
        [.one, .two, .one, .one, .one, .two] ++ [.one, .one, .one, .one] from rfl,
      zc2Chain_append]
    rw [show ([.one, .two, .one, .one, .one, .two] : List LinkType) ++ [.one, .one, .one] =
        [.one, .two, .one, .one, .one] ++ [.two, .one, .one, .one] from rfl,
      zc2Chain_append]
    rw [show ([.one, .two, .one, .one, .one] : List LinkType) ++ [.two, .one, .one] =
        [.one, .two, .one, .one] ++ [.one, .two, .one, .one] from rfl,
      zc2Chain_append]
    rw [show ([.one, .two, .one, .one] : List LinkType) ++ [.one, .two, .one] =
        [.one, .two, .one] ++ [.one, .one, .two, .one] from rfl,
      zc2Chain_append]
    rw [show ([.one, .two, .one] : List LinkType) ++ [.one, .one, .two] =
        [.one, .two] ++ [.one, .one, .one, .two] from rfl,
      zc2Chain_append]
    rw [show ([.one, .two] : List LinkType) ++ [.one, .one, .one] =
        [.one] ++ [.two, .one, .one, .one] from rfl,
      zc2Chain_append]
    rw [show ([.one] : List LinkType) ++ [.two, .one, .one] = [.one, .two, .one, .one] from rfl,
      zc2Chain_six_1211]
    simp only [g2_def]; decide
  have h2 :
      zc2Chain [.two, .two, .one, .one, .one, .one, .one, .one, .one, .one, .one, .two] = 658 := by
    rw [show ([.two, .two, .one, .one, .one, .one, .one, .one, .one, .one, .one, .two] :
        List LinkType) =
        [.two, .two, .one, .one, .one, .one, .one, .one] ++ [.one, .one, .one, .two] from rfl,
      zc2Chain_append]
    rw [show ([.two, .two, .one, .one, .one, .one, .one, .one] : List LinkType) ++
        [.one, .one, .one] =
        [.two, .two, .one, .one, .one, .one, .one] ++ [.one, .one, .one, .one] from rfl,
      zc2Chain_append]
    rw [show ([.two, .two, .one, .one, .one, .one, .one] : List LinkType) ++ [.one, .one, .one] =
        [.two, .two, .one, .one, .one, .one] ++ [.one, .one, .one, .one] from rfl,
      zc2Chain_append]
    rw [show ([.two, .two, .one, .one, .one, .one] : List LinkType) ++ [.one, .one, .one] =
        [.two, .two, .one, .one, .one] ++ [.one, .one, .one, .one] from rfl,
      zc2Chain_append]
    rw [show ([.two, .two, .one, .one, .one] : List LinkType) ++ [.one, .one, .one] =
        [.two, .two, .one, .one] ++ [.one, .one, .one, .one] from rfl,
      zc2Chain_append]
    rw [show ([.two, .two, .one, .one] : List LinkType) ++ [.one, .one, .one] =
        [.two, .two, .one] ++ [.one, .one, .one, .one] from rfl,
      zc2Chain_append]
    rw [show ([.two, .two, .one] : List LinkType) ++ [.one, .one, .one] =
        [.two, .two] ++ [.one, .one, .one, .one] from rfl,
      zc2Chain_append]
    rw [show ([.two, .two] : List LinkType) ++ [.one, .one, .one] =
        [.two] ++ [.two, .one, .one, .one] from rfl,
      zc2Chain_append]
    rw [show ([.two] : List LinkType) ++ [.two, .one, .one] = [.two, .two, .one, .one] from rfl,
      zc2Chain_six_2211]
    simp only [g2_def]; decide
  omega

end Papers.arxiv_2405_12389
