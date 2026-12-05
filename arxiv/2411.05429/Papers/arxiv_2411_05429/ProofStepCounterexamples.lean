module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Barbieri, Kamilla Rekvényi,
   "Elementary proofs of the diameter bounds for the power graphs", arXiv:2411.05429,
   https://arxiv.org/abs/2411.05429. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.PowerGraph.Complement

import PaperLib.GroupTheory.SpecificGroups.Quaternion
import Mathlib.Tactic.LinearCombination

/-!
# Proof-Step Counterexamples on $C_6$, $Q_8 \times C_3$, and $C_{36}$

Concrete genuine-carrier counterexamples accompanying `arXiv:2411.05429v1` (`arXiv:2411.05429`,
Marco Barbieri and Kamilla Rekvényi, *Elementary proofs of the diameter bounds for the power
graphs*) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Both main
theorems (Theorem 1 and Corollary 2) hold unconditionally, while three localized intermediate
proof steps in Corollary 2 fail as stated:

1. **Cyclic composite-order isolation (`main.tex:117`, $C_6$)**: on `Multiplicative (ZMod 6)`
   (cyclic, divisible by `2` and `3`), the maximal-order generator `Multiplicative.ofAdd 1` is
   isolated in `(Group.powerGraph _)ᶜ`, while its square is nontrivial, non-isolated, and
   unreachable from it.
2. **Non-cyclic Sylow step (`main.tex:117`, $Q_8 \times C_3$)**: on
   `QuaternionGroup 2 × Multiplicative (ZMod 3)`, `sylowStepGenerator = (xa 0, ofAdd 1)` has
   maximal order `12` and is non-isolated; `sylowStepGenerator ^ 6` lies in `Subgroup.zpowers h`
   for every `h ∉ Subgroup.zpowers sylowStepGenerator`, yet is nontrivial and non-isolated.
3. **Induced chordless $P_5$ (`main.tex:120–123`, $C_{36}$)**: on `Multiplicative (ZMod 36)`,
   `g = chordStepGenerator` gives an induced chordless $P_5$ `(g^12, g^18, g^4, g^3, g^2)` in
   `(Group.powerGraph _)ᶜ` satisfying the local containment hypotheses while
   `g ^ 18 ∈ Subgroup.zpowers (g ^ 2)` (non-adjacent; extended distance `2` via `g ^ 9`).

## Main declarations

- `Papers.arxiv_2411_05429.counterexample_cor_proof_cyclic_max_isolated`.
- `Papers.arxiv_2411_05429.sylowStepGenerator`, `sylowStepGenerator_def`,
  `sylowStepGenerator_fst`, `sylowStepGenerator_snd`, `counterexample_cor_proof_sylow_step`.
- `Papers.arxiv_2411_05429.chordStepGenerator`, `chordStepGenerator_def`,
  `counterexample_cor_proof_chord_step`, `edist_chordStep_endpoints`.

## Source correspondence

- `main.tex` (`arXiv:2411.05429v1`): `main.tex:117` (component and Sylow steps) and
  `main.tex:120–123` + Footnote 5 (chord step) in Corollary 2. See `README.md`
  (`## Formalization Notes`) for detailed correspondence with the repaired proofs in
  `Papers.arxiv_2411_05429.PowerGraphFiltration` and `Papers.arxiv_2411_05429.PowerGraphDiameter`.
-/

public section

namespace Papers.arxiv_2411_05429

/-! ### Private Arithmetic, Cyclic-Order, and Quaternion Helpers -/

section PrivateHelpers

private lemma pow_eq_one_of_dvd {G : Type*} [Monoid G] {g : G} {d m : ℕ}
    (hd : g ^ d = 1) (hdvd : d ∣ m) : g ^ m = 1 := by
  obtain ⟨q, rfl⟩ := hdvd; rw [pow_mul, hd, one_pow]

private lemma exists_pow_lt_of_zpow {G : Type*} [Group G] {z : G} {n : ℕ} (hn : 0 < n)
    (hz : z ^ n = 1) (k : ℤ) : ∃ r : ℕ, r < n ∧ z ^ k = z ^ r := by
  have hnn : (0 : ℤ) ≤ k % (n : ℤ) := Int.emod_nonneg k (by omega)
  have hlt : k % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos k (by omega)
  refine ⟨(k % (n : ℤ)).toNat, by omega, ?_⟩
  have hk : k = ((k % (n : ℤ)).toNat : ℤ) + (n : ℤ) * (k / (n : ℤ)) := by
    rw [Int.toNat_of_nonneg hnn]; exact (Int.emod_add_mul_ediv k (n : ℤ)).symm
  conv_lhs => rw [hk]
  rw [zpow_add, zpow_natCast, zpow_mul, zpow_natCast, hz, one_zpow, mul_one]

private lemma prod_fst_zpow {G H : Type*} [Group G] [Group H] (x : G × H) (k : ℤ) :
    (x ^ k).1 = x.1 ^ k := (MonoidHom.fst G H).map_zpow x k

private lemma prod_snd_zpow {G H : Type*} [Group G] [Group H] (x : G × H) (k : ℤ) :
    (x ^ k).2 = x.2 ^ k := (MonoidHom.snd G H).map_zpow x k

private lemma multiplicative_zmod_pow_self (n : ℕ) (x : Multiplicative (ZMod n)) :
    x ^ n = 1 := by
  obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective x
  rw [← ofAdd_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, ofAdd_zero]

private lemma ofAdd_one_pow {n : ℕ} (k : ℕ) :
    (Multiplicative.ofAdd (1 : ZMod n)) ^ k = Multiplicative.ofAdd (k : ZMod n) := by
  rw [← ofAdd_nsmul, nsmul_one]

private lemma orderOf_ofAdd_one (n : ℕ) :
    orderOf (Multiplicative.ofAdd (1 : ZMod n)) = n :=
  (orderOf_ofAdd_eq_addOrderOf (1 : ZMod n)).trans (ZMod.addOrderOf_one n)

private lemma ofAdd_mem_zpowers_iff {n : ℕ} [NeZero n] {a b : ZMod n} :
    Multiplicative.ofAdd a ∈ Subgroup.zpowers (Multiplicative.ofAdd b) ↔
      Nat.gcd b.val n ∣ a.val := by
  rw [Subgroup.mem_zpowers_iff]
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun ⟨q, hq⟩ ↦ ?_⟩
  · change (Multiplicative.ofAdd b) ^ k = Multiplicative.ofAdd a at hk
    rw [← ofAdd_zsmul] at hk
    have hsmul : k • b = a := Multiplicative.ofAdd.injective hk
    have hcast : ((a.val : ℤ) : ZMod n) = ((k * (b.val : ℤ) : ℤ) : ZMod n) := by
      push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ← zsmul_eq_mul, hsmul]
    have hd_sub : (n : ℤ) ∣ k * (b.val : ℤ) - (a.val : ℤ) :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ n).mp hcast
    have hd_b : ((Nat.gcd b.val n : ℕ) : ℤ) ∣ k * (b.val : ℤ) :=
      dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left b.val n)) k
    have hd_n : ((Nat.gcd b.val n : ℕ) : ℤ) ∣ k * (b.val : ℤ) - (a.val : ℤ) :=
      dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right b.val n)) hd_sub
    exact Int.natCast_dvd_natCast.mp (by simpa using dvd_sub hd_b hd_n)
  · refine ⟨(q : ℤ) * Nat.gcdA b.val n, ?_⟩
    have hbez : (a.val : ℤ) = ((q : ℤ) * Nat.gcdA b.val n) * (b.val : ℤ) +
        ((q : ℤ) * Nat.gcdB b.val n) * (n : ℤ) := by
      have hg := Nat.gcd_eq_gcd_ab b.val n; push_cast [hq]; linear_combination (q : ℤ) * hg
    have hmod : a = ((q : ℤ) * Nat.gcdA b.val n) • b := by
      simpa [zsmul_eq_mul, ZMod.natCast_zmod_val] using congr_arg (Int.cast : ℤ → ZMod n) hbez
    change (Multiplicative.ofAdd b) ^ ((q : ℤ) * Nat.gcdA b.val n) = Multiplicative.ofAdd a
    rw [← ofAdd_zsmul, hmod]

private lemma zmod_powerGraph_compl_adj_iff {n : ℕ} [NeZero n] {a b : ZMod n} :
    ((Group.powerGraph (Multiplicative (ZMod n)))ᶜ).Adj
        (Multiplicative.ofAdd a) (Multiplicative.ofAdd b) ↔
      a ≠ b ∧ ¬ (Nat.gcd b.val n ∣ a.val) ∧ ¬ (Nat.gcd a.val n ∣ b.val) := by
  simp only [SimpleGraph.compl_adj, Group.powerGraph_adj, ofAdd_mem_zpowers_iff,
    not_and, not_or]
  exact ⟨fun ⟨hne, h⟩ ↦ ⟨hne, h hne⟩, fun ⟨hne, h1, h2⟩ ↦ ⟨hne, fun _ ↦ ⟨h1, h2⟩⟩⟩

private lemma not_reachable_of_isIsolated_right {V : Type*} {Γ : SimpleGraph V} {u v : V}
    (hne : u ≠ v) (hiso : Γ.IsIsolated v) : ¬ Γ.Reachable u v := fun ⟨p⟩ ↦
  match p.reverse with
  | .nil => hne rfl
  | .cons hadj _ => hiso _ hadj

private lemma dvd_six_or_four_of_dvd_twelve {d : ℕ} (hd : d ∣ 12) (hlt : d < 12) :
    d ∣ 6 ∨ d ∣ 4 := by
  obtain ⟨r, rfl⟩ : ∃ r : Fin 12, d = r.val := ⟨⟨d, hlt⟩, rfl⟩
  revert r hd; decide

private lemma zmod4_cases (i : ZMod 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by revert i; decide

private lemma q8_cases (q : QuaternionGroup 2) :
    (q = QuaternionGroup.a 0 ∨ q = QuaternionGroup.a 1 ∨
      q = QuaternionGroup.a 2 ∨ q = QuaternionGroup.a 3) ∨
    (q = QuaternionGroup.xa 0 ∨ q = QuaternionGroup.xa 1 ∨
      q = QuaternionGroup.xa 2 ∨ q = QuaternionGroup.xa 3) := by
  rcases q with i | i
  · left; rcases zmod4_cases i with rfl | rfl | rfl | rfl <;> simp
  · right; rcases zmod4_cases i with rfl | rfl | rfl | rfl <;> simp

private lemma q8_xa_sq (i : ZMod 4) :
    (QuaternionGroup.xa i : QuaternionGroup 2) ^ 2 = QuaternionGroup.a 2 :=
  QuaternionGroup.xa_sq (n := 2) i

private lemma q8_a2_sq : (QuaternionGroup.a 2 : QuaternionGroup 2) ^ 2 = 1 := by
  rw [sq, QuaternionGroup.a_mul_a]; decide

private lemma q8_pow_four (q : QuaternionGroup 2) : q ^ 4 = 1 := by
  change q ^ (2 * 2) = 1
  rcases q with i | i
  · rw [pow_mul, sq, sq, QuaternionGroup.a_mul_a, QuaternionGroup.a_mul_a]
    have hi : i + i + (i + i) = 0 := by
      rcases zmod4_cases i with rfl | rfl | rfl | rfl <;> decide
    rw [hi, QuaternionGroup.a_zero]
  · rw [pow_mul, q8_xa_sq i, q8_a2_sq]

private lemma q8_pow_six_of_sq_eq_a2 {q : QuaternionGroup 2}
    (hq : q ^ 2 = QuaternionGroup.a 2) : q ^ 6 = QuaternionGroup.a 2 := by
  change q ^ (2 * 3) = QuaternionGroup.a 2; rw [pow_mul, hq]
  change (QuaternionGroup.a 2 : QuaternionGroup 2) ^ (2 + 1) = QuaternionGroup.a 2
  rw [pow_add, q8_a2_sq, one_mul, pow_one]

private lemma q8_xa0_pow_three :
    (QuaternionGroup.xa 0 : QuaternionGroup 2) ^ 3 = QuaternionGroup.xa 2 := by
  change (QuaternionGroup.xa 0 : QuaternionGroup 2) ^ (2 + 1) = QuaternionGroup.xa 2
  rw [pow_add, pow_one, q8_xa_sq 0, QuaternionGroup.a_mul_xa]; decide

private lemma q8_a1_notMem_zpowers_xa0 :
    (QuaternionGroup.a 1 : QuaternionGroup 2) ∉
      Subgroup.zpowers (QuaternionGroup.xa 0 : QuaternionGroup 2) := by
  rintro ⟨k, hk⟩
  obtain ⟨r, hlt, hr⟩ := exists_pow_lt_of_zpow (by decide : 0 < 4) (q8_pow_four _) k
  have h := hr.symm.trans hk
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) with rfl | rfl | rfl | rfl
  · rw [pow_zero] at h; exact absurd h (by decide)
  · rw [pow_one] at h; exact absurd h (by decide)
  · rw [q8_xa_sq 0] at h; exact absurd h (by decide)
  · rw [q8_xa0_pow_three] at h; exact absurd h (by decide)

private lemma zmod3_pow_four (c : Multiplicative (ZMod 3)) : c ^ 4 = c := by
  change c ^ (3 + 1) = c; rw [pow_add, multiplicative_zmod_pow_self 3, one_mul, pow_one]

end PrivateHelpers

/-! ### 1. Cyclic Composite-Order Counterexample on $C_6$ -/

section CyclicMaxIsolated

/-- In the cyclic group `Multiplicative (ZMod 6)` of order `6` (divisible by the distinct primes
`2` and `3`), the maximal-order generator `Multiplicative.ofAdd (1 : ZMod 6)` is isolated in
`(Group.powerGraph _)ᶜ`, while its square is nontrivial, non-isolated, and not reachable from
the generator. -/
theorem counterexample_cor_proof_cyclic_max_isolated :
    IsCyclic (Multiplicative (ZMod 6)) ∧
      2 ∣ Nat.card (Multiplicative (ZMod 6)) ∧
      3 ∣ Nat.card (Multiplicative (ZMod 6)) ∧
      (∀ x : Multiplicative (ZMod 6),
        orderOf x ≤ orderOf (Multiplicative.ofAdd (1 : ZMod 6))) ∧
      ((Group.powerGraph (Multiplicative (ZMod 6)))ᶜ).IsIsolated
        (Multiplicative.ofAdd (1 : ZMod 6)) ∧
      Group.IsNonIsolatedInPowerGraphCompl ((Multiplicative.ofAdd (1 : ZMod 6)) ^ 2) ∧
      ¬ ((Group.powerGraph (Multiplicative (ZMod 6)))ᶜ).Reachable
        ((Multiplicative.ofAdd (1 : ZMod 6)) ^ 2) (Multiplicative.ofAdd (1 : ZMod 6)) ∧
      (Multiplicative.ofAdd (1 : ZMod 6)) ^ 2 ≠ 1 := by
  have hcard : Nat.card (Multiplicative (ZMod 6)) = 6 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hgen (x : Multiplicative (ZMod 6)) :
      x ∈ Subgroup.zpowers (Multiplicative.ofAdd (1 : ZMod 6)) := by
    obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective x
    rw [ofAdd_mem_zpowers_iff]
    exact (show Nat.gcd (1 : ZMod 6).val 6 = 1 by decide) ▸ Nat.one_dvd _
  have hg2 : (Multiplicative.ofAdd (1 : ZMod 6)) ^ 2 = Multiplicative.ofAdd (2 : ZMod 6) :=
    ofAdd_one_pow 2
  have hiso : ((Group.powerGraph (Multiplicative (ZMod 6)))ᶜ).IsIsolated
      (Multiplicative.ofAdd (1 : ZMod 6)) := fun w hadj ↦ by
    rw [SimpleGraph.compl_adj, Group.powerGraph_adj, not_and, not_or] at hadj
    exact (hadj.2 hadj.1).2 (hgen w)
  refine ⟨isCyclic_iff_exists_zpowers_eq_top.mpr
      ⟨Multiplicative.ofAdd 1, (Subgroup.eq_top_iff' _).mpr hgen⟩,
    by rw [hcard]; decide, by rw [hcard]; decide, ?_, hiso, ?_, ?_, ?_⟩
  · intro x; rw [orderOf_ofAdd_one 6]
    exact Nat.le_of_dvd (by decide)
      (orderOf_dvd_of_pow_eq_one (multiplicative_zmod_pow_self 6 x))
  · exact ⟨Multiplicative.ofAdd 3, by rw [hg2, zmod_powerGraph_compl_adj_iff]; decide⟩
  · exact not_reachable_of_isIsolated_right
      (by rw [hg2]; exact fun h ↦ absurd (Multiplicative.ofAdd.injective h) (by decide)) hiso
  · rw [hg2]; exact fun h ↦ absurd (Multiplicative.ofAdd.injective h) (by decide)

end CyclicMaxIsolated

/-! ### 2. Non-Cyclic Sylow-Step Counterexample on $Q_8 \times C_3$ -/

section SylowStep

/-- The element `(QuaternionGroup.xa 0, Multiplicative.ofAdd 1)` of maximal order `12` in
`QuaternionGroup 2 × Multiplicative (ZMod 3)`. -/
def sylowStepGenerator : QuaternionGroup 2 × Multiplicative (ZMod 3) :=
  (QuaternionGroup.xa 0, Multiplicative.ofAdd 1)

/-- Defining formula for `sylowStepGenerator`. -/
theorem sylowStepGenerator_def :
    sylowStepGenerator = (QuaternionGroup.xa 0, Multiplicative.ofAdd 1) := by rfl

/-- First projection of `sylowStepGenerator`. -/
@[simp] theorem sylowStepGenerator_fst : sylowStepGenerator.1 = QuaternionGroup.xa 0 := by rfl

/-- Second projection of `sylowStepGenerator`. -/
@[simp] theorem sylowStepGenerator_snd : sylowStepGenerator.2 = Multiplicative.ofAdd 1 := by rfl

/-- In the non-cyclic group `QuaternionGroup 2 × Multiplicative (ZMod 3)` of order `24`
(divisible by the distinct primes `2` and `3`), `sylowStepGenerator` has maximal element order
`12` and is non-isolated in `(Group.powerGraph _)ᶜ`, and `sylowStepGenerator ^ 6` lies in
`Subgroup.zpowers h` for every `h ∉ Subgroup.zpowers sylowStepGenerator`, yet
`sylowStepGenerator ^ 6 ≠ 1` and `sylowStepGenerator ^ 6` is non-isolated. -/
theorem counterexample_cor_proof_sylow_step :
    ¬ IsCyclic (QuaternionGroup 2 × Multiplicative (ZMod 3)) ∧
      2 ∣ Nat.card (QuaternionGroup 2 × Multiplicative (ZMod 3)) ∧
      3 ∣ Nat.card (QuaternionGroup 2 × Multiplicative (ZMod 3)) ∧
      (∀ x : QuaternionGroup 2 × Multiplicative (ZMod 3),
        orderOf x ≤ orderOf sylowStepGenerator) ∧
      Group.IsNonIsolatedInPowerGraphCompl sylowStepGenerator ∧
      (∀ h : QuaternionGroup 2 × Multiplicative (ZMod 3),
        h ∉ Subgroup.zpowers sylowStepGenerator →
          sylowStepGenerator ^ 6 ∈ Subgroup.zpowers h) ∧
      sylowStepGenerator ^ 6 ≠ 1 ∧
      Group.IsNonIsolatedInPowerGraphCompl (sylowStepGenerator ^ 6) := by
  have hcard : Nat.card (QuaternionGroup 2 × Multiplicative (ZMod 3)) = 24 := by
    rw [Nat.card_prod, QuaternionGroup.nat_card 2, Nat.card_congr Multiplicative.toAdd,
      Nat.card_zmod]
  have hg6 : sylowStepGenerator ^ 6 = (QuaternionGroup.a 2, 1) := by
    rw [sylowStepGenerator_def, Prod.pow_def]
    exact Prod.ext (q8_pow_six_of_sq_eq_a2 (q8_xa_sq 0))
      (pow_eq_one_of_dvd (multiplicative_zmod_pow_self 3 _) (by decide))
  have hg4 : sylowStepGenerator ^ 4 = (1, Multiplicative.ofAdd 1) := by
    rw [sylowStepGenerator_def, Prod.pow_def]
    exact Prod.ext (q8_pow_four _) (zmod3_pow_four _)
  have hx12 (x : QuaternionGroup 2 × Multiplicative (ZMod 3)) : x ^ 12 = 1 := by
    rw [Prod.pow_def]
    exact Prod.ext (pow_eq_one_of_dvd (q8_pow_four x.1) (by decide))
      (pow_eq_one_of_dvd (multiplicative_zmod_pow_self 3 x.2) (by decide))
  have hg6_ne : sylowStepGenerator ^ 6 ≠ 1 := by
    rw [hg6]; exact fun h1 ↦ absurd (congr_arg Prod.fst h1) (by decide)
  have hg4_ne : sylowStepGenerator ^ 4 ≠ 1 := by
    rw [hg4]; exact fun h1 ↦ absurd (congr_arg Prod.snd h1) (by decide)
  have hord : orderOf sylowStepGenerator = 12 := by
    have hdvd : orderOf sylowStepGenerator ∣ 12 := orderOf_dvd_of_pow_eq_one (hx12 _)
    rcases eq_or_lt_of_le (Nat.le_of_dvd (by decide) hdvd) with heq | hlt
    · exact heq
    · rcases dvd_six_or_four_of_dvd_twelve hdvd hlt with h6 | h4
      · exact absurd (pow_eq_one_of_dvd (pow_orderOf_eq_one _) h6) hg6_ne
      · exact absurd (pow_eq_one_of_dvd (pow_orderOf_eq_one _) h4) hg4_ne
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hg6_ne, ?_⟩
  · intro hcyc
    have hcomm := hcyc.isMulCommutative.is_comm.comm
      (QuaternionGroup.xa 0, (1 : Multiplicative (ZMod 3))) (QuaternionGroup.a 1, 1)
    exact absurd (congr_arg Prod.fst hcomm) (by decide)
  · rw [hcard]; decide
  · rw [hcard]; decide
  · intro x
    rw [hord]; exact Nat.le_of_dvd (by decide) (orderOf_dvd_of_pow_eq_one (hx12 x))
  · rw [Group.isNonIsolatedInPowerGraphCompl_iff]
    refine ⟨(QuaternionGroup.a 1, 1), ?_, ?_, ?_⟩
    · intro h1
      rw [sylowStepGenerator_def] at h1
      exact absurd (congr_arg Prod.fst h1) (by decide)
    · rintro ⟨k, hk⟩
      have hsnd := congr_arg Prod.snd hk
      rw [prod_snd_zpow, one_zpow, sylowStepGenerator_snd] at hsnd
      exact absurd hsnd (by decide)
    · rintro ⟨k, hk⟩
      have hfst := congr_arg Prod.fst hk
      rw [prod_fst_zpow, sylowStepGenerator_fst] at hfst
      exact q8_a1_notMem_zpowers_xa0 ⟨k, hfst⟩
  · intro h hnot
    obtain ⟨q, c⟩ := h
    obtain ⟨b, rfl⟩ := Multiplicative.ofAdd.surjective c
    have hmem_of_pow (m : Fin 4)
        (hq : q = (QuaternionGroup.xa 0 : QuaternionGroup 2) ^ m.val) :
        (q, Multiplicative.ofAdd b) ∈ Subgroup.zpowers sylowStepGenerator := by
      let k : ℕ := (9 * m.val + 4 * b.val) % 12
      rw [Subgroup.mem_zpowers_iff]; refine ⟨(k : ℤ), ?_⟩
      rw [zpow_natCast, sylowStepGenerator_def, hq, Prod.pow_def]
      refine Prod.ext ?_ ?_
      · dsimp only
        have hkm : k % 4 = m.val := by have := b.val_lt; have := m.isLt; omega
        conv_lhs => rw [(Nat.mod_add_div k 4).symm]
        rw [pow_add, pow_mul, q8_pow_four, one_pow, mul_one, hkm]
      · dsimp only; rw [ofAdd_one_pow]
        have hk_rem : k % 3 = b.val := by have := b.val_lt; have := m.isLt; omega
        exact congr_arg Multiplicative.ofAdd
          (by rw [← ZMod.natCast_zmod_val b, ← hk_rem, ZMod.natCast_mod])
    have hq_sq : q ^ 2 = QuaternionGroup.a 2 := by
      rcases q8_cases q with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)
      · exact absurd (hmem_of_pow 0 rfl) hnot
      · rw [sq, QuaternionGroup.a_mul_a]; rfl
      · exact absurd (hmem_of_pow 2 (q8_xa_sq 0).symm) hnot
      · rw [sq, QuaternionGroup.a_mul_a]; decide
      · exact absurd (hmem_of_pow 1 (pow_one _).symm) hnot
      · exact q8_xa_sq 1
      · exact absurd (hmem_of_pow 3 q8_xa0_pow_three.symm) hnot
      · exact q8_xa_sq 3
    rw [hg6, Subgroup.mem_zpowers_iff]
    exact ⟨(6 : ℕ), by
      rw [zpow_natCast, Prod.pow_def, q8_pow_six_of_sq_eq_a2 hq_sq,
        pow_eq_one_of_dvd (multiplicative_zmod_pow_self 3 _) (by decide)]⟩
  · rw [hg6, Group.isNonIsolatedInPowerGraphCompl_iff]
    refine ⟨(1, Multiplicative.ofAdd 1),
      fun h1 ↦ absurd (congr_arg Prod.fst h1) (by decide), ?_, ?_⟩
    · rintro ⟨k, hk⟩
      have hfst := congr_arg Prod.fst hk
      rw [prod_fst_zpow, one_zpow] at hfst; exact absurd hfst (by decide)
    · rintro ⟨k, hk⟩
      have hsnd := congr_arg Prod.snd hk
      rw [prod_snd_zpow, one_zpow] at hsnd; exact absurd hsnd (by decide)

end SylowStep

/-! ### 3. Induced Chordless $P_5$ Counterexample on $C_{36}$ -/

section ChordStep

/-- The canonical generator `Multiplicative.ofAdd (1 : ZMod 36)` of
`Multiplicative (ZMod 36)`. -/
def chordStepGenerator : Multiplicative (ZMod 36) :=
  Multiplicative.ofAdd (1 : ZMod 36)

/-- Defining formula for `chordStepGenerator`. -/
theorem chordStepGenerator_def :
    chordStepGenerator = Multiplicative.ofAdd (1 : ZMod 36) := by rfl

/-- In `(Group.powerGraph (Multiplicative (ZMod 36)))ᶜ`, for the maximal-order generator
`g = chordStepGenerator`, the powers `(g ^ 12, g ^ 18, g ^ 4, g ^ 3, g ^ 2)` form an induced
chordless $P_5$ satisfying `g ^ 12 ∉ Subgroup.zpowers (g ^ 18)`,
`g ^ 2 ∉ Subgroup.zpowers (g ^ 3)`, `g ^ 18 ∈ Subgroup.zpowers (g ^ 3)`,
`Subgroup.zpowers (g ^ 18) ≤ Subgroup.zpowers (g ^ 3)`, and `g ^ 2 ∉ Subgroup.zpowers (g ^ 18)`,
yet `g ^ 18 ∈ Subgroup.zpowers (g ^ 2)` and `g ^ 2` is not adjacent to `g ^ 18`. -/
theorem counterexample_cor_proof_chord_step :
    (∀ w : Multiplicative (ZMod 36), orderOf w ≤ orderOf chordStepGenerator) ∧
      (((Group.powerGraph (Multiplicative (ZMod 36)))ᶜ).Adj
          (chordStepGenerator ^ 12) (chordStepGenerator ^ 18) ∧
        ((Group.powerGraph (Multiplicative (ZMod 36)))ᶜ).Adj
          (chordStepGenerator ^ 18) (chordStepGenerator ^ 4) ∧
        ((Group.powerGraph (Multiplicative (ZMod 36)))ᶜ).Adj
          (chordStepGenerator ^ 4) (chordStepGenerator ^ 3) ∧
        ((Group.powerGraph (Multiplicative (ZMod 36)))ᶜ).Adj
          (chordStepGenerator ^ 3) (chordStepGenerator ^ 2)) ∧
      (chordStepGenerator ^ 12 ≠ chordStepGenerator ^ 4 ∧
        chordStepGenerator ^ 12 ≠ chordStepGenerator ^ 3 ∧
        chordStepGenerator ^ 12 ≠ chordStepGenerator ^ 2 ∧
        chordStepGenerator ^ 18 ≠ chordStepGenerator ^ 3 ∧
        chordStepGenerator ^ 18 ≠ chordStepGenerator ^ 2 ∧
        chordStepGenerator ^ 4 ≠ chordStepGenerator ^ 2 ∧
        ¬ ((Group.powerGraph (Multiplicative (ZMod 36)))ᶜ).Adj
          (chordStepGenerator ^ 12) (chordStepGenerator ^ 4) ∧
        ¬ ((Group.powerGraph (Multiplicative (ZMod 36)))ᶜ).Adj
          (chordStepGenerator ^ 12) (chordStepGenerator ^ 3) ∧
        ¬ ((Group.powerGraph (Multiplicative (ZMod 36)))ᶜ).Adj
          (chordStepGenerator ^ 12) (chordStepGenerator ^ 2) ∧
        ¬ ((Group.powerGraph (Multiplicative (ZMod 36)))ᶜ).Adj
          (chordStepGenerator ^ 18) (chordStepGenerator ^ 3) ∧
        ¬ ((Group.powerGraph (Multiplicative (ZMod 36)))ᶜ).Adj
          (chordStepGenerator ^ 18) (chordStepGenerator ^ 2) ∧
        ¬ ((Group.powerGraph (Multiplicative (ZMod 36)))ᶜ).Adj
          (chordStepGenerator ^ 4) (chordStepGenerator ^ 2)) ∧
      (chordStepGenerator ^ 12 ∉ Subgroup.zpowers (chordStepGenerator ^ 18) ∧
        chordStepGenerator ^ 2 ∉ Subgroup.zpowers (chordStepGenerator ^ 3) ∧
        chordStepGenerator ^ 18 ∈ Subgroup.zpowers (chordStepGenerator ^ 3) ∧
        Subgroup.zpowers (chordStepGenerator ^ 18) ≤ Subgroup.zpowers (chordStepGenerator ^ 3) ∧
        chordStepGenerator ^ 2 ∉ Subgroup.zpowers (chordStepGenerator ^ 18)) ∧
      (chordStepGenerator ^ 18 ∈ Subgroup.zpowers (chordStepGenerator ^ 2) ∧
        ¬ ((Group.powerGraph (Multiplicative (ZMod 36)))ᶜ).Adj
          (chordStepGenerator ^ 2) (chordStepGenerator ^ 18)) := by
  have hxz : chordStepGenerator ^ 18 ∈ Subgroup.zpowers (chordStepGenerator ^ 3) := by
    simp only [chordStepGenerator_def, ofAdd_one_pow, ofAdd_mem_zpowers_iff]; decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro w
    rw [chordStepGenerator_def, orderOf_ofAdd_one 36]
    exact Nat.le_of_dvd (by decide)
      (orderOf_dvd_of_pow_eq_one (multiplicative_zmod_pow_self 36 w))
  · simp only [chordStepGenerator_def, ofAdd_one_pow, zmod_powerGraph_compl_adj_iff]; decide
  · simp only [chordStepGenerator_def, ofAdd_one_pow, zmod_powerGraph_compl_adj_iff]; decide
  · refine ⟨?_, ?_, hxz, Subgroup.zpowers_le.mpr hxz, ?_⟩ <;>
      · simp only [chordStepGenerator_def, ofAdd_one_pow, ofAdd_mem_zpowers_iff]; decide
  · refine ⟨?_, ?_⟩
    · simp only [chordStepGenerator_def, ofAdd_one_pow, ofAdd_mem_zpowers_iff]; decide
    · simp only [chordStepGenerator_def, ofAdd_one_pow, zmod_powerGraph_compl_adj_iff]; decide

/-- Although `chordStepGenerator ^ 12` and `chordStepGenerator ^ 2` are endpoints of an induced
chordless $P_5$ in `(Group.powerGraph (Multiplicative (ZMod 36)))ᶜ`, their extended distance is
`2`, witnessed by the common neighbor `chordStepGenerator ^ 9`. -/
theorem edist_chordStep_endpoints :
    ((Group.powerGraph (Multiplicative (ZMod 36)))ᶜ).edist
        (chordStepGenerator ^ 12) (chordStepGenerator ^ 2) = 2 := by
  set Γ := (Group.powerGraph (Multiplicative (ZMod 36)))ᶜ
  have huw : Γ.Adj (chordStepGenerator ^ 12) (chordStepGenerator ^ 9) := by
    simp only [Γ, chordStepGenerator_def, ofAdd_one_pow, zmod_powerGraph_compl_adj_iff]; decide
  have hwv : Γ.Adj (chordStepGenerator ^ 9) (chordStepGenerator ^ 2) := by
    simp only [Γ, chordStepGenerator_def, ofAdd_one_pow, zmod_powerGraph_compl_adj_iff]; decide
  have hle : Γ.edist (chordStepGenerator ^ 12) (chordStepGenerator ^ 2) ≤ 2 :=
    (Γ.edist_triangle (v := chordStepGenerator ^ 9)).trans_eq <| by
      rw [SimpleGraph.edist_eq_one_iff_adj.mpr huw, SimpleGraph.edist_eq_one_iff_adj.mpr hwv]
      rfl
  have h0 : Γ.edist (chordStepGenerator ^ 12) (chordStepGenerator ^ 2) ≠ 0 :=
    mt SimpleGraph.edist_eq_zero_iff.mp
      (by simp only [chordStepGenerator_def, ofAdd_one_pow]; decide)
  have h1 : Γ.edist (chordStepGenerator ^ 12) (chordStepGenerator ^ 2) ≠ 1 :=
    mt SimpleGraph.edist_eq_one_iff_adj.mp (by
      simp only [Γ, chordStepGenerator_def, ofAdd_one_pow, zmod_powerGraph_compl_adj_iff]
      decide)
  exact le_antisymm hle (Order.add_one_le_of_lt
    (lt_of_le_of_ne (Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr h0)) h1.symm))

end ChordStep

end Papers.arxiv_2411_05429
