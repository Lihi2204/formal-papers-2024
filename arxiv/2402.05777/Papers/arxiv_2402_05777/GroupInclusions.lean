module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitor Fernandes, Alexei Vernitski, "Groups
   of permutations preserving orientation (parity) of subsets of a fixed size, and related
   monoids", arXiv:2402.05777v1, https://arxiv.org/abs/2402.05777v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_05777.ParityAlternating

/-!
# Special Cases, Cardinality Table, and Group Inclusions Among $\Gamma_n^t$

This module formalizes under standard Lean axioms the identification $\Gamma_n^3 = Z_n$ and
$|\Gamma_n^3| = n$ for all $n \ge 3$, the cardinality formulas on $2 \le t \le n - 2$ and the
complete cardinality table for $|\Gamma_{11}^t|$ ($t = 2, \dots, 11$) from Section 2, together with
the four generator-membership characterizations in $A_n$ and $\Gamma_n^{n-1}$ and the complete
subgroup-inclusion analysis among $\Gamma_n^p$ and $\Gamma_n^q$ from Section 8 of Fernandes and
Vernitski, *Groups of permutations preserving orientation (parity) of subsets of a fixed size, and
related monoids* (`arXiv:2402.05777v1`).

## Main declarations

* `Papers.arxiv_2402_05777.gammaGroup_three`,
  `Papers.arxiv_2402_05777.card_gammaGroup_three`: $\Gamma_n^3 = Z_n$ and $|\Gamma_n^3| = n$ for
  all $n \ge 3$.
* `Papers.arxiv_2402_05777.card_gammaGroup_of_mod_four_eq_two`,
  `Papers.arxiv_2402_05777.card_gammaGroup_of_mod_four_eq_three`,
  `Papers.arxiv_2402_05777.card_gammaGroup_of_mod_four_eq_zero`,
  `Papers.arxiv_2402_05777.card_gammaGroup_of_mod_four_eq_one`,
  `Papers.arxiv_2402_05777.card_gammaGroup_eleven_table`: oscillating cardinalities on
  $2 \le t \le n - 2$ and the Section 2 table of $|\Gamma_{11}^t|$ for $t = 2, \dots, 11$.
* `Papers.arxiv_2402_05777.sigmaPerm_mem_alternatingGroup_iff`,
  `Papers.arxiv_2402_05777.rhoPerm_mem_alternatingGroup_iff`,
  `Papers.arxiv_2402_05777.sigmaPerm_mem_gammaGroup_sub_one_iff`,
  `Papers.arxiv_2402_05777.rhoPerm_mem_gammaGroup_sub_one_iff`: the four Section 8 generator
  membership equivalences for $\sigma_n$ and $\rho_n$ in $A_n$ and $\Gamma_n^{n-1}$.
* `Papers.arxiv_2402_05777.not_gammaGroup_six_six_le_two`,
  `Papers.arxiv_2402_05777.disproof_literal_ginclusion`: counterexample `(n, p, q) = (6, 6, 2)`
  refuting the literal statement of Lemma (`ginclusion`) when $p > q$ and $p \in \{n - 1, n\}$.
* `Papers.arxiv_2402_05777.gammaGroup_le_gammaGroup_iff_of_le`,
  `Papers.arxiv_2402_05777.gammaGroup_le_gammaGroup_iff`: sharp inclusion characterization for
  $2 \le p \le q \le n$ and for all $2 \le p, q \le n$.

## Source correspondence

* Section 2 (`sec:definition-groups`, lines 103–115): $\Gamma_n^3 = Z_n$, $|\Gamma_n^3| = n$,
  oscillating sizes on $2 \le t \le n - 2$, and the table of $|\Gamma_{11}^t|$ for
  $t = 2, \dots, 11$.
* Section 8 (lines 448–459): the four bullet observations for $\sigma_n, \rho_n$ in $A_n$ and
  $\Gamma_n^{n-1}$ (lines 450–453), and Lemma (`ginclusion`, lines 456–459).

## Formalization Notes

In `VF-and-AV-2024.tex` (`arXiv:2402.05777v1`, lines 456–459), Lemma (`ginclusion`) asserts that
for all $p, q \in \{2, \dots, n\}$, $\Gamma_n^p \subseteq \Gamma_n^q$ if and only if
$p \equiv 2 \pmod 4$, $q \equiv 1 \pmod 4$, or $p \equiv q \pmod 4$. This literal biconditional
fails when $p \in \{n - 1, n\}$ and $q < p$, e.g. at $(n, p, q) = (6, 6, 2)$ where $p \equiv 2
\pmod 4$ yet $|\Gamma_6^6| = 360 > 1 = |\Gamma_6^2|$ (`disproof_literal_ginclusion`). Adding the
condition $p \le q$ (which is already supplied by Lemma (`winclusion`) in downstream applications)
yields `gammaGroup_le_gammaGroup_iff_of_le`, and the exact unrestricted characterization for all
$2 \le p, q \le n$ adds the side condition $p \le q \lor p \le n - 2$
(`gammaGroup_le_gammaGroup_iff`).
-/

public section

namespace Papers.arxiv_2402_05777

/-! ### Private subgroup-cardinality and arithmetic helpers -/

private theorem card_subgroup_eq_of_eq {G : Type*} [Group G]
    {H K : Subgroup G} [Fintype H] [Fintype K] (heq : H = K) :
    Fintype.card H = Fintype.card K := by
  rw [← Nat.card_eq_fintype_card, heq, Nat.card_eq_fintype_card]

private theorem card_le_of_subgroup_le {G : Type*} [Group G]
    {H K : Subgroup G} [Fintype H] [Fintype K] (hle : H ≤ K) :
    Fintype.card H ≤ Fintype.card K :=
  Fintype.card_le_of_injective (fun x : H => (⟨x.1, hle x.2⟩ : K))
    fun _ _ h => Subtype.ext (Subtype.mk.inj h)

private theorem subgroup_eq_of_le_of_card_eq {G : Type*} [Group G]
    {H K : Subgroup G} [Fintype H] [Fintype K]
    (hle : H ≤ K) (hcard : Fintype.card H = Fintype.card K) : H = K := by
  let f : H → K := fun x => ⟨x.1, hle x.2⟩
  have hinj : Function.Injective f := fun _ _ h => Subtype.ext (Subtype.mk.inj h)
  have hsurj : Function.Surjective f :=
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩).2
  ext x
  refine ⟨fun hx => hle hx, fun hx => ?_⟩
  obtain ⟨⟨y, hy⟩, hyx⟩ := hsurj ⟨x, hx⟩
  have heq : y = x := Subtype.mk.inj hyx
  exact heq ▸ hy

private theorem four_mul_lt_factorial {n : ℕ} (hn : 5 ≤ n) : 4 * n < n.factorial := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [Nat.factorial_succ]
    have h1 : 4 * (m + 1) ≤ (m + 1) * (4 * m) := by
      calc 4 * (m + 1) = (m + 1) * 4 := mul_comm 4 (m + 1)
        _ ≤ (m + 1) * (4 * m) := Nat.mul_le_mul_left _ (by omega)
    have h2 : (m + 1) * (4 * m) < (m + 1) * m.factorial :=
      Nat.mul_lt_mul_of_pos_left ih (by omega)
    omega

private theorem four_mul_lt_sq_factorial {k : ℕ} (hk : 3 ≤ k) : 4 * k < k.factorial ^ 2 := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [Nat.factorial_succ, mul_pow]
    have h1 : 4 * (m + 1) ≤ (m + 1) ^ 2 * (4 * m) := by
      calc 4 * (m + 1) = (m + 1) * 4 := mul_comm 4 (m + 1)
        _ ≤ (m + 1) * (4 * m) := Nat.mul_le_mul_left _ (by omega)
        _ ≤ ((m + 1) * (m + 1)) * (4 * m) :=
          Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by omega))
        _ = (m + 1) ^ 2 * (4 * m) := by rw [sq]
    have hpos : 0 < (m + 1) ^ 2 := by rw [sq]; exact Nat.mul_pos (by omega) (by omega)
    have h2 : (m + 1) ^ 2 * (4 * m) < (m + 1) ^ 2 * m.factorial ^ 2 :=
      Nat.mul_lt_mul_of_pos_left ih hpos
    omega

private theorem four_mul_odd_lt_mul_factorial {k : ℕ} (hk : 3 ≤ k) :
    4 * (2 * k + 1) < k.factorial * (k + 1).factorial := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have hfac : (m + 1).factorial * (m + 2).factorial =
        ((m + 1) * (m + 2)) * (m.factorial * (m + 1).factorial) := by
      rw [Nat.factorial_succ (m + 1)]
      conv_lhs => arg 1; rw [Nat.factorial_succ m]
      ring
    rw [hfac]
    have h1 : 4 * (2 * (m + 1) + 1) ≤ ((m + 1) * (m + 2)) * (4 * (2 * m + 1)) := by
      have hle : 2 * (m + 1) + 1 ≤ 2 * (2 * m + 1) := by omega
      have h2le : 2 ≤ (m + 1) * (m + 2) := by
        calc 2 ≤ m + 1 := by omega
          _ ≤ (m + 1) * (m + 2) := Nat.le_mul_of_pos_right _ (by omega)
      calc 4 * (2 * (m + 1) + 1) ≤ 4 * (2 * (2 * m + 1)) := Nat.mul_le_mul_left 4 hle
        _ = 2 * (4 * (2 * m + 1)) := by ring
        _ ≤ ((m + 1) * (m + 2)) * (4 * (2 * m + 1)) := Nat.mul_le_mul_right _ h2le
    have h2 : ((m + 1) * (m + 2)) * (4 * (2 * m + 1)) <
        ((m + 1) * (m + 2)) * (m.factorial * (m + 1).factorial) :=
      Nat.mul_lt_mul_of_pos_left ih (Nat.mul_pos (by omega) (by omega))
    omega

private theorem card_parityAlternatingGroup_lt_factorial {n : ℕ} (hn : 3 ≤ n) :
    Fintype.card (parityAlternatingGroup n) < n.factorial := by
  classical
  let P : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter (· ∈ parityAlternatingGroup n)
  have hcardP : Fintype.card (parityAlternatingGroup n) = P.card :=
    Fintype.card_of_subtype P (fun _ => by simp [P])
  let τ : Equiv.Perm (Fin n) := Equiv.swap ⟨1, by omega⟩ ⟨2, by omega⟩
  have hτ : τ ∉ parityAlternatingGroup n := by
    intro hmem
    have h0 := ((isParityAlternating_def τ).mp (mem_parityAlternatingGroup_iff.mp hmem))
      ⟨0, by omega⟩ (by dsimp; omega)
    have hne01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := fun h => by
      have := congrArg Fin.val h; dsimp at this; omega
    have hne02 : (⟨0, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ := fun h => by
      have := congrArg Fin.val h; dsimp at this; omega
    have hτ0 : τ ⟨0, by omega⟩ = ⟨0, by omega⟩ := Equiv.swap_apply_of_ne_of_ne hne01 hne02
    have hτ1 : τ ⟨1, by omega⟩ = ⟨2, by omega⟩ := Equiv.swap_apply_left _ _
    dsimp only at h0
    rw [hτ0, hτ1] at h0
    dsimp at h0
    exact h0 rfl
  have hssub : P ⊂ Finset.univ := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.subset_univ P, fun heq => hτ ?_⟩
    have hmem : τ ∈ P := heq.symm ▸ Finset.mem_univ τ
    exact (Finset.mem_filter.mp hmem).2
  have hlt := Finset.card_lt_card hssub
  rwa [← hcardP, Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at hlt

/-! ### Section 2: Identification of $\Gamma_n^3$ and the cardinality table for $n = 11$ -/

/-- For every `3 ≤ n`, the subset-parity group `gammaGroup n 3` coincides with the cyclic shift
group `cyclicShiftGroup n`. -/
theorem gammaGroup_three {n : ℕ} (hn : 3 ≤ n) : gammaGroup n 3 = cyclicShiftGroup n := by
  by_cases hn5 : 5 ≤ n
  · exact gammaGroup_eq_cyclicShiftGroup_of_mod_four_eq_three (by omega) (by omega) rfl
  · have hZle : cyclicShiftGroup n ≤ gammaGroup n 3 := by
      rw [cyclicShiftGroup_eq_closure, Subgroup.closure_le, Set.singleton_subset_iff]
      exact (sigmaPerm_mem_gammaGroup_iff (by omega) hn).mpr (by decide)
    rcases (by omega : n = 3 ∨ n = 4) with rfl | rfl
    · have hcard : Fintype.card (cyclicShiftGroup 3) = Fintype.card (gammaGroup 3 3) := by
        have h3 := two_mul_card_gammaGroup_self (n := 3) (by decide)
        rw [card_cyclicShiftGroup (by decide)]
        have hfac : (3 : ℕ).factorial = 6 := by decide
        omega
      exact (subgroup_eq_of_le_of_card_eq hZle hcard).symm
    · have hcard : Fintype.card (cyclicShiftGroup 4) = Fintype.card (gammaGroup 4 3) := by
        have h4 := card_gammaGroup_sub_one_of_even (n := 4) ⟨2, rfl⟩ (by decide)
        rw [card_cyclicShiftGroup (by decide)]
        simpa using h4.symm
      exact (subgroup_eq_of_le_of_card_eq hZle hcard).symm

/-- For every `3 ≤ n`, the group `gammaGroup n 3` has cardinality `n`. -/
theorem card_gammaGroup_three {n : ℕ} (hn : 3 ≤ n) : Fintype.card (gammaGroup n 3) = n := by
  rw [card_subgroup_eq_of_eq (gammaGroup_three hn), card_cyclicShiftGroup (by omega)]

/-- For `2 ≤ t ≤ n - 2` with `t % 4 = 2`, `gammaGroup n t` has cardinality `1`. -/
theorem card_gammaGroup_of_mod_four_eq_two {n t : ℕ} (ht1 : 2 ≤ t) (ht2 : t ≤ n - 2)
    (hmod : t % 4 = 2) : Fintype.card (gammaGroup n t) = 1 := by
  rw [← Nat.card_eq_fintype_card, gammaGroup_eq_bot_of_mod_four_eq_two ht1 ht2 hmod,
    Subgroup.card_bot]

/-- For `2 ≤ t ≤ n - 2` with `t % 4 = 3`, `gammaGroup n t` has cardinality `n`. -/
theorem card_gammaGroup_of_mod_four_eq_three {n t : ℕ} (ht1 : 2 ≤ t) (ht2 : t ≤ n - 2)
    (hmod : t % 4 = 3) : Fintype.card (gammaGroup n t) = n := by
  rw [card_subgroup_eq_of_eq (gammaGroup_eq_cyclicShiftGroup_of_mod_four_eq_three ht1 ht2 hmod),
    card_cyclicShiftGroup (by omega)]

/-- For `2 ≤ t ≤ n - 2` with `t % 4 = 0`, `gammaGroup n t` has cardinality `2`. -/
theorem card_gammaGroup_of_mod_four_eq_zero {n t : ℕ} (ht1 : 2 ≤ t) (ht2 : t ≤ n - 2)
    (hmod : t % 4 = 0) : Fintype.card (gammaGroup n t) = 2 := by
  rw [card_subgroup_eq_of_eq (gammaGroup_eq_rhoGroup_of_mod_four_eq_zero ht1 ht2 hmod),
    card_rhoGroup (by omega)]

/-- For `2 ≤ t ≤ n - 2` with `t % 4 = 1`, `gammaGroup n t` has cardinality `2 * n`. -/
theorem card_gammaGroup_of_mod_four_eq_one {n t : ℕ} (ht1 : 2 ≤ t) (ht2 : t ≤ n - 2)
    (hmod : t % 4 = 1) : Fintype.card (gammaGroup n t) = 2 * n := by
  rw [card_subgroup_eq_of_eq (gammaGroup_eq_dihedralPermGroup_of_mod_four_eq_one ht1 ht2 hmod),
    card_dihedralPermGroup (by omega)]

/-- Cardinality table for `gammaGroup 11 t` across all values `t = 2, ..., 11`. -/
theorem card_gammaGroup_eleven_table :
    Fintype.card (gammaGroup 11 2) = 1 ∧
    Fintype.card (gammaGroup 11 3) = 11 ∧
    Fintype.card (gammaGroup 11 4) = 2 ∧
    Fintype.card (gammaGroup 11 5) = 22 ∧
    Fintype.card (gammaGroup 11 6) = 1 ∧
    Fintype.card (gammaGroup 11 7) = 11 ∧
    Fintype.card (gammaGroup 11 8) = 2 ∧
    Fintype.card (gammaGroup 11 9) = 22 ∧
    Fintype.card (gammaGroup 11 10) = 43200 ∧
    Fintype.card (gammaGroup 11 11) = 19958400 := by
  refine ⟨card_gammaGroup_two 11, card_gammaGroup_three (by decide),
    card_gammaGroup_of_mod_four_eq_zero (by decide) (by decide) rfl,
    card_gammaGroup_of_mod_four_eq_one (by decide) (by decide) rfl,
    card_gammaGroup_of_mod_four_eq_two (by decide) (by decide) rfl,
    card_gammaGroup_of_mod_four_eq_three (by decide) (by decide) rfl,
    card_gammaGroup_of_mod_four_eq_zero (by decide) (by decide) rfl,
    card_gammaGroup_of_mod_four_eq_one (by decide) (by decide) rfl, ?_, ?_⟩
  · have h10 := two_mul_card_gammaGroup_sub_one_odd (k := 5) (by decide)
    rw [show 2 * 5 + 1 = 11 from rfl, show 2 * 5 = 10 from rfl, show 5 + 1 = 6 from rfl] at h10
    have h5 : (5 : ℕ).factorial = 120 := by decide
    have h6 : (6 : ℕ).factorial = 720 := by rw [Nat.factorial_succ 5, h5]
    rw [h5, h6] at h10
    omega
  · have h11 := two_mul_card_gammaGroup_self (n := 11) (by decide)
    have h5 : (5 : ℕ).factorial = 120 := by decide
    have hfac : (11 : ℕ).factorial = 39916800 := by
      rw [Nat.factorial_succ 10, Nat.factorial_succ 9, Nat.factorial_succ 8,
        Nat.factorial_succ 7, Nat.factorial_succ 6, Nat.factorial_succ 5, h5]
    omega

/-! ### Section 8: Generator membership in $A_n$ and $\Gamma_n^{n-1}$ -/

/-- For `2 ≤ n`, the cyclic shift `sigmaPerm n` belongs to `alternatingGroup (Fin n)` if and only
if `n` is odd. -/
theorem sigmaPerm_mem_alternatingGroup_iff {n : ℕ} (hn : 2 ≤ n) :
    sigmaPerm n ∈ alternatingGroup (Fin n) ↔ Odd n := by
  rw [← gammaGroup_self, sigmaPerm_mem_gammaGroup_iff hn le_rfl]

/-- For every `n`, the reversal `rhoPerm n` belongs to `alternatingGroup (Fin n)` if and only if
`n % 4 = 0` or `n % 4 = 1`. -/
theorem rhoPerm_mem_alternatingGroup_iff (n : ℕ) :
    rhoPerm n ∈ alternatingGroup (Fin n) ↔ n % 4 = 0 ∨ n % 4 = 1 := by
  rw [← gammaGroup_self, rhoPerm_mem_gammaGroup_iff le_rfl]

/-- For `3 ≤ n`, the cyclic shift `sigmaPerm n` belongs to `gammaGroup n (n - 1)` if and only if
`n` is even. -/
theorem sigmaPerm_mem_gammaGroup_sub_one_iff {n : ℕ} (hn : 3 ≤ n) :
    sigmaPerm n ∈ gammaGroup n (n - 1) ↔ Even n := by
  rw [sigmaPerm_mem_gammaGroup_iff (by omega) (by omega), Nat.odd_iff, Nat.even_iff]
  omega

/-- For `1 ≤ n`, the reversal `rhoPerm n` belongs to `gammaGroup n (n - 1)` if and only if
`n % 4 = 1` or `n % 4 = 2`. -/
theorem rhoPerm_mem_gammaGroup_sub_one_iff {n : ℕ} (hn : 1 ≤ n) :
    rhoPerm n ∈ gammaGroup n (n - 1) ↔ n % 4 = 1 ∨ n % 4 = 2 := by
  rw [rhoPerm_mem_gammaGroup_iff (by omega)]
  omega

/-! ### Section 8: Counterexample to literal `ginclusion` and sharp inclusion characterizations -/

private theorem card_gammaGroup_lt_card_gammaGroup_sub_one {n q : ℕ}
    (hq1 : 2 ≤ q) (hq2 : q ≤ n - 2) :
    Fintype.card (gammaGroup n q) < Fintype.card (gammaGroup n (n - 1)) := by
  by_cases hn6 : 6 ≤ n
  · have hqle : Fintype.card (gammaGroup n q) ≤ 2 * n := by
      calc Fintype.card (gammaGroup n q) ≤ Fintype.card (dihedralPermGroup n) :=
            card_le_of_subgroup_le (gammaGroup_le_dihedralPermGroup hq1 hq2)
        _ = 2 * n := card_dihedralPermGroup (by omega)
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have h2k : k + k = 2 * k := by omega
      rw [h2k] at hqle ⊢
      have hcard := card_gammaGroup_sub_one_even (k := k) (by omega)
      have hlt := four_mul_lt_sq_factorial (k := k) (by omega)
      omega
    · have hcard := two_mul_card_gammaGroup_sub_one_odd (k := k) (by omega)
      rw [Nat.add_sub_cancel]
      have hlt := four_mul_odd_lt_mul_factorial (k := k) (by omega)
      omega
  · rcases (by omega : n = 4 ∨ n = 5) with rfl | rfl
    · have hq : q = 2 := by omega
      subst hq
      have h4 := card_gammaGroup_sub_one_even (k := 2) le_rfl
      rw [show 2 * 2 = 4 from rfl] at h4
      rw [card_gammaGroup_two]
      have hfac : (2 : ℕ).factorial ^ 2 = 4 := by decide
      omega
    · have h5 := two_mul_card_gammaGroup_sub_one_odd (k := 2) (by decide)
      rw [show 2 * 2 + 1 = 5 from rfl, show 2 * 2 = 4 from rfl, show 2 + 1 = 3 from rfl] at h5
      rw [show 5 - 1 = 4 from rfl]
      have hfac : (2 : ℕ).factorial * (3 : ℕ).factorial = 12 := by decide
      rcases (by omega : q = 2 ∨ q = 3) with rfl | rfl
      · rw [card_gammaGroup_two]; omega
      · rw [card_gammaGroup_three (by decide)]; omega

private theorem card_gammaGroup_lt_card_gammaGroup_self {n q : ℕ}
    (hq1 : 2 ≤ q) (hqlt : q < n) :
    Fintype.card (gammaGroup n q) < Fintype.card (gammaGroup n n) := by
  by_cases hqsub : q ≤ n - 2
  · by_cases hn5 : 5 ≤ n
    · have hqle : Fintype.card (gammaGroup n q) ≤ 2 * n := by
        calc Fintype.card (gammaGroup n q) ≤ Fintype.card (dihedralPermGroup n) :=
              card_le_of_subgroup_le (gammaGroup_le_dihedralPermGroup hq1 hqsub)
          _ = 2 * n := card_dihedralPermGroup (by omega)
      have hself := two_mul_card_gammaGroup_self (n := n) (by omega)
      have hlt := four_mul_lt_factorial hn5
      omega
    · have hn4 : n = 4 := by omega
      have hq2 : q = 2 := by omega
      subst hn4; subst hq2
      have hself := two_mul_card_gammaGroup_self (n := 4) (by decide)
      have hfac : (4 : ℕ).factorial = 24 := by decide
      rw [card_gammaGroup_two]
      omega
  · have hqeq : q = n - 1 := by omega
    subst hqeq
    have hsub := two_mul_card_gammaGroup_sub_one (n := n) (by omega)
    have hself := two_mul_card_gammaGroup_self (n := n) (by omega)
    have hlt := card_parityAlternatingGroup_lt_factorial (n := n) (by omega)
    omega

private theorem gammaGroup_le_of_le_sub_two_iff {n p q : ℕ}
    (hp1 : 2 ≤ p) (hp2 : p ≤ n - 2) (hq1 : 2 ≤ q) (hq2 : q ≤ n) :
    gammaGroup n p ≤ gammaGroup n q ↔ p % 4 = 2 ∨ q % 4 = 1 ∨ p % 4 = q % 4 := by
  rcases (by omega : p % 4 = 0 ∨ p % 4 = 1 ∨ p % 4 = 2 ∨ p % 4 = 3) with h0 | h1 | h2 | h3
  · rw [gammaGroup_eq_rhoGroup_of_mod_four_eq_zero hp1 hp2 h0, rhoGroup_def,
      Subgroup.closure_le, Set.singleton_subset_iff, SetLike.mem_coe,
      rhoPerm_mem_gammaGroup_iff hq2, h0]
    omega
  · rw [gammaGroup_eq_dihedralPermGroup_of_mod_four_eq_one hp1 hp2 h1, dihedralPermGroup_def,
      Subgroup.closure_le]
    have hiff : ({sigmaPerm n, rhoPerm n} : Set (Equiv.Perm (Fin n))) ⊆ gammaGroup n q ↔
        sigmaPerm n ∈ gammaGroup n q ∧ rhoPerm n ∈ gammaGroup n q := by
      simp [Set.insert_subset_iff]
    rw [hiff, sigmaPerm_mem_gammaGroup_iff hq1 hq2, rhoPerm_mem_gammaGroup_iff hq2,
      Nat.odd_iff, h1]
    omega
  · rw [gammaGroup_eq_bot_of_mod_four_eq_two hp1 hp2 h2, h2]
    simp
  · rw [gammaGroup_eq_cyclicShiftGroup_of_mod_four_eq_three hp1 hp2 h3,
      cyclicShiftGroup_eq_closure, Subgroup.closure_le, Set.singleton_subset_iff,
      SetLike.mem_coe, sigmaPerm_mem_gammaGroup_iff hq1 hq2, Nat.odd_iff, h3]
    omega

/-- At `(n, p, q) = (6, 6, 2)`, `gammaGroup 6 6` is not contained in `gammaGroup 6 2` even though
`6 % 4 = 2`. -/
theorem not_gammaGroup_six_six_le_two : ¬ gammaGroup 6 6 ≤ gammaGroup 6 2 := by
  intro hle
  have hcard := card_le_of_subgroup_le hle
  have hlt := card_gammaGroup_lt_card_gammaGroup_self (n := 6) (q := 2) (by decide) (by decide)
  omega

/-- Refutation of the unrestricted modulo-`4` inclusion biconditional for `gammaGroup`: at
`(n, p, q) = (6, 6, 2)`, all standing hypotheses `0 < n` and `2 ≤ p, q ≤ n` hold and `p % 4 = 2`,
yet `gammaGroup 6 6` is not contained in `gammaGroup 6 2`. -/
theorem disproof_literal_ginclusion :
    ¬ ∀ (n p q : ℕ), 0 < n → 2 ≤ p → p ≤ n → 2 ≤ q → q ≤ n →
      (gammaGroup n p ≤ gammaGroup n q ↔ p % 4 = 2 ∨ q % 4 = 1 ∨ p % 4 = q % 4) := by
  intro hall
  have h6 := hall 6 6 2 (by decide) (by decide) le_rfl le_rfl (by decide)
  exact not_gammaGroup_six_six_le_two (h6.mpr (Or.inl rfl))

/-- Exact characterization of subgroup inclusions `gammaGroup n p ≤ gammaGroup n q` across all
`2 ≤ p, q ≤ n`: containment holds if and only if `p ≤ q ∨ p ≤ n - 2` and
`p % 4 = 2 ∨ q % 4 = 1 ∨ p % 4 = q % 4`. -/
theorem gammaGroup_le_gammaGroup_iff {n p q : ℕ}
    (hp1 : 2 ≤ p) (hp2 : p ≤ n) (hq1 : 2 ≤ q) (hq2 : q ≤ n) :
    gammaGroup n p ≤ gammaGroup n q ↔
      (p ≤ q ∨ p ≤ n - 2) ∧ (p % 4 = 2 ∨ q % 4 = 1 ∨ p % 4 = q % 4) := by
  by_cases hpsub : p ≤ n - 2
  · rw [gammaGroup_le_of_le_sub_two_iff hp1 hpsub hq1 hq2]
    simp [hpsub]
  · rcases (by omega : p = n - 1 ∨ p = n) with hpeq | hpeq
    · rw [hpeq]
      rcases lt_trichotomy q (n - 1) with hqlt | hqeq | hqgt
      · have hnotle : ¬ gammaGroup n (n - 1) ≤ gammaGroup n q := fun hle => by
          have hcard := card_le_of_subgroup_le hle
          have hlt := card_gammaGroup_lt_card_gammaGroup_sub_one (n := n) hq1 (by omega)
          omega
        exact iff_of_false hnotle (by omega)
      · rw [hqeq]; simp
      · have hqeq : q = n := by omega
        rw [hqeq]
        have hcond : ((n - 1) % 4 = 2 ∨ n % 4 = 1 ∨ (n - 1) % 4 = n % 4) ↔ Odd n := by
          rw [Nat.odd_iff]; omega
        have hside : n - 1 ≤ n ∨ n - 1 ≤ n - 2 := Or.inl (Nat.sub_le n 1)
        simp only [hside, true_and, hcond]
        constructor
        · intro hle
          by_contra hnotodd
          rw [Nat.not_odd_iff_even] at hnotodd
          exact not_gammaGroup_sub_one_le_self_of_even hnotodd (by omega) hle
        · exact gammaGroup_sub_one_le_self_of_odd
    · rw [hpeq]
      rcases eq_or_lt_of_le hq2 with hqeq | hqlt
      · rw [hqeq]; simp
      · have hnotle : ¬ gammaGroup n n ≤ gammaGroup n q := fun hle => by
          have hcard := card_le_of_subgroup_le hle
          have hlt := card_gammaGroup_lt_card_gammaGroup_self hq1 hqlt
          omega
        exact iff_of_false hnotle (by omega)

/-- Sharp subgroup-inclusion characterization for `2 ≤ p ≤ q ≤ n`: `gammaGroup n p ≤ gammaGroup n q`
holds if and only if `p % 4 = 2`, `q % 4 = 1`, or `p % 4 = q % 4`. -/
theorem gammaGroup_le_gammaGroup_iff_of_le {n p q : ℕ}
    (hp : 2 ≤ p) (hpq : p ≤ q) (hq : q ≤ n) :
    gammaGroup n p ≤ gammaGroup n q ↔ p % 4 = 2 ∨ q % 4 = 1 ∨ p % 4 = q % 4 := by
  rw [gammaGroup_le_gammaGroup_iff hp (hpq.trans hq) (hp.trans hpq) hq]
  simp [hpq]

end Papers.arxiv_2402_05777
