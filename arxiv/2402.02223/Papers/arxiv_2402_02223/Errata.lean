module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andrzej Dudek, Jarosław Grytczuk, Andrzej Ruciński, "Largest bipartite sub-matchings of a random
ordered matching or a problem with socks", arXiv:2402.02223v1, https://arxiv.org/abs/2402.02223.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2402_02223.Sockuence

/-!
# Proof-Step Discrepancy and Sharp Characterization for `y(M) = n - 1`

Formalizes the counterexamples and sharp characterization corresponding to the proof of the
`y(M) = n - 1` case in Andrzej Dudek, Jarosław Grytczuk, and Andrzej Ruciński,
*Largest bipartite sub-matchings of a random ordered matching or a problem with socks*
(`arXiv:2402.02223v1`, `main.tex`).

In that proof, the text states:
> We have `y(M) = n - 1` if and only if there is exactly one edge `e ∈ M` with both ends in `[n]`,
> that is, `e ⊂ [n]`.

While the stated enumeration formula `s_{n-1}(n) = (n - 1)^2 (n - 1)!` holds for all `n ≥ 1`,
the `⇐` direction of the equivalence asserted in the proof holds only for `n ≤ 2` and fails
for every `n ≥ 3`. For instance, at `n = 3`, the matching `{{0, 1}, {2, 3}, {4, 5}}` (`AABBCC`,
0-indexed) has a unique edge `{0, 1} ⊆ {0, 1, 2}` inside `[3]` yet has sock number `1 ≠ 2`.
More generally, for every `n ≥ 3`, the matching pairing `0 ↔ 1`, `j ↔ n - 2 + j` for
`2 ≤ j < n`, and `2 * n - 2 ↔ 2 * n - 1` has a unique edge `{0, 1}` inside `[n]` while having
sock number `n - 2 ≠ n - 1`.

Conversely, the `⇒` direction holds for all `n ≥ 2`: if `y(M) = n - 1`, then there is indeed a
unique edge `e ∈ M` with `e ⊆ [n]`. The sharp characterization for `n ≥ 2` adds the requirement
that either no edge lies inside `[n - 1]` (so `x_{n-1}(M) = n - 1`) or no edge lies inside
`[2n] \ [n + 1]` (so `x_{n+1}(M) = n - 1`), matching the two counting cases actually executed in
the remainder of the proof.

## Main declarations

- `Papers.arxiv_2402_02223.OrderedMatching.counterexampleM3`,
  `Papers.arxiv_2402_02223.OrderedMatching.counterexampleM3_parts`,
  `Papers.arxiv_2402_02223.OrderedMatching.counterexampleM3_unique_prefix_edge`,
  `Papers.arxiv_2402_02223.OrderedMatching.counterexampleM3_sockNumber_ne`: concrete `n = 3`
  counterexample `AABBCC`.
- `Papers.arxiv_2402_02223.OrderedMatching.counterexampleFamily`,
  `Papers.arxiv_2402_02223.OrderedMatching.counterexampleFamily_card_prefix_edges`,
  `Papers.arxiv_2402_02223.OrderedMatching.counterexampleFamily_sockNumber`,
  `Papers.arxiv_2402_02223.OrderedMatching.counterexampleFamily_sockNumber_ne`: general `n ≥ 3`
  counterexample family with a unique edge in `[n]` and sock number `n - 2`.
- `Papers.arxiv_2402_02223.OrderedMatching.exists_unique_prefix_edge_of_sockNumber_eq_pred`:
  the valid `⇒` direction for `2 ≤ n`.
- `Papers.arxiv_2402_02223.OrderedMatching.sockNumber_eq_pred_iff`: sharp sockuence
  characterization of `y(M) = n - 1` for `2 ≤ n`.
- `Papers.arxiv_2402_02223.OrderedMatching.sockNumber_eq_pred_iff_prefix_edges`: sharp
  edge-level characterization of `y(M) = n - 1` for `2 ≤ n`.

## Source correspondence

- `main.tex`:
  - Proposition 3.3 (`\label{k=n-1}`, lines 573–581), proof sentence on line 579.

## Formalization Notes

- Statement discrepancy in the proof of the `y(M) = n - 1` characterization (`arXiv:2402.02223v1`):
  the asserted equivalence between `y(M) = n - 1` and having a unique edge `e ⊆ [n]` holds in the
  `⇒` direction for `n ≥ 2`, but fails in the `⇐` direction for all `n ≥ 3` (refuted by
  `counterexampleM3` and `counterexampleFamily`). Adding the condition that either `[n - 1]` or
  `[2n] \ [n + 1]` contains no edge gives the exact equivalence (`sockNumber_eq_pred_iff` and
  `sockNumber_eq_pred_iff_prefix_edges`).
-/

public section

namespace Papers.arxiv_2402_02223

open Finset

namespace OrderedMatching

/-! ### 1. Concrete `n = 3` Counterexample (`AABBCC`) -/

section ConcreteCounterexample

private lemma sockuence_eq_card_filter_lt {r n : ℕ} (M : OrderedMatching r n) :
    M.sockuence = fun k ↦
      min k (r * n) -
        r * #(M.parts.filter (fun e ↦ ∀ x : Fin (r * n), x ∈ e → (x : ℕ) < k)) := by
  funext k
  have hflt : M.parts.filter (· ⊆ prefixFinset (r * n) k) =
      M.parts.filter (fun e ↦ ∀ x : Fin (r * n), x ∈ e → (x : ℕ) < k) := by
    ext e
    simp [Finset.subset_iff, mem_prefixFinset]
  rw [sockuence_eq_sub_mul_card_subset, hflt]

/-- Concrete `n = 3` counterexample `{{0, 1}, {2, 3}, {4, 5}}` (`AABBCC`, 0-indexed), which has a
unique edge inside `{0, 1, 2}` yet sock number `1 ≠ 3 - 1`. -/
def counterexampleM3 : OrderedMatching 2 3 where
  toFinpartition :=
    { parts := {{0, 1}, {2, 3}, {4, 5}}
      supIndep := Finset.supIndep_iff_pairwiseDisjoint.mpr fun e₁ he₁ e₂ he₂ hne ↦ by
        have hd : ∀ a ∈ ({{0, 1}, {2, 3}, {4, 5}} : Finset (Finset (Fin 6))),
            ∀ b ∈ ({{0, 1}, {2, 3}, {4, 5}} : Finset (Finset (Fin 6))),
              a ≠ b → Disjoint a b := by decide
        exact hd e₁ (Finset.mem_coe.mp he₁) e₂ (Finset.mem_coe.mp he₂) hne
      sup_parts := by decide
      bot_notMem := by decide }
  card_part := by decide

/-- The edge set of `counterexampleM3` is `{{0, 1}, {2, 3}, {4, 5}}`. -/
theorem counterexampleM3_parts :
    counterexampleM3.parts = {{0, 1}, {2, 3}, {4, 5}} := by
  rw [parts_def]
  rfl

/-- `counterexampleM3` has a unique edge `{0, 1}` contained in `prefixFinset (2 * 3) 3`. -/
theorem counterexampleM3_unique_prefix_edge :
    #(counterexampleM3.parts.filter (· ⊆ prefixFinset (2 * 3) 3)) = 1 := by
  have hflt : counterexampleM3.parts.filter (· ⊆ prefixFinset (2 * 3) 3) =
      counterexampleM3.parts.filter (fun e ↦ ∀ x : Fin (2 * 3), x ∈ e → (x : ℕ) < 3) := by
    ext e
    simp [Finset.subset_iff, mem_prefixFinset]
  rw [hflt, counterexampleM3_parts]
  decide

/-- `counterexampleM3` has sock number `1`, hence different from `3 - 1`. -/
theorem counterexampleM3_sockNumber_ne :
    counterexampleM3.sockNumber = 1 ∧ counterexampleM3.sockNumber ≠ 3 - 1 := by
  have hs : counterexampleM3.sockNumber = 1 := by
    rw [sockNumber_def, sockuence_eq_card_filter_lt, counterexampleM3_parts]
    decide
  exact ⟨hs, by omega⟩

end ConcreteCounterexample

/-! ### 2. General `n ≥ 3` Counterexample Family -/

section CounterexampleFamily

private def counterexampleFun (n : ℕ) (hn : 3 ≤ n) (x : Fin (2 * n)) : Fin (2 * n) :=
  if hx1 : (x : ℕ) < 2 then
    ⟨1 - x.1, by omega⟩
  else if hx2 : (x : ℕ) < n then
    ⟨n - 2 + x.1, by omega⟩
  else if hx3 : (x : ℕ) < 2 * n - 2 then
    ⟨x.1 - (n - 2), by omega⟩
  else
    ⟨4 * n - 3 - x.1, by omega⟩

private lemma counterexampleFun_val (n : ℕ) (hn : 3 ≤ n) (x : Fin (2 * n)) :
    (counterexampleFun n hn x : ℕ) =
      if (x : ℕ) < 2 then 1 - x.1
      else if (x : ℕ) < n then n - 2 + x.1
      else if (x : ℕ) < 2 * n - 2 then x.1 - (n - 2)
      else 4 * n - 3 - x.1 := by
  unfold counterexampleFun
  split_ifs <;> rfl

private lemma counterexampleFun_involutive (n : ℕ) (hn : 3 ≤ n) :
    Function.Involutive (counterexampleFun n hn) := by
  intro x
  ext
  simp only [counterexampleFun_val]
  split_ifs <;> omega

private lemma counterexampleFun_ne (n : ℕ) (hn : 3 ≤ n) (x : Fin (2 * n)) :
    counterexampleFun n hn x ≠ x := by
  intro h
  have hv := congrArg Fin.val h
  simp only [counterexampleFun_val] at hv
  split_ifs at hv <;> omega

/-- For every `n ≥ 3`, an explicit ordered `2`-matching on `Fin (2 * n)` matching `0 ↔ 1`,
`j ↔ n - 2 + j` for `2 ≤ j < n`, and `2 * n - 2 ↔ 2 * n - 1`. It has a unique edge inside `[n]`
yet sock number `n - 2 ≠ n - 1`. -/
def counterexampleFamily (n : ℕ) (hn : 3 ≤ n) : OrderedMatching 2 n :=
  (equivPerfectMatching n).symm
    (TauCeti.PerfectMatching.ofInvolutive (counterexampleFun_involutive n hn)
      (counterexampleFun_ne n hn))

private lemma counterexampleFamily_partner_eq (n : ℕ) (hn : 3 ≤ n) (x : Fin (2 * n)) :
    (counterexampleFamily n hn).partner x = counterexampleFun n hn x := by
  dsimp only [counterexampleFamily]
  rw [partner_equivPerfectMatching_symm, TauCeti.PerfectMatching.ofInvolutive_apply]

/-- In `counterexampleFamily n hn`, `0` is paired with `1`. -/
theorem counterexampleFamily_partner_zero (n : ℕ) (hn : 3 ≤ n) :
    (counterexampleFamily n hn).partner ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
  rw [counterexampleFamily_partner_eq]
  ext
  simp [counterexampleFun]

/-- In `counterexampleFamily n hn`, each `j` with `2 ≤ j < n` is paired with `n - 2 + j`. -/
theorem counterexampleFamily_partner_mid (n : ℕ) (hn : 3 ≤ n) {j : ℕ} (hj1 : 2 ≤ j)
    (hj2 : j < n) :
    (counterexampleFamily n hn).partner ⟨j, by omega⟩ = ⟨n - 2 + j, by omega⟩ := by
  rw [counterexampleFamily_partner_eq]
  ext
  have hnot : ¬ j < 2 := by omega
  simp [counterexampleFun, hnot, hj2]

/-- In `counterexampleFamily n hn`, `2 * n - 2` is paired with `2 * n - 1`. -/
theorem counterexampleFamily_partner_last (n : ℕ) (hn : 3 ≤ n) :
    (counterexampleFamily n hn).partner ⟨2 * n - 2, by omega⟩ = ⟨2 * n - 1, by omega⟩ := by
  rw [counterexampleFamily_partner_eq]
  ext
  have h1 : ¬ 2 * n - 2 < 2 := by omega
  have h2 : ¬ 2 * n - 2 < n := by omega
  have h3 : ¬ 2 * n - 2 < 2 * n - 2 := by omega
  simp only [counterexampleFun, h1, ↓reduceDIte, h2, h3]
  omega

/-- The `n = 3` instance of `counterexampleFamily` coincides with `counterexampleM3`. -/
theorem counterexampleM3_eq_counterexampleFamily :
    counterexampleM3 = counterexampleFamily 3 (by omega) := by
  apply toFinpartition_injective
  apply Finpartition.ext
  ext e
  change e ∈ counterexampleM3.parts ↔ e ∈ (counterexampleFamily 3 (by omega)).parts
  rw [counterexampleM3_parts, mem_parts_two_iff]
  constructor
  · intro he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · refine ⟨0, ?_⟩
      simpa using congrArg (fun b ↦ ({(0 : Fin 6), b} : Finset (Fin 6)))
        (counterexampleFamily_partner_zero 3 (by omega)).symm
    · refine ⟨2, ?_⟩
      simpa using congrArg (fun b ↦ ({(2 : Fin 6), b} : Finset (Fin 6)))
        (counterexampleFamily_partner_mid 3 (by omega) (j := 2) (by omega) (by omega)).symm
    · refine ⟨4, ?_⟩
      simpa using congrArg (fun b ↦ ({(4 : Fin 6), b} : Finset (Fin 6)))
        (counterexampleFamily_partner_last 3 (by omega)).symm
  · rintro ⟨a, rfl⟩
    rw [counterexampleFamily_partner_eq]
    fin_cases a <;> decide

/-- For every `n ≥ 3`, `counterexampleFamily n hn` has a unique edge `{0, 1}` contained in
`prefixFinset (2 * n) n`. -/
theorem counterexampleFamily_card_prefix_edges (n : ℕ) (hn : 3 ≤ n) :
    #((counterexampleFamily n hn).parts.filter (· ⊆ prefixFinset (2 * n) n)) = 1 := by
  let M := counterexampleFamily n hn
  let e0 : Finset (Fin (2 * n)) := {⟨0, by omega⟩, ⟨1, by omega⟩}
  have heq : M.parts.filter (· ⊆ prefixFinset (2 * n) n) = {e0} := by
    ext e
    rw [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨heM, heSub⟩
      obtain ⟨a, rfl⟩ := M.mem_parts_two_iff.mp heM
      have ha_lt : (a : ℕ) < n := mem_prefixFinset.mp (heSub (by simp))
      have hpa_lt : (M.partner a : ℕ) < n := mem_prefixFinset.mp (heSub (by simp))
      by_cases ha2 : (a : ℕ) < 2
      · have ha01 : (a : ℕ) = 0 ∨ (a : ℕ) = 1 := by omega
        rcases ha01 with ha0 | ha1
        · have ha0' : a = ⟨0, by omega⟩ := Fin.ext ha0
          have hpa : M.partner a = ⟨1, by omega⟩ := by
            rw [ha0']; exact counterexampleFamily_partner_zero n hn
          rw [hpa, ha0']
        · have ha1' : a = ⟨1, by omega⟩ := Fin.ext ha1
          have hpa : M.partner a = ⟨0, by omega⟩ := by
            rw [ha1']
            exact M.partner_eq_comm.mp (counterexampleFamily_partner_zero n hn)
          rw [hpa, ha1', Finset.pair_comm]
      · have hval : (M.partner a : ℕ) = n - 2 + a.1 := by
          rw [counterexampleFamily_partner_eq, counterexampleFun_val]
          split_ifs; omega
        omega
    · rintro rfl
      refine ⟨M.mem_parts_two_iff.mpr ⟨⟨0, by omega⟩, ?_⟩, ?_⟩
      · rw [counterexampleFamily_partner_zero n hn]
      · intro x hx
        simp only [e0, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> exact mem_prefixFinset.mpr (by dsimp; omega)
  rw [heq, Finset.card_singleton]

/-- For every `n ≥ 3`, `counterexampleFamily n hn` has sock number `n - 2`. -/
theorem counterexampleFamily_sockNumber (n : ℕ) (hn : 3 ≤ n) :
    (counterexampleFamily n hn).sockNumber = n - 2 := by
  let M := counterexampleFamily n hn
  have hxn : M.sockuence n = n - 2 := by
    rw [M.sockuence_eq_sub_mul_card_subset n, min_eq_left (by omega),
      counterexampleFamily_card_prefix_edges n hn]
  have hle : n - 2 ≤ M.sockNumber := hxn ▸ M.sockuence_le_sockNumber n
  have hge : M.sockNumber ≤ n - 2 := by
    rw [sockNumber_def]
    refine Finset.sup_le fun k _ ↦ ?_
    by_cases hk_low : k ≤ n - 2
    · exact (M.sockuence_le_min (by omega) k).trans ((min_le_left _ _).trans hk_low)
    · by_cases hk_high : n + 2 ≤ k
      · have hmin := (M.sockuence_le_min (by omega) k).trans (min_le_right _ _)
        omega
      · have hk_cases : k = n - 1 ∨ k = n ∨ k = n + 1 := by omega
        rcases hk_cases with rfl | rfl | rfl
        · let e0 : Finset (Fin (2 * n)) := {⟨0, by omega⟩, ⟨1, by omega⟩}
          have he0 : e0 ∈ M.parts.filter (· ⊆ prefixFinset (2 * n) (n - 1)) := by
            refine Finset.mem_filter.mpr ⟨M.mem_parts_two_iff.mpr ⟨⟨0, by omega⟩, ?_⟩, ?_⟩
            · rw [counterexampleFamily_partner_zero n hn]
            · intro x hx
              simp only [e0, Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> exact mem_prefixFinset.mpr (by dsimp; omega)
          have hcard1 : 1 ≤ #(M.parts.filter (· ⊆ prefixFinset (2 * n) (n - 1))) :=
            Finset.card_pos.mpr ⟨e0, he0⟩
          rw [M.sockuence_eq_sub_mul_card_subset (n - 1), min_eq_left (by omega)]
          omega
        · exact hxn.le
        · let e0 : Finset (Fin (2 * n)) := {⟨0, by omega⟩, ⟨1, by omega⟩}
          let e1 : Finset (Fin (2 * n)) := {⟨2, by omega⟩, ⟨n, by omega⟩}
          have he0 : e0 ∈ M.parts.filter (· ⊆ prefixFinset (2 * n) (n + 1)) := by
            refine Finset.mem_filter.mpr ⟨M.mem_parts_two_iff.mpr ⟨⟨0, by omega⟩, ?_⟩, ?_⟩
            · rw [counterexampleFamily_partner_zero n hn]
            · intro x hx
              simp only [e0, Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> exact mem_prefixFinset.mpr (by dsimp; omega)
          have he1 : e1 ∈ M.parts.filter (· ⊆ prefixFinset (2 * n) (n + 1)) := by
            refine Finset.mem_filter.mpr ⟨M.mem_parts_two_iff.mpr ⟨⟨2, by omega⟩, ?_⟩, ?_⟩
            · have hm := counterexampleFamily_partner_mid n hn (j := 2) (by omega) (by omega)
              have hne : (⟨n - 2 + 2, by omega⟩ : Fin (2 * n)) = ⟨n, by omega⟩ :=
                Fin.ext (by dsimp; omega)
              rw [hm, hne]
            · intro x hx
              simp only [e1, Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> exact mem_prefixFinset.mpr (by dsimp; omega)
          have hne01 : e0 ≠ e1 := by
            intro h
            have hmem : (⟨0, by omega⟩ : Fin (2 * n)) ∈ e1 := h ▸ (by simp [e0])
            simp only [e1, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hmem
            omega
          have hsub : {e0, e1} ⊆ M.parts.filter (· ⊆ prefixFinset (2 * n) (n + 1)) := by
            intro e he
            simp only [Finset.mem_insert, Finset.mem_singleton] at he
            rcases he with rfl | rfl <;> assumption
          have hcard2 : 2 ≤ #(M.parts.filter (· ⊆ prefixFinset (2 * n) (n + 1))) := by
            calc 2 = #({e0, e1} : Finset (Finset (Fin (2 * n)))) := (Finset.card_pair hne01).symm
              _ ≤ #(M.parts.filter (· ⊆ prefixFinset (2 * n) (n + 1))) :=
                  Finset.card_le_card hsub
          rw [M.sockuence_eq_sub_mul_card_subset (n + 1), min_eq_left (by omega)]
          omega
  exact le_antisymm hge hle

/-- For every `n ≥ 3`, `counterexampleFamily n hn` has sock number different from `n - 1`. -/
theorem counterexampleFamily_sockNumber_ne (n : ℕ) (hn : 3 ≤ n) :
    (counterexampleFamily n hn).sockNumber ≠ n - 1 := by
  rw [counterexampleFamily_sockNumber n hn]
  omega

end CounterexampleFamily

/-! ### 3. Valid `⇒` Direction and Sharp Characterization (`2 ≤ n`) -/

section SharpCharacterization

private lemma two_mul_card_filter_subset_le {n : ℕ} (M : OrderedMatching 2 n) (k : ℕ) :
    2 * #(M.parts.filter (· ⊆ prefixFinset (2 * n) k)) ≤ min k (2 * n) := by
  have hdisj : (M.parts.filter (· ⊆ prefixFinset (2 * n) k) :
      Set (Finset (Fin (2 * n)))).PairwiseDisjoint id := fun e₁ he₁ e₂ he₂ hne ↦ by
    have h1 : e₁ ∈ M.toFinpartition.parts := by
      rw [← parts_def]
      exact (Finset.mem_filter.mp (Finset.mem_coe.mp he₁)).1
    have h2 : e₂ ∈ M.toFinpartition.parts := by
      rw [← parts_def]
      exact (Finset.mem_filter.mp (Finset.mem_coe.mp he₂)).1
    exact M.toFinpartition.disjoint h1 h2 hne
  have hsum : 2 * #(M.parts.filter (· ⊆ prefixFinset (2 * n) k)) =
      #((M.parts.filter (· ⊆ prefixFinset (2 * n) k)).biUnion id) := by
    rw [Finset.card_biUnion hdisj]
    simp only [id_eq]
    rw [Finset.sum_congr rfl fun e he ↦ M.card_mem_parts (Finset.mem_filter.mp he).1]
    rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hsub : (M.parts.filter (· ⊆ prefixFinset (2 * n) k)).biUnion id ⊆
      prefixFinset (2 * n) k := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨e, he, hxe⟩
    exact (Finset.mem_filter.mp he).2 hxe
  rw [hsum, ← card_prefixFinset (2 * n) k]
  exact Finset.card_le_card hsub

private lemma sockuence_n_ne_pred {n : ℕ} (M : OrderedMatching 2 n) (hn : 2 ≤ n) :
    M.sockuence n ≠ n - 1 := by
  rw [M.sockuence_eq_sub_mul_card_subset n, min_eq_left (by omega)]
  rcases Nat.eq_zero_or_pos #(M.parts.filter (· ⊆ prefixFinset (2 * n) n)) with hc | hc <;> omega

private lemma sockNumber_eq_self_iff {n : ℕ} (M : OrderedMatching 2 n) (hn : 1 ≤ n) :
    M.sockNumber = n ↔ M.sockuence n = n := by
  constructor
  · intro hM
    have h1 : 1 ≤ 2 * n := by omega
    obtain ⟨k, _, hsk⟩ := M.exists_sockuence_eq_sockNumber h1
    have hmin := M.sockuence_le_min (by omega) k
    rw [hM] at hsk
    rw [hsk] at hmin
    have hkn : k = n := by omega
    simpa [hkn] using hsk
  · intro hsn
    have hle := M.sockNumber_le_mul (by omega)
    have hge := hsn ▸ M.sockuence_le_sockNumber n
    omega

private lemma sockuence_n_lt_iff {n : ℕ} (M : OrderedMatching 2 n) :
    M.sockuence n < n ↔ 1 ≤ #(M.parts.filter (· ⊆ prefixFinset (2 * n) n)) := by
  rw [M.sockuence_eq_sub_mul_card_subset n, min_eq_left (by omega)]
  have hle := two_mul_card_filter_subset_le M n
  rw [min_eq_left (by omega)] at hle
  omega

private lemma sockuence_pred_eq_iff {n : ℕ} (M : OrderedMatching 2 n) (hn : 2 ≤ n) :
    M.sockuence (n - 1) = n - 1 ↔
      M.parts.filter (· ⊆ prefixFinset (2 * n) (n - 1)) = ∅ := by
  rw [M.sockuence_eq_sub_mul_card_subset (n - 1), min_eq_left (by omega), ← Finset.card_eq_zero]
  have hle := two_mul_card_filter_subset_le M (n - 1)
  rw [min_eq_left (by omega)] at hle
  omega

private lemma card_prefix_edges_le_one_of_pred_empty {n : ℕ} (M : OrderedMatching 2 n)
    (hn : 2 ≤ n) (hempty : M.parts.filter (· ⊆ prefixFinset (2 * n) (n - 1)) = ∅) :
    #(M.parts.filter (· ⊆ prefixFinset (2 * n) n)) ≤ 1 := by
  rw [Finset.card_le_one]
  intro e₁ he₁ e₂ he₂
  rcases Finset.mem_filter.mp he₁ with ⟨he₁M, he₁Sub⟩
  rcases Finset.mem_filter.mp he₂ with ⟨he₂M, he₂Sub⟩
  have hnot₁ : ¬ e₁ ⊆ prefixFinset (2 * n) (n - 1) := fun hsub ↦ by
    have hmem : e₁ ∈ M.parts.filter (· ⊆ prefixFinset (2 * n) (n - 1)) :=
      Finset.mem_filter.mpr ⟨he₁M, hsub⟩
    rw [hempty] at hmem
    exact Finset.notMem_empty _ hmem
  have hnot₂ : ¬ e₂ ⊆ prefixFinset (2 * n) (n - 1) := fun hsub ↦ by
    have hmem : e₂ ∈ M.parts.filter (· ⊆ prefixFinset (2 * n) (n - 1)) :=
      Finset.mem_filter.mpr ⟨he₂M, hsub⟩
    rw [hempty] at hmem
    exact Finset.notMem_empty _ hmem
  obtain ⟨x₁, hx₁e, hx₁not⟩ := Finset.not_subset.mp hnot₁
  obtain ⟨x₂, hx₂e, hx₂not⟩ := Finset.not_subset.mp hnot₂
  have hx₁lt : (x₁ : ℕ) < n := mem_prefixFinset.mp (he₁Sub hx₁e)
  have hx₂lt : (x₂ : ℕ) < n := mem_prefixFinset.mp (he₂Sub hx₂e)
  have hx₁ge : n - 1 ≤ (x₁ : ℕ) := by
    by_contra hlt
    exact hx₁not (mem_prefixFinset.mpr (by omega))
  have hx₂ge : n - 1 ≤ (x₂ : ℕ) := by
    by_contra hlt
    exact hx₂not (mem_prefixFinset.mpr (by omega))
  have hx12 : x₁ = x₂ := Fin.ext (by omega)
  by_contra hne
  have hdisj := M.toFinpartition.disjoint ((parts_def M).symm ▸ he₁M)
    ((parts_def M).symm ▸ he₂M) hne
  exact Finset.disjoint_left.mp hdisj hx₁e (hx12 ▸ hx₂e)

private lemma card_parts_split_succ {n : ℕ} (M : OrderedMatching 2 n) :
    #(M.parts.filter (· ⊆ prefixFinset (2 * n) (n + 1))) + M.sockuence (n + 1) +
      #(M.parts.filter (fun e ↦ ∀ x ∈ e, n + 1 ≤ Fin.val x)) = n := by
  let E := M.parts.filter (· ⊆ prefixFinset (2 * n) (n + 1))
  let C := M.crossingEdges (n + 1)
  let R := M.parts.filter (fun e ↦ ∀ x ∈ e, n + 1 ≤ Fin.val x)
  have hmem_nonempty : ∀ e ∈ M.parts, e.Nonempty := fun e he ↦
    Finset.card_pos.mp (by rw [M.card_mem_parts he]; omega)
  have hunion : M.parts = E ∪ (C ∪ R) := by
    ext e
    simp only [Finset.mem_union, E, C, R, Finset.mem_filter, mem_crossingEdges_iff,
      Finset.subset_iff, mem_prefixFinset, Finset.Nonempty, Finset.mem_inter, Finset.mem_sdiff]
    constructor
    · intro heM
      by_cases hE : ∀ x ∈ e, Fin.val x < n + 1
      · exact Or.inl ⟨heM, hE⟩
      · right
        by_cases hR : ∀ x ∈ e, n + 1 ≤ Fin.val x
        · exact Or.inr ⟨heM, hR⟩
        · push Not at hE hR
          rcases hE with ⟨x₂, hx₂, hx₂le⟩
          rcases hR with ⟨x₁, hx₁, hx₁lt⟩
          exact Or.inl ⟨heM, ⟨x₁, hx₁, hx₁lt⟩, ⟨x₂, hx₂, not_lt.mpr hx₂le⟩⟩
    · rintro (⟨heM, _⟩ | ⟨heM, _⟩ | ⟨heM, _⟩) <;> exact heM
  have hdisj_CR : Disjoint C R := by
    rw [Finset.disjoint_left]
    intro e heC heR
    rcases mem_crossingEdges_iff.mp heC with ⟨_, ⟨x, hx⟩, _⟩
    rcases Finset.mem_inter.mp hx with ⟨hxe, hxp⟩
    have hx1 : (x : ℕ) < n + 1 := mem_prefixFinset.mp hxp
    have hx2 : n + 1 ≤ (x : ℕ) := (Finset.mem_filter.mp heR).2 x hxe
    omega
  have hdisj_E_CR : Disjoint E (C ∪ R) := by
    rw [Finset.disjoint_left]
    intro e heE heCR
    rcases Finset.mem_filter.mp heE with ⟨heM, heSub⟩
    rcases Finset.mem_union.mp heCR with heC | heR
    · rcases mem_crossingEdges_iff.mp heC with ⟨_, _, ⟨x, hx⟩⟩
      rcases Finset.mem_sdiff.mp hx with ⟨hxe, hxp⟩
      exact hxp (heSub hxe)
    · obtain ⟨x, hxe⟩ := hmem_nonempty e heM
      have hx1 : (x : ℕ) < n + 1 := mem_prefixFinset.mp (heSub hxe)
      have hx2 : n + 1 ≤ (x : ℕ) := (Finset.mem_filter.mp heR).2 x hxe
      omega
  have hcard : #M.parts = #E + #C + #R := by
    rw [hunion, Finset.card_union_of_disjoint hdisj_E_CR, Finset.card_union_of_disjoint hdisj_CR,
      add_assoc]
  rw [M.card_parts (by omega), ← M.sockuence_two_eq_card_crossingEdges (n + 1)] at hcard
  exact hcard.symm

private lemma sockuence_succ_eq_iff_card_prefix {n : ℕ} (M : OrderedMatching 2 n) (hn : 2 ≤ n) :
    M.sockuence (n + 1) = n - 1 ↔
      #(M.parts.filter (· ⊆ prefixFinset (2 * n) (n + 1))) = 1 := by
  rw [M.sockuence_eq_sub_mul_card_subset (n + 1), min_eq_left (by omega)]
  have hle := two_mul_card_filter_subset_le M (n + 1)
  rw [min_eq_left (by omega)] at hle
  omega

private lemma sockuence_succ_eq_iff_suffix_empty {n : ℕ} (M : OrderedMatching 2 n) (hn : 2 ≤ n) :
    M.sockuence (n + 1) = n - 1 ↔
      M.parts.filter (fun e ↦ ∀ x ∈ e, n + 1 ≤ Fin.val x) = ∅ := by
  have hsplit := card_parts_split_succ M
  rw [M.sockuence_eq_sub_mul_card_subset (n + 1), min_eq_left (by omega)] at hsplit ⊢
  have hle := two_mul_card_filter_subset_le M (n + 1)
  rw [min_eq_left (by omega)] at hle
  rw [← Finset.card_eq_zero]
  omega

/-- Sharp sockuence characterization of `y(M) = n - 1` for `2 ≤ n`: `x_n(M) < n` and either
`x_{n-1}(M) = n - 1` or `x_{n+1}(M) = n - 1`. -/
theorem sockNumber_eq_pred_iff {n : ℕ} (M : OrderedMatching 2 n) (hn : 2 ≤ n) :
    M.sockNumber = n - 1 ↔
      M.sockuence n < n ∧
        (M.sockuence (n - 1) = n - 1 ∨ M.sockuence (n + 1) = n - 1) := by
  constructor
  · intro hM
    have hsn : M.sockuence n < n := by
      have hle := M.sockuence_le_sockNumber n
      omega
    have h1 : 1 ≤ 2 * n := by omega
    obtain ⟨k, _, hsk⟩ := M.exists_sockuence_eq_sockNumber h1
    rw [hM] at hsk
    have hmin := M.sockuence_le_min (by omega) k
    rw [hsk] at hmin
    have hcases : k = n - 1 ∨ k = n ∨ k = n + 1 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact ⟨hsn, Or.inl hsk⟩
    · exact absurd hsk (sockuence_n_ne_pred M hn)
    · exact ⟨hsn, Or.inr hsk⟩
  · rintro ⟨hsn, hcase⟩
    have hle : M.sockNumber ≤ n - 1 := by
      have hmul := M.sockNumber_le_mul (by omega)
      have hne : M.sockNumber ≠ n := fun h ↦ by
        have hsn' := (sockNumber_eq_self_iff M (by omega)).mp h
        omega
      omega
    have hge : n - 1 ≤ M.sockNumber := by
      rcases hcase with h1 | h2
      · exact h1 ▸ M.sockuence_le_sockNumber (n - 1)
      · exact h2 ▸ M.sockuence_le_sockNumber (n + 1)
    omega

/-- Valid `⇒` direction for `2 ≤ n`: if `y(M) = n - 1`, then `M` has a unique edge with
both endpoints in `prefixFinset (2 * n) n`. -/
theorem exists_unique_prefix_edge_of_sockNumber_eq_pred {n : ℕ} (M : OrderedMatching 2 n)
    (hn : 2 ≤ n) (hM : M.sockNumber = n - 1) :
    #(M.parts.filter (· ⊆ prefixFinset (2 * n) n)) = 1 := by
  obtain ⟨hsn, hcase⟩ := (M.sockNumber_eq_pred_iff hn).mp hM
  have hge : 1 ≤ #(M.parts.filter (· ⊆ prefixFinset (2 * n) n)) :=
    (sockuence_n_lt_iff M).mp hsn
  have hle : #(M.parts.filter (· ⊆ prefixFinset (2 * n) n)) ≤ 1 := by
    rcases hcase with h1 | h2
    · exact card_prefix_edges_le_one_of_pred_empty M hn ((sockuence_pred_eq_iff M hn).mp h1)
    · have hsucc := (sockuence_succ_eq_iff_card_prefix M hn).mp h2
      have hsub : M.parts.filter (· ⊆ prefixFinset (2 * n) n) ⊆
          M.parts.filter (· ⊆ prefixFinset (2 * n) (n + 1)) := by
        intro e he
        rcases Finset.mem_filter.mp he with ⟨heM, heSub⟩
        refine Finset.mem_filter.mpr ⟨heM, fun x hx ↦ ?_⟩
        exact mem_prefixFinset.mpr (Nat.lt_succ_of_lt (mem_prefixFinset.mp (heSub hx)))
      exact (Finset.card_le_card hsub).trans hsucc.le
  omega

/-- Sharp edge-level characterization of `y(M) = n - 1` for `2 ≤ n`: there is a unique edge
of `M` inside `prefixFinset (2 * n) n`, and either `prefixFinset (2 * n) (n - 1)` contains no
edge of `M` or `{x | n + 1 ≤ (x : ℕ)}` contains no edge of `M`. -/
theorem sockNumber_eq_pred_iff_prefix_edges {n : ℕ} (M : OrderedMatching 2 n) (hn : 2 ≤ n) :
    M.sockNumber = n - 1 ↔
      #(M.parts.filter (· ⊆ prefixFinset (2 * n) n)) = 1 ∧
        (M.parts.filter (· ⊆ prefixFinset (2 * n) (n - 1)) = ∅ ∨
          M.parts.filter (fun e ↦ ∀ x ∈ e, n + 1 ≤ Fin.val x) = ∅) := by
  rw [M.sockNumber_eq_pred_iff hn, sockuence_n_lt_iff M, sockuence_pred_eq_iff M hn,
    sockuence_succ_eq_iff_suffix_empty M hn]
  constructor
  · rintro ⟨hge, hcase⟩
    have hle : #(M.parts.filter (· ⊆ prefixFinset (2 * n) n)) ≤ 1 := by
      rcases hcase with h1 | h2
      · exact card_prefix_edges_le_one_of_pred_empty M hn h1
      · have hsucc : #(M.parts.filter (· ⊆ prefixFinset (2 * n) (n + 1))) = 1 :=
          (sockuence_succ_eq_iff_card_prefix M hn).mp
            ((sockuence_succ_eq_iff_suffix_empty M hn).mpr h2)
        have hsub : M.parts.filter (· ⊆ prefixFinset (2 * n) n) ⊆
            M.parts.filter (· ⊆ prefixFinset (2 * n) (n + 1)) := by
          intro e he
          rcases Finset.mem_filter.mp he with ⟨heM, heSub⟩
          refine Finset.mem_filter.mpr ⟨heM, fun x hx ↦ ?_⟩
          exact mem_prefixFinset.mpr (Nat.lt_succ_of_lt (mem_prefixFinset.mp (heSub hx)))
        exact (Finset.card_le_card hsub).trans hsucc.le
    exact ⟨by omega, hcase⟩
  · rintro ⟨h1, hcase⟩
    exact ⟨by omega, hcase⟩

end SharpCharacterization

end OrderedMatching

end Papers.arxiv_2402_02223
