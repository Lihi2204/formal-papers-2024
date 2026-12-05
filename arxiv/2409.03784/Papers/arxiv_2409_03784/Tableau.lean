module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roy S. Freedman, "N-Way Joint Mutual
   Exclusion Does Not Imply Any Pairwise Mutual Exclusion for Propositions", arXiv:2409.03784,
   https://arxiv.org/abs/2409.03784. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_03784.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

/-!
# Tableau Observations and Structural Proof of Theorem A (`arXiv:2409.03784`)

Formalizes the basic mutual-exclusion implications of Section 1 (`paper.md:17-28`) and the
complete tableau proof of Section 3 (`paper.md:108-230`, Observations 1–3 and eqs. (6)–(13))
from Roy S. Freedman, *"N-Way Joint Mutual Exclusion Does Not Imply Any Pairwise Mutual
Exclusion for Propositions"* (`arXiv:2409.03784`).

## Main results

- `Papers.arxiv_2409_03784.triple_conjunction_eq_bot_of_pairwise`,
  `Papers.arxiv_2409_03784.joint_mutual_exclusion_of_pairwise`:
  any pairwise mutual exclusion implies `N`-way joint mutual exclusion (Section 1).
- `Papers.arxiv_2409_03784.eTerm_inf_same_col`,
  `Papers.arxiv_2409_03784.inf_eTerm_same_col`:
  Observation 1, eqs. (6), (7), (12) (same-column e-term conjunctions).
- `Papers.arxiv_2409_03784.eTerm_inf_eq_bot_of_asymmetric`:
  Observation 2, eq. (8) (diagonally asymmetric e-terms in distinct columns vanish), plus
  `Papers.arxiv_2409_03784.eTerm_inf_same_col_counterexample` showing `j ≠ k` is necessary.
- `Papers.arxiv_2409_03784.eTerm_inf_symmetric`,
  `Papers.arxiv_2409_03784.eTerm_inf_symmetric_inf_eq_bot`:
  Observation 3, eqs. (9)–(10) (diagonally symmetric pairs and vanishing with any third e-term).
- `Papers.arxiv_2409_03784.inf_exclusionSet_counterexampleProp`:
  eq. (11) (`P₁ ⋯ P̂ⱼ ⋯ Pₙ = A₁ ⋯ Aⱼ' ⋯ Aₙ` for `4 ≤ N`).
- `Papers.arxiv_2409_03784.inf_univ_counterexampleProp`:
  eq. (13) (`P₁ P₂ ⋯ Pₙ = 0` for `4 ≤ N`), and
  `Papers.arxiv_2409_03784.inf_univ_counterexampleProp_of_three_le` for all `3 ≤ N`.
- `Papers.arxiv_2409_03784.inf_subset_counterexampleProp_ne_bot`:
  every proper subset conjunction of `counterexampleProp N` is nonzero (`2 ≤ N`).
-/

public section

namespace Papers.arxiv_2409_03784

open Cslib

section BasicMutualExclusion

/-- For three propositions `X₁, X₂, X₃` in a semilattice with bottom, if any pair is mutually
exclusive, then the triple conjunction is zero (Section 1, `paper.md:19-22`). -/
theorem triple_conjunction_eq_bot_of_pairwise {α : Type*} [SemilatticeInf α] [OrderBot α]
    {X₁ X₂ X₃ : α} (h : X₁ ⊓ X₂ = ⊥ ∨ X₁ ⊓ X₃ = ⊥ ∨ X₂ ⊓ X₃ = ⊥) :
    X₁ ⊓ X₂ ⊓ X₃ = ⊥ := by
  rcases h with h12 | h13 | h23
  · rw [h12, bot_inf_eq]
  · rw [inf_right_comm, h13, bot_inf_eq]
  · rw [inf_assoc, h23, inf_bot_eq]

/-- If three propositions satisfy `X₁ X₂ X₃ = 0`, then each is pairwise mutually exclusive with
the conjunction of the other two (Section 1, `paper.md:28`). -/
theorem triple_joint_imp_pairwise_with_conj {α : Type*} [SemilatticeInf α] [OrderBot α]
    {X₁ X₂ X₃ : α} (h : X₁ ⊓ X₂ ⊓ X₃ = ⊥) :
    X₁ ⊓ (X₂ ⊓ X₃) = ⊥ ∧ X₂ ⊓ (X₁ ⊓ X₃) = ⊥ ∧ X₃ ⊓ (X₁ ⊓ X₂) = ⊥ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← inf_assoc, h]
  · rw [← inf_assoc, inf_comm X₂ X₁, h]
  · rw [inf_comm, h]

/-- If a subset of propositions has zero conjunction, then the full `N`-way conjunction is zero. -/
theorem joint_mutual_exclusion_of_subset {α : Type*} [SemilatticeInf α] [BoundedOrder α]
    {N : ℕ} (X : Fin N → α) {S : Finset (Fin N)} (hS : S.inf X = ⊥) :
    Finset.univ.inf X = ⊥ := by
  apply le_bot_iff.mp
  calc
    Finset.univ.inf X ≤ S.inf X := Finset.inf_mono (Finset.subset_univ S)
    _ = ⊥ := hS

/-- For any `N` propositions, if any pair is mutually exclusive, then all `N` propositions are
`N`-way jointly mutually exclusive (Abstract & Section 1, `paper.md:10, 28`). -/
theorem joint_mutual_exclusion_of_pairwise {α : Type*} [SemilatticeInf α] [BoundedOrder α]
    {N : ℕ} (X : Fin N → α) (h : ∃ i j : Fin N, i ≠ j ∧ X i ⊓ X j = ⊥) :
    Finset.univ.inf X = ⊥ := by
  rcases h with ⟨i, j, _, hij⟩
  apply joint_mutual_exclusion_of_subset X (S := {i, j})
  simp [hij]

/-- Monotonicity of nonzero conjunctions: if a superset conjunction is nonzero, then every
subset conjunction is nonzero (Section 3, `paper.md:229`). -/
theorem subset_conjunction_ne_bot_of_superset {α : Type*} [SemilatticeInf α] [BoundedOrder α]
    {N : ℕ} {X : Fin N → α} {S T : Finset (Fin N)} (hST : S ⊆ T) (hT : T.inf X ≠ ⊥) :
    S.inf X ≠ ⊥ := by
  intro hS
  apply hT
  apply le_bot_iff.mp
  calc
    T.inf X ≤ S.inf X := Finset.inf_mono hST
    _ = ⊥ := hS

end BasicMutualExclusion

section TableauObservations

private theorem inf_apply_eq_true_iff {N : ℕ} (P Q : BooleanFunction N) (a : BitString N) :
    (P ⊓ Q) a = true ↔ P a = true ∧ Q a = true := by
  rw [Pi.inf_apply]
  cases P a <;> cases Q a <;> simp

/-- **Observation 1 (eqs. (6) and (12), `paper.md:177-182, 215-220`)**: the conjunction of two
distinct non-blank e-terms `t(m, j)` and `t(n, j)` in column `j` equals the single-negation
minterm `A₁ A₂ ⋯ Aⱼ' ⋯ Aₙ`. -/
theorem eTerm_inf_same_col {N : ℕ} {m n j : Fin N} (hmj : m ≠ j) (hnj : n ≠ j) (hmn : m ≠ n) :
    eTerm N m j ⊓ eTerm N n j = singleNegMinterm N j := by
  funext a
  apply Bool.eq_iff_iff.mpr
  rw [inf_apply_eq_true_iff, eTerm_eq_true_iff hmj, eTerm_eq_true_iff hnj,
    singleNegMinterm_eq_true_iff]
  constructor
  · rintro ⟨⟨haj, hmrest⟩, ⟨_, hnrest⟩⟩
    refine ⟨haj, fun r hrj ↦ ?_⟩
    by_cases hrm : r = m
    · subst hrm
      exact hnrest r hmn hrj
    · exact hmrest r hrm hrj
  · rintro ⟨haj, hrest⟩
    exact ⟨⟨haj, fun r _ hrj ↦ hrest r hrj⟩, ⟨haj, fun r _ hrj ↦ hrest r hrj⟩⟩

/-- Two distinct non-blank e-terms in the same column have nonzero conjunction (`paper.md:177`). -/
theorem eTerm_inf_same_col_ne_bot {N : ℕ} {m n j : Fin N}
    (hmj : m ≠ j) (hnj : n ≠ j) (hmn : m ≠ n) :
    eTerm N m j ⊓ eTerm N n j ≠ ⊥ := by
  rw [eTerm_inf_same_col hmj hnj hmn]
  exact singleNegMinterm_ne_bot j

/-- **Observation 1 (eq. (7), `paper.md:183-188`)**: for `3 ≤ N`, the conjunction of all `N - 1`
non-blank e-terms in column `j` equals the single-negation minterm `A₁ A₂ ⋯ Aⱼ' ⋯ Aₙ`. -/
theorem inf_eTerm_same_col {N : ℕ} (hN : 3 ≤ N) (j : Fin N) :
    (exclusionSet N j).inf (fun m ↦ eTerm N m j) = singleNegMinterm N j := by
  funext a
  apply Bool.eq_iff_iff.mpr
  rw [finset_inf_apply_eq_true_iff, singleNegMinterm_eq_true_iff]
  have hcard : 2 ≤ (exclusionSet N j).card := by
    rw [card_exclusionSet]
    omega
  obtain ⟨m₀, hm₀, m₁, hm₁, hm₀₁⟩ := Finset.one_lt_card.mp (by omega : 1 < (exclusionSet N j).card)
  constructor
  · intro h
    have hm₀j : m₀ ≠ j := mem_exclusionSet.mp hm₀
    have hm₁j : m₁ ≠ j := mem_exclusionSet.mp hm₁
    have hpair : (eTerm N m₀ j ⊓ eTerm N m₁ j) a = true := by
      rw [inf_apply_eq_true_iff]
      exact ⟨h m₀ hm₀, h m₁ hm₁⟩
    rw [eTerm_inf_same_col hm₀j hm₁j hm₀₁, singleNegMinterm_eq_true_iff] at hpair
    exact hpair
  · rintro ⟨haj, hrest⟩ m hm
    have hmj : m ≠ j := mem_exclusionSet.mp hm
    rw [eTerm_eq_true_iff hmj]
    exact ⟨haj, fun r _ hrj ↦ hrest r hrj⟩

/-- **Observation 2 (eq. (8), `paper.md:189-194`, sharp form)**: the conjunction of two non-blank
e-terms `t(m, j)` and `t(n, k)` in different columns (`j ≠ k`) that are not diagonally symmetric
(`m ≠ k ∨ n ≠ j`, equivalently `(n, k) ≠ (j, m)`) is zero. -/
theorem eTerm_inf_eq_bot_of_asymmetric {N : ℕ} {m j n k : Fin N}
    (hmj : m ≠ j) (hnk : n ≠ k) (hjk : j ≠ k) (hasym : m ≠ k ∨ n ≠ j) :
    eTerm N m j ⊓ eTerm N n k = ⊥ := by
  rw [booleanFunction_eq_bot_iff]
  intro a
  by_contra h
  have ht : eTerm N m j a = true ∧ eTerm N n k a = true := by
    simpa [Pi.inf_apply] using Bool.eq_true_of_not_eq_false h
  have h1 := (eTerm_eq_true_iff hmj a).mp ht.1
  have h2 := (eTerm_eq_true_iff hnk a).mp ht.2
  rcases hasym with hmk | hnj
  · have hak_true : a k = true := h1.2 k hmk.symm hjk.symm
    rw [h2.1] at hak_true
    cases hak_true
  · have haj_true : a j = true := h2.2 j hnj.symm hjk
    rw [h1.1] at haj_true
    cases haj_true

/-- **Formalization Note 1 (counterexample to omitting `j ≠ k` in Observation 2,
`paper.md:189-194`)**: for `N = 4`, the literal inequalities `m ≠ j`, `n ≠ k`, `m ≠ k`, `n ≠ j`
all hold for two distinct entries in the same column (`j = k`), yet `t(m, j) ⊓ t(n, k) ≠ ⊥`. -/
theorem eTerm_inf_same_col_counterexample :
    ∃ m j n k : Fin 4, m ≠ j ∧ n ≠ k ∧ m ≠ k ∧ n ≠ j ∧ eTerm 4 m j ⊓ eTerm 4 n k ≠ ⊥ := by
  refine ⟨0, 2, 1, 2, by decide, by decide, by decide, by decide, ?_⟩
  exact eTerm_inf_same_col_ne_bot (by decide) (by decide) (by decide)

/-- **Observation 3 (eq. (9), `paper.md:195-200`)**: the conjunction of two diagonally symmetric
e-terms `t(m, j)` and `t(j, m)` (`m ≠ j`) equals the double-negation minterm
`A₁ A₂ ⋯ Aⱼ' ⋯ Aₘ' ⋯ Aₙ`. -/
theorem eTerm_inf_symmetric {N : ℕ} {m j : Fin N} (hmj : m ≠ j) :
    eTerm N m j ⊓ eTerm N j m = doubleNegMinterm N j m := by
  funext a
  apply Bool.eq_iff_iff.mpr
  rw [inf_apply_eq_true_iff, eTerm_eq_true_iff hmj, eTerm_eq_true_iff hmj.symm,
    doubleNegMinterm_eq_true_iff]
  constructor
  · rintro ⟨⟨haj, h1⟩, ⟨ham, _⟩⟩
    exact ⟨haj, ham, fun r hrj hrm ↦ h1 r hrm hrj⟩
  · rintro ⟨haj, ham, hrest⟩
    exact ⟨⟨haj, fun r hrm hrj ↦ hrest r hrj hrm⟩, ⟨ham, fun r hrj hrm ↦ hrest r hrj hrm⟩⟩

/-- Diagonally symmetric e-terms have nonzero conjunction (`paper.md:195`). -/
theorem eTerm_inf_symmetric_ne_bot {N : ℕ} {m j : Fin N} (hmj : m ≠ j) :
    eTerm N m j ⊓ eTerm N j m ≠ ⊥ := by
  rw [eTerm_inf_symmetric hmj]
  exact doubleNegMinterm_ne_bot j m

/-- **Observation 3 (eq. (10), `paper.md:201-206`)**: the conjunction of a diagonally symmetric
pair `t(m, j) t(j, m)` with any third non-blank e-term `t(n, k)` (`(n, k) ≠ (m, j), (j, m)`)
is zero. -/
theorem eTerm_inf_symmetric_inf_eq_bot {N : ℕ} {m j n k : Fin N}
    (hmj : m ≠ j) (hnk : n ≠ k) (h1 : (n, k) ≠ (m, j)) (h2 : (n, k) ≠ (j, m)) :
    (eTerm N m j ⊓ eTerm N j m) ⊓ eTerm N n k = ⊥ := by
  rw [eTerm_inf_symmetric hmj, booleanFunction_eq_bot_iff]
  intro a
  by_contra h
  have ht : doubleNegMinterm N j m a = true ∧ eTerm N n k a = true := by
    simpa [Pi.inf_apply] using Bool.eq_true_of_not_eq_false h
  have hd := (doubleNegMinterm_eq_true_iff j m a).mp ht.1
  have he := (eTerm_eq_true_iff hnk a).mp ht.2
  -- From `eTerm N n k a = true`, any index with `a r = false` must be `n` or `k`.
  have hmem : ∀ r : Fin N, a r = false → r = n ∨ r = k := by
    intro r har
    by_contra hne
    push Not at hne
    have htrue := he.2 r hne.1 hne.2
    rw [har] at htrue
    cases htrue
  -- Both `j` and `m` (distinct) have `a = false`, forcing `{j, m} = {n, k}`.
  rcases hmem j hd.1 with rfl | rfl <;> rcases hmem m hd.2.1 with hmn | hmk
  · exact hmj hmn
  · subst hmk
    exact h2 rfl
  · subst hmn
    exact h1 rfl
  · exact hmj hmk

end TableauObservations

section MainProof

/-- For any `N` and `j : Fin N`, the single-negation minterm `A₁ ⋯ Aⱼ' ⋯ Aₙ` implies all `N - 1`
propositions `Pᵢ` with `i ≠ j`. -/
theorem singleNegMinterm_le_inf_exclusionSet {N : ℕ} (j : Fin N) :
    singleNegMinterm N j ≤ (exclusionSet N j).inf (counterexampleProp N) := by
  intro a
  cases h : singleNegMinterm N j a with
  | false => simp
  | true =>
    have htrue : (exclusionSet N j).inf (counterexampleProp N) a = true := by
      rw [finset_inf_apply_eq_true_iff]
      intro i hi
      have hij : i ≠ j := mem_exclusionSet.mp hi
      rw [counterexampleProp_eq_true_iff]
      refine ⟨j, hij.symm, ?_⟩
      have hs := (singleNegMinterm_eq_true_iff j a).mp h
      rw [eTerm_eq_true_iff hij]
      exact ⟨hs.1, fun r _ hrj ↦ hs.2 r hrj⟩
    simp [htrue]

/-- **Section 3 Claim (eq. (11), `paper.md:209-221`)**: for `4 ≤ N`, the `(N - 1)`-way
conjunction `P₁ P₂ ⋯ P̂ⱼ ⋯ Pₙ` equals the single-negation minterm `A₁ A₂ ⋯ Aⱼ' ⋯ Aₙ`.
Proof follows the paper's tableau argument using Observations 1, 2, and 3. -/
theorem inf_exclusionSet_counterexampleProp {N : ℕ} (hN : 4 ≤ N) (j : Fin N) :
    (exclusionSet N j).inf (counterexampleProp N) = singleNegMinterm N j := by
  apply le_antisymm _ (singleNegMinterm_le_inf_exclusionSet j)
  intro a
  cases h : (exclusionSet N j).inf (counterexampleProp N) a with
  | false => simp
  | true =>
    have hall : ∀ i ∈ exclusionSet N j, ∃ c : Fin N, c ≠ i ∧ eTerm N i c a = true := by
      intro i hi
      exact (counterexampleProp_eq_true_iff i a).mp ((finset_inf_apply_eq_true_iff _ _ a).mp h i hi)
    -- Step 1: Choose one satisfied e-term `t(i, c i)` in each row `i ∈ exclusionSet N j`.
    choose c hc_ne hc_true using hall
    -- Step 2: By Observations 2 and 3 (using `|Eⱼ| = N - 1 ≥ 3`), every chosen e-term must lie
    -- in the same column.
    have hsame_col : ∀ m (hm : m ∈ exclusionSet N j) n (hn : n ∈ exclusionSet N j),
        c m hm = c n hn := by
      intro m hm n hn
      by_contra hcol
      have hmj_ne : m ≠ c m hm := (hc_ne m hm).symm
      have hnk_ne : n ≠ c n hn := (hc_ne n hn).symm
      by_cases hsym : (n, c n hn) = (c m hm, m)
      · -- Diagonally symmetric pair: since `|Eⱼ| ≥ 3`, pick a third row `r ∈ Eⱼ \ {m, n}`.
        have hcard_er : 1 ≤ ((exclusionSet N j).erase m |>.erase n).card := by
          have h1 : ((exclusionSet N j).erase m).card = N - 2 := by
            rw [Finset.card_erase_of_mem hm, card_exclusionSet]
            omega
          have hmn : n ≠ m := by
            intro hnm
            exact hcol (by subst hnm; rfl)
          have hn_er : n ∈ (exclusionSet N j).erase m := Finset.mem_erase.mpr ⟨hmn, hn⟩
          rw [Finset.card_erase_of_mem hn_er, h1]
          omega
        obtain ⟨r, hr⟩ := Finset.card_pos.mp
          (by omega : 0 < ((exclusionSet N j).erase m |>.erase n).card)
        have hr_ne_n : r ≠ n := (Finset.mem_erase.mp hr).1
        have hr_er_m := (Finset.mem_erase.mp hr).2
        have hr_ne_m : r ≠ m := (Finset.mem_erase.mp hr_er_m).1
        have hr_mem : r ∈ exclusionSet N j := (Finset.mem_erase.mp hr_er_m).2
        have hcm_eq_n : c m hm = n := (Prod.mk.inj hsym).1.symm
        have hcn_eq_m : c n hn = m := (Prod.mk.inj hsym).2
        have hmn : m ≠ n := hcm_eq_n ▸ hmj_ne
        have hr_ne_pair1 : (r, c r hr_mem) ≠ (m, n) := fun heq ↦ hr_ne_m (Prod.mk.inj heq).1
        have hr_ne_pair2 : (r, c r hr_mem) ≠ (n, m) := fun heq ↦ hr_ne_n (Prod.mk.inj heq).1
        have hbot := eTerm_inf_symmetric_inf_eq_bot hmn (hc_ne r hr_mem).symm
          hr_ne_pair1 hr_ne_pair2
        have hval : ((eTerm N m n ⊓ eTerm N n m) ⊓ eTerm N r (c r hr_mem)) a = true := by
          rw [inf_apply_eq_true_iff, inf_apply_eq_true_iff]
          refine ⟨⟨?_, ?_⟩, hc_true r hr_mem⟩
          · rw [← hcm_eq_n]; exact hc_true m hm
          · rw [← hcn_eq_m]; exact hc_true n hn
        have hfalse : ((eTerm N m n ⊓ eTerm N n m) ⊓ eTerm N r (c r hr_mem)) a = false :=
          congrFun hbot a
        rw [hval] at hfalse
        cases hfalse
      · -- Diagonally asymmetric pair in distinct columns: ruled out by Observation 2.
        have hasym : m ≠ c n hn ∨ n ≠ c m hm := by
          by_contra hboth
          push Not at hboth
          exact hsym (Prod.ext hboth.2 hboth.1.symm)
        have hbot := eTerm_inf_eq_bot_of_asymmetric hmj_ne hnk_ne hcol hasym
        have hval : (eTerm N m (c m hm) ⊓ eTerm N n (c n hn)) a = true := by
          rw [inf_apply_eq_true_iff]
          exact ⟨hc_true m hm, hc_true n hn⟩
        have hfalse : (eTerm N m (c m hm) ⊓ eTerm N n (c n hn)) a = false := congrFun hbot a
        rw [hval] at hfalse
        cases hfalse
    -- Step 3: The common column cannot equal any `i ≠ j`, hence must equal `j`.
    have hc_eq_j : ∀ i (hi : i ∈ exclusionSet N j), c i hi = j := by
      intro i hi
      by_contra hne
      have hmem : c i hi ∈ exclusionSet N j := mem_exclusionSet.mpr hne
      have hself : c (c i hi) hmem = c i hi := hsame_col (c i hi) hmem i hi
      exact hc_ne (c i hi) hmem hself
    -- Step 4: Every row `i ∈ Eⱼ` satisfies `t(i, j)`, so Observation 1 (eq. (7)) gives `Mⱼ`.
    have hcol_true : (exclusionSet N j).inf (fun i ↦ eTerm N i j) a = true := by
      rw [finset_inf_apply_eq_true_iff]
      intro i hi
      rw [← hc_eq_j i hi]
      exact hc_true i hi
    rw [inf_eTerm_same_col (by omega) j] at hcol_true
    simp [hcol_true]

/-- **Section 3 Claim (eq. (11), column-conjunction phrasing, `paper.md:209`)**: for `4 ≤ N`,
`P₁ P₂ ⋯ P̂ⱼ ⋯ Pₙ` equals the conjunction of all non-blank e-terms in column `j`. -/
theorem inf_exclusionSet_counterexampleProp_eq_col {N : ℕ} (hN : 4 ≤ N) (j : Fin N) :
    (exclusionSet N j).inf (counterexampleProp N) =
      (exclusionSet N j).inf (fun m ↦ eTerm N m j) := by
  rw [inf_exclusionSet_counterexampleProp hN j, inf_eTerm_same_col (by omega) j]

/-- **Section 3 (eq. (13), `paper.md:221-228`)**: for `4 ≤ N`, the full `N`-way conjunction
`P₁ P₂ ⋯ Pₙ = (P₁ ⋯ P̂ⱼ ⋯ Pₙ)(P₁ ⋯ P̂ₖ ⋯ Pₙ) = Mⱼ Mₖ = 0`. -/
theorem inf_univ_counterexampleProp {N : ℕ} (hN : 4 ≤ N) :
    Finset.univ.inf (counterexampleProp N) = ⊥ := by
  let j : Fin N := ⟨0, by omega⟩
  let k : Fin N := ⟨1, by omega⟩
  have hjk : j ≠ k := by
    intro heq
    have : (0 : ℕ) = 1 := congrArg Fin.val heq
    omega
  have hunion : exclusionSet N j ∪ exclusionSet N k = Finset.univ := by
    ext r
    simp only [Finset.mem_union, mem_exclusionSet, Finset.mem_univ, iff_true]
    by_cases hr : r = j
    · right
      rwa [hr]
    · left
      exact hr
  calc
    Finset.univ.inf (counterexampleProp N)
        = (exclusionSet N j ∪ exclusionSet N k).inf (counterexampleProp N) := by rw [hunion]
    _ = (exclusionSet N j).inf (counterexampleProp N) ⊓
          (exclusionSet N k).inf (counterexampleProp N) := Finset.inf_union
    _ = singleNegMinterm N j ⊓ singleNegMinterm N k := by
        rw [inf_exclusionSet_counterexampleProp hN j, inf_exclusionSet_counterexampleProp hN k]
    _ = ⊥ := singleNegMinterm_inf_eq_bot hjk

/-- For `N = 3`, the full 3-way conjunction `P₁ P₂ P₃ = 0` (`paper.md:78`). -/
theorem inf_univ_counterexampleProp_three :
    Finset.univ.inf (counterexampleProp 3) = ⊥ := by
  rw [booleanFunction_eq_bot_iff]
  intro a
  by_contra h
  have hall : ∀ j : Fin 3,
      ((exclusionSet 3 j).filter fun r ↦ a r = false).card = 1 := by
    intro j
    have hj := (finset_inf_apply_eq_true_iff _ _ a).mp (Bool.eq_true_of_not_eq_false h) j
      (Finset.mem_univ j)
    exact (counterexampleProp_eq_true_iff_card_false j a).mp hj
  -- Let `F` be the set of coordinates where `a r = false`; then `(F.erase j).card = 1` for all `j`.
  let F : Finset (Fin 3) := Finset.univ.filter fun r ↦ a r = false
  have herase : ∀ j : Fin 3, (F.erase j).card = 1 := by
    intro j
    have hEq : F.erase j = (exclusionSet 3 j).filter fun r ↦ a r = false := by
      ext r
      simp [F, Finset.mem_erase, Finset.mem_filter, mem_exclusionSet, and_comm]
    rw [hEq]
    exact hall j
  by_cases hfull : F = Finset.univ
  · have h0 := herase 0
    rw [hfull] at h0
    simp at h0
  · obtain ⟨j, hj⟩ : ∃ j : Fin 3, j ∉ F := by
      by_contra hmem
      push Not at hmem
      exact hfull (Finset.eq_univ_iff_forall.mpr hmem)
    have hcard : F.card = 1 := by
      have h0 := herase j
      rwa [Finset.erase_eq_of_notMem hj] at h0
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcard
    have h1 := herase i
    rw [hi] at h1
    simp at h1

/-- For all `3 ≤ N`, the full `N`-way conjunction `P₁ P₂ ⋯ Pₙ` is zero. -/
theorem inf_univ_counterexampleProp_of_three_le {N : ℕ} (hN : 3 ≤ N) :
    Finset.univ.inf (counterexampleProp N) = ⊥ := by
  by_cases h4 : 4 ≤ N
  · exact inf_univ_counterexampleProp h4
  · have h3 : N = 3 := by omega
    subst h3
    exact inf_univ_counterexampleProp_three

/-- For all `2 ≤ N` and any `j : Fin N`, the `(N - 1)`-way conjunction `P₁ ⋯ P̂ⱼ ⋯ Pₙ` is
nonzero (Section 3, eq. (1)). -/
theorem inf_exclusionSet_counterexampleProp_ne_bot {N : ℕ} (j : Fin N) :
    (exclusionSet N j).inf (counterexampleProp N) ≠ ⊥ := by
  intro hbot
  apply singleNegMinterm_ne_bot j
  exact le_bot_iff.mp ((singleNegMinterm_le_inf_exclusionSet j).trans hbot.le)

/-- For all `N` and every proper subset `S ⊂ Fin N`, the component conjunction `⋀_{i ∈ S} Pᵢ`
is nonzero (Section 3, `paper.md:229`). -/
theorem inf_subset_counterexampleProp_ne_bot {N : ℕ} {S : Finset (Fin N)}
    (hS : S ≠ Finset.univ) :
    S.inf (counterexampleProp N) ≠ ⊥ := by
  have hne : ∃ j : Fin N, j ∉ S := by
    by_contra hall
    push Not at hall
    apply hS
    ext j
    simp [hall j]
  rcases hne with ⟨j, hj⟩
  have hsub : S ⊆ exclusionSet N j := by
    intro i hi
    rw [mem_exclusionSet]
    rintro rfl
    exact hj hi
  exact subset_conjunction_ne_bot_of_superset hsub (inf_exclusionSet_counterexampleProp_ne_bot j)

end MainProof

end Papers.arxiv_2409_03784
