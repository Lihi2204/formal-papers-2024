module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dildar Ali, Suman Banerjee, Yamuna Prasad,
   "Influential Slot and Tag Selection in Billboard Advertisement", arXiv:2401.10601,
   https://arxiv.org/abs/2401.10601. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_10601.Greedy
import CslibFrontier.Foundations.Data.List.EraseDups
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Refutation of Theorem 2 (`Th:3`) and Orthant-Wise Approximation Guarantees

Formal Case-2 refutation of Theorem 2 (`Th:3`, `main.tex:201-203`, proof `main.tex:205-242`) from
*Influential Slot and Tag Selection in Billboard Advertisement* (`arXiv:2401.10601`).

Theorem 2 claims that Algorithm 1 (`Algo:4`) achieves a `(1 - 1/e - ε)²` approximation guarantee
relative to an optimal `(k, ℓ)`-sized slot-tag pair `(S^OPT, H^OPT)`. The proof at
`main.tex:228-233` conflates the fixed singleton default tag set `{h'}` optimized in Loop 1 with
the output/optimal tag sets `H^A` and `H^OPT`, multiplying two single-coordinate `(1 - 1/e - ε)`
bounds that do not chain.

Using a concrete family of valid instances with `2` users, `M + 1` candidate slots, `M + 1`
candidate tags, default slot `s₀`, default tag `h₀`, budgets `k = 1, ℓ = 1`, and strictly
positive tag-specific probabilities `Pr(u, b | c) ∈ {δ, 2δ, 1 - δ} ⊂ (0, 1)` (satisfying all
standing hypotheses of Sections 2–3), we prove under standard Lean axioms:

* `theorem_3_standing_hypotheses_nonvacuous`: all standing and local hypotheses of Theorem 2
  are jointly inhabited on a non-degenerate intended-domain instance with `ε = 1 / 100`.
* `theorem_3_refuted_algorithm1_any_factor`: for every `ε ∈ (0, 1)` and every positive constant
  `c > 0`, there exists a valid strictly-positive-probability instance on which **every** outcome
  in the support of Algorithm 1 (with Loop 2's typo fixed to `H' ← H' ∪ {h*}`) — and hence also
  its expected influence `𝔼[Φ(S^A, H^A)]` — is strictly less than `c * Φ(S^OPT, H^OPT)`.
* `theorem_3_refuted_algorithm1`: direct refutation of the claimed `(1 - 1/e - ε)²` factor for
  every `ε ∈ (0, 1 - 1/e)`.
* `theorem_3_refuted_algorithm1_default_eps`: direct refutation at Algorithm 1's hardcoded
  parameter `ε = 0.01` (`main.tex:156`).
* `orthant_incremental_greedy_no_constant_approx` and `orthant_exact_no_constant_approx`: even
  deterministic Orthant-Wise Incremental Greedy and **exact** global optimization of each of the
  four orthant-wise subproblems (Eqs. 5–8, `main.tex:130-143`) admit no positive constant
  approximation ratio, establishing that the failure of Theorem 2 is structural and irreparable.

## Main definitions

* `defaultSlot`, `optSlot`, `defaultTag`, `optTag`, `slotCandidates`, `tagCandidates`,
  `counterexamplePr`, `counterexampleInstance`: the strictly-positive-probability counterexample
  family.
* `IsExactOrthantSolution`: specification of exact global optima for Equations (5)–(8).

## Main results

* `theorem_3_standing_hypotheses_nonvacuous`
* `theorem_3_refuted_algorithm1_any_factor`
* `theorem_3_refuted_algorithm1`
* `theorem_3_refuted_algorithm1_default_eps`
* `orthant_incremental_greedy_no_constant_approx`
* `orthant_exact_no_constant_approx`
-/

public section

namespace Papers.arxiv_2401_10601

open Cslib.Algorithms.Lean.Submodular Cslib.Probability.PMF
open scoped BigOperators

/-! ### Counterexample Family Construction -/

section CounterexampleFamily

/-- Default slot `s'` (`0 : Fin (M + 2)`) in the counterexample instance with `M` decoys. -/
def defaultSlot (M : ℕ) : Fin (M + 2) := ⟨0, by omega⟩

/-- Optimal slot `s_*` (`1 : Fin (M + 2)`) in the counterexample instance with `M` decoys. -/
def optSlot (M : ℕ) : Fin (M + 2) := ⟨1, by omega⟩

/-- Default tag `h'` (`0 : Fin (M + 2)`) in the counterexample instance with `M` decoys. -/
def defaultTag (M : ℕ) : Fin (M + 2) := ⟨0, by omega⟩

/-- Optimal tag `h_*` (`1 : Fin (M + 2)`) in the counterexample instance with `M` decoys. -/
def optTag (M : ℕ) : Fin (M + 2) := ⟨1, by omega⟩

/-- Selectable candidate slot list `ℬ𝒮 \ {s'}` containing `optSlot M` followed by `M` decoys. -/
def slotCandidates (M : ℕ) : List (Fin (M + 2)) :=
  (List.finRange (M + 2)).filter (· ≠ defaultSlot M)

/-- Selectable candidate tag list `ℋ \ {h'}` containing `optTag M` followed by `M` decoys. -/
def tagCandidates (M : ℕ) : List (Fin (M + 2)) :=
  (List.finRange (M + 2)).filter (· ≠ defaultTag M)

/-- Strictly positive tag-specific influence probabilities `Pr(u, b | c) ∈ {δ, 2δ, 1 - δ}`:
the unique synergistic pair `(optSlot M, optTag M)` has probability `1 - δ`, every decoy slot
paired with `defaultTag M` and every decoy tag paired with `defaultSlot M` has probability `2δ`,
and all remaining pairs have probability `δ`. -/
def counterexamplePr (M : ℕ) (δ : ℝ) (_u : Fin 2) (b c : Fin (M + 2)) : ℝ :=
  if b = optSlot M ∧ c = optTag M then 1 - δ
  else if (2 ≤ b.val ∧ c = defaultTag M) ∨ (b = defaultSlot M ∧ 2 ≤ c.val) then 2 * δ
  else δ

/-- All probabilities in `counterexamplePr M δ` lie strictly in `(0, 1)` for `0 < δ < 1 / 4`. -/
theorem counterexamplePr_mem_Ioo (M : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4)
    (u : Fin 2) (b c : Fin (M + 2)) :
    0 < counterexamplePr M δ u b c ∧ counterexamplePr M δ u b c < 1 := by
  unfold counterexamplePr
  split_ifs <;> constructor <;> linarith

/-- Counterexample `ContextDependentBillboardInstance` with `2` users, `M + 1` candidate slots,
`M + 1` candidate tags, budgets `k = 1` and `ℓ = 1`, and strictly positive probabilities
`counterexamplePr M δ`. -/
def counterexampleInstance (M : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4) :
    ContextDependentBillboardInstance (Fin 2) (Fin (M + 2)) (Fin (M + 2)) where
  users := Finset.univ
  slots := (slotCandidates M).toFinset
  tags := (tagCandidates M).toFinset
  pr := counterexamplePr M δ
  pr_nonneg := fun u b c => (counterexamplePr_mem_Ioo M hδ0 hδ4 u b c).1.le
  pr_le_one := fun u b c => (counterexamplePr_mem_Ioo M hδ0 hδ4 u b c).2.le
  k := 1
  ℓ := 1

private theorem mem_slotCandidates_iff {M : ℕ} {b : Fin (M + 2)} :
    b ∈ slotCandidates M ↔ b ≠ defaultSlot M := by
  simp [slotCandidates]

private theorem mem_tagCandidates_iff {M : ℕ} {c : Fin (M + 2)} :
    c ∈ tagCandidates M ↔ c ≠ defaultTag M := by
  simp [tagCandidates]

private theorem card_slotCandidates (M : ℕ) : (slotCandidates M).toFinset.card = M + 1 := by
  have hEq : (slotCandidates M).toFinset = Finset.univ.erase (defaultSlot M) := by
    ext b
    simp [mem_slotCandidates_iff]
  rw [hEq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  omega

private theorem card_tagCandidates (M : ℕ) : (tagCandidates M).toFinset.card = M + 1 := by
  have hEq : (tagCandidates M).toFinset = Finset.univ.erase (defaultTag M) := by
    ext c
    simp [mem_tagCandidates_iff]
  rw [hEq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  omega

/-- Aggregated influence of the optimal `(1, 1)` pair `({optSlot M}, {optTag M})` equals
`2 * (1 - δ)`. -/
theorem counterexample_opt_influence (M : ℕ) (δ : ℝ) :
    aggregatedInfluence (Finset.univ : Finset (Fin 2)) (counterexamplePr M δ)
      {optSlot M} {optTag M} = 2 * (1 - δ) := by
  rw [aggregatedInfluence_eq_sum]
  simp only [tagAggProb_eq_one_sub_prod_prod, Finset.prod_singleton, counterexamplePr,
    and_self, ↓reduceIte, sub_sub_cancel, Fin.sum_univ_two]
  ring

/-- `({optSlot M}, {optTag M})` is an optimal feasible `(1, 1)` selection for
`counterexampleInstance M hδ0 hδ4`. -/
theorem counterexample_isOptimal (M : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4) :
    IsOptimalSelection (counterexampleInstance M hδ0 hδ4) {optSlot M} {optTag M} := by
  have hneS : optSlot M ≠ defaultSlot M := by
    intro h
    have := congrArg Fin.val h
    simp [optSlot, defaultSlot] at this
  have hneH : optTag M ≠ defaultTag M := by
    intro h
    have := congrArg Fin.val h
    simp [optTag, defaultTag] at this
  rw [isOptimalSelection_iff, isFeasibleSelection_iff]
  refine ⟨⟨Finset.singleton_subset_iff.mpr
      (List.mem_toFinset.mpr (mem_slotCandidates_iff.mpr hneS)),
      Finset.card_singleton _,
      Finset.singleton_subset_iff.mpr
        (List.mem_toFinset.mpr (mem_tagCandidates_iff.mpr hneH)),
      Finset.card_singleton _⟩, ?_⟩
  intro S H' hfeas
  rw [isFeasibleSelection_iff] at hfeas
  rcases hfeas with ⟨_, hScard, _, hHcard⟩
  obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp hScard
  obtain ⟨c, rfl⟩ := Finset.card_eq_one.mp hHcard
  rw [ContextDependentBillboardInstance.influence_eq,
    ContextDependentBillboardInstance.influence_eq]
  dsimp only [counterexampleInstance]
  rw [counterexample_opt_influence, aggregatedInfluence_eq_sum]
  simp only [tagAggProb_eq_one_sub_prod_prod, Finset.prod_singleton, sub_sub_cancel,
    Fin.sum_univ_two]
  have hle : ∀ u : Fin 2, counterexamplePr M δ u b c ≤ 1 - δ := by
    intro u
    unfold counterexamplePr
    split_ifs <;> linarith
  linarith [hle 0, hle 1]

/-- Any slot-tag pair `(S, H')` with `|S| ≤ 2`, `|H'| ≤ 2`, and avoiding `(optSlot M, optTag M)`
attains aggregated influence at most `16 * δ`. -/
private theorem influence_le_sixteen_mul_of_avoids_opt {M : ℕ} {δ : ℝ}
    (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4)
    {S H' : Finset (Fin (M + 2))} (hScard : S.card ≤ 2) (hHcard : H'.card ≤ 2)
    (havoid : optSlot M ∉ S ∨ optTag M ∉ H') :
    aggregatedInfluence (Finset.univ : Finset (Fin 2)) (counterexamplePr M δ) S H' ≤ 16 * δ := by
  have hpair_le : ∀ u : Fin 2, ∀ p ∈ S ×ˢ H', counterexamplePr M δ u p.1 p.2 ≤ 2 * δ := by
    intro u p hp
    have hpS : p.1 ∈ S := (Finset.mem_product.mp hp).1
    have hpH : p.2 ∈ H' := (Finset.mem_product.mp hp).2
    have hnot : ¬ (p.1 = optSlot M ∧ p.2 = optTag M) := by
      rintro ⟨h1, h2⟩
      rcases havoid with hS | hH
      · exact hS (h1 ▸ hpS)
      · exact hH (h2 ▸ hpH)
    unfold counterexamplePr
    simp only [hnot, ↓reduceIte]
    split_ifs <;> linarith
  have huser : ∀ u : Fin 2, tagAggProb (counterexamplePr M δ) u S H' ≤ 8 * δ := by
    intro u
    have hprod_ge : (1 - 2 * δ) ^ (S ×ˢ H').card ≤
        ∏ p ∈ S ×ˢ H', (1 - counterexamplePr M δ u p.1 p.2) := by
      calc
        (1 - 2 * δ) ^ (S ×ˢ H').card = ∏ _p ∈ S ×ˢ H', (1 - 2 * δ) := by simp
        _ ≤ ∏ p ∈ S ×ˢ H', (1 - counterexamplePr M δ u p.1 p.2) :=
          Finset.prod_le_prod₀ (fun _ _ => by linarith) (fun p hp => by linarith [hpair_le u p hp])
    have hbern : 1 - ((S ×ˢ H').card : ℝ) * (2 * δ) ≤ (1 - 2 * δ) ^ (S ×ˢ H').card := by
      simpa [sub_eq_add_neg, mul_neg] using
        one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -(2 * δ)) (S ×ˢ H').card
    have hcard4 : ((S ×ˢ H').card : ℝ) ≤ 4 := by
      have hnat : (S ×ˢ H').card ≤ 4 := by
        rw [Finset.card_product]
        exact Nat.mul_le_mul hScard hHcard
      exact_mod_cast hnat
    have hmul : ((S ×ˢ H').card : ℝ) * (2 * δ) ≤ 8 * δ := by nlinarith
    rw [tagAggProb_eq_one_sub_prod_product]
    linarith
  rw [aggregatedInfluence_eq_sum, Fin.sum_univ_two]
  linarith [huser 0, huser 1]

/-- On fixed `{defaultTag M}`, every decoy slot (`2 ≤ d.val`) strictly beats `optSlot M`. -/
private theorem decoy_slot_beats_optSlot {M : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4)
    {d : Fin (M + 2)} (hd : 2 ≤ d.val) :
    aggregatedInfluence (Finset.univ : Finset (Fin 2)) (counterexamplePr M δ)
        (insert (optSlot M) {defaultSlot M}) {defaultTag M} <
      aggregatedInfluence (Finset.univ : Finset (Fin 2)) (counterexamplePr M δ)
        (insert d {defaultSlot M}) {defaultTag M} := by
  have hopt_ne : optSlot M ≠ defaultSlot M := by
    intro h
    have := congrArg Fin.val h
    simp [optSlot, defaultSlot] at this
  have hd_ne : d ≠ defaultSlot M := by
    intro h
    have hv : d.val = (defaultSlot M).val := congrArg Fin.val h
    change d.val = 0 at hv
    omega
  have hdef_ne_opt : defaultTag M ≠ optTag M := by
    intro h
    have := congrArg Fin.val h
    simp [defaultTag, optTag] at this
  have hval_opt :
      aggregatedInfluence (Finset.univ : Finset (Fin 2)) (counterexamplePr M δ)
        (insert (optSlot M) {defaultSlot M}) {defaultTag M} = 2 * (1 - (1 - δ) * (1 - δ)) := by
    rw [aggregatedInfluence_eq_sum]
    simp only [tagAggProb_eq_one_sub_prod_prod, Finset.prod_singleton,
      Finset.prod_insert (Finset.notMem_singleton.mpr hopt_ne), Fin.sum_univ_two]
    have h1 : ∀ u : Fin 2, counterexamplePr M δ u (optSlot M) (defaultTag M) = δ := by
      intro u
      unfold counterexamplePr
      simp [defaultSlot, optSlot, defaultTag, optTag]
    have h2 : ∀ u : Fin 2, counterexamplePr M δ u (defaultSlot M) (defaultTag M) = δ := by
      intro u
      unfold counterexamplePr
      simp [defaultSlot, optSlot, defaultTag, optTag]
    simp only [h1, h2]
    ring
  have hval_d :
      aggregatedInfluence (Finset.univ : Finset (Fin 2)) (counterexamplePr M δ)
        (insert d {defaultSlot M}) {defaultTag M} = 2 * (1 - (1 - 2 * δ) * (1 - δ)) := by
    rw [aggregatedInfluence_eq_sum]
    simp only [tagAggProb_eq_one_sub_prod_prod, Finset.prod_singleton,
      Finset.prod_insert (Finset.notMem_singleton.mpr hd_ne), Fin.sum_univ_two]
    have h1 : ∀ u : Fin 2, counterexamplePr M δ u d (defaultTag M) = 2 * δ := by
      intro u
      have hnot : ¬ (d = optSlot M ∧ defaultTag M = optTag M) := fun h => hdef_ne_opt h.2
      simp [counterexamplePr, hnot, hd]
    have h2 : ∀ u : Fin 2, counterexamplePr M δ u (defaultSlot M) (defaultTag M) = δ := by
      intro u
      unfold counterexamplePr
      simp [defaultSlot, optSlot, defaultTag, optTag]
    simp only [h1, h2]
    ring
  rw [hval_opt, hval_d]
  nlinarith

/-- On fixed `{defaultSlot M}`, every decoy tag (`2 ≤ d.val`) strictly beats `optTag M`. -/
private theorem decoy_tag_beats_optTag {M : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4)
    {d : Fin (M + 2)} (hd : 2 ≤ d.val) :
    aggregatedInfluence (Finset.univ : Finset (Fin 2)) (counterexamplePr M δ)
        {defaultSlot M} (insert (optTag M) {defaultTag M}) <
      aggregatedInfluence (Finset.univ : Finset (Fin 2)) (counterexamplePr M δ)
        {defaultSlot M} (insert d {defaultTag M}) := by
  have hopt_ne : optTag M ≠ defaultTag M := by
    intro h
    have := congrArg Fin.val h
    simp [optTag, defaultTag] at this
  have hd_ne : d ≠ defaultTag M := by
    intro h
    have hv : d.val = (defaultTag M).val := congrArg Fin.val h
    change d.val = 0 at hv
    omega
  have hdef_ne_opt : defaultSlot M ≠ optSlot M := by
    intro h
    have := congrArg Fin.val h
    simp [defaultSlot, optSlot] at this
  have hval_opt :
      aggregatedInfluence (Finset.univ : Finset (Fin 2)) (counterexamplePr M δ)
        {defaultSlot M} (insert (optTag M) {defaultTag M}) = 2 * (1 - (1 - δ) * (1 - δ)) := by
    rw [aggregatedInfluence_eq_sum]
    simp only [tagAggProb_eq_one_sub_prod_prod_comm, Finset.prod_singleton,
      Finset.prod_insert (Finset.notMem_singleton.mpr hopt_ne), Fin.sum_univ_two]
    have h1 : ∀ u : Fin 2, counterexamplePr M δ u (defaultSlot M) (optTag M) = δ := by
      intro u
      unfold counterexamplePr
      simp [defaultSlot, optSlot, defaultTag, optTag]
    have h2 : ∀ u : Fin 2, counterexamplePr M δ u (defaultSlot M) (defaultTag M) = δ := by
      intro u
      unfold counterexamplePr
      simp [defaultSlot, optSlot, defaultTag, optTag]
    simp only [h1, h2]
    ring
  have hval_d :
      aggregatedInfluence (Finset.univ : Finset (Fin 2)) (counterexamplePr M δ)
        {defaultSlot M} (insert d {defaultTag M}) = 2 * (1 - (1 - 2 * δ) * (1 - δ)) := by
    rw [aggregatedInfluence_eq_sum]
    simp only [tagAggProb_eq_one_sub_prod_prod_comm, Finset.prod_singleton,
      Finset.prod_insert (Finset.notMem_singleton.mpr hd_ne), Fin.sum_univ_two]
    have h1 : ∀ u : Fin 2, counterexamplePr M δ u (defaultSlot M) d = 2 * δ := by
      intro u
      have hnot : ¬ (defaultSlot M = optSlot M ∧ d = optTag M) := fun h => hdef_ne_opt h.1
      simp [counterexamplePr, hnot, hd]
    have h2 : ∀ u : Fin 2, counterexamplePr M δ u (defaultSlot M) (defaultTag M) = δ := by
      intro u
      unfold counterexamplePr
      simp [defaultSlot, optSlot, defaultTag, optTag]
    simp only [h1, h2]
    ring
  rw [hval_opt, hval_d]
  nlinarith

/-- One step of `submodularGreedyStep` on a list `u` adds at most one element to `S`. -/
private theorem card_submodularGreedyStep_le {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (u : List α) (S : Finset α) :
    (submodularGreedyStep f u S).card ≤ S.card + 1 := by
  unfold submodularGreedyStep
  cases u.filter (· ∉ S) with
  | nil => exact Nat.le_succ _
  | cons c₀ cs => exact Finset.card_insert_le _ S

/-- On any sample `R ⊆ xs.toFinset \ {s₀}` containing an element `d` strictly beating `x₀`,
`submodularGreedyStep f (xs.filter (· ∈ R)) {s₀}` cannot contain `x₀` (provided `x₀ ≠ s₀`). -/
private theorem notMem_submodularGreedyStep_of_strictly_beaten {α : Type*} [DecidableEq α]
    {f : Finset α → ℝ} {xs : List α} {R : Finset α} {s₀ x₀ d : α}
    (hRsub : R ⊆ xs.toFinset \ {s₀}) (hx0_ne : x₀ ≠ s₀) (hdR : d ∈ R)
    (hbeat : f (insert x₀ {s₀}) < f (insert d {s₀})) :
    x₀ ∉ submodularGreedyStep f (xs.filter (· ∈ R)) {s₀} := by
  have hd_xs : d ∈ xs := List.mem_toFinset.mp (Finset.mem_sdiff.mp (hRsub hdR)).1
  have hd_not : d ∉ ({s₀} : Finset α) := (Finset.mem_sdiff.mp (hRsub hdR)).2
  have hd_filt : d ∈ xs.filter (· ∈ R) := List.mem_filter.mpr ⟨hd_xs, decide_eq_true hdR⟩
  have hmax : f (insert d {s₀}) ≤ f (submodularGreedyStep f (xs.filter (· ∈ R)) {s₀}) :=
    submodularGreedyStep_max f (xs.filter (· ∈ R)) {s₀} hd_filt hd_not
  have hfilt_ne : ((xs.filter (· ∈ R)).filter (· ∉ ({s₀} : Finset α))) ≠ [] := by
    intro hnil
    have : d ∈ (xs.filter (· ∈ R)).filter (· ∉ ({s₀} : Finset α)) :=
      List.mem_filter.mpr ⟨hd_filt, decide_eq_true hd_not⟩
    rw [hnil] at this
    cases this
  unfold submodularGreedyStep at hmax ⊢
  cases hcase : (xs.filter (· ∈ R)).filter (· ∉ ({s₀} : Finset α)) with
  | nil => exact absurd hcase hfilt_ne
  | cons c₀ cs =>
    rw [hcase] at hmax
    intro hxmem
    rw [Finset.mem_insert, Finset.mem_singleton] at hxmem
    rcases hxmem with rfl | hx_eq
    · linarith
    · exact hx0_ne hx_eq

/-- Every outcome `(S^A, H^A)` in the support of Algorithm 1 on the counterexample instance with
`r ≥ 2` has aggregated influence at most `16 * δ`. -/
private theorem counterexample_algorithm1_support_le {M : ℕ} {δ ε : ℝ}
    (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4)
    (hr2 : 2 ≤ stochasticSampleSize (M + 1) (M + 1) 1 ε) :
    ∀ p ∈ (algorithm1PMF (Finset.univ : Finset (Fin 2)) (counterexamplePr M δ)
        (slotCandidates M) (tagCandidates M) (defaultSlot M) (defaultTag M) 1 1 ε).support,
      aggregatedInfluence (Finset.univ : Finset (Fin 2)) (counterexamplePr M δ) p.1 p.2 ≤
        16 * δ := by
  have hslot_sdiff :
      (slotCandidates M).toFinset \ {defaultSlot M} = (slotCandidates M).toFinset := by
    ext b
    simp [mem_slotCandidates_iff]
  have htag_sdiff : (tagCandidates M).toFinset \ {defaultTag M} = (tagCandidates M).toFinset := by
    ext c
    simp [mem_tagCandidates_iff]
  have hoptS_ne : optSlot M ≠ defaultSlot M := by
    intro h; have := congrArg Fin.val h; simp [optSlot, defaultSlot] at this
  have hoptH_ne : optTag M ≠ defaultTag M := by
    intro h; have := congrArg Fin.val h; simp [optTag, defaultTag] at this
  have hb1 : ∀ p ∈ (algorithm1Branch1PMF (Finset.univ : Finset (Fin 2)) (counterexamplePr M δ)
      (slotCandidates M) (tagCandidates M) (defaultSlot M) (defaultTag M) 1 1 ε).support,
      aggregatedInfluence (Finset.univ : Finset (Fin 2)) (counterexamplePr M δ) p.1 p.2 ≤
        16 * δ := by
    intro p hp
    obtain ⟨hS'sup, hH'sup⟩ := mem_support_algorithm1Branch1PMF hp
    rw [stochasticGreedyLoopPMF_one] at hS'sup hH'sup
    obtain ⟨R, hRmem, hS'eq⟩ := mem_support_stochasticGreedyStepPMF hS'sup
    obtain ⟨RH, -, hH'eq⟩ := mem_support_stochasticGreedyStepPMF hH'sup
    have hS'card : p.1.card ≤ 2 := by
      rw [hS'eq]
      exact (card_submodularGreedyStep_le _ _ _).trans (by simp)
    have hH'card : p.2.card ≤ 2 := by
      rw [hH'eq]
      exact (card_submodularGreedyStep_le _ _ _).trans (by simp)
    rw [Finset.mem_powersetCard] at hRmem
    have hRcard : 2 ≤ R.card := by
      rw [hRmem.2, hslot_sdiff, card_slotCandidates]
      exact hr2
    have hex_decoy : ∃ d ∈ R, 2 ≤ d.val := by
      by_contra hnone
      push Not at hnone
      have hsub : R ⊆ {optSlot M} := by
        intro x hx
        have hxne : x ≠ defaultSlot M :=
          mem_slotCandidates_iff.mp (List.mem_toFinset.mp ((hRmem.1.trans Finset.sdiff_subset) hx))
        have hlt2 : x.val < 2 := hnone x hx
        have hne0 : x.val ≠ 0 := fun h0 => hxne (Fin.ext h0)
        rw [Finset.mem_singleton]
        apply Fin.ext
        change x.val = 1
        omega
      have := Finset.card_le_card hsub
      rw [Finset.card_singleton] at this
      omega
    obtain ⟨d, hdR, hd2⟩ := hex_decoy
    have hnotOpt : optSlot M ∉ p.1 := by
      rw [hS'eq]
      exact notMem_submodularGreedyStep_of_strictly_beaten hRmem.1 hoptS_ne hdR
        (decoy_slot_beats_optSlot hδ0 hδ4 hd2)
    exact influence_le_sixteen_mul_of_avoids_opt hδ0 hδ4 hS'card hH'card (Or.inl hnotOpt)
  have hb2 : ∀ p ∈ (algorithm1Branch2PMF (Finset.univ : Finset (Fin 2)) (counterexamplePr M δ)
      (slotCandidates M) (tagCandidates M) (defaultSlot M) (defaultTag M) 1 1 ε).support,
      aggregatedInfluence (Finset.univ : Finset (Fin 2)) (counterexamplePr M δ) p.1 p.2 ≤
        16 * δ := by
    intro p hp
    obtain ⟨hH''sup, hS''sup⟩ := mem_support_algorithm1Branch2PMF hp
    rw [stochasticGreedyLoopPMF_one] at hH''sup hS''sup
    obtain ⟨R, hRmem, hH''eq⟩ := mem_support_stochasticGreedyStepPMF hH''sup
    obtain ⟨RS, -, hS''eq⟩ := mem_support_stochasticGreedyStepPMF hS''sup
    have hH''card : p.2.card ≤ 2 := by
      rw [hH''eq]
      exact (card_submodularGreedyStep_le _ _ _).trans (by simp)
    have hS''card : p.1.card ≤ 2 := by
      rw [hS''eq]
      exact (card_submodularGreedyStep_le _ _ _).trans (by simp)
    rw [Finset.mem_powersetCard] at hRmem
    have hRcard : 2 ≤ R.card := by
      rw [hRmem.2, htag_sdiff, card_tagCandidates]
      exact hr2
    have hex_decoy : ∃ d ∈ R, 2 ≤ d.val := by
      by_contra hnone
      push Not at hnone
      have hsub : R ⊆ {optTag M} := by
        intro x hx
        have hxne : x ≠ defaultTag M :=
          mem_tagCandidates_iff.mp (List.mem_toFinset.mp ((hRmem.1.trans Finset.sdiff_subset) hx))
        have hlt2 : x.val < 2 := hnone x hx
        have hne0 : x.val ≠ 0 := fun h0 => hxne (Fin.ext h0)
        rw [Finset.mem_singleton]
        apply Fin.ext
        change x.val = 1
        omega
      have := Finset.card_le_card hsub
      rw [Finset.card_singleton] at this
      omega
    obtain ⟨d, hdR, hd2⟩ := hex_decoy
    have hnotOpt : optTag M ∉ p.2 := by
      rw [hH''eq]
      exact notMem_submodularGreedyStep_of_strictly_beaten hRmem.1 hoptH_ne hdR
        (decoy_tag_beats_optTag hδ0 hδ4 hd2)
    exact influence_le_sixteen_mul_of_avoids_opt hδ0 hδ4 hS''card hH''card (Or.inr hnotOpt)
  intro p hp
  rcases mem_support_algorithm1PMF hp with hp1 | hp2
  · exact hb1 p hp1
  · exact hb2 p hp2

end CounterexampleFamily

/-! ### Standing-Hypothesis Non-Vacuity and Case-2 Refutation of Theorem 2 (`Th:3`) -/

section Theorem3Refutation

/-- **Joint non-vacuity of the standing and local hypotheses of Theorem 2 (`Th:3`)**:
there exists a non-degenerate instance with `2` users, `3` selectable slots, `3` selectable tags,
strictly positive tag-specific probabilities `Pr(u, b | c) ∈ (0, 1)`, budgets `k = 1`, `ℓ = 1`,
`ε = 1 / 100 ∈ (0, 1 - 1/e)`, and an optimal feasible selection `(Sopt, Hopt)` with positive
aggregated influence. -/
theorem theorem_3_standing_hypotheses_nonvacuous :
    ∃ (I : ContextDependentBillboardInstance (Fin 2) (Fin 4) (Fin 4))
      (Sopt Hopt : Finset (Fin 4)) (ε : ℝ),
      2 ≤ I.users.card ∧ 2 ≤ I.slots.card ∧ 2 ≤ I.tags.card ∧
      0 < I.k ∧ 0 < I.ℓ ∧
      (∀ u b c, 0 < I.pr u b c ∧ I.pr u b c < 1) ∧
      0 < ε ∧ ε < 1 - Real.exp (-1) ∧
      IsOptimalSelection I Sopt Hopt ∧
      0 < I.influence Sopt Hopt := by
  have hδ0 : (0 : ℝ) < 1 / 10 := by norm_num
  have hδ4 : (1 : ℝ) / 10 < 1 / 4 := by norm_num
  let I := counterexampleInstance 2 hδ0 hδ4
  have hopt := counterexample_isOptimal 2 hδ0 hδ4
  have hpos : 0 < I.influence {optSlot 2} {optTag 2} := by
    rw [ContextDependentBillboardInstance.influence_eq]
    dsimp only [I, counterexampleInstance]
    rw [counterexample_opt_influence]
    norm_num
  have hεlt : (1 : ℝ) / 100 < 1 - Real.exp (-1) := by
    have hexp : Real.exp (-1) ≤ 1 / 2 := by
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by
        linarith [Real.add_one_le_exp (1 : ℝ)]
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num) h2
    linarith
  refine ⟨I, {optSlot 2}, {optTag 2}, 1 / 100, ?_, ?_, ?_,
    by simp [I, counterexampleInstance], by simp [I, counterexampleInstance],
    counterexamplePr_mem_Ioo 2 hδ0 hδ4, by norm_num, hεlt, hopt, hpos⟩
  · change 2 ≤ (Finset.univ : Finset (Fin 2)).card
    simp
  · change 2 ≤ (slotCandidates 2).toFinset.card
    rw [card_slotCandidates]
    omega
  · change 2 ≤ (tagCandidates 2).toFinset.card
    rw [card_tagCandidates]
    omega

/-- **Refutation of Theorem 2 (`Th:3`, `main.tex:201-203`) for every positive factor**:
for every `ε ∈ (0, 1)` and every target factor `c > 0`, there exists a valid instance with `2`
users, `M + 1 ≥ 3` selectable slots, `M + 1 ≥ 3` selectable tags, strictly positive probabilities
`Pr(u, b | c) ∈ (0, 1)`, budgets `k = 1`, `ℓ = 1`, and an optimal feasible pair `(Sopt, Hopt)`
such that **both** every realization in the support of Algorithm 1 (`algorithm1PMF`) **and** its
expected aggregated influence are strictly less than `c * Φ(Sopt, Hopt)`. -/
theorem theorem_3_refuted_algorithm1_any_factor {ε c : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hc : 0 < c) :
    ∃ (M : ℕ) (δ : ℝ) (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4),
      2 ≤ M ∧
      (∀ u b t, 0 < counterexamplePr M δ u b t ∧ counterexamplePr M δ u b t < 1) ∧
      IsOptimalSelection (counterexampleInstance M hδ0 hδ4) {optSlot M} {optTag M} ∧
      (∀ p ∈ (algorithm1PMF (Finset.univ : Finset (Fin 2)) (counterexamplePr M δ)
          (slotCandidates M) (tagCandidates M) (defaultSlot M) (defaultTag M) 1 1 ε).support,
        aggregatedInfluence (Finset.univ : Finset (Fin 2)) (counterexamplePr M δ) p.1 p.2 <
          c * aggregatedInfluence (Finset.univ : Finset (Fin 2)) (counterexamplePr M δ)
            {optSlot M} {optTag M}) ∧
      pmfExpect
        (algorithm1PMF (Finset.univ : Finset (Fin 2)) (counterexamplePr M δ)
          (slotCandidates M) (tagCandidates M) (defaultSlot M) (defaultTag M) 1 1 ε)
        (fun p =>
          aggregatedInfluence (Finset.univ : Finset (Fin 2)) (counterexamplePr M δ) p.1 p.2) <
        c * aggregatedInfluence (Finset.univ : Finset (Fin 2)) (counterexamplePr M δ)
          {optSlot M} {optTag M} := by
  have hlog_pos : 0 < Real.log (1 / ε) := Real.log_pos ((one_lt_div hε0).mpr hε1)
  let M : ℕ := ⌈2 / Real.log (1 / ε)⌉₊ + 2
  have hM2 : 2 ≤ M := by omega
  have hceil2 : 2 ≤ ⌈((M + 1 : ℕ) : ℝ) / (1 : ℕ) * Real.log (1 / ε)⌉₊ := by
    have hgt1 : ((1 : ℕ) : ℝ) < ((M + 1 : ℕ) : ℝ) / (1 : ℕ) * Real.log (1 / ε) := by
      have hMge : 2 / Real.log (1 / ε) ≤ (M : ℝ) := by
        have h1 : 2 / Real.log (1 / ε) ≤ (⌈2 / Real.log (1 / ε)⌉₊ : ℝ) := Nat.le_ceil _
        have h2 : (⌈2 / Real.log (1 / ε)⌉₊ : ℝ) ≤ (M : ℝ) := by
          exact_mod_cast (by omega : ⌈2 / Real.log (1 / ε)⌉₊ ≤ M)
        linarith
      have hmul : (2 : ℝ) ≤ (M : ℝ) * Real.log (1 / ε) := by
        calc
          (2 : ℝ) = (2 / Real.log (1 / ε)) * Real.log (1 / ε) := by
            field_simp [hlog_pos.ne']
          _ ≤ (M : ℝ) * Real.log (1 / ε) := mul_le_mul_of_nonneg_right hMge hlog_pos.le
      have hlt : (M : ℝ) * Real.log (1 / ε) < ((M + 1 : ℕ) : ℝ) * Real.log (1 / ε) := by
        apply mul_lt_mul_of_pos_right _ hlog_pos
        exact_mod_cast (by omega : M < M + 1)
      simp only [Nat.cast_one, div_one]
      linarith
    exact Nat.lt_ceil.mpr hgt1
  have hr2 : 2 ≤ stochasticSampleSize (M + 1) (M + 1) 1 ε :=
    le_stochasticSampleSize_iff.mpr ⟨by omega, hceil2⟩
  let δ : ℝ := min (1 / 8) (c / (16 + 2 * c))
  have hδ0 : 0 < δ := lt_min (by norm_num) (div_pos hc (by linarith))
  have hδ4 : δ < 1 / 4 := (min_le_left _ _).trans_lt (by norm_num)
  have hδ_bound : 16 * δ < c * (2 * (1 - δ)) := by
    have hle : δ ≤ c / (16 + 2 * c) := min_le_right _ _
    have hden : 0 < 16 + 2 * c := by linarith
    have hmul : δ * (16 + 2 * c) ≤ c := (le_div_iff₀ hden).mp hle
    linarith
  have hsup := counterexample_algorithm1_support_le hδ0 hδ4 hr2
  have hsup_lt :
      ∀ p ∈ (algorithm1PMF (Finset.univ : Finset (Fin 2)) (counterexamplePr M δ)
          (slotCandidates M) (tagCandidates M) (defaultSlot M) (defaultTag M) 1 1 ε).support,
        aggregatedInfluence (Finset.univ : Finset (Fin 2)) (counterexamplePr M δ) p.1 p.2 <
          c * aggregatedInfluence (Finset.univ : Finset (Fin 2)) (counterexamplePr M δ)
            {optSlot M} {optTag M} := by
    intro p hp
    rw [counterexample_opt_influence]
    exact (hsup p hp).trans_lt hδ_bound
  have hexp_lt :
      pmfExpect
        (algorithm1PMF (Finset.univ : Finset (Fin 2)) (counterexamplePr M δ)
          (slotCandidates M) (tagCandidates M) (defaultSlot M) (defaultTag M) 1 1 ε)
        (fun p =>
          aggregatedInfluence (Finset.univ : Finset (Fin 2)) (counterexamplePr M δ) p.1 p.2) <
        c * aggregatedInfluence (Finset.univ : Finset (Fin 2)) (counterexamplePr M δ)
          {optSlot M} {optTag M} := by
    rw [counterexample_opt_influence]
    exact (pmfExpect_le_of_support _ hsup).trans_lt hδ_bound
  exact ⟨M, δ, hδ0, hδ4, hM2, counterexamplePr_mem_Ioo M hδ0 hδ4,
    counterexample_isOptimal M hδ0 hδ4, hsup_lt, hexp_lt⟩

/-- **Direct Case-2 Refutation of Theorem 2 (`Th:3`, `main.tex:201-203`)**:
for every `ε ∈ (0, 1 - 1/e)`, the claimed `(1 - 1/e - ε)²` approximation guarantee of Algorithm 1
is **false** (both on every outcome in the support and in expectation) on a valid
strictly-positive-probability instance. -/
theorem theorem_3_refuted_algorithm1 {ε : ℝ}
    (hε0 : 0 < ε) (hεlt : ε < 1 - Real.exp (-1)) :
    ∃ (M : ℕ) (δ : ℝ) (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4),
      2 ≤ M ∧
      (∀ u b t, 0 < counterexamplePr M δ u b t ∧ counterexamplePr M δ u b t < 1) ∧
      IsOptimalSelection (counterexampleInstance M hδ0 hδ4) {optSlot M} {optTag M} ∧
      (∀ p ∈ (algorithm1PMF (Finset.univ : Finset (Fin 2)) (counterexamplePr M δ)
          (slotCandidates M) (tagCandidates M) (defaultSlot M) (defaultTag M) 1 1 ε).support,
        aggregatedInfluence (Finset.univ : Finset (Fin 2)) (counterexamplePr M δ) p.1 p.2 <
          (1 - Real.exp (-1) - ε) ^ 2 *
            aggregatedInfluence (Finset.univ : Finset (Fin 2)) (counterexamplePr M δ)
              {optSlot M} {optTag M}) ∧
      pmfExpect
        (algorithm1PMF (Finset.univ : Finset (Fin 2)) (counterexamplePr M δ)
          (slotCandidates M) (tagCandidates M) (defaultSlot M) (defaultTag M) 1 1 ε)
        (fun p =>
          aggregatedInfluence (Finset.univ : Finset (Fin 2)) (counterexamplePr M δ) p.1 p.2) <
        (1 - Real.exp (-1) - ε) ^ 2 *
          aggregatedInfluence (Finset.univ : Finset (Fin 2)) (counterexamplePr M δ)
            {optSlot M} {optTag M} := by
  have hε1 : ε < 1 := by linarith [Real.exp_pos (-1)]
  have hc : 0 < (1 - Real.exp (-1) - ε) ^ 2 := sq_pos_of_pos (sub_pos.mpr hεlt)
  exact theorem_3_refuted_algorithm1_any_factor hε0 hε1 hc

/-- **Refutation of Theorem 2 (`Th:3`) at Algorithm 1's hardcoded parameter `ε = 0.01`**
(`main.tex:156, 201-203`). -/
theorem theorem_3_refuted_algorithm1_default_eps :
    ∃ (M : ℕ) (δ : ℝ) (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4),
      2 ≤ M ∧
      (∀ u b t, 0 < counterexamplePr M δ u b t ∧ counterexamplePr M δ u b t < 1) ∧
      IsOptimalSelection (counterexampleInstance M hδ0 hδ4) {optSlot M} {optTag M} ∧
      pmfExpect
        (algorithm1PMF (Finset.univ : Finset (Fin 2)) (counterexamplePr M δ)
          (slotCandidates M) (tagCandidates M) (defaultSlot M) (defaultTag M) 1 1 (1 / 100))
        (fun p =>
          aggregatedInfluence (Finset.univ : Finset (Fin 2)) (counterexamplePr M δ) p.1 p.2) <
        (1 - Real.exp (-1) - (1 : ℝ) / 100) ^ 2 *
          aggregatedInfluence (Finset.univ : Finset (Fin 2)) (counterexamplePr M δ)
            {optSlot M} {optTag M} := by
  have hεlt : (1 : ℝ) / 100 < 1 - Real.exp (-1) := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hexp : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num) h2
    linarith
  obtain ⟨M, δ, hδ0, hδ4, hM2, hpr, hopt, -, hexp⟩ :=
    theorem_3_refuted_algorithm1 (by norm_num : (0 : ℝ) < 1 / 100) hεlt
  exact ⟨M, δ, hδ0, hδ4, hM2, hpr, hopt, hexp⟩

/-! ### Structural Irreparability: Incremental Greedy and Exact Orthant-Wise Optimization -/

/-- Exact global solution to the four orthant-wise subproblems (Eqs. 5–8, `main.tex:130-143`):
`S₁` maximizes `Φ(S ∪ {s₀}, {h₀})` over `|S| = k`, `H₁` maximizes `Φ(S₁ ∪ {s₀}, H ∪ {h₀})` over
`|H| = ℓ`, `H₂` maximizes `Φ({s₀}, H ∪ {h₀})` over `|H| = ℓ`, and `S₂` maximizes
`Φ(S ∪ {s₀}, H₂ ∪ {h₀})` over `|S| = k`. -/
def IsExactOrthantSolution {U B H : Type*} [DecidableEq B] [DecidableEq H]
    (I : ContextDependentBillboardInstance U B H) (s₀ : B) (h₀ : H)
    (S₁ S₂ : Finset B) (H₁ H₂ : Finset H) : Prop :=
  (S₁ ⊆ I.slots ∧ S₁.card = I.k ∧
    ∀ S, S ⊆ I.slots → S.card = I.k →
      I.influence (S ∪ {s₀}) {h₀} ≤ I.influence (S₁ ∪ {s₀}) {h₀}) ∧
  (H₁ ⊆ I.tags ∧ H₁.card = I.ℓ ∧
    ∀ H', H' ⊆ I.tags → H'.card = I.ℓ →
      I.influence (S₁ ∪ {s₀}) (H' ∪ {h₀}) ≤ I.influence (S₁ ∪ {s₀}) (H₁ ∪ {h₀})) ∧
  (H₂ ⊆ I.tags ∧ H₂.card = I.ℓ ∧
    ∀ H', H' ⊆ I.tags → H'.card = I.ℓ →
      I.influence {s₀} (H' ∪ {h₀}) ≤ I.influence {s₀} (H₂ ∪ {h₀})) ∧
  (S₂ ⊆ I.slots ∧ S₂.card = I.k ∧
    ∀ S, S ⊆ I.slots → S.card = I.k →
      I.influence (S ∪ {s₀}) (H₂ ∪ {h₀}) ≤ I.influence (S₂ ∪ {s₀}) (H₂ ∪ {h₀}))

/-- **Even exact global optimization of Equations (5)–(8) (`main.tex:130-143`) has no positive
constant approximation ratio**: for every `c > 0`, there exists a valid
strictly-positive-probability instance where **every** exact orthant-wise solution
`(S₁, H₁), (S₂, H₂)` satisfies
`max Φ(S₁ ∪ {s₀}, H₁ ∪ {h₀}) Φ(S₂ ∪ {s₀}, H₂ ∪ {h₀}) < c * Φ(OPT)`. -/
theorem orthant_exact_no_constant_approx {c : ℝ} (hc : 0 < c) :
    ∃ (δ : ℝ) (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4),
      (∀ u b t, 0 < counterexamplePr 2 δ u b t ∧ counterexamplePr 2 δ u b t < 1) ∧
      IsOptimalSelection (counterexampleInstance 2 hδ0 hδ4) {optSlot 2} {optTag 2} ∧
      ∀ S₁ S₂ H₁ H₂,
        IsExactOrthantSolution (counterexampleInstance 2 hδ0 hδ4)
          (defaultSlot 2) (defaultTag 2) S₁ S₂ H₁ H₂ →
        max (aggregatedInfluence (Finset.univ : Finset (Fin 2)) (counterexamplePr 2 δ)
              (S₁ ∪ {defaultSlot 2}) (H₁ ∪ {defaultTag 2}))
            (aggregatedInfluence (Finset.univ : Finset (Fin 2)) (counterexamplePr 2 δ)
              (S₂ ∪ {defaultSlot 2}) (H₂ ∪ {defaultTag 2})) <
          c * aggregatedInfluence (Finset.univ : Finset (Fin 2)) (counterexamplePr 2 δ)
            {optSlot 2} {optTag 2} := by
  let δ : ℝ := min (1 / 8) (c / (16 + 2 * c))
  have hδ0 : 0 < δ := lt_min (by norm_num) (div_pos hc (by linarith))
  have hδ4 : δ < 1 / 4 := (min_le_left _ _).trans_lt (by norm_num)
  have hδ_bound : 16 * δ < c * (2 * (1 - δ)) := by
    have hle : δ ≤ c / (16 + 2 * c) := min_le_right _ _
    have hmul : δ * (16 + 2 * c) ≤ c := (le_div_iff₀ (by linarith : 0 < 16 + 2 * c)).mp hle
    linarith
  let d₀ : Fin 4 := ⟨2, by omega⟩
  have hd₀_neS : d₀ ≠ defaultSlot 2 := by decide
  have hd₀_neH : d₀ ≠ defaultTag 2 := by decide
  have hd₀_slot : ({d₀} : Finset (Fin 4)) ⊆ (slotCandidates 2).toFinset :=
    Finset.singleton_subset_iff.mpr (List.mem_toFinset.mpr (mem_slotCandidates_iff.mpr hd₀_neS))
  have hd₀_tag : ({d₀} : Finset (Fin 4)) ⊆ (tagCandidates 2).toFinset :=
    Finset.singleton_subset_iff.mpr (List.mem_toFinset.mpr (mem_tagCandidates_iff.mpr hd₀_neH))
  refine ⟨δ, hδ0, hδ4, counterexamplePr_mem_Ioo 2 hδ0 hδ4, counterexample_isOptimal 2 hδ0 hδ4,
    fun S₁ S₂ H₁ H₂ ⟨⟨_, hS₁card, hS₁max⟩, ⟨_, hH₁card, _⟩,
      ⟨_, hH₂card, hH₂max⟩, ⟨_, hS₂card, _⟩⟩ => ?_⟩
  have hk1 : (counterexampleInstance 2 hδ0 hδ4).k = 1 := rfl
  have hℓ1 : (counterexampleInstance 2 hδ0 hδ4).ℓ = 1 := rfl
  rw [hk1] at hS₁card hS₂card
  rw [hℓ1] at hH₁card hH₂card
  rw [counterexample_opt_influence]
  apply max_lt
  · obtain ⟨b₁, rfl⟩ := Finset.card_eq_one.mp hS₁card
    have hb₁_ne_opt : b₁ ≠ optSlot 2 := by
      intro hEq
      subst hEq
      have hle := hS₁max {d₀} hd₀_slot (Finset.card_singleton d₀)
      rw [ContextDependentBillboardInstance.influence_eq,
        ContextDependentBillboardInstance.influence_eq] at hle
      dsimp only [counterexampleInstance] at hle
      simp only [Finset.singleton_union] at hle
      have hbeat := decoy_slot_beats_optSlot (M := 2) hδ0 hδ4 (d := d₀) (by decide)
      linarith
    have hnot : optSlot 2 ∉ ({b₁} : Finset (Fin 4)) ∪ {defaultSlot 2} := by
      simp only [Finset.mem_union, Finset.mem_singleton, not_or]
      exact ⟨hb₁_ne_opt.symm, by decide⟩
    have hc1 : (({b₁} : Finset (Fin 4)) ∪ {defaultSlot 2}).card ≤ 2 :=
      (Finset.card_union_le _ _).trans (by simp)
    have hc2 : (H₁ ∪ {defaultTag 2}).card ≤ 2 :=
      (Finset.card_union_le _ _).trans (by simp [hH₁card])
    exact (influence_le_sixteen_mul_of_avoids_opt hδ0 hδ4 hc1 hc2 (Or.inl hnot)).trans_lt hδ_bound
  · obtain ⟨c₂, rfl⟩ := Finset.card_eq_one.mp hH₂card
    have hc₂_ne_opt : c₂ ≠ optTag 2 := by
      intro hEq
      subst hEq
      have hle := hH₂max {d₀} hd₀_tag (Finset.card_singleton d₀)
      rw [ContextDependentBillboardInstance.influence_eq,
        ContextDependentBillboardInstance.influence_eq] at hle
      dsimp only [counterexampleInstance] at hle
      simp only [Finset.singleton_union] at hle
      have hbeat := decoy_tag_beats_optTag (M := 2) hδ0 hδ4 (d := d₀) (by decide)
      linarith
    have hnot : optTag 2 ∉ ({c₂} : Finset (Fin 4)) ∪ {defaultTag 2} := by
      simp only [Finset.mem_union, Finset.mem_singleton, not_or]
      exact ⟨hc₂_ne_opt.symm, by decide⟩
    have hc1 : (S₂ ∪ {defaultSlot 2}).card ≤ 2 :=
      (Finset.card_union_le _ _).trans (by simp [hS₂card])
    have hc2 : (({c₂} : Finset (Fin 4)) ∪ {defaultTag 2}).card ≤ 2 :=
      (Finset.card_union_le _ _).trans (by simp)
    exact (influence_le_sixteen_mul_of_avoids_opt hδ0 hδ4 hc1 hc2 (Or.inr hnot)).trans_lt hδ_bound

/-- **Orthant-Wise Incremental Greedy (`main.tex:127-143`) also admits no positive constant
approximation ratio**: for every `c > 0`, there exists a valid strictly-positive-probability
instance on which `orthantIncrementalGreedy` achieves strictly less than `c * Φ(Sopt, Hopt)`. -/
theorem orthant_incremental_greedy_no_constant_approx {c : ℝ} (hc : 0 < c) :
    ∃ (δ : ℝ) (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4),
      (∀ u b t, 0 < counterexamplePr 2 δ u b t ∧ counterexamplePr 2 δ u b t < 1) ∧
      IsOptimalSelection (counterexampleInstance 2 hδ0 hδ4) {optSlot 2} {optTag 2} ∧
      let res := orthantIncrementalGreedy (Finset.univ : Finset (Fin 2)) (counterexamplePr 2 δ)
        (slotCandidates 2) (tagCandidates 2) (defaultSlot 2) (defaultTag 2) 1 1
      aggregatedInfluence (Finset.univ : Finset (Fin 2)) (counterexamplePr 2 δ) res.1 res.2 <
        c * aggregatedInfluence (Finset.univ : Finset (Fin 2)) (counterexamplePr 2 δ)
          {optSlot 2} {optTag 2} := by
  obtain ⟨δ, hδ0, hδ4, hpr, hopt, hexact⟩ := orthant_exact_no_constant_approx hc
  let users : Finset (Fin 2) := Finset.univ
  let pr := counterexamplePr 2 δ
  let slots := slotCandidates 2
  let tags := tagCandidates 2
  let s₀ := defaultSlot 2
  let h₀ := defaultTag 2
  let S₁ := submodularGreedy (fun S => aggregatedInfluence users pr (S ∪ {s₀}) {h₀}) slots 1
  let H₁ := submodularGreedy (fun H' => aggregatedInfluence users pr (S₁ ∪ {s₀}) (H' ∪ {h₀})) tags 1
  let H₂ := submodularGreedy (fun H' => aggregatedInfluence users pr {s₀} (H' ∪ {h₀})) tags 1
  let S₂ := submodularGreedy (fun S => aggregatedInfluence users pr (S ∪ {s₀}) (H₂ ∪ {h₀})) slots 1
  have hS₁_sub : S₁ ⊆ slots.toFinset := submodularGreedy_subset_toFinset _ _ _
  have hH₁_sub : H₁ ⊆ tags.toFinset := submodularGreedy_subset_toFinset _ _ _
  have hH₂_sub : H₂ ⊆ tags.toFinset := submodularGreedy_subset_toFinset _ _ _
  have hS₂_sub : S₂ ⊆ slots.toFinset := submodularGreedy_subset_toFinset _ _ _
  have hS₁_card : S₁.card = 1 := by
    rw [card_submodularGreedy_eq_min, card_slotCandidates]
    omega
  have hH₁_card : H₁.card = 1 := by
    rw [card_submodularGreedy_eq_min, card_tagCandidates]
    omega
  have hH₂_card : H₂.card = 1 := by
    rw [card_submodularGreedy_eq_min, card_tagCandidates]
    omega
  have hS₂_card : S₂.card = 1 := by
    rw [card_submodularGreedy_eq_min, card_slotCandidates]
    omega
  have hstep1_max : ∀ (f : Finset (Fin 4) → ℝ) (xs : List (Fin 4))
      {S : Finset (Fin 4)}, S ⊆ xs.toFinset → S.card = 1 →
      f S ≤ f (submodularGreedy f xs 1) := by
    intro f xs S hsub hcard
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hcard
    have hx : x ∈ xs.eraseDups := by
      apply List.mem_toFinset.mp
      rw [List.toFinset_eraseDups]
      exact hsub (Finset.mem_singleton_self x)
    rw [submodularGreedy_succ, submodularGreedy_zero]
    have hsing : ({x} : Finset (Fin 4)) = insert x ∅ := rfl
    rw [hsing]
    exact submodularGreedyStep_max f xs.eraseDups ∅ hx (Finset.notMem_empty x)
  have hisExact : IsExactOrthantSolution (counterexampleInstance 2 hδ0 hδ4) s₀ h₀ S₁ S₂ H₁ H₂ := by
    refine ⟨⟨hS₁_sub, hS₁_card, fun S hsub hcard => ?_⟩,
      ⟨hH₁_sub, hH₁_card, fun H' hsub hcard => ?_⟩,
      ⟨hH₂_sub, hH₂_card, fun H' hsub hcard => ?_⟩,
      ⟨hS₂_sub, hS₂_card, fun S hsub hcard => ?_⟩⟩
    · dsimp only [counterexampleInstance] at hsub hcard
      rw [ContextDependentBillboardInstance.influence_eq,
        ContextDependentBillboardInstance.influence_eq]
      exact hstep1_max (fun T => aggregatedInfluence users pr (T ∪ {s₀}) {h₀}) slots hsub hcard
    · dsimp only [counterexampleInstance] at hsub hcard
      rw [ContextDependentBillboardInstance.influence_eq,
        ContextDependentBillboardInstance.influence_eq]
      exact hstep1_max (fun T => aggregatedInfluence users pr (S₁ ∪ {s₀}) (T ∪ {h₀})) tags
        hsub hcard
    · dsimp only [counterexampleInstance] at hsub hcard
      rw [ContextDependentBillboardInstance.influence_eq,
        ContextDependentBillboardInstance.influence_eq]
      exact hstep1_max (fun T => aggregatedInfluence users pr {s₀} (T ∪ {h₀})) tags hsub hcard
    · dsimp only [counterexampleInstance] at hsub hcard
      rw [ContextDependentBillboardInstance.influence_eq,
        ContextDependentBillboardInstance.influence_eq]
      exact hstep1_max (fun T => aggregatedInfluence users pr (T ∪ {s₀}) (H₂ ∪ {h₀})) slots
        hsub hcard
  have hlt := hexact S₁ S₂ H₁ H₂ hisExact
  refine ⟨δ, hδ0, hδ4, hpr, hopt, ?_⟩
  dsimp only
  rw [aggregatedInfluence_orthantIncrementalGreedy, orthantIncrementalBranch1_eq,
    orthantIncrementalBranch2_eq]
  exact hlt

end Theorem3Refutation

end Papers.arxiv_2401_10601
