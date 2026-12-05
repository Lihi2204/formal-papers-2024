module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Lihua Lei, Timothy Sudijono,
"Inference for Synthetic Controls via Refined Placebo Tests",
arXiv:2401.07152 (v1), https://arxiv.org/abs/2401.07152.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2401_07152.PlaceboSetup
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic

/-!
# Extensions of the Leave-Two-Out Placebo Test: Rank-Sum and Leave-$r$-Out Tests

This module formalizes the extensions of the Leave-Two-Out (LTO) synthetic control placebo test
developed in Section 5 and Appendices B.4, B.5, and B.7 of Lihua Lei and Timothy Sudijono,
*Inference for Synthetic Controls via Refined Placebo Tests* (`arXiv:2401.07152v1`):

1. **Rank-Sum LTO Placebo Test** (Section 5.1, Theorem 5.1, Appendix B.4): pairwise win indicator
   within a triple, within-triple rank $\mathrm{rank}\{I; I, i, j\}$, the rank-sum LTO $p$-value
   $p_{\mathrm{rs\text{-}LTO}}$, almost-sure conservativeness
   $p_{\mathrm{naive\text{-}LTO}} \le p_{\mathrm{rs\text{-}LTO}}$, and the finite-sample Type-I
   error guarantee $\mathbb{P}(p_{\mathrm{rs\text{-}LTO}} \le \alpha) \le
   (\lfloor (N - 1)\alpha \rfloor + 1) / N$.
2. **Binomial Coefficient Monotonicity** (Appendix B.7, Lemma B.1): the sequence
   $A_{N, r}(s) = s^{-1}[\binom{N}{r+1} - \binom{N-s}{r+1}]$, its boundary values at $s = 1$ and
   $s = N$, and its step-wise monotonicity $A_{N, r}(s + 1) \le A_{N, r}(s)$ for $s \ge 1$.
3. **Leave-$r$-Out (LRO) and Rank-Sum LRO Placebo Tests** (Section 5.2, Theorems 5.2 and 5.3,
   Appendix B.5): ordered $r$-tuples of distinct control units, $(r+1)$-way tournament win
   predicates and pairwise match ranks, $p_{\mathrm{LRO}}$ and $p_{\mathrm{rs\text{-}LRO}}$,
   recovery of $p_{\mathrm{naive\text{-}LTO}}$ and $p_{\mathrm{rs\text{-}LTO}}$ at $r = 2$, and
   finite-sample Type-I error bounds for both procedures.

## Main declarations

* `SyntheticControl.ltoPairWins`: pairwise strict win indicator $I \succ j$ within the triple
  $\{I, i, j\}$.
* `SyntheticControl.ltoTripleRank`: within-triple rank
  $\mathrm{rank}\{I; I, i, j\} = \mathbb{I}(I \succ j) + \mathbb{I}(I \succ i)$.
* `SyntheticControl.rankSumLTOPValue`: rank-sum Leave-Two-Out $p$-value
  $p_{\mathrm{rs\text{-}LTO}}$.
* `SyntheticControl.naiveLTOPValue_le_rankSumLTOPValue`: pointwise dominance
  $p_{\mathrm{naive\text{-}LTO}}(I) \le p_{\mathrm{rs\text{-}LTO}}(I)$.
* `SyntheticControl.uniformRejectProb_rankSumLTOPValue_le`: finite-sample Type-I error bound
  $(\lfloor (N - 1)\alpha \rfloor + 1) / N$ for $p_{\mathrm{rs\text{-}LTO}}$.
* `SyntheticControl.lroAuxSeq`, `SyntheticControl.lroAuxSeq_succ_le`,
  `SyntheticControl.lroAuxSeq_antitoneOn`: auxiliary sequence $A_{N, r}(s)$ and its monotonicity.
* `SyntheticControl.lroTuples`, `SyntheticControl.lroMatchFinset`, `SyntheticControl.lroWins`,
  `SyntheticControl.lroMatchRank`: Leave-$r$-Out control tuples, match finsets, $(r+1)$-way win
  relation, and pairwise match rank.
* `SyntheticControl.lroPValue`, `SyntheticControl.rankSumLROPValue`: Leave-$r$-Out and rank-sum
  Leave-$r$-Out placebo $p$-values.
* `SyntheticControl.lroPValue_two_eq_naiveLTOPValue`,
  `SyntheticControl.rankSumLROPValue_two_eq_rankSumLTOPValue`: recovery of the LTO $p$-values at
  $r = 2$.
* `SyntheticControl.lroAuxSeq_card_strange_ge`,
  `SyntheticControl.uniformRejectProb_lroPValue_le`: finite-sample Type-I error bound for
  $p_{\mathrm{LRO}}$.
* `SyntheticControl.uniformRejectProb_rankSumLROPValue_le`: finite-sample Type-I error bound
  $(\lfloor (N - 1)\alpha \rfloor + 1) / N$ for $p_{\mathrm{rs\text{-}LRO}}$.

## Source correspondence

* Section 5.1, lines 603–625 and Appendix B.4, Theorem 5.1 (`thm:ranksum_guarantee`,
  lines 1106–1144): `SyntheticControl.ltoPairWins`, `SyntheticControl.ltoTripleRank`,
  `SyntheticControl.one_sub_ltoWins_le_two_sub_ltoTripleRank`,
  `SyntheticControl.rankSumLTOPValue`, `SyntheticControl.naiveLTOPValue_le_rankSumLTOPValue`,
  `SyntheticControl.uniformRejectProb_rankSumLTOPValue_le`.
* Appendix B.7, Lemma B.1 (`lemma:binomial_coef_identity`, lines 1280–1303) and lines 1181–1183:
  `SyntheticControl.lroAuxSeq`, `SyntheticControl.lroAuxSeq_one`,
  `SyntheticControl.lroAuxSeq_self`, `SyntheticControl.lroAuxSeq_succ_le`,
  `SyntheticControl.lroAuxSeq_antitoneOn`.
* Section 5.2, `\eqref{eq:LRO_pvalue}`, Theorems 5.2 (`thm:LRO_TypeIerror`) and 5.3
  (`thm:ranksum_LRO_guarantee`), lines 628–657, and Appendix B.5, lines 1149–1230:
  `SyntheticControl.lroTuples`, `SyntheticControl.card_lroTuples`,
  `SyntheticControl.lroMatchFinset`, `SyntheticControl.lroWins`, `SyntheticControl.lroPValue`,
  `SyntheticControl.lroMatchRank`, `SyntheticControl.rankSumLROPValue`,
  `SyntheticControl.lroPValue_two_eq_naiveLTOPValue`,
  `SyntheticControl.rankSumLROPValue_two_eq_rankSumLTOPValue`,
  `SyntheticControl.lroAuxSeq_card_strange_ge`,
  `SyntheticControl.uniformRejectProb_lroPValue_le`,
  `SyntheticControl.uniformRejectProb_rankSumLROPValue_le`.
-/

@[expose] public section

namespace Papers.arxiv_2401_07152.SyntheticControl

/-! ### Rank-Sum Leave-Two-Out Placebo Test -/

/-- Pairwise strict win relation $I \succ j$ within the triple $\{I, i, j\}$, holding when
$R_{\{I, i, j\}; j} < R_{\{I, i, j\}; I}$. -/
def ltoPairWins {N : ℕ} (R : Finset (Fin N) → Fin N → ℝ) (I i j : Fin N) : Prop :=
  R {I, i, j} j < R {I, i, j} I

/-- Definitional characterization of `ltoPairWins`. -/
theorem ltoPairWins_def {N : ℕ} (R : Finset (Fin N) → Fin N → ℝ) (I i j : Fin N) :
    ltoPairWins R I i j ↔ R {I, i, j} j < R {I, i, j} I :=
  Iff.rfl

@[simp]
theorem ltoPairWins_iff {N : ℕ} (R : Finset (Fin N) → Fin N → ℝ) (I i j : Fin N) :
    ltoPairWins R I i j ↔ R {I, i, j} j < R {I, i, j} I :=
  Iff.rfl

/-- Decidability of `ltoPairWins R I i j` from a decidable predicate on triples. -/
instance instDecidableLtoPairWins {N : ℕ} (R : Finset (Fin N) → Fin N → ℝ)
    [h : DecidablePred (fun x : Fin N × Fin N × Fin N ↦ ltoPairWins R x.1 x.2.1 x.2.2)]
    (I i j : Fin N) : Decidable (ltoPairWins R I i j) :=
  h (I, i, j)

private lemma triple_finset_swap_first_third {α : Type*} [DecidableEq α] (a b c : α) :
    ({c, b, a} : Finset α) = {a, b, c} := by
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

/-- Units $I$ and $j$ cannot both win their pairwise comparison within the triple $\{I, i, j\}$. -/
theorem not_ltoPairWins_swap {N : ℕ} (R : Finset (Fin N) → Fin N → ℝ) (I i j : Fin N) :
    ¬ (ltoPairWins R I i j ∧ ltoPairWins R j i I) := by
  rintro ⟨h1, h2⟩
  rw [ltoPairWins_iff] at h1 h2
  rw [triple_finset_swap_first_third I i j] at h2
  exact lt_asymm h1 h2

/-- The rank of unit $I$ within the triple $\{I, i, j\}$, defined as the number of other units in
the triple whose leave-two-out residual is strictly smaller than $R_{\{I, i, j\}; I}$. -/
noncomputable def ltoTripleRank {N : ℕ} (R : Finset (Fin N) → Fin N → ℝ) (I i j : Fin N) : ℝ := by
  classical
  exact (if ltoPairWins R I i j then 1 else 0) + (if ltoPairWins R I j i then 1 else 0)

/-- Definitional unfolding of `ltoTripleRank`. -/
theorem ltoTripleRank_def {N : ℕ} (R : Finset (Fin N) → Fin N → ℝ) (I i j : Fin N)
    [Decidable (ltoPairWins R I i j)] [Decidable (ltoPairWins R I j i)] :
    ltoTripleRank R I i j =
      (if ltoPairWins R I i j then 1 else 0) + (if ltoPairWins R I j i then 1 else 0) := by
  unfold ltoTripleRank
  congr

/-- The within-triple rank `ltoTripleRank R I i j` is at most $2$. -/
theorem ltoTripleRank_le_two {N : ℕ} (R : Finset (Fin N) → Fin N → ℝ) (I i j : Fin N) :
    ltoTripleRank R I i j ≤ 2 := by
  classical
  rw [ltoTripleRank_def]
  split_ifs <;> norm_num

/-- Pointwise dominance $\mathbb{I}(I \not\succ i, j) \le 2 - \mathrm{rank}\{I; I, i, j\}$ between
the 3-way loss indicator and the within-triple rank deficit. -/
theorem one_sub_ltoWins_le_two_sub_ltoTripleRank {N : ℕ}
    (R : Finset (Fin N) → Fin N → ℝ) (I i j : Fin N)
    [Decidable (ltoWins R I i j)] :
    (if ltoWins R I i j then (0 : ℝ) else 1) ≤ 2 - ltoTripleRank R I i j := by
  classical
  by_cases hwin : ltoWins R I i j
  · simp only [hwin, ↓reduceIte]
    linarith [ltoTripleRank_le_two R I i j]
  · simp only [hwin, ↓reduceIte]
    rw [ltoTripleRank_def]
    split_ifs with h1 h2
    · exfalso
      apply hwin
      rw [ltoWins_iff, max_lt_iff]
      have hset1 : ({I, i, j} : Finset (Fin N)) = {i, j, I} := by
        ext x
        simp only [Finset.mem_insert, Finset.mem_singleton]
        tauto
      have hset2 : ({I, j, i} : Finset (Fin N)) = {i, j, I} := by
        ext x
        simp only [Finset.mem_insert, Finset.mem_singleton]
        tauto
      rw [ltoPairWins_iff, hset1] at h1
      rw [ltoPairWins_iff, hset2] at h2
      exact ⟨h2, h1⟩
    · norm_num
    · norm_num
    · norm_num

/-- The rank-sum Leave-Two-Out placebo $p$-value
$p_{\mathrm{rs\text{-}LTO}}(I) =
((N-1)(N-2))^{-1} \sum_{(i, j) \in \mathrm{ltoPairs}(I)} (2 - \mathrm{rank}\{I; I, i, j\})$. -/
noncomputable def rankSumLTOPValue {N : ℕ} (R : Finset (Fin N) → Fin N → ℝ) (I : Fin N) : ℝ :=
  (∑ p ∈ ltoPairs I, (2 - ltoTripleRank R I p.1 p.2)) / (((N - 1 : ℕ) : ℝ) * ((N - 2 : ℕ) : ℝ))

/-- Definitional unfolding of `rankSumLTOPValue`. -/
theorem rankSumLTOPValue_def {N : ℕ} (R : Finset (Fin N) → Fin N → ℝ) (I : Fin N) :
    rankSumLTOPValue R I =
      (∑ p ∈ ltoPairs I, (2 - ltoTripleRank R I p.1 p.2)) /
        (((N - 1 : ℕ) : ℝ) * ((N - 2 : ℕ) : ℝ)) :=
  rfl

/-- The rank-sum LTO $p$-value is non-negative. -/
theorem rankSumLTOPValue_nonneg {N : ℕ} (R : Finset (Fin N) → Fin N → ℝ) (I : Fin N) :
    0 ≤ rankSumLTOPValue R I := by
  rw [rankSumLTOPValue_def]
  refine div_nonneg (Finset.sum_nonneg fun p _ ↦ ?_)
    (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  linarith [ltoTripleRank_le_two R I p.1 p.2]

/-- The rank-sum LTO $p$-value dominates the naive LTO $p$-value pointwise:
$p_{\mathrm{naive\text{-}LTO}}(I) \le p_{\mathrm{rs\text{-}LTO}}(I)$. -/
theorem naiveLTOPValue_le_rankSumLTOPValue {N : ℕ}
    (R : Finset (Fin N) → Fin N → ℝ) (I : Fin N) :
    naiveLTOPValue R I ≤ rankSumLTOPValue R I := by
  classical
  rw [naiveLTOPValue_def, rankSumLTOPValue_def]
  refine div_le_div_of_nonneg_right ?_ (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have hcard :
      (((ltoPairs I).filter fun p ↦ ¬ ltoWins R I p.1 p.2).card : ℝ) =
        ∑ p ∈ ltoPairs I, if ltoWins R I p.1 p.2 then (0 : ℝ) else 1 := by
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    split_ifs <;> norm_num
  rw [hcard]
  exact Finset.sum_le_sum fun p _ ↦ one_sub_ltoWins_le_two_sub_ltoTripleRank R I p.1 p.2

private lemma sum_ltoPairs_eq_sum_erase {N : ℕ} (I : Fin N) (f : Fin N → Fin N → ℝ) :
    ∑ p ∈ ltoPairs I, f p.1 p.2 =
      ∑ j ∈ Finset.univ.erase I, ∑ i ∈ (Finset.univ.erase I).erase j, f i j := by
  have h1 :
      ltoPairs I =
        (Finset.univ.erase I).biUnion fun j ↦
          ((Finset.univ.erase I).erase j).map
            ⟨fun i ↦ (i, j), fun a b h ↦ (Prod.mk.inj h).1⟩ := by
    ext ⟨i, j⟩
    simp only [mem_ltoPairs_iff, Finset.mem_biUnion, Finset.mem_erase, ne_eq, Finset.mem_univ,
      and_true, Finset.mem_map]
    constructor
    · rintro ⟨hiI, hjI, hij⟩
      exact ⟨j, hjI, i, ⟨hij, hiI⟩, rfl⟩
    · rintro ⟨j', hj'I, i', ⟨hi'j', hi'I⟩, hEq⟩
      rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      exact ⟨hi'I, hj'I, hi'j'⟩
  rw [h1, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_map]
    rfl
  · intro j₁ _ j₂ _ hne
    refine Finset.disjoint_left.mpr fun p hp1 hp2 ↦ ?_
    rcases Finset.mem_map.mp hp1 with ⟨i₁, _, hEq1⟩
    rcases Finset.mem_map.mp hp2 with ⟨i₂, _, hEq2⟩
    exact hne ((Prod.mk.inj hEq1).2.trans (Prod.mk.inj hEq2).2.symm)

private lemma sum_ltoPairs_swap {N : ℕ} (I : Fin N) (f : Fin N → Fin N → ℝ) :
    ∑ p ∈ ltoPairs I, f p.2 p.1 = ∑ p ∈ ltoPairs I, f p.1 p.2 := by
  refine Finset.sum_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_ ?_
  · intro p hp
    rw [mem_ltoPairs_iff] at hp ⊢
    exact ⟨hp.2.1, hp.1, hp.2.2.symm⟩
  · intro p₁ _ p₂ _ h
    exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
  · intro p hp
    refine ⟨(p.2, p.1), ?_, Prod.ext rfl rfl⟩
    rw [mem_ltoPairs_iff] at hp ⊢
    exact ⟨hp.2.1, hp.1, hp.2.2.symm⟩
  · intro _ _
    rfl

private lemma sum_ltoTripleRank_eq_two_mul {N : ℕ}
    (R : Finset (Fin N) → Fin N → ℝ) (I : Fin N)
    [DecidablePred (fun x : Fin N × Fin N × Fin N ↦ ltoPairWins R x.1 x.2.1 x.2.2)] :
    ∑ p ∈ ltoPairs I, ltoTripleRank R I p.1 p.2 =
      2 * ∑ p ∈ ltoPairs I,
        if ltoPairWins R I p.1 p.2 then (1 : ℝ) else 0 := by
  have hdef :
      ∑ p ∈ ltoPairs I, ltoTripleRank R I p.1 p.2 =
        (∑ p ∈ ltoPairs I, if ltoPairWins R I p.1 p.2 then (1 : ℝ) else 0) +
          ∑ p ∈ ltoPairs I, if ltoPairWins R I p.2 p.1 then (1 : ℝ) else 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ ltoTripleRank_def R I p.1 p.2
  rw [hdef, sum_ltoPairs_swap I (fun a b ↦ if ltoPairWins R I a b then (1 : ℝ) else 0), two_mul]

private lemma card_erase_erase_of_ne {N : ℕ} {I j : Fin N} (h : j ≠ I) :
    ((Finset.univ.erase I).erase j).card = N - 2 := by
  have hj : j ∈ Finset.univ.erase I := Finset.mem_erase.mpr ⟨h, Finset.mem_univ j⟩
  rw [Finset.card_erase_of_mem hj, Finset.card_erase_of_mem (Finset.mem_univ I),
    Finset.card_univ, Fintype.card_fin, Nat.sub_sub]

private lemma sum_erase_swap {α : Type*} [DecidableEq α] (S : Finset α) (f : α → α → ℝ) :
    ∑ x ∈ S, ∑ y ∈ S.erase x, f x y = ∑ x ∈ S, ∑ y ∈ S.erase x, f y x := by
  have hfilter :
      ∀ g : α → α → ℝ,
        ∑ x ∈ S, ∑ y ∈ S.erase x, g x y =
          ∑ x ∈ S, ∑ y ∈ S, if y ≠ x then g x y else 0 := by
    intro g
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext y
    simp [Finset.mem_erase, and_comm]
  rw [hfilter f, hfilter (fun x y ↦ f y x), Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases h : y = x
  · subst h
    simp
  · have h' : x ≠ y := Ne.symm h
    simp [h, h']

private lemma sum_erase_tournament_bound {N : ℕ} (S : Finset (Fin N)) (hs_pos : 1 ≤ S.card)
    (f : Fin N → Fin N → ℝ) (M : ℝ)
    (hle : ∀ I c : Fin N, c ≠ I → f I c ≤ M)
    (hpair : ∀ I c : Fin N, c ≠ I → f I c + f c I ≤ M) :
    ∑ I ∈ S, ∑ c ∈ Finset.univ.erase I, f I c ≤
      ((S.card : ℝ) * ((S.card : ℝ) - 1) / 2 +
        (S.card : ℝ) * ((N : ℝ) - (S.card : ℝ))) * M := by
  have hsplit :
      ∀ I ∈ S,
        ∑ c ∈ Finset.univ.erase I, f I c =
          (∑ c ∈ S.erase I, f I c) + (∑ c ∈ Sᶜ, f I c) := by
    intro I hI
    have hunion : Finset.univ.erase I = S.erase I ∪ Sᶜ := by
      ext c
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_compl]
      constructor
      · intro hc
        by_cases hcS : c ∈ S
        · exact Or.inl ⟨hc, hcS⟩
        · exact Or.inr hcS
      · rintro (⟨hc, _⟩ | hcS)
        · exact hc
        · exact fun hEq ↦ hcS (hEq ▸ hI)
    have hdisj : Disjoint (S.erase I) Sᶜ :=
      Finset.disjoint_left.mpr fun c hc1 hc2 ↦
        Finset.mem_compl.mp hc2 (Finset.mem_of_mem_erase hc1)
    rw [hunion, Finset.sum_union hdisj]
  have hsum1 :
      2 * (∑ I ∈ S, ∑ c ∈ S.erase I, f I c) ≤ (S.card : ℝ) * ((S.card : ℝ) - 1) * M := by
    have hswap := sum_erase_swap S f
    have h2 :
        2 * (∑ I ∈ S, ∑ c ∈ S.erase I, f I c) =
          ∑ I ∈ S, ∑ c ∈ S.erase I, (f I c + f c I) := by
      rw [two_mul]
      nth_rw 2 [hswap]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun I _ ↦ ?_
      rw [← Finset.sum_add_distrib]
    rw [h2]
    calc
      ∑ I ∈ S, ∑ c ∈ S.erase I, (f I c + f c I) ≤ ∑ I ∈ S, ∑ _c ∈ S.erase I, M := by
        refine Finset.sum_le_sum fun I _ ↦ Finset.sum_le_sum fun c hc ↦ ?_
        exact hpair I c (Finset.ne_of_mem_erase hc)
      _ = (S.card : ℝ) * ((S.card : ℝ) - 1) * M := by
        have hcard_erase : ∀ I ∈ S, ((S.erase I).card : ℝ) = (S.card : ℝ) - 1 := by
          intro I hI
          rw [Finset.card_erase_of_mem hI, Nat.cast_sub hs_pos, Nat.cast_one]
        calc
          ∑ I ∈ S, ∑ _c ∈ S.erase I, M = ∑ I ∈ S, ((S.card : ℝ) - 1) * M := by
            refine Finset.sum_congr rfl fun I hI ↦ ?_
            rw [Finset.sum_const, nsmul_eq_mul, hcard_erase I hI]
          _ = (S.card : ℝ) * ((S.card : ℝ) - 1) * M := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  have hsum2 :
      ∑ I ∈ S, ∑ c ∈ Sᶜ, f I c ≤ (S.card : ℝ) * ((N : ℝ) - (S.card : ℝ)) * M := by
    calc
      ∑ I ∈ S, ∑ c ∈ Sᶜ, f I c ≤ ∑ I ∈ S, ∑ _c ∈ Sᶜ, M := by
        refine Finset.sum_le_sum fun I hI ↦ Finset.sum_le_sum fun c hc ↦ ?_
        exact hle I c (fun hEq ↦ Finset.mem_compl.mp hc (hEq ▸ hI))
      _ = (S.card : ℝ) * ((N : ℝ) - (S.card : ℝ)) * M := by
        have hSc : (Sᶜ.card : ℝ) = (N : ℝ) - (S.card : ℝ) := by
          have hsle : S.card ≤ N := (Finset.card_le_univ S).trans_eq (Fintype.card_fin N)
          rw [Finset.card_compl, Fintype.card_fin, Nat.cast_sub hsle]
        rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_const, nsmul_eq_mul, hSc, mul_assoc]
  have hsplit_all :
      ∑ I ∈ S, ∑ c ∈ Finset.univ.erase I, f I c =
        (∑ I ∈ S, ∑ c ∈ S.erase I, f I c) + (∑ I ∈ S, ∑ c ∈ Sᶜ, f I c) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl hsplit
  linarith

/-- Finite-sample Type-I error bound for the rank-sum Leave-Two-Out placebo test: for $N \ge 3$ and
$\alpha \ge 0$,
$\mathbb{P}(p_{\mathrm{rs\text{-}LTO}}(I) \le \alpha) \le
(\lfloor (N - 1)\alpha \rfloor + 1) / N$. -/
theorem uniformRejectProb_rankSumLTOPValue_le {N : ℕ} (hN : 3 ≤ N)
    (R : Finset (Fin N) → Fin N → ℝ) {α : ℝ} (hα : 0 ≤ α) :
    uniformRejectProb (rankSumLTOPValue R) α ≤
      ((⌊((N - 1 : ℕ) : ℝ) * α⌋₊ : ℝ) + 1) / (N : ℝ) := by
  classical
  rw [uniformRejectProb_def]
  set S := Finset.univ.filter fun I : Fin N ↦ rankSumLTOPValue R I ≤ α
  set s := S.card
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  refine div_le_div_of_nonneg_right ?_ hNpos.le
  rcases Nat.eq_zero_or_pos s with hs0 | hs_pos
  · rw [hs0, Nat.cast_zero]
    exact add_nonneg (Nat.cast_nonneg _) zero_le_one
  · have hN1 : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hN2 : (0 : ℝ) < ((N - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hdenom_pos : 0 < ((N - 1 : ℕ) : ℝ) * ((N - 2 : ℕ) : ℝ) := mul_pos hN1 hN2
    let f : Fin N → Fin N → ℝ :=
      fun I j ↦ ∑ i ∈ (Finset.univ.erase I).erase j,
        if ltoPairWins R I i j then (1 : ℝ) else 0
    have hI_le : ∀ I ∈ S,
        (1 - α / 2) * (((N - 1 : ℕ) : ℝ) * ((N - 2 : ℕ) : ℝ)) ≤
          ∑ j ∈ Finset.univ.erase I, f I j := by
      intro I hI
      have hp : rankSumLTOPValue R I ≤ α := (Finset.mem_filter.mp hI).2
      rw [rankSumLTOPValue_def, div_le_iff₀ hdenom_pos, Finset.sum_sub_distrib,
        Finset.sum_const, card_ltoPairs, nsmul_eq_mul, Nat.cast_mul,
        sum_ltoTripleRank_eq_two_mul,
        sum_ltoPairs_eq_sum_erase I (fun i j ↦ if ltoPairWins R I i j then (1 : ℝ) else 0)] at hp
      change
        ((N - 1 : ℕ) : ℝ) * ((N - 2 : ℕ) : ℝ) * 2 -
            2 * ∑ j ∈ Finset.univ.erase I, f I j ≤
          α * (((N - 1 : ℕ) : ℝ) * ((N - 2 : ℕ) : ℝ)) at hp
      linarith
    have hsum_lower :
        (s : ℝ) * ((1 - α / 2) * (((N - 1 : ℕ) : ℝ) * ((N - 2 : ℕ) : ℝ))) ≤
          ∑ I ∈ S, ∑ j ∈ Finset.univ.erase I, f I j := by
      calc
        (s : ℝ) * ((1 - α / 2) * (((N - 1 : ℕ) : ℝ) * ((N - 2 : ℕ) : ℝ))) =
            ∑ _I ∈ S, (1 - α / 2) * (((N - 1 : ℕ) : ℝ) * ((N - 2 : ℕ) : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ I ∈ S, ∑ j ∈ Finset.univ.erase I, f I j := Finset.sum_le_sum hI_le
    have hfle : ∀ I j : Fin N, j ≠ I → f I j ≤ ((N - 2 : ℕ) : ℝ) := by
      intro I j hjI
      calc
        f I j ≤ ∑ _i ∈ (Finset.univ.erase I).erase j, (1 : ℝ) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          split_ifs <;> norm_num
        _ = ((N - 2 : ℕ) : ℝ) := by
          rw [Finset.sum_const, card_erase_erase_of_ne hjI, nsmul_eq_mul, mul_one]
    have hfpair : ∀ I j : Fin N, j ≠ I → f I j + f j I ≤ ((N - 2 : ℕ) : ℝ) := by
      intro I j hjI
      have hset : (Finset.univ.erase j).erase I = (Finset.univ.erase I).erase j := by
        ext i
        simp [and_comm]
      dsimp only [f]
      rw [hset, ← Finset.sum_add_distrib]
      calc
        ∑ i ∈ (Finset.univ.erase I).erase j,
            ((if ltoPairWins R I i j then (1 : ℝ) else 0) +
              (if ltoPairWins R j i I then 1 else 0)) ≤
            ∑ _i ∈ (Finset.univ.erase I).erase j, (1 : ℝ) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hnot := not_ltoPairWins_swap R I i j
          split_ifs with h1 h2
          · exact False.elim (hnot ⟨h1, h2⟩)
          · norm_num
          · norm_num
          · norm_num
        _ = ((N - 2 : ℕ) : ℝ) := by
          rw [Finset.sum_const, card_erase_erase_of_ne hjI, nsmul_eq_mul, mul_one]
    have htotal :=
      hsum_lower.trans (sum_erase_tournament_bound S hs_pos f ((N - 2 : ℕ) : ℝ) hfle hfpair)
    have hs_pos_real : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs_pos
    have hN1_cast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
    have hcancel :
        (1 - α / 2) * ((N - 1 : ℕ) : ℝ) ≤ ((s : ℝ) - 1) / 2 + ((N : ℝ) - (s : ℝ)) := by
      have hmul :
          ((s : ℝ) * ((N - 2 : ℕ) : ℝ)) * ((1 - α / 2) * ((N - 1 : ℕ) : ℝ)) ≤
            ((s : ℝ) * ((N - 2 : ℕ) : ℝ)) *
              (((s : ℝ) - 1) / 2 + ((N : ℝ) - (s : ℝ))) := by
        linarith
      exact le_of_mul_le_mul_left hmul (mul_pos hs_pos_real hN2)
    have hs_bound : ((s - 1 : ℕ) : ℝ) ≤ ((N - 1 : ℕ) : ℝ) * α := by
      rw [Nat.cast_sub hs_pos, Nat.cast_one]
      linarith
    have hs_floor : s - 1 ≤ ⌊((N - 1 : ℕ) : ℝ) * α⌋₊ :=
      (Nat.le_floor_iff (mul_nonneg (Nat.cast_nonneg _) hα)).mpr hs_bound
    have hs_le : s ≤ ⌊((N - 1 : ℕ) : ℝ) * α⌋₊ + 1 := by omega
    exact_mod_cast hs_le

/-! ### Binomial Coefficient Monotonicity Lemma -/

/-- Auxiliary sequence
$A_{N, r}(s) = \frac{1}{s}\left[\binom{N}{r+1} - \binom{N-s}{r+1}\right]$
governing the finite-sample Type-I error bound of the Leave-$r$-Out placebo test. -/
noncomputable def lroAuxSeq (N r s : ℕ) : ℝ :=
  ((Nat.choose N (r + 1) : ℝ) - (Nat.choose (N - s) (r + 1) : ℝ)) / (s : ℝ)

/-- Definitional unfolding of `lroAuxSeq`. -/
theorem lroAuxSeq_def (N r s : ℕ) :
    lroAuxSeq N r s =
      ((Nat.choose N (r + 1) : ℝ) - (Nat.choose (N - s) (r + 1) : ℝ)) / (s : ℝ) :=
  rfl

/-- At $s = 1$, $A_{N, r}(1) = \binom{N - 1}{r}$ for $N \ge 1$. -/
theorem lroAuxSeq_one (N r : ℕ) (hN : 1 ≤ N) :
    lroAuxSeq N r 1 = (Nat.choose (N - 1) r : ℝ) := by
  rw [lroAuxSeq_def, Nat.cast_one, div_one]
  have hchoose : Nat.choose N (r + 1) = Nat.choose (N - 1) r + Nat.choose (N - 1) (r + 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hN]
    exact Nat.choose_succ_succ (N - 1) r
  rw [hchoose]
  push_cast
  ring

private lemma add_one_mul_choose_eq (m r : ℕ) :
    (m + 1) * Nat.choose m r = Nat.choose (m + 1) (r + 1) * (r + 1) := by
  have h := Nat.succ_descFactorial_succ m r
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.factorial_succ] at h
  have hmul :
      r.factorial * ((m + 1) * m.choose r) =
        r.factorial * ((m + 1).choose (r + 1) * (r + 1)) := by
    linarith
  exact Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos r) hmul

/-- At $s = N$, $A_{N, r}(N) = \binom{N - 1}{r} / (r + 1)$ for $N \ge 1$. -/
theorem lroAuxSeq_self (N r : ℕ) (hN : 1 ≤ N) :
    lroAuxSeq N r N = (Nat.choose (N - 1) r : ℝ) / ((r + 1 : ℕ) : ℝ) := by
  rw [lroAuxSeq_def, Nat.sub_self, Nat.choose_zero_succ, Nat.cast_zero, sub_zero]
  have hid : N * Nat.choose (N - 1) r = Nat.choose N (r + 1) * (r + 1) := by
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0) with ⟨m, rfl⟩
    exact add_one_mul_choose_eq m r
  have hid_real :
      (N : ℝ) * (Nat.choose (N - 1) r : ℝ) =
        (Nat.choose N (r + 1) : ℝ) * ((r + 1 : ℕ) : ℝ) := by
    exact_mod_cast hid
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hr0 : ((r + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [div_eq_div_iff hN0 hr0]
  linarith

private lemma choose_add_mul_choose_le (m r s : ℕ) :
    (m + 1).choose (r + 1) + s * m.choose r ≤ (m + 1 + s).choose (r + 1) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Nat.add_one_mul, ← add_assoc, ← Nat.add_assoc, Nat.choose_succ_succ (m + 1 + s) r,
      add_comm ((m + 1 + s).choose r)]
    exact add_le_add ih (Nat.choose_le_choose r (by omega))

/-- Step-wise monotonicity $A_{N, r}(s + 1) \le A_{N, r}(s)$ for $s \ge 1$. -/
theorem lroAuxSeq_succ_le {N r s : ℕ} (hs : 1 ≤ s) :
    lroAuxSeq N r (s + 1) ≤ lroAuxSeq N r s := by
  rw [lroAuxSeq_def, lroAuxSeq_def]
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs1_pos : (0 : ℝ) < ((s + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [div_le_div_iff₀ hs1_pos hs_pos]
  rcases le_or_gt N s with hNs | hNs
  · have h1 : N - s = 0 := Nat.sub_eq_zero_of_le hNs
    have h2 : N - (s + 1) = 0 := Nat.sub_eq_zero_of_le (by omega)
    rw [h1, h2, Nat.choose_zero_succ]
    have hnn : (0 : ℝ) ≤ (N.choose (r + 1) : ℝ) := Nat.cast_nonneg _
    push_cast
    linarith
  · set m := N - (s + 1)
    have hm1 : N - s = m + 1 := by omega
    have hmN : N = m + 1 + s := by omega
    have hstep_nat := choose_add_mul_choose_le m r s
    have hpascal : (m + 1).choose (r + 1) = m.choose r + m.choose (r + 1) :=
      Nat.choose_succ_succ m r
    have hstep_real :
        ((m + 1).choose (r + 1) : ℝ) + (s : ℝ) * (m.choose r : ℝ) ≤
          ((m + 1 + s).choose (r + 1) : ℝ) := by
      exact_mod_cast hstep_nat
    have hpascal_real :
        ((m + 1).choose (r + 1) : ℝ) = (m.choose r : ℝ) + (m.choose (r + 1) : ℝ) := by
      exact_mod_cast hpascal
    rw [hm1, hmN, Nat.cast_add, Nat.cast_one, hpascal_real]
    linarith

private lemma lroAuxSeq_anti {N r a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    lroAuxSeq N r b ≤ lroAuxSeq N r a := by
  induction hab with
  | refl => exact le_rfl
  | @step k hak ih =>
    exact (lroAuxSeq_succ_le (le_trans ha hak)).trans ih

/-- The sequence $s \mapsto A_{N, r}(s)$ is antitone on $\{s \in \mathbb{N} \mid 1 \le s\}$. -/
theorem lroAuxSeq_antitoneOn (N r : ℕ) :
    AntitoneOn (lroAuxSeq N r) (Set.Ici 1) :=
  fun _ ha _ _ hab ↦ lroAuxSeq_anti ha hab

/-! ### Leave-$r$-Out and Rank-Sum Leave-$r$-Out Placebo Tests -/

/-- The finset of ordered $r$-tuples $(u_1, \ldots, u_r)$ of mutually distinct control units in
$[N] \setminus \{I\}$. -/
def lroTuples {N : ℕ} (r : ℕ) (I : Fin N) : Finset (Fin r → Fin N) :=
  Finset.univ.filter fun u : Fin r → Fin N ↦ (∀ j : Fin r, u j ≠ I) ∧ Function.Injective u

/-- Definitional unfolding of `lroTuples`. -/
theorem lroTuples_def {N : ℕ} (r : ℕ) (I : Fin N) :
    lroTuples r I =
      Finset.univ.filter fun u : Fin r → Fin N ↦
        (∀ j : Fin r, u j ≠ I) ∧ Function.Injective u :=
  rfl

@[simp]
theorem mem_lroTuples_iff {N : ℕ} {r : ℕ} {I : Fin N} {u : Fin r → Fin N} :
    u ∈ lroTuples r I ↔ (∀ j : Fin r, u j ≠ I) ∧ Function.Injective u := by
  simp [lroTuples]

private lemma card_injective_into_finset {N : ℕ} (r : ℕ) (A : Finset (Fin N)) :
    (Finset.univ.filter fun u : Fin r → Fin N ↦
      (∀ j : Fin r, u j ∈ A) ∧ Function.Injective u).card = A.card.descFactorial r := by
  induction r generalizing A with
  | zero =>
    have hfilter :
        (Finset.univ.filter fun u : Fin 0 → Fin N ↦
          (∀ j : Fin 0, u j ∈ A) ∧ Function.Injective u) = Finset.univ := by
      ext u
      simp [Function.Injective]
    rw [hfilter, Finset.card_univ]
    simp
  | succ r ih =>
    have hbij :
        (Finset.univ.filter fun u : Fin (r + 1) → Fin N ↦
          (∀ j : Fin (r + 1), u j ∈ A) ∧ Function.Injective u).card =
          ∑ a ∈ A,
            (Finset.univ.filter fun v : Fin r → Fin N ↦
              (∀ j : Fin r, v j ∈ A.erase a) ∧ Function.Injective v).card := by
      have hdecomp :
          (Finset.univ.filter fun u : Fin (r + 1) → Fin N ↦
            (∀ j : Fin (r + 1), u j ∈ A) ∧ Function.Injective u) =
            A.biUnion fun a ↦
              (Finset.univ.filter fun v : Fin r → Fin N ↦
                (∀ j : Fin r, v j ∈ A.erase a) ∧ Function.Injective v).map
                ⟨fun v ↦ Fin.cons a v, fun v₁ v₂ h ↦ by
                  funext j
                  exact congrFun h j.succ⟩ := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_map, Finset.mem_erase, ne_eq]
        constructor
        · rintro ⟨hmem, hinj⟩
          refine ⟨u 0, hmem 0, fun j ↦ u j.succ, ⟨?_, ?_⟩, Fin.cons_self_tail u⟩
          · intro j
            exact ⟨fun hEq ↦ Fin.succ_ne_zero j (hinj hEq), hmem j.succ⟩
          · intro j₁ j₂ hEq
            exact Fin.succ_inj.mp (hinj hEq)
        · rintro ⟨a, ha, v, ⟨hvA, hvinj⟩, rfl⟩
          refine ⟨Fin.forall_fin_succ.mpr ⟨ha, fun j ↦ (hvA j).2⟩, ?_⟩
          intro i₁ i₂
          refine Fin.cases ?_ (fun j₁ ↦ ?_) i₁ <;> refine Fin.cases ?_ (fun j₂ ↦ ?_) i₂
          · intro _
            rfl
          · intro hEq
            exact False.elim ((hvA j₂).1 hEq.symm)
          · intro hEq
            exact False.elim ((hvA j₁).1 hEq)
          · intro hEq
            exact congrArg Fin.succ (hvinj hEq)
      rw [hdecomp, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun a _ ↦ Finset.card_map _
      · intro a₁ _ a₂ _ hne
        refine Finset.disjoint_left.mpr fun u hu1 hu2 ↦ ?_
        rcases Finset.mem_map.mp hu1 with ⟨v₁, _, hEq1⟩
        rcases Finset.mem_map.mp hu2 with ⟨v₂, _, hEq2⟩
        change Fin.cons a₁ v₁ = u at hEq1
        change Fin.cons a₂ v₂ = u at hEq2
        have h1 : a₁ = u 0 := congrFun hEq1 0
        have h2 : a₂ = u 0 := congrFun hEq2 0
        exact hne (h1.trans h2.symm)
    rw [hbij]
    rcases Nat.eq_zero_or_pos A.card with hcard0 | hcard_pos
    · rw [hcard0, Finset.card_eq_zero.mp hcard0]
      simp
    · rcases Nat.exists_eq_succ_of_ne_zero hcard_pos.ne' with ⟨m, hm⟩
      have hterm :
          ∀ a ∈ A,
            (Finset.univ.filter fun v : Fin r → Fin N ↦
              (∀ j : Fin r, v j ∈ A.erase a) ∧ Function.Injective v).card =
              m.descFactorial r := by
        intro a ha
        rw [ih (A.erase a), Finset.card_erase_of_mem ha, hm, Nat.succ_sub_one]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, hm,
        Nat.succ_descFactorial_succ]

/-- The number of ordered $r$-tuples of distinct control units in $[N] \setminus \{I\}$ is
$(N - 1)^{\underline{r}}$. -/
theorem card_lroTuples {N : ℕ} (r : ℕ) (I : Fin N) :
    (lroTuples r I).card = (N - 1).descFactorial r := by
  have hEq :
      lroTuples r I =
        Finset.univ.filter fun u : Fin r → Fin N ↦
          (∀ j : Fin r, u j ∈ Finset.univ.erase I) ∧ Function.Injective u := by
    ext u
    simp [lroTuples]
  rw [hEq, card_injective_into_finset, Finset.card_erase_of_mem (Finset.mem_univ I),
    Finset.card_univ, Fintype.card_fin]

/-- The finset $\{I, u_1, \ldots, u_r\}$ of all $r + 1$ units participating in the Leave-$r$-Out
match between unit $I$ and control tuple $u$. -/
def lroMatchFinset {N r : ℕ} (I : Fin N) (u : Fin r → Fin N) : Finset (Fin N) :=
  insert I (Finset.univ.image u)

/-- Definitional unfolding of `lroMatchFinset`. -/
theorem lroMatchFinset_def {N r : ℕ} (I : Fin N) (u : Fin r → Fin N) :
    lroMatchFinset I u = insert I (Finset.univ.image u) :=
  rfl

/-- The $(r + 1)$-way Leave-$r$-Out tournament win relation $I \succ u_1, \ldots, u_r$, holding
when $R_{\{I, u_1, \ldots, u_r\}; u_j} < R_{\{I, u_1, \ldots, u_r\}; I}$ for all $j \in [r]$. -/
def lroWins {N r : ℕ} (R : Finset (Fin N) → Fin N → ℝ) (I : Fin N) (u : Fin r → Fin N) : Prop :=
  ∀ j : Fin r, R (lroMatchFinset I u) (u j) < R (lroMatchFinset I u) I

/-- Definitional characterization of `lroWins`. -/
theorem lroWins_def {N r : ℕ} (R : Finset (Fin N) → Fin N → ℝ) (I : Fin N) (u : Fin r → Fin N) :
    lroWins R I u ↔ ∀ j : Fin r, R (lroMatchFinset I u) (u j) < R (lroMatchFinset I u) I :=
  Iff.rfl

@[simp]
theorem lroWins_iff {N r : ℕ} (R : Finset (Fin N) → Fin N → ℝ) (I : Fin N) (u : Fin r → Fin N) :
    lroWins R I u ↔ ∀ j : Fin r, R (lroMatchFinset I u) (u j) < R (lroMatchFinset I u) I :=
  Iff.rfl

/-- The Leave-$r$-Out placebo $p$-value
$p_{\mathrm{LRO}}(I) =
((N - 1)^{\underline{r}})^{-1} \sum_{u \in \mathrm{lroTuples}(r, I)}
\mathbb{I}(I \not\succ u_1, \ldots, u_r)$. -/
noncomputable def lroPValue {N : ℕ} (r : ℕ) (R : Finset (Fin N) → Fin N → ℝ) (I : Fin N) : ℝ := by
  classical
  exact (((lroTuples r I).filter fun u ↦ ¬ lroWins R I u).card : ℝ) /
    ((N - 1).descFactorial r : ℝ)

/-- Definitional unfolding of `lroPValue`. -/
theorem lroPValue_def {N : ℕ} (r : ℕ) (R : Finset (Fin N) → Fin N → ℝ) (I : Fin N)
    [DecidablePred (fun u : Fin r → Fin N ↦ lroWins R I u)] :
    lroPValue r R I =
      (((lroTuples r I).filter fun u ↦ ¬ lroWins R I u).card : ℝ) /
        ((N - 1).descFactorial r : ℝ) := by
  unfold lroPValue
  rw [Finset.filter_congr_decidable]

/-- The Leave-$r$-Out $p$-value is non-negative. -/
theorem lroPValue_nonneg {N : ℕ} (r : ℕ) (R : Finset (Fin N) → Fin N → ℝ) (I : Fin N) :
    0 ≤ lroPValue r R I := by
  classical
  rw [lroPValue_def]
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- The Leave-$r$-Out $p$-value is at most $1$. -/
theorem lroPValue_le_one {N : ℕ} (r : ℕ) (R : Finset (Fin N) → Fin N → ℝ) (I : Fin N) :
    lroPValue r R I ≤ 1 := by
  classical
  rw [lroPValue_def]
  have hle : ((lroTuples r I).filter fun u ↦ ¬ lroWins R I u).card ≤ (N - 1).descFactorial r :=
    (Finset.card_filter_le _ _).trans_eq (card_lroTuples r I)
  have hcast :
      (((lroTuples r I).filter fun u ↦ ¬ lroWins R I u).card : ℝ) ≤
        ((N - 1).descFactorial r : ℝ) := by
    exact_mod_cast hle
  exact div_le_one_of_le₀ hcast (Nat.cast_nonneg _)

/-- Pairwise match rank
$\mathrm{rank}\{I; I, u_1, \ldots, u_r\} = \sum_{j=1}^r \mathbb{I}(I \succ u_j)$
of unit $I$ within the $(r + 1)$-way match $\{I, u_1, \ldots, u_r\}$. -/
noncomputable def lroMatchRank {N r : ℕ} (R : Finset (Fin N) → Fin N → ℝ)
    (I : Fin N) (u : Fin r → Fin N) : ℝ := by
  classical
  exact ∑ j : Fin r, if R (lroMatchFinset I u) (u j) < R (lroMatchFinset I u) I then (1 : ℝ) else 0

/-- Definitional unfolding of `lroMatchRank`. -/
theorem lroMatchRank_def {N r : ℕ} (R : Finset (Fin N) → Fin N → ℝ)
    (I : Fin N) (u : Fin r → Fin N)
    [DecidablePred (fun j : Fin r ↦ R (lroMatchFinset I u) (u j) < R (lroMatchFinset I u) I)] :
    lroMatchRank R I u =
      ∑ j : Fin r,
        if R (lroMatchFinset I u) (u j) < R (lroMatchFinset I u) I then (1 : ℝ) else 0 := by
  unfold lroMatchRank
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr

/-- The rank-sum Leave-$r$-Out placebo $p$-value
$p_{\mathrm{rs\text{-}LRO}}(I) =
((N - 1)^{\underline{r}})^{-1} \sum_{u \in \mathrm{lroTuples}(r, I)}
\frac{2}{r}(r - \mathrm{rank}\{I; I, u_1, \ldots, u_r\})$. -/
noncomputable def rankSumLROPValue {N : ℕ} (r : ℕ) (R : Finset (Fin N) → Fin N → ℝ)
    (I : Fin N) : ℝ :=
  (∑ u ∈ lroTuples r I, (2 / (r : ℝ)) * ((r : ℝ) - lroMatchRank R I u)) /
    ((N - 1).descFactorial r : ℝ)

/-- Definitional unfolding of `rankSumLROPValue`. -/
theorem rankSumLROPValue_def {N : ℕ} (r : ℕ) (R : Finset (Fin N) → Fin N → ℝ) (I : Fin N) :
    rankSumLROPValue r R I =
      (∑ u ∈ lroTuples r I, (2 / (r : ℝ)) * ((r : ℝ) - lroMatchRank R I u)) /
        ((N - 1).descFactorial r : ℝ) :=
  rfl

private lemma lroMatchFinset_two_eq {N : ℕ} (I : Fin N) (u : Fin 2 → Fin N) :
    lroMatchFinset I u = {u 0, u 1, I} := by
  ext x
  simp only [lroMatchFinset, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and,
    Fin.exists_fin_two, Finset.mem_singleton]
  tauto

private lemma lroMatchFinset_two_eq_first {N : ℕ} (I : Fin N) (u : Fin 2 → Fin N) :
    lroMatchFinset I u = {I, u 0, u 1} := by
  ext x
  simp only [lroMatchFinset, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and,
    Fin.exists_fin_two, Finset.mem_singleton]
  tauto

private lemma mem_lroTuples_two_iff {N : ℕ} (I : Fin N) (u : Fin 2 → Fin N) :
    u ∈ lroTuples 2 I ↔ (u 0, u 1) ∈ ltoPairs I := by
  rw [mem_lroTuples_iff, mem_ltoPairs_iff, Fin.forall_fin_two, and_assoc]
  dsimp only
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro hinj hEq
    exact (by decide : (0 : Fin 2) ≠ 1) (hinj hEq)
  · intro hne i j hEq
    fin_cases i <;> fin_cases j
    · rfl
    · exact False.elim (hne hEq)
    · exact False.elim (hne hEq.symm)
    · rfl

private lemma lroWins_two_iff {N : ℕ} (R : Finset (Fin N) → Fin N → ℝ)
    (I : Fin N) (u : Fin 2 → Fin N) :
    lroWins R I u ↔ ltoWins R I (u 0) (u 1) := by
  rw [lroWins_iff, Fin.forall_fin_two, ltoWins_iff, max_lt_iff, lroMatchFinset_two_eq]

private lemma descFactorial_two_cast (m : ℕ) :
    ((m.descFactorial 2 : ℕ) : ℝ) = (m : ℝ) * ((m - 1 : ℕ) : ℝ) := by
  rw [Nat.descFactorial_succ, Nat.descFactorial_one, Nat.cast_mul, mul_comm]

/-- At $r = 2$, the Leave-$r$-Out $p$-value recovers the naive Leave-Two-Out $p$-value:
$p_{\mathrm{LRO}}(2, R, I) = p_{\mathrm{naive\text{-}LTO}}(R, I)$. -/
theorem lroPValue_two_eq_naiveLTOPValue {N : ℕ}
    (R : Finset (Fin N) → Fin N → ℝ) (I : Fin N) :
    lroPValue 2 R I = naiveLTOPValue R I := by
  classical
  rw [lroPValue_def, naiveLTOPValue_def, descFactorial_two_cast (N - 1), Nat.sub_sub]
  congr 2
  refine Finset.card_bij (fun u _ ↦ (u 0, u 1)) ?_ ?_ ?_
  · intro u hu
    rw [Finset.mem_filter] at hu ⊢
    exact ⟨(mem_lroTuples_two_iff I u).mp hu.1, fun h ↦ hu.2 ((lroWins_two_iff R I u).mpr h)⟩
  · intro u₁ _ u₂ _ hEq
    funext j
    fin_cases j
    · exact (Prod.mk.inj hEq).1
    · exact (Prod.mk.inj hEq).2
  · intro p hp
    rw [Finset.mem_filter] at hp
    let u : Fin 2 → Fin N := ![p.1, p.2]
    have hu0 : u 0 = p.1 := rfl
    have hu1 : u 1 = p.2 := rfl
    refine ⟨u, Finset.mem_filter.mpr ⟨?_, ?_⟩, Prod.ext hu0 hu1⟩
    · rw [mem_lroTuples_two_iff, hu0, hu1]
      exact hp.1
    · rw [lroWins_two_iff, hu0, hu1]
      exact hp.2

/-- At $r = 2$, the rank-sum Leave-$r$-Out $p$-value recovers the rank-sum Leave-Two-Out $p$-value:
$p_{\mathrm{rs\text{-}LRO}}(2, R, I) = p_{\mathrm{rs\text{-}LTO}}(R, I)$. -/
theorem rankSumLROPValue_two_eq_rankSumLTOPValue {N : ℕ}
    (R : Finset (Fin N) → Fin N → ℝ) (I : Fin N) :
    rankSumLROPValue 2 R I = rankSumLTOPValue R I := by
  classical
  rw [rankSumLROPValue_def, rankSumLTOPValue_def, descFactorial_two_cast (N - 1), Nat.sub_sub]
  congr 1
  refine Finset.sum_bij (fun u _ ↦ (u 0, u 1)) ?_ ?_ ?_ ?_
  · intro u hu
    exact (mem_lroTuples_two_iff I u).mp hu
  · intro u₁ _ u₂ _ hEq
    funext j
    fin_cases j
    · exact (Prod.mk.inj hEq).1
    · exact (Prod.mk.inj hEq).2
  · intro p hp
    let u : Fin 2 → Fin N := ![p.1, p.2]
    refine ⟨u, (mem_lroTuples_two_iff I u).mpr hp, Prod.ext rfl rfl⟩
  · intro u _
    have hswap : ({I, u 1, u 0} : Finset (Fin N)) = {I, u 0, u 1} := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    simp only [lroMatchRank_def, ltoTripleRank_def, Fin.sum_univ_two, ltoPairWins_iff,
      lroMatchFinset_two_eq_first I u, hswap]
    norm_num
    ring

private lemma card_lroMatchFinset {N r : ℕ} {I : Fin N} {u : Fin r → Fin N}
    (hu : u ∈ lroTuples r I) :
    (lroMatchFinset I u).card = r + 1 := by
  rcases mem_lroTuples_iff.mp hu with ⟨hne, hinj⟩
  rw [lroMatchFinset_def, Finset.card_insert_of_notMem,
    Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
  exact hne

/-- The Leave-$r$-Out strange-set inequality
$(1 - \alpha) \binom{N - 1}{r} \le A_{N, r}(s)$, where
$s = |\{I \in [N] \mid p_{\mathrm{LRO}}(r, R, I) \le \alpha\}| \ge 1$. -/
theorem lroAuxSeq_card_strange_ge {N r : ℕ} (hr : 0 < r) (hN : r < N)
    (R : Finset (Fin N) → Fin N → ℝ) {α : ℝ} {s : ℕ}
    (hs_eq : s = (Finset.univ.filter fun I : Fin N ↦ lroPValue r R I ≤ α).card)
    (hs_pos : 1 ≤ s) :
    (1 - α) * (Nat.choose (N - 1) r : ℝ) ≤ lroAuxSeq N r s := by
  classical
  set S := Finset.univ.filter fun I : Fin N ↦ lroPValue r R I ≤ α
  have hdesc_pos : 0 < (N - 1).descFactorial r :=
    Nat.descFactorial_pos.mpr (by omega)
  have hdesc_pos_real : (0 : ℝ) < ((N - 1).descFactorial r : ℝ) :=
    Nat.cast_pos.mpr hdesc_pos
  have hI_wins :
      ∀ I ∈ S,
        (1 - α) * ((N - 1).descFactorial r : ℝ) ≤
          (((lroTuples r I).filter fun u ↦ lroWins R I u).card : ℝ) := by
    intro I hI
    have hp : lroPValue r R I ≤ α := (Finset.mem_filter.mp hI).2
    rw [lroPValue_def, div_le_iff₀ hdesc_pos_real] at hp
    have hpart :
        ((lroTuples r I).filter fun u ↦ lroWins R I u).card +
          ((lroTuples r I).filter fun u ↦ ¬ lroWins R I u).card =
          (N - 1).descFactorial r := by
      rw [Finset.card_filter_add_card_filter_not, card_lroTuples]
    have hpart_real :
        (((lroTuples r I).filter fun u ↦ lroWins R I u).card : ℝ) +
          (((lroTuples r I).filter fun u ↦ ¬ lroWins R I u).card : ℝ) =
          ((N - 1).descFactorial r : ℝ) := by
      exact_mod_cast hpart
    linarith
  have hsum_lower :
      (s : ℝ) * ((1 - α) * ((N - 1).descFactorial r : ℝ)) ≤
        ((∑ I ∈ S, ((lroTuples r I).filter fun u ↦ lroWins R I u).card : ℕ) : ℝ) := by
    rw [Nat.cast_sum]
    calc
      (s : ℝ) * ((1 - α) * ((N - 1).descFactorial r : ℝ)) =
          ∑ _I ∈ S, (1 - α) * ((N - 1).descFactorial r : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, hs_eq]
      _ ≤ ∑ I ∈ S, (((lroTuples r I).filter fun u ↦ lroWins R I u).card : ℝ) :=
        Finset.sum_le_sum hI_wins
  set W :=
    (S ×ˢ Finset.univ).filter fun p : Fin N × (Fin r → Fin N) ↦
      p.2 ∈ lroTuples r p.1 ∧ lroWins R p.1 p.2
  have hW_card :
      W.card = ∑ I ∈ S, ((lroTuples r I).filter fun u ↦ lroWins R I u).card := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
    congr 1
    ext u
    simp [lroTuples]
  set P := (Finset.powersetCard (r + 1) Finset.univ) \ (Finset.powersetCard (r + 1) Sᶜ)
  have hP_card : P.card = N.choose (r + 1) - (N - s).choose (r + 1) := by
    have hsub : Finset.powersetCard (r + 1) Sᶜ ⊆ Finset.powersetCard (r + 1) Finset.univ :=
      Finset.powersetCard_mono (Finset.subset_univ Sᶜ)
    have hSc : Sᶜ.card = N - s := by
      rw [Finset.card_compl, Fintype.card_fin, hs_eq]
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_powersetCard,
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, hSc]
  have hmaps : ∀ p ∈ W, lroMatchFinset p.1 p.2 ∈ P := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpS, htuple, _⟩
    have hI_S : p.1 ∈ S := (Finset.mem_product.mp hpS).1
    rw [Finset.mem_sdiff, Finset.mem_powersetCard, Finset.mem_powersetCard]
    refine ⟨⟨Finset.subset_univ _, card_lroMatchFinset htuple⟩, ?_⟩
    rintro ⟨hsub, _⟩
    have hp1_mem : p.1 ∈ lroMatchFinset p.1 p.2 := Finset.mem_insert_self p.1 _
    exact Finset.mem_compl.mp (hsub hp1_mem) hI_S
  have hfiber_le :
      ∀ M ∈ P, (W.filter fun p ↦ lroMatchFinset p.1 p.2 = M).card ≤ r.factorial := by
    intro M hM
    set F := W.filter fun p ↦ lroMatchFinset p.1 p.2 = M
    rcases F.eq_empty_or_nonempty with hEmpty | ⟨p₀, hp₀⟩
    · simp [hEmpty]
    · have hM_card : M.card = r + 1 :=
        (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp hM).1).2
      have huniq : ∀ p ∈ F, p.1 = p₀.1 := by
        intro p hp
        by_contra hne
        rcases Finset.mem_filter.mp hp with ⟨hpW, hpM⟩
        rcases Finset.mem_filter.mp hp₀ with ⟨hp₀W, hp₀M⟩
        rcases (Finset.mem_filter.mp hpW).2 with ⟨_, hwin⟩
        rcases (Finset.mem_filter.mp hp₀W).2 with ⟨_, hwin₀⟩
        have hp_in_M : p.1 ∈ lroMatchFinset p₀.1 p₀.2 := by
          rw [hp₀M, ← hpM]
          exact Finset.mem_insert_self p.1 _
        rw [lroMatchFinset_def, Finset.mem_insert, Finset.mem_image] at hp_in_M
        rcases hp_in_M with hEq | ⟨j₀, _, hj₀⟩
        · exact hne hEq
        · have hp₀_in_M : p₀.1 ∈ lroMatchFinset p.1 p.2 := by
            rw [hpM, ← hp₀M]
            exact Finset.mem_insert_self p₀.1 _
          rw [lroMatchFinset_def, Finset.mem_insert, Finset.mem_image] at hp₀_in_M
          rcases hp₀_in_M with hEq | ⟨j₁, _, hj₁⟩
          · exact hne hEq.symm
          · have hlt1 : R M p.1 < R M p₀.1 := by
              have h := (lroWins_iff R p₀.1 p₀.2).mp hwin₀ j₀
              rwa [hp₀M, hj₀] at h
            have hlt2 : R M p₀.1 < R M p.1 := by
              have h := (lroWins_iff R p.1 p.2).mp hwin j₁
              rwa [hpM, hj₁] at h
            exact lt_asymm hlt1 hlt2
      have hinj_snd :
          F.card = (F.image Prod.snd).card := by
        symm
        refine Finset.card_image_of_injOn fun p₁ hp₁ p₂ hp₂ hEq ↦ ?_
        exact Prod.ext ((huniq p₁ hp₁).trans (huniq p₂ hp₂).symm) hEq
      have hsub_snd :
          F.image Prod.snd ⊆
            Finset.univ.filter fun u : Fin r → Fin N ↦
              (∀ j : Fin r, u j ∈ M.erase p₀.1) ∧ Function.Injective u := by
        intro u hu
        rcases Finset.mem_image.mp hu with ⟨p, hp, rfl⟩
        have hp1 : p.1 = p₀.1 := huniq p hp
        rcases Finset.mem_filter.mp hp with ⟨hpW, hpM⟩
        rcases (Finset.mem_filter.mp hpW).2 with ⟨htuple, _⟩
        rcases mem_lroTuples_iff.mp htuple with ⟨hne, hinj⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨?_, hinj⟩⟩
        intro j
        rw [Finset.mem_erase, ← hp1, ← hpM, lroMatchFinset_def]
        exact ⟨hne j, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j))⟩
      have hp₀_mem_M : p₀.1 ∈ M := by
        rw [← (Finset.mem_filter.mp hp₀).2]
        exact Finset.mem_insert_self p₀.1 _
      have hcard_erase : (M.erase p₀.1).card = r := by
        rw [Finset.card_erase_of_mem hp₀_mem_M, hM_card, Nat.add_sub_cancel]
      rw [hinj_snd]
      calc
        (F.image Prod.snd).card ≤
            (Finset.univ.filter fun u : Fin r → Fin N ↦
              (∀ j : Fin r, u j ∈ M.erase p₀.1) ∧ Function.Injective u).card :=
          Finset.card_le_card hsub_snd
        _ = r.factorial := by
          rw [card_injective_into_finset, hcard_erase, Nat.descFactorial_self]
  have hW_le : W.card ≤ (N.choose (r + 1) - (N - s).choose (r + 1)) * r.factorial := by
    have hfib :=
      Finset.card_eq_sum_card_fiberwise
        (f := fun p : Fin N × (Fin r → Fin N) ↦ lroMatchFinset p.1 p.2) hmaps
    rw [← hP_card, hfib, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum hfiber_le
  have hchoose_le : (N - s).choose (r + 1) ≤ N.choose (r + 1) :=
    Nat.choose_le_choose (r + 1) (Nat.sub_le N s)
  have hW_le_real :
      (W.card : ℝ) ≤
        ((N.choose (r + 1) : ℝ) - ((N - s).choose (r + 1) : ℝ)) * (r.factorial : ℝ) := by
    have hcast :
        (W.card : ℝ) ≤
          (((N.choose (r + 1) - (N - s).choose (r + 1) : ℕ) : ℝ) * (r.factorial : ℝ)) := by
      exact_mod_cast hW_le
    rwa [Nat.cast_sub hchoose_le] at hcast
  have hdesc_eq :
      ((N - 1).descFactorial r : ℝ) = ((N - 1).choose r : ℝ) * (r.factorial : ℝ) := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, mul_comm]
  have hrfac_pos : (0 : ℝ) < (r.factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos r)
  have hs_pos_real : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs_pos
  have hcomb :
      ((s : ℝ) * (r.factorial : ℝ)) * ((1 - α) * ((N - 1).choose r : ℝ)) ≤
        ((s : ℝ) * (r.factorial : ℝ)) * (lroAuxSeq N r s) := by
    rw [lroAuxSeq_def]
    have hdiv :
        ((s : ℝ) * (r.factorial : ℝ)) *
            (((N.choose (r + 1) : ℝ) - ((N - s).choose (r + 1) : ℝ)) / (s : ℝ)) =
          ((N.choose (r + 1) : ℝ) - ((N - s).choose (r + 1) : ℝ)) * (r.factorial : ℝ) := by
      rw [mul_comm (s : ℝ), mul_assoc, mul_div_cancel₀ _ hs_pos_real.ne', mul_comm]
    rw [hdiv]
    have h1 :
        ((s : ℝ) * (r.factorial : ℝ)) * ((1 - α) * ((N - 1).choose r : ℝ)) =
          (s : ℝ) * ((1 - α) * ((N - 1).descFactorial r : ℝ)) := by
      rw [hdesc_eq]
      ring
    rw [h1]
    exact hsum_lower.trans (by rwa [← hW_card])
  exact le_of_mul_le_mul_left hcomb (mul_pos hs_pos_real hrfac_pos)

/-- Finite-sample Type-I error bound for the Leave-$r$-Out placebo test: for $0 < r < N$ and
$0 \le \alpha < r / (r + 1)$,
$\mathbb{P}(p_{\mathrm{LRO}}(r, R, I) \le \alpha) \le
N^{-1} \max \{k \in [N] \mid A_{N, r}(k) \ge (1 - \alpha) \binom{N - 1}{r}\}$. -/
theorem uniformRejectProb_lroPValue_le {N r : ℕ} (hr : 0 < r) (hN : r < N)
    (R : Finset (Fin N) → Fin N → ℝ) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α < (r : ℝ) / ((r + 1 : ℕ) : ℝ)) :
    uniformRejectProb (lroPValue r R) α ≤
      (((Finset.Icc 1 N).filter fun k ↦
        (1 - α) * (Nat.choose (N - 1) r : ℝ) ≤ lroAuxSeq N r k).sup id : ℕ) / (N : ℝ) := by
  classical
  rw [uniformRejectProb_def]
  set S := Finset.univ.filter fun I : Fin N ↦ lroPValue r R I ≤ α
  set s := S.card
  set K :=
    (Finset.Icc 1 N).filter fun k ↦
      (1 - α) * (Nat.choose (N - 1) r : ℝ) ≤ lroAuxSeq N r k
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  refine div_le_div_of_nonneg_right ?_ hNpos.le
  have hchoose_pos : (0 : ℝ) < (Nat.choose (N - 1) r : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have h1_mem : 1 ∈ K := by
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨le_rfl, hN1⟩, ?_⟩
    rw [lroAuxSeq_one N r hN1]
    nlinarith
  have hN_not_mem : N ∉ K := by
    rw [Finset.mem_filter]
    rintro ⟨_, hle⟩
    rw [lroAuxSeq_self N r hN1] at hle
    have hr1_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hα_mul : α * ((r + 1 : ℕ) : ℝ) < (r : ℝ) := (lt_div_iff₀ hr1_pos).mp hα1
    have hle_mul :
        (1 - α) * (Nat.choose (N - 1) r : ℝ) * ((r + 1 : ℕ) : ℝ) ≤
          (Nat.choose (N - 1) r : ℝ) :=
      (le_div_iff₀ hr1_pos).mp hle
    push_cast at hα_mul hle_mul
    nlinarith
  rcases Nat.eq_zero_or_pos s with hs0 | hs_pos
  · rw [hs0]
    exact_mod_cast (Nat.zero_le 1).trans (Finset.le_sup (f := id) h1_mem)
  · have hs_le_N : s ≤ N := (Finset.card_le_univ S).trans_eq (Fintype.card_fin N)
    have hs_aux := lroAuxSeq_card_strange_ge hr hN R rfl hs_pos
    have hs_mem : s ∈ K :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hs_pos, hs_le_N⟩, hs_aux⟩
    have hs_ne_N : s ≠ N := fun hEq ↦ hN_not_mem (hEq ▸ hs_mem)
    have hs_lt_N : s < N := lt_of_le_of_ne hs_le_N hs_ne_N
    have hs_mem' : s ∈ K :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hs_pos, hs_lt_N.le⟩, hs_aux⟩
    exact_mod_cast Finset.le_sup (f := id) hs_mem'

private lemma card_lroTuples_fiber_eq {N r : ℕ} (I : Fin N) (j : Fin r)
    {c c' : Fin N} (hc : c ∈ Finset.univ.erase I) (hc' : c' ∈ Finset.univ.erase I) :
    ((lroTuples r I).filter fun u ↦ u j = c).card =
      ((lroTuples r I).filter fun u ↦ u j = c').card := by
  have hcI : c ≠ I := (Finset.mem_erase.mp hc).1
  have hc'I : c' ≠ I := (Finset.mem_erase.mp hc').1
  let σ : Equiv.Perm (Fin N) := Equiv.swap c c'
  have hσI : σ I = I := Equiv.swap_apply_of_ne_of_ne hcI.symm hc'I.symm
  refine Finset.card_bij (fun u _ ↦ σ ∘ u) ?_ ?_ ?_
  · intro u hu
    rcases Finset.mem_filter.mp hu with ⟨htuple, huj⟩
    rcases mem_lroTuples_iff.mp htuple with ⟨hne, hinj⟩
    refine Finset.mem_filter.mpr ⟨mem_lroTuples_iff.mpr ⟨?_, σ.injective.comp hinj⟩, ?_⟩
    · intro k hEq
      exact hne k (σ.injective (hEq.trans hσI.symm))
    · dsimp [σ]
      rw [huj, Equiv.swap_apply_left]
  · intro u₁ _ u₂ _ hEq
    funext k
    exact σ.injective (congrFun hEq k)
  · intro u hu
    rcases Finset.mem_filter.mp hu with ⟨htuple, huj⟩
    rcases mem_lroTuples_iff.mp htuple with ⟨hne, hinj⟩
    refine
      ⟨σ ∘ u,
        Finset.mem_filter.mpr ⟨mem_lroTuples_iff.mpr ⟨?_, σ.injective.comp hinj⟩, ?_⟩, ?_⟩
    · intro k hEq
      exact hne k (σ.injective (hEq.trans hσI.symm))
    · dsimp [σ]
      rw [huj, Equiv.swap_apply_right]
    · funext k
      simp [σ]

private lemma mul_card_lroTuples_fiber {N r : ℕ} (I : Fin N) (j : Fin r)
    {c : Fin N} (hc : c ∈ Finset.univ.erase I) :
    (N - 1) * ((lroTuples r I).filter fun u ↦ u j = c).card =
      (N - 1).descFactorial r := by
  have hmaps : ∀ u ∈ lroTuples r I, u j ∈ Finset.univ.erase I := by
    intro u hu
    exact Finset.mem_erase.mpr ⟨(mem_lroTuples_iff.mp hu).1 j, Finset.mem_univ _⟩
  have hsum :=
    Finset.card_eq_sum_card_fiberwise (f := fun u : Fin r → Fin N ↦ u j) hmaps
  rw [card_lroTuples] at hsum
  rw [hsum]
  have hcongr :
      ∑ c' ∈ Finset.univ.erase I, ((lroTuples r I).filter fun u ↦ u j = c').card =
        ∑ _c' ∈ Finset.univ.erase I, ((lroTuples r I).filter fun u ↦ u j = c).card :=
    Finset.sum_congr rfl fun c' hc' ↦ card_lroTuples_fiber_eq I j hc' hc
  rw [hcongr, Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ I),
    Finset.card_univ, Fintype.card_fin]

private lemma update_mem_lroTuples_fiber {N r : ℕ} {I c : Fin N} (j : Fin r)
    {u : Fin r → Fin N} (hu : u ∈ (lroTuples r I).filter fun u ↦ u j = c) :
    Function.update u j I ∈ (lroTuples r c).filter fun v ↦ v j = I := by
  rcases Finset.mem_filter.mp hu with ⟨htuple, huj⟩
  rcases mem_lroTuples_iff.mp htuple with ⟨hne, hinj⟩
  refine Finset.mem_filter.mpr ⟨mem_lroTuples_iff.mpr ⟨?_, ?_⟩, Function.update_self j I u⟩
  · intro k
    by_cases hkj : k = j
    · subst hkj
      rw [Function.update_self, ← huj]
      exact (hne k).symm
    · rw [Function.update_of_ne hkj, ← huj]
      exact fun hEq ↦ hkj (hinj hEq)
  · intro k₁ k₂ hEq
    by_cases hk1 : k₁ = j <;> by_cases hk2 : k₂ = j
    · exact hk1.trans hk2.symm
    · subst hk1
      rw [Function.update_self, Function.update_of_ne hk2] at hEq
      exact False.elim (hne k₂ hEq.symm)
    · subst hk2
      rw [Function.update_of_ne hk1, Function.update_self] at hEq
      exact False.elim (hne k₁ hEq)
    · rw [Function.update_of_ne hk1, Function.update_of_ne hk2] at hEq
      exact hinj hEq

private lemma lroMatchFinset_update {N r : ℕ} (I c : Fin N) (j : Fin r)
    {u : Fin r → Fin N} (huj : u j = c) :
    lroMatchFinset c (Function.update u j I) = lroMatchFinset I u := by
  ext x
  simp only [lroMatchFinset, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro (rfl | ⟨k, rfl⟩)
    · exact Or.inr ⟨j, huj⟩
    · by_cases hkj : k = j
      · subst hkj
        rw [Function.update_self]
        exact Or.inl rfl
      · rw [Function.update_of_ne hkj]
        exact Or.inr ⟨k, rfl⟩
  · rintro (hx | ⟨k, rfl⟩)
    · rw [hx]
      exact Or.inr ⟨j, Function.update_self j I u⟩
    · by_cases hkj : k = j
      · subst hkj
        exact Or.inl huj
      · exact Or.inr ⟨k, Function.update_of_ne hkj I u⟩

private lemma mul_sum_lroTuples_fiber_le {N r : ℕ} (R : Finset (Fin N) → Fin N → ℝ)
    (j : Fin r) {I c : Fin N} (hcI : c ≠ I) :
    ((N - 1 : ℕ) : ℝ) *
      (∑ u ∈ (lroTuples r I).filter (fun u ↦ u j = c),
        if R (lroMatchFinset I u) (u j) < R (lroMatchFinset I u) I then (1 : ℝ) else 0) ≤
      ((N - 1).descFactorial r : ℝ) := by
  have hle_card :
      (∑ u ∈ (lroTuples r I).filter (fun u ↦ u j = c),
        if R (lroMatchFinset I u) (u j) < R (lroMatchFinset I u) I then (1 : ℝ) else 0) ≤
        (((lroTuples r I).filter (fun u ↦ u j = c)).card : ℝ) := by
    calc
      (∑ u ∈ (lroTuples r I).filter (fun u ↦ u j = c),
          if R (lroMatchFinset I u) (u j) < R (lroMatchFinset I u) I then (1 : ℝ) else 0) ≤
          ∑ _u ∈ (lroTuples r I).filter (fun u ↦ u j = c), (1 : ℝ) := by
        refine Finset.sum_le_sum fun u _ ↦ ?_
        split_ifs <;> norm_num
      _ = (((lroTuples r I).filter (fun u ↦ u j = c)).card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hmul_card :
      ((N - 1 : ℕ) : ℝ) * (((lroTuples r I).filter (fun u ↦ u j = c)).card : ℝ) =
        ((N - 1).descFactorial r : ℝ) := by
    exact_mod_cast mul_card_lroTuples_fiber I j (Finset.mem_erase.mpr ⟨hcI, Finset.mem_univ c⟩)
  exact (mul_le_mul_of_nonneg_left hle_card (Nat.cast_nonneg _)).trans_eq hmul_card

private lemma mul_sum_lroTuples_fiber_pair_le {N r : ℕ} (R : Finset (Fin N) → Fin N → ℝ)
    (j : Fin r) {I c : Fin N} (hcI : c ≠ I) :
    ((N - 1 : ℕ) : ℝ) *
      (∑ u ∈ (lroTuples r I).filter (fun u ↦ u j = c),
        if R (lroMatchFinset I u) (u j) < R (lroMatchFinset I u) I then (1 : ℝ) else 0) +
    ((N - 1 : ℕ) : ℝ) *
      (∑ v ∈ (lroTuples r c).filter (fun v ↦ v j = I),
        if R (lroMatchFinset c v) (v j) < R (lroMatchFinset c v) c then (1 : ℝ) else 0) ≤
      ((N - 1).descFactorial r : ℝ) := by
  rw [← mul_add]
  have hbij_sum :
      (∑ v ∈ (lroTuples r c).filter (fun v ↦ v j = I),
        if R (lroMatchFinset c v) (v j) < R (lroMatchFinset c v) c then (1 : ℝ) else 0) =
        ∑ u ∈ (lroTuples r I).filter (fun u ↦ u j = c),
          if R (lroMatchFinset c (Function.update u j I)) ((Function.update u j I) j) <
              R (lroMatchFinset c (Function.update u j I)) c then (1 : ℝ) else 0 := by
    symm
    refine Finset.sum_bij (fun u _ ↦ Function.update u j I) ?_ ?_ ?_ ?_
    · intro u hu
      exact update_mem_lroTuples_fiber j hu
    · intro u₁ hu₁ u₂ hu₂ hEq
      have h1 : u₁ j = c := (Finset.mem_filter.mp hu₁).2
      have h2 : u₂ j = c := (Finset.mem_filter.mp hu₂).2
      funext k
      by_cases hkj : k = j
      · subst hkj
        exact h1.trans h2.symm
      · have hk := congrFun hEq k
        rwa [Function.update_of_ne hkj, Function.update_of_ne hkj] at hk
    · intro v hv
      have hvj : v j = I := (Finset.mem_filter.mp hv).2
      refine ⟨Function.update v j c, update_mem_lroTuples_fiber j hv, ?_⟩
      funext k
      by_cases hkj : k = j
      · subst hkj
        rw [Function.update_self, hvj]
      · rw [Function.update_of_ne hkj, Function.update_of_ne hkj]
    · intro _ _
      rfl
  rw [hbij_sum, ← Finset.sum_add_distrib]
  have hsum_le_card :
      (∑ u ∈ (lroTuples r I).filter (fun u ↦ u j = c),
        ((if R (lroMatchFinset I u) (u j) < R (lroMatchFinset I u) I then (1 : ℝ) else 0) +
          (if R (lroMatchFinset c (Function.update u j I)) ((Function.update u j I) j) <
              R (lroMatchFinset c (Function.update u j I)) c then (1 : ℝ) else 0))) ≤
        (((lroTuples r I).filter (fun u ↦ u j = c)).card : ℝ) := by
    calc
      (∑ u ∈ (lroTuples r I).filter (fun u ↦ u j = c),
          ((if R (lroMatchFinset I u) (u j) < R (lroMatchFinset I u) I then (1 : ℝ) else 0) +
            (if R (lroMatchFinset c (Function.update u j I)) ((Function.update u j I) j) <
                R (lroMatchFinset c (Function.update u j I)) c then (1 : ℝ) else 0))) ≤
          ∑ _u ∈ (lroTuples r I).filter (fun u ↦ u j = c), (1 : ℝ) := by
        refine Finset.sum_le_sum fun u hu ↦ ?_
        have huj : u j = c := (Finset.mem_filter.mp hu).2
        rw [lroMatchFinset_update I c j huj, Function.update_self, huj]
        split_ifs with h1 h2
        · exact False.elim (lt_asymm h1 h2)
        · norm_num
        · norm_num
        · norm_num
      _ = (((lroTuples r I).filter (fun u ↦ u j = c)).card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hmul_card :
      ((N - 1 : ℕ) : ℝ) * (((lroTuples r I).filter (fun u ↦ u j = c)).card : ℝ) =
        ((N - 1).descFactorial r : ℝ) := by
    exact_mod_cast mul_card_lroTuples_fiber I j (Finset.mem_erase.mpr ⟨hcI, Finset.mem_univ c⟩)
  exact (mul_le_mul_of_nonneg_left hsum_le_card (Nat.cast_nonneg _)).trans_eq hmul_card

/-- Finite-sample Type-I error bound for the rank-sum Leave-$r$-Out placebo test: for $0 < r < N$
and $\alpha \ge 0$,
$\mathbb{P}(p_{\mathrm{rs\text{-}LRO}}(r, R, I) \le \alpha) \le
(\lfloor (N - 1)\alpha \rfloor + 1) / N$. -/
theorem uniformRejectProb_rankSumLROPValue_le {N r : ℕ} (hr : 0 < r) (hN : r < N)
    (R : Finset (Fin N) → Fin N → ℝ) {α : ℝ} (hα : 0 ≤ α) :
    uniformRejectProb (rankSumLROPValue r R) α ≤
      ((⌊((N - 1 : ℕ) : ℝ) * α⌋₊ : ℝ) + 1) / (N : ℝ) := by
  classical
  rw [uniformRejectProb_def]
  set S := Finset.univ.filter fun I : Fin N ↦ rankSumLROPValue r R I ≤ α
  set s := S.card
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  refine div_le_div_of_nonneg_right ?_ hNpos.le
  rcases Nat.eq_zero_or_pos s with hs0 | hs_pos
  · rw [hs0, Nat.cast_zero]
    exact add_nonneg (Nat.cast_nonneg _) zero_le_one
  · have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
    have hdesc_pos : (0 : ℝ) < ((N - 1).descFactorial r : ℝ) :=
      Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by omega))
    let f : Fin r → Fin N → Fin N → ℝ :=
      fun j I c ↦
        ((N - 1 : ℕ) : ℝ) *
          ∑ u ∈ (lroTuples r I).filter (fun u ↦ u j = c),
            if R (lroMatchFinset I u) (u j) < R (lroMatchFinset I u) I then (1 : ℝ) else 0
    have hI_le :
        ∀ I ∈ S,
          (r : ℝ) * (1 - α / 2) * ((N - 1).descFactorial r : ℝ) ≤
            ∑ u ∈ lroTuples r I, lroMatchRank R I u := by
      intro I hI
      have hp : rankSumLROPValue r R I ≤ α := (Finset.mem_filter.mp hI).2
      rw [rankSumLROPValue_def, div_le_iff₀ hdesc_pos, ← Finset.mul_sum,
        Finset.sum_sub_distrib, Finset.sum_const, card_lroTuples, nsmul_eq_mul,
        div_mul_eq_mul_div, div_le_iff₀ hr_pos] at hp
      linarith
    have hsum_lower :
        ((N - 1 : ℕ) : ℝ) *
          ((s : ℝ) * ((r : ℝ) * (1 - α / 2) * ((N - 1).descFactorial r : ℝ))) ≤
          ∑ j : Fin r, ∑ I ∈ S, ∑ c ∈ Finset.univ.erase I, f j I c := by
      have h1 :
          (s : ℝ) * ((r : ℝ) * (1 - α / 2) * ((N - 1).descFactorial r : ℝ)) ≤
            ∑ I ∈ S, ∑ u ∈ lroTuples r I, lroMatchRank R I u := by
        calc
          (s : ℝ) * ((r : ℝ) * (1 - α / 2) * ((N - 1).descFactorial r : ℝ)) =
              ∑ _I ∈ S, (r : ℝ) * (1 - α / 2) * ((N - 1).descFactorial r : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ I ∈ S, ∑ u ∈ lroTuples r I, lroMatchRank R I u :=
            Finset.sum_le_sum hI_le
      refine (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)).trans_eq ?_
      have hrewrite :
          ∀ I ∈ S,
            ((N - 1 : ℕ) : ℝ) * ∑ u ∈ lroTuples r I, lroMatchRank R I u =
              ∑ j : Fin r, ∑ c ∈ Finset.univ.erase I, f j I c := by
        intro I _
        have hcongr :
            ∑ u ∈ lroTuples r I, lroMatchRank R I u =
              ∑ j : Fin r, ∑ u ∈ lroTuples r I,
                if R (lroMatchFinset I u) (u j) < R (lroMatchFinset I u) I then (1 : ℝ) else 0 := by
          calc
            ∑ u ∈ lroTuples r I, lroMatchRank R I u =
                ∑ u ∈ lroTuples r I, ∑ j : Fin r,
                  if R (lroMatchFinset I u) (u j) < R (lroMatchFinset I u) I
                  then (1 : ℝ) else 0 := by
              refine Finset.sum_congr rfl fun u _ ↦ lroMatchRank_def R I u
            _ = _ := Finset.sum_comm
        rw [hcongr, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hmaps : ∀ u ∈ lroTuples r I, u j ∈ Finset.univ.erase I := by
          intro u hu
          exact Finset.mem_erase.mpr ⟨(mem_lroTuples_iff.mp hu).1 j, Finset.mem_univ _⟩
        rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
      rw [Finset.mul_sum, Finset.sum_congr rfl hrewrite, Finset.sum_comm]
    have hj_bound :
        ∀ j : Fin r,
          ∑ I ∈ S, ∑ c ∈ Finset.univ.erase I, f j I c ≤
            ((s : ℝ) * ((s : ℝ) - 1) / 2 + (s : ℝ) * ((N : ℝ) - (s : ℝ))) *
              ((N - 1).descFactorial r : ℝ) := by
      intro j
      exact sum_erase_tournament_bound S hs_pos (f j) ((N - 1).descFactorial r : ℝ)
        (fun I c hcI ↦ mul_sum_lroTuples_fiber_le R j hcI)
        (fun I c hcI ↦ mul_sum_lroTuples_fiber_pair_le R j hcI)
    have htotal :
        ((N - 1 : ℕ) : ℝ) *
            ((s : ℝ) * ((r : ℝ) * (1 - α / 2) * ((N - 1).descFactorial r : ℝ))) ≤
          (r : ℝ) *
            (((s : ℝ) * ((s : ℝ) - 1) / 2 + (s : ℝ) * ((N : ℝ) - (s : ℝ))) *
              ((N - 1).descFactorial r : ℝ)) := by
      calc
        ((N - 1 : ℕ) : ℝ) *
            ((s : ℝ) * ((r : ℝ) * (1 - α / 2) * ((N - 1).descFactorial r : ℝ))) ≤
            ∑ j : Fin r, ∑ I ∈ S, ∑ c ∈ Finset.univ.erase I, f j I c := hsum_lower
        _ ≤ ∑ _j : Fin r,
            (((s : ℝ) * ((s : ℝ) - 1) / 2 + (s : ℝ) * ((N : ℝ) - (s : ℝ))) *
              ((N - 1).descFactorial r : ℝ)) :=
          Finset.sum_le_sum fun j _ ↦ hj_bound j
        _ = (r : ℝ) *
            (((s : ℝ) * ((s : ℝ) - 1) / 2 + (s : ℝ) * ((N : ℝ) - (s : ℝ))) *
              ((N - 1).descFactorial r : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hs_pos_real : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs_pos
    have hN1_cast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
    have hcancel :
        ((N - 1 : ℕ) : ℝ) * (1 - α / 2) ≤ ((s : ℝ) - 1) / 2 + ((N : ℝ) - (s : ℝ)) := by
      have hmul :
          ((s : ℝ) * (r : ℝ) * ((N - 1).descFactorial r : ℝ)) *
              (((N - 1 : ℕ) : ℝ) * (1 - α / 2)) ≤
            ((s : ℝ) * (r : ℝ) * ((N - 1).descFactorial r : ℝ)) *
              (((s : ℝ) - 1) / 2 + ((N : ℝ) - (s : ℝ))) := by
        linarith
      exact le_of_mul_le_mul_left hmul (mul_pos (mul_pos hs_pos_real hr_pos) hdesc_pos)
    have hs_bound : ((s - 1 : ℕ) : ℝ) ≤ ((N - 1 : ℕ) : ℝ) * α := by
      rw [Nat.cast_sub hs_pos, Nat.cast_one]
      linarith
    have hs_floor : s - 1 ≤ ⌊((N - 1 : ℕ) : ℝ) * α⌋₊ :=
      (Nat.le_floor_iff (mul_nonneg (Nat.cast_nonneg _) hα)).mpr hs_bound
    have hs_le : s ≤ ⌊((N - 1 : ℕ) : ℝ) * α⌋₊ + 1 := by omega
    exact_mod_cast hs_le

end Papers.arxiv_2401_07152.SyntheticControl
end
