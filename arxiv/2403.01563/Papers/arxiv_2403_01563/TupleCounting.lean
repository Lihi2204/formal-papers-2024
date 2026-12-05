module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayush Basu, Vojtěch Rödl, Marcelo Sales,
   "The $k$-representation number of the random graph", arXiv:2403.01563 (v1),
   https://arxiv.org/abs/2403.01563. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_01563.TupleMultiplicity

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Admissible Tuple Counting for `arXiv:2403.01563v1`

This module formalizes Section 8.1 (Claim 8.1 and Proposition 6.6) of *The $k$-representation
number of the random graph* (`arXiv:2403.01563v1`) under standard Lean axioms, uniformly for
base sets of size $l \in \{0, 2\}$, building on `TupleMultiplicity`:

- Claim 8.1 (`claim8_1_backward_seq_sum`): hypergeometric concentration for the weighted sum over
  backward degree sequences $\mathcal{J}_\gamma(U)$.
- Per-sequence admissible-tuple count (`card_admissibleTuplesFor_inPM`) via inductive extension
  under Property $\mathscr{P}(\alpha, t)$.
- Proposition 6.6 (`proposition6_6_admissible_tuples_count`): total $\gamma$-admissible tuple
  count $|\overrightarrow{\mathcal{B}}_\gamma(U)|$.

## Main declarations

- `Papers.«arxiv-2403.01563».claim8_1_backward_seq_sum`
- `Papers.«arxiv-2403.01563».card_admissibleTuplesFor_inPM`
- `Papers.«arxiv-2403.01563».proposition6_6_admissible_tuples_count`

## Source correspondence

- `Section6.tex`: `\label{thm: numberofgammatuples}`.
- `Section8.tex`: `\label{thm: clm7.1}` (Section 8.1).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2403_01563

open Filter Finset MeasureTheory ProbabilityTheory Real SimpleGraph

/-! ### 1. Bernoulli, Relative Error, and Backward-Star Helpers -/

private theorem one_sub_mul_le_pow_one_sub {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    ∀ m : ℕ, 1 - (m : ℝ) * δ ≤ (1 - δ) ^ m
  | 0 => by simp
  | m + 1 => by
    have ih := one_sub_mul_le_pow_one_sub hδ0 hδ1 m
    have h1md : 0 ≤ 1 - δ := sub_nonneg.mpr hδ1
    have hmul := mul_le_mul_of_nonneg_right ih h1md
    have hsq : 0 ≤ (m : ℝ) * δ ^ 2 := by positivity
    rw [pow_succ]; push_cast; linarith

private theorem pow_one_add_le_one_add_two_mul {δ : ℝ} {m : ℕ} (hδ : 0 ≤ δ)
    (hmδ : (m : ℝ) * δ ≤ 1 / 2) : (1 + δ) ^ m ≤ 1 + 2 * (m : ℝ) * δ := by
  have h1 : (1 + δ) ^ m ≤ Real.exp ((m : ℝ) * δ) := by
    calc (1 + δ) ^ m ≤ (Real.exp δ) ^ m :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp δ]) m
      _ = Real.exp ((m : ℝ) * δ) := by rw [← Real.exp_nat_mul]
  set y : ℝ := (m : ℝ) * δ
  have hy0 : 0 ≤ y := mul_nonneg (Nat.cast_nonneg m) hδ
  have hexp_neg : 1 - y ≤ (Real.exp y)⁻¹ := by
    rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-y)]
  have hpos_1my : 0 < 1 - y := by linarith
  have hexp_inv : Real.exp y ≤ (1 - y)⁻¹ :=
    (le_inv_comm₀ hpos_1my (Real.exp_pos y)).mp hexp_neg
  have hinv_le : (1 - y)⁻¹ ≤ 1 + 2 * y := by
    rw [inv_le_iff_one_le_mul₀' hpos_1my]; nlinarith
  linarith

private theorem inPM_comp_rel {x y z δ₁ δ₂ δ₃ : ℝ} (hz : 0 ≤ z) (hδ₁ : 0 ≤ δ₁) (hδ₂ : δ₂ ≤ 1)
    (h1 : InPM x y (δ₁ * y)) (h2 : InPM y z (δ₂ * z))
    (hδ : 2 * δ₁ + δ₂ ≤ δ₃) : InPM x z (δ₃ * z) := by
  rw [inPM_iff_abs_sub_le] at h1 h2 ⊢
  have hy_le : y ≤ 2 * z := by
    have : y ≤ z + δ₂ * z := by linarith [(abs_sub_le_iff.mp h2).1]
    nlinarith
  have htri : |x - z| ≤ |x - y| + |y - z| := abs_sub_le x y z
  have hxy : |x - y| ≤ 2 * δ₁ * z := h1.trans (by nlinarith)
  nlinarith

private theorem card_tupleFinset_of_injective {V : Type*} {m : ℕ} {x : Fin m → V}
    (hx : Function.Injective x) : (tupleFinset x).card = m := by
  classical
  calc (tupleFinset x).card
      = (Finset.univ : Finset (Fin m)).card := by
        refine (Finset.card_bij (fun (i : Fin m) _ ↦ x i)
          (fun i _ ↦ mem_tupleFinset_iff.mpr ⟨i, rfl⟩)
          (fun _ _ _ _ h ↦ hx h)
          (fun v hv ↦ by
            obtain ⟨i, rfl⟩ := mem_tupleFinset_iff.mp hv
            exact ⟨i, Finset.mem_univ _, rfl⟩)).symm
    _ = m := Finset.card_fin m

private noncomputable def starPairs (t : ℕ) (s : Fin t) : Finset (Sym2 (Fin t)) :=
  (Finset.univ.filter fun a : Fin t ↦ a.1 < s.1).image fun a ↦ s(a, s)

private noncomputable def upperPairs (t l : ℕ) : Finset (Sym2 (Fin t)) :=
  (Finset.univ.filter fun s : Fin t ↦ l ≤ s.1).biUnion (starPairs t)

private theorem card_starPairs (t : ℕ) (s : Fin t) : (starPairs t s).card = s.1 := by
  dsimp [starPairs]
  rw [Finset.card_image_of_injOn]
  · have heq : (Finset.univ.filter fun a : Fin t ↦ a.1 < s.1) =
        (Finset.range s.1).attach.image fun i ↦ ⟨i.1, (Finset.mem_range.mp i.2).trans s.2⟩ := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach,
        Subtype.exists, Finset.mem_range]
      exact ⟨fun ha ↦ ⟨a.1, ha, rfl⟩, fun ⟨i, hi, heq⟩ ↦ by subst heq; exact hi⟩
    rw [heq, Finset.card_image_of_injOn]
    · simp
    · intro x _ y _ hxy; exact Subtype.ext (congrArg Fin.val hxy)
  · intro a₁ ha₁ a₂ ha₂ heq
    simp only [Finset.mem_coe, Finset.mem_filter] at ha₁ ha₂
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h, _⟩ | ⟨_, h2⟩
    · exact h
    · exfalso
      have : s.1 < s.1 := (congrArg Fin.val h2).trans_lt ha₂.2
      exact Nat.lt_irrefl _ this

private theorem pairwiseDisjoint_starPairs (t : ℕ) :
    (Set.univ : Set (Fin t)).PairwiseDisjoint (starPairs t) := by
  intro s₁ _ s₂ _ hne
  refine Finset.disjoint_left.mpr fun e he₁ he₂ ↦ ?_
  simp only [starPairs, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
  obtain ⟨a₁, ha₁, rfl⟩ := he₁
  obtain ⟨a₂, ha₂, heq⟩ := he₂
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨_, hs⟩ | ⟨h1, h2⟩
  · exact hne hs.symm
  · have : s₂.1 < s₂.1 := by
      calc s₂.1 = a₁.1 := congrArg Fin.val h2
        _ < s₁.1 := ha₁
        _ = a₂.1 := congrArg Fin.val h1.symm
        _ < s₂.1 := ha₂
    exact Nat.lt_irrefl _ this

private theorem card_upperPairs {t l : ℕ} (hlt : l ≤ t) :
    (upperPairs t l).card = t.choose 2 - l.choose 2 := by
  dsimp [upperPairs]
  rw [Finset.card_biUnion (fun s₁ _ s₂ _ hne ↦
    pairwiseDisjoint_starPairs t (Set.mem_univ s₁) (Set.mem_univ s₂) hne)]
  have hsum : (∑ s ∈ Finset.univ.filter (fun s : Fin t ↦ l ≤ s.1), (starPairs t s).card) =
      ∑ s ∈ Finset.Ico l t, s := by
    rw [Finset.sum_congr rfl fun s (_ : s ∈ Finset.univ.filter fun s : Fin t ↦ l ≤ s.1) ↦
      card_starPairs t s]
    refine Finset.sum_bij (fun s _ ↦ s.1)
      (fun s hs ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hs).2, s.2⟩)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun i hi ↦ by
        obtain ⟨hli, hit⟩ := Finset.mem_Ico.mp hi
        exact ⟨⟨i, hit⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hli⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hsum]
  have hsub : ∑ s ∈ Finset.Ico l t, s = ∑ s ∈ Finset.range t, s - ∑ s ∈ Finset.range l, s := by
    have := Finset.sum_Ico_eq_sub (fun s : ℕ ↦ (s : ℤ)) hlt
    have hl : ∑ s ∈ Finset.range l, s ≤ ∑ s ∈ Finset.range t, s :=
      Finset.sum_le_sum_of_subset (Finset.range_mono hlt)
    zify [hl]; exact this
  rw [hsub, Finset.sum_range_id, Finset.sum_range_id, Nat.choose_two_right, Nat.choose_two_right]

/-! ### 2. Section 8.1: Claim 8.1 and Proposition 6.6 -/

private theorem sum_backwardSeq_prod_eq_card_filter {n t T l eU : ℕ} {α γ : ℝ}
    (heU : eU ≤ T) :
    (∑ j ∈ backwardDegreeSeqs n t T l eU α γ,
        ∏ s : Fin t, if l ≤ s.1 then s.1.choose (j s) else 1) =
      (((upperPairs t l).powersetCard (T - eU)).filter fun U ↦
        (fun s : Fin t ↦ if l ≤ s.1 then (U ∩ starPairs t s).card else 0) ∈
          backwardDegreeSeqs n t T l eU α γ).card := by
  classical
  set seqOfSet : Finset (Sym2 (Fin t)) → Fin t → ℕ :=
    fun U s ↦ if l ≤ s.1 then (U ∩ starPairs t s).card else 0
  have hsum_U : ∀ U ⊆ upperPairs t l, ∑ s : Fin t, seqOfSet U s = U.card := by
    intro U hU
    have hsplit : U = (Finset.univ.filter fun s : Fin t ↦ l ≤ s.1).biUnion
        fun s ↦ U ∩ starPairs t s := by
      rw [← Finset.inter_biUnion]; exact (Finset.inter_eq_left.mpr hU).symm
    have hcard : U.card = ∑ s ∈ Finset.univ.filter (fun s : Fin t ↦ l ≤ s.1),
        (U ∩ starPairs t s).card := by
      conv_lhs => rw [hsplit]
      refine Finset.card_biUnion fun s₁ _ s₂ _ hne ↦ ?_
      exact Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right
        (pairwiseDisjoint_starPairs t (Set.mem_univ s₁) (Set.mem_univ s₂) hne)
    rw [hcard, ← Finset.sum_filter (p := fun s : Fin t ↦ l ≤ s.1)]
  have hmap : Set.MapsTo seqOfSet
      (((upperPairs t l).powersetCard (T - eU)).filter
        fun U ↦ seqOfSet U ∈ backwardDegreeSeqs n t T l eU α γ : Finset (Finset (Sym2 (Fin t))))
      (backwardDegreeSeqs n t T l eU α γ) := fun _ hU ↦ (Finset.mem_filter.mp hU).2
  rw [Finset.card_eq_sum_card_fiberwise hmap]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' := mem_backwardDegreeSeqs_iff.mp hj
  have hfilt_eq : (((upperPairs t l).powersetCard (T - eU)).filter
      fun U ↦ seqOfSet U ∈ backwardDegreeSeqs n t T l eU α γ).filter
        (fun U ↦ seqOfSet U = j) =
      ((upperPairs t l).powersetCard (T - eU)).filter fun U ↦ seqOfSet U = j := by
    ext U; simp only [Finset.mem_filter]
    exact ⟨fun ⟨⟨hU, _⟩, heq⟩ ↦ ⟨hU, heq⟩, fun ⟨hU, heq⟩ ↦ ⟨⟨hU, heq ▸ hj⟩, heq⟩⟩
  rw [hfilt_eq]
  let Fib : Finset (Fin t → Finset (Sym2 (Fin t))) :=
    Fintype.piFinset fun s : Fin t ↦
      if l ≤ s.1 then (starPairs t s).powersetCard (j s) else {∅}
  have hFib_card : Fib.card = ∏ s : Fin t, if l ≤ s.1 then s.1.choose (j s) else 1 := by
    dsimp [Fib]; rw [Fintype.card_piFinset]
    refine Finset.prod_congr rfl fun s _ ↦ ?_
    split_ifs with hls
    · rw [Finset.card_powersetCard, card_starPairs]
    · simp
  rw [← hFib_card]
  symm
  refine Finset.card_bij (fun U _ s ↦ if l ≤ s.1 then U ∩ starPairs t s else ∅) ?_ ?_ ?_
  · intro U hU
    obtain ⟨_, hseq⟩ := Finset.mem_filter.mp hU
    rw [Fintype.mem_piFinset]
    intro s
    split_ifs with hls
    · rw [Finset.mem_powersetCard]
      refine ⟨Finset.inter_subset_right, ?_⟩
      have := congrFun hseq s
      simpa [seqOfSet, hls] using this
    · simp
  · intro U₁ hU₁ U₂ hU₂ heq
    have hU₁sub : U₁ ⊆ upperPairs t l := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hU₁).1).1
    have hU₂sub : U₂ ⊆ upperPairs t l := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hU₂).1).1
    have h1 : U₁ = (Finset.univ.filter fun s : Fin t ↦ l ≤ s.1).biUnion
        fun s ↦ U₁ ∩ starPairs t s := by
      rw [← Finset.inter_biUnion]; exact (Finset.inter_eq_left.mpr hU₁sub).symm
    have h2 : U₂ = (Finset.univ.filter fun s : Fin t ↦ l ≤ s.1).biUnion
        fun s ↦ U₂ ∩ starPairs t s := by
      rw [← Finset.inter_biUnion]; exact (Finset.inter_eq_left.mpr hU₂sub).symm
    rw [h1, h2]
    refine Finset.biUnion_congr rfl fun s hs ↦ ?_
    have hls : l ≤ s.1 := (Finset.mem_filter.mp hs).2
    simpa [hls] using congrFun heq s
  · intro f hf
    rw [Fintype.mem_piFinset] at hf
    let U := (Finset.univ.filter fun s : Fin t ↦ l ≤ s.1).biUnion f
    have hU_sub : U ⊆ upperPairs t l := by
      refine Finset.biUnion_subset.mpr fun s hs ↦ ?_
      have hls : l ≤ s.1 := (Finset.mem_filter.mp hs).2
      have hfs := hf s
      simp only [hls, ↓reduceIte, Finset.mem_powersetCard] at hfs
      exact hfs.1.trans (Finset.subset_biUnion_of_mem _ hs)
    have hU_inter : ∀ s : Fin t, l ≤ s.1 → U ∩ starPairs t s = f s := by
      intro s hls
      ext e
      simp only [U, Finset.mem_inter, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
        true_and]
      constructor
      · rintro ⟨⟨s', hs', he'⟩, he⟩
        have hfs' := hf s'
        simp only [hs', ↓reduceIte, Finset.mem_powersetCard] at hfs'
        have hes' : e ∈ starPairs t s' := hfs'.1 he'
        have heq : s' = s := by
          by_contra hne
          exact Finset.disjoint_left.mp
            (pairwiseDisjoint_starPairs t (Set.mem_univ s') (Set.mem_univ s) hne) hes' he
        subst heq; exact he'
      · intro he
        have hfs := hf s
        simp only [hls, ↓reduceIte, Finset.mem_powersetCard] at hfs
        exact ⟨⟨s, hls, he⟩, hfs.1 he⟩
    have hseq_eq : seqOfSet U = j := by
      ext s
      dsimp [seqOfSet]
      split_ifs with hls
      · rw [hU_inter s hls]
        have hfs := hf s
        simp only [hls, ↓reduceIte, Finset.mem_powersetCard] at hfs
        exact hfs.2
      · exact (hj'.1 s (not_le.mp hls)).symm
    have hU_card : U.card = T - eU := by
      rw [← hsum_U U hU_sub, hseq_eq]
      have hsumj := hj'.2.2.2
      omega
    refine ⟨U, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hU_sub, hU_card⟩, hseq_eq⟩, ?_⟩
    funext s
    split_ifs with hls
    · exact hU_inter s hls
    · have hfs := hf s
      simp only [hls, ↓reduceIte, Finset.mem_singleton] at hfs
      exact hfs.symm

/-- Section 8.1, Claim 8.1 (`\label{thm: clm7.1}`): the weighted sum over $\gamma$-backward
degree sequences approximates $\binom{\binom{t}{2} - \binom{l}{2}}{T - e(U)}$ within relative
error $n^{-4 A \alpha^2}$, unconditionally for $l \in \{0, 2\}$ and $e(U) \le \binom{l}{2}$. -/
theorem claim8_1_backward_seq_sum {ε : ℝ} (hε : 0 < ε) :
    ∃ n₁ : ℕ, ∀ ⦃n t l eU : ℕ⦄ ⦃α γ : ℝ⦄,
      n₁ ≤ n →
      (1 / Real.log n) ^ ((1 / 2 : ℝ) - ε) ≤ α →
      α ≤ 1 / 2 →
      t = ⌊constC * α ^ (-2 : ℤ) * Real.log n⌋₊ →
      α / 10 ≤ γ →
      γ ≤ α →
      (l = 0 ∨ l = 2) →
      eU ≤ l.choose 2 →
      let T := quasicliqueEdges α t
      let M := t.choose 2 - l.choose 2
      let K := T - eU
      InPM
        ((∑ j ∈ backwardDegreeSeqs n t T l eU α γ,
            ∏ s : Fin t, if l ≤ s.1 then s.1.choose (j s) else 1 : ℕ) : ℝ)
        ((M.choose K : ℕ) : ℝ)
        ((n : ℝ) ^ (-4 * constA * α ^ 2) * ((M.choose K : ℕ) : ℝ)) := by
  obtain ⟨n₀, hn₀⟩ := quasiclique_param_bounds hε (by norm_num : (0 : ℝ) ≤ 100)
  have hc₁ : 0 < constC / 1200 - 4 * constA := by
    rw [constA_eq_div]; linarith [constC_pos]
  obtain ⟨n₂, hn₂⟩ := Filter.eventually_atTop.mp
    (eventually_two_mul_constC_log_sq_le_exp_rpow hc₁ hε)
  refine ⟨max n₀ n₂, fun n t l eU α γ hn hα₁ hα₂ ht hγ₁ hγ₂ hl heU ↦ ?_⟩
  obtain ⟨hn3, hlog_gt, hα_pos, _, ht_le, hα2_log, hclog100, ht100, _, _⟩ :=
    hn₀ (le_trans (le_max_left n₀ n₂) hn) hα₁ hα₂ ht
  have hlog_pos : 0 < Real.log n := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have ht_nat : 100 ≤ t := by exact_mod_cast ht100
  have hlt : l ≤ t := by rcases hl with rfl | rfl <;> omega
  have heU_le1 : eU ≤ 1 := by rcases hl with rfl | rfl <;> simp_all
  have hchoose_ge : 4000 ≤ t.choose 2 := by
    rw [Nat.choose_two_right]
    have hmul : 100 * 99 ≤ t * (t - 1) := Nat.mul_le_mul ht_nat (by omega)
    omega
  have hT_ge : 1 ≤ quasicliqueEdges α t := by
    rw [quasicliqueEdges_def]
    refine Nat.succ_le_of_lt (Nat.floor_pos.mpr ?_)
    have hch : (4000 : ℝ) ≤ (t.choose 2 : ℝ) := by exact_mod_cast hchoose_ge
    nlinarith
  have heU_le_T : eU ≤ quasicliqueEdges α t := le_trans heU_le1 hT_ge
  set T := quasicliqueEdges α t
  set M := t.choose 2 - l.choose 2
  set K := T - eU
  dsimp only
  by_cases hKM : M < K
  · have hch0 : M.choose K = 0 := Nat.choose_eq_zero_of_lt hKM
    have hemp : backwardDegreeSeqs n t T l eU α γ = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro j hj
      obtain ⟨hj0, hjle, _, hsum⟩ := mem_backwardDegreeSeqs_iff.mp hj
      have hsum_le : ∑ i : Fin t, j i ≤ M := by
        calc ∑ i : Fin t, j i
            ≤ ∑ i : Fin t, if l ≤ i.1 then i.1 else 0 := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              split_ifs with hi
              · exact hjle i hi
              · rw [hj0 i (not_le.mp hi)]
          _ = ∑ i ∈ Finset.univ.filter (fun i : Fin t ↦ l ≤ i.1), (starPairs t i).card := by
              rw [← Finset.sum_filter]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              simp [card_starPairs]
          _ = (upperPairs t l).card := by
              dsimp [upperPairs]
              rw [Finset.card_biUnion (fun s₁ _ s₂ _ hne ↦
                pairwiseDisjoint_starPairs t (Set.mem_univ s₁) (Set.mem_univ s₂) hne)]
          _ = M := card_upperPairs hlt
      omega
    rw [hemp, Finset.sum_empty, Nat.cast_zero, hch0, Nat.cast_zero, mul_zero, inPM_iff]
    norm_num
  · push Not at hKM
    let _ : MeasurableSpace (Finset (Sym2 (Fin t))) := ⊤
    let P_all := (upperPairs t l).powersetCard K
    let P : Measure (Finset (Sym2 (Fin t))) := uniformOn (P_all : Set (Finset (Sym2 (Fin t))))
    have hM_eq : (upperPairs t l).card = M := card_upperPairs hlt
    have hPall_card : P_all.card = M.choose K := by simp [P_all, hM_eq]
    have hPall_ne : P_all.Nonempty := Finset.card_pos.mp (hPall_card ▸ Nat.choose_pos hKM)
    let _ : IsProbabilityMeasure P := isProbabilityMeasure_uniformOn P_all.finite_toSet hPall_ne
    let seqOfSet : Finset (Sym2 (Fin t)) → Fin t → ℕ :=
      fun U s ↦ if l ≤ s.1 then (U ∩ starPairs t s).card else 0
    have hsum_card : (∑ j ∈ backwardDegreeSeqs n t T l eU α γ,
          ∏ s : Fin t, if l ≤ s.1 then s.1.choose (j s) else 1) =
        (P_all.filter fun U ↦ seqOfSet U ∈ backwardDegreeSeqs n t T l eU α γ).card :=
      sum_backwardSeq_prod_eq_card_filter heU_le_T
    have hU_good : ∀ U ∈ P_all, (∀ s : Fin t, l ≤ s.1 → constC * Real.log n ≤ (s.1 : ℝ) →
          InPM ((U ∩ starPairs t s).card : ℝ) ((1 / 2 + α) * (s.1 : ℝ)) (γ * (s.1 : ℝ))) →
        seqOfSet U ∈ backwardDegreeSeqs n t T l eU α γ := by
      intro U hU hmid
      rw [mem_backwardDegreeSeqs_iff]
      obtain ⟨hUsub, hUcard⟩ := Finset.mem_powersetCard.mp hU
      have hUsum : ∑ i : Fin t, seqOfSet U i = K := by
        have hsplit : U = (Finset.univ.filter fun s : Fin t ↦ l ≤ s.1).biUnion
            fun s ↦ U ∩ starPairs t s := by
          rw [← Finset.inter_biUnion]; exact (Finset.inter_eq_left.mpr hUsub).symm
        have hcard : U.card = ∑ s ∈ Finset.univ.filter (fun s : Fin t ↦ l ≤ s.1),
            (U ∩ starPairs t s).card := by
          conv_lhs => rw [hsplit]
          refine Finset.card_biUnion fun s₁ _ s₂ _ hne ↦ ?_
          exact Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right
            (pairwiseDisjoint_starPairs t (Set.mem_univ s₁) (Set.mem_univ s₂) hne)
        rw [← hUcard, hcard, ← Finset.sum_filter (p := fun s : Fin t ↦ l ≤ s.1)]
      refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi hlogi ↦ ?_, ?_⟩
      · simp [seqOfSet, not_le.mpr hi]
      · simp only [seqOfSet, hi, ↓reduceIte]
        exact (Finset.card_le_card Finset.inter_subset_right).trans_eq (card_starPairs t i)
      · simpa [seqOfSet, hi] using hmid i hi hlogi
      · omega
    let S_mid : Finset (Fin t) :=
      Finset.univ.filter fun s : Fin t ↦ l ≤ s.1 ∧ constC * Real.log n ≤ (s.1 : ℝ)
    let bad : Fin t → Set (Finset (Sym2 (Fin t))) := fun s ↦
      {U | ¬ InPM ((U ∩ starPairs t s).card : ℝ) ((1 / 2 + α) * (s.1 : ℝ)) (γ * (s.1 : ℝ))}
    have hP_bad : ∀ s ∈ S_mid,
        P.real (bad s) < 2 * Real.exp (-(constC * γ ^ 2 * Real.log n / 12)) := by
      intro s hs
      obtain ⟨_, hls, hs_log⟩ := Finset.mem_filter.mp hs
      have hs_pos : (0 : ℝ) < (s.1 : ℝ) := lt_of_lt_of_le (by positivity) hs_log
      have hstar_sub : starPairs t s ⊆ upperPairs t l :=
        Finset.subset_biUnion_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hls⟩)
      have hinter_eq : upperPairs t l ∩ starPairs t s = starPairs t s :=
        Finset.inter_eq_right.mpr hstar_sub
      have hlaw : HasLaw (fun U : Finset (Sym2 (Fin t)) ↦ (U ∩ starPairs t s).card)
          (TauCeti.Probability.hypergeometricMeasure M s.1 K) P := by
        refine ⟨Finset.aemeasurable_uniformOn_finset P_all _, ?_⟩
        rw [Finset.map_card_inter_uniformOn_powersetCard, hM_eq, hinter_eq, card_starPairs]
      have hs_le_M : s.1 ≤ M := by
        rw [← hM_eq, ← card_starPairs t s]; exact Finset.card_le_card hstar_sub
      set μ : ℝ := (s.1 : ℝ) * (K : ℝ) / (M : ℝ)
      have hK_le_M : (K : ℝ) ≤ (M : ℝ) := by exact_mod_cast hKM
      have hl1 : l.choose 2 ≤ 1 := by rcases hl with rfl | rfl <;> norm_num
      have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
      have hμ_le_s : μ ≤ (s.1 : ℝ) := by
        dsimp [μ]; rw [div_le_iff₀ hM_pos]
        exact mul_le_mul_of_nonneg_left hK_le_M hs_pos.le
      have hM_ge_t : (t : ℝ) ≤ (M : ℝ) := by
        have h1 : t ≤ t.choose 2 - 1 := by
          rw [Nat.choose_two_right]
          have hmul : t * 99 ≤ t * (t - 1) := Nat.mul_le_mul_left t (by omega)
          omega
        exact_mod_cast le_trans h1 (Nat.sub_le_sub_left hl1 _)
      have hK_ge : (1 / 2 + α) * (t.choose 2 : ℝ) - 2 ≤ (K : ℝ) := by
        have hfl : (1 / 2 + α) * (t.choose 2 : ℝ) - 1 < (T : ℝ) := by
          dsimp [T]; rw [quasicliqueEdges_def]; exact Nat.sub_one_lt_floor _
        have heU1 : (eU : ℝ) ≤ 1 := by exact_mod_cast heU_le1
        have hKcast : (K : ℝ) = (T : ℝ) - (eU : ℝ) := Nat.cast_sub heU_le_T
        linarith
      have hK_le : (K : ℝ) ≤ (1 / 2 + α) * (t.choose 2 : ℝ) := by
        have hfl : (T : ℝ) ≤ (1 / 2 + α) * (t.choose 2 : ℝ) := by
          dsimp [T]; rw [quasicliqueEdges_def]; exact Nat.floor_le (by positivity)
        have hKcast : (K : ℝ) = (T : ℝ) - (eU : ℝ) := Nat.cast_sub heU_le_T
        linarith [show (0 : ℝ) ≤ (eU : ℝ) by positivity]
      have h2_div_M : 2 / (M : ℝ) ≤ γ / 2 := by
        have ht_pos : (0 : ℝ) < (t : ℝ) := by linarith
        have h1 : 2 / (M : ℝ) ≤ 2 / (t : ℝ) :=
          div_le_div_of_nonneg_left (by norm_num) ht_pos hM_ge_t
        have h2 : 4 ≤ (t : ℝ) * γ := by
          have hfl : constC * α ^ (-2 : ℤ) * Real.log n - 1 < (t : ℝ) := by
            rw [ht]; exact Nat.sub_one_lt_floor _
          have hid : α * (constC * α ^ (-2 : ℤ) * Real.log n) =
              α⁻¹ * (constC * Real.log n) := by
            rw [zpow_neg, zpow_two, ← sq]; field_simp [hα_pos.ne']
          have hαinv : 2 ≤ α⁻¹ := (le_inv_comm₀ hα_pos (by norm_num)).mp (by norm_num; exact hα₂)
          have hmul : 2 * (constC * Real.log n) ≤ α * (constC * α ^ (-2 : ℤ) * Real.log n) := by
            rw [hid]; exact mul_le_mul_of_nonneg_right hαinv (by positivity)
          have hα_mul : α * (constC * α ^ (-2 : ℤ) * Real.log n - 1) < α * (t : ℝ) :=
            mul_lt_mul_of_pos_left hfl hα_pos
          have hα_t : 100 ≤ α * (t : ℝ) := by linarith
          have htγ : (t : ℝ) * (α / 10) ≤ (t : ℝ) * γ :=
            mul_le_mul_of_nonneg_left hγ₁ ht_pos.le
          linarith
        have hγ_pos : 0 < γ := by linarith
        have h2' : 2 / (t : ℝ) ≤ γ / 2 := by
          rw [div_le_div_iff₀ ht_pos (by norm_num)]; linarith
        exact h1.trans h2'
      have hμ_inPM : InPM μ ((1 / 2 + α) * (s.1 : ℝ)) (γ / 2 * (s.1 : ℝ)) := by
        rw [inPM_iff]
        have hch_le : l.choose 2 ≤ t.choose 2 := Nat.choose_le_choose 2 hlt
        have hM_le_ch : (M : ℝ) ≤ (t.choose 2 : ℝ) :=
          by exact_mod_cast Nat.sub_le (t.choose 2) (l.choose 2)
        have hch_le_M1 : (t.choose 2 : ℝ) ≤ (M : ℝ) + 1 := by
          have hl1r : (l.choose 2 : ℝ) ≤ 1 := by exact_mod_cast hl1
          have hMsub : (M : ℝ) = (t.choose 2 : ℝ) - (l.choose 2 : ℝ) := Nat.cast_sub hch_le
          linarith
        constructor
        · have hlow : (1 / 2 + α) * (s.1 : ℝ) - 2 * (s.1 : ℝ) / (M : ℝ) ≤ μ := by
            dsimp [μ]
            have h1 : ((1 / 2 + α) * (t.choose 2 : ℝ) - 2) * (s.1 : ℝ) / (M : ℝ) ≤
                (s.1 : ℝ) * (K : ℝ) / (M : ℝ) := by
              rw [mul_comm _ (s.1 : ℝ)]; gcongr
            have h2 : (1 / 2 + α) * (s.1 : ℝ) - 2 * (s.1 : ℝ) / (M : ℝ) ≤
                ((1 / 2 + α) * (t.choose 2 : ℝ) - 2) * (s.1 : ℝ) / (M : ℝ) := by
              rw [sub_mul, sub_div]
              have hsub : (1 / 2 + α) * (s.1 : ℝ) ≤
                  (1 / 2 + α) * (t.choose 2 : ℝ) * (s.1 : ℝ) / (M : ℝ) := by
                rw [le_div_iff₀ hM_pos]
                have hmul1 : (1 / 2 + α) * (M : ℝ) ≤ (1 / 2 + α) * (t.choose 2 : ℝ) :=
                  mul_le_mul_of_nonneg_left hM_le_ch (by linarith)
                have hmul2 := mul_le_mul_of_nonneg_right hmul1 hs_pos.le
                linarith
              linarith
            exact le_trans h2 h1
          have h2s : 2 * (s.1 : ℝ) / (M : ℝ) ≤ γ / 2 * (s.1 : ℝ) := by
            rw [mul_div_right_comm]; exact mul_le_mul_of_nonneg_right h2_div_M hs_pos.le
          linarith
        · have hhi : μ ≤ (1 / 2 + α) * (s.1 : ℝ) + (s.1 : ℝ) / (M : ℝ) := by
            dsimp [μ]; rw [div_le_iff₀ hM_pos]
            have h1 : (s.1 : ℝ) * (K : ℝ) ≤ (s.1 : ℝ) * ((1 / 2 + α) * (t.choose 2 : ℝ)) :=
              mul_le_mul_of_nonneg_left hK_le hs_pos.le
            have h2 : (s.1 : ℝ) * ((1 / 2 + α) * (t.choose 2 : ℝ)) ≤
                ((1 / 2 + α) * (s.1 : ℝ) + (s.1 : ℝ) / (M : ℝ)) * (M : ℝ) := by
              conv_rhs => rw [add_mul, div_mul_cancel₀ _ hM_pos.ne']
              have hstep1 : (1 / 2 + α) * (t.choose 2 : ℝ) ≤ (1 / 2 + α) * ((M : ℝ) + 1) :=
                mul_le_mul_of_nonneg_left hch_le_M1 (by linarith)
              have hstep2 : (1 / 2 + α) * ((M : ℝ) + 1) ≤ (1 / 2 + α) * (M : ℝ) + 1 := by
                linarith
              have hmul := mul_le_mul_of_nonneg_left (hstep1.trans hstep2) hs_pos.le
              linarith
            exact h1.trans h2
          have h1s : (s.1 : ℝ) / (M : ℝ) ≤ γ / 2 * (s.1 : ℝ) := by
            calc (s.1 : ℝ) / (M : ℝ) = (1 / (M : ℝ)) * (s.1 : ℝ) := by ring
              _ ≤ (2 / (M : ℝ)) * (s.1 : ℝ) := by gcongr; norm_num
              _ ≤ (γ / 2) * (s.1 : ℝ) := mul_le_mul_of_nonneg_right h2_div_M hs_pos.le
          linarith
      have hγ_pos : 0 < γ := lt_of_lt_of_le (by positivity) hγ₁
      have hμ_pos : 0 < μ := by
        have hlo := (inPM_iff.mp hμ_inPM).1
        have h12 : (1 / 2 : ℝ) ≤ 1 / 2 + α - γ / 2 := by linarith
        have hmul := mul_le_mul_of_nonneg_right h12 hs_pos.le
        linarith
      set δ : ℝ := (γ * (s.1 : ℝ) / 2) / μ
      have hδ0 : 0 < δ := by positivity
      have hδ1 : δ < 1 := by
        dsimp [δ]; rw [div_lt_one hμ_pos]
        have hlo := (inPM_iff.mp hμ_inPM).1
        have hlt1 : γ / 2 < 1 / 2 + α - γ / 2 := by linarith
        have hmul := mul_lt_mul_of_pos_right hlt1 hs_pos
        linarith
      have hsub_ev : bad s ⊆
          {U | δ * ((s.1 : ℝ) * (K : ℝ) / (M : ℝ)) ≤
            |((U ∩ starPairs t s).card : ℝ) - (s.1 : ℝ) * (K : ℝ) / (M : ℝ)|} := by
        intro U hU
        simp only [bad, Set.mem_ofPred_eq, inPM_iff_abs_sub_le, not_le] at hU ⊢
        have hμabs : |μ - (1 / 2 + α) * (s.1 : ℝ)| ≤ γ / 2 * (s.1 : ℝ) :=
          inPM_iff_abs_sub_le.mp hμ_inPM
        have htri := abs_sub_le ((U ∩ starPairs t s).card : ℝ) μ ((1 / 2 + α) * (s.1 : ℝ))
        have hδμ : δ * ((s.1 : ℝ) * (K : ℝ) / (M : ℝ)) = γ * (s.1 : ℝ) / 2 := by
          change δ * μ = γ * (s.1 : ℝ) / 2
          dsimp [δ]
          exact div_mul_cancel₀ _ hμ_pos.ne'
        rw [hδμ]
        change γ * (s.1 : ℝ) < _ at hU
        change γ * (s.1 : ℝ) / 2 ≤ |((U ∩ starPairs t s).card : ℝ) - μ|
        linarith
      have hch := hypergeometric_chernoff_two_sided hlaw hs_le_M hKM hδ0 hδ1
      have hmono := (measureReal_mono (μ := P) hsub_ev (measure_ne_top P _)).trans_lt hch
      refine hmono.trans_le
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ?_)) (by norm_num))
      have hsq_eq : δ ^ 2 * ((s.1 : ℝ) * (K : ℝ) / (M : ℝ)) / 3 =
          γ ^ 2 * (s.1 : ℝ) ^ 2 / (12 * μ) := by
        dsimp [δ, μ]; field_simp [hμ_pos.ne']; ring
      rw [hsq_eq]
      have h12μ : 12 * μ ≤ 12 * (s.1 : ℝ) := by linarith
      calc constC * γ ^ 2 * Real.log n / 12
          = γ ^ 2 * (constC * Real.log n) / 12 := by ring
        _ ≤ γ ^ 2 * (s.1 : ℝ) / 12 := by gcongr
        _ = γ ^ 2 * (s.1 : ℝ) ^ 2 / (12 * (s.1 : ℝ)) := by field_simp [hs_pos.ne']
        _ ≤ γ ^ 2 * (s.1 : ℝ) ^ 2 / (12 * μ) :=
            div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg _) (sq_nonneg _))
              (mul_pos (by norm_num) hμ_pos) h12μ
    have hbad_union : P.real {U | seqOfSet U ∉ backwardDegreeSeqs n t T l eU α γ} ≤
        (n : ℝ) ^ (-4 * constA * α ^ 2) := by
      have hsub : {U : Finset (Sym2 (Fin t)) |
          seqOfSet U ∉ backwardDegreeSeqs n t T l eU α γ} ∩ (P_all : Set _) ⊆
          ⋃ s ∈ S_mid, bad s := by
        rintro U ⟨hU_not, hU_mem⟩
        by_contra hnot
        simp only [Set.mem_iUnion, exists_prop, not_exists, not_and] at hnot
        apply hU_not
        refine hU_good U (Finset.mem_coe.mp hU_mem) fun s hls hlog ↦ ?_
        by_contra hbad
        exact hnot s (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hls, hlog⟩) hbad
      have hP_inter : P.real {U | seqOfSet U ∉ backwardDegreeSeqs n t T l eU α γ} =
          P.real ({U | seqOfSet U ∉ backwardDegreeSeqs n t T l eU α γ} ∩ (P_all : Set _)) := by
        rw [measureReal_def, measureReal_def, Set.inter_comm]
        congr 1; exact (uniformOn_inter_self P_all.finite_toSet).symm
      rw [hP_inter]
      have h1 := (measureReal_mono (μ := P) hsub (measure_ne_top P _)).trans
        (measureReal_biUnion_finset_le S_mid bad)
      have h2 : ∑ s ∈ S_mid, P.real (bad s) ≤
          (S_mid.card : ℝ) * (2 * Real.exp (-(constC * γ ^ 2 * Real.log n / 12))) := by
        calc ∑ s ∈ S_mid, P.real (bad s)
            ≤ ∑ _s ∈ S_mid, 2 * Real.exp (-(constC * γ ^ 2 * Real.log n / 12)) :=
              Finset.sum_le_sum fun s hs ↦ (hP_bad s hs).le
          _ = (S_mid.card : ℝ) * (2 * Real.exp (-(constC * γ ^ 2 * Real.log n / 12))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
      have hS_le : (S_mid.card : ℝ) ≤ (t : ℝ) := by
        exact_mod_cast (Finset.card_filter_le _ _).trans (Fintype.card_fin t).le
      have h3 : (S_mid.card : ℝ) * (2 * Real.exp (-(constC * γ ^ 2 * Real.log n / 12))) ≤
          2 * constC * (Real.log n) ^ 2 *
            Real.exp (-(constC / 1200) * α ^ 2 * Real.log n) := by
        have hexp_le : Real.exp (-(constC * γ ^ 2 * Real.log n / 12)) ≤
            Real.exp (-(constC / 1200) * α ^ 2 * Real.log n) := by
          apply Real.exp_le_exp.mpr
          have hγsq : α ^ 2 / 100 ≤ γ ^ 2 := by
            have hsq : (α / 10) ^ 2 ≤ γ ^ 2 := sq_le_sq' (by linarith) hγ₁
            linarith
          have hmul := mul_le_mul_of_nonneg_right hγsq
            (mul_nonneg constC_pos.le hlog_pos.le)
          linarith
        calc (S_mid.card : ℝ) * (2 * Real.exp (-(constC * γ ^ 2 * Real.log n / 12)))
            ≤ (t : ℝ) * (2 * Real.exp (-(constC / 1200) * α ^ 2 * Real.log n)) :=
              mul_le_mul hS_le (by linarith) (by positivity) (by positivity)
          _ ≤ (constC * (Real.log n) ^ 2) *
                (2 * Real.exp (-(constC / 1200) * α ^ 2 * Real.log n)) := by gcongr
          _ = 2 * constC * (Real.log n) ^ 2 *
                Real.exp (-(constC / 1200) * α ^ 2 * Real.log n) := by ring
      have h4 : 2 * constC * (Real.log n) ^ 2 ≤
          Real.exp ((constC / 1200 - 4 * constA) * α ^ 2 * Real.log n) := by
        have hbase := hn₂ n (le_trans (le_max_right n₀ n₂) hn)
        have hexp : (constC / 1200 - 4 * constA) * (Real.log n) ^ (2 * ε) ≤
            (constC / 1200 - 4 * constA) * α ^ 2 * Real.log n := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hα2_log hc₁.le
        exact hbase.trans (Real.exp_le_exp.mpr hexp)
      have h5 : 2 * constC * (Real.log n) ^ 2 *
            Real.exp (-(constC / 1200) * α ^ 2 * Real.log n) ≤
          Real.exp (-4 * constA * α ^ 2 * Real.log n) := by
        calc 2 * constC * (Real.log n) ^ 2 *
              Real.exp (-(constC / 1200) * α ^ 2 * Real.log n)
            ≤ Real.exp ((constC / 1200 - 4 * constA) * α ^ 2 * Real.log n) *
                Real.exp (-(constC / 1200) * α ^ 2 * Real.log n) :=
              mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
          _ = Real.exp (-4 * constA * α ^ 2 * Real.log n) := by
              rw [← Real.exp_add]; congr 1; ring
      have h6 : Real.exp (-4 * constA * α ^ 2 * Real.log n) = (n : ℝ) ^ (-4 * constA * α ^ 2) := by
        rw [Real.rpow_def_of_pos hn_pos, mul_comm (Real.log n)]
      linarith
    have hP_good : P.real {U | seqOfSet U ∈ backwardDegreeSeqs n t T l eU α γ} =
        ((P_all.filter fun U ↦ seqOfSet U ∈ backwardDegreeSeqs n t T l eU α γ).card : ℝ) /
          (M.choose K : ℝ) := by
      have h := Finset.measureReal_map_uniformOn_finset_apply P_all id
        (t := {U | seqOfSet U ∈ backwardDegreeSeqs n t T l eU α γ}) trivial
      rw [Measure.map_id, hPall_card] at h
      simpa only [id_eq, Set.mem_ofPred_eq] using h
    have hcomp : 1 - P.real {U | seqOfSet U ∉ backwardDegreeSeqs n t T l eU α γ} =
        P.real {U | seqOfSet U ∈ backwardDegreeSeqs n t T l eU α γ} := by
      have hc : {U | seqOfSet U ∉ backwardDegreeSeqs n t T l eU α γ} =
          ({U | seqOfSet U ∈ backwardDegreeSeqs n t T l eU α γ})ᶜ := by ext U; simp
      have hm : MeasurableSet
          {U : Finset (Sym2 (Fin t)) | seqOfSet U ∈ backwardDegreeSeqs n t T l eU α γ} := trivial
      rw [hc, measureReal_compl hm, probReal_univ]; ring
    have hprob_ge : 1 - (n : ℝ) ^ (-4 * constA * α ^ 2) ≤
        ((P_all.filter fun U ↦ seqOfSet U ∈ backwardDegreeSeqs n t T l eU α γ).card : ℝ) /
          (M.choose K : ℝ) := by linarith
    have hprob_le :
        ((P_all.filter fun U ↦ seqOfSet U ∈ backwardDegreeSeqs n t T l eU α γ).card : ℝ) /
          (M.choose K : ℝ) ≤ 1 := by
      rw [← hP_good]; exact measureReal_le_one
    have hMK_pos : (0 : ℝ) < (M.choose K : ℝ) := by exact_mod_cast Nat.choose_pos hKM
    rw [hsum_card, inPM_iff]
    constructor
    · have := mul_le_mul_of_nonneg_right hprob_ge hMK_pos.le
      rw [div_mul_cancel₀ _ hMK_pos.ne', sub_mul, one_mul] at this
      linarith
    · have := mul_le_mul_of_nonneg_right hprob_le hMK_pos.le
      rw [div_mul_cancel₀ _ hMK_pos.ne', one_mul] at this
      have herr_nn : 0 ≤ (n : ℝ) ^ (-4 * constA * α ^ 2) * (M.choose K : ℝ) := by positivity
      linarith

private noncomputable def prefixTuples {V : Type*} [Fintype V] (G : SimpleGraph V) {l t : ℕ}
    (u : Fin l → V) (j : Fin t → ℕ) (m : ℕ) (hm : m ≤ t) : Finset (Fin m → V) := by
  classical
  exact Finset.univ.filter fun x ↦
    (∀ i : Fin l, ∀ h : i.1 < m, x ⟨i.1, h⟩ = u i) ∧
      ∀ s : Fin m, l ≤ s.1 → x s ∈ extNeighbors G (tuplePrefix x s.1) (j ⟨s.1, s.2.trans_le hm⟩)

private theorem mem_prefixTuples_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {l t m : ℕ}
    {hm : m ≤ t} {u : Fin l → V} {j : Fin t → ℕ} {x : Fin m → V} :
    x ∈ prefixTuples G u j m hm ↔
      (∀ i : Fin l, ∀ h : i.1 < m, x ⟨i.1, h⟩ = u i) ∧
        ∀ s : Fin m, l ≤ s.1 →
          x s ∈ extNeighbors G (tuplePrefix x s.1) (j ⟨s.1, s.2.trans_le hm⟩) := by
  dsimp [prefixTuples]
  simp

private theorem injective_of_mem_prefixTuples {V : Type*} [Fintype V] {G : SimpleGraph V}
    {l t m : ℕ} {hm : m ≤ t} {u : Fin l → V} (hu : Function.Injective u) {j : Fin t → ℕ}
    {x : Fin m → V} (hx : x ∈ prefixTuples G u j m hm) : Function.Injective x := by
  rw [mem_prefixTuples_iff] at hx
  have haux : ∀ a b : Fin m, a.1 ≤ b.1 → x a = x b → a = b := by
    intro a b hle hab
    rcases hle.eq_or_lt with heq | hlt
    · exact Fin.ext heq
    · by_cases hb : b.1 < l
      · have ha : a.1 < l := lt_trans hlt hb
        have heq' : u ⟨a.1, ha⟩ = u ⟨b.1, hb⟩ := by
          rw [← hx.1 ⟨a.1, ha⟩ a.2, ← hx.1 ⟨b.1, hb⟩ b.2, hab]
        exact Fin.ext (congrArg (fun z : Fin l ↦ z.1) (hu heq'))
      · have hbl : l ≤ b.1 := not_lt.mp hb
        have hmem : x b ∈ extNeighbors G (tuplePrefix x b.1) (j ⟨b.1, b.2.trans_le hm⟩) :=
          hx.2 b hbl
        have hnot := (mem_extNeighbors_iff.mp hmem).1
        exfalso; apply hnot; rw [← hab]
        exact mem_tuplePrefix_iff.mpr ⟨a, hlt, rfl⟩
  intro a b hab
  rcases le_total a.1 b.1 with hle | hle
  · exact haux a b hle hab
  · exact (haux b a hle hab.symm).symm

private theorem card_prefixTuples_inPM {V : Type*} [Fintype V] (G : SimpleGraph V) {α : ℝ}
    {l t : ℕ} (u : Fin l → V) (hu : Function.Injective u) (j : Fin t → ℕ)
    (hP : SatisfiesExtensionP G α t) (hlt : l ≤ t) (htn : t ≤ Fintype.card V)
    (hExt : ∀ s : Fin t, l ≤ s.1 → InExtensionRange (Fintype.card V) t α s.1 (j s)) :
    ∀ (m : ℕ) (hm : m ≤ t), l ≤ m →
      let δ := (Fintype.card V : ℝ) ^ (-(1 / 5 : ℝ))
      let P := ∏ s ∈ Finset.univ.filter (fun s : Fin t ↦ l ≤ s.1 ∧ s.1 < m),
        muExt (Fintype.card V) s.1 (j s)
      (1 - δ) ^ (m - l) * P ≤ ((prefixTuples G u j m hm).card : ℝ) ∧
        ((prefixTuples G u j m hm).card : ℝ) ≤ (1 + δ) ^ (m - l) * P := by
  intro m
  induction m with
  | zero =>
    intro hm hlm
    have hl0 : l = 0 := by omega
    subst hl0
    have hcard : (prefixTuples G u j 0 hm).card = 1 := by
      rw [Finset.card_eq_one]
      refine ⟨Fin.elim0, ?_⟩
      ext x
      simp only [mem_prefixTuples_iff, Finset.mem_singleton]
      constructor
      · intro _; ext i; exact i.elim0
      · rintro rfl; exact ⟨fun i _ ↦ i.elim0, fun s _ ↦ s.elim0⟩
    have hfilt : (Finset.univ.filter fun s : Fin t ↦ 0 ≤ s.1 ∧ s.1 < 0) = ∅ := by
      ext s; simp
    rw [hcard, hfilt]
    simp
  | succ m ih =>
    intro hm hlm
    rcases hlm.eq_or_lt with h_eq | hlt_m
    · subst h_eq
      have hcard : (prefixTuples G u j (m + 1) hm).card = 1 := by
        rw [Finset.card_eq_one]
        refine ⟨u, ?_⟩
        ext x
        simp only [mem_prefixTuples_iff, Finset.mem_singleton]
        constructor
        · intro hx
          ext i
          exact hx.1 i i.2
        · rintro rfl
          refine ⟨fun i _ ↦ rfl, fun s hs ↦ (not_le.mpr s.2 hs).elim⟩
      have hfilt : (Finset.univ.filter fun s : Fin t ↦ m + 1 ≤ s.1 ∧ s.1 < m + 1) = ∅ := by
        ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_and]; omega
      rw [hcard, hfilt]
      simp
    · have hm_le : m ≤ t := Nat.le_of_succ_le hm
      have hlm' : l ≤ m := Nat.lt_succ_iff.mp hlt_m
      obtain ⟨ih_lo, ih_hi⟩ := ih hm_le hlm'
      let s₀ : Fin t := ⟨m, hm⟩
      have hcard_step : (prefixTuples G u j (m + 1) hm).card =
          ∑ x' ∈ prefixTuples G u j m hm_le,
            (extNeighbors G (tupleFinset x') (j s₀)).card := by
        classical
        rw [← Finset.card_sigma]
        refine Finset.card_bij
          (fun x _ ↦ ⟨fun i : Fin m ↦ x ⟨i.1, Nat.lt_succ_of_lt i.2⟩, x ⟨m, Nat.lt_succ_self m⟩⟩)
          ?_ ?_ ?_
        · intro x hx
          rw [mem_prefixTuples_iff] at hx
          rw [Finset.mem_sigma, mem_prefixTuples_iff]
          refine ⟨⟨fun i hi ↦ hx.1 i (Nat.lt_succ_of_lt hi), fun s hs ↦ ?_⟩, ?_⟩
          · have hpref : tuplePrefix (fun i : Fin m ↦ x ⟨i.1, Nat.lt_succ_of_lt i.2⟩) s.1 =
                tuplePrefix x s.1 := by
              ext v; simp only [mem_tuplePrefix_iff]
              exact ⟨fun ⟨k, hk, heq⟩ ↦ ⟨⟨k.1, Nat.lt_succ_of_lt k.2⟩, hk, heq⟩,
                fun ⟨k, hk, heq⟩ ↦ ⟨⟨k.1, lt_trans hk s.2⟩, hk, heq⟩⟩
            rw [hpref]; exact hx.2 ⟨s.1, Nat.lt_succ_of_lt s.2⟩ hs
          · have hpref : tupleFinset (fun i : Fin m ↦ x ⟨i.1, Nat.lt_succ_of_lt i.2⟩) =
                tuplePrefix x m := by
              ext v; simp only [mem_tupleFinset_iff, mem_tuplePrefix_iff]
              exact ⟨fun ⟨k, heq⟩ ↦ ⟨⟨k.1, Nat.lt_succ_of_lt k.2⟩, k.2, heq⟩,
                fun ⟨k, hk, heq⟩ ↦ ⟨⟨k.1, hk⟩, heq⟩⟩
            rw [hpref]; exact hx.2 ⟨m, Nat.lt_succ_self m⟩ hlm'
        · intro x₁ _ x₂ _ heq
          have hf := congrArg Sigma.fst heq
          have hs := congrArg Sigma.snd heq
          ext i
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp i.2) with hi | hi
          · exact congrFun hf ⟨i.1, hi⟩
          · have hi' : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hi
            rw [hi']; exact hs
        · rintro ⟨x', v⟩ hpair
          rw [Finset.mem_sigma, mem_prefixTuples_iff] at hpair
          obtain ⟨⟨hx'1, hx'2⟩, hv⟩ := hpair
          let x : Fin (m + 1) → V := Fin.snoc x' v
          have hx_pref_eq : ∀ s ≤ m, tuplePrefix x s = tuplePrefix x' s := by
            intro s hsm
            ext w; simp only [mem_tuplePrefix_iff]
            constructor
            · rintro ⟨k, hks, rfl⟩
              have hkm : k.1 < m := lt_of_lt_of_le hks hsm
              refine ⟨k.castLT hkm, hks, ?_⟩
              simp [x, Fin.snoc, hkm]
            · rintro ⟨k, hks, rfl⟩
              refine ⟨⟨k.1, Nat.lt_succ_of_lt k.2⟩, hks, ?_⟩
              simp [x, Fin.snoc, k.2]
          have hx_pref_m : tuplePrefix x m = tupleFinset x' := by
            ext w; simp only [mem_tuplePrefix_iff, mem_tupleFinset_iff]
            constructor
            · rintro ⟨k, hkm, rfl⟩
              exact ⟨k.castLT hkm, by simp [x, Fin.snoc, hkm]⟩
            · rintro ⟨k, rfl⟩
              exact ⟨⟨k.1, Nat.lt_succ_of_lt k.2⟩, k.2, by simp [x, Fin.snoc, k.2]⟩
          refine ⟨x, mem_prefixTuples_iff.mpr ⟨fun i hi ↦ ?_, fun s hs ↦ ?_⟩, ?_⟩
          · have him : i.1 < m := by have := i.2; omega
            simpa [x, Fin.snoc, him] using hx'1 i him
          · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp s.2) with hsm | hsm
            · rw [hx_pref_eq s.1 hsm.le]
              simpa [x, Fin.snoc, hsm] using hx'2 (s.castLT hsm) hs
            · have hs_eq : s = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hsm
              subst hs_eq
              rw [hx_pref_m]
              simpa [x, Fin.snoc] using hv
          · ext
            · simp [x, Fin.snoc]
            · simp [x, Fin.snoc]
      set δ := (Fintype.card V : ℝ) ^ (-(1 / 5 : ℝ))
      set μ := muExt (Fintype.card V) m (j s₀)
      have hμ_nn : 0 ≤ μ := by dsimp [μ]; rw [muExt_def]; split_ifs <;> positivity
      have hstep_PM : ∀ x' ∈ prefixTuples G u j m hm_le,
          InPM ((extNeighbors G (tupleFinset x') (j s₀)).card : ℝ) μ (δ * μ) := by
        intro x' hx'
        have hcard_x' : (tupleFinset x').card = m :=
          card_tupleFinset_of_injective (injective_of_mem_prefixTuples hu hx')
        exact ((satisfiesExtensionP_iff.mp hP) m (j s₀) (hExt s₀ hlm')
          (tupleFinset x') hcard_x').1
      have hsum_lo : ((prefixTuples G u j m hm_le).card : ℝ) * ((1 - δ) * μ) ≤
          ((prefixTuples G u j (m + 1) hm).card : ℝ) := by
        rw [hcard_step, Nat.cast_sum]
        calc ((prefixTuples G u j m hm_le).card : ℝ) * ((1 - δ) * μ)
            = ∑ _x' ∈ prefixTuples G u j m hm_le, (μ - δ * μ) := by
              rw [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ ∑ x' ∈ prefixTuples G u j m hm_le,
                ((extNeighbors G (tupleFinset x') (j s₀)).card : ℝ) :=
              Finset.sum_le_sum fun x' hx' ↦ (inPM_iff.mp (hstep_PM x' hx')).1
      have hsum_hi : ((prefixTuples G u j (m + 1) hm).card : ℝ) ≤
          ((prefixTuples G u j m hm_le).card : ℝ) * ((1 + δ) * μ) := by
        rw [hcard_step, Nat.cast_sum]
        calc ∑ x' ∈ prefixTuples G u j m hm_le,
                ((extNeighbors G (tupleFinset x') (j s₀)).card : ℝ)
            ≤ ∑ _x' ∈ prefixTuples G u j m hm_le, (μ + δ * μ) :=
              Finset.sum_le_sum fun x' hx' ↦ (inPM_iff.mp (hstep_PM x' hx')).2
          _ = ((prefixTuples G u j m hm_le).card : ℝ) * ((1 + δ) * μ) := by
              rw [Finset.sum_const, nsmul_eq_mul]; ring
      have hP_eq :
          ∏ s ∈ Finset.univ.filter (fun s : Fin t ↦ l ≤ s.1 ∧ s.1 < m + 1),
              muExt (Fintype.card V) s.1 (j s) =
            (∏ s ∈ Finset.univ.filter (fun s : Fin t ↦ l ≤ s.1 ∧ s.1 < m),
              muExt (Fintype.card V) s.1 (j s)) * μ := by
        have hfilt : (Finset.univ.filter fun s : Fin t ↦ l ≤ s.1 ∧ s.1 < m + 1) =
            insert s₀ (Finset.univ.filter fun s : Fin t ↦ l ≤ s.1 ∧ s.1 < m) := by
          ext s
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff,
            s₀]
          omega
        have hs₀_not : s₀ ∉ Finset.univ.filter (fun s : Fin t ↦ l ≤ s.1 ∧ s.1 < m) := by
          simp [s₀]
        rw [hfilt, Finset.prod_insert hs₀_not, mul_comm]
      have h1md_nn : 0 ≤ 1 - δ := by
        have hδ_le : δ ≤ 1 := by
          dsimp [δ]
          have hcard1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by
            exact_mod_cast (by omega : 1 ≤ Fintype.card V)
          exact Real.rpow_le_one_of_one_le_of_nonpos hcard1 (by norm_num)
        linarith
      have h1pd_nn : 0 ≤ 1 + δ := by dsimp [δ]; positivity
      have hpow_sub : m + 1 - l = (m - l) + 1 := by omega
      rw [hP_eq, hpow_sub]
      constructor
      · calc (1 - δ) ^ ((m - l) + 1) *
              ((∏ s ∈ Finset.univ.filter (fun s : Fin t ↦ l ≤ s.1 ∧ s.1 < m),
                muExt (Fintype.card V) s.1 (j s)) * μ)
            = ((1 - δ) ^ (m - l) *
                ∏ s ∈ Finset.univ.filter (fun s : Fin t ↦ l ≤ s.1 ∧ s.1 < m),
                  muExt (Fintype.card V) s.1 (j s)) * ((1 - δ) * μ) := by
              rw [pow_succ]; ring
          _ ≤ ((prefixTuples G u j m hm_le).card : ℝ) * ((1 - δ) * μ) :=
              mul_le_mul_of_nonneg_right ih_lo (mul_nonneg h1md_nn hμ_nn)
          _ ≤ ((prefixTuples G u j (m + 1) hm).card : ℝ) := hsum_lo
      · calc ((prefixTuples G u j (m + 1) hm).card : ℝ)
            ≤ ((prefixTuples G u j m hm_le).card : ℝ) * ((1 + δ) * μ) := hsum_hi
          _ ≤ ((1 + δ) ^ (m - l) *
                ∏ s ∈ Finset.univ.filter (fun s : Fin t ↦ l ≤ s.1 ∧ s.1 < m),
                  muExt (Fintype.card V) s.1 (j s)) * ((1 + δ) * μ) :=
              mul_le_mul_of_nonneg_right ih_hi (mul_nonneg h1pd_nn hμ_nn)
          _ = (1 + δ) ^ ((m - l) + 1) *
                ((∏ s ∈ Finset.univ.filter (fun s : Fin t ↦ l ≤ s.1 ∧ s.1 < m),
                  muExt (Fintype.card V) s.1 (j s)) * μ) := by
              rw [pow_succ]; ring

/-- Section 8.1 (`Section8.tex:19-23`): per-sequence cardinality estimate
$|\overrightarrow{\mathcal{B}}_\gamma(U; \mathbf{j})| =
(1 \pm n^{-1/6}) \prod_{s=l}^{t-1} \mu_s^{j_s}$
for every $\mathbf{j} \in \mathcal{J}_\gamma(U)$. -/
theorem card_admissibleTuplesFor_inPM {ε : ℝ} (hε : 0 < ε) :
    ∃ n₁ : ℕ, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) {α γ : ℝ} {t l : ℕ}
      (u : Fin l → V) (j : Fin t → ℕ),
      n₁ ≤ Fintype.card V →
      (1 / Real.log (Fintype.card V)) ^ ((1 / 2 : ℝ) - ε) ≤ α →
      α ≤ 1 / 2 →
      t = ⌊constC * α ^ (-2 : ℤ) * Real.log (Fintype.card V)⌋₊ →
      α / 10 ≤ γ →
      γ ≤ α →
      SatisfiesExtensionP G α t →
      (l = 0 ∨ l = 2) →
      Function.Injective u →
      j ∈ backwardDegreeSeqs (Fintype.card V) t (quasicliqueEdges α t) l
        (inducedEdges G (tupleFinset u)) α γ →
      InPM ((admissibleTuplesFor G u j).card : ℝ)
        (∏ s ∈ Finset.univ.filter (fun s : Fin t ↦ l ≤ s.1),
          muExt (Fintype.card V) s.1 (j s))
        ((Fintype.card V : ℝ) ^ (-(1 / 6 : ℝ)) *
          ∏ s ∈ Finset.univ.filter (fun s : Fin t ↦ l ≤ s.1),
            muExt (Fintype.card V) s.1 (j s)) := by
  obtain ⟨n₀, hn₀⟩ := quasiclique_param_bounds hε (by norm_num : (0 : ℝ) ≤ 10)
  obtain ⟨n₂, hn₂⟩ := Filter.eventually_atTop.mp
    (eventually_log_sq_le_rpow (r := (1 / 30 : ℝ)) (by norm_num) (2 * constC))
  refine ⟨max n₀ n₂, fun {V} _ G {α γ t l} u j hn hα₁ hα₂ ht _ hγ₂ hP hl hu hj ↦ ?_⟩
  set n := Fintype.card V
  obtain ⟨hn3, _, _, _, ht_le, _, _, ht10, htn, _⟩ :=
    hn₀ (le_trans (le_max_left n₀ n₂) hn) hα₁ hα₂ ht
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have ht_nat : 10 ≤ t := by exact_mod_cast ht10
  have hlt : l ≤ t := by rcases hl with rfl | rfl <;> omega
  have hExt : ∀ s : Fin t, l ≤ s.1 → InExtensionRange n t α s.1 (j s) := by
    intro s hls
    obtain ⟨_, hjle, hmid, _⟩ := mem_backwardDegreeSeqs_iff.mp hj
    rw [inExtensionRange_iff]
    by_cases hlog : (s.1 : ℝ) ≤ constC * Real.log n
    · exact Or.inl ⟨hlog, hjle s hls⟩
    · right
      have hlog' : constC * Real.log n ≤ (s.1 : ℝ) := (not_le.mp hlog).le
      have hpm := inPM_iff.mp (hmid s hls hlog')
      have hs_nn : (0 : ℝ) ≤ (s.1 : ℝ) := Nat.cast_nonneg _
      refine ⟨hlog', s.2, ?_, ?_⟩
      · have : (1 / 2 + α - γ) * (s.1 : ℝ) ≤ (j s : ℝ) := by linarith
        nlinarith
      · have : (j s : ℝ) ≤ (1 / 2 + α + γ) * (s.1 : ℝ) := by linarith
        nlinarith
  have hpref_bounds := card_prefixTuples_inPM G u hu j hP hlt htn hExt t le_rfl hlt
  have hpref_eq : prefixTuples G u j t le_rfl = admissibleTuplesFor G u j := by
    ext x; simp [mem_prefixTuples_iff, mem_admissibleTuplesFor_iff]
  have hfilt_eq : (Finset.univ.filter fun s : Fin t ↦ l ≤ s.1 ∧ s.1 < t) =
      Finset.univ.filter (fun s : Fin t ↦ l ≤ s.1) := by
    ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact and_iff_left s.2
  rw [hpref_eq, hfilt_eq] at hpref_bounds
  set δ : ℝ := (n : ℝ) ^ (-(1 / 5 : ℝ))
  have hδ_nn : 0 ≤ δ := Real.rpow_nonneg hn_pos.le _
  have hδ_le1 : δ ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
  have h2tδ : 2 * (t : ℝ) * δ ≤ (n : ℝ) ^ (-(1 / 6 : ℝ)) := by
    have hlog2 := hn₂ n (le_trans (le_max_right n₀ n₂) hn)
    have h1 : 2 * (t : ℝ) ≤ (n : ℝ) ^ (1 / 30 : ℝ) :=
      (by linarith : 2 * (t : ℝ) ≤ 2 * constC * (Real.log n) ^ 2).trans hlog2
    have h2 := mul_le_mul_of_nonneg_right h1 hδ_nn
    have hpow : (n : ℝ) ^ (1 / 30 : ℝ) * (n : ℝ) ^ (-(1 / 5 : ℝ)) = (n : ℝ) ^ (-(1 / 6 : ℝ)) := by
      rw [← Real.rpow_add hn_pos]; congr 1; norm_num
    linarith [hpow]
  have htl_le : ((t - l : ℕ) : ℝ) ≤ (t : ℝ) := by exact_mod_cast Nat.sub_le t l
  have htlδ : ((t - l : ℕ) : ℝ) * δ ≤ 1 / 2 := by
    have h1 : (n : ℝ) ^ (-(1 / 6 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
    have h2 : ((t - l : ℕ) : ℝ) * δ ≤ (t : ℝ) * δ := mul_le_mul_of_nonneg_right htl_le hδ_nn
    linarith
  have hbern : 1 - (n : ℝ) ^ (-(1 / 6 : ℝ)) ≤ (1 - δ) ^ (t - l) := by
    have h1 := one_sub_mul_le_pow_one_sub hδ_nn hδ_le1 (t - l)
    have h2 : ((t - l : ℕ) : ℝ) * δ ≤ (n : ℝ) ^ (-(1 / 6 : ℝ)) := by
      have htd_nn : 0 ≤ (t : ℝ) * δ := mul_nonneg (Nat.cast_nonneg t) hδ_nn
      have : ((t - l : ℕ) : ℝ) * δ ≤ (t : ℝ) * δ := mul_le_mul_of_nonneg_right htl_le hδ_nn
      linarith
    linarith
  have hexp_ub : (1 + δ) ^ (t - l) ≤ 1 + (n : ℝ) ^ (-(1 / 6 : ℝ)) := by
    have h1 := pow_one_add_le_one_add_two_mul hδ_nn htlδ
    have h2 : 2 * ((t - l : ℕ) : ℝ) * δ ≤ 2 * (t : ℝ) * δ := by
      have : ((t - l : ℕ) : ℝ) * δ ≤ (t : ℝ) * δ := mul_le_mul_of_nonneg_right htl_le hδ_nn
      linarith
    linarith
  set P := ∏ s ∈ Finset.univ.filter (fun s : Fin t ↦ l ≤ s.1), muExt n s.1 (j s)
  have hP_nn : 0 ≤ P := by
    refine Finset.prod_nonneg fun s _ ↦ ?_
    rw [muExt_def]; split_ifs <;> positivity
  rw [inPM_iff]
  constructor
  · have hmul := mul_le_mul_of_nonneg_right hbern hP_nn
    linarith [hpref_bounds.1]
  · have hmul := mul_le_mul_of_nonneg_right hexp_ub hP_nn
    linarith [hpref_bounds.2]

/-- Section 6.2 & 8.1, Proposition 6.6 (`\label{thm: numberofgammatuples}`): the number of
$\gamma$-admissible $t$-tuples extending `u` is $(1 \pm n^{-3 A \alpha^2}) (t - l)!
N_0(n, t, T, l, e(U))$. -/
theorem proposition6_6_admissible_tuples_count {ε : ℝ} (hε : 0 < ε) :
    ∃ n₁ : ℕ, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) {α γ : ℝ} {t l : ℕ}
      (u : Fin l → V),
      n₁ ≤ Fintype.card V →
      (1 / Real.log (Fintype.card V)) ^ ((1 / 2 : ℝ) - ε) ≤ α →
      α ≤ 1 / 2 →
      t = ⌊constC * α ^ (-2 : ℤ) * Real.log (Fintype.card V)⌋₊ →
      α / 10 ≤ γ →
      γ ≤ α →
      SatisfiesExtensionP G α t →
      (l = 0 ∨ l = 2) →
      Function.Injective u →
      InPM ((admissibleTuples G α γ t u).card : ℝ)
        (((t - l).factorial : ℝ) *
          expectedQuasicliquesContaining (Fintype.card V) t (quasicliqueEdges α t) l
            (inducedEdges G (tupleFinset u)))
        ((Fintype.card V : ℝ) ^ (-3 * constA * α ^ 2) *
          (((t - l).factorial : ℝ) *
            expectedQuasicliquesContaining (Fintype.card V) t (quasicliqueEdges α t) l
              (inducedEdges G (tupleFinset u)))) := by
  classical
  obtain ⟨n₀, hn₀⟩ := quasiclique_param_bounds hε (by norm_num : (0 : ℝ) ≤ 100)
  obtain ⟨n₁a, hn₁a⟩ := claim8_1_backward_seq_sum hε
  obtain ⟨n₁b, hn₁b⟩ := card_admissibleTuplesFor_inPM hε
  have hcA : 0 < constA := constA_pos
  have htend_log : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev_rpow : ∀ᶠ n : ℕ in atTop, Real.log 2 ≤ constA * (Real.log n) ^ (2 * ε) := by
    have h := ((tendsto_rpow_atTop (by positivity : 0 < 2 * ε)).comp htend_log).eventually_ge_atTop
      (Real.log 2 / constA)
    filter_upwards [h] with n hn
    dsimp only [Function.comp_apply] at hn
    have hmul := mul_le_mul_of_nonneg_left hn hcA.le
    have hid : constA * (Real.log 2 / constA) = Real.log 2 := by field_simp [hcA.ne']
    linarith
  obtain ⟨n₂, hn₂⟩ := Filter.eventually_atTop.mp (hev_rpow.and (Filter.eventually_ge_atTop 4096))
  refine ⟨max (max n₀ n₂) (max n₁a n₁b),
    fun {V} _ G {α γ t l} u hn hα₁ hα₂ ht hγ₁ hγ₂ hP hl hu ↦ ?_⟩
  set n := Fintype.card V
  set T := quasicliqueEdges α t
  set U := tupleFinset u
  set eU := inducedEdges G U
  have hn₀' : n₀ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)
  have hn₂' : n₂ ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn)
  have hn₁a' : n₁a ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
  have hn₁b' : n₁b ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
  obtain ⟨hn3, _, hα_pos, _, _, hα2_log, _, ht100, htn, _⟩ := hn₀ hn₀' hα₁ hα₂ ht
  obtain ⟨hlog2_exp, hn4096⟩ := hn₂ n hn₂'
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have ht_nat : 100 ≤ t := by exact_mod_cast ht100
  have hlt : l ≤ t := by rcases hl with rfl | rfl <;> omega
  have hln : l ≤ n := hlt.trans htn
  have hUcard : U.card = l := card_tupleFinset_of_injective hu
  have heU_le : eU ≤ l.choose 2 := by
    simpa [eU, hUcard] using inducedEdges_le_choose_two G U
  have hchoose_ge : 4000 ≤ t.choose 2 := by
    rw [Nat.choose_two_right]
    have hmul : 100 * 99 ≤ t * (t - 1) := Nat.mul_le_mul ht_nat (by omega)
    omega
  have hT_ge : 1 ≤ T := by
    dsimp [T]; rw [quasicliqueEdges_def]
    refine Nat.succ_le_of_lt (Nat.floor_pos.mpr ?_)
    have hch : (4000 : ℝ) ≤ (t.choose 2 : ℝ) := by exact_mod_cast hchoose_ge
    nlinarith
  have heU1 : eU ≤ 1 := le_trans heU_le (by rcases hl with rfl | rfl <;> norm_num)
  have heU_le_T : eU ≤ T := le_trans heU1 hT_ge
  have hdisj : (backwardDegreeSeqs n t T l eU α γ : Set (Fin t → ℕ)).PairwiseDisjoint
      (admissibleTuplesFor G u) := by
    intro j₁ hj₁ j₂ hj₂ hne
    refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    apply hne
    ext s
    by_cases hls : l ≤ s.1
    · have h1 := (mem_extNeighbors_iff.mp ((mem_admissibleTuplesFor_iff.mp hx₁).2 s hls)).2
      have h2 := (mem_extNeighbors_iff.mp ((mem_admissibleTuplesFor_iff.mp hx₂).2 s hls)).2
      exact h1.symm.trans h2
    · have h1 := (mem_backwardDegreeSeqs_iff.mp (Finset.mem_coe.mp hj₁)).1 s (not_le.mp hls)
      have h2 := (mem_backwardDegreeSeqs_iff.mp (Finset.mem_coe.mp hj₂)).1 s (not_le.mp hls)
      exact h1.trans h2.symm
  have hat_eq : admissibleTuples G α γ t u =
      (backwardDegreeSeqs n t T l eU α γ).biUnion (admissibleTuplesFor G u) := by
    ext x; simp only [mem_admissibleTuples_iff, Finset.mem_biUnion]; rfl
  have hcard_biUnion : (admissibleTuples G α γ t u).card =
      ∑ j ∈ backwardDegreeSeqs n t T l eU α γ, (admissibleTuplesFor G u j).card := by
    rw [hat_eq]; exact Finset.card_biUnion hdisj
  let S_l : Finset (Fin t) := Finset.univ.filter fun s : Fin t ↦ l ≤ s.1
  let C₀ : ℝ := ((t - l).factorial : ℝ) * (((n - l).choose (t - l) : ℕ) : ℝ) *
    (2 : ℝ) ^ ((l.choose 2 : ℝ) - (t.choose 2 : ℝ))
  have hC₀_nn : 0 ≤ C₀ := by positivity
  have hprod_factor : ∀ j : Fin t → ℕ,
      (∏ s ∈ S_l, muExt n s.1 (j s)) =
        C₀ * ((∏ s : Fin t, if l ≤ s.1 then s.1.choose (j s) else 1 : ℕ) : ℝ) := by
    intro j
    have hmu : ∀ s ∈ S_l, muExt n s.1 (j s) =
        ((n - s.1 : ℕ) : ℝ) * (s.1.choose (j s) : ℝ) * (2 : ℝ) ^ (-(s.1 : ℝ)) := by
      intro s _
      rw [muExt_def, ite_eq_right_iff.mpr (fun h ↦ (not_lt.mpr (s.2.le.trans htn) h).elim)]
    rw [Finset.prod_congr rfl hmu, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    have hprod1 : (∏ s ∈ S_l, ((n - s.1 : ℕ) : ℝ)) =
        ((t - l).factorial : ℝ) * (((n - l).choose (t - l) : ℕ) : ℝ) := by
      have hnat : ∏ s ∈ S_l, (n - s.1) = (t - l).factorial * (n - l).choose (t - l) := by
        rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
        refine Finset.prod_bij (fun s _ ↦ s.1 - l)
          (fun s hs ↦ Finset.mem_range.mpr (by
            have hls := (Finset.mem_filter.mp hs).2
            have hst := s.2
            omega))
          (fun s₁ hs₁ s₂ hs₂ h ↦ by
            have h1 := (Finset.mem_filter.mp hs₁).2
            have h2 := (Finset.mem_filter.mp hs₂).2
            exact Fin.ext (by omega))
          (fun i hi ↦ by
            have hi' := Finset.mem_range.mp hi
            refine ⟨⟨l + i, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · dsimp only; omega
            · dsimp only; omega)
          (fun s hs ↦ by
            have hls := (Finset.mem_filter.mp hs).2
            rw [Nat.sub_sub, Nat.add_sub_of_le hls])
      exact_mod_cast hnat
    have hprod2 : (∏ s ∈ S_l, (s.1.choose (j s) : ℝ)) =
        ((∏ s : Fin t, if l ≤ s.1 then s.1.choose (j s) else 1 : ℕ) : ℝ) := by
      have hnat : ∏ s ∈ S_l, s.1.choose (j s) =
          ∏ s : Fin t, if l ≤ s.1 then s.1.choose (j s) else 1 := by
        rw [← Finset.prod_filter (p := fun s : Fin t ↦ l ≤ s.1)]
      exact_mod_cast hnat
    have hprod3 : (∏ s ∈ S_l, (2 : ℝ) ^ (-(s.1 : ℝ))) =
        (2 : ℝ) ^ ((l.choose 2 : ℝ) - (t.choose 2 : ℝ)) := by
      have hexp : ∑ s ∈ S_l, -(s.1 : ℝ) = (l.choose 2 : ℝ) - (t.choose 2 : ℝ) := by
        have hsum_nat : ∑ s ∈ S_l, s.1 = t.choose 2 - l.choose 2 := by
          have h1 : ∑ s ∈ S_l, s.1 = ∑ s ∈ S_l, (starPairs t s).card :=
            Finset.sum_congr rfl fun s _ ↦ (card_starPairs t s).symm
          rw [h1, ← Finset.card_biUnion (fun s₁ _ s₂ _ hne ↦
            pairwiseDisjoint_starPairs t (Set.mem_univ s₁) (Set.mem_univ s₂) hne)]
          exact card_upperPairs hlt
        have hch_le : l.choose 2 ≤ t.choose 2 := Nat.choose_le_choose 2 hlt
        have hsum_r : (∑ s ∈ S_l, (s.1 : ℝ)) = (t.choose 2 : ℝ) - (l.choose 2 : ℝ) := by
          rw [← Nat.cast_sum, hsum_nat, Nat.cast_sub hch_le]
        rw [Finset.sum_neg_distrib, hsum_r]; ring
      rw [← Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2), hexp]
    rw [hprod1, hprod2, hprod3]; dsimp [C₀]; ring
  set B : ℕ := ∑ j ∈ backwardDegreeSeqs n t T l eU α γ,
    ∏ s : Fin t, if l ≤ s.1 then s.1.choose (j s) else 1
  have hstep1 : InPM ((admissibleTuples G α γ t u).card : ℝ) (C₀ * (B : ℝ))
      ((n : ℝ) ^ (-(1 / 6 : ℝ)) * (C₀ * (B : ℝ))) := by
    rw [hcard_biUnion, Nat.cast_sum]
    have hB_eq : C₀ * (B : ℝ) = ∑ j ∈ backwardDegreeSeqs n t T l eU α γ,
        ∏ s ∈ S_l, muExt n s.1 (j s) := by
      dsimp [B]; rw [Nat.cast_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ (hprod_factor j).symm
    rw [hB_eq, Finset.mul_sum, inPM_iff]
    constructor
    · rw [← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum fun j hj ↦
        (inPM_iff.mp (hn₁b G u j hn₁b' hα₁ hα₂ ht hγ₁ hγ₂ hP hl hu hj)).1
    · rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun j hj ↦
        (inPM_iff.mp (hn₁b G u j hn₁b' hα₁ hα₂ ht hγ₁ hγ₂ hP hl hu hj)).2
  have h81 := hn₁a hn₁a' hα₁ hα₂ ht hγ₁ hγ₂ hl heU_le
  set M := t.choose 2 - l.choose 2
  set K := T - eU
  have hstep2 : InPM (C₀ * (B : ℝ)) (C₀ * (M.choose K : ℝ))
      ((n : ℝ) ^ (-4 * constA * α ^ 2) * (C₀ * (M.choose K : ℝ))) := by
    have h := h81.mul_nonneg_left hC₀_nn
    convert h using 1; ring
  have hE_eq : C₀ * (M.choose K : ℝ) =
      ((t - l).factorial : ℝ) * expectedQuasicliquesContaining n t T l eU := by
    rw [expectedQuasicliquesContaining_def,
      ite_eq_right_iff.mpr (fun h ↦ (by rcases h with h | h | h <;> omega : False).elim)]
    dsimp [C₀, M, K]; ring
  have hE_nn : 0 ≤ C₀ * (M.choose K : ℝ) := by positivity
  have hδ₂ : (n : ℝ) ^ (-4 * constA * α ^ 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hn1 (by nlinarith [hcA])
  have hδ : 2 * (n : ℝ) ^ (-(1 / 6 : ℝ)) + (n : ℝ) ^ (-4 * constA * α ^ 2) ≤
      (n : ℝ) ^ (-3 * constA * α ^ 2) := by
    have h4A : 4 * constA * α ^ 2 ≤ 1 / 12 := by
      have hcA_lt : constA < 1 / 12 := by
        rw [constA_eq_div, constC_def]
        have hlog2 : (0.693 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
        have h1 : (1 : ℝ) / (100 * Real.log 2) < 1 / 69 := by
          rw [one_div_lt_one_div (by positivity) (by norm_num)]; linarith
        linarith
      nlinarith [sq_nonneg α, show α ^ 2 ≤ 1 / 4 by nlinarith]
    have h16_le : (n : ℝ) ^ (-(1 / 6 : ℝ)) ≤
        (n : ℝ) ^ (-(1 / 12 : ℝ)) * (n : ℝ) ^ (-4 * constA * α ^ 2) := by
      rw [← Real.rpow_add hn_pos]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    have h2_le : 2 * (n : ℝ) ^ (-(1 / 12 : ℝ)) ≤ 1 := by
      have hn12 : (2 : ℝ) ^ (12 : ℝ) ≤ (n : ℝ) := by norm_num; exact_mod_cast hn4096
      have hr : (2 : ℝ) ≤ (n : ℝ) ^ (1 / 12 : ℝ) := by
        calc (2 : ℝ) = ((2 : ℝ) ^ (12 : ℝ)) ^ (1 / 12 : ℝ) := by
              rw [← Real.rpow_mul (by norm_num)]; norm_num
          _ ≤ (n : ℝ) ^ (1 / 12 : ℝ) := Real.rpow_le_rpow (by positivity) hn12 (by norm_num)
      rw [Real.rpow_neg hn_pos.le, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos hn_pos _)]
      exact hr
    have hterm1 : 2 * (n : ℝ) ^ (-(1 / 6 : ℝ)) ≤ (n : ℝ) ^ (-4 * constA * α ^ 2) := by
      calc 2 * (n : ℝ) ^ (-(1 / 6 : ℝ))
          ≤ (2 * (n : ℝ) ^ (-(1 / 12 : ℝ))) * (n : ℝ) ^ (-4 * constA * α ^ 2) := by linarith
        _ ≤ 1 * (n : ℝ) ^ (-4 * constA * α ^ 2) :=
            mul_le_mul_of_nonneg_right h2_le (Real.rpow_nonneg hn_pos.le _)
        _ = (n : ℝ) ^ (-4 * constA * α ^ 2) := one_mul _
    have hpowA : (2 : ℝ) ≤ (n : ℝ) ^ (constA * α ^ 2) := by
      have hexp : Real.log 2 ≤ constA * α ^ 2 * Real.log n := by
        calc Real.log 2 ≤ constA * (Real.log n) ^ (2 * ε) := hlog2_exp
          _ ≤ constA * (α ^ 2 * Real.log n) := mul_le_mul_of_nonneg_left hα2_log hcA.le
          _ = constA * α ^ 2 * Real.log n := by ring
      rw [Real.rpow_def_of_pos hn_pos, mul_comm (Real.log n)]
      calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
        _ ≤ Real.exp (constA * α ^ 2 * Real.log n) := Real.exp_le_exp.mpr hexp
    have hterm2 : 2 * (n : ℝ) ^ (-4 * constA * α ^ 2) ≤ (n : ℝ) ^ (-3 * constA * α ^ 2) := by
      have hsplit : (n : ℝ) ^ (-3 * constA * α ^ 2) =
          (n : ℝ) ^ (constA * α ^ 2) * (n : ℝ) ^ (-4 * constA * α ^ 2) := by
        rw [← Real.rpow_add hn_pos]; congr 1; ring
      rw [hsplit]
      exact mul_le_mul_of_nonneg_right hpowA (Real.rpow_nonneg hn_pos.le _)
    linarith
  rw [← hE_eq]
  exact inPM_comp_rel hE_nn (by positivity) hδ₂ hstep1 hstep2 hδ

end Papers.arxiv_2403_01563
