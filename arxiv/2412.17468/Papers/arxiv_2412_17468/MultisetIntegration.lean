module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaesun Shin, Eunjoo Jeon, Taewon Cho,
   Namkyeong Cho, Youngjune Gwon, "Line Graph Vietoris-Rips Persistence Diagram for Topological
   Graph Representation Learning", arXiv:2412.17468 (v1), https://arxiv.org/abs/2412.17468v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Multiset.Bind
public import Mathlib.Data.Set.Countable

import Mathlib.Analysis.Real.Cardinality
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Logic.Encodable.Basic
import Mathlib.Logic.Equiv.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.NormNum

/-!
# Multiset Integration Framework (`lem:empty_intersection`, `prop:union`, `cor:union`)

This module formalizes the multiset integration results from Section 6.1 of Shin, Jeon, Cho, Cho,
and Gwon (*Line Graph Vietoris-Rips Persistence Diagram for Topological Graph Representation
Learning*, `arXiv:2412.17468v1`), under standard Lean axioms, together with unbounded-size
`ℤ[√2]`-independent multiset encodings and compiling counterexamples documenting the boundary
hypotheses required by the three statements.

## Main declarations

- `lem_empty_intersection`, `lem_empty_intersection_shift`: disjoint-range and empty-intersection
  embeddings for finite families of at least two countable spaces into `ℝ^m` (`m ≥ 1`).
- `multiset_pow_sum_injective`, `multiset_real_pow_sum_injective`: base-`base` power-sum
  injectivity on multisets of size `< base`.
- `prop_union`: injective joint multiset-sum encoding for finite families of countable spaces.
- `exists_zsqrt2_bilinear_indep_seq`, `exists_unbounded_multiset_sum_injective`: strong-recursion
  `ℤ[√2]`-linearly and `ℤ`-bilinearly independent sequence in `(0, 1)` and unbounded-size joint
  multiset-sum injective encodings over countable spaces.
- `cor_union`, `cor_union_infinite`, `cor_union_exists`: uncountably many valid `(1 + ε_i)`-weighted
  combinations of per-component multiset-sum injective encodings.
- `lem_empty_intersection_counterexample_card_one`,
  `lem_empty_intersection_counterexample_dim_zero`, `prop_union_counterexample_dim_zero`,
  `cor_union_counterexample_card_one`, `cor_union_counterexample_inj_elem`: compiling
  counterexamples and boundary witnesses for Section 6.1.

## Source correspondence

From `main.tex` (`arXiv:2412.17468v1`), Section 6.1:

- `\label{lem:empty_intersection}`: `lem_empty_intersection`, `lem_empty_intersection_shift`,
  `lem_empty_intersection_counterexample_card_one`,
  `lem_empty_intersection_counterexample_dim_zero`.
- `\label{prop:union}`: `multiset_pow_sum_injective`, `multiset_real_pow_sum_injective`,
  `prop_union`, `exists_zsqrt2_bilinear_indep_seq`, `exists_unbounded_multiset_sum_injective`,
  `prop_union_counterexample_dim_zero`.
- `\label{cor:union}`: `cor_union`, `cor_union_infinite`, `cor_union_exists`,
  `cor_union_counterexample_card_one`, `cor_union_counterexample_inj_elem`.

## Formalization Notes

In `main.tex` (`arXiv:2412.17468v1`), Section 6.1:

- `\label{lem:empty_intersection}` omits `|I| ≥ 2` (for `|I| = 1` on a nonempty countable space,
  the intersection is nonempty) and states empty total intersection where the proof of
  `\label{prop:union}` requires pairwise disjointness (`|I| ≥ 3`); the Lean guard `1 ≤ m` on
  `(m : ℕ)` encodes the paper's positive-integer convention `m ∈ ℕ_{>0}`.
- `\label{prop:union}` writes `m ∈ ℝ` instead of `m ∈ ℕ` with `m ≥ 1` (at `m = 0`, `ℝ^0` is a
  subsingleton and cannot separate distinct multisets).
- `\label{cor:union}` writes `m ∈ ℝ` instead of `m ∈ ℕ`, omits `|I| ≥ 2` (for `|I| = 1`, the
  parameter tuple space `ℝ^0` is a subsingleton rather than infinite), and omits per-component
  multiset-sum injectivity of each `f_i` on bounded-size multisets (even elementwise injective
  `f_i` fail on `{0, 2}` vs `{1, 1}` for size bound `2` and any `ε`).
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2412_17468

/-! ### Section 1: Multiset Integration Lemmas -/

section MultisetIntegration

private lemma not_countable_compl_of_countable {D : Set ℝ} (hD : D.Countable) :
    ¬ (Dᶜ).Countable := fun hc ↦
  Cardinal.not_countable_real (by rw [← Set.union_compl_self D]; exact hD.union hc)

private lemma exists_notMem_of_countable {D : Set ℝ} (hD : D.Countable) : ∃ c : ℝ, c ∉ D := by
  by_contra! hall; exact Cardinal.not_countable_real (hD.mono fun x _ ↦ hall x)

private lemma exists_nat_code_sigma {I : Type*} [Finite I] {χ : I → Type*}
    (hχ : ∀ i, Countable (χ i)) : ∃ g : (Σ i : I, χ i) → ℕ, Function.Injective g := by
  let _ : Fintype I := Fintype.ofFinite I
  let eI : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  choose eχ heχ using fun i ↦ @exists_injective_nat (χ i) (hχ i)
  refine ⟨fun p ↦ Nat.pair (eI p.1).1 (eχ p.1 p.2), fun ⟨i, x⟩ ⟨j, y⟩ hpq ↦ ?_⟩
  simp only [Nat.pair_eq_pair] at hpq
  obtain rfl : i = j := eI.injective (Fin.ext hpq.1)
  exact Sigma.ext rfl (heq_of_eq (heχ i hpq.2))

private lemma empty_iInter_of_pairwise_disjoint {I α : Type*} [Fintype I] (hI : 2 ≤ Fintype.card I)
    (S : I → Set α) (hdisj : ∀ i j, i ≠ j → Disjoint (S i) (S j)) : (⋂ i : I, S i) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]; intro z hz
  obtain ⟨i, j, hij⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card I)
  exact Set.disjoint_left.mp (hdisj i j hij) (Set.mem_iInter.mp hz i) (Set.mem_iInter.mp hz j)

/-- Repaired `lem:empty_intersection`: for a finite index type `I` with at least two elements,
dimension `m ≥ 1`, and countable families `χ i`, there exist injective maps
`f i : χ i → (Fin m → ℝ)` with pairwise disjoint ranges and empty total intersection. -/
theorem lem_empty_intersection {I : Type*} [Fintype I] (hI : 2 ≤ Fintype.card I)
    {m : ℕ} (hm : 1 ≤ m) {χ : I → Type*} (hχ : ∀ i, Countable (χ i)) :
    ∃ f : ∀ i : I, χ i → (Fin m → ℝ),
      (∀ i, Function.Injective (f i)) ∧
      (∀ i j, i ≠ j → Disjoint (Set.range (f i)) (Set.range (f j))) ∧
      (⋂ i : I, Set.range (f i)) = ∅ := by
  obtain ⟨g, hg⟩ := exists_nat_code_sigma hχ
  let k₀ : Fin m := ⟨0, hm⟩
  let f : ∀ i : I, χ i → (Fin m → ℝ) := fun i x k ↦ if k = k₀ then (g ⟨i, x⟩ : ℝ) else 0
  have hinj : ∀ i, Function.Injective (f i) := fun i x y hxy ↦ by
    have h0 := congrFun hxy k₀; simp only [f, ↓reduceIte, Nat.cast_inj] at h0
    exact eq_of_heq (Sigma.mk.inj_iff.mp (hg h0)).2
  have hdisj : ∀ i j, i ≠ j → Disjoint (Set.range (f i)) (Set.range (f j)) := fun i j hij ↦ by
    rw [Set.disjoint_left]; rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    have h0 := congrFun hy k₀; simp only [f, ↓reduceIte, Nat.cast_inj] at h0
    exact hij (Sigma.mk.inj_iff.mp (hg h0)).1.symm
  exact ⟨f, hinj, hdisj, empty_iInter_of_pairwise_disjoint hI _ hdisj⟩

/-- Shift form of `lem:empty_intersection`: given any family `f₀ : ∀ i : I, χ i → (Fin m → ℝ)`
with `2 ≤ Fintype.card I`, `1 ≤ m`, and `∀ i, Countable (χ i)`, there exist translations
`ε : I → (Fin m → ℝ)` making the shifted ranges pairwise disjoint with empty intersection. -/
theorem lem_empty_intersection_shift {I : Type*} [Fintype I] (hI : 2 ≤ Fintype.card I)
    {m : ℕ} (hm : 1 ≤ m) {χ : I → Type*} (hχ : ∀ i, Countable (χ i))
    (f₀ : ∀ i : I, χ i → (Fin m → ℝ)) :
    ∃ ε : I → (Fin m → ℝ),
      (∀ i j, i ≠ j →
        Disjoint (Set.range (fun x ↦ f₀ i x + ε i)) (Set.range (fun x ↦ f₀ j x + ε j))) ∧
      (⋂ i : I, Set.range (fun x ↦ f₀ i x + ε i)) = ∅ := by
  classical
  let k₀ : Fin m := ⟨0, hm⟩
  have hfinset : ∀ s : Finset I, ∃ ε : I → (Fin m → ℝ),
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
        Disjoint (Set.range (fun x ↦ f₀ i x + ε i)) (Set.range (fun x ↦ f₀ j x + ε j)) := by
    intro s; induction s using Finset.induction_on with
    | empty => exact ⟨0, fun _ hi ↦ False.elim (Finset.notMem_empty _ hi)⟩
    | @insert a s ha ih =>
      obtain ⟨ε₀, hε₀⟩ := ih
      have hcnt : (⋃ i ∈ s, Set.range (fun p : χ a × χ i ↦
          (f₀ i p.2 k₀ + ε₀ i k₀) - f₀ a p.1 k₀)).Countable :=
        s.countable_toSet.biUnion fun i _ ↦ by
          have := hχ a; have := hχ i; exact Set.countable_range _
      obtain ⟨c, hc⟩ := exists_notMem_of_countable hcnt
      let ε : I → (Fin m → ℝ) := fun i k ↦ if i = a ∧ k = k₀ then c else ε₀ i k
      have hε_ne : ∀ {i : I}, i ≠ a → ε i = ε₀ i := fun hia ↦ by ext k; simp [ε, hia]
      have hε_a : ε a k₀ = c := by simp [ε]
      refine ⟨ε, fun i hi j hj hij ↦ ?_⟩
      rw [Finset.mem_insert] at hi hj
      rcases hi with rfl | hi <;> rcases hj with rfl | hj
      · exact False.elim (hij rfl)
      · rw [hε_ne hij.symm, Set.disjoint_left]; rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
        have h0 := congrFun hy k₀; simp only [Pi.add_apply, hε_a] at h0
        exact hc (Set.mem_biUnion hj ⟨(x, y), by linarith⟩)
      · rw [hε_ne hij, Set.disjoint_left]; rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
        have h0 := congrFun hy k₀; simp only [Pi.add_apply, hε_a] at h0
        exact hc (Set.mem_biUnion hi ⟨(y, x), by linarith⟩)
      · rw [hε_ne (ne_of_mem_of_not_mem hi ha), hε_ne (ne_of_mem_of_not_mem hj ha)]
        exact hε₀ i hi j hj hij
  obtain ⟨ε, hε⟩ := hfinset Finset.univ
  have hdisj := fun i j hij ↦ hε i (Finset.mem_univ i) j (Finset.mem_univ j) hij
  exact ⟨ε, hdisj, empty_iInter_of_pairwise_disjoint hI _ hdisj⟩

private lemma multiset_pow_sum_eq_zero_iff {base : ℕ} (hbase : 2 ≤ base) (M : Multiset ℕ) :
    (M.map (fun n ↦ base ^ n)).sum = 0 ↔ M = 0 := by
  refine ⟨fun hsum ↦ ?_, by rintro rfl; simp⟩
  by_contra hne; obtain ⟨n, hn⟩ := Multiset.exists_mem_of_ne_zero hne
  have hle : base ^ n ≤ (M.map (fun k ↦ base ^ k)).sum :=
    Multiset.le_sum_of_mem (Multiset.mem_map.mpr ⟨n, hn, rfl⟩)
  have hpos : 1 ≤ base ^ n := Nat.one_le_pow n base (by omega)
  omega

private lemma multiset_pow_decomp {base : ℕ} (M : Multiset ℕ) :
    let M' := (M.filter (· ≠ 0)).map (fun n ↦ n - 1)
    M = Multiset.replicate (M.count 0) 0 + M'.map (· + 1) ∧ M'.card ≤ M.card ∧
    (M.map (fun n ↦ base ^ n)).sum = M.count 0 + base * (M'.map (fun k ↦ base ^ k)).sum := by
  intro M'
  have hsplit : M = M.filter (· = 0) + M.filter (· ≠ 0) :=
    (Multiset.filter_add_not (· = 0) M).symm
  have hzero : M.filter (· = 0) = Multiset.replicate (M.count 0) 0 := by
    ext x; by_cases hx : x = 0 <;> simp [Multiset.count_replicate, hx, eq_comm]
  have hpos_map : M'.map (· + 1) = M.filter (· ≠ 0) := by
    simp only [M', Multiset.map_map]; conv_rhs => rw [← Multiset.map_id (M.filter (· ≠ 0))]
    refine Multiset.map_congr rfl fun n hn ↦ ?_
    have hn0 : n ≠ 0 := (Multiset.mem_filter.mp hn).2; simp only [Function.comp_apply, id_eq]; omega
  have hsum : (M.map (fun n ↦ base ^ n)).sum =
      M.count 0 + base * (M'.map (fun k ↦ base ^ k)).sum := by
    conv_lhs => rw [hsplit, hzero]
    rw [Multiset.map_add, Multiset.sum_add, Multiset.map_replicate, pow_zero,
      Multiset.sum_replicate, smul_eq_mul, mul_one]; congr 1
    rw [← hpos_map]; simp only [M', Multiset.map_map, Function.comp_apply, pow_succ']
    induction (M.filter (· ≠ 0)) using Multiset.induction_on with
    | empty => simp
    | cons a s ih => simp only [Multiset.map_cons, Multiset.sum_cons, ih, mul_add]
  exact ⟨hsplit.trans (congrArg₂ (· + ·) hzero hpos_map.symm),
    by simpa [M'] using Multiset.card_le_card (Multiset.filter_le (· ≠ 0) M), hsum⟩

/-- Base-`base` multiset power-sum encoding over `ℕ` is injective on multisets of size `< base`. -/
theorem multiset_pow_sum_injective {base : ℕ} (hbase : 2 ≤ base) :
    Set.InjOn (fun M : Multiset ℕ ↦ (M.map (fun n ↦ base ^ n)).sum)
      {M : Multiset ℕ | M.card < base} := by
  have hmain : ∀ S : ℕ, ∀ M₁ M₂ : Multiset ℕ, M₁.card < base → M₂.card < base →
      (M₁.map (fun n ↦ base ^ n)).sum = S → (M₂.map (fun n ↦ base ^ n)).sum = S → M₁ = M₂ := by
    intro S; induction S using Nat.strong_induction_on with
    | ind S ih =>
      intro M₁ M₂ hM₁ hM₂ hS₁ hS₂
      rcases eq_or_ne S 0 with rfl | hS0
      · rw [(multiset_pow_sum_eq_zero_iff hbase M₁).mp hS₁,
          (multiset_pow_sum_eq_zero_iff hbase M₂).mp hS₂]
      · obtain ⟨heq₁, hcard₁, hdecomp₁⟩ := multiset_pow_decomp (base := base) M₁
        obtain ⟨heq₂, hcard₂, hdecomp₂⟩ := multiset_pow_decomp (base := base) M₂
        set M₁' := (M₁.filter (· ≠ 0)).map (fun n ↦ n - 1)
        set M₂' := (M₂.filter (· ≠ 0)).map (fun n ↦ n - 1)
        have hc₁ : M₁.count 0 < base := lt_of_le_of_lt (Multiset.count_le_card 0 M₁) hM₁
        have hc₂ : M₂.count 0 < base := lt_of_le_of_lt (Multiset.count_le_card 0 M₂) hM₂
        have heq_sum : M₁.count 0 + base * (M₁'.map (fun k ↦ base ^ k)).sum =
            M₂.count 0 + base * (M₂'.map (fun k ↦ base ^ k)).sum := by
          rw [← hdecomp₁, ← hdecomp₂, hS₁, hS₂]
        have hmod : M₁.count 0 = M₂.count 0 := by
          simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc₁, Nat.mod_eq_of_lt hc₂]
            using congrArg (· % base) heq_sum
        have hmul : (M₁'.map (fun k ↦ base ^ k)).sum = (M₂'.map (fun k ↦ base ^ k)).sum :=
          Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_left_cancel (hmod ▸ heq_sum))
        set S' := (M₁'.map (fun k ↦ base ^ k)).sum
        have hM₁M₂' : M₁' = M₂' := by
          rcases eq_or_ne S' 0 with hS'0 | hS'0
          · rw [(multiset_pow_sum_eq_zero_iff hbase M₁').mp hS'0,
              (multiset_pow_sum_eq_zero_iff hbase M₂').mp (hmul.symm.trans hS'0)]
          · have hlt : S' < S := by
              have := Nat.mul_le_mul_right S' hbase; have := hdecomp₁.symm.trans hS₁; omega
            exact ih S' hlt M₁' M₂' (lt_of_le_of_lt hcard₁ hM₁) (lt_of_le_of_lt hcard₂ hM₂)
              rfl hmul.symm
        rw [heq₁, heq₂, hmod, hM₁M₂']
  exact fun M₁ hM₁ M₂ hM₂ hsum ↦ hmain _ M₁ M₂ hM₁ hM₂ rfl hsum.symm

/-- Base-`base` multiset power-sum encoding over `ℝ` is injective on multisets of size `< base`. -/
theorem multiset_real_pow_sum_injective {base : ℕ} (hbase : 2 ≤ base) :
    Set.InjOn (fun M : Multiset ℕ ↦ (M.map (fun n ↦ (base : ℝ) ^ n)).sum)
      {M : Multiset ℕ | M.card < base} := by
  intro M₁ hM₁ M₂ hM₂ hsum
  have hcast : ∀ M : Multiset ℕ,
      (M.map (fun n ↦ (base : ℝ) ^ n)).sum = ((M.map (fun n ↦ base ^ n)).sum : ℝ) := fun M ↦ by
    induction M using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, Nat.cast_add, Nat.cast_pow, ih]
  dsimp only at hsum; rw [hcast M₁, hcast M₂, Nat.cast_inj] at hsum
  exact multiset_pow_sum_injective hbase hM₁ hM₂ hsum

private lemma finset_sum_multiset_map_sum {I : Type*} (s : Finset I) (g : I → Multiset ℕ)
    (h : ℕ → ℝ) : ((∑ i ∈ s, g i).map h).sum = ∑ i ∈ s, ((g i).map h).sum := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.map_add, Multiset.sum_add, ih]

private lemma finset_sum_multiset_card {I : Type*} (s : Finset I) (g : I → Multiset ℕ) :
    (∑ i ∈ s, g i).card = ∑ i ∈ s, (g i).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.card_add, ih]

private lemma finset_sum_multiset_count {I : Type*} (s : Finset I) (g : I → Multiset ℕ) (n : ℕ) :
    (∑ i ∈ s, g i).count n = ∑ i ∈ s, (g i).count n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.count_add, ih]

private lemma exists_joint_multiset_sum_injOn {I : Type*} [Fintype I] {m : ℕ} (hm : 1 ≤ m)
    {χ : I → Type*} (hχ : ∀ i, Countable (χ i)) (φ : ℕ → ℝ) (S : Set (Multiset ℕ))
    (hφ : Set.InjOn (fun M : Multiset ℕ ↦ (M.map φ).sum) S) (T : Set (∀ i : I, Multiset (χ i)))
    (hT : ∀ Z ∈ T, ∀ e : (Σ i : I, χ i) → ℕ, (∑ i : I, (Z i).map (fun x ↦ e ⟨i, x⟩)) ∈ S) :
    ∃ f : ∀ i : I, χ i → (Fin m → ℝ),
      Set.InjOn (fun X : ∀ i : I, Multiset (χ i) ↦ ∑ i : I, ((X i).map (f i)).sum) T := by
  classical
  obtain ⟨e, he⟩ := exists_nat_code_sigma hχ
  let k₀ : Fin m := ⟨0, hm⟩
  let f : ∀ i : I, χ i → (Fin m → ℝ) := fun i x k ↦ if k = k₀ then φ (e ⟨i, x⟩) else 0
  refine ⟨f, fun X hX Y hY hXY ↦ ?_⟩
  let pool : (∀ i : I, Multiset (χ i)) → Multiset ℕ := fun Z ↦
    ∑ i : I, (Z i).map (fun x ↦ e ⟨i, x⟩)
  have hpool_sum : ∀ Z : ∀ i : I, Multiset (χ i),
      ((pool Z).map φ).sum = (∑ i : I, ((Z i).map (f i)).sum) k₀ := fun Z ↦ by
    simp only [pool, Finset.sum_apply, finset_sum_multiset_map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    induction (Z i) using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, Pi.add_apply, f, ↓reduceIte, ih]
  have h0 : (∑ i : I, ((X i).map (f i)).sum) k₀ = (∑ i : I, ((Y i).map (f i)).sum) k₀ :=
    congrFun hXY k₀
  rw [← hpool_sum X, ← hpool_sum Y] at h0
  ext i x
  have hix := congrArg (fun M : Multiset ℕ ↦ M.count (e ⟨i, x⟩)) (hφ (hT X hX e) (hT Y hY e) h0)
  rw [finset_sum_multiset_count, finset_sum_multiset_count] at hix
  have hsingle : ∀ Z : ∀ j : I, Multiset (χ j),
      (∑ j : I, ((Z j).map (fun y ↦ e ⟨j, y⟩)).count (e ⟨i, x⟩)) = (Z i).count x := fun Z ↦ by
    rw [Finset.sum_eq_single i]
    · exact Multiset.count_map_eq_count' (fun y ↦ e ⟨i, y⟩) (Z i)
        (fun y₁ y₂ hy ↦ eq_of_heq (Sigma.mk.inj_iff.mp (he hy)).2) x
    · intro j _ hji; rw [Multiset.count_eq_zero]; intro hmem
      obtain ⟨y, _, hy⟩ := Multiset.mem_map.mp hmem; exact hji (Sigma.mk.inj_iff.mp (he hy)).1
    · exact fun hi ↦ False.elim (hi (Finset.mem_univ i))
  rwa [hsingle X, hsingle Y] at hix

/-- Repaired `prop:union`: for any finite index family `I`, dimension `m ≥ 1`, countable spaces
`χ i`, and size bound `B`, there exists `f : ∀ i : I, χ i → (Fin m → ℝ)` whose summed multiset
encoding `X ↦ ∑ i, (X i).map (f i) |>.sum` is injective on `{X | ∀ i, (X i).card ≤ B}`. -/
theorem prop_union {I : Type*} [Fintype I] {m : ℕ} (hm : 1 ≤ m)
    {χ : I → Type*} (hχ : ∀ i, Countable (χ i)) (B : ℕ) :
    ∃ f : ∀ i : I, χ i → (Fin m → ℝ),
      Set.InjOn (fun X : ∀ i : I, Multiset (χ i) ↦ ∑ i : I, ((X i).map (f i)).sum)
        {X | ∀ i, (X i).card ≤ B} := by
  let base : ℕ := Fintype.card I * B + 2
  refine exists_joint_multiset_sum_injOn hm hχ (fun n ↦ (base : ℝ) ^ n)
    {M | M.card < base} (multiset_real_pow_sum_injective (by omega)) _ fun Z hZ e ↦ ?_
  have hle : (∑ i : I, (Z i).map (fun x ↦ e ⟨i, x⟩)).card ≤ Fintype.card I * B := by
    rw [finset_sum_multiset_card]
    calc ∑ i : I, ((Z i).map (fun x ↦ e ⟨i, x⟩)).card = ∑ i : I, (Z i).card := by simp
      _ ≤ ∑ _i : I, B := Finset.sum_le_sum fun i _ ↦ hZ i
      _ = Fintype.card I * B := by simp
  exact lt_of_le_of_lt hle (by omega)

/-- Repaired `cor:union`: given `[Fintype I]` with `2 ≤ Fintype.card I`, `i₀ : I`, countable
`χ i`, size bound `B`, and maps `f i : χ i → (Fin m → ℝ)` each injective on `{X | X.card ≤ B}`,
uncountably many weight tuples `ε : {i : I // i ≠ i₀} → ℝ` make the `(1 + ε i)`-weighted
combination injective on `{X | ∀ i, (X i).card ≤ B}`. -/
theorem cor_union {I : Type*} [Fintype I] [DecidableEq I] (hI : 2 ≤ Fintype.card I) (i₀ : I)
    {m : ℕ} {χ : I → Type*} (hχ : ∀ i, Countable (χ i)) (B : ℕ)
    {f : ∀ i : I, χ i → (Fin m → ℝ)}
    (hf : ∀ i, Set.InjOn (fun X : Multiset (χ i) ↦ (X.map (f i)).sum) {X | X.card ≤ B}) :
    ¬ Set.Countable {ε : {i : I // i ≠ i₀} → ℝ |
      Set.InjOn (fun X : ∀ i : I, Multiset (χ i) ↦
        ((X i₀).map (f i₀)).sum +
          ∑ i : {i : I // i ≠ i₀}, (1 + ε i) • ((X i.1).map (f i.1)).sum)
        {X | ∀ i, (X i).card ≤ B}} := by
  let Dom : Type _ := {X : ∀ i : I, Multiset (χ i) // ∀ i, (X i).card ≤ B}
  have hDom_cnt : Countable Dom := by
    have : ∀ i : I, Countable (Multiset (χ i)) := fun i ↦ by have := hχ i; exact Quotient.countable
    exact Subtype.countable
  let phi : ∀ i : I, Multiset (χ i) → (Fin m → ℝ) := fun i M ↦ (M.map (f i)).sum
  let partSum : (Finset {i : I // i ≠ i₀}) → ({i : I // i ≠ i₀} → ℝ) →
      (∀ i : I, Multiset (χ i)) → (Fin m → ℝ) :=
    fun s ε X ↦ phi i₀ (X i₀) + ∑ i ∈ s, (1 + ε i) • phi i.1 (X i.1)
  have hps_insert : ∀ (s : Finset {i : I // i ≠ i₀}) (ε₀ : {i : I // i ≠ i₀} → ℝ)
      (a : {i : I // i ≠ i₀}) (ha : a ∉ s) (c : ℝ) (Z : ∀ i : I, Multiset (χ i)),
      partSum (insert a s) (Function.update ε₀ a c) Z =
        partSum s ε₀ Z + (1 + c) • phi a.1 (Z a.1) := by
    intro s ε₀ a ha c Z; dsimp [partSum]; rw [Finset.sum_insert ha, Function.update_self]
    have hcongr : ∑ i ∈ s, (1 + Function.update ε₀ a c i) • phi i.1 (Z i.1) =
        ∑ i ∈ s, (1 + ε₀ i) • phi i.1 (Z i.1) :=
      Finset.sum_congr rfl fun i hi ↦ by rw [Function.update_of_ne (ne_of_mem_of_not_mem hi ha)]
    rw [hcongr]; abel
  have hstep : ∀ (s : Finset {i : I // i ≠ i₀}) (ε₀ : {i : I // i ≠ i₀} → ℝ),
      (∀ X Y : Dom, partSum s ε₀ X.1 = partSum s ε₀ Y.1 →
        X.1 i₀ = Y.1 i₀ ∧ ∀ i ∈ s, X.1 i.1 = Y.1 i.1) →
      ∀ (a : {i : I // i ≠ i₀}), a ∉ s → ∃ bad : Set ℝ, bad.Countable ∧
        ∀ c : ℝ, c ∉ bad → let ε := Function.update ε₀ a c
          ∀ X Y : Dom, partSum (insert a s) ε X.1 = partSum (insert a s) ε Y.1 →
            X.1 i₀ = Y.1 i₀ ∧ ∀ i ∈ insert a s, X.1 i.1 = Y.1 i.1 := by
    intro s ε₀ hs a ha
    let badPair : Dom × Dom → Set ℝ := fun p ↦
      {c : ℝ | partSum (insert a s) (Function.update ε₀ a c) p.1.1 =
        partSum (insert a s) (Function.update ε₀ a c) p.2.1 ∧ p.1.1 a.1 ≠ p.2.1 a.1}
    have hbadPair_cnt : ∀ p : Dom × Dom, (badPair p).Countable := fun p ↦ by
      by_cases hne : phi a.1 (p.1.1 a.1) = phi a.1 (p.2.1 a.1)
      · have hemp : badPair p = ∅ := by
          ext c; simp only [badPair, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
            not_and, not_not]; exact fun _ ↦ hf a.1 (p.1.2 a.1) (p.2.2 a.1) hne
        rw [hemp]; exact Set.countable_empty
      · obtain ⟨k, hk⟩ := Function.ne_iff.mp hne
        let d : ℝ := phi a.1 (p.1.1 a.1) k - phi a.1 (p.2.1 a.1) k
        have hd : d ≠ 0 := sub_ne_zero.mpr hk
        let c₀ : ℝ := (partSum s ε₀ p.2.1 k - partSum s ε₀ p.1.1 k) / d - 1
        refine (Set.countable_singleton c₀).mono fun c hc ↦ ?_
        simp only [badPair, Set.mem_ofPred_eq] at hc
        have h0 := congrFun hc.1 k
        rw [hps_insert s ε₀ a ha c, hps_insert s ε₀ a ha c] at h0
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0
        have heq_mul : (1 + c) * d = partSum s ε₀ p.2.1 k - partSum s ε₀ p.1.1 k := by
          dsimp [d]; linarith
        have heq_c : 1 + c = (partSum s ε₀ p.2.1 k - partSum s ε₀ p.1.1 k) / d :=
          (eq_div_iff hd).mpr heq_mul
        simp only [Set.mem_singleton_iff, c₀]; linarith
    refine ⟨⋃ p : Dom × Dom, badPair p, Set.countable_iUnion hbadPair_cnt, fun c hc X Y hXY ↦ ?_⟩
    by_cases ha_eq : X.1 a.1 = Y.1 a.1
    · rw [hps_insert s ε₀ a ha c, hps_insert s ε₀ a ha c, ha_eq] at hXY
      obtain ⟨h0, hrest⟩ := hs X Y (add_right_cancel hXY)
      refine ⟨h0, fun i hi ↦ ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact ha_eq
      · exact hrest i hi
    · exact False.elim (hc (Set.mem_iUnion.mpr ⟨(X, Y), hXY, ha_eq⟩))
  have hex_s : ∀ s : Finset {i : I // i ≠ i₀}, ∃ ε₀ : {i : I // i ≠ i₀} → ℝ,
      ∀ X Y : Dom, partSum s ε₀ X.1 = partSum s ε₀ Y.1 →
        X.1 i₀ = Y.1 i₀ ∧ ∀ i ∈ s, X.1 i.1 = Y.1 i.1 := by
    intro s; induction s using Finset.induction_on with
    | empty =>
      refine ⟨0, fun X Y hXY ↦ ⟨?_, fun _ hi ↦ False.elim (Finset.notMem_empty _ hi)⟩⟩
      dsimp [partSum] at hXY; rw [add_zero, add_zero] at hXY
      exact hf i₀ (X.2 i₀) (Y.2 i₀) hXY
    | @insert a s ha ih =>
      obtain ⟨ε₀, hε₀⟩ := ih; obtain ⟨bad, hbad, hgood⟩ := hstep s ε₀ hε₀ a ha
      obtain ⟨c, hc⟩ := exists_notMem_of_countable hbad; exact ⟨Function.update ε₀ a c, hgood c hc⟩
  obtain ⟨i₁, i₂, hi₁₂⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card I)
  have hne_i₀ : ∃ a₀ : {i : I // i ≠ i₀}, True :=
    if h1 : i₁ = i₀ then ⟨⟨i₂, h1 ▸ hi₁₂.symm⟩, trivial⟩ else ⟨⟨i₁, h1⟩, trivial⟩
  obtain ⟨a₀, _⟩ := hne_i₀
  let s₀ : Finset {i : I // i ≠ i₀} := Finset.univ.erase a₀
  obtain ⟨ε₀, hε₀⟩ := hex_s s₀
  obtain ⟨bad, hbad, hgood⟩ := hstep s₀ ε₀ hε₀ a₀ (Finset.notMem_erase a₀ Finset.univ)
  intro hcnt
  have hinj_upd : Function.Injective (Function.update ε₀ a₀) := fun c₁ c₂ hc ↦ by
    simpa using congrFun hc a₀
  have hsub : badᶜ ⊆ (Function.update ε₀ a₀) ⁻¹' {ε : {i : I // i ≠ i₀} → ℝ |
      Set.InjOn (fun X : ∀ i : I, Multiset (χ i) ↦
        ((X i₀).map (f i₀)).sum +
          ∑ i : {i : I // i ≠ i₀}, (1 + ε i) • ((X i.1).map (f i.1)).sum)
        {X | ∀ i, (X i).card ≤ B}} := by
    intro c hc X hX Y hY hXY
    have hins : insert a₀ s₀ = Finset.univ := Finset.insert_erase (Finset.mem_univ a₀)
    obtain ⟨h0, hrest⟩ := hgood c hc ⟨X, hX⟩ ⟨Y, hY⟩ (by rw [hins]; exact hXY)
    funext i; by_cases hi : i = i₀
    · subst hi; exact h0
    · exact hrest ⟨i, hi⟩ (by rw [hins]; exact Finset.mem_univ _)
  exact not_countable_compl_of_countable hbad ((hcnt.preimage hinj_upd).mono hsub)

/-- Infinite-set corollary of `cor_union`: there are infinitely many valid weight tuples `ε`. -/
theorem cor_union_infinite {I : Type*} [Fintype I] [DecidableEq I]
    (hI : 2 ≤ Fintype.card I) (i₀ : I)
    {m : ℕ} {χ : I → Type*} (hχ : ∀ i, Countable (χ i)) (B : ℕ)
    {f : ∀ i : I, χ i → (Fin m → ℝ)}
    (hf : ∀ i, Set.InjOn (fun X : Multiset (χ i) ↦ (X.map (f i)).sum) {X | X.card ≤ B}) :
    {ε : {i : I // i ≠ i₀} → ℝ |
      Set.InjOn (fun X : ∀ i : I, Multiset (χ i) ↦
        ((X i₀).map (f i₀)).sum +
          ∑ i : {i : I // i ≠ i₀}, (1 + ε i) • ((X i.1).map (f i.1)).sum)
        {X | ∀ i, (X i).card ≤ B}}.Infinite :=
  fun hfin ↦ cor_union hI i₀ hχ B hf hfin.countable

/-- Existence form of `cor_union` without requiring `2 ≤ Fintype.card I`. -/
theorem cor_union_exists {I : Type*} [Fintype I] [DecidableEq I] (i₀ : I)
    {m : ℕ} {χ : I → Type*} (hχ : ∀ i, Countable (χ i)) (B : ℕ)
    {f : ∀ i : I, χ i → (Fin m → ℝ)}
    (hf : ∀ i, Set.InjOn (fun X : Multiset (χ i) ↦ (X.map (f i)).sum) {X | X.card ≤ B}) :
    ∃ ε : {i : I // i ≠ i₀} → ℝ,
      Set.InjOn (fun X : ∀ i : I, Multiset (χ i) ↦
        ((X i₀).map (f i₀)).sum +
          ∑ i : {i : I // i ≠ i₀}, (1 + ε i) • ((X i.1).map (f i.1)).sum)
        {X | ∀ i, (X i).card ≤ B} := by
  by_cases hI : 2 ≤ Fintype.card I
  · obtain ⟨ε, hε⟩ := (cor_union_infinite hI i₀ hχ B hf).nonempty; exact ⟨ε, hε⟩
  · have hsub : Subsingleton I := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    refine ⟨fun i ↦ False.elim (i.2 (Subsingleton.elim i.1 i₀)), fun X hX Y hY hXY ↦ ?_⟩
    have hemp : IsEmpty {i : I // i ≠ i₀} := ⟨fun i ↦ i.2 (Subsingleton.elim i.1 i₀)⟩
    dsimp only at hXY
    rw [Finset.univ_eq_empty, Finset.sum_empty, add_zero, Finset.sum_empty, add_zero] at hXY
    have h0 := hf i₀ (hX i₀) (hY i₀) hXY
    funext i; rw [Subsingleton.elim i i₀]; exact h0

private lemma exists_mem_Ioo_notMem_of_countable {D : Set ℝ} (hD : D.Countable) :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, x ∉ D := by
  by_contra! hall
  let φ : ℝ → ℝ := fun x ↦ (1 : ℝ) / 2 + (1 / 2) * (x / (1 + |x|))
  have hmem : ∀ x : ℝ, φ x ∈ Set.Ioo (0 : ℝ) 1 := fun x ↦ by
    have hpos : 0 < 1 + |x| := by linarith [abs_nonneg x]
    have hlo : (-1 : ℝ) < x / (1 + |x|) := (lt_div_iff₀ hpos).mpr (by linarith [neg_abs_le x])
    have hhi : x / (1 + |x|) < 1 := (div_lt_iff₀ hpos).mpr (by linarith [le_abs_self x])
    exact ⟨by dsimp [φ]; linarith, by dsimp [φ]; linarith⟩
  have hinj : Function.Injective φ := fun x y hxy ↦ by
    have hpx : 0 < 1 + |x| := by linarith [abs_nonneg x]
    have hpy : 0 < 1 + |y| := by linarith [abs_nonneg y]
    have hdiv : x / (1 + |x|) = y / (1 + |y|) := by dsimp [φ] at hxy; linarith
    rcases le_or_gt 0 x with hx | hx <;> rcases le_or_gt 0 y with hy | hy
    · rw [abs_of_nonneg hx] at hdiv hpx; rw [abs_of_nonneg hy] at hdiv hpy
      rw [div_eq_div_iff hpx.ne' hpy.ne', mul_add, mul_one, mul_add, mul_one,
        mul_comm y x] at hdiv; linarith
    · exfalso; linarith [div_nonneg hx hpx.le, div_neg_of_neg_of_pos hy hpy]
    · exfalso; linarith [div_neg_of_neg_of_pos hx hpx, div_nonneg hy hpy.le]
    · rw [abs_of_neg hx] at hdiv hpx; rw [abs_of_neg hy] at hdiv hpy
      rw [div_eq_div_iff hpx.ne' hpy.ne', mul_add, mul_one, mul_add, mul_one, mul_neg, mul_neg,
        mul_comm y x] at hdiv; linarith
  exact Cardinal.not_countable_real (((hD.mono hall).preimage hinj).mono fun x _ ↦ hmem x)

private lemma zsqrt2_eq_zero_iff {c d : ℤ} :
    (c : ℝ) + (d : ℝ) * Real.sqrt 2 = 0 ↔ c = 0 ∧ d = 0 := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl⟩; simp⟩
  have hd : d = 0 := by
    by_contra hd0
    refine irrational_sqrt_two ⟨(-c : ℚ) / (d : ℚ), ?_⟩
    rw [Rat.cast_div, Rat.cast_neg, Rat.cast_intCast, Rat.cast_intCast,
      div_eq_iff (Int.cast_ne_zero.mpr hd0)]; linarith
  subst hd; simp only [Int.cast_zero, zero_mul, add_zero, Int.cast_eq_zero] at h; exact ⟨h, rfl⟩

private noncomputable def zsqrt2Bad₁ {m : ℕ} (prev : Fin m → ℝ) : Set ℝ :=
  Set.range fun p : (Fin m → ℤ) × (Fin m → ℤ) × ℤ × ℤ ↦
    -(∑ i : Fin m, ((p.1 i : ℝ) + (p.2.1 i : ℝ) * Real.sqrt 2) * prev i) /
      ((p.2.2.1 : ℝ) + (p.2.2.2 : ℝ) * Real.sqrt 2)

private noncomputable def zsqrt2Bad₂ {m : ℕ} (prev : Fin m → ℝ) : Set ℝ :=
  Set.range fun p : (Fin m × Fin m → ℤ) × (Fin m → ℤ) ↦
    -(∑ ij : Fin m × Fin m, (p.1 ij : ℝ) * (prev ij.1 * prev ij.2)) /
      (∑ i : Fin m, (p.2 i : ℝ) * prev i)

private noncomputable def zsqrt2Next {m : ℕ} (prev : Fin m → ℝ) : ℝ :=
  Classical.choose (exists_mem_Ioo_notMem_of_countable
    ((Set.countable_range _).union (Set.countable_range _) :
      (zsqrt2Bad₁ prev ∪ zsqrt2Bad₂ prev).Countable))

private noncomputable def zsqrt2Seq : ℕ → ℝ :=
  WellFounded.fix Nat.lt_wfRel.wf fun _ rec ↦ zsqrt2Next (fun i ↦ rec i.1 i.2)

private lemma zsqrt2Seq_spec (m : ℕ) :
    zsqrt2Seq m ∈ Set.Ioo (0 : ℝ) 1 ∧
      zsqrt2Seq m ∉ zsqrt2Bad₁ (fun i : Fin m ↦ zsqrt2Seq i.1) ∧
      zsqrt2Seq m ∉ zsqrt2Bad₂ (fun i : Fin m ↦ zsqrt2Seq i.1) := by
  have heq : zsqrt2Seq m = zsqrt2Next (fun i : Fin m ↦ zsqrt2Seq i.1) :=
    WellFounded.fix_eq Nat.lt_wfRel.wf _ m
  obtain ⟨hmem, hnot⟩ := Classical.choose_spec (exists_mem_Ioo_notMem_of_countable
    ((Set.countable_range _).union (Set.countable_range _) :
      (zsqrt2Bad₁ (fun i : Fin m ↦ zsqrt2Seq i.1) ∪
        zsqrt2Bad₂ (fun i : Fin m ↦ zsqrt2Seq i.1)).Countable))
  rw [heq]; exact ⟨hmem, fun h ↦ hnot (Or.inl h), fun h ↦ hnot (Or.inr h)⟩

private lemma zsqrt2Seq_lin_indep_fin :
    ∀ (M : ℕ) (c d : Fin M → ℤ),
      (∑ i : Fin M, ((c i : ℝ) + (d i : ℝ) * Real.sqrt 2) * zsqrt2Seq i.1) = 0 →
      ∀ i : Fin M, c i = 0 ∧ d i = 0
  | 0, _, _, _, i => Fin.elim0 i
  | M + 1, c, d, hsum, i => by
    rw [Fin.sum_univ_castSucc, Fin.val_last] at hsum; simp only [Fin.val_castSucc] at hsum
    have hlast : c (Fin.last M) = 0 ∧ d (Fin.last M) = 0 := by
      by_contra hne; have hden := mt zsqrt2_eq_zero_iff.mp hne
      exact (zsqrt2Seq_spec M).2.1 ⟨(fun j ↦ c j.castSucc, fun j ↦ d j.castSucc,
        c (Fin.last M), d (Fin.last M)), ((eq_div_iff hden).mpr (by linarith)).symm⟩
    rcases hlast with ⟨hcM, hdM⟩
    rw [hcM, hdM] at hsum; simp only [Int.cast_zero, zero_mul, add_zero] at hsum
    exact Fin.lastCases ⟨hcM, hdM⟩
      (zsqrt2Seq_lin_indep_fin M (fun j ↦ c j.castSucc) (fun j ↦ d j.castSucc) hsum) i

private lemma zsqrt2Seq_lin_indep_finset (s : Finset ℕ) (c d : ℕ → ℤ)
    (hsum : (∑ n ∈ s, ((c n : ℝ) + (d n : ℝ) * Real.sqrt 2) * zsqrt2Seq n) = 0) :
    ∀ n ∈ s, c n = 0 ∧ d n = 0 := by
  let M : ℕ := s.sup id + 1
  have hs_lt : ∀ n ∈ s, n < M := fun n hn ↦ Nat.lt_succ_of_le (Finset.le_sup (f := id) hn)
  let c' : Fin M → ℤ := fun i ↦ if i.1 ∈ s then c i.1 else 0
  let d' : Fin M → ℤ := fun i ↦ if i.1 ∈ s then d i.1 else 0
  have hsum' : (∑ i : Fin M, ((c' i : ℝ) + (d' i : ℝ) * Real.sqrt 2) * zsqrt2Seq i.1) = 0 := by
    have hite : ∀ n : ℕ, (((if n ∈ s then c n else 0 : ℤ) : ℝ) +
          ((if n ∈ s then d n else 0 : ℤ) : ℝ) * Real.sqrt 2) * zsqrt2Seq n =
        if n ∈ s then ((c n : ℝ) + (d n : ℝ) * Real.sqrt 2) * zsqrt2Seq n else 0 := fun n ↦ by
      split_ifs <;> simp
    have hfilt : (Finset.range M).filter (· ∈ s) = s := by
      ext n; simp only [Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]; exact hs_lt n
    simp only [c', d', hite]
    rw [Fin.sum_univ_eq_sum_range (fun n ↦ if n ∈ s then
      ((c n : ℝ) + (d n : ℝ) * Real.sqrt 2) * zsqrt2Seq n else 0), ← Finset.sum_filter, hfilt]
    exact hsum
  exact fun n hn ↦ by simpa [c', d', hn] using zsqrt2Seq_lin_indep_fin M c' d' hsum' ⟨n, hs_lt n hn⟩

private lemma zsqrt2Seq_boundary_zero {M : ℕ} (inner : Fin M × Fin M → ℤ) (b : Fin M → ℤ)
    (h : (∑ pq : Fin M × Fin M, (inner pq : ℝ) * (zsqrt2Seq pq.1.1 * zsqrt2Seq pq.2.1)) +
        (∑ i : Fin M, (b i : ℝ) * zsqrt2Seq i.1) * zsqrt2Seq M = 0) :
    ∀ i : Fin M, b i = 0 := by
  by_contra hne; push Not at hne; obtain ⟨i₀, hi₀⟩ := hne
  have hden : (∑ i : Fin M, (b i : ℝ) * zsqrt2Seq i.1) ≠ 0 := fun h0 ↦
    hi₀ (zsqrt2Seq_lin_indep_fin M b 0 (by simpa using h0) i₀).1
  exact (zsqrt2Seq_spec M).2.2 ⟨(inner, b), ((eq_div_iff hden).mpr (by linarith)).symm⟩

private lemma zsqrt2Seq_bilin_indep_fin :
    ∀ (M : ℕ) (w : Fin M × Fin M → ℤ),
      (∀ ij : Fin M × Fin M, ¬ (ij.1.1 % 2 = 0 ∧ ij.2.1 % 2 = 1) → w ij = 0) →
      (∑ ij : Fin M × Fin M, (w ij : ℝ) * (zsqrt2Seq ij.1.1 * zsqrt2Seq ij.2.1)) = 0 →
      ∀ ij : Fin M × Fin M, w ij = 0
  | 0, _, _, _, ij => Fin.elim0 ij.1
  | M + 1, w, hw, hsum, ij => by
    have hw_ll : w (Fin.last M, Fin.last M) = 0 := hw _ (by simp [Fin.val_last])
    let inner : Fin M × Fin M → ℤ := fun pq ↦ w (pq.1.castSucc, pq.2.castSucc)
    have hsplit : (∑ pq : Fin (M + 1) × Fin (M + 1),
          (w pq : ℝ) * (zsqrt2Seq pq.1.1 * zsqrt2Seq pq.2.1)) =
        (∑ pq : Fin M × Fin M, (inner pq : ℝ) * (zsqrt2Seq pq.1.1 * zsqrt2Seq pq.2.1)) +
        (∑ i : Fin M, (w (i.castSucc, Fin.last M) : ℝ) * zsqrt2Seq i.1) * zsqrt2Seq M +
        (∑ j : Fin M, (w (Fin.last M, j.castSucc) : ℝ) * zsqrt2Seq j.1) * zsqrt2Seq M := by
      simp only [Fintype.sum_prod_type, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last,
        hw_ll, Int.cast_zero, zero_mul, add_zero, Finset.sum_add_distrib, Finset.sum_mul, inner]
      have hleft : (∑ i : Fin M,
            (w (i.castSucc, Fin.last M) : ℝ) * (zsqrt2Seq i.1 * zsqrt2Seq M)) =
          ∑ i : Fin M, (w (i.castSucc, Fin.last M) : ℝ) * zsqrt2Seq i.1 * zsqrt2Seq M :=
        Finset.sum_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm
      have hright : (∑ j : Fin M,
            (w (Fin.last M, j.castSucc) : ℝ) * (zsqrt2Seq M * zsqrt2Seq j.1)) =
          ∑ j : Fin M, (w (Fin.last M, j.castSucc) : ℝ) * zsqrt2Seq j.1 * zsqrt2Seq M :=
        Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm (zsqrt2Seq M) (zsqrt2Seq j.1), ← mul_assoc]
      rw [hleft, hright]; abel
    rw [hsplit] at hsum
    have hbnd : (∀ i : Fin M, w (i.castSucc, Fin.last M) = 0) ∧
        (∀ j : Fin M, w (Fin.last M, j.castSucc) = 0) := by
      rcases Nat.mod_two_eq_zero_or_one M with hM | hM
      · have hb₁ : ∀ i : Fin M, w (i.castSucc, Fin.last M) = 0 := fun _ ↦
          hw _ (by simp [Fin.val_last, hM])
        simp only [hb₁, Int.cast_zero, zero_mul, Finset.sum_const_zero, add_zero] at hsum
        exact ⟨hb₁, zsqrt2Seq_boundary_zero inner (fun j ↦ w (Fin.last M, j.castSucc)) hsum⟩
      · have hb₂ : ∀ j : Fin M, w (Fin.last M, j.castSucc) = 0 := fun _ ↦
          hw _ (by simp [Fin.val_last, hM])
        simp only [hb₂, Int.cast_zero, zero_mul, Finset.sum_const_zero, add_zero] at hsum
        exact ⟨zsqrt2Seq_boundary_zero inner (fun i ↦ w (i.castSucc, Fin.last M)) hsum, hb₂⟩
    rcases hbnd with ⟨hb₁, hb₂⟩
    simp only [hb₁, hb₂, Int.cast_zero, zero_mul, Finset.sum_const_zero, add_zero] at hsum
    have hinner := zsqrt2Seq_bilin_indep_fin M inner
      (fun pq hpq ↦ hw (pq.1.castSucc, pq.2.castSucc) (by simpa using hpq)) hsum
    rcases ij with ⟨u, v⟩; exact Fin.lastCases (Fin.lastCases hw_ll (fun j ↦ hb₂ j) v)
      (fun i ↦ Fin.lastCases (hb₁ i) (fun j ↦ hinner (i, j)) v) u

private lemma zsqrt2Seq_bilin_indep_finset (s : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℤ)
    (hsum : (∑ p ∈ s, (c p : ℝ) * (zsqrt2Seq (2 * p.1) * zsqrt2Seq (2 * p.2 + 1))) = 0) :
    ∀ p ∈ s, c p = 0 := by
  let M : ℕ := s.sup (fun p ↦ max (2 * p.1) (2 * p.2 + 1)) + 1
  have hp₁ : ∀ p ∈ s, 2 * p.1 < M := fun p hp ↦ by
    have := Finset.le_sup (f := fun q : ℕ × ℕ ↦ max (2 * q.1) (2 * q.2 + 1)) hp; omega
  have hp₂ : ∀ p ∈ s, 2 * p.2 + 1 < M := fun p hp ↦ by
    have := Finset.le_sup (f := fun q : ℕ × ℕ ↦ max (2 * q.1) (2 * q.2 + 1)) hp; omega
  let P : Fin M × Fin M → Prop := fun ij ↦
    ij.1.1 % 2 = 0 ∧ ij.2.1 % 2 = 1 ∧ (ij.1.1 / 2, ij.2.1 / 2) ∈ s
  classical
  let w : Fin M × Fin M → ℤ := fun ij ↦ if P ij then c (ij.1.1 / 2, ij.2.1 / 2) else 0
  have hw_par : ∀ ij : Fin M × Fin M, ¬ (ij.1.1 % 2 = 0 ∧ ij.2.1 % 2 = 1) → w ij = 0 :=
    fun ij hij ↦ by have hnP : ¬ P ij := fun hP ↦ hij ⟨hP.1, hP.2.1⟩; simp [w, hnP]
  have hP_mk : ∀ p (hp : p ∈ s), P (⟨2 * p.1, hp₁ p hp⟩, ⟨2 * p.2 + 1, hp₂ p hp⟩) :=
    fun p hp ↦ ⟨by dsimp; omega, by dsimp; omega, by
      simpa [(by omega : 2 * p.1 / 2 = p.1), (by omega : (2 * p.2 + 1) / 2 = p.2)] using hp⟩
  have hsum' : (∑ ij : Fin M × Fin M, (w ij : ℝ) * (zsqrt2Seq ij.1.1 * zsqrt2Seq ij.2.1)) = 0 := by
    have hite : ∀ ij : Fin M × Fin M, (w ij : ℝ) * (zsqrt2Seq ij.1.1 * zsqrt2Seq ij.2.1) =
        if P ij then (c (ij.1.1 / 2, ij.2.1 / 2) : ℝ) * (zsqrt2Seq ij.1.1 * zsqrt2Seq ij.2.1)
        else 0 := fun ij ↦ by dsimp [w]; split_ifs <;> simp
    simp only [hite, ← Finset.sum_filter]; rw [← hsum]
    refine Finset.sum_bij' (fun ij _ ↦ (ij.1.1 / 2, ij.2.1 / 2))
      (fun p hp ↦ (⟨2 * p.1, hp₁ p hp⟩, ⟨2 * p.2 + 1, hp₂ p hp⟩))
      (fun ij hij ↦ (Finset.mem_filter.mp hij).2.2.2)
      (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP_mk p hp⟩) ?_ ?_ ?_
    · intro ij hij; rcases (Finset.mem_filter.mp hij).2 with ⟨_, _, _⟩; ext <;> dsimp <;> omega
    · intro p _; ext <;> dsimp <;> omega
    · intro ij hij; rcases (Finset.mem_filter.mp hij).2 with ⟨_, _, _⟩
      rw [(by omega : 2 * (ij.1.1 / 2) = ij.1.1), (by omega : 2 * (ij.2.1 / 2) + 1 = ij.2.1)]
  intro p hp
  simpa [w, hP_mk p hp, (by omega : 2 * p.1 / 2 = p.1), (by omega : (2 * p.2 + 1) / 2 = p.2)]
    using zsqrt2Seq_bilin_indep_fin M w hw_par hsum' (⟨2 * p.1, hp₁ p hp⟩, ⟨2 * p.2 + 1, hp₂ p hp⟩)

private lemma multiset_sum_map_eq_sum_count {α : Type*} [DecidableEq α] (M : Multiset α)
    (S : Finset α) (hS : ∀ x ∈ M, x ∈ S) (f : α → ℝ) :
    (M.map f).sum = ∑ x ∈ S, (M.count x : ℝ) * f x := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
    have ha : a ∈ S := hS a (Multiset.mem_cons_self a M)
    rw [Multiset.map_cons, Multiset.sum_cons, ih (fun x hx ↦ hS x (Multiset.mem_cons_of_mem hx)),
      ← Finset.add_sum_erase _ _ ha,
      ← Finset.add_sum_erase S (fun x ↦ ((a ::ₘ M).count x : ℝ) * f x) ha]
    have hrest : ∑ x ∈ S.erase a, ((a ::ₘ M).count x : ℝ) * f x =
        ∑ x ∈ S.erase a, (M.count x : ℝ) * f x :=
      Finset.sum_congr rfl fun x hx ↦ by rw [Multiset.count_cons_of_ne (Finset.ne_of_mem_erase hx)]
    rw [hrest, Multiset.count_cons_self, Nat.cast_add, Nat.cast_one]; linarith

private lemma multiset_eq_of_sum_map_eq {α : Type*} {ψ : α → ℝ}
    (hind : ∀ (s : Finset α) (c : α → ℤ), (∑ x ∈ s, (c x : ℝ) * ψ x) = 0 → ∀ x ∈ s, c x = 0)
    {M₁ M₂ : Multiset α} (h : (M₁.map ψ).sum = (M₂.map ψ).sum) : M₁ = M₂ := by
  classical
  let S : Finset α := M₁.toFinset ∪ M₂.toFinset
  rw [multiset_sum_map_eq_sum_count M₁ S (fun x hx ↦ by simp [S, hx]) ψ,
    multiset_sum_map_eq_sum_count M₂ S (fun x hx ↦ by simp [S, hx]) ψ] at h
  have h0 : (∑ x ∈ S, (((M₁.count x : ℤ) - (M₂.count x : ℤ) : ℤ) : ℝ) * ψ x) = 0 := by
    have hsub := sub_eq_zero.mpr h; rw [← Finset.sum_sub_distrib] at hsub
    exact Eq.trans (Finset.sum_congr rfl fun _ _ ↦ by push_cast; linarith) hsub
  ext x; by_cases hx : x ∈ S
  · have hc := hind S (fun y ↦ (M₁.count y : ℤ) - (M₂.count y : ℤ)) h0 x hx; omega
  · simp only [S, Finset.mem_union, Multiset.mem_toFinset, not_or] at hx
    rw [Multiset.count_eq_zero.mpr hx.1, Multiset.count_eq_zero.mpr hx.2]

/-- Strong-recursion construction of a sequence `g : ℕ → ℝ` in `(0, 1)` that is `ℤ[√2]`-linearly
independent and whose even-odd products `g (2 * a) * g (2 * b + 1)` are `ℤ`-linearly independent,
yielding unbounded-size multiset-sum injectivity for `1-WL`/`GIN`, `2-FWL`/`PPGN`, and set
encoders over countable universes. -/
theorem exists_zsqrt2_bilinear_indep_seq :
    ∃ g : ℕ → ℝ,
      (∀ n, g n ∈ Set.Ioo (0 : ℝ) 1) ∧
      Function.Injective g ∧
      (∀ M₁ M₂ : Multiset ℕ, (M₁.map g).sum = (M₂.map g).sum ↔ M₁ = M₂) ∧
      (∀ (a₁ a₂ : ℕ) (M₁ M₂ : Multiset ℕ),
        (1 + Real.sqrt 2) * g a₁ + (M₁.map g).sum =
          (1 + Real.sqrt 2) * g a₂ + (M₂.map g).sum →
        a₁ = a₂ ∧ M₁ = M₂) ∧
      (∀ (a : ℕ) (M₁ M₂ : Multiset ℕ),
        (1 + Real.sqrt 2) * g a + (M₁.map g).sum ≠ (M₂.map g).sum) ∧
      (∀ M₁ M₂ : Multiset (ℕ × ℕ),
        (M₁.map (fun p ↦ g (2 * p.1) * g (2 * p.2 + 1))).sum =
          (M₂.map (fun p ↦ g (2 * p.1) * g (2 * p.2 + 1))).sum ↔ M₁ = M₂) := by
  classical
  have hmsum : ∀ M₁ M₂ : Multiset ℕ,
      (M₁.map zsqrt2Seq).sum = (M₂.map zsqrt2Seq).sum ↔ M₁ = M₂ := fun M₁ M₂ ↦
    ⟨multiset_eq_of_sum_map_eq (fun s c hs n hn ↦
      (zsqrt2Seq_lin_indep_finset s c 0 (by simpa using hs) n hn).1), by rintro rfl; rfl⟩
  let optTerm : Option ℕ → ℝ | none => 0 | some a => (1 + Real.sqrt 2) * zsqrt2Seq a
  let optInd : Option ℕ → ℕ → ℤ | none, _ => 0 | some a, n => if n = a then 1 else 0
  let optSet : Option ℕ → Finset ℕ | none => ∅ | some a => {a}
  have hopt_inj : ∀ {o₁ o₂ : Option ℕ} {M₁ M₂ : Multiset ℕ},
      optTerm o₁ + (M₁.map zsqrt2Seq).sum = optTerm o₂ + (M₂.map zsqrt2Seq).sum → o₁ = o₂ := by
    intro o₁ o₂ M₁ M₂ h; let S : Finset ℕ := optSet o₁ ∪ optSet o₂ ∪ M₁.toFinset ∪ M₂.toFinset
    have hopt : ∀ o : Option ℕ, optSet o ⊆ S → optTerm o = ∑ n ∈ S,
        ((optInd o n : ℝ) + (optInd o n : ℝ) * Real.sqrt 2) * zsqrt2Seq n := by
      rintro (_ | a) ho
      · simp [optTerm, optInd]
      · rw [← Finset.add_sum_erase S _ (ho (Finset.mem_singleton_self a))]
        have hr : ∑ n ∈ S.erase a, ((optInd (some a) n : ℝ) +
            (optInd (some a) n : ℝ) * Real.sqrt 2) * zsqrt2Seq n = 0 :=
          Finset.sum_eq_zero fun n hn ↦ by simp [optInd, Finset.ne_of_mem_erase hn]
        rw [hr, add_zero]; simp [optTerm, optInd]
    let c : ℕ → ℤ := fun n ↦ optInd o₁ n - optInd o₂ n + (M₁.count n : ℤ) - (M₂.count n : ℤ)
    let d : ℕ → ℤ := fun n ↦ optInd o₁ n - optInd o₂ n
    have h0 : (∑ n ∈ S, ((c n : ℝ) + (d n : ℝ) * Real.sqrt 2) * zsqrt2Seq n) = 0 := by
      have hsub := sub_eq_zero.mpr h
      rw [hopt o₁ (fun x hx ↦ by simp [S, hx]), hopt o₂ (fun x hx ↦ by simp [S, hx]),
        multiset_sum_map_eq_sum_count M₁ S (fun x hx ↦ by simp [S, hx]) zsqrt2Seq,
        multiset_sum_map_eq_sum_count M₂ S (fun x hx ↦ by simp [S, hx]) zsqrt2Seq,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib] at hsub
      exact Eq.trans (Finset.sum_congr rfl fun _ _ ↦ by dsimp [c, d]; push_cast; linarith) hsub
    rcases o₁ with _ | a <;> rcases o₂ with _ | b
    · rfl
    · have hd := (zsqrt2Seq_lin_indep_finset S c d h0 b (by simp [S, optSet])).2
      simp [d, optInd] at hd
    · have hd := (zsqrt2Seq_lin_indep_finset S c d h0 a (by simp [S, optSet])).2
      simp [d, optInd] at hd
    · have hd := (zsqrt2Seq_lin_indep_finset S c d h0 a (by simp [S, optSet])).2
      by_contra hne; simp [d, optInd, show a ≠ b from fun hab ↦ hne (congrArg some hab)] at hd
  refine ⟨zsqrt2Seq, fun n ↦ (zsqrt2Seq_spec n).1,
    fun m n hmn ↦ Multiset.singleton_inj.mp ((hmsum {m} {n}).mp (by simp [hmn])), hmsum, ?_, ?_,
    fun M₁ M₂ ↦ ⟨multiset_eq_of_sum_map_eq zsqrt2Seq_bilin_indep_finset, by rintro rfl; rfl⟩⟩
  · intro a₁ a₂ M₁ M₂ h
    obtain rfl : a₁ = a₂ := Option.some.inj (hopt_inj (o₁ := some a₁) (o₂ := some a₂) h)
    exact ⟨rfl, (hmsum M₁ M₂).mp (add_left_cancel h)⟩
  · exact fun a M₁ M₂ h ↦
      nomatch (hopt_inj (o₁ := some a) (o₂ := none) (by simpa [optTerm] using h))

/-- Unbounded-size joint multiset-sum injective encoding for a finite family of countable spaces
into `ℝ^m` (`m ≥ 1`). -/
theorem exists_unbounded_multiset_sum_injective {I : Type*} [Fintype I]
    {m : ℕ} (hm : 1 ≤ m) {χ : I → Type*} (hχ : ∀ i, Countable (χ i)) :
    ∃ f : ∀ i : I, χ i → (Fin m → ℝ),
      Function.Injective (fun X : ∀ i : I, Multiset (χ i) ↦ ∑ i : I, ((X i).map (f i)).sum) := by
  obtain ⟨g, -, -, hg_sum, -, -, -⟩ := exists_zsqrt2_bilinear_indep_seq
  obtain ⟨f, hf⟩ := exists_joint_multiset_sum_injOn hm hχ g Set.univ
    (fun M₁ _ M₂ _ h ↦ (hg_sum M₁ M₂).mp h) Set.univ (fun _ _ _ ↦ trivial)
  exact ⟨f, Set.injOn_univ.mp hf⟩

end MultisetIntegration

/-! ### Section 2: Boundary Counterexamples for Section 6.1 Statements -/

section SectionSixOneCounterexamples

/-- Counterexample to unguarded `lem:empty_intersection` when `|I| = 1`: for `I = Fin 1`,
`m = 1`, and the nonempty countable feature space `{x : Fin 1 → ℝ // x = 0}`, every family
`f : ∀ i : Fin 1, χ i → (Fin 1 → ℝ)` has nonempty intersection of ranges. -/
theorem lem_empty_intersection_counterexample_card_one :
    let χ : Fin 1 → Type := fun _ ↦ {x : Fin 1 → ℝ // x = 0}
    ∀ f : ∀ i : Fin 1, χ i → (Fin 1 → ℝ),
      (⋂ i : Fin 1, Set.range (f i)) ≠ ∅ := by
  intro χ f hemp
  let x₀ : χ 0 := ⟨0, rfl⟩
  have hmem : f 0 x₀ ∈ ⋂ i : Fin 1, Set.range (f i) :=
    Set.mem_iInter.mpr fun i ↦ by rw [Subsingleton.elim i 0]; exact ⟨x₀, rfl⟩
  rw [hemp] at hmem
  exact Set.notMem_empty _ hmem

/-- Boundary witness justifying the `1 ≤ m` guard (encoding `m ∈ ℕ_{>0}` in Lean's `0`-based `ℕ`)
in `lem_empty_intersection`: for `I = Fin 2`, `m = 0`, and the nonempty countable feature spaces
`{x : Fin 1 → ℝ // x = 0}`, every family `f : ∀ i : Fin 2, χ i → (Fin 0 → ℝ)` has nonempty
intersection of ranges. -/
theorem lem_empty_intersection_counterexample_dim_zero :
    let χ : Fin 2 → Type := fun _ ↦ {x : Fin 1 → ℝ // x = 0}
    ∀ f : ∀ i : Fin 2, χ i → (Fin 0 → ℝ),
      (⋂ i : Fin 2, Set.range (f i)) ≠ ∅ := by
  intro χ f hemp
  let x₀ : ∀ i : Fin 2, χ i := fun _ ↦ ⟨0, rfl⟩
  have hmem : f 0 (x₀ 0) ∈ ⋂ i : Fin 2, Set.range (f i) :=
    Set.mem_iInter.mpr fun i ↦ ⟨x₀ i, Subsingleton.elim _ _⟩
  rw [hemp] at hmem
  exact Set.notMem_empty _ hmem

/-- Counterexample to `prop:union` at dimension `m = 0`: for `I = Fin 2`, `m = 0`, `B = 1`, and
countable feature spaces `{x : Fin 1 → ℝ // x = 0}`, no family `f : ∀ i : Fin 2, χ i → (Fin 0 → ℝ)`
can make the combined multiset sum injective on multisets of size `≤ 1`. -/
theorem prop_union_counterexample_dim_zero :
    let χ : Fin 2 → Type := fun _ ↦ {x : Fin 1 → ℝ // x = 0}
    ∀ f : ∀ i : Fin 2, χ i → (Fin 0 → ℝ),
      ¬ Set.InjOn (fun X : ∀ i : Fin 2, Multiset (χ i) ↦ ∑ i : Fin 2, ((X i).map (f i)).sum)
        {X | ∀ i, (X i).card ≤ 1} := by
  intro χ f hinj
  let X : ∀ i : Fin 2, Multiset (χ i) := fun _ ↦ 0
  let Y : ∀ i : Fin 2, Multiset (χ i) := fun i ↦ if i = 0 then {⟨0, rfl⟩} else 0
  have hX : X ∈ {Z : ∀ i : Fin 2, Multiset (χ i) | ∀ i, (Z i).card ≤ 1} := fun _ ↦ by simp [X]
  have hY : Y ∈ {Z : ∀ i : Fin 2, Multiset (χ i) | ∀ i, (Z i).card ≤ 1} := fun i ↦ by
    dsimp [Y]; split_ifs <;> simp
  have hXY : X = Y := hinj hX hY (Subsingleton.elim _ _)
  have h0 := congrArg Multiset.card (congrFun hXY 0)
  simp [X, Y] at h0

/-- Counterexample to `cor:union` when `|I| = 1`: the translation-parameter space
`{i : Fin 1 // i ≠ 0} → ℝ` is a subsingleton, so the set of valid parameter tuples is not
infinite. -/
theorem cor_union_counterexample_card_one :
    let χ : Fin 1 → Type := fun _ ↦ {x : Fin 1 → ℝ // x = 0}
    let f : ∀ i : Fin 1, χ i → (Fin 1 → ℝ) := fun _ x _ ↦ x.1 0
    ¬ {ε : {i : Fin 1 // i ≠ 0} → ℝ |
      Set.InjOn (fun X : ∀ i : Fin 1, Multiset (χ i) ↦
        ((X 0).map (f 0)).sum +
          ∑ i : {i : Fin 1 // i ≠ 0}, (1 + ε i) • ((X i.1).map (f i.1)).sum)
        {X | ∀ i, (X i).card ≤ 1}}.Infinite := by
  intro χ f hinf
  have hemp : IsEmpty {i : Fin 1 // i ≠ 0} := ⟨fun i ↦ i.2 (Subsingleton.elim i.1 0)⟩
  exact Set.not_infinite.mpr (Set.toFinite _) hinf

/-- Counterexample to `cor:union` without per-component multiset-sum injectivity: even when
`|I| = 2`, `m = 1`, `B = 2`, `χ i = {0, 1, 2} ⊆ ℝ` is countable and contains `0`, and each
`f i : χ i → (Fin 1 → ℝ)` is elementwise injective, NO scalar `ε` makes the combined weighted
sum injective on multisets of size `≤ 2` (witnessed by `({0, 2}, ∅)` vs `({1, 1}, ∅)`). -/
theorem cor_union_counterexample_inj_elem :
    let χ : Fin 2 → Type := fun _ ↦ {x : Fin 1 → ℝ // x 0 = 0 ∨ x 0 = 1 ∨ x 0 = 2}
    let f : ∀ i : Fin 2, χ i → (Fin 1 → ℝ) := fun _ x _ ↦ x.1 0
    (∀ i, Countable (χ i)) ∧
    (∀ i, Function.Injective (f i)) ∧
    ∀ ε : {i : Fin 2 // i ≠ 0} → ℝ,
      ¬ Set.InjOn (fun X : ∀ i : Fin 2, Multiset (χ i) ↦
        ((X 0).map (f 0)).sum +
          ∑ i : {i : Fin 2 // i ≠ 0}, (1 + ε i) • ((X i.1).map (f i.1)).sum)
        {X | ∀ i, (X i).card ≤ 2} := by
  classical
  intro χ f
  refine ⟨fun i ↦ ?_, fun i x y hxy ↦ Subtype.ext (funext fun j ↦ ?_), fun ε hinj ↦ ?_⟩
  · have hfin : Finite (χ i) := Finite.of_injective
      (fun x : χ i ↦ if x.1 0 = 0 then (0 : Fin 3) else if x.1 0 = 1 then 1 else 2)
      (fun x y hxy ↦ by
        have h0 : x.1 0 = y.1 0 := by
          rcases x.2 with hx | hx | hx <;> rcases y.2 with hy | hy | hy <;> simp_all
        exact Subtype.ext (funext fun j ↦ by fin_cases j; exact h0))
    exact Finite.to_countable
  · fin_cases j; exact congrFun hxy 0
  · let c₀ : χ 0 := ⟨fun _ ↦ 0, Or.inl rfl⟩
    let c₁ : χ 0 := ⟨fun _ ↦ 1, Or.inr (Or.inl rfl)⟩
    let c₂ : χ 0 := ⟨fun _ ↦ 2, Or.inr (Or.inr rfl)⟩
    let X : ∀ i : Fin 2, Multiset (χ i) := fun i ↦ if i = 0 then c₀ ::ₘ c₂ ::ₘ 0 else 0
    let Y : ∀ i : Fin 2, Multiset (χ i) := fun i ↦ if i = 0 then c₁ ::ₘ c₁ ::ₘ 0 else 0
    have hX : X ∈ {Z : ∀ i : Fin 2, Multiset (χ i) | ∀ i, (Z i).card ≤ 2} := fun i ↦ by
      dsimp [X]; split_ifs <;> simp
    have hY : Y ∈ {Z : ∀ i : Fin 2, Multiset (χ i) | ∀ i, (Z i).card ≤ 2} := fun i ↦ by
      dsimp [Y]; split_ifs <;> simp
    have hsum : ((X 0).map (f 0)).sum +
          ∑ i : {i : Fin 2 // i ≠ 0}, (1 + ε i) • ((X i.1).map (f i.1)).sum =
        ((Y 0).map (f 0)).sum +
          ∑ i : {i : Fin 2 // i ≠ 0}, (1 + ε i) • ((Y i.1).map (f i.1)).sum := by
      ext j; fin_cases j
      have hrestX : ∑ i : {i : Fin 2 // i ≠ 0}, (1 + ε i) • ((X i.1).map (f i.1)).sum = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by simp [X, i.2]
      have hrestY : ∑ i : {i : Fin 2 // i ≠ 0}, (1 + ε i) • ((Y i.1).map (f i.1)).sum = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by simp [Y, i.2]
      rw [hrestX, hrestY, add_zero, add_zero]
      simp [X, Y, f, c₀, c₁, c₂]; norm_num
    have hXY : X = Y := hinj hX hY hsum
    have hcnt := congrArg (Multiset.count c₀) (congrFun hXY 0)
    have hc₀₁ : c₀ ≠ c₁ := fun h ↦ by
      have := congrFun (congrArg Subtype.val h) 0; norm_num [c₀, c₁] at this
    simp [X, Y, hc₀₁] at hcnt

end SectionSixOneCounterexamples

end Papers.arxiv_2412_17468
