module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pranjal Jain, Shuo Li, "On the Partial Sum
   of Subword-Counting Sequences", arXiv:2411.09819 (v1), https://arxiv.org/abs/2411.09819.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_09819.Cycles
public import Papers.arxiv_2411_09819.Eigenvalues
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort

/-!
# Two-Run Words and Their Cancellation Properties

This module formalizes Section 6 (Part 2: two-run words) of `arXiv:2411.09819`: the XOR direct
sum identity for constant words, the orbit prefix lemma for two-run words
`a^j \overline{a}^k`, and *Property Q* and *Property P* for all two-run
words with `j, k ≥ 1`.

## Main declarations

- `Papers.arxiv_2411_09819.jSub`, `Papers.arxiv_2411_09819.jSub_injective`,
  `Papers.arxiv_2411_09819.exists_strictMono_binary_exp`: subset sums of binary exponents.
- `Papers.arxiv_2411_09819.finsetWordXor`, `Papers.arxiv_2411_09819.S_constWord_jSub_unitLast`,
  `Papers.arxiv_2411_09819.direct_sum_constWord`: equation `\label{claim-I}` and Lemma
  `\label{direct-sum}`.
- `Papers.arxiv_2411_09819.twoRunsWord`, `Papers.arxiv_2411_09819.concat`,
  `Papers.arxiv_2411_09819.zeroPad`: two-run word constructions and block concatenation.
- `Papers.arxiv_2411_09819.S_iterate_twoRunsWord_same`,
  `Papers.arxiv_2411_09819.S_twoRunsWord_not`, `Papers.arxiv_2411_09819.exists_step_flip`,
  `Papers.arxiv_2411_09819.general_exists_prefix_one_zeros`: action identities and Lemma
  `\label{general}`.
- `Papers.arxiv_2411_09819.two_runs_propertyQ`,
  `Papers.arxiv_2411_09819.two_runs_propertyP`,
  `Papers.arxiv_2411_09819.errata_two_runs_step_iii_counterexample`: Theorem `\label{two-runs}`
  and compiling counterexample to step (iii) of its compiled proof.

## Source correspondence

Formalizes lines 1105–1195 of `subwords-counting.tex` under
standard Lean axioms.

## Formalization Notes

In the proof of `\label{two-runs}` (line 1191 of `subwords-counting.tex`), condition (iii) writes
`S_{\overline{a}}(w)(u') = u'` for `u' ∈ \mathcal{O}_w(0^j u)` with prefix `10^{j-1}`. That
equation fails in general (for example, `w = 011`, `u = 01`, `0^j u = 001`, where no
`u' ∈ \mathcal{O}_{011}(001)` is fixed by `S_1(011)`), and `\overline{a} ≠ w_1` prevents
applying the spectral criterion to `S_{\overline{a}}(w)`. The correct fixed-point condition is
`S_a(w)(u') = u'`, with `b = a = w_1`, which holds for every word with prefix `10^{j-1}` and
yields a singleton cycle of `S_a(w)` containing one word starting with `1`.
-/

namespace Papers.arxiv_2411_09819

public section

/-! ### Binary subset sums and `Finset` XOR folds -/

/-- Subset sum `j_I = ∑_{i ∈ I} 2^{p_i}` associated with binary exponents `p : Fin r → ℕ`. -/
def jSub {r : ℕ} (p : Fin r → ℕ) (I : Finset (Fin r)) : ℕ :=
  ∑ i ∈ I, 2 ^ p i

lemma jSub_def {r : ℕ} (p : Fin r → ℕ) (I : Finset (Fin r)) :
    jSub p I = ∑ i ∈ I, 2 ^ p i := by rfl

@[simp]
lemma jSub_empty {r : ℕ} (p : Fin r → ℕ) : jSub p ∅ = 0 := by
  simp [jSub_def]

lemma jSub_insert {r : ℕ} (p : Fin r → ℕ) {x : Fin r} {I : Finset (Fin r)} (hx : x ∉ I) :
    jSub p (insert x I) = 2 ^ p x + jSub p I := by
  rw [jSub_def, Finset.sum_insert hx, ← jSub_def]

private lemma sum_range_pow_two_lt (n : ℕ) : ∑ m ∈ Finset.range n, 2 ^ m < 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ, mul_two]
    omega

private lemma jSub_filter_lt_of_mem_sdiff {r : ℕ} {p : Fin r → ℕ} (hp : StrictMono p)
    {J₁ J₂ : Finset (Fin r)} {k : Fin r} (hk₁ : k ∈ J₁)
    (hupper : ∀ i ∈ J₂, i ≤ k → i < k) :
    ∑ i ∈ J₂.filter (· ≤ k), 2 ^ p i < ∑ i ∈ J₁.filter (· ≤ k), 2 ^ p i := by
  have himg :
      ∑ i ∈ J₂.filter (· ≤ k), 2 ^ p i = ∑ m ∈ (J₂.filter (· ≤ k)).image p, 2 ^ m :=
    (Finset.sum_image (f := fun m ↦ 2 ^ m) fun x _ y _ hxy ↦ hp.injective hxy).symm
  have hsub : (J₂.filter (· ≤ k)).image p ⊆ Finset.range (p k) := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨i, hi, rfl⟩
    rw [Finset.mem_filter] at hi
    exact Finset.mem_range.mpr (hp (hupper i hi.1 hi.2))
  have hlt1 : ∑ m ∈ (J₂.filter (· ≤ k)).image p, 2 ^ m < 2 ^ p k :=
    lt_of_le_of_lt
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.zero_le _)
      (sum_range_pow_two_lt (p k))
  have hle2 : 2 ^ p k ≤ ∑ i ∈ J₁.filter (· ≤ k), 2 ^ p i :=
    Finset.single_le_sum (f := fun i ↦ 2 ^ p i) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_filter.mpr ⟨hk₁, le_rfl⟩)
  rw [himg]
  exact lt_of_lt_of_le hlt1 hle2

/-- Binary subset sums with strictly increasing exponents are injective on subsets. -/
theorem jSub_injective {r : ℕ} {p : Fin r → ℕ} (hp : StrictMono p) :
    Function.Injective (jSub p) := by
  intro J₁ J₂ heq
  by_contra hne
  let s : Finset (Fin r) := (J₁ \ J₂) ∪ (J₂ \ J₁)
  have hs : s.Nonempty := by
    by_contra hnot
    rw [Finset.not_nonempty_iff_eq_empty] at hnot
    have h12 : J₁ ⊆ J₂ := Finset.sdiff_eq_empty_iff_subset.mp
      (Finset.union_eq_empty.mp hnot).1
    have h21 : J₂ ⊆ J₁ := Finset.sdiff_eq_empty_iff_subset.mp
      (Finset.union_eq_empty.mp hnot).2
    exact hne (Finset.Subset.antisymm h12 h21)
  let k : Fin r := s.max' hs
  have hgt : ∀ i : Fin r, k < i → (i ∈ J₁ ↔ i ∈ J₂) := by
    intro i hi
    have hnotin : i ∉ s := fun his ↦ absurd (Finset.le_max' s i his) (not_le_of_gt hi)
    simp only [s, Finset.mem_union, Finset.mem_sdiff, not_or, not_and, not_not] at hnotin
    exact ⟨hnotin.1, hnotin.2⟩
  have hhigh :
      ∑ i ∈ J₁.filter (fun i ↦ ¬ i ≤ k), 2 ^ p i =
        ∑ i ∈ J₂.filter (fun i ↦ ¬ i ≤ k), 2 ^ p i := by
    congr 1
    ext i
    simp only [Finset.mem_filter, not_le]
    constructor
    · rintro ⟨hi1, hki⟩; exact ⟨(hgt i hki).mp hi1, hki⟩
    · rintro ⟨hi2, hki⟩; exact ⟨(hgt i hki).mpr hi2, hki⟩
  have hsplit₁ :
      (∑ i ∈ J₁.filter (· ≤ k), 2 ^ p i) + ∑ i ∈ J₁.filter (fun i ↦ ¬ i ≤ k), 2 ^ p i =
        jSub p J₁ :=
    Finset.sum_filter_add_sum_filter_not J₁ (· ≤ k) (fun i ↦ 2 ^ p i)
  have hsplit₂ :
      (∑ i ∈ J₂.filter (· ≤ k), 2 ^ p i) + ∑ i ∈ J₂.filter (fun i ↦ ¬ i ≤ k), 2 ^ p i =
        jSub p J₂ :=
    Finset.sum_filter_add_sum_filter_not J₂ (· ≤ k) (fun i ↦ 2 ^ p i)
  have hlow :
      ∑ i ∈ J₁.filter (· ≤ k), 2 ^ p i = ∑ i ∈ J₂.filter (· ≤ k), 2 ^ p i := by
    omega
  rcases Finset.mem_union.mp (Finset.max'_mem s hs) with hk1 | hk2
  · rcases Finset.mem_sdiff.mp hk1 with ⟨hk₁, hk₂⟩
    have hlt := jSub_filter_lt_of_mem_sdiff hp hk₁ fun i hi hle ↦
      lt_of_le_of_ne hle fun heq_i ↦ hk₂ (heq_i ▸ hi)
    exact absurd hlow (ne_of_gt hlt)
  · rcases Finset.mem_sdiff.mp hk2 with ⟨hk₂, hk₁⟩
    have hlt := jSub_filter_lt_of_mem_sdiff hp hk₂ fun i hi hle ↦
      lt_of_le_of_ne hle fun heq_i ↦ hk₁ (heq_i ▸ hi)
    exact absurd hlow (ne_of_lt hlt)

/-- Componentwise XOR over a finite set of words `f x : Fin ℓ → Bool`. -/
def finsetWordXor {α : Type*} {ℓ : ℕ} (s : Finset α) (f : α → Fin ℓ → Bool) : Fin ℓ → Bool :=
  fun idx ↦ decide (Odd (s.filter (fun x ↦ f x idx = true)).card)

lemma finsetWordXor_def {α : Type*} {ℓ : ℕ} (s : Finset α) (f : α → Fin ℓ → Bool) :
    finsetWordXor s f = fun idx ↦ decide (Odd (s.filter (fun x ↦ f x idx = true)).card) := by
  rfl

lemma finsetWordXor_apply {α : Type*} {ℓ : ℕ} (s : Finset α) (f : α → Fin ℓ → Bool)
    (idx : Fin ℓ) :
    finsetWordXor s f idx = decide (Odd (s.filter (fun x ↦ f x idx = true)).card) := by
  rfl

@[simp]
lemma finsetWordXor_empty {α : Type*} {ℓ : ℕ} (f : α → Fin ℓ → Bool) :
    finsetWordXor (∅ : Finset α) f = allZero ℓ := by
  ext idx
  simp [finsetWordXor_apply]

lemma finsetWordXor_insert {α : Type*} [DecidableEq α] {ℓ : ℕ} {a : α} {s : Finset α}
    (ha : a ∉ s) (f : α → Fin ℓ → Bool) :
    finsetWordXor (insert a s) f = wordXor (f a) (finsetWordXor s f) := by
  ext idx
  rw [finsetWordXor_apply, wordXor_apply, finsetWordXor_apply, Finset.filter_insert]
  by_cases hfa : f a idx = true
  · have hnotin : a ∉ s.filter (fun x ↦ f x idx = true) :=
      fun hm ↦ ha (Finset.mem_filter.mp hm).1
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hfa h, Finset.card_insert_of_notMem hnotin, hfa,
      Bool.true_xor]
    simp only [Nat.odd_add_one, decide_not]
  · have hfalse : f a idx = false := Bool.eq_false_iff.mpr hfa
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hfa, hfalse, Bool.false_xor]

private lemma finsetWordXor_image {α β : Type*} [DecidableEq β] {ℓ : ℕ} (s : Finset α)
    {g : α → β} (hg : Function.Injective g) (f : β → Fin ℓ → Bool) :
    finsetWordXor (s.image g) f = finsetWordXor s (fun x ↦ f (g x)) := by
  ext idx
  rw [finsetWordXor_apply, finsetWordXor_apply, Finset.filter_image,
    Finset.card_image_of_injective _ hg]

/-- Equation `\label{claim-I}`: coordinate formula for `(S_a(a^{j+1}))^{j_I}(0^j 1)`. -/
theorem S_constWord_jSub_unitLast (a : Bool) {r : ℕ} (p : Fin r → ℕ) (hp : StrictMono p)
    (j : ℕ) (I : Finset (Fin r)) (idx : Fin (j + 1)) :
    ((S a (constWord (j + 1) a))^[jSub p I] unitLast) idx =
      decide (∃ J : Finset (Fin r), J ⊆ I ∧ j - idx.val = jSub p J) := by
  induction I using Finset.induction_on generalizing idx with
  | empty =>
    rw [jSub_empty, Function.iterate_zero_apply, unitLast_apply]
    have hiff : idx.val + 1 = j + 1 ↔ ∃ J : Finset (Fin r), J ⊆ ∅ ∧ j - idx.val = jSub p J := by
      constructor
      · intro h
        exact ⟨∅, Finset.Subset.refl _, by rw [jSub_empty]; omega⟩
      · rintro ⟨J, hJ, hjJ⟩
        rw [Finset.subset_empty.mp hJ, jSub_empty] at hjJ
        have := idx.isLt
        omega
    exact decide_eq_decide.mpr hiff
  | @insert x I hx ih =>
    rw [jSub_insert p hx, Function.iterate_add_apply, S_constWord_iterate_pow_two]
    let uI := (S a (constWord (j + 1) a))^[jSub p I] unitLast
    change (if h : idx.val + 2 ^ p x < j + 1 then xor (uI ⟨idx.val + 2 ^ p x, h⟩) (uI idx)
      else uI idx) = decide (∃ J : Finset (Fin r), J ⊆ insert x I ∧ j - idx.val = jSub p J)
    by_cases h : idx.val + 2 ^ p x < j + 1
    · simp only [h, ↓reduceDIte]
      have ih1 := ih ⟨idx.val + 2 ^ p x, h⟩
      have ih2 := ih idx
      change uI ⟨idx.val + 2 ^ p x, h⟩ = _ at ih1
      change uI idx = _ at ih2
      have hdisj : ¬ (uI ⟨idx.val + 2 ^ p x, h⟩ = true ∧ uI idx = true) := by
        rintro ⟨h1, h2⟩
        rw [ih1, decide_eq_true_eq] at h1
        rw [ih2, decide_eq_true_eq] at h2
        rcases h1 with ⟨J₁, hJ₁, hj₁⟩
        rcases h2 with ⟨J₂, hJ₂, hj₂⟩
        have hx₁ : x ∉ J₁ := fun hmem ↦ hx (hJ₁ hmem)
        have hsum : jSub p (insert x J₁) = jSub p J₂ := by
          change j - (idx.val + 2 ^ p x) = jSub p J₁ at hj₁
          rw [jSub_insert p hx₁, ← hj₁, ← hj₂]
          omega
        have hin := jSub_injective hp hsum
        have hx₂ : x ∈ J₂ := hin ▸ Finset.mem_insert_self x J₁
        exact hx (hJ₂ hx₂)
      have hxor : xor (uI ⟨idx.val + 2 ^ p x, h⟩) (uI idx) =
          (uI ⟨idx.val + 2 ^ p x, h⟩ || uI idx) := by
        cases h1 : uI ⟨idx.val + 2 ^ p x, h⟩ <;> cases h2 : uI idx
        · rfl
        · rfl
        · rfl
        · exact absurd ⟨h1, h2⟩ hdisj
      rw [hxor, ih1, ih2]
      rw [← Bool.decide_or]
      refine decide_eq_decide.mpr ⟨?_, ?_⟩
      · rintro (⟨J, hJ, hjJ⟩ | ⟨J, hJ, hjJ⟩)
        · have hxJ : x ∉ J := fun hmem ↦ hx (hJ hmem)
          refine ⟨insert x J, Finset.insert_subset_insert x hJ, ?_⟩
          change j - (idx.val + 2 ^ p x) = jSub p J at hjJ
          rw [jSub_insert p hxJ, ← hjJ]
          omega
        · exact ⟨J, Finset.Subset.trans hJ (Finset.subset_insert x I), hjJ⟩
      · rintro ⟨J, hJ, hjJ⟩
        by_cases hxJ : x ∈ J
        · have hJ' : J.erase x ⊆ I := fun y hy ↦
            (Finset.mem_insert.mp (hJ (Finset.mem_of_mem_erase hy))).resolve_left
              (Finset.ne_of_mem_erase hy)
          have hsub : jSub p J = 2 ^ p x + jSub p (J.erase x) := by
            have heq : insert x (J.erase x) = J := Finset.insert_erase hxJ
            conv_lhs => rw [← heq, jSub_insert p (Finset.notMem_erase x J)]
          exact Or.inl ⟨J.erase x, hJ', by
            change j - (idx.val + 2 ^ p x) = jSub p (J.erase x); omega⟩
        · exact Or.inr ⟨J, (Finset.subset_insert_iff_of_notMem hxJ).mp hJ, hjJ⟩
    · simp only [h, ↓reduceDIte]
      have ih2 : uI idx = decide (∃ J : Finset (Fin r), J ⊆ I ∧ j - idx.val = jSub p J) := ih idx
      rw [ih2]
      refine decide_eq_decide.mpr ⟨?_, ?_⟩
      · rintro ⟨J, hJ, hjJ⟩
        exact ⟨J, Finset.Subset.trans hJ (Finset.subset_insert x I), hjJ⟩
      · rintro ⟨J, hJ, hjJ⟩
        have hxJ : x ∉ J := by
          intro hmem
          have hle : 2 ^ p x ≤ jSub p J := by
            rw [jSub_def]
            exact Finset.single_le_sum (f := fun i ↦ 2 ^ p i) (fun _ _ ↦ Nat.zero_le _) hmem
          omega
        exact ⟨J, (Finset.subset_insert_iff_of_notMem hxJ).mp hJ, hjJ⟩

/-- Lemma `\label{direct-sum}`: the XOR of `(S_a(a^{j+1}))^{j_I}(0^j 1)` over all subsets
`I ⊆ Fin r` equals `10^j`. -/
theorem direct_sum_constWord (a : Bool) {r : ℕ} (p : Fin r → ℕ) (hp : StrictMono p)
    {j : ℕ} (hj_eq : j = ∑ i : Fin r, 2 ^ p i) :
    finsetWordXor (Finset.univ : Finset (Finset (Fin r)))
      (fun I ↦ (S a (constWord (j + 1) a))^[jSub p I] unitLast) =
      fun idx ↦ decide (idx.val = 0) := by
  ext idx
  rw [finsetWordXor_apply]
  have hfilt :
      (Finset.univ : Finset (Finset (Fin r))).filter
          (fun I ↦ ((S a (constWord (j + 1) a))^[jSub p I] unitLast) idx = true) =
        Finset.univ.filter fun I : Finset (Fin r) ↦
          ∃ J : Finset (Fin r), J ⊆ I ∧ j - idx.val = jSub p J := by
    ext I
    simp [S_constWord_jSub_unitLast a p hp j I idx]
  rw [hfilt]
  by_cases hex : ∃ J : Finset (Fin r), j - idx.val = jSub p J
  · rcases hex with ⟨J, hjJ⟩
    have hsup :
        (Finset.univ.filter fun I : Finset (Fin r) ↦
            ∃ J' : Finset (Fin r), J' ⊆ I ∧ j - idx.val = jSub p J') =
          Finset.univ.filter (fun I : Finset (Fin r) ↦ J ⊆ I) := by
      ext I
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨J', hJ'I, hjJ'⟩
        have hJJ' : J = J' := jSub_injective hp (hjJ.symm.trans hjJ')
        exact hJJ' ▸ hJ'I
      · intro hJI
        exact ⟨J, hJI, hjJ⟩
    rw [hsup]
    have hcard :
        (Finset.univ.filter (fun I : Finset (Fin r) ↦ J ⊆ I)).card =
          (Jᶜ).powerset.card := by
      refine Finset.card_bij (fun I _ ↦ I \ J) ?_ ?_ ?_
      · intro I _
        rw [Finset.mem_powerset, Finset.subset_compl_iff_disjoint_left]
        exact disjoint_sdiff_self_right
      · intro I₁ h₁ I₂ h₂ heq
        have hJ₁ : J ⊆ I₁ := (Finset.mem_filter.mp h₁).2
        have hJ₂ : J ⊆ I₂ := (Finset.mem_filter.mp h₂).2
        rw [← Finset.sdiff_union_of_subset hJ₁, ← Finset.sdiff_union_of_subset hJ₂, heq]
      · intro K hK
        rw [Finset.mem_powerset, Finset.subset_compl_iff_disjoint_left] at hK
        refine ⟨K ∪ J, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_right⟩, ?_⟩
        exact Finset.union_sdiff_cancel_right hK.symm
    rw [hcard, Finset.card_powerset, Finset.card_compl, Fintype.card_fin]
    have hiff : Odd (2 ^ (r - J.card)) ↔ idx.val = 0 := by
      rw [← Nat.not_even_iff_odd, Nat.even_pow]
      simp only [even_two, true_and, not_not]
      constructor
      · intro hsub
        have hcardJ : J.card = r := by
          have := J.card_le_univ
          rw [Fintype.card_fin] at this
          omega
        have hJuniv : J = Finset.univ := Finset.eq_univ_of_card J (by simpa using hcardJ)
        rw [hJuniv, jSub_def, ← hj_eq] at hjJ
        have := idx.isLt
        omega
      · intro h0
        rw [h0, Nat.sub_zero, hj_eq, ← jSub_def p Finset.univ] at hjJ
        have hJuniv : Finset.univ = J := jSub_injective hp hjJ
        rw [← hJuniv, Finset.card_univ, Fintype.card_fin, Nat.sub_self]
    exact decide_eq_decide.mpr hiff
  · have hempty :
        (Finset.univ.filter fun I : Finset (Fin r) ↦
            ∃ J : Finset (Fin r), J ⊆ I ∧ j - idx.val = jSub p J) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      rintro I _ ⟨J, _, hjJ⟩
      exact hex ⟨J, hjJ⟩
    have hne0 : idx.val ≠ 0 := by
      intro h0
      exact hex ⟨Finset.univ, by rw [h0, Nat.sub_zero, hj_eq, jSub_def]⟩
    rw [hempty, Finset.card_empty]
    simp [hne0]

/-- Every positive integer `j` is a sum `∑ i : Fin r, 2 ^ p i` for a strictly increasing sequence
`p : Fin r → ℕ` with `1 ≤ r`. -/
theorem exists_strictMono_binary_exp (j : ℕ) (hj : 1 ≤ j) :
    ∃ (r : ℕ) (p : Fin r → ℕ), 1 ≤ r ∧ StrictMono p ∧ j = ∑ i : Fin r, 2 ^ p i := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases hj1 : j = 1
    · subst hj1
      exact ⟨1, fun _ ↦ 0, le_rfl, fun a b hab ↦ absurd hab (by omega), by simp⟩
    · have hhalf_ge : 1 ≤ j / 2 := by omega
      have hhalf_lt : j / 2 < j := Nat.div_lt_self (by omega) (by omega)
      obtain ⟨r, p, hr, hp, hsum⟩ := ih (j / 2) hhalf_lt hhalf_ge
      by_cases heven : j % 2 = 0
      · refine ⟨r, fun i ↦ p i + 1, hr, fun a b hab ↦ Nat.add_lt_add_right (hp hab) 1, ?_⟩
        have h2 : ∑ i : Fin r, 2 ^ (p i + 1) = 2 * ∑ i : Fin r, 2 ^ p i := by
          simp_rw [pow_succ', ← Finset.mul_sum]
        rw [h2, ← hsum]
        omega
      · let q : Fin (r + 1) → ℕ := Fin.cons (α := fun _ ↦ ℕ) 0 (fun i ↦ p i + 1)
        refine ⟨r + 1, q, by omega, ?_, ?_⟩
        · intro a b hab
          refine Fin.cases (fun b hab ↦ ?_) (fun a' b hab ↦ ?_) a b hab
          · refine Fin.cases (fun h0 ↦ absurd h0 (by simp)) (fun k _ ↦ ?_) b hab
            simp [q]
          · refine Fin.cases (fun h0 ↦ absurd h0 (by simp)) (fun b' hlt ↦ ?_) b hab
            simp only [q, Fin.cons_succ]
            exact Nat.add_lt_add_right (hp (Fin.succ_lt_succ_iff.mp hlt)) 1
        · rw [Fin.sum_univ_succ]
          have hq0 : q 0 = 0 := Fin.cons_zero _ _
          have h2 : ∑ i : Fin r, 2 ^ q i.succ = 2 * ∑ i : Fin r, 2 ^ p i := by
            simp_rw [q, Fin.cons_succ, pow_succ', ← Finset.mul_sum]
          rw [hq0, pow_zero, h2, ← hsum]
          omega

/-! ### Two-run words, concatenation, and zero-padding -/

/-- The two-run word `a^j \overline{a}^k` of length `j + k`. -/
def twoRunsWord (a : Bool) (j k : ℕ) : Fin (j + k) → Bool :=
  fun i ↦ if i.val < j then a else !a

lemma twoRunsWord_def (a : Bool) (j k : ℕ) :
    twoRunsWord a j k = fun i ↦ if i.val < j then a else !a := by rfl

lemma twoRunsWord_apply (a : Bool) (j k : ℕ) (i : Fin (j + k)) :
    twoRunsWord a j k i = if i.val < j then a else !a := by rfl

lemma twoRunsWord_apply_lt {a : Bool} {j k : ℕ} {i : Fin (j + k)} (hi : i.val < j) :
    twoRunsWord a j k i = a := by
  simp [twoRunsWord_apply, hi]

lemma twoRunsWord_apply_ge {a : Bool} {j k : ℕ} {i : Fin (j + k)} (hi : j ≤ i.val) :
    twoRunsWord a j k i = !a := by
  simp [twoRunsWord_apply, not_lt_of_ge hi]

lemma list_ofFn_twoRunsWord (a : Bool) (j k : ℕ) :
    List.ofFn (twoRunsWord a j k) = List.replicate j a ++ List.replicate k (!a) := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    rw [List.getElem_ofFn, twoRunsWord_apply]
    by_cases hi : i < j
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h,
        List.getElem_append_left (by simp [hi]), List.getElem_replicate]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi,
        List.getElem_append_right (by simp; omega), List.getElem_replicate]

/-- Concatenation `vx` of words `v : Fin j → Bool` and `x : Fin k → Bool`. -/
def concat {j k : ℕ} (v : Fin j → Bool) (x : Fin k → Bool) : Fin (j + k) → Bool :=
  fun i ↦ if h : i.val < j then v ⟨i.val, h⟩ else x ⟨i.val - j, by omega⟩

lemma concat_def {j k : ℕ} (v : Fin j → Bool) (x : Fin k → Bool) :
    concat v x = fun i ↦ if h : i.val < j then v ⟨i.val, h⟩ else x ⟨i.val - j, by omega⟩ := by
  rfl

lemma concat_apply {j k : ℕ} (v : Fin j → Bool) (x : Fin k → Bool) (i : Fin (j + k)) :
    concat v x i = if h : i.val < j then v ⟨i.val, h⟩ else x ⟨i.val - j, by omega⟩ := by rfl

@[simp]
lemma concat_apply_lt {j k : ℕ} (v : Fin j → Bool) (x : Fin k → Bool) {i : Fin (j + k)}
    (hi : i.val < j) :
    concat v x i = v ⟨i.val, hi⟩ := by
  simp [concat_apply, hi]

@[simp]
lemma concat_apply_ge {j k : ℕ} (v : Fin j → Bool) (x : Fin k → Bool) {i : Fin (j + k)}
    (hi : j ≤ i.val) :
    concat v x i = x ⟨i.val - j, by omega⟩ := by
  simp [concat_apply, not_lt_of_ge hi]

/-- Left zero-padding `0^j u` of a word `u : Fin k → Bool`. -/
def zeroPad (j : ℕ) {k : ℕ} (u : Fin k → Bool) : Fin (j + k) → Bool :=
  fun i ↦ if h : i.val < j then false else u ⟨i.val - j, by omega⟩

lemma zeroPad_def (j : ℕ) {k : ℕ} (u : Fin k → Bool) :
    zeroPad j u = fun i ↦ if h : i.val < j then false else u ⟨i.val - j, by omega⟩ := by rfl

lemma zeroPad_apply (j : ℕ) {k : ℕ} (u : Fin k → Bool) (i : Fin (j + k)) :
    zeroPad j u i = if h : i.val < j then false else u ⟨i.val - j, by omega⟩ := by rfl

@[simp]
lemma zeroPad_apply_lt (j : ℕ) {k : ℕ} (u : Fin k → Bool) {i : Fin (j + k)} (hi : i.val < j) :
    zeroPad j u i = false := by
  simp [zeroPad_apply, hi]

@[simp]
lemma zeroPad_apply_ge (j : ℕ) {k : ℕ} (u : Fin k → Bool) {i : Fin (j + k)} (hi : j ≤ i.val) :
    zeroPad j u i = u ⟨i.val - j, by omega⟩ := by
  simp [zeroPad_apply, not_lt_of_ge hi]

lemma zeroPad_eq_concat (j : ℕ) {k : ℕ} (u : Fin k → Bool) :
    zeroPad j u = concat (allZero j) u := by
  ext i
  by_cases hi : i.val < j
  · simp [hi]
  · simp [not_lt.mp hi]

lemma zeroPad_unitLast (j : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    zeroPad j (unitLast (ℓ := k)) = unitLast (ℓ := j + k) := by
  ext i
  by_cases hi : i.val < j
  · simp only [zeroPad_apply_lt j unitLast hi, unitLast_apply]
    exact (decide_eq_false (by omega)).symm
  · have hge : j ≤ i.val := not_lt.mp hi
    simp only [zeroPad_apply_ge j unitLast hge, unitLast_apply]
    exact decide_eq_decide.mpr (by omega)

/-! ### Action identities and `\label{general}` -/

/-- Equation `\label{padding}` (single step): `S_a(a^j \overline{a}^k)(vx) = (S_a(a^j) v) x`. -/
theorem S_twoRunsWord_same {j k : ℕ} (a : Bool) (v : Fin j → Bool) (x : Fin k → Bool) :
    S a (twoRunsWord a j k) (concat v x) = concat (S a (constWord j a) v) x := by
  ext i
  rw [S_apply]
  by_cases hi : i.val < j
  · simp only [concat_apply_lt _ x hi, S_apply]
    by_cases hi1 : i.val + 1 < j
    · have hi1' : i.val + 1 < j + k := by omega
      simp only [hi1', hi1, ↓reduceDIte]
      rw [twoRunsWord_apply_lt (i := ⟨i.val + 1, hi1'⟩) hi1,
        concat_apply_lt v x (i := ⟨i.val + 1, hi1'⟩) hi1, constWord_apply]
    · by_cases hi1' : i.val + 1 < j + k
      · simp only [hi1', hi1, ↓reduceDIte]
        rw [twoRunsWord_apply_ge (i := ⟨i.val + 1, hi1'⟩) (by dsimp; omega)]
        cases a <;> simp
      · simp only [hi1', hi1, ↓reduceDIte]
  · have hge : j ≤ i.val := not_lt.mp hi
    simp only [concat_apply_ge _ x hge]
    by_cases hi1' : i.val + 1 < j + k
    · simp only [hi1', ↓reduceDIte]
      rw [twoRunsWord_apply_ge (i := ⟨i.val + 1, hi1'⟩) (by dsimp; omega)]
      cases a <;> simp
    · simp only [hi1', ↓reduceDIte]

/-- Equation `\label{padding}`: `(S_a(a^j \overline{a}^k))^p(vx) = ((S_a(a^j))^p v) x`. -/
theorem S_iterate_twoRunsWord_same {j k : ℕ} (a : Bool) (p : ℕ) (v : Fin j → Bool)
    (x : Fin k → Bool) :
    (S a (twoRunsWord a j k))^[p] (concat v x) = concat ((S a (constWord j a))^[p] v) x := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Function.iterate_succ_apply', ih, S_twoRunsWord_same, Function.iterate_succ_apply']

/-- Single step of `S_{\overline{a}}(a^j \overline{a}^k)` on `vx`. -/
theorem S_twoRunsWord_not {j k : ℕ} (hk : 1 ≤ k) (a : Bool) (v : Fin j → Bool)
    (x : Fin k → Bool) :
    S (!a) (twoRunsWord a j k) (concat v x) =
      concat (if x ⟨0, hk⟩ then wordXor v unitLast else v)
        (S (!a) (constWord k (!a)) x) := by
  ext i
  rw [S_apply]
  by_cases hi : i.val < j
  · simp only [concat_apply_lt _ _ hi]
    by_cases hi1 : i.val + 1 < j
    · have hi1' : i.val + 1 < j + k := by omega
      simp only [hi1', ↓reduceDIte]
      rw [twoRunsWord_apply_lt (i := ⟨i.val + 1, hi1'⟩) hi1]
      have hbeq : (a == !a) = false := by cases a <;> rfl
      rw [hbeq, Bool.false_and, Bool.false_xor]
      split_ifs <;> simp [show i.val + 1 ≠ j by omega]
    · have hij : i.val + 1 = j := by omega
      have hi1' : i.val + 1 < j + k := by omega
      simp only [hi1', ↓reduceDIte]
      rw [twoRunsWord_apply_ge (i := ⟨i.val + 1, hi1'⟩) (by dsimp; omega),
        concat_apply_ge v x (i := ⟨i.val + 1, hi1'⟩) (by dsimp; omega)]
      have hidx0 : (⟨(⟨i.val + 1, hi1'⟩ : Fin (j + k)).val - j, by dsimp; omega⟩ : Fin k) =
          ⟨0, hk⟩ := Fin.ext (by dsimp; omega)
      rw [hidx0, beq_self_eq_true, Bool.true_and]
      cases hx0 : x ⟨0, hk⟩ <;> simp [hij]
  · have hge : j ≤ i.val := not_lt.mp hi
    simp only [concat_apply_ge _ _ hge, S_apply]
    by_cases hi1' : i.val + 1 < j + k
    · have hisub : (⟨i.val - j, by omega⟩ : Fin k).val + 1 < k := by dsimp; omega
      simp only [hi1', hisub, ↓reduceDIte]
      rw [twoRunsWord_apply_ge (i := ⟨i.val + 1, hi1'⟩) (by dsimp; omega), constWord_apply,
        beq_self_eq_true, Bool.true_and, Bool.true_and,
        concat_apply_ge v x (i := ⟨i.val + 1, hi1'⟩) (by dsimp; omega)]
      have hidx : (⟨(⟨i.val + 1, hi1'⟩ : Fin (j + k)).val - j, by dsimp; omega⟩ : Fin k) =
          ⟨(⟨i.val - j, by omega⟩ : Fin k).val + 1, hisub⟩ := Fin.ext (by dsimp; omega)
      rw [hidx]
    · have hisub : ¬ ((⟨i.val - j, by omega⟩ : Fin k).val + 1 < k) := by dsimp; omega
      simp only [hi1', hisub, ↓reduceDIte]

private lemma S_iterate_mem_orbit {ℓ : ℕ} {w u u' : Fin ℓ → Bool} (a : Bool) (n : ℕ)
    (hu' : u' ∈ orbit w u) : (S a w)^[n] u' ∈ orbit w u := by
  induction n with
  | zero => simpa using hu'
  | succ n ih => rw [Function.iterate_succ_apply']; exact S_mem_orbit a ih

private lemma exists_sCycle_head_true {k : ℕ} (hk : 1 ≤ k) (a : Bool) {u x : Fin k → Bool}
    (hu : u ≠ allZero k) (hx : x ∈ sCycle (!a) (constWord k (!a)) u) :
    ∃ m : ℕ,
      (∀ s < m, ((S (!a) (constWord k (!a)))^[s] x) ⟨0, hk⟩ = false) ∧
        ((S (!a) (constWord k (!a)))^[m] x) ⟨0, hk⟩ = true := by
  classical
  have hx0 : x ≠ allZero k := by
    intro hxeq
    rcases mem_sCycle.mp hx with ⟨n, hn⟩
    have hzero : ∀ m : ℕ, (S (!a) (constWord k (!a)))^[m] (allZero k) = allZero k := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih => rw [Function.iterate_succ_apply', ih, S_allZero]
    have hn' : (S (!a) (constWord k (!a)))^[n] u =
        (S (!a) (constWord k (!a)))^[n] (allZero k) := by
      rw [hn, hxeq, hzero n]
    exact hu ((S_injective (!a) (constWord k (!a))).iterate n hn')
  have hex : ∃ i : ℕ, ∃ hi : i < k, x ⟨i, hi⟩ = true := by
    by_contra hnone
    apply hx0
    ext i
    rw [allZero_apply]
    exact Bool.eq_false_iff.mpr fun htrue ↦ hnone ⟨i.val, i.isLt, htrue⟩
  let m := Nat.find hex
  obtain ⟨hm_lt, hm_true⟩ := Nat.find_spec hex
  have hpref : ∀ s : ℕ, s ≤ m →
      (∀ i : Fin k, i.val < m - s → ((S (!a) (constWord k (!a)))^[s] x) i = false) ∧
        ((S (!a) (constWord k (!a)))^[s] x) ⟨m - s, by omega⟩ = true := by
    intro s
    induction s with
    | zero =>
      intro _
      refine ⟨fun i hi ↦ ?_, by simpa using hm_true⟩
      exact Bool.eq_false_iff.mpr fun htrue ↦ Nat.find_min hex (by omega) ⟨i.isLt, htrue⟩
    | succ s ih =>
      intro hs
      have ihs := ih (by omega)
      have hstep := S_prefix_zero_one (constWord k (!a)) ((S (!a) (constWord k (!a)))^[s] x)
        (i := m - s) (by omega) (by omega) ihs.1 ihs.2
      rw [constWord_apply] at hstep
      rw [Function.iterate_succ_apply']
      refine ⟨fun i hi ↦ hstep.1 i (by omega), ?_⟩
      have hfin : (⟨m - (s + 1), by omega⟩ : Fin k) = ⟨m - s - 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hfin]
      exact hstep.2
  refine ⟨m, fun s hs ↦ ?_, ?_⟩
  · exact (hpref s (by omega)).1 ⟨0, hk⟩ (by dsimp; omega)
  · have hfin : (⟨0, hk⟩ : Fin k) = ⟨m - m, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hfin]
    exact (hpref m le_rfl).2

/-- From any `vx` with `x ∈ sCycle (!a) (constWord k (!a)) u` (`u ≠ 0^k`), repeatedly applying
`S_{\overline{a}}(a^j \overline{a}^k)` flips the last bit of `v` while keeping `x'` in the
`S_{\overline{a}}(\overline{a}^k)`-cycle of `u`. -/
theorem exists_step_flip {j k : ℕ} (hk : 1 ≤ k) (a : Bool) {u : Fin k → Bool}
    (hu : u ≠ allZero k) (v : Fin j → Bool) {x : Fin k → Bool}
    (hx : x ∈ sCycle (!a) (constWord k (!a)) u) :
    ∃ d : ℕ, 1 ≤ d ∧ ∃ x' ∈ sCycle (!a) (constWord k (!a)) u,
      (S (!a) (twoRunsWord a j k))^[d] (concat v x) = concat (wordXor v unitLast) x' := by
  obtain ⟨m, hlt, hm⟩ := exists_sCycle_head_true hk a hu hx
  have hhold : ∀ s : ℕ, s ≤ m →
      (S (!a) (twoRunsWord a j k))^[s] (concat v x) =
        concat v ((S (!a) (constWord k (!a)))^[s] x) := by
    intro s hs
    induction s with
    | zero => rfl
    | succ s ih =>
      rw [Function.iterate_succ_apply', ih (by omega), S_twoRunsWord_not hk,
        ite_eq_right_iff.mpr fun h ↦ absurd h (by rw [hlt s (by omega)]; decide),
        Function.iterate_succ_apply']
  rcases mem_sCycle.mp hx with ⟨n, hn⟩
  refine ⟨m + 1, by omega, (S (!a) (constWord k (!a)))^[m + 1] x,
    mem_sCycle.mpr ⟨m + 1 + n, by rw [Function.iterate_add_apply, hn]⟩, ?_⟩
  rw [Function.iterate_succ_apply', hhold m le_rfl, S_twoRunsWord_not hk,
    ite_eq_left_iff.mpr fun h ↦ absurd hm h, Function.iterate_succ_apply']

private def listWordXor {ℓ : ℕ} : List (Fin ℓ → Bool) → Fin ℓ → Bool
  | [] => allZero ℓ
  | u :: us => wordXor u (listWordXor us)

@[simp]
private lemma listWordXor_nil {ℓ : ℕ} : listWordXor ([] : List (Fin ℓ → Bool)) = allZero ℓ := rfl

@[simp]
private lemma listWordXor_cons {ℓ : ℕ} (u : Fin ℓ → Bool) (us : List (Fin ℓ → Bool)) :
    listWordXor (u :: us) = wordXor u (listWordXor us) := rfl

private lemma S_iterate_listWordXor {ℓ : ℕ} (a : Bool) (w : Fin ℓ → Bool) (p : ℕ)
    (us : List (Fin ℓ → Bool)) :
    (S a w)^[p] (listWordXor us) = listWordXor (us.map (S a w)^[p]) := by
  have hS : ∀ (q : ℕ) (u₁ u₂ : Fin ℓ → Bool),
      (S a w)^[q] (wordXor u₁ u₂) = wordXor ((S a w)^[q] u₁) ((S a w)^[q] u₂) := by
    intro q
    induction q with
    | zero => intro u₁ u₂; rfl
    | succ q ih =>
      intro u₁ u₂
      rw [Function.iterate_succ_apply', ih, S_wordXor, Function.iterate_succ_apply',
        Function.iterate_succ_apply']
  have h0 : ∀ q : ℕ, (S a w)^[q] (allZero ℓ) = allZero ℓ := by
    intro q
    induction q with
    | zero => rfl
    | succ q ih => rw [Function.iterate_succ_apply', ih, S_allZero]
  induction us with
  | nil => simp [h0 p]
  | cons u us ih => simp [hS p, ih]

private lemma listWordXor_map_eq_finsetWordXor {α : Type*} [DecidableEq α] {ℓ : ℕ}
    (l : List α) (hl : l.Nodup) (f : α → Fin ℓ → Bool) :
    listWordXor (l.map f) = finsetWordXor l.toFinset f := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    have ha : a ∉ l.toFinset := by simpa using hl.1
    rw [List.map_cons, listWordXor_cons, ih hl.2, List.toFinset_cons, finsetWordXor_insert ha]

private lemma exists_orbit_listWordXor {j k : ℕ} (hk : 1 ≤ k) (a : Bool) (u : Fin k → Bool)
    (hu : u ≠ allZero k) (L : List ℕ) (hL : L.Pairwise (· ≤ ·)) :
    ∃ x ∈ sCycle (!a) (constWord k (!a)) u,
      concat (listWordXor (L.map fun q ↦ (S a (constWord j a))^[q] unitLast)) x ∈
        orbit (twoRunsWord a j k) (zeroPad j u) := by
  suffices h : ∀ (n : ℕ) (L : List ℕ), L.length = n → L.Pairwise (· ≤ ·) →
      ∃ x ∈ sCycle (!a) (constWord k (!a)) u,
        concat (listWordXor (L.map fun q ↦ (S a (constWord j a))^[q] unitLast)) x ∈
          orbit (twoRunsWord a j k) (zeroPad j u) from
    h L.length L rfl hL
  intro n
  induction n with
  | zero =>
    intro L hlen _
    cases L with
    | nil =>
      refine ⟨u, self_mem_sCycle (!a) (constWord k (!a)) u, ?_⟩
      rw [List.map_nil, listWordXor_nil, ← zeroPad_eq_concat]
      exact self_mem_orbit (twoRunsWord a j k) (zeroPad j u)
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro L hlen hL
    cases L with
    | nil => simp at hlen
    | cons P L =>
      rw [List.pairwise_cons] at hL
      let L' := L.map (· - P)
      have hL'len : L'.length = n := by
        simp only [L', List.length_map]
        exact Nat.succ.inj hlen
      have hL' : L'.Pairwise (· ≤ ·) :=
        List.pairwise_map.mpr (hL.2.imp fun {x y} hxy ↦ Nat.sub_le_sub_right hxy P)
      obtain ⟨x, hx, horb⟩ := ih L' hL'len hL'
      let v' := listWordXor (L'.map fun q ↦ (S a (constWord j a))^[q] unitLast)
      obtain ⟨d, _, x', hx', hstep⟩ := exists_step_flip hk a hu v' hx
      have horb1 :
          concat (wordXor unitLast v') x' ∈ orbit (twoRunsWord a j k) (zeroPad j u) := by
        rw [wordXor_comm unitLast v', ← hstep]
        exact S_iterate_mem_orbit (!a) d horb
      have horb2 :
          (S a (twoRunsWord a j k))^[P] (concat (wordXor unitLast v') x') ∈
            orbit (twoRunsWord a j k) (zeroPad j u) :=
        S_iterate_mem_orbit a P horb1
      rw [S_iterate_twoRunsWord_same] at horb2
      have hmap :
          (S a (constWord j a))^[P] (wordXor unitLast v') =
            listWordXor ((P :: L).map fun q ↦ (S a (constWord j a))^[q] unitLast) := by
        have h0 : wordXor unitLast v' =
            listWordXor ((0 :: L').map fun q ↦ (S a (constWord j a))^[q] unitLast) := by
          simp [v']
        rw [h0, S_iterate_listWordXor, List.map_map, List.map_cons, Function.comp_apply,
          ← Function.iterate_add_apply, add_zero, List.map_cons]
        congr 2
        simp only [L', List.map_map]
        refine List.map_congr_left fun q hq ↦ ?_
        change (S a (constWord j a))^[P] ((S a (constWord j a))^[q - P] unitLast) =
          (S a (constWord j a))^[q] unitLast
        rw [← Function.iterate_add_apply, Nat.add_sub_cancel' (hL.1 q hq)]
      rw [hmap] at horb2
      exact ⟨x', hx', horb2⟩

/-- Lemma `\label{general}`: for `j, k ≥ 1` and `u ≠ 0^k`, the orbit of `0^j u` under
`w = a^j \overline{a}^k` contains a word with prefix `10^{j-1}`. -/
theorem general_exists_prefix_one_zeros {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) (a : Bool)
    (u : Fin k → Bool) (hu : u ≠ allZero k) :
    ∃ u' ∈ orbit (twoRunsWord a j k) (zeroPad j u),
      u' ⟨0, by omega⟩ = true ∧
        ∀ i : Fin (j + k), 0 < i.val → i.val < j → u' i = false := by
  by_cases hj1 : j = 1
  · subst hj1
    obtain ⟨d, _, x', _, hstep⟩ :=
      exists_step_flip hk a hu (allZero 1) (self_mem_sCycle (!a) (constWord k (!a)) u)
    have horb : concat unitLast x' ∈ orbit (twoRunsWord a 1 k) (zeroPad 1 u) := by
      rw [← allZero_wordXor unitLast, ← hstep, ← zeroPad_eq_concat]
      exact S_iterate_mem_orbit (!a) d (self_mem_orbit (twoRunsWord a 1 k) (zeroPad 1 u))
    refine ⟨concat unitLast x', horb, ?_, fun i hi0 hi1 ↦ by omega⟩
    rw [concat_apply_lt _ _ (by dsimp; omega), unitLast_apply]
    rfl
  · obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    obtain ⟨r, p, _, hp, hj_eq⟩ := exists_strictMono_binary_exp j' (by omega)
    let s : Finset ℕ := (Finset.univ : Finset (Finset (Fin r))).image (jSub p)
    let L : List ℕ := s.sort (· ≤ ·)
    obtain ⟨x, _, horb⟩ :=
      exists_orbit_listWordXor hk a u hu L (Finset.pairwise_sort s (· ≤ ·))
    have hprefix :
        listWordXor (L.map fun q ↦ (S a (constWord (j' + 1) a))^[q] unitLast) =
          fun idx : Fin (j' + 1) ↦ decide (idx.val = 0) := by
      rw [listWordXor_map_eq_finsetWordXor L (Finset.sort_nodup s (· ≤ ·))]
      have htoFinset : L.toFinset = s := Finset.sort_toFinset s (· ≤ ·)
      rw [htoFinset, finsetWordXor_image _ (jSub_injective hp)]
      exact direct_sum_constWord a p hp hj_eq
    rw [hprefix] at horb
    refine ⟨concat (fun idx : Fin (j' + 1) ↦ decide (idx.val = 0)) x, horb, ?_, fun i hi0 hij ↦ ?_⟩
    · rw [concat_apply_lt _ _ (by dsimp; omega)]
      rfl
    · rw [concat_apply_lt _ x hij]
      exact decide_eq_false (by dsimp; omega)

/-! ### Theorem `\label{two-runs}` -/

private lemma unitLast_ne_allZero {k : ℕ} (hk : 1 ≤ k) :
    unitLast (ℓ := k) ≠ allZero k := by
  intro heq
  have hpt := congr_fun heq ⟨k - 1, by omega⟩
  simp [unitLast_apply, Nat.sub_add_cancel hk] at hpt

/-- Theorem `\label{two-runs}` (part 2): for `a ∈ {0,1}`, `j, k ≥ 1`, and `u ∈ {0,1}^k` with
`u ≠ 0^k`, the pair `(a^j \overline{a}^k, 0^j u)` satisfies *Property Q*. -/
theorem two_runs_propertyQ {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) (a : Bool)
    (u : Fin k → Bool) (hu : u ≠ allZero k) :
    PropertyQ (twoRunsWord a j k) (zeroPad j u) := by
  let w := twoRunsWord a j k
  have hS : S a w (zeroPad j u) = zeroPad j u := by
    rw [zeroPad_eq_concat, S_twoRunsWord_same, S_allZero]
  have hT : T a w (zeroPad j u) = false := by
    rw [T_eq_of_pos (by omega), zeroPad_apply_lt j u (by dsimp; omega), Bool.and_false]
  have hb : a = w ⟨0, by omega⟩ :=
    (twoRunsWord_apply_lt (i := ⟨0, by omega⟩) (by dsimp; omega)).symm
  obtain ⟨u', hu', hu'0, hu'tail⟩ := general_exists_prefix_one_zeros hj hk a u hu
  have hSu' : S a w u' = u' := by
    ext i
    rw [S_apply]
    by_cases hi : i.val + 1 < j + k
    · simp only [hi, ↓reduceDIte]
      by_cases hij : i.val + 1 < j
      · rw [hu'tail ⟨i.val + 1, hi⟩ (by dsimp; omega) hij, Bool.and_false, Bool.false_xor]
      · have hwge : w ⟨i.val + 1, hi⟩ = !a :=
          twoRunsWord_apply_ge (i := ⟨i.val + 1, hi⟩) (by dsimp; omega)
        rw [hwge]
        cases a <;> simp
    · simp only [hi, ↓reduceDIte]
  let x' : orbit w (zeroPad j u) := ⟨u', hu'⟩
  have hfix : SPermOrbit a w (zeroPad j u) x' = x' :=
    Subtype.ext (by rw [SPermOrbit_apply]; exact hSu')
  have hpow : ∀ n : ℕ, ((SPermOrbit a w (zeroPad j u)) ^ n) x' = x' := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hfix]
  have hcyc : permCycle (SPermOrbit a w (zeroPad j u)) x' = {x'} := by
    ext y
    rw [mem_permCycle, Finset.mem_singleton]
    constructor
    · rintro ⟨n, rfl⟩
      exact hpow n
    · rintro rfl
      exact ⟨0, rfl⟩
  have hodd : Odd (firstOneCountInCycle (by omega) a w (zeroPad j u) x') := by
    rw [firstOneCountInCycle_def, hcyc, Finset.filter_singleton,
      ite_eq_left_iff.mpr fun h ↦ absurd hu'0 h, Finset.card_singleton]
    exact odd_one
  exact imp_suff_cond_propertyQ (by omega) w (zeroPad j u) a a hb hS hT ⟨x', hodd⟩

/-- Theorem `\label{two-runs}` (part 1): for `a ∈ {0,1}` and `j, k ≥ 1`, the two-run word
`a^j \overline{a}^k` satisfies *Property P*. -/
theorem two_runs_propertyP {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) (a : Bool) :
    PropertyP (List.replicate j a ++ List.replicate k (!a)) := by
  have hQ := two_runs_propertyQ hj hk a (unitLast (ℓ := k)) (unitLast_ne_allZero hk)
  rw [zeroPad_unitLast j hk] at hQ
  have hP := propertyP_of_propertyQ_unitLast (by omega : 1 ≤ j + k) (twoRunsWord a j k) hQ
  rwa [list_ofFn_twoRunsWord] at hP

/-- Counterexample showing step (iii) of the compiled proof of Theorem `\label{two-runs}`
(`S_{\overline{a}}(w)(u') = u'`) fails as written: for `a = 0, j = 1, k = 2` (`w = 011`,
`u = 01`, `0^j u = 001`), no element `u' ∈ \mathcal{O}_w(001)` is fixed by `S_1(011)`. -/
theorem errata_two_runs_step_iii_counterexample :
    let w : Fin 3 → Bool := twoRunsWord false 1 2
    let u : Fin 2 → Bool := unitLast
    ∀ u' ∈ orbit w (zeroPad 1 u), S (!false) w u' ≠ u' := by
  intro w u u' hu' hfix
  have horb : u' ∈ orbit w unitLast := by
    rwa [← zeroPad_unitLast 1 (by omega : 1 ≤ 2)]
  have hlast : u' ⟨2, by omega⟩ = true := mem_orbit_unitLast_last (by omega) w horb
  have hpt := congr_fun hfix ⟨1, by omega⟩
  rw [S_apply_lt (!false) w u' (i := ⟨1, by omega⟩) (by decide)] at hpt
  dsimp only [w] at hpt
  rw [twoRunsWord_apply_ge (a := false) (i := ⟨2, by omega⟩) (by decide), hlast] at hpt
  cases u' ⟨1, by omega⟩ <;> simp at hpt

end

end Papers.arxiv_2411_09819
