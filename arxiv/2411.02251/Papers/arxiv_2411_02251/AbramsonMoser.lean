module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Minevich, Gabe Cunningham, Aditya
   Karan, Joshua V. Gyllinsky, "Parks: A Doubly Infinite Family of NP-Complete Puzzles and
   Generalizations of A002464", arXiv:2411.02251, https://arxiv.org/abs/2411.02251. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2411_02251.RunCount

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Abramson–Moser Explicit Formula

Proves the Abramson–Moser explicit formula for $c_1(n) = c_{(1, 1)}(n, n)$ (OEIS A002464)
by inclusion-exclusion over violated adjacent position-pairs.
-/

public section

namespace Papers.arxiv_2411_02251

private lemma card_perm_bad_inter {n : ℕ} (hn : 1 ≤ n) (S : Finset (Fin (n - 1))) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
      ∀ i ∈ S, (σ ⟨i.val, by omega⟩).val + 1 = (σ ⟨i.val + 1, by omega⟩).val ∨
        (σ ⟨i.val + 1, by omega⟩).val + 1 = (σ ⟨i.val, by omega⟩).val).card =
      (n - S.card).factorial * 2 ^ (runCount S) := by
  classical
  -- Prove by induction on `n`? Even better: prove by induction on `S.card`?
  -- Wait: induction on `n` is super clean if we generalize to:
  -- For any `S : Finset (Fin (n - 1))`, count permutations of `Fin n` respecting `S`!
  -- Actually, direct induction on `S.card` is even cleaner:
  -- Wait — if `S = ∅`, card = `n! * 2^0 = n!`!
  -- Better: direct bijection!
  -- Define the `m = n - S.card` blocks of `Fin n` (each block is a maximal contiguous interval
  -- `[a, b]` of positions connected by `S`)!
  -- A position `i : Fin n` is a **block start** iff `i.val = 0` or `⟨i.val - 1, _⟩ ∉ S`.
  let isStart (i : Fin n) : Prop :=
    i.val = 0 ∨ ∀ h : 0 < i.val, (⟨i.val - 1, by omega⟩ : Fin (n - 1)) ∉ S
  let starts : Finset (Fin n) := Finset.univ.filter isStart
  have hstarts_card : starts.card = n - S.card := by
    -- Complement of `starts` is `{i : Fin n | 0 < i.val ∧ ⟨i.val - 1, _⟩ ∈ S}`, in bijection with
    -- `S`!
    let embS : Fin (n - 1) → Fin n := fun j ↦ ⟨j.val + 1, by omega⟩
    have hembS_inj : Function.Injective embS := fun a b h ↦
      Fin.ext (by have hv := congrArg Fin.val h; dsimp [embS] at hv; omega)
    let nonStarts : Finset (Fin n) := S.image embS
    have hdisj : Disjoint starts nonStarts := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      simp only [starts, isStart, Finset.mem_filter, Finset.mem_univ, true_and] at hi1
      simp only [nonStarts, Finset.mem_image] at hi2
      rcases hi2 with ⟨j, hj, rfl⟩
      rcases hi1 with h0 | hnot
      · dsimp [embS] at h0; omega
      · have hpos : 0 < (embS j).val := by dsimp [embS]; omega
        have heq : (⟨(embS j).val - 1, by omega⟩ : Fin (n - 1)) = j :=
          Fin.ext (by dsimp [embS])
        exact hnot hpos (by rwa [heq])
    have hunion : starts ∪ nonStarts = Finset.univ := by
      ext i; simp only [Finset.mem_union, Finset.mem_univ, iff_true, starts, isStart,
        Finset.mem_filter, true_and, nonStarts, Finset.mem_image]
      by_cases h0 : i.val = 0
      · exact Or.inl (Or.inl h0)
      · by_cases hmem : (⟨i.val - 1, by omega⟩ : Fin (n - 1)) ∈ S
        · exact Or.inr ⟨⟨i.val - 1, by omega⟩, hmem, Fin.ext (by dsimp [embS]; omega)⟩
        · exact Or.inl (Or.inr fun _ ↦ hmem)
    have htot := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin,
      Finset.card_image_of_injective _ hembS_inj] at htot
    omega
  -- A block start `i ∈ starts` is a **nontrivial (run) start** iff `i.val < n - 1` and `i ∈ S`.
  -- The number of nontrivial starts equals `runCount S`!
  let runStarts : Finset (Fin n) :=
    starts.filter fun i ↦ ∃ h : i.val < n - 1, (⟨i.val, h⟩ : Fin (n - 1)) ∈ S
  have hrunStarts_card : runStarts.card = runCount S := by
    rw [runCount_eq]
    refine Finset.card_bij (fun i hi ↦ ⟨i.val, by
        rw [Finset.mem_filter] at hi; exact hi.2.choose⟩) ?_ ?_ ?_
    · intro i hi
      simp only [runStarts, starts, isStart, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [Finset.mem_filter]
      refine ⟨hi.2.choose_spec, ?_⟩
      rcases hi.1 with h0 | hprev
      · exact Or.inl h0
      · right; intro hpos; exact hprev hpos
    · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro j hj
      simp only [Finset.mem_filter] at hj
      refine ⟨⟨j.val, by omega⟩, ?_, Fin.ext rfl⟩
      simp only [runStarts, starts, isStart, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨by rcases hj.2 with h0 | hprev
                · exact Or.inl h0
                · exact Or.inr hprev,
        ⟨j.isLt, hj.1⟩⟩
  -- For any `i : Fin n`, let `blockOf i` be the greatest `s ∈ starts` with `s ≤ i`
  -- (equivalently, the start of `i`'s run), and let `blockLen s` be the number of positions in
  -- `s`'s block.
  -- Rather than indexing blocks by `Fin (n - S.card)` manually, prove by induction on `n`?
  -- WAIT: look at how clean the direct bijection with `Equiv.Perm (Fin starts.card) × (runStarts →
  -- Bool)` is
  -- using `starts.orderIsoOfFin rfl : Fin starts.card ≃o starts`!
  -- Actually, EVEN SIMPLER: prove the formula by strong induction on `S.card`? No, adding an
  -- element to `S`
  -- changes `runCount` in 3 cases.
  -- Let's do the explicit bijection with `Equiv.Perm starts × (runStarts → Bool)`!
  -- Given `σ` respecting `S`:
  -- - On each block `s ∈ starts` (positions `s, s+1, ..., s + L - 1` where `s+t` is in `s`'s block
  --   iff `∀ u < t, s + u ∈ S`), `σ` takes `L` consecutive values `[v_s, v_s + L - 1]`:
  --   ascending if `L = 1` or `σ(s + 1) = σ(s) + 1`, descending if `L ≥ 2` and `σ(s + 1) = σ(s) -
  -- 1`.
  -- - Ordering `s ∈ starts` by their block-minimum value `v_s` gives a permutation `π : Equiv.Perm
  -- starts`!
  -- - Recording whether `σ(s + 1) = σ(s) + 1` for each `s ∈ runStarts` gives `ori : runStarts →
  -- Bool`!
  -- Let's formalize this cleanly!
  let inSameBlock (s i : Fin n) : Prop :=
    s.val ≤ i.val ∧ ∀ (u : ℕ) (hu : s.val + u < i.val), (⟨s.val + u, by omega⟩ : Fin (n - 1)) ∈ S
  have hblock_start (i : Fin n) : ∃ s ∈ starts, inSameBlock s i := by
    -- Induction on `i.val`
    have aux : ∀ (k : ℕ) (hk : k < n), ∃ s ∈ starts, inSameBlock s ⟨k, hk⟩ := by
      intro k
      induction k with
      | zero =>
        intro hk
        exact ⟨⟨0, hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩,
          ⟨le_refl 0, fun u hu ↦ by simp at hu⟩⟩
      | succ k ih =>
        intro hk
        by_cases hmem : (⟨k, by omega⟩ : Fin (n - 1)) ∈ S
        · obtain ⟨s, hs, hle, hall⟩ := ih (by omega)
          refine ⟨s, hs, by dsimp at hle ⊢; omega, fun u hu ↦ ?_⟩
          by_cases hlt : s.val + u < k
          · exact hall u hlt
          · have heq : s.val + u = k := by dsimp at hle hu; omega
            exact (Fin.ext heq : (⟨s.val + u, by omega⟩ : Fin (n - 1)) = ⟨k, by omega⟩) ▸ hmem
        · refine ⟨⟨k + 1, hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr fun _ ↦ hmem⟩,
            ⟨le_refl _, fun u hu ↦ by dsimp at hu; omega⟩⟩
    exact aux i.val i.isLt
  have hblock_uniq {s₁ s₂ i : Fin n} (hs₁ : s₁ ∈ starts) (hs₂ : s₂ ∈ starts)
      (h1 : inSameBlock s₁ i) (h2 : inSameBlock s₂ i) : s₁ = s₂ := by
    by_contra hne
    have hlt_or : s₁.val < s₂.val ∨ s₂.val < s₁.val := by
      have : s₁.val ≠ s₂.val := fun h ↦ hne (Fin.ext h); omega
    rcases hlt_or with hlt | hlt
    · have hmem := h1.2 (s₂.val - 1 - s₁.val) (by omega)
      simp only [starts, isStart, Finset.mem_filter, Finset.mem_univ, true_and] at hs₂
      rcases hs₂ with h0 | hnot
      · omega
      · exact hnot (by omega) (by convert hmem using 1; apply Fin.ext; dsimp; omega)
    · have hmem := h2.2 (s₁.val - 1 - s₂.val) (by omega)
      simp only [starts, isStart, Finset.mem_filter, Finset.mem_univ, true_and] at hs₁
      rcases hs₁ with h0 | hnot
      · omega
      · exact hnot (by omega) (by convert hmem using 1; apply Fin.ext; dsimp; omega)
  let blockStartOf (i : Fin n) : starts := ⟨(hblock_start i).choose, (hblock_start i).choose_spec.1⟩
  have hblockStartOf_spec (i : Fin n) : inSameBlock (blockStartOf i).1 i :=
    (hblock_start i).choose_spec.2
  have hblockStartOf_eq {s : starts} {i : Fin n} (h : inSameBlock s.1 i) : blockStartOf i = s :=
    Subtype.ext (hblock_uniq (blockStartOf i).2 s.2 (hblockStartOf_spec i) h)
  -- Block size of `s ∈ starts`:
  let blockSize (s : starts) : ℕ := (Finset.univ.filter fun i : Fin n ↦ blockStartOf i = s).card
  -- For any `s ∈ starts`, the elements of `s`'s block are an interval `[s.val, s.val + blockSize s
  -- - 1]`.
  have hblock_interval (s : starts) : ∀ i : Fin n,
      blockStartOf i = s ↔ s.1.val ≤ i.val ∧ i.val < s.1.val + blockSize s := by
    -- Notice `{i | blockStartOf i = s}` is downward-closed above `s`: if `inSameBlock s i` and
    -- `s ≤ j ≤ i`, then `inSameBlock s j`!
    have hdown : ∀ j i : Fin n, s.1.val ≤ j.val → j.val ≤ i.val →
        blockStartOf i = s → blockStartOf j = s := by
      intro j i hsj hji hi
      have hsi : inSameBlock s.1 i := hi ▸ hblockStartOf_spec i
      exact hblockStartOf_eq ⟨hsj, fun u hu ↦ hsi.2 u (by omega)⟩
    have hself : blockStartOf s.1 = s :=
      hblockStartOf_eq ⟨le_refl _, fun u hu ↦ by omega⟩
    have hmem_iff_lt : ∀ i : Fin n, blockStartOf i = s ↔
        s.1.val ≤ i.val ∧ ∀ (j : Fin n), s.1.val ≤ j.val → j.val ≤ i.val → blockStartOf j = s := by
      intro i
      exact ⟨fun hi ↦ ⟨(hi ▸ hblockStartOf_spec i).1, fun j hsj hji ↦ hdown j i hsj hji hi⟩,
        fun ⟨_, h⟩ ↦ h i (by omega) (le_refl _)⟩
    -- Now the set `{i | blockStartOf i = s}` is a contiguous interval `[s.1.val, s.1.val +
    -- blockSize s)`.
    have hmax : ∀ i : Fin n, blockStartOf i = s → i.val < s.1.val + blockSize s := by
      intro i hi
      have hsub : (Finset.univ.filter fun j : Fin n ↦ s.1.val ≤ j.val ∧ j.val ≤ i.val) ⊆
          (Finset.univ.filter fun j : Fin n ↦ blockStartOf j = s) := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact hdown j i hj.1 hj.2 hi
      have hcard_le := Finset.card_le_card hsub
      have hcard_int : (Finset.univ.filter fun j : Fin n ↦ s.1.val ≤ j.val ∧ j.val ≤ i.val).card =
          i.val + 1 - s.1.val := by
        let emb : Fin (i.val + 1 - s.1.val) → Fin n := fun t ↦ ⟨s.1.val + t.val, by omega⟩
        have hemb : Function.Injective emb := fun a b h ↦
          Fin.ext (by have := congrArg Fin.val h; dsimp [emb] at this; omega)
        have himg : (Finset.univ.filter fun j : Fin n ↦ s.1.val ≤ j.val ∧ j.val ≤ i.val) =
            Finset.univ.image emb := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, emb]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨j.val - s.1.val, by omega⟩, Fin.ext (by dsimp; omega)⟩,
            fun ⟨t, ht⟩ ↦ by rw [← ht]; dsimp; omega⟩
        rw [himg, Finset.card_image_of_injective _ hemb, Finset.card_univ, Fintype.card_fin]
      rw [hcard_int] at hcard_le
      have hsi := (hi ▸ hblockStartOf_spec i).1
      change i.val + 1 - s.1.val ≤ blockSize s at hcard_le
      omega
    intro i
    constructor
    · intro hi; exact ⟨(hi ▸ hblockStartOf_spec i).1, hmax i hi⟩
    · rintro ⟨h1, h2⟩
      by_contra hne
      have hsub : (Finset.univ.filter fun j : Fin n ↦ blockStartOf j = s) ⊆
          (Finset.univ.filter fun j : Fin n ↦ s.1.val ≤ j.val ∧ j.val < i.val) := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        have hsj := (hj ▸ hblockStartOf_spec j).1
        refine ⟨hsj, ?_⟩
        by_contra hge
        exact hne (hdown i j h1 (by omega) hj)
      have hcard_le := Finset.card_le_card hsub
      have hcard_int : (Finset.univ.filter fun j : Fin n ↦ s.1.val ≤ j.val ∧ j.val < i.val).card =
          i.val - s.1.val := by
        let emb : Fin (i.val - s.1.val) → Fin n := fun t ↦ ⟨s.1.val + t.val, by omega⟩
        have hemb : Function.Injective emb := fun a b h ↦
          Fin.ext (by have := congrArg Fin.val h; dsimp [emb] at this; omega)
        have himg : (Finset.univ.filter fun j : Fin n ↦ s.1.val ≤ j.val ∧ j.val < i.val) =
            Finset.univ.image emb := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, emb]
          exact ⟨fun ⟨h1', h2'⟩ ↦ ⟨⟨j.val - s.1.val, by omega⟩, Fin.ext (by dsimp; omega)⟩,
            fun ⟨t, ht⟩ ↦ by rw [← ht]; dsimp; omega⟩
        rw [himg, Finset.card_image_of_injective _ hemb, Finset.card_univ, Fintype.card_fin]
      rw [hcard_int] at hcard_le
      change blockSize s ≤ i.val - s.1.val at hcard_le
      omega
  -- Now establish the exact cardinality via bijection with `Equiv.Perm starts × (runStarts →
  -- Bool)`!
  have hsum_sizes : ∑ s : starts, blockSize s = n := by
    have hpart := Finset.card_eq_sum_card_fiberwise
      (f := blockStartOf) (s := Finset.univ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
    simp only [Finset.card_univ, Fintype.card_fin] at hpart
    exact hpart.symm
  have hblock_le_n (s : starts) : s.1.val + blockSize s ≤ n := by
    have hsub : (Finset.univ.filter fun j : Fin n ↦ blockStartOf j = s) ⊆
        (Finset.univ.filter fun j : Fin n ↦ s.1.val ≤ j.val) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact (hj ▸ hblockStartOf_spec j).1
    have hcard_le := Finset.card_le_card hsub
    have hcard_ge : (Finset.univ.filter fun j : Fin n ↦ s.1.val ≤ j.val).card = n - s.1.val := by
      let emb : Fin (n - s.1.val) → Fin n := fun t ↦ ⟨s.1.val + t.val, by omega⟩
      have hemb : Function.Injective emb := fun a b h ↦
        Fin.ext (by have hv := congrArg Fin.val h; dsimp [emb] at hv; omega)
      have himg : (Finset.univ.filter fun j : Fin n ↦ s.1.val ≤ j.val) = Finset.univ.image emb := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, emb]
        exact ⟨fun h ↦ ⟨⟨j.val - s.1.val, by omega⟩, Fin.ext (by dsimp; omega)⟩,
          fun ⟨t, ht⟩ ↦ by rw [← ht]; dsimp; omega⟩
      rw [himg, Finset.card_image_of_injective _ hemb, Finset.card_univ, Fintype.card_fin]
    rw [hcard_ge] at hcard_le
    change blockSize s ≤ n - s.1.val at hcard_le
    have := s.1.isLt; omega
  -- Helper: on any permutation `σ` respecting `S`, the step direction is constant on each block!
  let respectsS (σ : Equiv.Perm (Fin n)) : Prop :=
    ∀ i ∈ S, (σ ⟨i.val, by omega⟩).val + 1 = (σ ⟨i.val + 1, by omega⟩).val ∨
      (σ ⟨i.val + 1, by omega⟩).val + 1 = (σ ⟨i.val, by omega⟩).val
  have hdir_const : ∀ (σ : Equiv.Perm (Fin n)), respectsS σ → ∀ (s : starts) (t : ℕ)
      (ht : t + 1 < blockSize s),
      let b0 : Fin n := s.1
      let b1 : Fin n := ⟨s.1.val + 1, by have := hblock_le_n s; omega⟩
      let bt : Fin n := ⟨s.1.val + t, by have := hblock_le_n s; omega⟩
      let bt1 : Fin n := ⟨s.1.val + t + 1, by have := hblock_le_n s; omega⟩
      ((σ b0).val + 1 = (σ b1).val →
        (σ bt).val = (σ b0).val + t ∧ (σ bt1).val = (σ b0).val + t + 1) ∧
      ((σ b1).val + 1 = (σ b0).val →
        (σ bt).val + t = (σ b0).val ∧ (σ bt1).val + (t + 1) = (σ b0).val) := by
    intro σ hσ s t
    have hle_n : s.1.val + blockSize s ≤ n := hblock_le_n s
    induction t with
    | zero =>
      intro _
      have hb0 : (⟨s.1.val + 0, by omega⟩ : Fin n) = s.1 := Fin.ext (by dsimp)
      have hb1 : (⟨s.1.val + 0 + 1, by omega⟩ : Fin n) = ⟨s.1.val + 1, by omega⟩ :=
        Fin.ext (by dsimp)
      exact ⟨fun h ↦ ⟨by rw [hb0]; omega, by rw [hb1]; omega⟩,
        fun h ↦ ⟨by rw [hb0]; omega, by rw [hb1]; omega⟩⟩
    | succ t ih =>
      intro ht
      obtain ⟨hup, hdn⟩ := ih (by omega)
      have hmem_S : (⟨s.1.val + t + 1, by omega⟩ : Fin (n - 1)) ∈ S := by
        have hbt2 : blockStartOf ⟨s.1.val + t + 2, by omega⟩ = s :=
          (hblock_interval s _).mpr ⟨by dsimp; omega, by dsimp; omega⟩
        exact (hbt2 ▸ hblockStartOf_spec ⟨s.1.val + t + 2, by omega⟩).2 (t + 1) (by dsimp; omega)
      have hstep := hσ ⟨s.1.val + t + 1, by omega⟩ hmem_S
      have hidx1 : (⟨s.1.val + (t + 1), by omega⟩ : Fin n) = ⟨s.1.val + t + 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have hidx2 : (⟨s.1.val + (t + 1) + 1, by omega⟩ : Fin n) = ⟨s.1.val + t + 2, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have hidx2' : (⟨s.1.val + t + 1 + 1, by omega⟩ : Fin n) = ⟨s.1.val + t + 2, by omega⟩ :=
        Fin.ext (by dsimp)
      have hstep' : (σ ⟨s.1.val + t + 1, by omega⟩).val + 1 = (σ ⟨s.1.val + t + 2, by omega⟩).val ∨
          (σ ⟨s.1.val + t + 2, by omega⟩).val + 1 = (σ ⟨s.1.val + t + 1, by omega⟩).val := by
        dsimp at hstep; rwa [hidx2'] at hstep
      constructor
      · intro h01
        obtain ⟨ht_eq, ht1_eq⟩ := hup h01
        refine ⟨by rw [hidx1]; exact ht1_eq, ?_⟩
        rw [hidx2]
        rcases hstep' with hpos | hneg
        · omega
        · exfalso
          have hinj : (⟨s.1.val + t, by omega⟩ : Fin n) = ⟨s.1.val + t + 2, by omega⟩ :=
            σ.injective (Fin.ext (by omega))
          have := congrArg Fin.val hinj; simp at this
      · intro h10
        obtain ⟨ht_eq, ht1_eq⟩ := hdn h10
        refine ⟨by rw [hidx1]; exact ht1_eq, ?_⟩
        rw [hidx2]
        rcases hstep' with hpos | hneg
        · exfalso
          have hinj : (⟨s.1.val + t, by omega⟩ : Fin n) = ⟨s.1.val + t + 2, by omega⟩ :=
            σ.injective (Fin.ext (by omega))
          have := congrArg Fin.val hinj; simp at this
        · omega
  have hblockSize_pos (s : starts) : 0 < blockSize s := by
    have : blockStartOf s.1 = s := hblockStartOf_eq ⟨le_refl _, fun _ hu ↦ by omega⟩
    exact Finset.card_pos.mpr ⟨s.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, this⟩⟩
  have hrunStart_iff (s : starts) : s.1 ∈ runStarts ↔ 2 ≤ blockSize s := by
    simp only [runStarts, Finset.mem_filter, s.2, true_and]
    constructor
    · rintro ⟨h, hmem⟩
      have h1 : blockStartOf ⟨s.1.val + 1, by omega⟩ = s :=
        hblockStartOf_eq ⟨by dsimp; omega, fun u hu ↦ by
          have hu0 : u = 0 := by dsimp at hu; omega
          subst hu0; simpa using hmem⟩
      have := (hblock_interval s ⟨s.1.val + 1, by omega⟩).mp h1
      dsimp at this; omega
    · intro h2
      have hlt : s.1.val < n - 1 := by have := hblock_le_n s; omega
      refine ⟨hlt, ?_⟩
      have h1 : blockStartOf ⟨s.1.val + 1, by omega⟩ = s :=
        (hblock_interval s _).mpr ⟨by dsimp; omega, by dsimp; omega⟩
      exact (h1 ▸ hblockStartOf_spec ⟨s.1.val + 1, by omega⟩).2 0 (by dsimp; omega)
  -- Define the bijection `{σ | respectsS σ} ≃ (starts ≃ Fin starts.card) × (runStarts → Bool)`!
  -- Using `starts ≃ Fin starts.card` (whose cardinality is `(starts.card)! = (n - S.card)!`)
  -- makes `offset` and sorting by `blockMin` completely elementary!
  let offset (π : starts ≃ Fin starts.card) (s : starts) : ℕ :=
    ∑ t ∈ Finset.univ.filter (fun t : starts ↦ π t < π s), blockSize t
  have hoffset_disj (π : starts ≃ Fin starts.card) {s₁ s₂ : starts} (hlt : π s₁ < π s₂) :
      offset π s₁ + blockSize s₁ ≤ offset π s₂ := by
    have hsub : insert s₁ (Finset.univ.filter fun t : starts ↦ π t < π s₁) ⊆
        (Finset.univ.filter fun t : starts ↦ π t < π s₂) := by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      rcases ht with rfl | ht
      · exact hlt
      · exact lt_trans ht hlt
    have hnot : s₁ ∉ Finset.univ.filter (fun t : starts ↦ π t < π s₁) := by simp
    have hle := Finset.sum_le_sum_of_subset (f := blockSize) hsub
    rw [Finset.sum_insert hnot] at hle
    change blockSize s₁ + offset π s₁ ≤ offset π s₂ at hle; omega
  have hoffset_bound (π : starts ≃ Fin starts.card) (s : starts) :
      offset π s + blockSize s ≤ n := by
    have hsub : insert s (Finset.univ.filter fun t : starts ↦ π t < π s) ⊆ Finset.univ :=
      Finset.subset_univ _
    have hnot : s ∉ Finset.univ.filter (fun t : starts ↦ π t < π s) := by simp
    have hle := Finset.sum_le_sum_of_subset (f := blockSize) hsub
    rw [Finset.sum_insert hnot, hsum_sizes] at hle
    change blockSize s + offset π s ≤ n at hle; omega
  let blockMinOf (σ : Equiv.Perm (Fin n)) (s : starts) : ℕ :=
    if h : s.1 ∈ runStarts then
      if (σ s.1).val < (σ ⟨s.1.val + 1, by
        have := (hrunStart_iff s).mp h; have := hblock_le_n s; omega⟩).val then
        (σ s.1).val
      else (σ s.1).val - (blockSize s - 1)
    else (σ s.1).val
  have hbuild_bij :
      Fintype.card {σ : Equiv.Perm (Fin n) // respectsS σ} =
        Fintype.card ((starts ≃ Fin starts.card) × (runStarts → Bool)) := by
    refine Fintype.card_congr
      { toFun := fun ⟨σ, hσ⟩ ↦
          have hmin_inj : Function.Injective (blockMinOf σ) := by
            intro s₁ s₂ h
            by_contra hne
            have hatt (s : starts) :
                ∃ i : Fin n, blockStartOf i = s ∧ (σ i).val = blockMinOf σ s := by
              by_cases hrun : s.1 ∈ runStarts
              · have h2 := (hrunStart_iff s).mp hrun
                have hlt_n := hblock_le_n s
                have hmemS : (⟨s.1.val, by omega⟩ : Fin (n - 1)) ∈ S := by
                  have h1 := (hblock_interval s ⟨s.1.val +
                    1, by omega⟩).mpr ⟨by dsimp; omega, by dsimp; omega⟩
                  exact (h1 ▸ hblockStartOf_spec ⟨s.1.val + 1, by omega⟩).2 0 (by dsimp; omega)
                rcases hσ ⟨s.1.val, by omega⟩ hmemS with hup | hdn
                · refine ⟨s.1, hblockStartOf_eq ⟨le_refl _, fun _ hu ↦ by omega⟩, ?_⟩
                  have hup' : (σ s.1).val + 1 = (σ ⟨s.1.val + 1, by omega⟩).val := hup
                  simp only [blockMinOf, hrun, ↓reduceDIte]
                  split_ifs <;> omega
                · refine ⟨⟨s.1.val + (blockSize s - 1), by omega⟩,
                    (hblock_interval s _).mpr ⟨by dsimp; omega, by dsimp; omega⟩, ?_⟩
                  have ⟨_, hval⟩ := (hdir_const σ hσ s (blockSize s - 2) (by omega)).2 hdn
                  have hdn' : (σ ⟨s.1.val + 1, by omega⟩).val + 1 = (σ s.1).val := hdn
                  have hbm : blockMinOf σ s = (σ s.1).val - (blockSize s - 1) := by
                    simp only [blockMinOf, hrun, ↓reduceDIte]
                    split_ifs <;> omega
                  rw [hbm]
                  have heq : (⟨s.1.val + (blockSize s - 1), by omega⟩ : Fin n) =
                      ⟨s.1.val + (blockSize s - 2) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
                  rw [heq]; omega
              · exact ⟨s.1, hblockStartOf_eq ⟨le_refl _, fun _ hu ↦ by omega⟩,
                  by simp [blockMinOf, hrun]⟩
            obtain ⟨i₁, hi₁, hvi₁⟩ := hatt s₁
            obtain ⟨i₂, hi₂, hvi₂⟩ := hatt s₂
            have heq_i : i₁ = i₂ := σ.injective (Fin.ext (hvi₁.trans (h.trans hvi₂.symm)))
            exact hne (hi₁.symm.trans (heq_i ▸ hi₂))
          let rankFn (s : starts) : Fin starts.card :=
            ⟨(Finset.univ.filter fun t : starts ↦ blockMinOf σ t < blockMinOf σ s).card, by
              have hss :
                  (Finset.univ.filter fun t : starts ↦ blockMinOf σ t < blockMinOf σ s) ⊂
                    Finset.univ :=
                Finset.ssubset_univ_iff.mpr fun h ↦ by
                  have : s ∈ Finset.univ.filter
                      (fun t : starts ↦ blockMinOf σ t < blockMinOf σ s) := by
                    rw [h]; exact Finset.mem_univ s
                  simp at this
              have := Finset.card_lt_card hss
              simpa [Fintype.card_coe] using this⟩
          have hrank_inj : Function.Injective rankFn := by
            intro s₁ s₂ heq
            by_contra hne
            have hlt_or : blockMinOf σ s₁ < blockMinOf σ s₂ ∨
                blockMinOf σ s₂ < blockMinOf σ s₁ :=
              lt_or_gt_of_ne fun h ↦ hne (hmin_inj h)
            have hval : (Finset.univ.filter fun t : starts ↦
                  blockMinOf σ t < blockMinOf σ s₁).card =
                (Finset.univ.filter fun t : starts ↦
                  blockMinOf σ t < blockMinOf σ s₂).card :=
              congrArg Fin.val heq
            rcases hlt_or with hlt | hlt
            · have hss : (Finset.univ.filter fun t : starts ↦ blockMinOf σ t < blockMinOf σ s₁) ⊂
                  (Finset.univ.filter fun t : starts ↦ blockMinOf σ t < blockMinOf σ s₂) := by
                refine Finset.ssubset_iff_subset_ne.mpr ⟨fun t ht ↦ ?_, fun h ↦ ?_⟩
                · simp only [Finset.mem_filter, Finset.mem_univ,
                  true_and] at ht ⊢; exact lt_trans ht hlt
                · have : s₁ ∈ Finset.univ.filter
                      (fun t : starts ↦ blockMinOf σ t < blockMinOf σ s₁) := by
                    rw [h]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
                  simp at this
              have := Finset.card_lt_card hss; omega
            · have hss : (Finset.univ.filter fun t : starts ↦ blockMinOf σ t < blockMinOf σ s₂) ⊂
                  (Finset.univ.filter fun t : starts ↦ blockMinOf σ t < blockMinOf σ s₁) := by
                refine Finset.ssubset_iff_subset_ne.mpr ⟨fun t ht ↦ ?_, fun h ↦ ?_⟩
                · simp only [Finset.mem_filter, Finset.mem_univ,
                  true_and] at ht ⊢; exact lt_trans ht hlt
                · have : s₂ ∈ Finset.univ.filter
                      (fun t : starts ↦ blockMinOf σ t < blockMinOf σ s₂) := by
                    rw [h]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
                  simp at this
              have := Finset.card_lt_card hss; omega
          let π : starts ≃ Fin starts.card :=
            Equiv.ofBijective rankFn ((Fintype.bijective_iff_injective_and_card rankFn).mpr
              ⟨hrank_inj, by simp⟩)
          let ori : runStarts → Bool := fun s ↦
            decide ((σ s.1).val < (σ ⟨s.1.val + 1, by
              have := (hrunStart_iff ⟨s.1, (Finset.mem_filter.mp s.2).1⟩).mp s.2
              have := hblock_le_n ⟨s.1, (Finset.mem_filter.mp s.2).1⟩; dsimp at *; omega⟩).val)
          (π, ori)
        invFun := fun ⟨π, ori⟩ ↦
          let f : Fin n → Fin n := fun i ↦
            let s := blockStartOf i
            let d := i.val - s.1.val
            if h : s.1 ∈ runStarts then
              if ori ⟨s.1, h⟩ then
                ⟨offset π s + d, by
                  have := (hblock_interval s i).mp rfl
                  have := hoffset_bound π s; omega⟩
              else
                ⟨offset π s + (blockSize s - 1 - d), by
                  have := (hblock_interval s i).mp rfl
                  have := hoffset_bound π s; omega⟩
            else
              ⟨offset π s, by
                have := hblockSize_pos s; have := hoffset_bound π s; omega⟩
          have hf_inj : Function.Injective f := by
            intro i j hij
            have hval := congrArg Fin.val hij
            set si := blockStartOf i; set sj := blockStartOf j
            have hbi := (hblock_interval si i).mp rfl
            have hbj := (hblock_interval sj j).mp rfl
            have hfi : offset π si ≤ (f i).val ∧ (f i).val < offset π si + blockSize si := by
              have hpos := hblockSize_pos si
              simp only [f, apply_dite Fin.val, apply_ite Fin.val]
              split_ifs <;> dsimp [si] at * <;> omega
            have hfj : offset π sj ≤ (f j).val ∧ (f j).val < offset π sj + blockSize sj := by
              have hpos := hblockSize_pos sj
              simp only [f, apply_dite Fin.val, apply_ite Fin.val]
              split_ifs <;> dsimp [sj] at * <;> omega
            have hs_eq : si = sj := by
              by_contra hne
              rcases lt_or_gt_of_ne (fun h ↦ hne (π.injective h)) with hlt | hlt
              · have := hoffset_disj π hlt; omega
              · have := hoffset_disj π hlt; omega
            simp only [f, apply_dite Fin.val, apply_ite Fin.val] at hval
            by_cases hrun : si.1 ∈ runStarts
            · have hrunj : sj.1 ∈ runStarts := hs_eq ▸ hrun
              change (if h : si.1 ∈ runStarts then _ else _) =
                (if h : sj.1 ∈ runStarts then _ else _) at hval
              simp only [hrun, hrunj, ↓reduceDIte] at hval
              simp only [show blockStartOf i = si from rfl, show blockStartOf j = sj from rfl,
                hs_eq] at hval
              have hsi_eq : si.1.val = sj.1.val := congrArg (fun x : starts ↦ x.1.val) hs_eq
              have hsz_eq : blockSize si = blockSize sj := congrArg blockSize hs_eq
              split_ifs at hval
              · exact Fin.ext (by omega)
              · exact Fin.ext (by omega)
            · have hsz1 : blockSize si = 1 := by
                have := hblockSize_pos si; have := (hrunStart_iff si).not.mp hrun; omega
              have hsz1j : blockSize sj = 1 := hs_eq ▸ hsz1
              have hsi_eq : si.1.val = sj.1.val := congrArg (fun x : starts ↦ x.1.val) hs_eq
              exact Fin.ext (by omega)
          let σ : Equiv.Perm (Fin n) :=
            Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩)
          have hσ : respectsS σ := by
            intro j hj
            set i0 : Fin n := ⟨j.val, by omega⟩
            set i1 : Fin n := ⟨j.val + 1, by omega⟩
            have hi0 : i0.val = j.val := rfl
            have hi1 : i1.val = j.val + 1 := rfl
            have hs_eq : blockStartOf i1 = blockStartOf i0 := by
              have hsp := hblockStartOf_spec i0
              exact hblockStartOf_eq ⟨by omega, fun u hu ↦ by
                by_cases hlt : (blockStartOf i0).1.val + u < j.val
                · exact hsp.2 u (by omega)
                · have heq : (blockStartOf i0).1.val + u = j.val := by omega
                  exact (Fin.ext heq : (⟨(blockStartOf i0).1.val + u, by omega⟩ : Fin (n - 1)) =
                    j) ▸ hj⟩
            have hrun : (blockStartOf i0).1 ∈ runStarts := by
              rw [hrunStart_iff]
              have h1 := (hblock_interval (blockStartOf i0) i1).mp hs_eq
              have h0 := (hblock_interval (blockStartOf i0) i0).mp rfl
              omega
            have h0 := (hblock_interval (blockStartOf i0) i0).mp rfl
            have h1 := (hblock_interval (blockStartOf i0) i1).mp hs_eq
            change (f i0).val + 1 = (f i1).val ∨ (f i1).val + 1 = (f i0).val
            simp only [f, hs_eq, hrun, ↓reduceDIte]
            cases ori ⟨(blockStartOf i0).1, hrun⟩
            · right; simp only [Bool.false_eq_true, ↓reduceIte]; dsimp [i0, i1] at h0 h1 ⊢; omega
            · left; simp only [↓reduceIte]; dsimp [i0, i1] at h0 h1 ⊢; omega
          ⟨σ, hσ⟩
        left_inv := fun ⟨σ, hσ⟩ ↦ by
          -- Both permutations have the exact same blockMin, block order, and orientations!
          apply Subtype.ext; apply Equiv.ext; intro i
          -- Note: `f i` recovers `σ i` because `offset π s = blockMin s`!
          let blockMin : starts → ℕ := blockMinOf σ
          have hblock_vals (s : starts) (x : Fin n) (hx : blockStartOf x = s) :
              blockMin s ≤ (σ x).val ∧ (σ x).val < blockMin s + blockSize s := by
            have hbx := (hblock_interval s x).mp hx
            by_cases hrun : s.1 ∈ runStarts
            · have h2 := (hrunStart_iff s).mp hrun
              have hlt_n := hblock_le_n s
              have hmemS : (⟨s.1.val, by omega⟩ : Fin (n - 1)) ∈ S := by
                have h1 := (hblock_interval s ⟨s.1.val +
                  1, by omega⟩).mpr ⟨by dsimp; omega, by dsimp; omega⟩
                exact (h1 ▸ hblockStartOf_spec ⟨s.1.val + 1, by omega⟩).2 0 (by dsimp; omega)
              rcases hσ ⟨s.1.val, by omega⟩ hmemS with hup | hdn
              · have hup' : (σ s.1).val + 1 = (σ ⟨s.1.val + 1, by omega⟩).val := hup
                have hbm : blockMin s = (σ s.1).val := by
                  simp only [blockMin, blockMinOf, hrun, ↓reduceDIte]
                  split_ifs <;> omega
                rw [hbm]
                by_cases hlast : x.val = s.1.val + (blockSize s - 1)
                · have ⟨_, hval⟩ := (hdir_const σ hσ s (blockSize s - 2) (by omega)).1 hup
                  have hx_eq : x = ⟨s.1.val + (blockSize s - 2) + 1, by omega⟩ :=
                    Fin.ext (by dsimp; omega)
                  rw [hx_eq, hval]; omega
                · have ⟨hval, _⟩ := (hdir_const σ hσ s (x.val - s.1.val) (by omega)).1 hup
                  have hx_eq : x = ⟨s.1.val + (x.val - s.1.val), by omega⟩ :=
                    Fin.ext (by dsimp; omega)
                  rw [hx_eq, hval]; omega
              · have hdn' : (σ ⟨s.1.val + 1, by omega⟩).val + 1 = (σ s.1).val := hdn
                have hbm : blockMin s = (σ s.1).val - (blockSize s - 1) := by
                  simp only [blockMin, blockMinOf, hrun, ↓reduceDIte]
                  split_ifs <;> omega
                have hge_sz : blockSize s - 1 ≤ (σ s.1).val := by
                  have ⟨_, hval⟩ := (hdir_const σ hσ s (blockSize s - 2) (by omega)).2 hdn; omega
                rw [hbm]
                by_cases hlast : x.val = s.1.val + (blockSize s - 1)
                · have ⟨_, hval⟩ := (hdir_const σ hσ s (blockSize s - 2) (by omega)).2 hdn
                  have hx_eq : x = ⟨s.1.val + (blockSize s - 2) + 1, by omega⟩ :=
                    Fin.ext (by dsimp; omega)
                  rw [hx_eq]; omega
                · have ⟨hval, _⟩ := (hdir_const σ hσ s (x.val - s.1.val) (by omega)).2 hdn
                  have hx_eq : x = ⟨s.1.val + (x.val - s.1.val), by omega⟩ :=
                    Fin.ext (by dsimp; omega)
                  rw [hx_eq]; omega
            · have hsz1 : blockSize s = 1 := by
                have := hblockSize_pos s; have := (hrunStart_iff s).not.mp hrun; omega
              have hx_eq : x = s.1 := Fin.ext (by omega)
              rw [hx_eq]; simp [blockMin, blockMinOf, hrun, hsz1]
          -- Show `blockMin s` equals the sum of sizes of blocks with smaller `blockMin`!
          have hbm_eq_offset (s : starts) :
              (∑ t ∈ Finset.univ.filter (fun t : starts ↦ blockMin t < blockMin s), blockSize t) =
                blockMin s := by
            have hbi : (Finset.univ.filter fun x : Fin n ↦ (σ x).val < blockMin s).card =
              blockMin s := by
              have himg : (Finset.univ.filter fun x : Fin n ↦ (σ x).val < blockMin s) =
                  (Finset.univ.filter fun y : Fin n ↦ y.val < blockMin s).image σ.symm := by
                ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
                exact ⟨fun h ↦ ⟨σ x, h, σ.symm_apply_apply x⟩, fun ⟨y, hy,
                  hyx⟩ ↦ by rw [← hyx]; simpa using hy⟩
              rw [himg, Finset.card_image_of_injective _ σ.symm.injective]
              have hbm_le : blockMin s ≤ n := by
                have := hblock_vals s s.1 (hblockStartOf_eq ⟨le_refl _, fun _ hu ↦ by omega⟩)
                have := (σ s.1).isLt; omega
              let emb : Fin (blockMin s) → Fin n := fun t ↦ ⟨t.val, by omega⟩
              have hemb : Function.Injective emb := fun a b h ↦
                Fin.ext (by simpa using congrArg Fin.val h)
              have himg2 : (Finset.univ.filter fun y : Fin n ↦ y.val < blockMin s) =
                Finset.univ.image emb := by
                ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
                  emb]
                exact ⟨fun h ↦ ⟨⟨y.val, h⟩, Fin.ext rfl⟩, fun ⟨t, ht⟩ ↦ by rw [← ht]; exact t.isLt⟩
              rw [himg2, Finset.card_image_of_injective _ hemb, Finset.card_univ, Fintype.card_fin]
            have hpart := Finset.card_eq_sum_card_fiberwise
              (f := blockStartOf) (s := Finset.univ.filter fun x : Fin n ↦ (σ x).val < blockMin s)
              (t := Finset.univ.filter fun t : starts ↦ blockMin t < blockMin s)
              (fun x hx ↦ by
                simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
                exact lt_of_le_of_lt (hblock_vals (blockStartOf x) x rfl).1 hx)
            rw [hbi] at hpart
            refine (Finset.sum_congr rfl fun t ht ↦ Eq.symm ?_).trans hpart.symm
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
            congr 1; ext x
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · exact And.right
            · intro hx
              refine ⟨?_, hx⟩
              -- Any two blocks have disjoint value intervals: if `blockMin t < blockMin s`,
              -- then `blockMin t + blockSize t ≤ blockMin s`!
              by_contra hge; push Not at hge
              have hval_t := hblock_vals t x hx
              -- `blockMin s` is attained at some `xs` in `s`'s block, and `blockMin s` lies in
              -- `[blockMin t, blockMin t + blockSize t)`!
              have hbm_in_t : ∃ y : Fin n, blockStartOf y = t ∧ (σ y).val = blockMin s := by
                -- Since `σ x ≥ blockMin s > blockMin t` and `t`'s block takes all consecutive
                -- values
                -- from `blockMin t` up to `blockMin t + blockSize t - 1`, `blockMin s` is hit!
                by_cases hrun : t.1 ∈ runStarts
                · have h2 := (hrunStart_iff t).mp hrun
                  have hlt_n := hblock_le_n t
                  have hmemS : (⟨t.1.val, by omega⟩ : Fin (n - 1)) ∈ S := by
                    have h1 := (hblock_interval t ⟨t.1.val +
                      1, by omega⟩).mpr ⟨by dsimp; omega, by dsimp; omega⟩
                    exact (h1 ▸ hblockStartOf_spec ⟨t.1.val + 1, by omega⟩).2 0 (by dsimp; omega)
                  rcases hσ ⟨t.1.val, by omega⟩ hmemS with hup | hdn
                  · have hup' : (σ t.1).val + 1 = (σ ⟨t.1.val + 1, by omega⟩).val := hup
                    have hbm_t : blockMin t = (σ t.1).val := by
                      simp only [blockMin, blockMinOf, hrun, ↓reduceDIte]; split_ifs <;> omega
                    let d := blockMin s - blockMin t
                    have hd_lt : d < blockSize t := by omega
                    refine ⟨⟨t.1.val + d, by omega⟩,
                      (hblock_interval t _).mpr ⟨by dsimp; omega, by dsimp; omega⟩, ?_⟩
                    by_cases hlast : d = blockSize t - 1
                    · have ⟨_, hv⟩ := (hdir_const σ hσ t (blockSize t - 2) (by omega)).1 hup
                      have heq : (⟨t.1.val + d, by omega⟩ : Fin n) =
                        ⟨t.1.val + (blockSize t - 2) + 1, by omega⟩ :=
                        Fin.ext (by dsimp; omega)
                      rw [heq, hv]; omega
                    · have ⟨hv, _⟩ := (hdir_const σ hσ t d (by omega)).1 hup; rw [hv]; omega
                  · have hdn' : (σ ⟨t.1.val + 1, by omega⟩).val + 1 = (σ t.1).val := hdn
                    have hbm_t : blockMin t = (σ t.1).val - (blockSize t - 1) := by
                      simp only [blockMin, blockMinOf, hrun, ↓reduceDIte]; split_ifs <;> omega
                    have hge_sz : blockSize t - 1 ≤ (σ t.1).val := by
                      have ⟨_, hv⟩ := (hdir_const σ hσ t (blockSize t - 2) (by omega)).2 hdn; omega
                    let d := (σ t.1).val - blockMin s
                    have hd_lt : d < blockSize t := by omega
                    refine ⟨⟨t.1.val + d, by omega⟩,
                      (hblock_interval t _).mpr ⟨by dsimp; omega, by dsimp; omega⟩, ?_⟩
                    by_cases hlast : d = blockSize t - 1
                    · have ⟨_, hv⟩ := (hdir_const σ hσ t (blockSize t - 2) (by omega)).2 hdn
                      have heq : (⟨t.1.val + d, by omega⟩ : Fin n) =
                        ⟨t.1.val + (blockSize t - 2) + 1, by omega⟩ :=
                        Fin.ext (by dsimp; omega)
                      rw [heq]; omega
                    · have ⟨hv, _⟩ := (hdir_const σ hσ t d (by omega)).2 hdn; omega
                · have hsz1 : blockSize t = 1 := by
                    have := hblockSize_pos t; have := (hrunStart_iff t).not.mp hrun; omega
                  omega
              have hatt_s : ∃ y : Fin n, blockStartOf y = s ∧ (σ y).val = blockMin s := by
                by_cases hrun : s.1 ∈ runStarts
                · have h2 := (hrunStart_iff s).mp hrun
                  have hlt_n := hblock_le_n s
                  have hmemS : (⟨s.1.val, by omega⟩ : Fin (n - 1)) ∈ S := by
                    have h1 := (hblock_interval s ⟨s.1.val +
                      1, by omega⟩).mpr ⟨by dsimp; omega, by dsimp; omega⟩
                    exact (h1 ▸ hblockStartOf_spec ⟨s.1.val + 1, by omega⟩).2 0 (by dsimp; omega)
                  rcases hσ ⟨s.1.val, by omega⟩ hmemS with hup | hdn
                  · have hup' : (σ s.1).val + 1 = (σ ⟨s.1.val + 1, by omega⟩).val := hup
                    exact ⟨s.1, hblockStartOf_eq ⟨le_refl _, fun _ hu ↦ by omega⟩, by
                      simp only [blockMin, blockMinOf, hrun, ↓reduceDIte]; split_ifs <;> omega⟩
                  · have hdn' : (σ ⟨s.1.val + 1, by omega⟩).val + 1 = (σ s.1).val := hdn
                    refine ⟨⟨s.1.val + (blockSize s - 1), by omega⟩,
                      (hblock_interval s _).mpr ⟨by dsimp; omega, by dsimp; omega⟩, ?_⟩
                    have ⟨_, hv⟩ := (hdir_const σ hσ s (blockSize s - 2) (by omega)).2 hdn
                    have hbm_s : blockMin s = (σ s.1).val - (blockSize s - 1) := by
                      simp only [blockMin, blockMinOf, hrun, ↓reduceDIte]; split_ifs <;> omega
                    rw [hbm_s]
                    have heq : (⟨s.1.val + (blockSize s - 1), by omega⟩ : Fin n) =
                        ⟨s.1.val + (blockSize s - 2) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
                    rw [heq]; omega
                · exact ⟨s.1, hblockStartOf_eq ⟨le_refl _, fun _ hu ↦ by omega⟩,
                    by simp [blockMin, blockMinOf, hrun]⟩
              obtain ⟨yt, hyt, hvyt⟩ := hbm_in_t
              obtain ⟨ys, hys, hvys⟩ := hatt_s
              have heq_y : yt = ys := σ.injective (Fin.ext (hvyt.trans hvys.symm))
              have hts : t = s := hyt.symm.trans (heq_y ▸ hys)
              rw [hts] at ht; exact lt_irrefl _ ht
          -- Now evaluate `f i = σ i` using `hbm_eq_offset (blockStartOf i)`!
          let s := blockStartOf i
          have hfilt_rank : ∀ s' : starts,
              (Finset.univ.filter fun t : starts ↦
                (Finset.univ.filter fun u : starts ↦ blockMin u < blockMin t).card <
                (Finset.univ.filter fun u : starts ↦ blockMin u < blockMin s').card) =
              (Finset.univ.filter fun t : starts ↦ blockMin t < blockMin s') := by
            intro s'; ext t
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · intro hlt
              by_contra hge
              have hsub : (Finset.univ.filter fun u : starts ↦ blockMin u < blockMin s') ⊆
                  (Finset.univ.filter fun u : starts ↦ blockMin u < blockMin t) := by
                intro u hu; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢; omega
              have := Finset.card_le_card hsub; omega
            · intro hlt
              have hss : (Finset.univ.filter fun u : starts ↦ blockMin u < blockMin t) ⊂
                  (Finset.univ.filter fun u : starts ↦ blockMin u < blockMin s') := by
                refine Finset.ssubset_iff_subset_ne.mpr ⟨fun u hu ↦ ?_, fun h ↦ ?_⟩
                · simp only [Finset.mem_filter, Finset.mem_univ,
                  true_and] at hu ⊢; exact lt_trans hu hlt
                · have : t ∈ Finset.univ.filter (fun u : starts ↦ blockMin u < blockMin t) := by
                    rw [h]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
                  simp at this
              exact Finset.card_lt_card hss
          have hoff_s : ∑ t ∈ Finset.univ.filter (fun t : starts ↦
              (Finset.univ.filter fun u : starts ↦ blockMinOf σ u < blockMinOf σ t).card <
              (Finset.univ.filter fun u : starts ↦ blockMinOf σ u < blockMinOf σ s).card),
              blockSize t = blockMin s := by
            change ∑ t ∈ Finset.univ.filter (fun t : starts ↦
              (Finset.univ.filter fun u : starts ↦ blockMin u < blockMin t).card <
              (Finset.univ.filter fun u : starts ↦ blockMin u < blockMin s).card),
              blockSize t = blockMin s
            rw [hfilt_rank s]; exact hbm_eq_offset s
          have hbi := (hblock_interval s i).mp rfl
          have hs_eq : blockStartOf i = s := rfl
          apply Fin.ext
          rw [Equiv.ofBijective_apply]
          simp only [apply_dite Fin.val, apply_ite Fin.val]
          by_cases hrun : s.1 ∈ runStarts
          · simp only [hs_eq, hrun, ↓reduceDIte]
            have h2 := (hrunStart_iff s).mp hrun
            have hlt_n := hblock_le_n s
            have hmemS : (⟨s.1.val, by omega⟩ : Fin (n - 1)) ∈ S := by
              have h1 := (hblock_interval s ⟨s.1.val +
                1, by omega⟩).mpr ⟨by dsimp; omega, by dsimp; omega⟩
              exact (h1 ▸ hblockStartOf_spec ⟨s.1.val + 1, by omega⟩).2 0 (by dsimp; omega)
            rcases hσ ⟨s.1.val, by omega⟩ hmemS with hup | hdn
            · have hup' : (σ s.1).val + 1 = (σ ⟨s.1.val + 1, by omega⟩).val := hup
              split_ifs with hcond
              · simp only [offset, Equiv.ofBijective_apply, Fin.mk_lt_mk, hoff_s]
                have hbm : blockMin s = (σ s.1).val := by simp [blockMin, blockMinOf, hrun]; omega
                rw [hbm]
                by_cases hlast : i.val = s.1.val + (blockSize s - 1)
                · have ⟨_, hv⟩ := (hdir_const σ hσ s (blockSize s - 2) (by omega)).1 hup
                  have heq : i = ⟨s.1.val + (blockSize s - 2) + 1, by omega⟩ :=
                    Fin.ext (by dsimp; omega)
                  rw [heq, hv]; omega
                · have ⟨hv, _⟩ := (hdir_const σ hσ s (i.val - s.1.val) (by omega)).1 hup
                  have heq : i = ⟨s.1.val + (i.val - s.1.val), by omega⟩ :=
                    Fin.ext (by dsimp; omega)
                  rw [heq, hv]; dsimp; omega
              · exfalso
                exact hcond (decide_eq_true (by omega))
            · have hdn' : (σ ⟨s.1.val + 1, by omega⟩).val + 1 = (σ s.1).val := hdn
              split_ifs with hcond
              · exfalso
                have hlt_bad : (σ s.1).val < (σ ⟨s.1.val + 1, by omega⟩).val :=
                  of_decide_eq_true hcond
                omega
              · simp only [offset, Equiv.ofBijective_apply, Fin.mk_lt_mk, hoff_s]
                have hbm : blockMin s = (σ s.1).val - (blockSize s - 1) := by
                  simp [blockMin, blockMinOf, hrun]; omega
                have hge_sz : blockSize s - 1 ≤ (σ s.1).val := by
                  have ⟨_, hv⟩ := (hdir_const σ hσ s (blockSize s - 2) (by omega)).2 hdn; omega
                rw [hbm]
                by_cases hlast : i.val = s.1.val + (blockSize s - 1)
                · have ⟨_, hv⟩ := (hdir_const σ hσ s (blockSize s - 2) (by omega)).2 hdn
                  have heq : i = ⟨s.1.val + (blockSize s - 2) + 1, by omega⟩ :=
                    Fin.ext (by dsimp; omega)
                  rw [← heq] at hv; omega
                · have ⟨hv, _⟩ := (hdir_const σ hσ s (i.val - s.1.val) (by omega)).2 hdn
                  have heq : i = ⟨s.1.val + (i.val - s.1.val), by omega⟩ :=
                    Fin.ext (by dsimp; omega)
                  rw [← heq] at hv; omega
          · simp only [hs_eq, hrun, ↓reduceDIte]
            have hsz1 : blockSize s = 1 := by
              have := hblockSize_pos s; have := (hrunStart_iff s).not.mp hrun; omega
            simp only [offset, Equiv.ofBijective_apply, Fin.mk_lt_mk, hoff_s]
            have hi_eq : i = s.1 := Fin.ext (by omega)
            rw [hi_eq]; simp [blockMin, blockMinOf, hrun]
        right_inv := fun ⟨π, ori⟩ ↦ by
          apply Prod.ext
          · apply Equiv.ext; intro s
            -- `blockMin` of the constructed permutation is literally `offset π s`, whose rank is `π
            -- s`!
            have hbm_eq : ∀ t : starts,
                (if h : t.1 ∈ runStarts then
                  if (if h' : t.1 ∈ runStarts then
                      if ori ⟨t.1, h'⟩ then offset π t + (t.1.val - t.1.val)
                      else offset π t + (blockSize t - 1 - (t.1.val - t.1.val))
                    else offset π t) <
                    (if h' : (blockStartOf ⟨t.1.val + 1, by
                        have := (hrunStart_iff t).mp h; have :=
                          hblock_le_n t; omega⟩).1 ∈ runStarts then
                      if ori ⟨(blockStartOf ⟨t.1.val + 1, by
                          have := (hrunStart_iff t).mp h; have := hblock_le_n t; omega⟩).1, h'⟩ then
                        offset π (blockStartOf ⟨t.1.val + 1, by
                          have := (hrunStart_iff t).mp h; have := hblock_le_n t; omega⟩) +
                          (t.1.val + 1 - (blockStartOf ⟨t.1.val + 1, by
                            have := (hrunStart_iff t).mp h; have := hblock_le_n t; omega⟩).1.val)
                      else
                        offset π (blockStartOf ⟨t.1.val + 1, by
                          have := (hrunStart_iff t).mp h; have := hblock_le_n t; omega⟩) +
                          (blockSize (blockStartOf ⟨t.1.val + 1, by
                            have := (hrunStart_iff t).mp h; have := hblock_le_n t; omega⟩) - 1 -
                            (t.1.val + 1 - (blockStartOf ⟨t.1.val + 1, by
                              have := (hrunStart_iff t).mp h; have := hblock_le_n t; omega⟩).1.val))
                    else offset π (blockStartOf ⟨t.1.val + 1, by
                        have := (hrunStart_iff t).mp h; have := hblock_le_n t; omega⟩)) then
                    (if h' : t.1 ∈ runStarts then
                      if ori ⟨t.1, h'⟩ then offset π t + (t.1.val - t.1.val)
                      else offset π t + (blockSize t - 1 - (t.1.val - t.1.val))
                    else offset π t)
                  else
                    (if h' : t.1 ∈ runStarts then
                      if ori ⟨t.1, h'⟩ then offset π t + (t.1.val - t.1.val)
                      else offset π t + (blockSize t - 1 - (t.1.val - t.1.val))
                    else offset π t) - (blockSize t - 1)
                else
                  if h' : t.1 ∈ runStarts then
                    if ori ⟨t.1, h'⟩ then offset π t + (t.1.val - t.1.val)
                    else offset π t + (blockSize t - 1 - (t.1.val - t.1.val))
                  else offset π t) = offset π t := by
              intro t
              by_cases hrun : t.1 ∈ runStarts
              · have h2 := (hrunStart_iff t).mp hrun
                have hlt_n := hblock_le_n t
                have hbs1 : blockStartOf ⟨t.1.val + 1, by omega⟩ = t :=
                  (hblock_interval t _).mpr ⟨by dsimp; omega, by dsimp; omega⟩
                simp only [hrun, hbs1, ↓reduceDIte, Nat.sub_self, add_zero, Nat.sub_zero]
                cases ori ⟨t.1, hrun⟩ <;> simp
              · simp [hrun]
            apply Fin.ext
            dsimp
            have h1 : ∀ t : starts, (blockStartOf t.1 = t) :=
              fun t ↦ hblockStartOf_eq ⟨le_refl _, fun _ hu ↦ by omega⟩
            -- Simplify `blockMin t` to `offset π t`, then use `hoffset_disj`!
            have hlt_iff : ∀ t : starts, offset π t < offset π s ↔ π t < π s := by
              intro t
              constructor
              · intro hlt
                by_contra hge
                rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hgt
                · rw [π.injective heq] at hlt; exact lt_irrefl _ hlt
                · have := hoffset_disj π hgt; have := hblockSize_pos s; omega
              · intro hlt
                have := hoffset_disj π hlt; have := hblockSize_pos t; omega
            have hcard_lt : (Finset.univ.filter fun t : starts ↦ π t < π s).card = (π s).val := by
              have himg : (Finset.univ.filter fun t : starts ↦ π t < π s) =
                  (Finset.univ.filter fun y : Fin starts.card ↦ y < π s).image π.symm := by
                ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
                exact ⟨fun h ↦ ⟨π t, h, π.symm_apply_apply t⟩, fun ⟨y, hy,
                  hyt⟩ ↦ by rw [← hyt]; simpa using hy⟩
              rw [himg, Finset.card_image_of_injective _ π.symm.injective]
              let emb : Fin (π s).val → Fin starts.card := fun x ↦ ⟨x.val, by omega⟩
              have hemb : Function.Injective emb := fun a b h ↦
                Fin.ext (by simpa using congrArg Fin.val h)
              have himg2 : (Finset.univ.filter fun y : Fin starts.card ↦ y < π s) =
                Finset.univ.image emb := by
                ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
                  emb, Fin.lt_def]
                exact ⟨fun h ↦ ⟨⟨y.val, h⟩, Fin.ext rfl⟩, fun ⟨x, hx⟩ ↦ by rw [← hx]; exact x.isLt⟩
              rw [himg2, Finset.card_image_of_injective _ hemb, Finset.card_univ, Fintype.card_fin]
            convert hcard_lt using 2
            ext t
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← hlt_iff t,
              blockMinOf, Equiv.ofBijective_apply, h1, apply_dite Fin.val, apply_ite Fin.val]
            have hlt1 := hbm_eq t; have hlt2 := hbm_eq s
            rw [hlt1, hlt2]
            simp
          · funext ⟨s, hs⟩
            have h2 := (hrunStart_iff ⟨s, (Finset.mem_filter.mp hs).1⟩).mp hs
            have hlt_n := hblock_le_n ⟨s, (Finset.mem_filter.mp hs).1⟩
            have hbs0 : blockStartOf s = ⟨s, (Finset.mem_filter.mp hs).1⟩ :=
              hblockStartOf_eq ⟨le_refl _, fun _ hu ↦ by dsimp at hu; omega⟩
            have hbs1 : blockStartOf ⟨s.val + 1, by dsimp at hlt_n; omega⟩ =
                ⟨s, (Finset.mem_filter.mp hs).1⟩ :=
              (hblock_interval ⟨s, (Finset.mem_filter.mp hs).1⟩ _).mpr ⟨by dsimp; omega,
                by dsimp at h2 ⊢; omega⟩
            dsimp
            simp only [hbs0, hbs1, hs, ↓reduceDIte, Nat.sub_self, add_zero, Nat.sub_zero]
            cases ori ⟨s, hs⟩ <;> simp }
  have hcard_perm : Fintype.card (starts ≃ Fin starts.card) = starts.card.factorial := by
    have e : (starts ≃ Fin starts.card) ≃ Equiv.Perm (Fin starts.card) :=
      Equiv.equivCongr
        ((Fintype.equivFin starts).trans (finCongr (Fintype.card_coe starts))) (Equiv.refl _)
    rw [Fintype.card_congr e, Fintype.card_perm, Fintype.card_fin]
  rw [← Fintype.card_subtype, hbuild_bij, Fintype.card_prod, hcard_perm, Fintype.card_fun,
    Fintype.card_coe, Fintype.card_bool, hstarts_card, hrunStarts_card]

/-- **Abramson–Moser explicit formula**:
for every `n : ℕ`,
$$c_1(n) = n! +
  \sum_{k=1}^{n-1} (-1)^k (n-k)! \sum_{r=1}^k 2^r \binom{n-k}{r} \binom{k-1}{r-1}.$$ -/
theorem abramson_moser_explicit (n : ℕ) :
    (configCount 1 1 n n : ℤ) =
      (n.factorial : ℤ) +
        ∑ k ∈ Finset.Ico 1 n,
          (-1 : ℤ) ^ k * ((n - k).factorial : ℤ) *
            ∑ r ∈ Finset.Icc 1 k,
              (2 : ℤ) ^ r * ((n - k).choose r : ℤ) * ((k - 1).choose (r - 1) : ℤ) := by
  by_cases hn0 : n = 0
  · subst hn0; simp [configCount_zero_zero]
  have hn1 : 1 ≤ n := by omega
  rw [configCount_1_1_eq_card_kingPerm]
  -- Inclusion-exclusion over `S : Finset (Fin (n - 1))`:
  let bad (i : Fin (n - 1)) : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter fun σ ↦
      (σ ⟨i.val, by omega⟩).val + 1 = (σ ⟨i.val + 1, by omega⟩).val ∨
      (σ ⟨i.val + 1, by omega⟩).val + 1 = (σ ⟨i.val, by omega⟩).val
  have hking_eq :
      (Fintype.card {σ : Equiv.Perm (Fin n) // IsKingPerm σ} : ℤ) =
        ∑ S : Finset (Fin (n - 1)), (-1 : ℤ) ^ S.card *
          ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ ∀ i ∈ S, σ ∈ bad i).card : ℤ) := by
    have h1 : (Fintype.card {σ : Equiv.Perm (Fin n) // IsKingPerm σ} : ℤ) =
        ∑ σ : Equiv.Perm (Fin n),
          if (Finset.univ.filter fun i : Fin (n - 1) ↦ σ ∈ bad i) = ∅ then (1 : ℤ) else 0 := by
      rw [Fintype.card_subtype, Finset.sum_boole]
      congr 1; congr 1; ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.filter_eq_empty_iff,
        isKingPerm_iff, bad]
      constructor
      · intro h i _; exact h ⟨i.val, by omega⟩ (by dsimp; omega)
      · intro h i hi; exact @h ⟨i.val, by omega⟩ trivial
    have h2 : ∀ σ : Equiv.Perm (Fin n),
        (if (Finset.univ.filter fun i : Fin (n - 1) ↦ σ ∈ bad i) = ∅ then (1 : ℤ) else 0) =
        ∑ S ∈ (Finset.univ.filter fun i : Fin (n - 1) ↦ σ ∈ bad i).powerset,
          (-1 : ℤ) ^ S.card := by
      intro σ
      set B := Finset.univ.filter fun i : Fin (n - 1) ↦ σ ∈ bad i
      by_cases hB : B = ∅
      · simp [hB]
      · simp only [hB, ↓reduceIte]
        obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hB
        symm
        have hB_eq : B = insert x (B.erase x) := (Finset.insert_erase hx).symm
        rw [hB_eq, Finset.powerset_insert]
        have hdisj : Disjoint (B.erase x).powerset
            ((B.erase x).powerset.image (insert x)) := by
          rw [Finset.disjoint_left]
          intro S hS1 hS2
          rw [Finset.mem_powerset] at hS1
          rcases Finset.mem_image.mp hS2 with ⟨T, _, rfl⟩
          exact (Finset.notMem_erase x B) (hS1 (Finset.mem_insert_self x T))
        rw [Finset.sum_union hdisj, Finset.sum_image (by
          intro A hA C hC hAC
          have hxA : x ∉ A := fun h ↦ Finset.notMem_erase x B (Finset.mem_powerset.mp hA h)
          have hxC : x ∉ C := fun h ↦ Finset.notMem_erase x B (Finset.mem_powerset.mp hC h)
          rw [← Finset.erase_insert hxA, hAC, Finset.erase_insert hxC])]
        have hneg : ∑ T ∈ (B.erase x).powerset, (-1 : ℤ) ^ (insert x T).card =
            - ∑ T ∈ (B.erase x).powerset, (-1 : ℤ) ^ T.card := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun T hT ↦ ?_
          have hxT : x ∉ T := fun h ↦ Finset.notMem_erase x B (Finset.mem_powerset.mp hT h)
          rw [Finset.card_insert_of_notMem hxT, pow_succ]; ring
        rw [hneg, add_neg_cancel]
    rw [h1]
    simp_rw [h2]
    -- Direct `Finset.sum_ite` swap:
    trans ∑ σ : Equiv.Perm (Fin n), ∑ S : Finset (Fin (n - 1)),
        if ∀ i ∈ S, σ ∈ bad i then (-1 : ℤ) ^ S.card else 0
    · refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext S; simp [Finset.mem_powerset, Finset.subset_iff]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hking_eq]
  -- Group the sum over `S : Finset (Fin (n - 1))` by `k = S.card` (separating `k = 0` and `1 ≤ k <
  -- n`):
  have hcard_inter : ∀ S : Finset (Fin (n - 1)),
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ ∀ i ∈ S, σ ∈ bad i).card =
        (n - S.card).factorial * 2 ^ (runCount S) := by
    intro S
    have hEq : (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ ∀ i ∈ S, σ ∈ bad i) =
        (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
          ∀ i ∈ S, (σ ⟨i.val, by omega⟩).val + 1 = (σ ⟨i.val + 1, by omega⟩).val ∨
            (σ ⟨i.val + 1, by omega⟩).val + 1 = (σ ⟨i.val, by omega⟩).val) := by
      ext σ; simp [bad]
    rw [hEq]
    exact card_perm_bad_inter hn1 S
  simp_rw [hcard_inter]
  have hgroup :
      ∑ S : Finset (Fin (n - 1)),
        (-1 : ℤ) ^ S.card * (((n - S.card).factorial * 2 ^ (runCount S) : ℕ) : ℤ) =
      ∑ k ∈ Finset.range n,
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (n - 1)) ↦ S.card = k),
          (-1 : ℤ) ^ k * (((n - k).factorial * 2 ^ (runCount S) : ℕ) : ℤ) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun S : Finset (Fin (n - 1)) ↦ S.card)
      (t := Finset.range n) (fun S _ ↦ Finset.mem_range.mpr (by
        have := Finset.card_le_univ S; simp at this; omega))]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun S hS ↦ ?_
    rw [(Finset.mem_filter.mp hS).2]
  rw [hgroup, Finset.sum_range_eq_add_Ico _ hn1]
  congr 1
  · -- `k = 0`: unique `S = ∅`, `runCount ∅ = 0`, gives `n!`.
    have he0 : (Finset.univ.filter fun S : Finset (Fin (n - 1)) ↦ S.card = 0) = {∅} := by
      ext S; simp [Finset.card_eq_zero]
    rw [he0, Finset.sum_singleton, runCount_eq]
    simp
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Ico] at hk
    -- Group `S` of card `k` by `r = runCount S ∈ Icc 1 k`!
    have hrun_range : ∀ S : Finset (Fin (n - 1)), S.card = k → runCount S ∈ Finset.Icc 1 k := by
      intro S hSk
      rw [Finset.mem_Icc, runCount_eq]
      refine ⟨?_, by rw [← hSk]; exact Finset.card_le_card (Finset.filter_subset _ _)⟩
      have hne : S.Nonempty := Finset.card_pos.mp (by omega)
      let i0 := S.min' hne
      have hi0_mem : i0 ∈ S := Finset.min'_mem S hne
      have hi0_run : i0 ∈ S.filter (fun i : Fin (n - 1) ↦
          i.val = 0 ∨ ∀ h : 0 < i.val, (⟨i.val - 1, by omega⟩ : Fin (n - 1)) ∉ S) := by
        rw [Finset.mem_filter]
        refine ⟨hi0_mem, ?_⟩
        by_cases h0 : i0.val = 0
        · exact Or.inl h0
        · right; intro hpos hprev
          have hle := Finset.min'_le S ⟨i0.val - 1, by omega⟩ hprev
          change (⟨i0.val - 1, by omega⟩ : Fin (n - 1)).val ≥ i0.val at hle
          simp at hle; omega
      exact Finset.card_pos.mpr ⟨i0, hi0_run⟩
    rw [← Finset.sum_fiberwise_of_maps_to (g := runCount) (t := Finset.Icc 1 k)
      (fun S hS ↦ hrun_range S (Finset.mem_filter.mp hS).2)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Finset.mem_Icc] at hr
    have hfilt_eq :
        ((Finset.univ.filter fun S : Finset (Fin (n - 1)) ↦ S.card = k).filter
          fun S ↦ runCount S = r) =
        (Finset.univ.filter fun S : Finset (Fin (n - 1)) ↦ S.card = k ∧ runCount S = r) := by
      ext S; simp
    have hconst : ∀ S ∈ (Finset.univ.filter fun S : Finset (Fin (n - 1)) ↦
        S.card = k ∧ runCount S = r),
        (-1 : ℤ) ^ k * (((n - k).factorial * 2 ^ (runCount S) : ℕ) : ℤ) =
        (-1 : ℤ) ^ k * ((n - k).factorial : ℤ) * (2 : ℤ) ^ r := by
      intro S hS
      rw [(Finset.mem_filter.mp hS).2.2]
      push_cast; ring
    rw [hfilt_eq, Finset.sum_congr rfl hconst, Finset.sum_const,
      card_finset_runCount (n - 1) k r hr.1 hr.2 (by omega),
      show n - 1 + 1 - k = n - k by omega, nsmul_eq_mul]
    push_cast; ring

end Papers.arxiv_2411_02251
