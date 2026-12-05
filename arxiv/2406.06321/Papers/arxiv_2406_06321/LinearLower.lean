module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noga Alon, Baruch Schieber, "Optimal
   Preprocessing for Answering On-Line Product Queries", arXiv:2406.06321,
   https://arxiv.org/abs/2406.06321. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_06321.Hierarchy
public import Papers.arxiv_2406_06321.Model
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear Product Lower Bounds and `k`-Covering Set Complexity (`main.tex`, Section 2.2)

This module formalizes Section 2.2 (`main.tex`, lines 655–807) of Alon and Schieber
(`arXiv:2406.06321`), proving tight lower bounds on `k`-covering sets `P_k(n)` and hence on
the preprocessing time and space of any semigroup-oblivious `k`-step Linear Product scheme
(even for commutative idempotent semigroups).

## Main results

* `Papers.arxiv_2406_06321.minKCovering_one`: exact formula `P_1(n) = n * (n + 1) / 2`.
* `Papers.arxiv_2406_06321.minKCovering_two_rec` and
  `Papers.arxiv_2406_06321.four_mul_minKCovering_two_ge`: recurrence
  `P_2(n) ≥ P_2(⌈n / 2⌉ - 1) + P_2(⌊n / 2⌋) + ⌊n / 2⌋` and `Ω(n log n)` lower bound.
* `Papers.arxiv_2406_06321.minKCovering_rec`: general block-decomposition recurrence for
  `k ≥ 3` (without divisibility assumptions).
* `Papers.arxiv_2406_06321.thirtySeven_mul_minKCovering_ge`: uniform lower bound
  `n * λ(k, n) ≤ 37 * P_k(n)` for all `k ≥ 2` and `n ≥ 1`.
* `Papers.arxiv_2406_06321.linearQueryScheme_size_ge`: `n * λ(k, n) ≤ 37 * scheme.prog.size`
  for every `LinearQueryScheme n k` (`k ≥ 2`, `n ≥ 1`).
* `Papers.arxiv_2406_06321.linearQueryScheme_steps_ge_alpha`: even with `C * n * α(n)`
  preprocessing for any constant `C`, answering queries requires `≥ 2 * α(n) - 3 = Ω(α(n))` steps
  (`main.tex`, lines 649–653).
-/

public section

namespace Papers.arxiv_2406_06321

/-! ### Basic Lower Bounds and `k = 1` Exact Formula -/

/-- Every `k`-covering of `Fin n` (`k ≥ 1`) has size at least `n`, since every singleton `{i}`
must appear among its nonempty sets. -/
theorem self_le_minKCovering (n : ℕ) {k : ℕ} (hk : 1 ≤ k) : n ≤ minKCovering n k := by
  obtain ⟨P, hP, hcard, _⟩ := exists_isKCovering_card_eq_minKCovering n hk
  rw [← hcard]
  have hsub : (Finset.univ.image fun i : Fin n ↦ ({i} : Finset (Fin n))) ⊆ P := by
    intro S hS
    rcases Finset.mem_image.mp hS with ⟨i, _, rfl⟩
    obtain ⟨F, hFP, _, hunion⟩ := (isKCovering_iff.mp hP) i i le_rfl
    have hi : i ∈ F.biUnion id := by
      rw [hunion]
      simp
    rcases Finset.mem_biUnion.mp hi with ⟨Q, hQF, hiQ⟩
    have hQeq : Q = {i} := by
      ext x
      simp only [Finset.mem_singleton]
      constructor
      · intro hx
        have hx' : x ∈ Finset.Icc i i := by
          rw [← hunion]
          exact Finset.mem_biUnion.mpr ⟨Q, hQF, hx⟩
        simp only [Finset.mem_Icc] at hx'
        exact le_antisymm hx'.2 hx'.1
      · rintro rfl
        exact hiQ
    exact hFP (hQeq ▸ hQF)
  calc n = (Finset.univ : Finset (Fin n)).card := by simp
    _ = (Finset.univ.image fun i : Fin n ↦ ({i} : Finset (Fin n))).card :=
      (Finset.card_image_of_injective _ Finset.singleton_injective).symm
    _ ≤ P.card := Finset.card_le_card hsub

/-- Exact cardinality of the set of pairs `(i, j) : Fin n × Fin n` with `i ≤ j`:
`n * (n + 1) / 2`. -/
private theorem card_le_pairs (n : ℕ) :
    ((Finset.univ : Finset (Fin n × Fin n)).filter fun p ↦ p.1 ≤ p.2).card =
      n * (n + 1) / 2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    let S := (Finset.univ : Finset (Fin (n + 1) × Fin (n + 1))).filter fun p ↦ p.1 ≤ p.2
    let S₁ := S.filter fun p ↦ p.2.1 < n
    let S₂ := S.filter fun p ↦ p.2.1 = n
    have hdisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [S₁, S₂, Finset.mem_filter] at hp1 hp2
      omega
    have hunion : S₁ ∪ S₂ = S := by
      ext p
      simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        have hlt : p.2.1 < n + 1 := p.2.2
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with h1 | h2
        · exact Or.inl ⟨h, h1⟩
        · exact Or.inr ⟨h, h2⟩
    have hcard1 : S₁.card = n * (n + 1) / 2 := by
      rw [← ih]
      refine Finset.card_bij
        (fun p hp ↦
          (⟨p.1.1, lt_of_le_of_lt (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
            (Finset.mem_filter.mp hp).2⟩,
           ⟨p.2.1, (Finset.mem_filter.mp hp).2⟩)) ?_ ?_ ?_
      · intro p hp
        simp only [S₁, S, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact hp.1
      · intro p₁ _ p₂ _ heq
        simp only [Prod.mk.injEq, Fin.mk.injEq] at heq
        exact Prod.ext (Fin.ext heq.1) (Fin.ext heq.2)
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
        refine ⟨(q.1.castSucc, q.2.castSucc), ?_, by ext <;> rfl⟩
        simp only [S₁, S, Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.castSucc_le_castSucc_iff, Fin.val_castSucc]
        exact ⟨hq, q.2.2⟩
    have hcard2 : S₂.card = n + 1 := by
      have heq : S₂ = Finset.univ.image (fun i : Fin (n + 1) ↦ (i, Fin.last n)) := by
        ext ⟨i, j⟩
        simp only [S₂, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Prod.mk.injEq]
        constructor
        · rintro ⟨_, hj⟩
          exact ⟨i, rfl, by ext; exact hj.symm⟩
        · rintro ⟨a, rfl, rfl⟩
          exact ⟨Fin.le_last a, rfl⟩
      rw [heq, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1), Finset.card_fin]
    have htot : S.card = S₁.card + S₂.card := by
      rw [← hunion, Finset.card_union_of_disjoint hdisj]
    rw [show ((Finset.univ : Finset (Fin (n + 1) × Fin (n + 1))).filter
        fun p ↦ p.1 ≤ p.2).card = S.card from rfl, htot, hcard1, hcard2]
    have heven : 2 ∣ n * (n + 1) := Nat.even_mul_succ_self n |>.two_dvd
    obtain ⟨q, hq⟩ := heven
    have hq2 : (n + 1) * (n + 1 + 1) = 2 * (q + (n + 1)) := by
      calc (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by ring
        _ = 2 * q + 2 * (n + 1) := by rw [hq]
        _ = 2 * (q + (n + 1)) := by ring
    rw [hq, hq2]
    omega

/-- Exact value of `P_1(n)` (`main.tex`, line 683): `P_1(n) = n * (n + 1) / 2 = Θ(n^2)`. -/
theorem minKCovering_one (n : ℕ) : minKCovering n 1 = n * (n + 1) / 2 := by
  let pairs := (Finset.univ : Finset (Fin n × Fin n)).filter fun p ↦ p.1 ≤ p.2
  let intervals : Finset (Finset (Fin n)) := pairs.image fun p ↦ Finset.Icc p.1 p.2
  have hinj : Set.InjOn (fun p : Fin n × Fin n ↦ Finset.Icc p.1 p.2) (pairs : Set _) := by
    intro p₁ hp₁ p₂ hp₂ heq
    have h₁ : p₁.1 ≤ p₁.2 := (Finset.mem_filter.mp hp₁).2
    have h₂ : p₂.1 ≤ p₂.2 := (Finset.mem_filter.mp hp₂).2
    have hne₁ : (Finset.Icc p₁.1 p₁.2).Nonempty := ⟨p₁.1, Finset.left_mem_Icc.mpr h₁⟩
    have hne₂ : (Finset.Icc p₂.1 p₂.2).Nonempty := ⟨p₂.1, Finset.left_mem_Icc.mpr h₂⟩
    have hmin : p₁.1 = p₂.1 := by
      have h1 : (Finset.Icc p₁.1 p₁.2).min' hne₁ = p₁.1 := by
        apply le_antisymm
        · exact Finset.min'_le _ _ (Finset.left_mem_Icc.mpr h₁)
        · exact Finset.le_min' _ _ _ fun x hx ↦ (Finset.mem_Icc.mp hx).1
      have h2 : (Finset.Icc p₂.1 p₂.2).min' hne₂ = p₂.1 := by
        apply le_antisymm
        · exact Finset.min'_le _ _ (Finset.left_mem_Icc.mpr h₂)
        · exact Finset.le_min' _ _ _ fun x hx ↦ (Finset.mem_Icc.mp hx).1
      rw [← h1, ← h2]
      congr 1
    have hmax : p₁.2 = p₂.2 := by
      have h1 : (Finset.Icc p₁.1 p₁.2).max' hne₁ = p₁.2 := by
        apply le_antisymm
        · exact Finset.max'_le _ _ _ fun x hx ↦ (Finset.mem_Icc.mp hx).2
        · exact Finset.le_max' _ _ (Finset.right_mem_Icc.mpr h₁)
      have h2 : (Finset.Icc p₂.1 p₂.2).max' hne₂ = p₂.2 := by
        apply le_antisymm
        · exact Finset.max'_le _ _ _ fun x hx ↦ (Finset.mem_Icc.mp hx).2
        · exact Finset.le_max' _ _ (Finset.right_mem_Icc.mpr h₂)
      rw [← h1, ← h2]
      congr 1
    exact Prod.ext hmin hmax
  have hcard_int : intervals.card = n * (n + 1) / 2 := by
    rw [Finset.card_image_of_injOn hinj, card_le_pairs]
  apply le_antisymm
  · rw [← hcard_int]
    apply minKCovering_le_card
    rw [isKCovering_iff]
    intro i j hij
    refine ⟨{Finset.Icc i j}, ?_, by simp, by simp⟩
    rw [Finset.singleton_subset_iff]
    exact Finset.mem_image.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, rfl⟩
  · obtain ⟨P, hP, hcard, _⟩ := exists_isKCovering_card_eq_minKCovering n (by decide : 1 ≤ 1)
    rw [← hcard, ← hcard_int]
    apply Finset.card_le_card
    intro S hS
    rcases Finset.mem_image.mp hS with ⟨⟨i, j⟩, hp, rfl⟩
    have hij : i ≤ j := (Finset.mem_filter.mp hp).2
    obtain ⟨F, hFP, hFcard, hunion⟩ := (isKCovering_iff.mp hP) i j hij
    have hne : (Finset.Icc i j).Nonempty := ⟨i, Finset.left_mem_Icc.mpr hij⟩
    have hFne : F.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty.mp hemp] at hunion
      simp only [Finset.biUnion_empty] at hunion
      exact hne.ne_empty hunion.symm
    obtain ⟨Q, hQ⟩ := Finset.card_eq_one.mp (le_antisymm hFcard (Finset.one_le_card.mpr hFne))
    rw [hQ, Finset.singleton_biUnion] at hunion
    change Q = Finset.Icc i j at hunion
    rw [← hunion]
    exact hFP (hQ ▸ Finset.mem_singleton_self Q)

/-! ### Subinterval Restriction Helper -/

/-- Subsets in `P` contained strictly within the contiguous slice `[offset, offset + len)` form
a `k`-covering of `Fin len`, so their count is at least `P_k(len)`. -/
private theorem minKCovering_le_card_slice {n k offset len : ℕ} (hlen : offset + len ≤ n)
    {P : Finset (Finset (Fin n))} (hP : IsKCovering n k P) :
    minKCovering len k ≤
      (P.filter fun Q ↦ ∀ x ∈ Q, offset ≤ x.1 ∧ x.1 < offset + len).card := by
  let Psub := P.filter fun Q ↦ ∀ x ∈ Q, offset ≤ x.1 ∧ x.1 < offset + len
  let proj : Finset (Fin n) → Finset (Fin len) := fun Q ↦
    Finset.univ.filter fun t : Fin len ↦ (⟨offset + t.1, by omega⟩ : Fin n) ∈ Q
  have hcov : IsKCovering len k (Psub.image proj) := by
    rw [isKCovering_iff]
    intro a b hab
    let i : Fin n := ⟨offset + a.1, by omega⟩
    let j : Fin n := ⟨offset + b.1, by omega⟩
    have hij : i ≤ j := Nat.add_le_add_left hab offset
    obtain ⟨F, hFP, hFcard, hunion⟩ := (isKCovering_iff.mp hP) i j hij
    have hFsub : F ⊆ Psub := by
      intro Q hQF
      refine Finset.mem_filter.mpr ⟨hFP hQF, fun x hx ↦ ?_⟩
      have hx' : x ∈ Finset.Icc i j := by
        rw [← hunion]
        exact Finset.mem_biUnion.mpr ⟨Q, hQF, hx⟩
      simp only [Finset.mem_Icc, Fin.le_def, i, j] at hx'
      omega
    refine ⟨F.image proj, Finset.image_subset_image hFsub,
      (Finset.card_image_le).trans hFcard, ?_⟩
    ext t
    simp only [Finset.mem_biUnion, Finset.mem_image, id_eq, Finset.mem_Icc, Fin.le_def]
    constructor
    · rintro ⟨_, ⟨Q, hQF, rfl⟩, htQ⟩
      have htQ' : (⟨offset + t.1, by omega⟩ : Fin n) ∈ Q := (Finset.mem_filter.mp htQ).2
      have hmem : (⟨offset + t.1, by omega⟩ : Fin n) ∈ Finset.Icc i j := by
        rw [← hunion]
        exact Finset.mem_biUnion.mpr ⟨Q, hQF, htQ'⟩
      simp only [Finset.mem_Icc, Fin.le_def, i, j] at hmem
      omega
    · intro ht
      have hmem : (⟨offset + t.1, by omega⟩ : Fin n) ∈ F.biUnion id := by
        rw [hunion]
        simp only [Finset.mem_Icc, Fin.le_def, i, j]
        omega
      rcases Finset.mem_biUnion.mp hmem with ⟨Q, hQF, htQ⟩
      exact ⟨proj Q, ⟨Q, hQF, rfl⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, htQ⟩⟩
  exact (minKCovering_le_card hcov).trans Finset.card_image_le

/-! ### The Lower Bound for `k = 2` (`main.tex`, lines 715–752) -/

/-- Recurrence for `P_2(n)` (`main.tex`, line 718):
`P_2(⌈n / 2⌉ - 1) + P_2(⌊n / 2⌋) + ⌊n / 2⌋ ≤ P_2(n)`. -/
theorem minKCovering_two_rec {n : ℕ} (hn : 1 ≤ n) :
    minKCovering ((n + 1) / 2 - 1) 2 + minKCovering (n / 2) 2 + n / 2 ≤ minKCovering n 2 := by
  obtain ⟨P, hP, hcard, hne⟩ := exists_isKCovering_card_eq_minKCovering n (by decide : 1 ≤ 2)
  rw [← hcard]
  let mid : ℕ := n / 2
  let len₂ : ℕ := (n + 1) / 2 - 1
  have hmid_lt : mid < n := by omega
  have hlen₂ : mid + 1 + len₂ = n := by omega
  let P₁ := P.filter fun Q ↦ ∀ x ∈ Q, 0 ≤ x.1 ∧ x.1 < 0 + mid
  let P₂ := P.filter fun Q ↦ ∀ x ∈ Q, mid + 1 ≤ x.1 ∧ x.1 < mid + 1 + len₂
  let G := P.filter fun Q ↦ ¬(∀ x ∈ Q, x.1 < mid) ∧ ¬(∀ x ∈ Q, mid < x.1)
  have hdisj12 : Disjoint P₁ P₂ := by
    rw [Finset.disjoint_left]
    intro Q hQ1 hQ2
    obtain ⟨x, hx⟩ := hne Q (Finset.mem_filter.mp hQ1).1
    have h1 := (Finset.mem_filter.mp hQ1).2 x hx
    have h2 := (Finset.mem_filter.mp hQ2).2 x hx
    omega
  have hdisj1G : Disjoint P₁ G := by
    rw [Finset.disjoint_left]
    intro Q hQ1 hQG
    exact (Finset.mem_filter.mp hQG).2.1 fun x hx ↦ by
      have := (Finset.mem_filter.mp hQ1).2 x hx
      omega
  have hdisj2G : Disjoint P₂ G := by
    rw [Finset.disjoint_left]
    intro Q hQ2 hQG
    exact (Finset.mem_filter.mp hQG).2.2 fun x hx ↦ by
      have := (Finset.mem_filter.mp hQ2).2 x hx
      omega
  have hsub : P₁ ∪ P₂ ∪ G ⊆ P := by
    intro Q hQ
    simp only [Finset.mem_union] at hQ
    rcases hQ with (hQ | hQ) | hQ
    · exact (Finset.mem_filter.mp hQ).1
    · exact (Finset.mem_filter.mp hQ).1
    · exact (Finset.mem_filter.mp hQ).1
  have hsum : P₁.card + P₂.card + G.card ≤ P.card := by
    calc P₁.card + P₂.card + G.card
        = (P₁ ∪ P₂).card + G.card := by rw [Finset.card_union_of_disjoint hdisj12]
      _ = (P₁ ∪ P₂ ∪ G).card := by
          rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj1G, hdisj2G⟩)]
      _ ≤ P.card := Finset.card_le_card hsub
  have hP₁ : minKCovering mid 2 ≤ P₁.card :=
    minKCovering_le_card_slice (offset := 0) (len := mid) (by omega) hP
  have hP₂ : minKCovering len₂ 2 ≤ P₂.card :=
    minKCovering_le_card_slice (offset := mid + 1) (len := len₂) (by omega) hP
  -- Case A vs Case B for `mid ≤ G.card` (`main.tex`, lines 731–751).
  have hG : mid ≤ G.card := by
    let I₁ : Finset (Fin n) := Finset.univ.filter fun x : Fin n ↦ x.1 < mid
    have hI₁_card : I₁.card = mid := by
      have heq : I₁ = Finset.univ.image (fun t : Fin mid ↦ ⟨t.1, by omega⟩) := by
        ext x
        simp only [I₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hx
          exact ⟨⟨x.1, hx⟩, rfl⟩
        · rintro ⟨t, rfl⟩
          exact t.2
      rw [heq]
      have hinj : Function.Injective (fun t : Fin mid ↦ (⟨t.1, by omega⟩ : Fin n)) :=
        fun a b h ↦ Fin.ext (congrArg (Fin.val (n := n)) h)
      rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
    by_cases hA : ∀ x ∈ I₁, ∃ Q ∈ P, ∃ hQ : Q.Nonempty,
        Q.min' hQ = x ∧ ∃ y ∈ Q, mid ≤ y.1
    · -- Case A: each `x ∈ I₁` is the minimum of a distinct set in `G`.
      have hmin_sub :
          I₁ ⊆ G.attach.image (fun Q ↦ Q.1.min' (hne Q.1 (Finset.mem_filter.mp Q.2).1)) := by
        intro x hx
        obtain ⟨Q, hQP, hQne, hmin, y, hyQ, hymid⟩ := hA x hx
        have hQG : Q ∈ G := by
          refine Finset.mem_filter.mpr ⟨hQP, ?_, ?_⟩
          · intro hall
            have := hall y hyQ
            omega
          · intro hall
            have hxQ : x ∈ Q := hmin ▸ Finset.min'_mem Q hQne
            have hxlt : x.1 < mid := (Finset.mem_filter.mp hx).2
            have := hall x hxQ
            omega
        exact Finset.mem_image.mpr ⟨⟨Q, hQG⟩, Finset.mem_attach _ _, hmin⟩
      calc mid = I₁.card := hI₁_card.symm
        _ ≤ (G.attach.image _).card := Finset.card_le_card hmin_sub
        _ ≤ G.attach.card := Finset.card_image_le
        _ = G.card := Finset.card_attach
    · -- Case B: pick witness `x ∈ I₁` and vary right endpoint `i ≥ mid`.
      push Not at hA
      obtain ⟨x, hxI₁, hno⟩ := hA
      have hxlt : x.1 < mid := (Finset.mem_filter.mp hxI₁).2
      let R : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ mid ≤ i.1
      have hR_card : R.card = n - mid := by
        have heq : R = Finset.univ.image (fun t : Fin (n - mid) ↦ ⟨mid + t.1, by omega⟩) := by
          ext i
          simp only [R, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · intro hi
            refine ⟨⟨i.1 - mid, by omega⟩, ?_⟩
            ext
            dsimp only
            omega
          · rintro ⟨t, rfl⟩
            dsimp only
            omega
        rw [heq, Finset.card_image_of_injective _ (fun a b h ↦ by
            have := congrArg Fin.val h
            ext
            dsimp only at this
            omega), Finset.card_fin]
      have hmax_sub :
          R ⊆ G.attach.image (fun Q ↦ Q.1.max' (hne Q.1 (Finset.mem_filter.mp Q.2).1)) := by
        intro i hiR
        have himid : mid ≤ i.1 := (Finset.mem_filter.mp hiR).2
        have hxi : x ≤ i := by change x.1 ≤ i.1; omega
        obtain ⟨F, hFP, hFcard, hunion⟩ := (isKCovering_iff.mp hP) x i hxi
        have hxmem : x ∈ F.biUnion id := by
          rw [hunion]; exact Finset.left_mem_Icc.mpr hxi
        rcases Finset.mem_biUnion.mp hxmem with ⟨Q₁, hQ₁F, hxQ₁⟩
        have hQ₁_ne : Q₁.Nonempty := hne Q₁ (hFP hQ₁F)
        have hQ₁_min : Q₁.min' hQ₁_ne = x := by
          apply le_antisymm
          · exact Finset.min'_le Q₁ x hxQ₁
          · apply Finset.le_min'
            intro z hz
            have hzI : z ∈ Finset.Icc x i := by
              rw [← hunion]; exact Finset.mem_biUnion.mpr ⟨Q₁, hQ₁F, hz⟩
            exact (Finset.mem_Icc.mp hzI).1
        have hQ₁_lt : ∀ y ∈ Q₁, y.1 < mid := hno Q₁ (hFP hQ₁F) hQ₁_ne hQ₁_min
        let midFin : Fin n := ⟨mid, hmid_lt⟩
        have hmid_mem : midFin ∈ F.biUnion id := by
          rw [hunion, Finset.mem_Icc]
          exact ⟨by change x.1 ≤ mid; omega, by change mid ≤ i.1; omega⟩
        rcases Finset.mem_biUnion.mp hmid_mem with ⟨Q₂, hQ₂F, hmidQ₂⟩
        have hQ₁_ne_Q₂ : Q₁ ≠ Q₂ := by
          rintro rfl
          have hlt := hQ₁_lt midFin hmidQ₂
          change mid < mid at hlt
          omega
        have hF_eq : F = {Q₁, Q₂} := by
          have hsub2 : {Q₁, Q₂} ⊆ F := by
            intro Q hQ
            simp only [Finset.mem_insert, Finset.mem_singleton] at hQ
            rcases hQ with rfl | rfl <;> assumption
          have hcard2 : ({Q₁, Q₂} : Finset _).card = 2 := Finset.card_pair hQ₁_ne_Q₂
          exact (Finset.eq_of_subset_of_card_le hsub2 (by omega)).symm
        have himem : i ∈ F.biUnion id := by
          rw [hunion]; exact Finset.right_mem_Icc.mpr hxi
        rcases Finset.mem_biUnion.mp himem with ⟨Q₃, hQ₃F, hiQ₃⟩
        have hQ₃_eq : Q₃ = Q₂ := by
          rw [hF_eq, Finset.mem_insert, Finset.mem_singleton] at hQ₃F
          rcases hQ₃F with rfl | rfl
          · exfalso
            have := hQ₁_lt i hiQ₃
            omega
          · rfl
        have hiQ₂ : i ∈ Q₂ := hQ₃_eq ▸ hiQ₃
        have hQ₂_G : Q₂ ∈ G := by
          refine Finset.mem_filter.mpr ⟨hFP hQ₂F, ?_, ?_⟩
          · intro hall
            have hlt := hall midFin hmidQ₂
            change mid < mid at hlt
            omega
          · intro hall
            have hlt := hall midFin hmidQ₂
            change mid < mid at hlt
            omega
        have hQ₂_ne : Q₂.Nonempty := hne Q₂ (hFP hQ₂F)
        have hQ₂_max : Q₂.max' hQ₂_ne = i := by
          apply le_antisymm
          · apply Finset.max'_le
            intro z hz
            have hzI : z ∈ Finset.Icc x i := by
              rw [← hunion]; exact Finset.mem_biUnion.mpr ⟨Q₂, hQ₂F, hz⟩
            exact (Finset.mem_Icc.mp hzI).2
          · exact Finset.le_max' Q₂ i hiQ₂
        exact Finset.mem_image.mpr ⟨⟨Q₂, hQ₂_G⟩, Finset.mem_attach _ _, hQ₂_max⟩
      calc mid ≤ n - mid := by omega
        _ = R.card := hR_card.symm
        _ ≤ (G.attach.image _).card := Finset.card_le_card hmax_sub
        _ ≤ G.attach.card := Finset.card_image_le
        _ = G.card := Finset.card_attach
  dsimp only [mid, len₂] at hP₁ hP₂ hG
  omega

/-- Closed-form `Ω(n log n)` lower bound for `P_2(n)`:
`(n + 1) * (Nat.log 2 (n + 1) - 1) ≤ 4 * P_2(n)`. -/
theorem four_mul_minKCovering_two_ge_log (n : ℕ) :
    (n + 1) * (Nat.log 2 (n + 1) - 1) ≤ 4 * minKCovering n 2 := by
  have hQ : ∀ m : ℕ, 1 ≤ m → m * (Nat.log 2 m - 1) ≤ 4 * minKCovering (m - 1) 2 := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hm
      rcases lt_or_ge m 4 with hlt | hge4
      · have hlog : Nat.log 2 m ≤ 1 := by
          have : m = 1 ∨ m = 2 ∨ m = 3 := by omega
          rcases this with rfl | rfl | rfl <;> decide
        have hsub : Nat.log 2 m - 1 = 0 := by omega
        rw [hsub, mul_zero]
        exact Nat.zero_le _
      · have hrec := minKCovering_two_rec (n := m - 1) (by omega)
        let m₁ : ℕ := m / 2
        let m₂ : ℕ := (m + 1) / 2
        have hsum : m₁ + m₂ = m := by omega
        have hm₁_ge : 2 ≤ m₁ := by omega
        have hm₂_ge : 2 ≤ m₂ := by omega
        have hm₁_lt : m₁ < m := by omega
        have hm₂_lt : m₂ < m := by omega
        have h1_eq : (m - 1 + 1) / 2 - 1 = m₁ - 1 := by omega
        have h2_eq : (m - 1) / 2 = m₂ - 1 := by omega
        rw [h1_eq, h2_eq] at hrec
        have ih1 := ih m₁ hm₁_lt (by omega)
        have ih2 := ih m₂ hm₂_lt (by omega)
        have hlog_m₁ : Nat.log 2 m - 1 ≤ Nat.log 2 m₁ := by
          have hlog_step : Nat.log 2 m = Nat.log 2 (m / 2) + 1 :=
            Nat.log_of_one_lt_of_le (by decide) (by omega)
          change Nat.log 2 m - 1 ≤ Nat.log 2 (m / 2)
          omega
        have hlog_m₂ : Nat.log 2 m - 1 ≤ Nat.log 2 m₂ :=
          hlog_m₁.trans (Nat.log_mono_right (by omega))
        have hlog_ge2 : 2 ≤ Nat.log 2 m := by
          have : 2 ^ 2 ≤ m := by omega
          exact (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr this
        have hmul1 : m₁ * (Nat.log 2 m - 2) ≤ 4 * minKCovering (m₁ - 1) 2 :=
          (Nat.mul_le_mul_left m₁ (by omega : Nat.log 2 m - 2 ≤ Nat.log 2 m₁ - 1)).trans ih1
        have hmul2 : m₂ * (Nat.log 2 m - 2) ≤ 4 * minKCovering (m₂ - 1) 2 :=
          (Nat.mul_le_mul_left m₂ (by omega : Nat.log 2 m - 2 ≤ Nat.log 2 m₂ - 1)).trans ih2
        have hlin : m ≤ 4 * ((m - 1) / 2) := by omega
        have hcomb :
            m * (Nat.log 2 m - 1) =
              m₁ * (Nat.log 2 m - 2) + m₂ * (Nat.log 2 m - 2) + m := by
          have hsub : Nat.log 2 m - 1 = (Nat.log 2 m - 2) + 1 := by omega
          rw [hsub, mul_add, mul_one, ← hsum, add_mul]
        rw [hcomb]
        omega
  simpa using hQ (n + 1) (by omega)

/-- Lower bound for `P_2(n)` in terms of `λ(2, n)`:
`n * (λ(2, n) - 2) ≤ 4 * P_2(n)`. -/
theorem four_mul_minKCovering_two_ge (n : ℕ) :
    n * (lambda 2 n - 2) ≤ 4 * minKCovering n 2 := by
  have hlog := four_mul_minKCovering_two_ge_log n
  have hclog : lambda 2 n ≤ Nat.log 2 (n + 1) + 1 := by
    rw [lambda_two, Nat.clog_le_iff_le_pow (by decide)]
    exact (Nat.lt_pow_succ_log_self (by decide) (n + 1)).le.trans' (by omega)
  calc n * (lambda 2 n - 2)
      ≤ (n + 1) * (Nat.log 2 (n + 1) - 1) :=
        Nat.mul_le_mul (Nat.le_succ n) (by omega)
    _ ≤ 4 * minKCovering n 2 := hlog

/-! ### The General Block-Decomposition Recurrence for `k ≥ 3` (`main.tex`, lines 753–807) -/

/-- General recurrence for `P_k(n)` (`k ≥ 3`, arbitrary block size `ℓ ≥ 2`, `m = n / ℓ`, without
divisibility assumptions): any `k`-covering of `Fin n` has at least `m * P_k(ℓ - 1) + G` sets,
where either `m * (ℓ - 1) ≤ 4 * G` (Case A) or `P_{k - 2}(m / 2) ≤ G` (Case B). -/
theorem minKCovering_rec {k n ℓ : ℕ} (hk : 3 ≤ k) (hℓ : 2 ≤ ℓ) :
    let m := n / ℓ
    ∃ G : ℕ,
      m * minKCovering (ℓ - 1) k + G ≤ minKCovering n k ∧
      (m * (ℓ - 1) ≤ 4 * G ∨ minKCovering (m / 2) (k - 2) ≤ G) := by
  intro m
  obtain ⟨P, hP, hcard, hne⟩ := exists_isKCovering_card_eq_minKCovering n (by omega : 1 ≤ k)
  let inBlock (j : Fin m) (x : Fin n) : Prop :=
    ℓ * j.1 ≤ x.1 ∧ x.1 < ℓ * j.1 + (ℓ - 1)
  let Pblock (j : Fin m) : Finset (Finset (Fin n)) :=
    P.filter fun Q ↦ ∀ x ∈ Q, inBlock j x
  let globalSets : Finset (Finset (Fin n)) :=
    P.filter fun Q ↦ ∀ j : Fin m, ¬(∀ x ∈ Q, inBlock j x)
  have hPblock_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin m)) Pblock := by
    intro j₁ _ j₂ _ hne_j
    change Disjoint (Pblock j₁) (Pblock j₂)
    rw [Finset.disjoint_left]
    intro Q hQ1 hQ2
    obtain ⟨x, hx⟩ := hne Q (Finset.mem_filter.mp hQ1).1
    have h1 := (Finset.mem_filter.mp hQ1).2 x hx
    have h2 := (Finset.mem_filter.mp hQ2).2 x hx
    simp only [inBlock] at h1 h2
    have hlt_or : j₁.1 < j₂.1 ∨ j₂.1 < j₁.1 := Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne_j)
    rcases hlt_or with hlt | hgt
    · have : ℓ * (j₁.1 + 1) ≤ ℓ * j₂.1 := Nat.mul_le_mul_left ℓ hlt
      rw [mul_add, mul_one] at this
      omega
    · have : ℓ * (j₂.1 + 1) ≤ ℓ * j₁.1 := Nat.mul_le_mul_left ℓ hgt
      rw [mul_add, mul_one] at this
      omega
  have hdisj_G : Disjoint (Finset.univ.biUnion Pblock) globalSets := by
    rw [Finset.disjoint_left]
    intro Q hQ1 hQG
    rcases Finset.mem_biUnion.mp hQ1 with ⟨j, _, hQj⟩
    exact (Finset.mem_filter.mp hQG).2 j (Finset.mem_filter.mp hQj).2
  have hsub_P : Finset.univ.biUnion Pblock ∪ globalSets ⊆ P := by
    intro Q hQ
    rcases Finset.mem_union.mp hQ with hQ1 | hQG
    · rcases Finset.mem_biUnion.mp hQ1 with ⟨j, _, hQj⟩
      exact (Finset.mem_filter.mp hQj).1
    · exact (Finset.mem_filter.mp hQG).1
  have hsum_card : (∑ j : Fin m, (Pblock j).card) + globalSets.card ≤ P.card := by
    calc (∑ j : Fin m, (Pblock j).card) + globalSets.card
        = (Finset.univ.biUnion Pblock).card + globalSets.card := by
            rw [Finset.card_biUnion hPblock_disj]
      _ = (Finset.univ.biUnion Pblock ∪ globalSets).card := by
            rw [Finset.card_union_of_disjoint hdisj_G]
      _ ≤ P.card := Finset.card_le_card hsub_P
  have hblock_lb : ∀ j : Fin m, minKCovering (ℓ - 1) k ≤ (Pblock j).card := by
    intro j
    have hlen : ℓ * j.1 + (ℓ - 1) ≤ n := by
      have h1 : ℓ * (j.1 + 1) ≤ ℓ * m := Nat.mul_le_mul_left ℓ j.2
      have h2 : ℓ * m ≤ n := Nat.mul_div_le n ℓ
      rw [mul_add, mul_one] at h1
      omega
    exact minKCovering_le_card_slice hlen hP
  have htot : m * minKCovering (ℓ - 1) k + globalSets.card ≤ minKCovering n k := by
    rw [← hcard]
    have hsum_ge : m * minKCovering (ℓ - 1) k ≤ ∑ j : Fin m, (Pblock j).card := by
      calc m * minKCovering (ℓ - 1) k
          = ∑ _j : Fin m, minKCovering (ℓ - 1) k := by simp
        _ ≤ ∑ j : Fin m, (Pblock j).card := Finset.sum_le_sum fun j _ ↦ hblock_lb j
    omega
  refine ⟨globalSets.card, htot, ?_⟩
  -- Global elements and global subintervals (`main.tex`, lines 771–807).
  let isGlobalElem (x : Fin n) : Prop :=
    ∃ Q ∈ globalSets, ∃ hQ : Q.Nonempty, Q.min' hQ = x ∨ Q.max' hQ = x
  let blockElems (j : Fin m) : Finset (Fin n) :=
    Finset.univ.filter fun x : Fin n ↦ inBlock j x
  classical
  let globalBlocks : Finset (Fin m) :=
    Finset.univ.filter fun j : Fin m ↦ ∀ x ∈ blockElems j, isGlobalElem x
  by_cases hA : m ≤ 2 * globalBlocks.card
  · -- Case A: at least `m / 2` global subintervals.
    left
    let allGlobal : Finset (Fin n) := globalBlocks.biUnion blockElems
    have hblockElems_card : ∀ j : Fin m, (blockElems j).card = ℓ - 1 := by
      intro j
      have hlen : ℓ * j.1 + (ℓ - 1) ≤ n := by
        have h1 : ℓ * (j.1 + 1) ≤ ℓ * m := Nat.mul_le_mul_left ℓ j.2
        have h2 : ℓ * m ≤ n := Nat.mul_div_le n ℓ
        rw [mul_add, mul_one] at h1
        omega
      have heq : blockElems j =
          Finset.univ.image (fun t : Fin (ℓ - 1) ↦ ⟨ℓ * j.1 + t.1, by omega⟩) := by
        ext x
        simp only [blockElems, inBlock, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_image]
        constructor
        · intro hx
          refine ⟨⟨x.1 - ℓ * j.1, by omega⟩, ?_⟩
          ext
          dsimp only
          omega
        · rintro ⟨t, rfl⟩
          dsimp only
          omega
      rw [heq, Finset.card_image_of_injective _ (fun a b h ↦ by
        have := congrArg Fin.val h
        ext
        dsimp only at this
        omega), Finset.card_fin]
    have hblockElems_disj : Set.PairwiseDisjoint (globalBlocks : Set (Fin m)) blockElems := by
      intro j₁ _ j₂ _ hne_j
      change Disjoint (blockElems j₁) (blockElems j₂)
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have h1 := (Finset.mem_filter.mp hx1).2
      have h2 := (Finset.mem_filter.mp hx2).2
      simp only [inBlock] at h1 h2
      rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne_j) with hlt | hgt
      · have : ℓ * (j₁.1 + 1) ≤ ℓ * j₂.1 := Nat.mul_le_mul_left ℓ hlt
        rw [mul_add, mul_one] at this
        omega
      · have : ℓ * (j₂.1 + 1) ≤ ℓ * j₁.1 := Nat.mul_le_mul_left ℓ hgt
        rw [mul_add, mul_one] at this
        omega
    have hall_card : allGlobal.card = globalBlocks.card * (ℓ - 1) := by
      rw [Finset.card_biUnion hblockElems_disj]
      simp [hblockElems_card]
    let extrSets : Finset (Fin n) :=
      globalSets.attach.biUnion fun Q ↦
        {Q.1.min' (hne Q.1 (Finset.mem_filter.mp Q.2).1),
         Q.1.max' (hne Q.1 (Finset.mem_filter.mp Q.2).1)}
    have hsub_extr : allGlobal ⊆ extrSets := by
      intro x hx
      rcases Finset.mem_biUnion.mp hx with ⟨j, hjG, hxj⟩
      obtain ⟨Q, hQG, hQne, hmin_or_max⟩ := (Finset.mem_filter.mp hjG).2 x hxj
      refine Finset.mem_biUnion.mpr ⟨⟨Q, hQG⟩, Finset.mem_attach _ _, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hmin_or_max with hmin | hmax
      · exact Or.inl hmin.symm
      · exact Or.inr hmax.symm
    have hextr_card : extrSets.card ≤ 2 * globalSets.card := by
      calc extrSets.card
          ≤ ∑ Q ∈ globalSets.attach,
              ({Q.1.min' (hne Q.1 (Finset.mem_filter.mp Q.2).1),
                Q.1.max' (hne Q.1 (Finset.mem_filter.mp Q.2).1)} : Finset (Fin n)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _Q ∈ globalSets.attach, 2 := Finset.sum_le_sum fun _ _ ↦ Finset.card_le_two
        _ = 2 * globalSets.card := by simp [mul_comm]
    have h1 : globalBlocks.card * (ℓ - 1) ≤ 2 * globalSets.card := by
      rw [← hall_card]
      exact (Finset.card_le_card hsub_extr).trans hextr_card
    have h2 : m * (ℓ - 1) ≤ 2 * (globalBlocks.card * (ℓ - 1)) := by
      calc m * (ℓ - 1) ≤ (2 * globalBlocks.card) * (ℓ - 1) :=
            Nat.mul_le_mul_right (ℓ - 1) hA
        _ = 2 * (globalBlocks.card * (ℓ - 1)) := by rw [mul_assoc]
    omega
  · -- Case B: more than `m / 2` nonglobal subintervals.
    right
    let nonGlobalBlocks : Finset (Fin m) := Finset.univ \ globalBlocks
    have hng_card : m - globalBlocks.card = nonGlobalBlocks.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_fin]
    let r : ℕ := nonGlobalBlocks.card
    have hr_ge : m / 2 + 1 ≤ r := by omega
    let emb : Fin r ↪o Fin m := nonGlobalBlocks.orderEmbOfFin rfl
    have hemb_mem : ∀ t : Fin r, emb t ∈ nonGlobalBlocks := fun t ↦
      nonGlobalBlocks.orderEmbOfFin_mem rfl t
    -- Pick a nonglobal element in each nonglobal block.
    have hex_ng : ∀ t : Fin r, ∃ x ∈ blockElems (emb t), ¬isGlobalElem x := by
      intro t
      have hnot : emb t ∉ globalBlocks := (Finset.mem_sdiff.mp (hemb_mem t)).2
      simp only [globalBlocks, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
      push Not at hnot
      exact hnot
    choose ngElem hng_mem hng_not using hex_ng
    -- Boundary elements `sep t = ℓ * (emb t).1 + (ℓ - 1)` for `t < m / 2`.
    let q : ℕ := m / 2
    have hq_lt_r : q < r := by omega
    let sep (t : Fin q) : Fin n :=
      ⟨ℓ * (emb ⟨t.1, lt_trans t.2 hq_lt_r⟩).1 + (ℓ - 1), by
        have hlt : (emb ⟨t.1, lt_trans t.2 hq_lt_r⟩).1 + 1 ≤ m :=
          (emb ⟨t.1, lt_trans t.2 hq_lt_r⟩).2
        have h1 : ℓ * ((emb ⟨t.1, lt_trans t.2 hq_lt_r⟩).1 + 1) ≤ ℓ * m :=
          Nat.mul_le_mul_left ℓ hlt
        have h2 : ℓ * m ≤ n := Nat.mul_div_le n ℓ
        rw [mul_add, mul_one] at h1
        omega⟩
    have hsep_not_inBlock : ∀ (t : Fin q) (j : Fin m), ¬inBlock j (sep t) := by
      intro t j hin
      simp only [inBlock, sep] at hin
      have hmod : (ℓ * (emb ⟨t.1, lt_trans t.2 hq_lt_r⟩).1 + (ℓ - 1)) % ℓ = ℓ - 1 := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have hmod2 : (ℓ * (emb ⟨t.1, lt_trans t.2 hq_lt_r⟩).1 + (ℓ - 1)) % ℓ < ℓ - 1 := by
        have hsub : ℓ * (emb ⟨t.1, lt_trans t.2 hq_lt_r⟩).1 + (ℓ - 1) - ℓ * j.1 < ℓ - 1 := by omega
        have heq : ℓ * (emb ⟨t.1, lt_trans t.2 hq_lt_r⟩).1 + (ℓ - 1) =
            ℓ * j.1 + (ℓ * (emb ⟨t.1, lt_trans t.2 hq_lt_r⟩).1 + (ℓ - 1) - ℓ * j.1) := by omega
        rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        exact hsub
      omega
    -- Project `globalSets` to subsets of `Fin q` via `sep`.
    let projG : Finset (Fin n) → Finset (Fin q) := fun Q ↦
      Finset.univ.filter fun t : Fin q ↦ sep t ∈ Q
    have hcov_q : IsKCovering q (k - 2) (globalSets.image projG) := by
      rw [isKCovering_iff]
      intro a c hac
      let a' : Fin r := ⟨a.1, lt_trans a.2 hq_lt_r⟩
      let b' : Fin r := ⟨c.1 + 1, by omega⟩
      have hab' : a' < b' := by change a.1 < c.1 + 1; omega
      have hemb_lt : emb a' < emb b' := emb.strictMono hab'
      let x := ngElem a'
      let y := ngElem b'
      have hx_in : inBlock (emb a') x := (Finset.mem_filter.mp (hng_mem a')).2
      have hy_in : inBlock (emb b') y := (Finset.mem_filter.mp (hng_mem b')).2
      have hxy : x ≤ y := by
        change x.1 ≤ y.1
        have h1 : ℓ * ((emb a').1 + 1) ≤ ℓ * (emb b').1 := Nat.mul_le_mul_left ℓ hemb_lt
        rw [mul_add, mul_one] at h1
        simp only [inBlock] at hx_in hy_in
        omega
      obtain ⟨F, hFP, hFcard, hunion⟩ := (isKCovering_iff.mp hP) x y hxy
      -- `x` must be covered by a non-global set `Q₁ ⊆ blockElems (emb a')`.
      have hxmem : x ∈ F.biUnion id := by
        rw [hunion]; exact Finset.left_mem_Icc.mpr hxy
      rcases Finset.mem_biUnion.mp hxmem with ⟨Q₁, hQ₁F, hxQ₁⟩
      have hQ₁_ne : Q₁.Nonempty := hne Q₁ (hFP hQ₁F)
      have hQ₁_min : Q₁.min' hQ₁_ne = x := by
        apply le_antisymm
        · exact Finset.min'_le Q₁ x hxQ₁
        · apply Finset.le_min'
          intro z hz
          have hzI : z ∈ Finset.Icc x y := by
            rw [← hunion]; exact Finset.mem_biUnion.mpr ⟨Q₁, hQ₁F, hz⟩
          exact (Finset.mem_Icc.mp hzI).1
      have hQ₁_notG : Q₁ ∉ globalSets := fun hQ₁G ↦
        hng_not a' ⟨Q₁, hQ₁G, hQ₁_ne, Or.inl hQ₁_min⟩
      have hQ₁_block : ∃ j : Fin m, ∀ z ∈ Q₁, inBlock j z := by
        simp only [globalSets, Finset.mem_filter] at hQ₁_notG
        push Not at hQ₁_notG
        exact hQ₁_notG (hFP hQ₁F)
      -- `y` must be covered by a non-global set `Q₂ ⊆ blockElems (emb b')`.
      have hymem : y ∈ F.biUnion id := by
        rw [hunion]; exact Finset.right_mem_Icc.mpr hxy
      rcases Finset.mem_biUnion.mp hymem with ⟨Q₂, hQ₂F, hyQ₂⟩
      have hQ₂_ne : Q₂.Nonempty := hne Q₂ (hFP hQ₂F)
      have hQ₂_max : Q₂.max' hQ₂_ne = y := by
        apply le_antisymm
        · apply Finset.max'_le
          intro z hz
          have hzI : z ∈ Finset.Icc x y := by
            rw [← hunion]; exact Finset.mem_biUnion.mpr ⟨Q₂, hQ₂F, hz⟩
          exact (Finset.mem_Icc.mp hzI).2
        · exact Finset.le_max' Q₂ y hyQ₂
      have hQ₂_notG : Q₂ ∉ globalSets := fun hQ₂G ↦
        hng_not b' ⟨Q₂, hQ₂G, hQ₂_ne, Or.inr hQ₂_max⟩
      have hQ₂_block : ∃ j : Fin m, ∀ z ∈ Q₂, inBlock j z := by
        simp only [globalSets, Finset.mem_filter] at hQ₂_notG
        push Not at hQ₂_notG
        exact hQ₂_notG (hFP hQ₂F)
      -- `Q₁ ≠ Q₂` because `x` and `y` lie in distinct blocks `emb a' < emb b'`.
      have hQ₁_ne_Q₂ : Q₁ ≠ Q₂ := by
        rintro rfl
        obtain ⟨j, hj⟩ := hQ₁_block
        have hxj := hj x hxQ₁
        have hyj := hj y hyQ₂
        simp only [inBlock] at hx_in hy_in hxj hyj
        have hja : j.1 = (emb a').1 := by
          by_contra hne_ja
          rcases Nat.lt_or_gt_of_ne hne_ja with hlt | hgt
          · have : ℓ * (j.1 + 1) ≤ ℓ * (emb a').1 := Nat.mul_le_mul_left ℓ hlt
            rw [mul_add, mul_one] at this; omega
          · have : ℓ * ((emb a').1 + 1) ≤ ℓ * j.1 := Nat.mul_le_mul_left ℓ hgt
            rw [mul_add, mul_one] at this; omega
        have hjb : j.1 = (emb b').1 := by
          by_contra hne_jb
          rcases Nat.lt_or_gt_of_ne hne_jb with hlt | hgt
          · have : ℓ * (j.1 + 1) ≤ ℓ * (emb b').1 := Nat.mul_le_mul_left ℓ hlt
            rw [mul_add, mul_one] at this; omega
          · have : ℓ * ((emb b').1 + 1) ≤ ℓ * j.1 := Nat.mul_le_mul_left ℓ hgt
            rw [mul_add, mul_one] at this; omega
        have : (emb a').1 < (emb b').1 := hemb_lt
        omega
      -- Keep only global sets among `F \ {Q₁, Q₂}`.
      let F' : Finset (Finset (Fin n)) := ((F.erase Q₁).erase Q₂).filter (· ∈ globalSets)
      have hF'_sub : F' ⊆ globalSets := fun Q hQ ↦ (Finset.mem_filter.mp hQ).2
      have hF'_card : F'.card ≤ k - 2 := by
        have h1 : Q₂ ∈ F.erase Q₁ := Finset.mem_erase.mpr ⟨hQ₁_ne_Q₂.symm, hQ₂F⟩
        have h2 : ((F.erase Q₁).erase Q₂).card + 2 = F.card := by
          rw [Finset.card_erase_of_mem h1, Finset.card_erase_of_mem hQ₁F]
          have : 2 ≤ F.card := by
            have hsub2 : {Q₁, Q₂} ⊆ F := by
              intro Q hQ
              simp only [Finset.mem_insert, Finset.mem_singleton] at hQ
              rcases hQ with rfl | rfl <;> assumption
            calc 2 = ({Q₁, Q₂} : Finset _).card := (Finset.card_pair hQ₁_ne_Q₂).symm
              _ ≤ F.card := Finset.card_le_card hsub2
          omega
        have h3 : F'.card ≤ ((F.erase Q₁).erase Q₂).card := Finset.card_filter_le _ _
        omega
      -- Key equivalence: `sep t ∈ [x, y] ↔ a ≤ t ∧ t ≤ c`.
      have hsep_iff : ∀ t : Fin q, sep t ∈ Finset.Icc x y ↔ a ≤ t ∧ t ≤ c := by
        intro t
        simp only [Finset.mem_Icc, Fin.le_def, sep]
        simp only [inBlock] at hx_in hy_in
        let t' : Fin r := ⟨t.1, lt_trans t.2 hq_lt_r⟩
        constructor
        · rintro ⟨hlo, hhi⟩
          constructor
          · by_contra hlt
            push Not at hlt
            have hlt' : emb t' < emb a' := emb.strictMono (by change t.1 < a.1; omega)
            have hmul : ℓ * ((emb t').1 + 1) ≤ ℓ * (emb a').1 := Nat.mul_le_mul_left ℓ hlt'
            rw [mul_add, mul_one] at hmul
            change ℓ * (emb t').1 + (ℓ - 1) ≥ x.1 at hlo
            omega
          · by_contra hgt
            push Not at hgt
            have hle' : emb b' ≤ emb t' := emb.monotone (by change c.1 + 1 ≤ t.1; omega)
            have hmul : ℓ * (emb b').1 ≤ ℓ * (emb t').1 := Nat.mul_le_mul_left ℓ hle'
            change ℓ * (emb t').1 + (ℓ - 1) ≤ y.1 at hhi
            omega
        · rintro ⟨hat, htc⟩
          have hle1 : emb a' ≤ emb t' := emb.monotone (by change a.1 ≤ t.1; omega)
          have hlt2 : emb t' < emb b' := emb.strictMono (by change t.1 < c.1 + 1; omega)
          have hmul1 : ℓ * (emb a').1 ≤ ℓ * (emb t').1 := Nat.mul_le_mul_left ℓ hle1
          have hmul2 : ℓ * ((emb t').1 + 1) ≤ ℓ * (emb b').1 := Nat.mul_le_mul_left ℓ hlt2
          rw [mul_add, mul_one] at hmul2
          change x.1 ≤ ℓ * (emb t').1 + (ℓ - 1) ∧ ℓ * (emb t').1 + (ℓ - 1) ≤ y.1
          omega
      refine ⟨F'.image projG, Finset.image_subset_image hF'_sub,
        (Finset.card_image_le).trans hF'_card, ?_⟩
      ext t
      simp only [Finset.mem_biUnion, Finset.mem_image, id_eq, Finset.mem_Icc]
      constructor
      · rintro ⟨_, ⟨Q, hQF', rfl⟩, hsepQ⟩
        have hsepQ' : sep t ∈ Q := (Finset.mem_filter.mp hsepQ).2
        have hQF : Q ∈ F :=
          Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_filter.mp hQF').1)
        have hmem : sep t ∈ Finset.Icc x y := by
          rw [← hunion]
          exact Finset.mem_biUnion.mpr ⟨Q, hQF, hsepQ'⟩
        exact (hsep_iff t).mp hmem
      · intro ht
        have hmem : sep t ∈ F.biUnion id := by
          rw [hunion]
          exact (hsep_iff t).mpr ht
        rcases Finset.mem_biUnion.mp hmem with ⟨Q, hQF, hsepQ⟩
        have hQG : Q ∈ globalSets := by
          refine Finset.mem_filter.mpr ⟨hFP hQF, fun j hj ↦ ?_⟩
          exact hsep_not_inBlock t j (hj (sep t) hsepQ)
        have hne1 : Q ≠ Q₁ := by rintro rfl; exact hQ₁_notG hQG
        have hne2 : Q ≠ Q₂ := by rintro rfl; exact hQ₂_notG hQG
        have hQF' : Q ∈ F' :=
          Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne2, Finset.mem_erase.mpr ⟨hne1, hQF⟩⟩,
            hQG⟩
        exact ⟨projG Q, ⟨Q, hQF', rfl⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsepQ⟩⟩
    exact (minKCovering_le_card hcov_q).trans Finset.card_image_le

/-! ### Uniform Lower Bound `n * λ(k, n) ≤ 37 * P_k(n)` for All `k ≥ 2`, `n ≥ 1` -/

/-- Base case `k = 3`: `n * (λ(3, n) - 5) ≤ 32 * P_3(n)` for all `n`. -/
private theorem thirtyTwo_mul_minKCovering_three_ge (n : ℕ) :
    n * (lambda 3 n - 5) ≤ 32 * minKCovering n 3 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases lt_or_ge n 4096 with hlt | hge
    · have hlam : lambda 3 n ≤ 4 := by
        rw [show (3 : ℕ) = 2 * 1 + 1 from rfl, lambda_odd_le_iff, ackB_one]
        have : 2 ^ (2 ^ 4) = 65536 := by decide
        omega
      have hsub : lambda 3 n - 5 = 0 := by omega
      rw [hsub, mul_zero]
      exact Nat.zero_le _
    · -- Choose `ℓ = Nat.sqrt n / 4 ≥ 16`.
      let s : ℕ := Nat.sqrt n
      have hs_ge : 64 ≤ s := by
        have h64 : 64 ^ 2 ≤ n := by omega
        exact Nat.le_sqrt.mpr (by simpa [sq] using h64)
      have hs_le_n : s ≤ n := Nat.sqrt_le_self n
      have hs_sq_le : s * s ≤ n := Nat.sqrt_le n
      have hn_lt_succ_sq : n < (s + 1) * (s + 1) := Nat.lt_succ_sqrt n
      let ℓ : ℕ := s / 4
      have hℓ_ge : 16 ≤ ℓ := by omega
      have hℓ_lt : ℓ - 1 < n := by omega
      set m : ℕ := n / ℓ
      obtain ⟨G, hrec, hcase⟩ := minKCovering_rec (k := 3) (n := n) (ℓ := ℓ) (by decide) (by omega)
      change m * minKCovering (ℓ - 1) 3 + G ≤ minKCovering n 3 at hrec
      change m * (ℓ - 1) ≤ 4 * G ∨ minKCovering (m / 2) (3 - 2) ≤ G at hcase
      have hih := ih (ℓ - 1) hℓ_lt
      -- Check `λ(3, n) ≤ λ(3, ℓ - 1) + 2`, via `n ≤ (ℓ - 1)^4`.
      have hpow4 : n ≤ (ℓ - 1) ^ 4 := by
        have h1 : s + 1 ≤ 4 * (ℓ - 1) + 8 := by omega
        have h2 : 4 * (ℓ - 1) + 8 ≤ (ℓ - 1) ^ 2 := by
          obtain ⟨u, hu⟩ : ∃ u, ℓ - 1 = u + 15 := ⟨ℓ - 16, by omega⟩
          rw [hu]
          nlinarith
        have h3 : s + 1 ≤ (ℓ - 1) ^ 2 := h1.trans h2
        calc n ≤ (s + 1) ^ 2 := by rw [sq]; exact hn_lt_succ_sq.le
          _ ≤ ((ℓ - 1) ^ 2) ^ 2 := Nat.pow_le_pow_left h3 2
          _ = (ℓ - 1) ^ 4 := by rw [← pow_mul]
      have hlam_drop : lambda 3 n ≤ lambda 3 (ℓ - 1) + 2 := by
        have hstep1 : lambda 3 n ≤ lambda 3 ((ℓ - 1) ^ 2) + 1 :=
          lambda_le_add_one_of_le_sq (by decide) (by simpa [← pow_mul] using hpow4)
        have hstep2 : lambda 3 ((ℓ - 1) ^ 2) ≤ lambda 3 (ℓ - 1) + 1 :=
          lambda_le_add_one_of_le_sq (by decide) le_rfl
        omega
      -- Bound `G` in both cases: `3 * n ≤ 32 * G`.
      have hG_ge : 3 * n ≤ 32 * G := by
        rcases hcase with hA | hB
        · -- Case A: `m * (ℓ - 1) ≤ 4 * G`.
          have hm_ge : n < (m + 1) * ℓ := by
            have := Nat.lt_div_mul_add (a := n) (b := ℓ) (by omega)
            rw [add_mul, one_mul]
            omega
          have hml : 3 * n ≤ 8 * (m * (ℓ - 1)) := by
            have h1 : m * ℓ ≤ n := Nat.div_mul_le_self n ℓ
            have hml_add : m * (ℓ - 1) + m = m * ℓ := by
              have hℓ1 : ℓ = (ℓ - 1) + 1 := by omega
              conv_rhs => rw [hℓ1, mul_add, mul_one]
            have h3 : n ≤ m * ℓ + ℓ := by
              rw [add_mul, one_mul] at hm_ge
              omega
            have h4 : 16 * m ≤ m * ℓ := by
              calc 16 * m = m * 16 := mul_comm _ _
                _ ≤ m * ℓ := Nat.mul_le_mul_left m hℓ_ge
            have h5 : 16 * ℓ ≤ n := by
              have h6 : 4 * ℓ ≤ s := by omega
              have : 16 * ℓ ≤ s * s := by nlinarith
              omega
            omega
          omega
        · -- Case B: `P_1(m / 2) ≤ G`, and `m ≥ 4 * s` so `m / 2 ≥ 2 * s`.
          rw [show (3 - 2 : ℕ) = 1 from rfl, minKCovering_one] at hB
          have hm_ge : 4 * s ≤ m := by
            have h4 : 4 * s * ℓ ≤ s * s := by
              have hℓs : 4 * ℓ ≤ s := by omega
              nlinarith
            exact (Nat.le_div_iff_mul_le (by omega)).mpr (h4.trans hs_sq_le)
          have hhalf : 2 * s ≤ m / 2 := by omega
          have htri : n ≤ (m / 2) * (m / 2 + 1) / 2 := by
            have hprod : (s + 1) * (s + 1) ≤ (2 * s) * (2 * s + 1) / 2 := by
              have h2 : 2 * ((s + 1) * (s + 1)) ≤ 2 * s * (2 * s + 1) := by nlinarith
              omega
            have hmono : (2 * s) * (2 * s + 1) ≤ (m / 2) * (m / 2 + 1) :=
              Nat.mul_le_mul hhalf (by omega)
            have hdiv : (2 * s) * (2 * s + 1) / 2 ≤ (m / 2) * (m / 2 + 1) / 2 :=
              Nat.div_le_div_right hmono
            omega
          omega
      -- Combine `m * 32 * P_3(ℓ - 1) + 32 * G`.
      let L : ℕ := lambda 3 (ℓ - 1) - 5
      have hlam_L : lambda 3 n - 5 ≤ L + 2 := by omega
      have h4L_le : 4 * L ≤ ℓ := by
        rcases le_or_gt ℓ 65536 with hle | hgt
        · have hlam4 : lambda 3 (ℓ - 1) ≤ 4 := by
            rw [show (3 : ℕ) = 2 * 1 + 1 from rfl, lambda_odd_le_iff, ackB_one]
            have : 2 ^ (2 ^ 4) = 65536 := by decide
            omega
          omega
        · have h1 : lambda 3 (ℓ - 1) ≤ Nat.clog 2 ℓ :=
            (lambda_le_clog_two (by decide) (ℓ - 1)).trans (Nat.clog_mono_right 2 (by omega))
          have h2 := clog_two_add_one_le_div_128 (y := ℓ) (by omega)
          omega
      have hmL : 4 * (m * L) ≤ n := by
        calc 4 * (m * L) = m * (4 * L) := by ring
          _ ≤ m * ℓ := Nat.mul_le_mul_left m h4L_le
          _ ≤ n := Nat.div_mul_le_self n ℓ
      have hℓL : 4 * (ℓ * L) ≤ n := by
        have h4ℓ : 4 * ℓ ≤ s := by omega
        have hLℓ : L ≤ ℓ := by omega
        have : 4 * (ℓ * L) ≤ s * s := by nlinarith
        omega
      have hml_sub : n ≤ m * (ℓ - 1) + m + ℓ := by
        have h1 : n < m * ℓ + ℓ := by
          have := Nat.lt_div_mul_add (a := n) (b := ℓ) (by omega)
          omega
        have h2 : m * (ℓ - 1) + m = m * ℓ := by
          have hℓ1 : ℓ = (ℓ - 1) + 1 := by omega
          conv_rhs => rw [hℓ1, mul_add, mul_one]
        omega
      have hnL : n * L ≤ m * (ℓ - 1) * L + m * L + ℓ * L := by
        calc n * L ≤ (m * (ℓ - 1) + m + ℓ) * L := Nat.mul_le_mul_right L hml_sub
          _ = m * (ℓ - 1) * L + m * L + ℓ * L := by ring
      have hm_ih : m * (ℓ - 1) * L ≤ 32 * (m * minKCovering (ℓ - 1) 3) := by
        calc m * (ℓ - 1) * L = m * ((ℓ - 1) * L) := by rw [mul_assoc]
          _ ≤ m * (32 * minKCovering (ℓ - 1) 3) := Nat.mul_le_mul_left m hih
          _ = 32 * (m * minKCovering (ℓ - 1) 3) := by ring
      have htot_step : n * (lambda 3 n - 5) ≤ n * L + 2 * n := by
        calc n * (lambda 3 n - 5) ≤ n * (L + 2) := Nat.mul_le_mul_left n hlam_L
          _ = n * L + 2 * n := by ring
      omega

/-- Inductive core for all `k ≥ 2`: `n * (λ(k, n) - 5) ≤ 32 * P_k(n)`. -/
private theorem thirtyTwo_mul_minKCovering_ge :
    ∀ k : ℕ, 2 ≤ k → ∀ n : ℕ, n * (lambda k n - 5) ≤ 32 * minKCovering n k := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ihk =>
    intro hk n
    rcases lt_or_ge k 4 with hlt4 | hk4
    · have hk23 : k = 2 ∨ k = 3 := by omega
      rcases hk23 with rfl | rfl
      · have h2 := four_mul_minKCovering_two_ge n
        have hsub : lambda 2 n - 5 ≤ lambda 2 n - 2 := by omega
        have hmul := Nat.mul_le_mul_left n hsub
        omega
      · exact thirtyTwo_mul_minKCovering_three_ge n
    · -- General inductive step `k ≥ 4`: strong induction on `n`.
      induction n using Nat.strongRecOn with
      | ind n ihn =>
        set y : ℕ := lambda (k - 2) n
        rcases lt_or_ge y 2048 with hy_lt | hy_ge
        · have hlam5 := lambda_le_five_of_prev_lt hk4 hy_lt
          have hsub : lambda k n - 5 = 0 := by omega
          rw [hsub, mul_zero]
          exact Nat.zero_le _
        · -- Here `y = λ(k - 2, n) ≥ 2048`. Choose `ℓ = y / 128 ≥ 16`.
          have hy_clog : y ≤ Nat.clog 2 n := lambda_le_clog_two (by omega) n
          have h2048 : 2048 ≤ n := by
            have hlt_clog : 11 < Nat.clog 2 n := by omega
            have hgt : 2 ^ 11 < n := (Nat.lt_clog_iff_pow_lt (by decide)).mp hlt_clog
            have h11 : (2048 : ℕ) = 2 ^ 11 := by decide
            omega
          let ℓ : ℕ := y / 128
          have hℓ_ge : 16 ≤ ℓ := by omega
          have hℓ_le_y : ℓ ≤ y := Nat.div_le_self y 128
          have hy_lt_n : y < n := lambda_lt_self (by omega) (by omega)
          have hℓ_lt_n : ℓ - 1 < n := by omega
          -- Key step bound: `λ(k - 2, y) ≤ ℓ - 1`, hence `λ(k, n) ≤ λ(k, ℓ - 1) + 2`.
          have hdouble : lambda (k - 2) y ≤ ℓ - 1 := by
            have h1 : lambda (k - 2) y ≤ Nat.clog 2 y := lambda_le_clog_two (by omega) y
            have h2 := clog_two_add_one_le_div_128 hy_ge
            omega
          have hlam_drop : lambda k n ≤ lambda k (ℓ - 1) + 2 :=
            lambda_le_of_double_step (by omega) hdouble
          -- Key size relation: `n ≥ (8 * y)^2`, hence `n ≥ (16 * ℓ)^2` and `4 * y^2 ≤ n`.
          have hsq_clog : 64 * (Nat.clog 2 n) ^ 2 ≤ n := by
            have hpow : ∀ t : ℕ, 20 ≤ t → 64 * (t + 1) ^ 2 ≤ 2 ^ t := by
              intro t ht
              induction t, ht using Nat.le_induction with
              | base => decide
              | succ t ht iht =>
                have hstep : (t + 1 + 1) ^ 2 ≤ 2 * (t + 1) ^ 2 := by nlinarith
                calc 64 * (t + 1 + 1) ^ 2 ≤ 2 * (64 * (t + 1) ^ 2) := by omega
                  _ ≤ 2 * 2 ^ t := Nat.mul_le_mul_left 2 iht
                  _ = 2 ^ (t + 1) := (pow_succ' 2 t).symm
            have ht20 : 20 ≤ Nat.clog 2 n - 1 := by omega
            have hprev : 2 ^ (Nat.clog 2 n - 1) < n :=
              (Nat.lt_clog_iff_pow_lt (by decide)).mp (by omega)
            have hb := hpow (Nat.clog 2 n - 1) ht20
            have heq : Nat.clog 2 n - 1 + 1 = Nat.clog 2 n := by omega
            rw [heq] at hb
            omega
          have hsq_y : 64 * y ^ 2 ≤ n := by
            have := Nat.pow_le_pow_left hy_clog 2
            nlinarith
          set m : ℕ := n / ℓ
          obtain ⟨G, hrec, hcase⟩ :=
            minKCovering_rec (k := k) (n := n) (ℓ := ℓ) (by omega) (by omega)
          change m * minKCovering (ℓ - 1) k + G ≤ minKCovering n k at hrec
          change m * (ℓ - 1) ≤ 4 * G ∨ minKCovering (m / 2) (k - 2) ≤ G at hcase
          have hih_n := ihn (ℓ - 1) hℓ_lt_n
          -- Show `3 * n ≤ 32 * G` in both Case A and Case B.
          have hG_ge : 3 * n ≤ 32 * G := by
            rcases hcase with hA | hB
            · -- Case A: `m * (ℓ - 1) ≤ 4 * G`.
              have hm_lt : n < m * ℓ + ℓ := by
                have := Nat.lt_div_mul_add (a := n) (b := ℓ) (by omega)
                omega
              have hml_eq : m * (ℓ - 1) + m = m * ℓ := by
                have hℓ1 : ℓ = (ℓ - 1) + 1 := by omega
                conv_rhs => rw [hℓ1, mul_add, mul_one]
              have hm_le : 16 * m ≤ m * ℓ := by
                calc 16 * m = m * 16 := mul_comm _ _
                  _ ≤ m * ℓ := Nat.mul_le_mul_left m hℓ_ge
              have hℓ_small : 16 * ℓ ≤ n := by
                have h128 : 128 * ℓ ≤ y := by omega
                have hy_sq : y ≤ y ^ 2 := by rw [sq]; exact Nat.le_mul_self y
                omega
              have hml_ge : 3 * n ≤ 8 * (m * (ℓ - 1)) := by
                have : m * ℓ ≤ n := Nat.div_mul_le_self n ℓ
                omega
              omega
            · -- Case B: `P_{k - 2}(m / 2) ≤ G`.
              have hih_prev := ihk (k - 2) (by omega) (by omega) (m / 2)
              -- Show `n ≤ 8 * ℓ * (m / 2)` and `n ≤ (m / 2)^2`.
              have hm_ge_4 : 4 ≤ m := by
                have h128 : 128 * ℓ ≤ y := by omega
                have hy_sq : y ≤ y ^ 2 := by rw [sq]; exact Nat.le_mul_self y
                have h4ℓ : 4 * ℓ ≤ n := by omega
                exact (Nat.le_div_iff_mul_le (by omega)).mpr h4ℓ
              have hn_le_8 : n ≤ 8 * ℓ * (m / 2) := by
                have hm_lt : n < (m + 1) * ℓ := by
                  have := Nat.lt_div_mul_add (a := n) (b := ℓ) (by omega)
                  rw [add_mul, one_mul]
                  omega
                have h1 : m + 1 ≤ 8 * (m / 2) := by omega
                calc n ≤ (m + 1) * ℓ := hm_lt.le
                  _ ≤ 8 * (m / 2) * ℓ := Nat.mul_le_mul_right ℓ h1
                  _ = 8 * ℓ * (m / 2) := by ring
              have hn_le_sq : n ≤ (m / 2) ^ 2 := by
                have h8ℓ : 8 * ℓ ≤ y := by omega
                have h1 : 64 * ℓ ^ 2 ≤ n := by nlinarith
                have h2 : n * n ≤ (8 * ℓ * (m / 2)) ^ 2 := by
                  rw [sq]
                  exact Nat.mul_le_mul hn_le_8 hn_le_8
                have h3 : (8 * ℓ * (m / 2)) ^ 2 = 64 * ℓ ^ 2 * (m / 2) ^ 2 := by ring
                rw [h3] at h2
                have h4 : 64 * ℓ ^ 2 * (m / 2) ^ 2 ≤ n * (m / 2) ^ 2 :=
                  Nat.mul_le_mul_right _ h1
                have h5 : n * n ≤ n * (m / 2) ^ 2 := h2.trans h4
                exact Nat.le_of_mul_le_mul_left h5 (by omega)
              -- Show `y / 4 ≤ λ(k - 2, m / 2) - 5`.
              have hlam_half : y / 4 ≤ lambda (k - 2) (m / 2) - 5 := by
                rcases eq_or_lt_of_le (by omega : 2 ≤ k - 2) with hk2 | hk3
                · have hsq2 := lambda_two_le_two_mul_of_le_sq hn_le_sq
                  have hy2 : y = lambda 2 n := by simp [y, ← hk2]
                  have hm2 : lambda (k - 2) (m / 2) = lambda 2 (m / 2) := by simp [← hk2]
                  omega
                · have hsq3 := lambda_le_add_one_of_le_sq (k := k - 2) hk3 hn_le_sq
                  omega
              have h128 : 128 * ℓ ≤ y := by omega
              have hprod : 3 * n ≤ (m / 2) * (lambda (k - 2) (m / 2) - 5) := by
                have h1 : 32 * ℓ ≤ y / 4 := by omega
                calc 3 * n ≤ 3 * (8 * ℓ * (m / 2)) := Nat.mul_le_mul_left 3 hn_le_8
                  _ = (m / 2) * (24 * ℓ) := by ring
                  _ ≤ (m / 2) * (32 * ℓ) := Nat.mul_le_mul_left _ (by omega)
                  _ ≤ (m / 2) * (y / 4) := Nat.mul_le_mul_left _ h1
                  _ ≤ (m / 2) * (lambda (k - 2) (m / 2) - 5) := Nat.mul_le_mul_left _ hlam_half
              omega
          -- Combine `m * 32 * P_k(ℓ - 1) + 32 * G`.
          let L : ℕ := lambda k (ℓ - 1) - 5
          have hlam_L : lambda k n - 5 ≤ L + 2 := by omega
          have hL_le : 4 * L ≤ ℓ := by
            have h1 : lambda k (ℓ - 1) ≤ Nat.logStar (ℓ - 1) := lambda_le_logStar hk4 (ℓ - 1)
            have h2 : Nat.logStar (ℓ - 1) ≤ Nat.logStar ℓ := Nat.logStar_mono (by omega)
            have h3 := four_mul_logStar_le hℓ_ge
            omega
          have hmL : 4 * (m * L) ≤ n := by
            calc 4 * (m * L) = m * (4 * L) := by ring
              _ ≤ m * ℓ := Nat.mul_le_mul_left m hL_le
              _ ≤ n := Nat.div_mul_le_self n ℓ
          have hℓL : 4 * (ℓ * L) ≤ n := by
            have hLℓ : L ≤ ℓ := by omega
            have : 4 * (ℓ * L) ≤ 64 * y ^ 2 := by nlinarith
            omega
          have hml_sub : n ≤ m * (ℓ - 1) + m + ℓ := by
            have h1 : n < m * ℓ + ℓ := by
              have := Nat.lt_div_mul_add (a := n) (b := ℓ) (by omega)
              omega
            have h2 : m * (ℓ - 1) + m = m * ℓ := by
              have hℓ1 : ℓ = (ℓ - 1) + 1 := by omega
              conv_rhs => rw [hℓ1, mul_add, mul_one]
            omega
          have hnL : n * L ≤ m * (ℓ - 1) * L + m * L + ℓ * L := by
            calc n * L ≤ (m * (ℓ - 1) + m + ℓ) * L := Nat.mul_le_mul_right L hml_sub
              _ = m * (ℓ - 1) * L + m * L + ℓ * L := by ring
          have hm_ih : m * (ℓ - 1) * L ≤ 32 * (m * minKCovering (ℓ - 1) k) := by
            calc m * (ℓ - 1) * L = m * ((ℓ - 1) * L) := by rw [mul_assoc]
              _ ≤ m * (32 * minKCovering (ℓ - 1) k) := Nat.mul_le_mul_left m hih_n
              _ = 32 * (m * minKCovering (ℓ - 1) k) := by ring
          have htot_step : n * (lambda k n - 5) ≤ n * L + 2 * n := by
            calc n * (lambda k n - 5) ≤ n * (L + 2) := Nat.mul_le_mul_left n hlam_L
              _ = n * L + 2 * n := by ring
          omega

/-- Uniform `Ω(n λ(k, n))` lower bound for `P_k(n)` (`main.tex`, line 682):
`n * λ(k, n) ≤ 37 * P_k(n)` for every `k ≥ 2` and every `n : ℕ`. -/
theorem thirtySeven_mul_minKCovering_ge {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    n * lambda k n ≤ 37 * minKCovering n k := by
  have h1 := thirtyTwo_mul_minKCovering_ge k hk n
  have h2 := self_le_minKCovering n (by omega : 1 ≤ k)
  have hsplit : n * lambda k n ≤ n * (lambda k n - 5) + 5 * n := by
    have : lambda k n ≤ (lambda k n - 5) + 5 := by omega
    calc n * lambda k n ≤ n * ((lambda k n - 5) + 5) := Nat.mul_le_mul_left n this
      _ = n * (lambda k n - 5) + 5 * n := by ring
  omega

/-- Main Linear Product Lower Bound (`main.tex`, Section 2.2):
for every `k ≥ 2` and every `n : ℕ`, any semigroup-oblivious `k`-step Linear Product scheme
requires preprocessing size at least `(1 / 37) * n * λ(k, n)`. -/
theorem linearQueryScheme_size_ge {n k : ℕ} (hk : 2 ≤ k) (scheme : LinearQueryScheme n k) :
    n * lambda k n ≤ 37 * scheme.prog.size :=
  (thirtySeven_mul_minKCovering_ge hk n).trans
    (Nat.mul_le_mul_left 37 (minKCovering_le_linearQueryScheme_size scheme))

/-- Strengthened Lower Bound for Commutative Idempotent Semigroups (`main.tex`, lines 693–710):
even a scheme required only to work on `UnionSemigroup (Fin n)` (commutative and idempotent)
must satisfy `n * λ(k, n) ≤ 37 * prog.size` for `k ≥ 2`. -/
theorem unionSemigroup_scheme_size_ge {n k : ℕ} (hk : 2 ≤ k) (prog : PrepProgram (Fin n))
    (plan : ∀ (i j : Fin n), i ≤ j → List (Fin prog.size))
    (hne : ∀ i j h, plan i j h ≠ [])
    (hlen : ∀ i j h, (plan i j h).length ≤ k)
    (hcorr : ∀ i j h,
      listProd ((plan i j h).map (prog.eval (UnionSemigroup.singleton (α := Fin n))))
        (by simp [hne i j h]) =
        rangeProd (UnionSemigroup.singleton (α := Fin n)) i j h) :
    n * lambda k n ≤ 37 * prog.size :=
  (thirtySeven_mul_minKCovering_ge hk n).trans
    (Nat.mul_le_mul_left 37 (minKCovering_le_of_unionSemigroup prog plan hne hlen hcorr))

/-- Inverse-Ackermann Lower Bound for Linear (and `O(n α(n))`) Preprocessing
(`main.tex`, lines 649–653): for any constant `C : ℕ`, there exists `N₀` such that for all
`n ≥ N₀`, any `k`-step `LinearQueryScheme n k` with `prog.size ≤ C * n * α(n)` (in particular,
any linear-preprocessing scheme with `prog.size ≤ C * n`) must satisfy `2 * α(n) - 3 ≤ k`. -/
theorem linearQueryScheme_steps_ge_alpha (C : ℕ) :
    ∃ N₀ : ℕ, ∀ n k : ℕ, N₀ ≤ n → (scheme : LinearQueryScheme n k) →
      scheme.prog.size ≤ C * n * alpha n → 2 * alpha n - 3 ≤ k := by
  obtain ⟨N₀, hN₀⟩ := exists_mul_alpha_lt_lambda_two_sub_two (37 * C)
  refine ⟨max N₀ 1, fun n k hn scheme hsize ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  obtain ⟨ha4, hlam_gt⟩ := hN₀ n (le_trans (le_max_left _ _) hn)
  have hk_pos : 1 ≤ k := by
    have hne := scheme.plan_ne_nil ⟨0, hn1⟩ ⟨0, hn1⟩ le_rfl
    have hlen := scheme.plan_length_le ⟨0, hn1⟩ ⟨0, hn1⟩ le_rfl
    have hpos : 0 < (scheme.plan ⟨0, hn1⟩ ⟨0, hn1⟩ le_rfl).length := List.length_pos_of_ne_nil hne
    omega
  by_contra hlt
  have hkle : k ≤ 2 * (alpha n - 2) := by omega
  have hanti : minKCovering n (2 * (alpha n - 2)) ≤ minKCovering n k :=
    minKCovering_anti_k n hk_pos hkle
  have hlb := thirtySeven_mul_minKCovering_ge (k := 2 * (alpha n - 2)) (by omega) n
  have hcov := minKCovering_le_linearQueryScheme_size scheme
  have hbound : n * lambda (2 * (alpha n - 2)) n ≤ 37 * (C * n * alpha n) := by
    calc n * lambda (2 * (alpha n - 2)) n
        ≤ 37 * minKCovering n (2 * (alpha n - 2)) := hlb
      _ ≤ 37 * minKCovering n k := Nat.mul_le_mul_left 37 hanti
      _ ≤ 37 * scheme.prog.size := Nat.mul_le_mul_left 37 hcov
      _ ≤ 37 * (C * n * alpha n) := Nat.mul_le_mul_left 37 hsize
  have hstrict : 37 * (C * n * alpha n) < n * lambda (2 * (alpha n - 2)) n := by
    have heq : 37 * (C * n * alpha n) = n * (37 * C * alpha n) := by ring
    rw [heq]
    exact Nat.mul_lt_mul_of_pos_left hlam_gt hn1
  omega

/-- Specialization of `linearQueryScheme_steps_ge_alpha` to linear preprocessing
`prog.size ≤ C * n`. -/
theorem linearQueryScheme_linear_steps_ge_alpha (C : ℕ) :
    ∃ N₀ : ℕ, ∀ n k : ℕ, N₀ ≤ n → (scheme : LinearQueryScheme n k) →
      scheme.prog.size ≤ C * n → 2 * alpha n - 3 ≤ k := by
  obtain ⟨N₀, hN₀⟩ := linearQueryScheme_steps_ge_alpha C
  refine ⟨max N₀ 2, fun n k hn scheme hsize ↦ ?_⟩
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  have ha1 : 1 ≤ alpha n := by
    by_contra h0
    have : n ≤ ackA 0 0 := (alpha_le_iff n 0).mp (by omega)
    simp only [ackA_zero, mul_zero] at this
    omega
  apply hN₀ n k (le_trans (le_max_left _ _) hn) scheme
  exact hsize.trans (Nat.le_mul_of_pos_right (C * n) ha1)

end Papers.arxiv_2406_06321
