module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Calvillo, Luc Devroye, Gábor
   Lugosi, "Subtractive random forests with two choices", arXiv:2405.10455,
   https://arxiv.org/abs/2405.10455. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_10455.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions

/-!
# Greedy preference values, k-choice chains, and measurability

Sequential greedy colouring and preference values (`C_n`, `V_n`), `k`-choice subtractive
forest chains (`kReachSet`, `kSChain`, `kLeafSet`, `kLeftmostLeaf`, `kRightmostLeaf`,
`kNumLeaves`), two-choice embeddings into the `k`-choice model, and prefix measurability
lemmas.

## Main declarations

* `colourAndPref`, `colour`, `prefVal`: greedy sequential colouring `C_n` and preference `V_n`.
* `kReachSet`, `kSChain`, `kLeafSet`, `kLeftmostLeaf`, `kRightmostLeaf`, `kNumLeaves`:
  `k`-choice generalizations.
* `measurable_of_prefix_k`, `measurable_zChain_mem`, `measurable_reachSet_mem`,
  `measurable_leftmostLeaf`, `measurable_rightmostLeaf`, `measurable_numLeaves`,
  `measurable_kLeftmostLeaf`, `measurable_kRightmostLeaf`, `measurable_kNumLeaves`:
  measurability of chain and leaf observables.

## Source correspondence

* Section 1.1 (`Surf2arXiv.tex:288-320`): sequential colouring `C_n`, `V_n`, and `min`-leaf
  characterization.
* Section 5 (`Surf2arXiv.tex:1024-1052`): `k`-choice graph `T_n` and `S_n`.
-/

public section

open MeasureTheory

namespace Papers.arxiv_2405_10455

/-! ### Greedy sequential colouring and preference value (`C_n`, `V_n`) -/

/-- Pair `(C_n, V_n)` defined sequentially by choosing the smaller preference value at each step.
When `v₁ = v₂`, the second choice is selected, matching `Surf2arXiv.tex:290-296`. -/
noncomputable def colourAndPref (z w : ℕ → ℕ) (u : ℤ → ℝ) (n : ℤ) : ℤ × ℝ :=
  if h : n ≤ 0 then (n, u n)
  else
    have hlt1 : (n - (stepPos z n : ℤ)).toNat < n.toNat := by
      have := stepPos_pos z n
      omega
    have hlt2 : (n - (stepPos w n : ℤ)).toNat < n.toNat := by
      have := stepPos_pos w n
      omega
    let p1 := colourAndPref z w u (n - (stepPos z n : ℤ))
    let p2 := colourAndPref z w u (n - (stepPos w n : ℤ))
    if p1.2 < p2.2 then p1 else p2
termination_by n.toNat

/-- Topic colour `C_n` recommended at vertex `n`. -/
noncomputable def colour (z w : ℕ → ℕ) (u : ℤ → ℝ) (n : ℤ) : ℤ :=
  (colourAndPref z w u n).1

/-- Preference value `V_n` of the topic recommended at vertex `n`. -/
noncomputable def prefVal (z w : ℕ → ℕ) (u : ℤ → ℝ) (n : ℤ) : ℝ :=
  (colourAndPref z w u n).2

lemma colourAndPref_le_zero (z w : ℕ → ℕ) (u : ℤ → ℝ) {n : ℤ} (hn : n ≤ 0) :
    colourAndPref z w u n = (n, u n) := by
  rw [colourAndPref]
  simp [hn]

lemma colourAndPref_pos (z w : ℕ → ℕ) (u : ℤ → ℝ) {n : ℤ} (hn : 1 ≤ n) :
    colourAndPref z w u n =
      let p1 := colourAndPref z w u (n - (max 1 (z n.toNat) : ℤ))
      let p2 := colourAndPref z w u (n - (max 1 (w n.toNat) : ℤ))
      if p1.2 < p2.2 then p1 else p2 := by
  rw [colourAndPref]
  have h : ¬n ≤ 0 := by omega
  simp [h, stepPos_def]

private lemma step_toNat_lt (s : ℕ → ℕ) {n : ℤ} (hn : ¬n ≤ 0) :
    (n - (max 1 (s n.toNat) : ℤ)).toNat < n.toNat := by
  have := le_max_left 1 (s n.toNat)
  omega

lemma prefVal_eq_u_colour (z w : ℕ → ℕ) (u : ℤ → ℝ) (n : ℤ) :
    prefVal z w u n = u (colour z w u n) := by
  induction hn : n.toNat using Nat.strong_induction_on generalizing n with
  | ind k ih =>
    by_cases hle : n ≤ 0
    · simp [colour, prefVal, colourAndPref_le_zero z w u hle]
    · simp only [colour, prefVal]
      rw [colourAndPref_pos z w u (by omega)]
      dsimp only
      split_ifs
      · exact ih _ (hn ▸ step_toNat_lt z hle) _ rfl
      · exact ih _ (hn ▸ step_toNat_lt w hle) _ rfl

lemma colour_mem_leafSet (z w : ℕ → ℕ) (u : ℤ → ℝ) (n : ℤ) :
    colour z w u n ∈ leafSet z w n := by
  induction hn : n.toNat using Nat.strong_induction_on generalizing n with
  | ind k ih =>
    by_cases hle : n ≤ 0
    · simp [colour, colourAndPref_le_zero z w u hle, hle]
    · simp only [colour]
      rw [colourAndPref_pos z w u (by omega)]
      dsimp only
      have hsub1 : leafSet z w (n - (max 1 (z n.toNat) : ℤ)) ⊆ leafSet z w n := by
        apply leafSet_subset_of_mem
        rw [reachSet_pos z w (by omega)]
        exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (self_mem_reachSet _ _ _))
      have hsub2 : leafSet z w (n - (max 1 (w n.toNat) : ℤ)) ⊆ leafSet z w n := by
        apply leafSet_subset_of_mem
        rw [reachSet_pos z w (by omega)]
        exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (self_mem_reachSet _ _ _))
      split_ifs
      · exact hsub1 (ih _ (hn ▸ step_toNat_lt z hle) _ rfl)
      · exact hsub2 (ih _ (hn ▸ step_toNat_lt w hle) _ rfl)

lemma prefVal_le_of_mem_leafSet {z w : ℕ → ℕ} {u : ℤ → ℝ} {n i : ℤ}
    (hi : i ∈ leafSet z w n) :
    prefVal z w u n ≤ u i := by
  induction hn : n.toNat using Nat.strong_induction_on generalizing n with
  | ind k ih =>
    by_cases hle : n ≤ 0
    · rw [mem_leafSet_iff, reachSet_le_zero z w hle, Finset.mem_singleton] at hi
      rw [hi.1]
      simp [prefVal, colourAndPref_le_zero z w u hle]
    · rw [mem_leafSet_iff, reachSet_pos z w (by omega), Finset.mem_insert] at hi
      rcases hi.1 with rfl | hi'
      · omega
      · simp only [prefVal]
        rw [colourAndPref_pos z w u (by omega)]
        dsimp only
        rw [Finset.mem_union] at hi'
        rcases hi' with hi1 | hi2
        · have hle1 := ih _ (hn ▸ step_toNat_lt z hle) (mem_leafSet_iff.2 ⟨hi1, hi.2⟩) rfl
          split_ifs with hlt
          · exact hle1
          · exact (le_of_not_gt hlt).trans hle1
        · have hle2 := ih _ (hn ▸ step_toNat_lt w hle) (mem_leafSet_iff.2 ⟨hi2, hi.2⟩) rfl
          split_ifs with hlt
          · exact hlt.le.trans hle2
          · exact hle2

lemma prefVal_eq_inf' (z w : ℕ → ℕ) (u : ℤ → ℝ) (n : ℤ) :
    prefVal z w u n = (leafSet z w n).inf' (leafSet_nonempty z w n) u := by
  refine le_antisymm ?_ ?_
  · exact Finset.le_inf' _ _ fun i hi => prefVal_le_of_mem_leafSet hi
  · rw [prefVal_eq_u_colour]
    exact Finset.inf'_le _ (colour_mem_leafSet z w u n)

lemma prefVal_eq_u_rightmostLeaf {z w : ℕ → ℕ} {u : ℤ → ℝ}
    (hu : StrictAntiOn u (Set.Iic 0)) (n : ℤ) :
    prefVal z w u n = u (rightmostLeaf z w n) := by
  refine le_antisymm (prefVal_le_of_mem_leafSet (rightmostLeaf_mem z w n)) ?_
  rw [prefVal_eq_u_colour]
  have hc := colour_mem_leafSet z w u n
  rcases eq_or_lt_of_le (le_rightmostLeaf_of_mem hc) with h_eq | h_lt
  · rw [h_eq]
  · exact (hu (mem_leafSet_iff.1 hc).2 (rightmostLeaf_le_zero z w n) h_lt).le

lemma prefVal_eq_u_leftmostLeaf {z w : ℕ → ℕ} {u : ℤ → ℝ}
    (hu : StrictMonoOn u (Set.Iic 0)) (n : ℤ) :
    prefVal z w u n = u (leftmostLeaf z w n) := by
  refine le_antisymm (prefVal_le_of_mem_leafSet (leftmostLeaf_mem z w n)) ?_
  rw [prefVal_eq_u_colour]
  have hc := colour_mem_leafSet z w u n
  rcases eq_or_lt_of_le (leftmostLeaf_le_of_mem hc) with h_eq | h_lt
  · rw [← h_eq]
  · exact (hu (leftmostLeaf_le_zero z w n) (mem_leafSet_iff.1 hc).2 h_lt).le

/-! ### Deterministic k-choice subtractive chains -/

/-- Vertices reached from `n` in the `c`-choice subtractive graph (`T_n` in Section 5). -/
def kReachSet {c : ℕ} (z : Fin c → ℕ → ℕ) (n : ℤ) : Finset ℤ :=
  if h : n ≤ 0 then {n}
  else
    insert n (Finset.univ.biUnion fun i : Fin c =>
      have hlt : (n - (stepPos (z i) n : ℤ)).toNat < n.toNat := by
        have := stepPos_pos (z i) n
        omega
      kReachSet z (n - (stepPos (z i) n : ℤ)))
termination_by n.toNat

lemma kReachSet_def {c : ℕ} (z : Fin c → ℕ → ℕ) (n : ℤ) :
    kReachSet z n =
      if n ≤ 0 then {n}
      else
        insert n (Finset.univ.biUnion fun i : Fin c =>
          kReachSet z (n - (max 1 (z i n.toNat) : ℤ))) := by
  rw [kReachSet]
  split_ifs with h
  · rfl
  · simp [stepPos_def]

@[simp]
lemma kReachSet_le_zero {c : ℕ} (z : Fin c → ℕ → ℕ) {n : ℤ} (hn : n ≤ 0) :
    kReachSet z n = {n} := by
  rw [kReachSet_def]
  simp [hn]

lemma kReachSet_pos {c : ℕ} (z : Fin c → ℕ → ℕ) {n : ℤ} (hn : 1 ≤ n) :
    kReachSet z n =
      insert n (Finset.univ.biUnion fun i : Fin c =>
        kReachSet z (n - (max 1 (z i n.toNat) : ℤ))) := by
  rw [kReachSet_def]
  have h : ¬n ≤ 0 := by omega
  simp [h]

@[simp]
lemma self_mem_kReachSet {c : ℕ} (z : Fin c → ℕ → ℕ) (n : ℤ) : n ∈ kReachSet z n := by
  by_cases hn : n ≤ 0
  · simp [hn]
  · rw [kReachSet_pos z (by omega)]
    exact Finset.mem_insert_self _ _

lemma kReachSet_subset_of_mem {c : ℕ} {z : Fin c → ℕ → ℕ} {n m : ℤ}
    (hm : m ∈ kReachSet z n) :
    kReachSet z m ⊆ kReachSet z n := by
  induction hn : n.toNat using Nat.strong_induction_on generalizing n with
  | ind k ih =>
    by_cases hle : n ≤ 0
    · rw [kReachSet_le_zero z hle, Finset.mem_singleton] at hm
      subst hm
      exact Finset.Subset.refl _
    · rw [kReachSet_pos z (by omega), Finset.mem_insert] at hm
      rcases hm with rfl | hm'
      · exact Finset.Subset.refl _
      · rw [Finset.mem_biUnion] at hm'
        rcases hm' with ⟨i, -, hmi⟩
        have hlt : (n - (max 1 (z i n.toNat) : ℤ)).toNat < k := by
          have := le_max_left 1 (z i n.toNat)
          omega
        rw [kReachSet_pos z (n := n) (by omega)]
        refine (ih _ hlt hmi rfl).trans ?_
        refine (Finset.subset_biUnion_of_mem
          (fun j : Fin c => kReachSet z (n - (max 1 (z j n.toNat) : ℤ)))
          (Finset.mem_univ i)).trans ?_
        exact Finset.subset_insert _ _

lemma reachSet_subset_kReachSet {c : ℕ} (z : Fin c → ℕ → ℕ) (i₀ i₁ : Fin c) (n : ℤ) :
    reachSet (z i₀) (z i₁) n ⊆ kReachSet z n := by
  induction hn : n.toNat using Nat.strong_induction_on generalizing n with
  | ind k ih =>
    by_cases hle : n ≤ 0
    · simp [hle]
    · rw [reachSet_pos _ _ (by omega), kReachSet_pos z (by omega)]
      refine Finset.insert_subset_insert _ (Finset.union_subset ?_ ?_)
      · have hlt : (n - (max 1 (z i₀ n.toNat) : ℤ)).toNat < k := by
          have := le_max_left 1 (z i₀ n.toNat)
          omega
        exact (ih _ hlt _ rfl).trans (Finset.subset_biUnion_of_mem
          (fun j : Fin c => kReachSet z (n - (max 1 (z j n.toNat) : ℤ)))
          (Finset.mem_univ i₀))
      · have hlt : (n - (max 1 (z i₁ n.toNat) : ℤ)).toNat < k := by
          have := le_max_left 1 (z i₁ n.toNat)
          omega
        exact (ih _ hlt _ rfl).trans (Finset.subset_biUnion_of_mem
          (fun j : Fin c => kReachSet z (n - (max 1 (z j n.toNat) : ℤ)))
          (Finset.mem_univ i₁))

/-- Shortest-edge chain `S_n` in the `c`-choice model (`c ≥ 1`). -/
def kSChain {c : ℕ} [NeZero c] (z : Fin c → ℕ → ℕ) (n : ℤ) : Finset ℤ :=
  zChain (fun k => Finset.univ.inf' Finset.univ_nonempty (fun i => z i k)) n

lemma kSChain_def {c : ℕ} [NeZero c] (z : Fin c → ℕ → ℕ) (n : ℤ) :
    kSChain z n = zChain (fun k => Finset.univ.inf' Finset.univ_nonempty (fun i => z i k)) n := by
  unfold kSChain
  rfl

lemma kSChain_subset_kReachSet {c : ℕ} [NeZero c] (z : Fin c → ℕ → ℕ) (n : ℤ) :
    kSChain z n ⊆ kReachSet z n := by
  induction hn : n.toNat using Nat.strong_induction_on generalizing n with
  | ind k ih =>
    by_cases hle : n ≤ 0
    · simp [kSChain_def, hle]
    · rw [kSChain_def, zChain_pos _ (by omega), kReachSet_pos z (by omega)]
      set mmin := Finset.univ.inf' Finset.univ_nonempty (fun i : Fin c => z i n.toNat)
      obtain ⟨i₀, -, hi₀⟩ :=
        Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i : Fin c => z i n.toNat)
      have hlt : (n - (max 1 mmin : ℤ)).toNat < k := by
        have := le_max_left 1 mmin
        omega
      have hsub := ih _ hlt _ rfl
      have hm_eq : mmin = z i₀ n.toNat := hi₀
      rw [kSChain_def, hm_eq] at hsub
      rw [hm_eq]
      exact Finset.insert_subset_insert _
        (hsub.trans (Finset.subset_biUnion_of_mem
          (fun j : Fin c => kReachSet z (n - (max 1 (z j n.toNat) : ℤ)))
          (Finset.mem_univ i₀)))

/-- Leaf set `Lset_n` in the `c`-choice model. -/
def kLeafSet {c : ℕ} (z : Fin c → ℕ → ℕ) (n : ℤ) : Finset ℤ :=
  (kReachSet z n).filter (· ≤ 0)

@[simp]
lemma mem_kLeafSet_iff {c : ℕ} {z : Fin c → ℕ → ℕ} {n i : ℤ} :
    i ∈ kLeafSet z n ↔ i ∈ kReachSet z n ∧ i ≤ 0 := by
  simp [kLeafSet]

lemma kLeafSet_nonempty {c : ℕ} [NeZero c] (z : Fin c → ℕ → ℕ) (n : ℤ) :
    (kLeafSet z n).Nonempty := by
  let i₀ : Fin c := 0
  obtain ⟨x, hx⟩ := leafSet_nonempty (z i₀) (z i₀) n
  rw [mem_leafSet_iff] at hx
  exact ⟨x, mem_kLeafSet_iff.2 ⟨reachSet_subset_kReachSet z i₀ i₀ n hx.1, hx.2⟩⟩

lemma kLeafSet_subset_of_mem {c : ℕ} {z : Fin c → ℕ → ℕ} {n m : ℤ} (hm : m ∈ kReachSet z n) :
    kLeafSet z m ⊆ kLeafSet z n :=
  Finset.filter_subset_filter _ (kReachSet_subset_of_mem hm)

lemma leafSet_subset_kLeafSet {c : ℕ} (z : Fin c → ℕ → ℕ) (i₀ i₁ : Fin c) (n : ℤ) :
    leafSet (z i₀) (z i₁) n ⊆ kLeafSet z n := by
  rw [leafSet_def, kLeafSet]
  exact Finset.filter_subset_filter _ (reachSet_subset_kReachSet z i₀ i₁ n)

/-- Leftmost leaf `L_n` in the `c`-choice model. -/
def kLeftmostLeaf {c : ℕ} [NeZero c] (z : Fin c → ℕ → ℕ) (n : ℤ) : ℤ :=
  (kLeafSet z n).min' (kLeafSet_nonempty z n)

/-- Rightmost leaf `R_n` in the `c`-choice model. -/
def kRightmostLeaf {c : ℕ} [NeZero c] (z : Fin c → ℕ → ℕ) (n : ℤ) : ℤ :=
  (kLeafSet z n).max' (kLeafSet_nonempty z n)

/-- Number of distinct leaves `Λ_n` in the `c`-choice model. -/
def kNumLeaves {c : ℕ} (z : Fin c → ℕ → ℕ) (n : ℤ) : ℕ :=
  (kLeafSet z n).card

lemma kNumLeaves_def {c : ℕ} (z : Fin c → ℕ → ℕ) (n : ℤ) :
    kNumLeaves z n = (kLeafSet z n).card := by
  unfold kNumLeaves
  rfl

lemma kLeftmostLeaf_mem {c : ℕ} [NeZero c] (z : Fin c → ℕ → ℕ) (n : ℤ) :
    kLeftmostLeaf z n ∈ kLeafSet z n :=
  Finset.min'_mem _ _

lemma kRightmostLeaf_mem {c : ℕ} [NeZero c] (z : Fin c → ℕ → ℕ) (n : ℤ) :
    kRightmostLeaf z n ∈ kLeafSet z n :=
  Finset.max'_mem _ _

lemma kLeftmostLeaf_le_zero {c : ℕ} [NeZero c] (z : Fin c → ℕ → ℕ) (n : ℤ) :
    kLeftmostLeaf z n ≤ 0 :=
  (mem_kLeafSet_iff.1 (kLeftmostLeaf_mem z n)).2

lemma kRightmostLeaf_le_zero {c : ℕ} [NeZero c] (z : Fin c → ℕ → ℕ) (n : ℤ) :
    kRightmostLeaf z n ≤ 0 :=
  (mem_kLeafSet_iff.1 (kRightmostLeaf_mem z n)).2

lemma kLeftmostLeaf_le_kRightmostLeaf {c : ℕ} [NeZero c] (z : Fin c → ℕ → ℕ) (n : ℤ) :
    kLeftmostLeaf z n ≤ kRightmostLeaf z n :=
  Finset.min'_le _ _ (kRightmostLeaf_mem z n)

lemma kLeftmostLeaf_le_of_mem {c : ℕ} [NeZero c] {z : Fin c → ℕ → ℕ} {n i : ℤ}
    (hi : i ∈ kLeafSet z n) :
    kLeftmostLeaf z n ≤ i :=
  Finset.min'_le _ i hi

lemma le_kRightmostLeaf_of_mem {c : ℕ} [NeZero c] {z : Fin c → ℕ → ℕ} {n i : ℤ}
    (hi : i ∈ kLeafSet z n) :
    i ≤ kRightmostLeaf z n :=
  Finset.le_max' _ i hi

lemma kLeftmostLeaf_le_leftmostLeaf {c : ℕ} [NeZero c] (z : Fin c → ℕ → ℕ)
    (i₀ i₁ : Fin c) (n : ℤ) :
    kLeftmostLeaf z n ≤ leftmostLeaf (z i₀) (z i₁) n :=
  kLeftmostLeaf_le_of_mem (leafSet_subset_kLeafSet z i₀ i₁ n (leftmostLeaf_mem (z i₀) (z i₁) n))

lemma rightmostLeaf_le_kRightmostLeaf {c : ℕ} [NeZero c] (z : Fin c → ℕ → ℕ)
    (i₀ i₁ : Fin c) (n : ℤ) :
    rightmostLeaf (z i₀) (z i₁) n ≤ kRightmostLeaf z n :=
  le_kRightmostLeaf_of_mem
    (leafSet_subset_kLeafSet z i₀ i₁ n (rightmostLeaf_mem (z i₀) (z i₁) n))

lemma numLeaves_le_kNumLeaves {c : ℕ} (z : Fin c → ℕ → ℕ) (i₀ i₁ : Fin c) (n : ℤ) :
    numLeaves (z i₀) (z i₁) n ≤ kNumLeaves z n := by
  rw [numLeaves_def, kNumLeaves]
  exact Finset.card_le_card (leafSet_subset_kLeafSet z i₀ i₁ n)

lemma kRightmostLeaf_mono_of_mem {c : ℕ} [NeZero c] {z : Fin c → ℕ → ℕ} {n m : ℤ}
    (hm : m ∈ kReachSet z n) :
    kRightmostLeaf z m ≤ kRightmostLeaf z n :=
  le_kRightmostLeaf_of_mem (kLeafSet_subset_of_mem hm (Finset.max'_mem _ _))

lemma kNumLeaves_mono_of_mem {c : ℕ} {z : Fin c → ℕ → ℕ} {n m : ℤ}
    (hm : m ∈ kReachSet z n) :
    kNumLeaves z m ≤ kNumLeaves z n :=
  Finset.card_le_card (kLeafSet_subset_of_mem hm)

lemma kNumLeaves_le_natAbs_kLeftmostLeaf_add_one {c : ℕ} [NeZero c]
    (z : Fin c → ℕ → ℕ) (n : ℤ) :
    kNumLeaves z n ≤ (kLeftmostLeaf z n).natAbs + 1 := by
  have hsub : kLeafSet z n ⊆ Finset.Icc (kLeftmostLeaf z n) 0 := fun i hi =>
    Finset.mem_Icc.2 ⟨kLeftmostLeaf_le_of_mem hi, (mem_kLeafSet_iff.1 hi).2⟩
  have hcard := Finset.card_le_card hsub
  rw [Int.card_Icc] at hcard
  have hL := kLeftmostLeaf_le_zero z n
  unfold kNumLeaves
  omega

lemma kNumLeaves_le_of_min_ge {c : ℕ} [NeZero c] {z : Fin c → ℕ → ℕ} {n : ℕ} (hn : 1 ≤ n)
    (hge : n ≤ Finset.univ.inf' Finset.univ_nonempty (fun i => z i n)) :
    kNumLeaves z n ≤ c := by
  have hsub : kLeafSet z n ⊆
      Finset.univ.image (fun i : Fin c => (n : ℤ) - (max 1 (z i (n : ℤ).toNat) : ℤ)) := by
    intro x hx
    rw [mem_kLeafSet_iff, kReachSet_pos z (by omega), Finset.mem_insert] at hx
    rcases hx.1 with rfl | hx'
    · omega
    · rw [Finset.mem_biUnion] at hx'
      rcases hx' with ⟨i, -, hxi⟩
      have hzin : n ≤ z i n := (Finset.inf'_le (fun j => z j n) (Finset.mem_univ i)).trans' hge
      have hle0 : (n : ℤ) - (max 1 (z i (n : ℤ).toNat) : ℤ) ≤ 0 := by
        have : (n : ℤ).toNat = n := Int.toNat_natCast n
        rw [this]
        omega
      rw [kReachSet_le_zero z hle0, Finset.mem_singleton] at hxi
      exact Finset.mem_image.2 ⟨i, Finset.mem_univ i, hxi.symm⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))

lemma kRightmostLeaf_le_of_min_ge {c : ℕ} [NeZero c] {z : Fin c → ℕ → ℕ} {n : ℕ} (hn : 1 ≤ n)
    (hge : 2 * n ≤ Finset.univ.inf' Finset.univ_nonempty (fun i => z i n)) :
    kRightmostLeaf z n ≤ -(n : ℤ) := by
  have hmem := Finset.max'_mem (kLeafSet z n) (kLeafSet_nonempty z n)
  rw [mem_kLeafSet_iff, kReachSet_pos z (by omega), Finset.mem_insert] at hmem
  rcases hmem.1 with h0 | hx'
  · exfalso
    have := hmem.2
    omega
  · rw [Finset.mem_biUnion] at hx'
    rcases hx' with ⟨i, -, hxi⟩
    have hzin : 2 * n ≤ z i n := (Finset.inf'_le (fun j => z j n) (Finset.mem_univ i)).trans' hge
    have hle0 : (n : ℤ) - (max 1 (z i (n : ℤ).toNat) : ℤ) ≤ -(n : ℤ) := by
      have : (n : ℤ).toNat = n := Int.toNat_natCast n
      rw [this]
      omega
    rw [kReachSet_le_zero z (by omega), Finset.mem_singleton] at hxi
    unfold kRightmostLeaf
    omega

lemma kLeftmostLeaf_gt_of_forall_sub_gt {c : ℕ} [NeZero c] {z : Fin c → ℕ → ℕ} {x n : ℕ}
    (hx : 1 ≤ x)
    (h : ∀ i : Fin c, ∀ m : ℕ, 1 ≤ m → m ≤ n →
      -(x : ℤ) < (m : ℤ) - (max 1 (z i m) : ℤ)) :
    -(x : ℤ) < kLeftmostLeaf z n := by
  have hmem : ∀ m0 : ℤ, m0 ≤ n → -(x : ℤ) < m0 →
      ∀ y ∈ kReachSet z m0, -(x : ℤ) < y := by
    intro m0 hm0_le hm0_gt
    induction hd : m0.toNat using Nat.strong_induction_on generalizing m0 with
    | ind d ih =>
      intro y hy
      by_cases hle : m0 ≤ 0
      · rw [kReachSet_le_zero z hle, Finset.mem_singleton] at hy
        omega
      · rw [kReachSet_pos z (by omega), Finset.mem_insert] at hy
        rcases hy with rfl | hy'
        · exact hm0_gt
        · rw [Finset.mem_biUnion] at hy'
          rcases hy' with ⟨i, -, hyi⟩
          have hm0_cast : (m0.toNat : ℤ) = m0 := Int.toNat_of_nonneg (by omega)
          have hbound := h i m0.toNat (by omega) (by omega)
          have hlt : (m0 - (max 1 (z i m0.toNat) : ℤ)).toNat < d := by
            have := le_max_left 1 (z i m0.toNat)
            omega
          have hgt : -(x : ℤ) < m0 - (max 1 (z i m0.toNat) : ℤ) := by
            rw [← hm0_cast]
            exact hbound
          exact ih _ hlt (m0 - (max 1 (z i m0.toNat) : ℤ))
            (by have := le_max_left 1 (z i m0.toNat); omega) hgt rfl y hyi
  exact hmem n le_rfl (by omega) _ (mem_kLeafSet_iff.1 (Finset.min'_mem _ _)).1

lemma kReachSet_congr {c : ℕ} {z₁ z₂ : Fin c → ℕ → ℕ} {n : ℤ}
    (h : ∀ i : Fin c, ∀ k : ℕ, 1 ≤ k → k ≤ n.toNat → z₁ i k = z₂ i k) :
    kReachSet z₁ n = kReachSet z₂ n := by
  induction hn : n.toNat using Nat.strong_induction_on generalizing n with
  | ind d ih =>
    by_cases hle : n ≤ 0
    · simp [hle]
    · rw [kReachSet_pos z₁ (by omega), kReachSet_pos z₂ (by omega)]
      congr 1
      refine Finset.biUnion_congr rfl fun i _ => ?_
      have hzi := h i n.toNat (by omega) (by omega)
      rw [hzi]
      have hlt : (n - (max 1 (z₂ i n.toNat) : ℤ)).toNat < d := by
        have := le_max_left 1 (z₂ i n.toNat)
        omega
      exact ih _ hlt (fun j k hk1 hk2 => h j k hk1 (by omega)) rfl

/-! ### Prefix-dependence measurability tools -/

/-- Any function of `c` natural-valued sequences that depends only on coordinates `≤ N`
into a countable space is measurable. -/
lemma measurable_of_prefix_k {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [Countable α] {c N : ℕ} {f : (Fin c → ℕ → ℕ) → α}
    (hf : ∀ x y : Fin c → ℕ → ℕ, (∀ i k, k ≤ N → x i k = y i k) → f x = f y)
    {Z : Fin c → ℕ → Ω → ℕ} (hZ : ∀ i k, Measurable (Z i k)) :
    Measurable fun ω => f (fun i k => Z i k ω) := by
  refine measurable_to_countable' fun a => ?_
  let ext (v : Fin c → Fin (N + 1) → ℕ) (i : Fin c) (k : ℕ) : ℕ :=
    if hk : k ≤ N then v i ⟨k, Nat.lt_succ_of_le hk⟩ else 0
  let P : Set (Fin c → Fin (N + 1) → ℕ) := {v | f (ext v) = a}
  have hpre : (fun ω => f (fun i k => Z i k ω)) ⁻¹' {a} =
      ⋃ v : P, ⋂ (i : Fin c) (k : Fin (N + 1)), {ω | Z i k ω = v.1 i k} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_iInter,
      Set.mem_ofPred_eq, P]
    constructor
    · intro hω
      let v₀ : Fin c → Fin (N + 1) → ℕ := fun i k => Z i k ω
      have hv₀ : f (ext v₀) = a := by
        have heq := hf (ext v₀) (fun i k => Z i k ω) (fun i k hk => by simp [ext, hk, v₀])
        rwa [heq]
      exact ⟨⟨v₀, hv₀⟩, fun i k => rfl⟩
    · rintro ⟨⟨v, hv⟩, hω⟩
      have heq := hf (ext v) (fun i k => Z i k ω) fun i k hk => by
        simp only [ext, hk, ↓reduceDIte]
        exact (hω i ⟨k, Nat.lt_succ_of_le hk⟩).symm
      rwa [← heq]
  rw [hpre]
  refine MeasurableSet.iUnion fun v => MeasurableSet.iInter fun i =>
    MeasurableSet.iInter fun k => ?_
  exact (hZ i k) (measurableSet_singleton _)

lemma measurable_zChain_mem {Ω : Type*} [MeasurableSpace Ω] {Z : ℕ → Ω → ℕ}
    (hZ : ∀ k, Measurable (Z k)) (m n : ℤ) :
    Measurable fun ω => decide (m ∈ zChain (fun k => Z k ω) n) := by
  refine measurable_of_prefix_k (c := 1) (N := n.toNat) (Z := fun _ => Z)
    (f := fun x => decide (m ∈ zChain (x 0) n)) ?_ (fun _ => hZ)
  intro x y hxy
  rw [zChain_congr fun k _ hk2 => hxy 0 k hk2]

private def pairSeq {Ω : Type*} (Z W : ℕ → Ω → ℕ) (i : Fin 2) : ℕ → Ω → ℕ :=
  if i = 0 then Z else W

private lemma measurable_pairSeq {Ω : Type*} [MeasurableSpace Ω] {Z W : ℕ → Ω → ℕ}
    (hZ : ∀ k, Measurable (Z k)) (hW : ∀ k, Measurable (W k)) :
    ∀ i k, Measurable (pairSeq Z W i k) := by
  intro i k
  by_cases hi : i = 0
  · simp [pairSeq, hi, hZ k]
  · simp [pairSeq, hi, hW k]

lemma measurable_reachSet_mem {Ω : Type*} [MeasurableSpace Ω] {Z W : ℕ → Ω → ℕ}
    (hZ : ∀ k, Measurable (Z k)) (hW : ∀ k, Measurable (W k)) (m n : ℤ) :
    Measurable fun ω => decide (m ∈ reachSet (fun k => Z k ω) (fun k => W k ω) n) := by
  have heq : (fun ω => decide (m ∈ reachSet (fun k => Z k ω) (fun k => W k ω) n)) =
      fun ω => decide (m ∈ reachSet (fun k => pairSeq Z W 0 k ω)
        (fun k => pairSeq Z W 1 k ω) n) := by
    ext ω
    simp [pairSeq]
  rw [heq]
  refine measurable_of_prefix_k (c := 2) (N := n.toNat) (Z := pairSeq Z W)
    (f := fun x => decide (m ∈ reachSet (x 0) (x 1) n)) ?_ (measurable_pairSeq hZ hW)
  intro x y hxy
  rw [reachSet_congr fun k _ hk2 => ⟨hxy 0 k hk2, hxy 1 k hk2⟩]

lemma measurable_leftmostLeaf {Ω : Type*} [MeasurableSpace Ω] {Z W : ℕ → Ω → ℕ}
    (hZ : ∀ k, Measurable (Z k)) (hW : ∀ k, Measurable (W k)) (n : ℤ) :
    Measurable fun ω => leftmostLeaf (fun k => Z k ω) (fun k => W k ω) n := by
  have heq : (fun ω => leftmostLeaf (fun k => Z k ω) (fun k => W k ω) n) =
      fun ω => leftmostLeaf (fun k => pairSeq Z W 0 k ω)
        (fun k => pairSeq Z W 1 k ω) n := by
    ext ω
    simp [pairSeq]
  rw [heq]
  refine measurable_of_prefix_k (c := 2) (N := n.toNat) (Z := pairSeq Z W)
    (f := fun x => leftmostLeaf (x 0) (x 1) n) ?_ (measurable_pairSeq hZ hW)
  intro x y hxy
  simp only [leftmostLeaf_def, leafSet_def,
    reachSet_congr fun k _ hk2 => ⟨hxy 0 k hk2, hxy 1 k hk2⟩]

lemma measurable_rightmostLeaf {Ω : Type*} [MeasurableSpace Ω] {Z W : ℕ → Ω → ℕ}
    (hZ : ∀ k, Measurable (Z k)) (hW : ∀ k, Measurable (W k)) (n : ℤ) :
    Measurable fun ω => rightmostLeaf (fun k => Z k ω) (fun k => W k ω) n := by
  have heq : (fun ω => rightmostLeaf (fun k => Z k ω) (fun k => W k ω) n) =
      fun ω => rightmostLeaf (fun k => pairSeq Z W 0 k ω)
        (fun k => pairSeq Z W 1 k ω) n := by
    ext ω
    simp [pairSeq]
  rw [heq]
  refine measurable_of_prefix_k (c := 2) (N := n.toNat) (Z := pairSeq Z W)
    (f := fun x => rightmostLeaf (x 0) (x 1) n) ?_ (measurable_pairSeq hZ hW)
  intro x y hxy
  simp only [rightmostLeaf_def, leafSet_def,
    reachSet_congr fun k _ hk2 => ⟨hxy 0 k hk2, hxy 1 k hk2⟩]

lemma measurable_numLeaves {Ω : Type*} [MeasurableSpace Ω] {Z W : ℕ → Ω → ℕ}
    (hZ : ∀ k, Measurable (Z k)) (hW : ∀ k, Measurable (W k)) (n : ℤ) :
    Measurable fun ω => numLeaves (fun k => Z k ω) (fun k => W k ω) n := by
  have heq : (fun ω => numLeaves (fun k => Z k ω) (fun k => W k ω) n) =
      fun ω => numLeaves (fun k => pairSeq Z W 0 k ω)
        (fun k => pairSeq Z W 1 k ω) n := by
    ext ω
    simp [pairSeq]
  rw [heq]
  refine measurable_of_prefix_k (c := 2) (N := n.toNat) (Z := pairSeq Z W)
    (f := fun x => numLeaves (x 0) (x 1) n) ?_ (measurable_pairSeq hZ hW)
  intro x y hxy
  simp only [numLeaves_def, leafSet_def,
    reachSet_congr fun k _ hk2 => ⟨hxy 0 k hk2, hxy 1 k hk2⟩]

lemma measurable_kLeftmostLeaf {Ω : Type*} [MeasurableSpace Ω] {c : ℕ} [NeZero c]
    {Z : Fin c → ℕ → Ω → ℕ} (hZ : ∀ i k, Measurable (Z i k)) (n : ℤ) :
    Measurable fun ω => kLeftmostLeaf (fun i k => Z i k ω) n := by
  refine measurable_of_prefix_k (c := c) (N := n.toNat) (Z := Z)
    (f := fun x => kLeftmostLeaf x n) ?_ hZ
  intro x y hxy
  simp only [kLeftmostLeaf, kLeafSet, kReachSet_congr fun i k _ hk2 => hxy i k hk2]

lemma measurable_kRightmostLeaf {Ω : Type*} [MeasurableSpace Ω] {c : ℕ} [NeZero c]
    {Z : Fin c → ℕ → Ω → ℕ} (hZ : ∀ i k, Measurable (Z i k)) (n : ℤ) :
    Measurable fun ω => kRightmostLeaf (fun i k => Z i k ω) n := by
  refine measurable_of_prefix_k (c := c) (N := n.toNat) (Z := Z)
    (f := fun x => kRightmostLeaf x n) ?_ hZ
  intro x y hxy
  simp only [kRightmostLeaf, kLeafSet, kReachSet_congr fun i k _ hk2 => hxy i k hk2]

lemma measurable_kNumLeaves {Ω : Type*} [MeasurableSpace Ω] {c : ℕ}
    {Z : Fin c → ℕ → Ω → ℕ} (hZ : ∀ i k, Measurable (Z i k)) (n : ℤ) :
    Measurable fun ω => kNumLeaves (fun i k => Z i k ω) n := by
  refine measurable_of_prefix_k (c := c) (N := n.toNat) (Z := Z)
    (f := fun x => kNumLeaves x n) ?_ hZ
  intro x y hxy
  simp only [kNumLeaves, kLeafSet, kReachSet_congr fun i k _ hk2 => hxy i k hk2]

end Papers.arxiv_2405_10455
