module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Angus L. Gaudry and Vicky Mak-Hau, "A Rapid Algorithm for Beam Illumination Patterns and Hopping
Time Plan", arXiv:2408.09068 (2024-08-16), https://arxiv.org/abs/2408.09068. Original paper
copyright (c) 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2408_09068.DP2
public import Papers.arxiv_2408_09068.FormulationBridges
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Data.Fintype.EquivFin

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# DP2 Layer Splitting and Feasibility Upper Bounds

Color-based interference splitting and cardinality-bounded slicing of DP2 binary layers under
standard Lean axioms for the satellite beam-hopping optimization problems of Gaudry and Mak-Hau
(`arXiv:2408.09068v1`, `ijcai22.tex`), building on
`Papers.arxiv_2408_09068.DP2` and `Papers.arxiv_2408_09068.FormulationBridges` to establish
full feasibility and upper-bound guarantees for the fixed-length and flexible-length super-frame
formulations.

## Main declarations

- **Color- and cardinality-splitting decompositions**: `Papers.arxiv_2408_09068.colorSplit`,
  `Papers.arxiv_2408_09068.mem_colorSplit_iff`, `Papers.arxiv_2408_09068.colorSplit_subset`,
  `Papers.arxiv_2408_09068.colorSplit_isIndepSet`,
  `Papers.arxiv_2408_09068.colorSplit_disjoint`, `Papers.arxiv_2408_09068.biUnion_colorSplit`,
  `Papers.arxiv_2408_09068.cardSplit`, `Papers.arxiv_2408_09068.cardSplit_subset`,
  `Papers.arxiv_2408_09068.cardSplit_disjoint`, `Papers.arxiv_2408_09068.cardSplit_card_le`,
  `Papers.arxiv_2408_09068.biUnion_cardSplit`,
  `Papers.arxiv_2408_09068.div_add_sub_one_eq_natCeil`,
  `Papers.arxiv_2408_09068.colorSplit_dp2LayerSet_eq_filter`,
  `Papers.arxiv_2408_09068.card_dp2SplitPatterns_eq`.
- **Full-feasibility upper bounds**: `Papers.arxiv_2408_09068.dp2_isForm3Feasible_of_coloring`,
  `Papers.arxiv_2408_09068.dp2_isForm3Feasible_of_colorable`,
  `Papers.arxiv_2408_09068.dp2_isForm3Feasible_of_three_colorable`,
  `Papers.arxiv_2408_09068.dp2_isForm3Feasible_pow_two_of_colorable`,
  `Papers.arxiv_2408_09068.dp2_isForm2CardFeasible_of_coloring`,
  `Papers.arxiv_2408_09068.dp2_isForm2CardFeasible_of_colorable`,
  `Papers.arxiv_2408_09068.dp2_isForm2CardFeasible_of_three_colorable`.

## Source correspondence

Anchored to `ijcai22.tex` (Section 4, lines 533–544):

- Interference decomposition into independent BIPs (line 535): `colorSplit`,
  `colorSplit_isIndepSet`, `colorSplit_disjoint`, `biUnion_colorSplit`,
  `colorSplit_dp2LayerSet_eq_filter`.
- Cardinality slicing into at most `⌈|S| / Nmax⌉` BIPs (lines 537–543): `cardSplit`,
  `cardSplit_subset`, `cardSplit_disjoint`, `cardSplit_card_le`, `biUnion_cardSplit`,
  `div_add_sub_one_eq_natCeil`, `card_dp2SplitPatterns_eq`.
- Feasibility upper bounds for Formulations 2 and 3 with power-of-two dwell weights
  (lines 533–543): `dp2_isForm3Feasible_of_coloring`, `dp2_isForm3Feasible_of_colorable`,
  `dp2_isForm3Feasible_of_three_colorable`, `dp2_isForm3Feasible_pow_two_of_colorable`,
  `dp2_isForm2CardFeasible_of_coloring`, `dp2_isForm2CardFeasible_of_colorable`,
  `dp2_isForm2CardFeasible_of_three_colorable`.
-/

public section

namespace Papers.arxiv_2408_09068

/-! ### 1. Color-splitting and cardinality-splitting decompositions -/

section SplittingDecompositions

/-- Partition slice of a beam subset `S` assigned color `i` under a proper graph coloring
`C : G.Coloring (Fin c)`. -/
def colorSplit {B : Type*} {G : SimpleGraph B} {c : ℕ} (C : G.Coloring (Fin c))
    (S : Finset B) (i : Fin c) : Finset B :=
  S.filter (fun b ↦ C b = i)

/-- Definitional equality for `colorSplit`. -/
lemma colorSplit_def {B : Type*} {G : SimpleGraph B} {c : ℕ} (C : G.Coloring (Fin c))
    (S : Finset B) (i : Fin c) :
    colorSplit C S i = S.filter (fun b ↦ C b = i) := by rfl

/-- Membership characterization for `colorSplit`. -/
@[simp, grind =] lemma mem_colorSplit_iff {B : Type*} {G : SimpleGraph B} {c : ℕ}
    (C : G.Coloring (Fin c)) (S : Finset B) (i : Fin c) (b : B) :
    b ∈ colorSplit C S i ↔ b ∈ S ∧ C b = i := by
  rw [colorSplit_def, Finset.mem_filter]

/-- Every color slice `colorSplit C S i` is a subset of `S`. -/
theorem colorSplit_subset {B : Type*} {G : SimpleGraph B} {c : ℕ} (C : G.Coloring (Fin c))
    (S : Finset B) (i : Fin c) :
    colorSplit C S i ⊆ S := by
  rw [colorSplit_def]; exact Finset.filter_subset _ S

/-- Every color slice `colorSplit C S i` is an independent set in `G`. -/
theorem colorSplit_isIndepSet {B : Type*} {G : SimpleGraph B} {c : ℕ} (C : G.Coloring (Fin c))
    (S : Finset B) (i : Fin c) :
    G.IsIndepSet (colorSplit C S i : Set B) := fun _ hb₁ _ hb₂ _ hadj ↦
  C.valid hadj
    (((mem_colorSplit_iff C S i _).mp hb₁).2.trans ((mem_colorSplit_iff C S i _).mp hb₂).2.symm)

/-- Distinct colors produce disjoint `colorSplit` slices. -/
theorem colorSplit_disjoint {B : Type*} {G : SimpleGraph B} {c : ℕ} (C : G.Coloring (Fin c))
    (S : Finset B) {i j : Fin c} (hij : i ≠ j) :
    Disjoint (colorSplit C S i) (colorSplit C S j) := by
  rw [Finset.disjoint_left]; intro b hbi hbj
  exact hij (((mem_colorSplit_iff C S i b).mp hbi).2.symm.trans
    ((mem_colorSplit_iff C S j b).mp hbj).2)

/-- The union of `colorSplit C S i` over all colors `i : Fin c` recovers `S`. -/
theorem biUnion_colorSplit {B : Type*} [DecidableEq B] {G : SimpleGraph B} {c : ℕ}
    (C : G.Coloring (Fin c)) (S : Finset B) :
    Finset.univ.biUnion (colorSplit C S) = S := by
  ext b; rw [Finset.mem_biUnion]
  refine ⟨fun ⟨i, _, hb⟩ ↦ colorSplit_subset C S i hb, fun hb ↦ ?_⟩
  exact ⟨C b, Finset.mem_univ _, (mem_colorSplit_iff C S (C b) b).mpr ⟨hb, rfl⟩⟩

/-- Cardinality-bounded slice of `S` indexed by `i : Fin ((S.card + Nmax - 1) / Nmax)`, obtained
by partitioning the enumeration `S.equivFin` into contiguous blocks of size at most `Nmax`. -/
noncomputable def cardSplit {B : Type*} (S : Finset B) (Nmax : ℕ)
    (i : Fin ((S.card + Nmax - 1) / Nmax)) : Finset B :=
  ((Finset.univ : Finset (Fin S.card)).filter (fun k ↦ k.1 / Nmax = i.1)).map
    ⟨fun k ↦ (S.equivFin.symm k).1, fun _ _ h ↦ S.equivFin.symm.injective (Subtype.ext h)⟩

/-- Definitional equality for `cardSplit`. -/
lemma cardSplit_def {B : Type*} (S : Finset B) (Nmax : ℕ)
    (i : Fin ((S.card + Nmax - 1) / Nmax)) :
    cardSplit S Nmax i =
      ((Finset.univ : Finset (Fin S.card)).filter (fun k ↦ k.1 / Nmax = i.1)).map
        ⟨fun k ↦ (S.equivFin.symm k).1, fun _ _ h ↦ S.equivFin.symm.injective (Subtype.ext h)⟩ :=
  by rfl

/-- Every cardinality-split slice `cardSplit S Nmax i` is a subset of `S`. -/
theorem cardSplit_subset {B : Type*} (S : Finset B) {Nmax : ℕ}
    (i : Fin ((S.card + Nmax - 1) / Nmax)) :
    cardSplit S Nmax i ⊆ S := by
  intro b hb; rw [cardSplit_def, Finset.mem_map] at hb
  rcases hb with ⟨k, _, rfl⟩; exact (S.equivFin.symm k).2

/-- Distinct indices yield disjoint `cardSplit` slices. -/
theorem cardSplit_disjoint {B : Type*} (S : Finset B) {Nmax : ℕ}
    {i j : Fin ((S.card + Nmax - 1) / Nmax)} (hij : i ≠ j) :
    Disjoint (cardSplit S Nmax i) (cardSplit S Nmax j) := by
  rw [Finset.disjoint_left]; intro b hbi hbj
  rw [cardSplit_def, Finset.mem_map] at hbi hbj
  rcases hbi with ⟨k₁, hk₁, hb₁⟩; rcases hbj with ⟨k₂, hk₂, hb₂⟩
  have hk_eq : k₁ = k₂ := S.equivFin.symm.injective (Subtype.ext (hb₁.trans hb₂.symm))
  rw [Finset.mem_filter] at hk₁ hk₂
  exact hij (Fin.ext (by rw [← hk₁.2, hk_eq, hk₂.2]))

/-- Each `cardSplit` slice has cardinality at most `Nmax` whenever `0 < Nmax`. -/
theorem cardSplit_card_le {B : Type*} (S : Finset B) {Nmax : ℕ} (hNmax : 0 < Nmax)
    (i : Fin ((S.card + Nmax - 1) / Nmax)) :
    (cardSplit S Nmax i).card ≤ Nmax := by
  rw [cardSplit_def, Finset.card_map]
  have hsub :
      ((Finset.univ : Finset (Fin S.card)).filter (fun k ↦ k.1 / Nmax = i.1)).map
        ⟨Fin.val, Fin.val_injective⟩ ⊆ Finset.Ico (i.1 * Nmax) ((i.1 + 1) * Nmax) := by
    intro n hn; rw [Finset.mem_map] at hn; rcases hn with ⟨k, hk, rfl⟩
    rw [Finset.mem_filter] at hk; have hdiv : k.1 / Nmax = i.1 := hk.2
    rw [Finset.mem_Ico]
    have hlo : i.1 * Nmax ≤ k.1 := by rw [← hdiv]; exact Nat.div_mul_le_self k.1 Nmax
    have hhi : k.1 < (i.1 + 1) * Nmax := by
      have hrem : k.1 % Nmax < Nmax := Nat.mod_lt k.1 hNmax
      have hdm : Nmax * (k.1 / Nmax) + k.1 % Nmax = k.1 := Nat.div_add_mod k.1 Nmax
      rw [hdiv] at hdm; linarith [Nat.add_mul i.1 1 Nmax, Nat.mul_comm i.1 Nmax]
    exact ⟨hlo, hhi⟩
  calc
    ((Finset.univ : Finset (Fin S.card)).filter (fun k ↦ k.1 / Nmax = i.1)).card
      = (((Finset.univ : Finset (Fin S.card)).filter (fun k ↦ k.1 / Nmax = i.1)).map
          ⟨Fin.val, Fin.val_injective⟩).card := (Finset.card_map _).symm
    _ ≤ (Finset.Ico (i.1 * Nmax) ((i.1 + 1) * Nmax)).card := Finset.card_le_card hsub
    _ = (i.1 + 1) * Nmax - i.1 * Nmax := Nat.card_Ico _ _
    _ = Nmax := by rw [Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel_left]

private lemma cardSplit_exists_mem {B : Type*} (S : Finset B) {Nmax : ℕ} (hNmax : 0 < Nmax)
    {b : B} (hb : b ∈ S) :
    ∃ r : Fin ((S.card + Nmax - 1) / Nmax), b ∈ cardSplit S Nmax r := by
  let k : Fin S.card := S.equivFin ⟨b, hb⟩
  have hcard_pos : 0 < S.card := Finset.card_pos.mpr ⟨b, hb⟩
  have hk_lt : k.1 / Nmax < (S.card + Nmax - 1) / Nmax := by
    have h1 : S.card + Nmax - 1 = (S.card - 1) + Nmax := by omega
    rw [h1, Nat.add_div_right _ hNmax]; exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))
  refine ⟨⟨k.1 / Nmax, hk_lt⟩, ?_⟩
  rw [cardSplit_def, Finset.mem_map]
  refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, ?_⟩
  change (S.equivFin.symm (S.equivFin ⟨b, hb⟩)).1 = b; simp

/-- The union of `cardSplit S Nmax i` over all chunk indices recovers `S` when `0 < Nmax`. -/
theorem biUnion_cardSplit {B : Type*} [DecidableEq B] (S : Finset B) {Nmax : ℕ}
    (hNmax : 0 < Nmax) :
    Finset.univ.biUnion (cardSplit S Nmax) = S := by
  ext b; rw [Finset.mem_biUnion]
  refine ⟨fun ⟨i, _, hb⟩ ↦ cardSplit_subset S i hb, fun hb ↦ ?_⟩
  obtain ⟨r, hr⟩ := cardSplit_exists_mem S hNmax hb
  exact ⟨r, Finset.mem_univ r, hr⟩

/-- Ceiling division identity equating `(s + Nmax - 1) / Nmax` with `Nat.ceil ((s : ℝ) / Nmax)`
for every positive divisor `0 < Nmax`. -/
theorem div_add_sub_one_eq_natCeil (s : ℕ) {Nmax : ℕ} (hNmax : 0 < Nmax) :
    (s + Nmax - 1) / Nmax = Nat.ceil ((s : ℝ) / (Nmax : ℝ)) := by
  refine eq_of_forall_ge_iff fun k ↦ ?_
  have h1 : (s + Nmax - 1) / Nmax ≤ k ↔ s ≤ k * Nmax := by
    rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hNmax, Nat.succ_mul]; omega
  have h2 : Nat.ceil ((s : ℝ) / (Nmax : ℝ)) ≤ k ↔ s ≤ k * Nmax := by
    rw [Nat.ceil_le, div_le_iff₀ (Nat.cast_pos.mpr hNmax), ← Nat.cast_mul, Nat.cast_le]
  exact h1.trans h2.symm

/-- Rewrites the color slice `colorSplit C (dp2LayerSet D j.1) i` of an active DP2 layer as the
explicit bit-test filter `{b : B | (D b).testBit j.1 = true ∧ C b = i}`. -/
theorem colorSplit_dp2LayerSet_eq_filter {B : Type*} [Fintype B] {G : SimpleGraph B}
    {c : ℕ} (D : B → ℕ) (C : G.Coloring (Fin c)) (j : {j // j ∈ dp2ActiveBits D})
    (i : Fin c) :
    colorSplit C (dp2LayerSet D j.1) i =
      Finset.univ.filter (fun b : B ↦ (D b).testBit j.1 = true ∧ C b = i) := by
  have hj_lt : j.1 < dp2NumBits D := ((mem_dp2ActiveBits_iff D j.1).mp j.2).1
  ext b
  rw [mem_colorSplit_iff, mem_dp2LayerSet_iff, dp2Pattern_eq_testBit D hj_lt b, Finset.mem_filter]
  constructor
  · rintro ⟨hpat, hc⟩
    refine ⟨Finset.mem_univ b, ?_, hc⟩
    by_contra hfalse; rw [Bool.not_eq_true] at hfalse; rw [hfalse] at hpat; simp at hpat
  · rintro ⟨_, htest, hc⟩; exact ⟨by simp [htest], hc⟩

/-- Exact cardinality formula for the color-and-cardinality split pattern index space when
`dp2ActiveBits D = Finset.range k`. -/
theorem card_dp2SplitPatterns_eq {B : Type*} [Fintype B]
    {G : SimpleGraph B} {c Nmax k : ℕ} (D : B → ℕ) (C : G.Coloring (Fin c))
    (hact : dp2ActiveBits D = Finset.range k) :
    Fintype.card (Σ (j : {j // j ∈ dp2ActiveBits D}) (i : Fin c),
      Fin (((colorSplit C (dp2LayerSet D j.1) i).card + Nmax - 1) / Nmax)) =
      ∑ j : Fin k, ∑ i : Fin c,
        (((Finset.univ.filter (fun b : B ↦ (D b).testBit j.1 = true ∧ C b = i)).card +
          Nmax - 1) / Nmax) := by
  classical
  rw [Fintype.card_sigma]
  have hinner : ∀ j : {j // j ∈ dp2ActiveBits D},
      Fintype.card (Σ i : Fin c,
        Fin (((colorSplit C (dp2LayerSet D j.1) i).card + Nmax - 1) / Nmax)) =
      ∑ i : Fin c,
        (((Finset.univ.filter (fun b : B ↦ (D b).testBit j.1 = true ∧ C b = i)).card +
          Nmax - 1) / Nmax) := fun j ↦ by
    rw [Fintype.card_sigma]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fintype.card_fin, colorSplit_dp2LayerSet_eq_filter]
  simp_rw [hinner]
  rw [Finset.sum_coe_sort (dp2ActiveBits D) (fun j ↦ ∑ i : Fin c,
    (((Finset.univ.filter (fun b : B ↦ (D b).testBit j = true ∧ C b = i)).card +
      Nmax - 1) / Nmax)), hact, Finset.sum_range]

end SplittingDecompositions

/-! ### 2. Combined interference and cardinality feasibility theorems -/

section CombinedFeasibility

private lemma dp2Split_isIndepSet {B : Type*} [Fintype B] {G : SimpleGraph B} {c Nmax : ℕ}
    (D : B → ℕ) (C : G.Coloring (Fin c)) (j : {j // j ∈ dp2ActiveBits D}) (i : Fin c)
    (r : Fin (((colorSplit C (dp2LayerSet D j.1) i).card + Nmax - 1) / Nmax)) :
    G.IsIndepSet (cardSplit (colorSplit C (dp2LayerSet D j.1) i) Nmax r : Set B) := by
  have hsub :
      (cardSplit (colorSplit C (dp2LayerSet D j.1) i) Nmax r : Set B) ⊆
        (colorSplit C (dp2LayerSet D j.1) i : Set B) := by
    exact_mod_cast cardSplit_subset (colorSplit C (dp2LayerSet D j.1) i) r
  exact (colorSplit_isIndepSet C (dp2LayerSet D j.1) i).mono hsub

private lemma dp2Split_card_bound {B : Type*} [Fintype B] [DecidableEq B] {G : SimpleGraph B}
    {c Nmax : ℕ} (D : B → ℕ) (C : G.Coloring (Fin c)) (hNmax : 0 < Nmax)
    (j : {j // j ∈ dp2ActiveBits D}) (i : Fin c)
    (r : Fin (((colorSplit C (dp2LayerSet D j.1) i).card + Nmax - 1) / Nmax)) :
    ∑ b : B, (if b ∈ cardSplit (colorSplit C (dp2LayerSet D j.1) i) Nmax r then (1 : ℝ) else 0) ≤
      (Nmax : ℝ) := by
  let S := cardSplit (colorSplit C (dp2LayerSet D j.1) i) Nmax r
  change ∑ b : B, (if b ∈ S then (1 : ℝ) else 0) ≤ (Nmax : ℝ)
  rw [Finset.sum_boole]
  have hfilt : Finset.univ.filter (fun b ↦ b ∈ S) = S := by ext b; simp
  rw [hfilt]; exact_mod_cast cardSplit_card_le (colorSplit C (dp2LayerSet D j.1) i) hNmax r

private lemma dp2Split_sum_indicator {B : Type*} [Fintype B] [DecidableEq B] {G : SimpleGraph B}
    {c Nmax : ℕ} (D : B → ℕ) (C : G.Coloring (Fin c)) (hNmax : 0 < Nmax)
    (j : {j // j ∈ dp2ActiveBits D}) (b : B) :
    ∑ i : Fin c,
      ∑ r : Fin (((colorSplit C (dp2LayerSet D j.1) i).card + Nmax - 1) / Nmax),
        (if b ∈ cardSplit (colorSplit C (dp2LayerSet D j.1) i) Nmax r then (1 : ℝ) else 0) =
      (dp2Pattern D j.1 b : ℝ) := by
  rcases dp2Pattern_zero_or_one D j.1 b with h0 | h1
  · have hnot : b ∉ dp2LayerSet D j.1 := by rw [mem_dp2LayerSet_iff]; omega
    simp_rw [h0, Nat.cast_zero]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun r _ ↦
      ite_eq_right_iff.mpr fun hb ↦ absurd
        (colorSplit_subset C (dp2LayerSet D j.1) i (cardSplit_subset _ r hb)) hnot
  · have hbL : b ∈ dp2LayerSet D j.1 := (mem_dp2LayerSet_iff D j.1 b).mpr h1
    let i₀ : Fin c := C b
    let S := colorSplit C (dp2LayerSet D j.1) i₀
    have hbS : b ∈ S := (mem_colorSplit_iff C (dp2LayerSet D j.1) i₀ b).mpr ⟨hbL, rfl⟩
    obtain ⟨r₀, hbR⟩ := cardSplit_exists_mem S hNmax hbS
    rw [h1, Nat.cast_one, Finset.sum_eq_single i₀]
    · rw [Finset.sum_eq_single r₀]
      · exact ite_eq_left_iff.mpr fun hnot ↦ absurd hbR hnot
      · intro r _ hrne
        exact ite_eq_right_iff.mpr fun hm ↦
          absurd hm (Finset.disjoint_left.mp (cardSplit_disjoint S hrne.symm) hbR)
      · intro hrnot; exact absurd (Finset.mem_univ r₀) hrnot
    · intro i _ hine
      refine Finset.sum_eq_zero fun r _ ↦ ite_eq_right_iff.mpr fun hb_mem ↦ ?_
      have hbC := (mem_colorSplit_iff C (dp2LayerSet D j.1) i b).mp (cardSplit_subset _ r hb_mem)
      exact False.elim (hine hbC.2.symm)
    · intro hinot; exact absurd (Finset.mem_univ i₀) hinot

private lemma dp2Split_demand_sum {B : Type*} [Fintype B] [DecidableEq B] {G : SimpleGraph B}
    {c Nmax : ℕ} (D : B → ℕ) (C : G.Coloring (Fin c)) (hNmax : 0 < Nmax) (b : B) :
    ∑ p : Σ (j : {j // j ∈ dp2ActiveBits D}) (i : Fin c),
      Fin (((colorSplit C (dp2LayerSet D j.1) i).card + Nmax - 1) / Nmax),
      (if b ∈ cardSplit (colorSplit C (dp2LayerSet D p.1.1) p.2.1) Nmax p.2.2 then
        (dp2Weight p.1.1 : ℝ) else 0) = (D b : ℝ) := by
  have hmul : ∀ p : Σ (j : {j // j ∈ dp2ActiveBits D}) (i : Fin c),
      Fin (((colorSplit C (dp2LayerSet D j.1) i).card + Nmax - 1) / Nmax),
      (if b ∈ cardSplit (colorSplit C (dp2LayerSet D p.1.1) p.2.1) Nmax p.2.2 then
        (dp2Weight p.1.1 : ℝ) else 0) = (dp2Weight p.1.1 : ℝ) *
        (if b ∈ cardSplit (colorSplit C (dp2LayerSet D p.1.1) p.2.1) Nmax p.2.2 then
          (1 : ℝ) else 0) := fun p ↦ by split_ifs <;> simp
  simp_rw [hmul]; rw [Fintype.sum_sigma]
  have hlayer : ∀ j : {j // j ∈ dp2ActiveBits D}, (∑ q : Σ i : Fin c,
      Fin (((colorSplit C (dp2LayerSet D j.1) i).card + Nmax - 1) / Nmax),
      (dp2Weight j.1 : ℝ) * (if b ∈ cardSplit (colorSplit C (dp2LayerSet D j.1) q.1) Nmax q.2 then
        (1 : ℝ) else 0)) = (dp2Weight j.1 : ℝ) * (dp2Pattern D j.1 b : ℝ) := fun j ↦ by
    rw [Fintype.sum_sigma]; simp_rw [← Finset.mul_sum]; rw [dp2Split_sum_indicator D C hNmax j b]
  simp_rw [hlayer]; exact sum_dp2ActiveBits_mul_real D b

private lemma card_dp2SplitPatterns_le {B : Type*} [Fintype B] {G : SimpleGraph B} {c Nmax : ℕ}
    (D : B → ℕ) (C : G.Coloring (Fin c)) :
    Fintype.card (Σ (j : {j // j ∈ dp2ActiveBits D}) (i : Fin c),
      Fin (((colorSplit C (dp2LayerSet D j.1) i).card + Nmax - 1) / Nmax)) ≤
      dp2NumBits D * c * ((Fintype.card B + Nmax - 1) / Nmax) := by
  rw [Fintype.card_sigma]
  have hterm : ∀ j : {j // j ∈ dp2ActiveBits D}, Fintype.card (Σ i : Fin c,
      Fin (((colorSplit C (dp2LayerSet D j.1) i).card + Nmax - 1) / Nmax)) ≤
      c * ((Fintype.card B + Nmax - 1) / Nmax) := fun j ↦ by
    rw [Fintype.card_sigma]
    refine (Finset.sum_le_sum
      (g := fun _ ↦ (Fintype.card B + Nmax - 1) / Nmax) fun i _ ↦ ?_).trans_eq (by simp)
    rw [Fintype.card_fin]
    exact Nat.div_le_div_right
      (Nat.sub_le_sub_right (Nat.add_le_add_right (Finset.card_le_univ _) Nmax) 1)
  calc
    ∑ j : {j // j ∈ dp2ActiveBits D}, Fintype.card (Σ i : Fin c,
        Fin (((colorSplit C (dp2LayerSet D j.1) i).card + Nmax - 1) / Nmax))
      ≤ (dp2ActiveBits D).card * (c * ((Fintype.card B + Nmax - 1) / Nmax)) :=
        (Finset.sum_le_sum fun j _ ↦ hterm j).trans_eq (by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul])
    _ ≤ dp2NumBits D * (c * ((Fintype.card B + Nmax - 1) / Nmax)) :=
        Nat.mul_le_mul_right _ (card_dp2ActiveBits_le D)
    _ = dp2NumBits D * c * ((Fintype.card B + Nmax - 1) / Nmax) := (Nat.mul_assoc _ _ _).symm

private lemma dp2_isForm3Feasible_coloring_explicit {B : Type*} [Fintype B] [DecidableEq B]
    {G : SimpleGraph B} {c Nmax : ℕ} (D : B → ℕ) (C : G.Coloring (Fin c)) (hNmax : 0 < Nmax) :
    let P := Σ (j : {j // j ∈ dp2ActiveBits D}) (i : Fin c),
      Fin (((colorSplit C (dp2LayerSet D j.1) i).card + Nmax - 1) / Nmax)
    let S : P → Finset B :=
      fun ⟨j, i, r⟩ ↦ cardSplit (colorSplit C (dp2LayerSet D j.1) i) Nmax r
    IsForm3Feasible G (fun b ↦ (D b : ℝ)) (dp2MaxDemand D : ℝ) Nmax
      (fun _ ↦ 1) (fun p b ↦ if b ∈ S p then 1 else 0)
      (fun p ↦ (dp2Weight p.1.1 : ℝ))
      (fun p b ↦ if b ∈ S p then (dp2Weight p.1.1 : ℝ) else 0) ∧
    flexSFObj (fun _ : P ↦ (1 : ℝ)) = (Fintype.card P : ℝ) ∧
    Fintype.card P ≤ dp2NumBits D * c * ((Fintype.card B + Nmax - 1) / Nmax) := by
  let P := Σ (j : {j // j ∈ dp2ActiveBits D}) (i : Fin c),
    Fin (((colorSplit C (dp2LayerSet D j.1) i).card + Nmax - 1) / Nmax)
  let S : P → Finset B := fun ⟨j, i, r⟩ ↦ cardSplit (colorSplit C (dp2LayerSet D j.1) i) Nmax r
  let z : P → ℝ := fun _ ↦ 1
  let y : P → B → ℝ := fun p b ↦ if b ∈ S p then 1 else 0
  let T : P → ℝ := fun p ↦ (dp2Weight p.1.1 : ℝ)
  let x : P → B → ℝ := fun p b ↦ if b ∈ S p then (dp2Weight p.1.1 : ℝ) else 0
  refine ⟨?_, ?_, card_dp2SplitPatterns_le D C⟩
  · rw [isForm3Feasible_iff, isForm3UnboundedCardFeasible_iff, isForm3Core_iff]
    refine ⟨⟨fun _ ↦ Optimization.isBinary_one, fun p b ↦ Optimization.isBinary_ite _,
      fun _ ↦ Nat.cast_nonneg _, fun p b ↦ ?_, ?_⟩,
      fun p ↦ dp2Split_card_bound D C hNmax p.1 p.2.1 p.2.2⟩
    · dsimp [x]; split_ifs <;> [exact Nat.cast_nonneg _; exact le_rfl]
    · have hw0 : ∀ p : P, (0 : ℝ) ≤ dp2Weight p.1.1 := fun _ ↦ Nat.cast_nonneg _
      have hM0 : (0 : ℝ) ≤ dp2MaxDemand D := Nat.cast_nonneg _
      have hwM : ∀ p : P, (dp2Weight p.1.1 : ℝ) ≤ dp2MaxDemand D := fun p ↦ by
        exact_mod_cast dp2Weight_le_dp2MaxDemand D p.1.2
      refine ⟨fun p b ↦ ?_, fun p b ↦ ?_, fun b ↦ dp2Split_demand_sum D C hNmax b,
        fun p b ↦ ?_, fun p b ↦ ?_, fun p b b' hadj ↦ ?_⟩
      · dsimp [y, z]; split_ifs <;> norm_num
      · dsimp [x, y]; split_ifs with hb
        · rw [mul_one]
          have hj_lt : p.1.1 < dp2NumBits D := ((mem_dp2ActiveBits_iff D p.1.1).mp p.1.2).1
          have hb_pat : dp2Pattern D p.1.1 b = 1 := (mem_dp2LayerSet_iff D p.1.1 b).mp
            (colorSplit_subset C (dp2LayerSet D p.1.1) p.2.1 (cardSplit_subset _ p.2.2 hb))
          exact_mod_cast dp2Weight_le_of_dp2Pattern_eq_one D hj_lt hb_pat
        · rw [mul_zero]
      · dsimp [x, y, T]; split_ifs <;> linarith [hw0 p, hM0]
      · dsimp [x, y, T]; split_ifs <;> linarith [hwM p]
      · dsimp [y]; have hindep := dp2Split_isIndepSet D C p.1 p.2.1 p.2.2
        by_cases hb : b ∈ S p
        · have hb' : b' ∉ S p := fun hm ↦ hindep hb hm (G.ne_of_adj hadj) hadj
          rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hb hnot,
            ite_eq_right_iff.mpr fun hm ↦ absurd hm hb', add_zero]
        · rw [ite_eq_right_iff.mpr fun hm ↦ absurd hm hb, zero_add]; split_ifs <;> norm_num
  · rw [flexSFObj_def]; simp

/-- Given a `c`-coloring `C` of the interference graph `G` and simultaneous-beam limit
`0 < Nmax`, splitting each DP2 layer first by `colorSplit` and then by `cardSplit` produces a
fully feasible flexible-length super-frame MILP solution (`IsForm3Feasible`) indexed by
`Σ (j : {j // j ∈ dp2ActiveBits D}) (i : Fin c),`
`Fin (((colorSplit C (dp2LayerSet D j.1) i).card + Nmax - 1) / Nmax)` with objective
`Fintype.card P ≤ dp2NumBits D * c * ((Fintype.card B + Nmax - 1) / Nmax)`. -/
theorem dp2_isForm3Feasible_of_coloring {B : Type*} [Fintype B] {G : SimpleGraph B} {c Nmax : ℕ}
    (D : B → ℕ) (C : G.Coloring (Fin c)) (hNmax : 0 < Nmax) :
    let P := Σ (j : {j // j ∈ dp2ActiveBits D}) (i : Fin c),
      Fin (((colorSplit C (dp2LayerSet D j.1) i).card + Nmax - 1) / Nmax)
    ∃ (z : P → ℝ) (y : P → B → ℝ) (T : P → ℝ) (x : P → B → ℝ),
      IsForm3Feasible G (fun b ↦ (D b : ℝ)) (dp2MaxDemand D : ℝ) Nmax z y T x ∧
      flexSFObj z = (Fintype.card P : ℝ) ∧
      Fintype.card P ≤ dp2NumBits D * c * ((Fintype.card B + Nmax - 1) / Nmax) := by
  classical
  obtain ⟨hfeas, hobj, hcard⟩ := dp2_isForm3Feasible_coloring_explicit D C hNmax
  exact ⟨_, _, _, _, hfeas, hobj, hcard⟩

/-- Any `c`-colorable interference graph admits a flexible-length super-frame MILP feasible
solution (`IsForm3Feasible`) over an explicit `Fin m` index set obtained via DP2 decomposition,
color splitting, and cardinality splitting, with `m ≤ dp2NumBits D * c * ((Fintype.card B + Nmax -
1) / Nmax)` and all pattern dwell times equal to powers of two `2 ^ j` (`j < dp2NumBits D`). -/
theorem dp2_isForm3Feasible_pow_two_of_colorable {B : Type*} [Fintype B] {G : SimpleGraph B}
    {c Nmax : ℕ} (D : B → ℕ) (hG : G.Colorable c) (hNmax : 0 < Nmax) :
    ∃ (m : ℕ) (z : Fin m → ℝ) (y : Fin m → B → ℝ) (T : Fin m → ℝ) (x : Fin m → B → ℝ),
      IsForm3Feasible G (fun b ↦ (D b : ℝ)) (dp2MaxDemand D : ℝ) Nmax z y T x ∧
      flexSFObj z = (m : ℝ) ∧
      m ≤ dp2NumBits D * c * ((Fintype.card B + Nmax - 1) / Nmax) ∧
      (∀ p : Fin m, ∃ j < dp2NumBits D, T p = (2 ^ j : ℝ)) := by
  classical
  obtain ⟨C⟩ := hG
  let P := Σ (j : {j // j ∈ dp2ActiveBits D}) (i : Fin c),
    Fin (((colorSplit C (dp2LayerSet D j.1) i).card + Nmax - 1) / Nmax)
  obtain ⟨hfeas, hobj, hcard⟩ := dp2_isForm3Feasible_coloring_explicit D C hNmax
  let e : P ≃ Fin (Fintype.card P) := Fintype.equivFin P
  obtain ⟨hfeas', hobj'⟩ := isForm3Feasible_of_equiv hfeas e
  refine ⟨Fintype.card P, _, _, _, _, hfeas', hobj'.trans hobj, hcard, fun q ↦ ?_⟩
  refine ⟨(e.symm q).1.1, ((mem_dp2ActiveBits_iff D (e.symm q).1.1).mp (e.symm q).1.2).1, ?_⟩
  rw [dp2Weight_def]; push_cast; rfl

/-- Any `c`-colorable interference graph admits a flexible-length super-frame MILP feasible
solution (`IsForm3Feasible`) over an explicit `Fin m` pattern index set obtained via DP2
decomposition, color splitting, and cardinality splitting, with
`m ≤ dp2NumBits D * c * ((Fintype.card B + Nmax - 1) / Nmax)`. -/
theorem dp2_isForm3Feasible_of_colorable {B : Type*} [Fintype B] {G : SimpleGraph B}
    {c Nmax : ℕ} (D : B → ℕ) (hG : G.Colorable c) (hNmax : 0 < Nmax) :
    ∃ (m : ℕ) (z : Fin m → ℝ) (y : Fin m → B → ℝ) (T : Fin m → ℝ) (x : Fin m → B → ℝ),
      IsForm3Feasible G (fun b ↦ (D b : ℝ)) (dp2MaxDemand D : ℝ) Nmax z y T x ∧
      flexSFObj z = (m : ℝ) ∧ m ≤ dp2NumBits D * c * ((Fintype.card B + Nmax - 1) / Nmax) := by
  obtain ⟨m, z, y, T, x, hfeas, hobj, hcard, _⟩ :=
    dp2_isForm3Feasible_pow_two_of_colorable D hG hNmax
  exact ⟨m, z, y, T, x, hfeas, hobj, hcard⟩

/-- DP2 upper bound for 3-colorable interference graphs (`G.Colorable 3`): color and cardinality
splitting produces a flexible-length super-frame MILP feasible solution on `Fin m` with
`m ≤ dp2NumBits D * 3 * ((Fintype.card B + Nmax - 1) / Nmax)`. -/
theorem dp2_isForm3Feasible_of_three_colorable {B : Type*} [Fintype B] {G : SimpleGraph B}
    {Nmax : ℕ} (D : B → ℕ) (hG : G.Colorable 3) (hNmax : 0 < Nmax) :
    ∃ (m : ℕ) (z : Fin m → ℝ) (y : Fin m → B → ℝ) (T : Fin m → ℝ) (x : Fin m → B → ℝ),
      IsForm3Feasible G (fun b ↦ (D b : ℝ)) (dp2MaxDemand D : ℝ) Nmax z y T x ∧
      flexSFObj z = (m : ℝ) ∧ m ≤ dp2NumBits D * 3 * ((Fintype.card B + Nmax - 1) / Nmax) :=
  dp2_isForm3Feasible_of_colorable D hG hNmax

/-- Given a `c`-coloring `C` of the interference graph `G` and simultaneous-beam limit
`0 < Nmax`, splitting each DP2 layer by `colorSplit` and `cardSplit` produces a fully feasible
cardinality-constrained linearized fixed-length super-frame BILP solution (`IsForm2CardFeasible`)
over `sharpWeightSet (dp2MaxDemand D)`, indexed by
`Σ (j : {j // j ∈ dp2ActiveBits D}) (i : Fin c),`
`Fin (((colorSplit C (dp2LayerSet D j.1) i).card + Nmax - 1) / Nmax)`, with objective
`Fintype.card P ≤ dp2NumBits D * c * ((Fintype.card B + Nmax - 1) / Nmax)`. -/
theorem dp2_isForm2CardFeasible_of_coloring {B : Type*} [Fintype B] {G : SimpleGraph B}
    {c Nmax : ℕ} (D : B → ℕ) (C : G.Coloring (Fin c)) (hNmax : 0 < Nmax) :
    let P := Σ (j : {j // j ∈ dp2ActiveBits D}) (i : Fin c),
      Fin (((colorSplit C (dp2LayerSet D j.1) i).card + Nmax - 1) / Nmax)
    ∃ (z : P → ℕ → ℝ) (y : P → ℕ → B → ℝ),
      IsForm2CardFeasible G (sharpWeightSet (dp2MaxDemand D)) (fun b ↦ (D b : ℝ)) Nmax z y ∧
      fixedSFObj (sharpWeightSet (dp2MaxDemand D)) z = (Fintype.card P : ℝ) ∧
      Fintype.card P ≤ dp2NumBits D * c * ((Fintype.card B + Nmax - 1) / Nmax) := by
  classical
  let P := Σ (j : {j // j ∈ dp2ActiveBits D}) (i : Fin c),
    Fin (((colorSplit C (dp2LayerSet D j.1) i).card + Nmax - 1) / Nmax)
  let S : P → Finset B := fun ⟨j, i, r⟩ ↦ cardSplit (colorSplit C (dp2LayerSet D j.1) i) Nmax r
  let z : P → ℕ → ℝ := fun p h ↦ if h = dp2Weight p.1.1 then 1 else 0
  let y : P → ℕ → B → ℝ := fun p h b ↦ if h = dp2Weight p.1.1 ∧ b ∈ S p then 1 else 0
  have hy_sum : ∀ (p : P) (f : ℕ → ℝ) (b : B),
      ∑ h ∈ sharpWeightSet (dp2MaxDemand D), f h * y p h b =
        if b ∈ S p then f (dp2Weight p.1.1) else 0 := fun p f b ↦ by
    dsimp [y]; rw [Finset.sum_eq_single (dp2Weight p.1.1)]
    · by_cases hb : b ∈ S p <;> simp [hb]
    · intro h _ hne; simp [hne]
    · intro hnot; exact absurd (dp2Weight_mem_sharpWeightSet D p.1.2) hnot
  refine ⟨z, y, ?_, ?_, card_dp2SplitPatterns_le D C⟩
  · rw [isForm2CardFeasible_iff, isForm2Feasible_iff]
    refine ⟨⟨fun p h _ ↦ Optimization.isBinary_ite _, fun p h b _ ↦ Optimization.isBinary_ite _,
      ?_, fun b ↦ ?_⟩, fun p ↦ ?_⟩
    · rw [isForm1Core_iff]
      refine ⟨fun p h b _ ↦ ?_, fun p ↦ ?_, fun p h b b' _ hadj ↦ ?_⟩
      · dsimp [z, y]; split_ifs with h1 h2 h2
        · exact le_rfl
        · exact absurd h1.1 h2
        · exact zero_le_one
        · exact le_rfl
      · dsimp [z]; rw [Finset.sum_ite_eq']; split_ifs <;> norm_num
      · dsimp [y]; have hindep := dp2Split_isIndepSet D C p.1 p.2.1 p.2.2
        by_cases hb : h = dp2Weight p.1.1 ∧ b ∈ S p
        · have hb' : ¬ (h = dp2Weight p.1.1 ∧ b' ∈ S p) :=
            fun hm ↦ hindep hb.2 hm.2 (G.ne_of_adj hadj) hadj
          rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hb hnot,
            ite_eq_right_iff.mpr fun hm ↦ absurd hm hb', add_zero]
        · rw [ite_eq_right_iff.mpr fun hm ↦ absurd hm hb, zero_add]; split_ifs <;> norm_num
    · simp_rw [hy_sum _ (fun h ↦ (h : ℝ))]; exact dp2Split_demand_sum D C hNmax b
    · have h1 : ∀ b, ∑ h ∈ sharpWeightSet (dp2MaxDemand D), y p h b =
          if b ∈ S p then (1 : ℝ) else 0 := fun b ↦ by simpa using hy_sum p (fun _ ↦ 1) b
      simp_rw [h1]; exact dp2Split_card_bound D C hNmax p.1 p.2.1 p.2.2
  · rw [fixedSFObj_def]
    have hp : ∀ p : P, ∑ h ∈ sharpWeightSet (dp2MaxDemand D), z p h = 1 := fun p ↦ by
      dsimp [z]
      rw [Finset.sum_ite_eq',
        ite_eq_left_iff.mpr fun hnot ↦ absurd (dp2Weight_mem_sharpWeightSet D p.1.2) hnot]
    simp_rw [hp]; simp

/-- Any `c`-colorable interference graph admits a cardinality-constrained linearized fixed-length
super-frame BILP feasible solution (`IsForm2CardFeasible`) over `sharpWeightSet (dp2MaxDemand D)`
on an explicit `Fin m` index set with
`m ≤ dp2NumBits D * c * ((Fintype.card B + Nmax - 1) / Nmax)`. -/
theorem dp2_isForm2CardFeasible_of_colorable {B : Type*} [Fintype B] {G : SimpleGraph B}
    {c Nmax : ℕ} (D : B → ℕ) (hG : G.Colorable c) (hNmax : 0 < Nmax) :
    ∃ (m : ℕ) (z : Fin m → ℕ → ℝ) (y : Fin m → ℕ → B → ℝ),
      IsForm2CardFeasible G (sharpWeightSet (dp2MaxDemand D)) (fun b ↦ (D b : ℝ)) Nmax z y ∧
      fixedSFObj (sharpWeightSet (dp2MaxDemand D)) z = (m : ℝ) ∧
      m ≤ dp2NumBits D * c * ((Fintype.card B + Nmax - 1) / Nmax) := by
  obtain ⟨C⟩ := hG
  let P := Σ (j : {j // j ∈ dp2ActiveBits D}) (i : Fin c),
    Fin (((colorSplit C (dp2LayerSet D j.1) i).card + Nmax - 1) / Nmax)
  obtain ⟨z, y, hfeas, hobj, hcard⟩ := dp2_isForm2CardFeasible_of_coloring D C hNmax
  obtain ⟨hfeas', hobj'⟩ := isForm2CardFeasible_of_equiv hfeas (Fintype.equivFin P)
  refine ⟨Fintype.card P, _, _, hfeas', hobj'.trans hobj, hcard⟩

/-- DP2 upper bound for 3-colorable interference graphs (`G.Colorable 3`) in the
cardinality-constrained linearized fixed-length super-frame BILP (`IsForm2CardFeasible`): color
and cardinality splitting produces a feasible solution over `sharpWeightSet (dp2MaxDemand D)` on
`Fin m` with `m ≤ dp2NumBits D * 3 * ((Fintype.card B + Nmax - 1) / Nmax)`. -/
theorem dp2_isForm2CardFeasible_of_three_colorable {B : Type*} [Fintype B] {G : SimpleGraph B}
    {Nmax : ℕ} (D : B → ℕ) (hG : G.Colorable 3) (hNmax : 0 < Nmax) :
    ∃ (m : ℕ) (z : Fin m → ℕ → ℝ) (y : Fin m → ℕ → B → ℝ),
      IsForm2CardFeasible G (sharpWeightSet (dp2MaxDemand D)) (fun b ↦ (D b : ℝ)) Nmax z y ∧
      fixedSFObj (sharpWeightSet (dp2MaxDemand D)) z = (m : ℝ) ∧
      m ≤ dp2NumBits D * 3 * ((Fintype.card B + Nmax - 1) / Nmax) :=
  dp2_isForm2CardFeasible_of_colorable D hG hNmax

end CombinedFeasibility

end Papers.arxiv_2408_09068
