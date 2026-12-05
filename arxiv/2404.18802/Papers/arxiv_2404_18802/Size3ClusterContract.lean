module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Célia Biane, Greg Hampikian, Sergey
   Kirgizov, Khaydar Nurligareev, "Endhered patterns in matchings and RNA", arXiv:2404.18802,
   https://arxiv.org/abs/2404.18802, DOI: https://doi.org/10.1089/cmb.2024.0658. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_18802.Size3ClusterThickening
import Mathlib.Tactic.Linarith

/-!
# Cluster contraction for `pattern132`

This module defines the inverse contraction operation collapsing a set `S` of `pattern132`
occurrences in a size-`n` perfect matching `μ` into a matching `contractMatching132` on
`Fin (2 * m)` with marked arc set `contractMarked132`, and identifies the surviving vertex map
with `thickenFinEquiv`, toward Theorem 2.21 in Section 2.5 of
Biane, Hampikian, Kirgizov, and Nurligareev (`arXiv:2404.18802`).

## Main declarations

* `Papers.arxiv_2404_18802.keepSet132`,
  `Papers.arxiv_2404_18802.card_keepSet132`,
  `Papers.arxiv_2404_18802.endpoints_mem_keepSet132`:
  vertices remaining after deleting `{i + 1, i + 2, j + 1, j + 2}` for each `(i, j) ∈ S`.
* `Papers.arxiv_2404_18802.contractMatching132`,
  `Papers.arxiv_2404_18802.contractMarked132`:
  the contracted matching and its `S.card` marked starting points.
* `Papers.arxiv_2404_18802.orderIsoOfFin_keepSet132_eq_thicken`:
  identification of the order-isomorphism of `keepSet132 S` with the copy-0 positions under
  `thickenFinEquiv`.

## Source correspondence

* Section 2.5

## Formalization Notes

None.
-/

public section

open scoped Nat

namespace Papers.arxiv_2404_18802

section ClusterContraction132

/-- Complement of the 4-vertex inner sets of `S`, i.e., vertices preserved by cluster
contraction. -/
def keepSet132 {n : ℕ} (S : Finset (Fin (2 * n) × Fin (2 * n))) : Finset (Fin (2 * n)) :=
  Finset.univ \ S.biUnion occInner132

/-- Defining equation for `keepSet132`. -/
theorem keepSet132_def {n : ℕ} (S : Finset (Fin (2 * n) × Fin (2 * n))) :
    keepSet132 S = Finset.univ \ S.biUnion occInner132 := by rfl

/-- Membership characterization for `keepSet132 S`. -/
theorem mem_keepSet132_iff {n : ℕ} (S : Finset (Fin (2 * n) × Fin (2 * n)))
    (z : Fin (2 * n)) :
    z ∈ keepSet132 S ↔ z ∉ S.biUnion occInner132 := by
  simp [keepSet132]

/-- Cardinality of `keepSet132 S` when `S` has `r` `pattern132` occurrences (`3 * r ≤ n`). -/
theorem card_keepSet132 {n r : ℕ} {μ : TauCeti.PerfectMatching (Fin (2 * n))}
    {S : Finset (Fin (2 * n) × Fin (2 * n))} (hS_sub : S ⊆ occurrenceFinset μ pattern132)
    (hS_card : S.card = r) (h3rn : 3 * r ≤ n) :
    (keepSet132 S).card = 2 * (n - 2 * r) := by
  have hInn_disj : (S : Set (Fin (2 * n) × Fin (2 * n))).PairwiseDisjoint occInner132 :=
    fun a ha b hb hne ↦
      (occBlock132_pairwiseDisjoint μ hS_sub ha hb hne).mono
        occInner132_subset_block occInner132_subset_block
  have hsub : S.biUnion occInner132 ⊆ Finset.univ := Finset.subset_univ _
  rw [keepSet132, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_univ,
    Fintype.card_fin, Finset.card_biUnion hInn_disj]
  have hcard_inn : ∀ ij ∈ S, (occInner132 ij).card = 4 := fun ij hij ↦
    occInner132_card ((mem_occurrenceFinset μ pattern132 ij).mp (hS_sub hij))
  have hsum : ∑ ij ∈ S, (occInner132 ij).card = 4 * r := by
    rw [Finset.sum_congr rfl hcard_inn, Finset.sum_const, smul_eq_mul, hS_card, mul_comm]
  omega

private lemma mem_keepSet132_iff_matching {n : ℕ} (μ : TauCeti.PerfectMatching (Fin (2 * n)))
    {S : Finset (Fin (2 * n) × Fin (2 * n))} (hS_sub : S ⊆ occurrenceFinset μ pattern132)
    (z : Fin (2 * n)) : z ∈ keepSet132 S ↔ μ.val z ∈ keepSet132 S := by
  have hnot : ∀ w : Fin (2 * n), w ∈ S.biUnion occInner132 →
      μ.val w ∈ S.biUnion occInner132 := by
    intro w hw
    rw [Finset.mem_biUnion] at hw ⊢
    rcases hw with ⟨ij, hij, hw_in⟩
    refine ⟨ij, hij, ?_⟩
    have hocc := (mem_occurrenceFinset μ pattern132 ij).mp (hS_sub hij)
    rcases (hasOccurrence_pattern132_iff μ ij.1.1 ij.2.1).mp hocc with
      ⟨_, _, _, hi1, hi2, _, h1, h2⟩
    rw [mem_occInner132_iff hocc] at hw_in ⊢
    rcases hw_in with h | h | h | h
    · right; right; right
      have hf : (⟨ij.1.1 + 1, hi1⟩ : Fin (2 * n)) = w := Fin.ext h.symm
      rw [← hf]; exact h1
    · right; right; left
      have hf : (⟨ij.1.1 + 2, hi2⟩ : Fin (2 * n)) = w := Fin.ext h.symm
      rw [← hf]; exact h2
    · right; left
      have hf := μ.apply_eq_of_apply_eq (Fin.ext (h2.trans h.symm))
      exact congrArg Fin.val hf
    · left
      have hf := μ.apply_eq_of_apply_eq (Fin.ext (h1.trans h.symm))
      exact congrArg Fin.val hf
  simp only [keepSet132, Finset.mem_sdiff, Finset.mem_univ, true_and]
  constructor
  · intro hz hμz
    apply hz; have h := hnot (μ.val z) hμz; rwa [μ.apply_apply] at h
  · intro hμz hz; exact hμz (hnot z hz)

/-- The primary arc endpoints `(ij.1, ij.2)` of every `ij ∈ S` lie in `keepSet132 S`. -/
theorem endpoints_mem_keepSet132 {n : ℕ} (μ : TauCeti.PerfectMatching (Fin (2 * n)))
    {S : Finset (Fin (2 * n) × Fin (2 * n))} (hS_sub : S ⊆ occurrenceFinset μ pattern132)
    {ij : Fin (2 * n) × Fin (2 * n)} (hij : ij ∈ S) :
    ij.1 ∈ keepSet132 S ∧ ij.2 ∈ keepSet132 S := by
  have hocc := (mem_occurrenceFinset μ pattern132 ij).mp (hS_sub hij)
  have h1 := hocc.left_add_le
  have h2 := hocc.right_add_le
  constructor <;> simp only [keepSet132, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_biUnion,
    true_and, not_exists, not_and] <;> intro ab hab hmem
  · by_cases heq : ij = ab
    · subst heq; rw [mem_occInner132_iff hocc] at hmem; omega
    · exact Finset.disjoint_left.mp (occBlock132_pairwiseDisjoint μ hS_sub hij hab heq)
        (by rw [mem_occBlock132_iff hocc]; left; rfl) (occInner132_subset_block hmem)
  · by_cases heq : ij = ab
    · subst heq; rw [mem_occInner132_iff hocc] at hmem; omega
    · exact Finset.disjoint_left.mp (occBlock132_pairwiseDisjoint μ hS_sub hij hab heq)
        (by rw [mem_occBlock132_iff hocc]; right; right; right; left; rfl)
        (occInner132_subset_block hmem)

private def contractFun132 {n m : ℕ} (μ : TauCeti.PerfectMatching (Fin (2 * n)))
    {S : Finset (Fin (2 * n) × Fin (2 * n))} (hS_sub : S ⊆ occurrenceFinset μ pattern132)
    (hKeep : (keepSet132 S).card = 2 * m) (y : Fin (2 * m)) : Fin (2 * m) :=
  let e := (keepSet132 S).orderIsoOfFin hKeep
  e.symm ⟨μ.val (e y).1, (mem_keepSet132_iff_matching μ hS_sub _).mp (e y).2⟩

private lemma contractFun132_involutive {n m : ℕ} (μ : TauCeti.PerfectMatching (Fin (2 * n)))
    {S : Finset (Fin (2 * n) × Fin (2 * n))} (hS_sub : S ⊆ occurrenceFinset μ pattern132)
    (hKeep : (keepSet132 S).card = 2 * m) :
    Function.Involutive (contractFun132 μ hS_sub hKeep) := by
  intro y
  let e := (keepSet132 S).orderIsoOfFin hKeep
  dsimp only [contractFun132]
  have h1 : (e (e.symm ⟨μ.val (e y).1,
      (mem_keepSet132_iff_matching μ hS_sub _).mp (e y).2⟩)).1 = μ.val (e y).1 :=
    congrArg Subtype.val (e.apply_symm_apply _)
  have h2 : μ.val (e (contractFun132 μ hS_sub hKeep y)).1 = (e y).1 := by
    change μ.val (e (e.symm _)).1 = _; rw [h1, μ.apply_apply]
  exact (congrArg e.symm (Subtype.ext h2)).trans (e.symm_apply_apply y)

private lemma contractFun132_ne {n m : ℕ} (μ : TauCeti.PerfectMatching (Fin (2 * n)))
    {S : Finset (Fin (2 * n) × Fin (2 * n))} (hS_sub : S ⊆ occurrenceFinset μ pattern132)
    (hKeep : (keepSet132 S).card = 2 * m) (y : Fin (2 * m)) :
    contractFun132 μ hS_sub hKeep y ≠ y := fun h ↦ by
  let e := (keepSet132 S).orderIsoOfFin hKeep
  have h1 := congrArg (fun u ↦ (e u).1) h
  dsimp only [contractFun132] at h1
  rw [congrArg Subtype.val (e.apply_symm_apply _)] at h1
  exact μ.apply_ne _ h1

/-- Contracted perfect matching on `Fin (2 * m)` induced on `keepSet132 S`. -/
def contractMatching132 {n m : ℕ} (μ : TauCeti.PerfectMatching (Fin (2 * n)))
    {S : Finset (Fin (2 * n) × Fin (2 * n))} (hS_sub : S ⊆ occurrenceFinset μ pattern132)
    (hKeep : (keepSet132 S).card = 2 * m) : TauCeti.PerfectMatching (Fin (2 * m)) :=
  TauCeti.PerfectMatching.ofInvolutive
    (contractFun132_involutive μ hS_sub hKeep) (contractFun132_ne μ hS_sub hKeep)

/-- Intertwining equation between `contractMatching132` and `μ` via `orderIsoOfFin`. -/
theorem contractMatching132_val {n m : ℕ} (μ : TauCeti.PerfectMatching (Fin (2 * n)))
    {S : Finset (Fin (2 * n) × Fin (2 * n))} (hS_sub : S ⊆ occurrenceFinset μ pattern132)
    (hKeep : (keepSet132 S).card = 2 * m) (y : Fin (2 * m)) :
    ((keepSet132 S).orderIsoOfFin hKeep ((contractMatching132 μ hS_sub hKeep).val y)).1 =
      μ.val ((keepSet132 S).orderIsoOfFin hKeep y).1 := by
  dsimp only [contractMatching132]
  rw [TauCeti.PerfectMatching.ofInvolutive_apply]
  dsimp only [contractFun132]
  exact congrArg Subtype.val ((keepSet132 S).orderIsoOfFin hKeep |>.apply_symm_apply _)

/-- Marked starting points in the contracted matching corresponding to the occurrences in `S`. -/
def contractMarked132 {n m : ℕ} (μ : TauCeti.PerfectMatching (Fin (2 * n)))
    {S : Finset (Fin (2 * n) × Fin (2 * n))} (hS_sub : S ⊆ occurrenceFinset μ pattern132)
    (hKeep : (keepSet132 S).card = 2 * m) : Finset (Fin (2 * m)) :=
  S.attach.image fun ij ↦
    ((keepSet132 S).orderIsoOfFin hKeep).symm
      ⟨ij.1.1, (endpoints_mem_keepSet132 μ hS_sub ij.2).1⟩

/-- Every element of `contractMarked132` is a starting point of `contractMatching132`. -/
theorem contractMarked132_subset {n m : ℕ} (μ : TauCeti.PerfectMatching (Fin (2 * n)))
    {S : Finset (Fin (2 * n) × Fin (2 * n))} (hS_sub : S ⊆ occurrenceFinset μ pattern132)
    (hKeep : (keepSet132 S).card = 2 * m) :
    contractMarked132 μ hS_sub hKeep ⊆
      Finset.univ.filter (isStart (contractMatching132 μ hS_sub hKeep)) := by
  let eKeep := (keepSet132 S).orderIsoOfFin hKeep
  let ν := contractMatching132 μ hS_sub hKeep
  intro y hy
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  rw [contractMarked132, Finset.mem_image] at hy
  rcases hy with ⟨⟨ij, hij⟩, _, rfl⟩
  rw [isStart_iff]
  have hocc := (mem_occurrenceFinset μ pattern132 ij).mp (hS_sub hij)
  rcases (hasOccurrence_pattern132_iff μ ij.1.1 ij.2.1).mp hocc with
    ⟨hlt, _, hi0, _, _, h0, _, _⟩
  have hμ_ij : μ.val ij.1 = ij.2 := Fin.ext (by
    have hf : (⟨ij.1.1, hi0⟩ : Fin (2 * n)) = ij.1 := Fin.ext rfl
    rw [← hf]; exact h0)
  have h1 : (eKeep (eKeep.symm ⟨ij.1, (endpoints_mem_keepSet132 μ hS_sub hij).1⟩)).1 = ij.1 :=
    congrArg Subtype.val (eKeep.apply_symm_apply _)
  have h2 : (eKeep (ν.val (eKeep.symm ⟨ij.1,
      (endpoints_mem_keepSet132 μ hS_sub hij).1⟩))).1 = ij.2 := by
    rw [contractMatching132_val, h1, hμ_ij]
  have hltK : eKeep (eKeep.symm ⟨ij.1, (endpoints_mem_keepSet132 μ hS_sub hij).1⟩) <
      eKeep (ν.val (eKeep.symm ⟨ij.1, (endpoints_mem_keepSet132 μ hS_sub hij).1⟩)) := by
    rw [← Subtype.coe_lt_coe, h1, h2]
    exact Fin.lt_def.mpr (by omega)
  exact eKeep.strictMono.lt_iff_lt.mp hltK

/-- Cardinality of `contractMarked132` equals `S.card`. -/
theorem card_contractMarked132 {n m : ℕ} (μ : TauCeti.PerfectMatching (Fin (2 * n)))
    {S : Finset (Fin (2 * n) × Fin (2 * n))} (hS_sub : S ⊆ occurrenceFinset μ pattern132)
    (hKeep : (keepSet132 S).card = 2 * m) :
    (contractMarked132 μ hS_sub hKeep).card = S.card := by
  rw [contractMarked132, Finset.card_image_of_injective _ (fun a b hab ↦ by
    have h1 := congrArg (fun y ↦ ((keepSet132 S).orderIsoOfFin hKeep y).1) hab
    have ha := congrArg Subtype.val (((keepSet132 S).orderIsoOfFin hKeep).apply_symm_apply
      ⟨a.1.1, (endpoints_mem_keepSet132 μ hS_sub a.2).1⟩)
    have hb := congrArg Subtype.val (((keepSet132 S).orderIsoOfFin hKeep).apply_symm_apply
      ⟨b.1.1, (endpoints_mem_keepSet132 μ hS_sub b.2).1⟩)
    have h1' : a.1.1 = b.1.1 := ha.symm.trans (h1.trans hb)
    have ha_occ := (mem_occurrenceFinset μ pattern132 a.1).mp (hS_sub a.2)
    have hb_occ := (mem_occurrenceFinset μ pattern132 b.1).mp (hS_sub b.2)
    have h2 : a.1.2.1 = b.1.2.1 := ha_occ.unique_right (by omega)
      (congrArg Fin.val h1' ▸ hb_occ)
    exact Subtype.ext (Prod.ext h1' (Fin.ext h2)))]
  exact Finset.card_attach

/-- Membership characterization for `contractMarked132`. -/
theorem mem_contractMarked132_iff {n m : ℕ} (μ : TauCeti.PerfectMatching (Fin (2 * n)))
    {S : Finset (Fin (2 * n) × Fin (2 * n))} (hS_sub : S ⊆ occurrenceFinset μ pattern132)
    (hKeep : (keepSet132 S).card = 2 * m) (u : Fin (2 * m)) :
    u ∈ contractMarked132 μ hS_sub hKeep ↔
      ∃ ij ∈ S, ((keepSet132 S).orderIsoOfFin hKeep u).1 = ij.1 := by
  simp only [contractMarked132, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨ij, hij, hu⟩
    refine ⟨ij, hij, ?_⟩
    have h1 := congrArg (fun x ↦ ((keepSet132 S).orderIsoOfFin hKeep x).1) hu
    have h2 := congrArg Subtype.val (((keepSet132 S).orderIsoOfFin hKeep).apply_symm_apply
      ⟨ij.1, (endpoints_mem_keepSet132 μ hS_sub hij).1⟩)
    exact h1.symm.trans h2
  · rintro ⟨ij, hij, hu⟩
    refine ⟨ij, hij, ((keepSet132 S).orderIsoOfFin hKeep).injective (Subtype.ext ?_)⟩
    have h2 := congrArg Subtype.val (((keepSet132 S).orderIsoOfFin hKeep).apply_symm_apply
      ⟨ij.1, (endpoints_mem_keepSet132 μ hS_sub hij).1⟩)
    exact h2.trans hu.symm

private lemma val_mem_contractMarked132_iff {n m : ℕ} (μ : TauCeti.PerfectMatching (Fin (2 * n)))
    {S : Finset (Fin (2 * n) × Fin (2 * n))} (hS_sub : S ⊆ occurrenceFinset μ pattern132)
    (hKeep : (keepSet132 S).card = 2 * m) (u : Fin (2 * m)) :
    (contractMatching132 μ hS_sub hKeep).val u ∈ contractMarked132 μ hS_sub hKeep ↔
      ∃ ij ∈ S, ((keepSet132 S).orderIsoOfFin hKeep u).1 = ij.2 := by
  rw [mem_contractMarked132_iff μ hS_sub hKeep]
  constructor <;> rintro ⟨ij, hij, h⟩
  · refine ⟨ij, hij, ?_⟩
    have hocc := (mem_occurrenceFinset μ pattern132 ij).mp (hS_sub hij)
    rcases (hasOccurrence_pattern132_iff μ ij.1.1 ij.2.1).mp hocc with ⟨_, _, hi0, _, _, h0, _, _⟩
    have hμ_ij : μ.val ij.1 = ij.2 := Fin.ext (by
      have hf : (⟨ij.1.1, hi0⟩ : Fin (2 * n)) = ij.1 := Fin.ext rfl
      rw [← hf]; exact h0)
    rw [contractMatching132_val] at h
    have heq := (μ.apply_eq_of_apply_eq h).symm
    rwa [hμ_ij] at heq
  · refine ⟨ij, hij, ?_⟩
    have hocc := (mem_occurrenceFinset μ pattern132 ij).mp (hS_sub hij)
    rcases (hasOccurrence_pattern132_iff μ ij.1.1 ij.2.1).mp hocc with ⟨_, _, hi0, _, _, h0, _, _⟩
    have hμ_ij : μ.val ij.1 = ij.2 := Fin.ext (by
      have hf : (⟨ij.1.1, hi0⟩ : Fin (2 * n)) = ij.1 := Fin.ext rfl
      rw [← hf]; exact h0)
    rw [contractMatching132_val, h, ← hμ_ij, μ.apply_apply]

private lemma keepSet132_gap {n : ℕ} {μ : TauCeti.PerfectMatching (Fin (2 * n))}
    {S : Finset (Fin (2 * n) × Fin (2 * n))} (hS_sub : S ⊆ occurrenceFinset μ pattern132)
    {z : Fin (2 * n)} (hz : z ∈ keepSet132 S) {ij : Fin (2 * n) × Fin (2 * n)} (hij : ij ∈ S)
    {t : ℕ} (ht : t = 1 ∨ t = 2) :
    (ij.1.1 + t < z.1 ↔ ij.1 < z) ∧ (ij.2.1 + t < z.1 ↔ ij.2 < z) := by
  have hocc := (mem_occurrenceFinset μ pattern132 ij).mp (hS_sub hij)
  have hnot1 : z.1 ≠ ij.1.1 + t := by
    intro heq
    have hz_in : z ∈ S.biUnion occInner132 := Finset.mem_biUnion.mpr ⟨ij, hij, by
      rw [mem_occInner132_iff hocc]; rcases ht with rfl | rfl <;> omega⟩
    exact (Finset.mem_sdiff.mp hz).2 hz_in
  have hnot2 : z.1 ≠ ij.2.1 + t := by
    intro heq
    have hz_in : z ∈ S.biUnion occInner132 := Finset.mem_biUnion.mpr ⟨ij, hij, by
      rw [mem_occInner132_iff hocc]; rcases ht with rfl | rfl <;> omega⟩
    exact (Finset.mem_sdiff.mp hz).2 hz_in
  have hne_end1 : z.1 ≠ ij.1.1 + 1 := by
    intro heq
    have hz_in : z ∈ S.biUnion occInner132 := Finset.mem_biUnion.mpr ⟨ij, hij, by
      rw [mem_occInner132_iff hocc]; left; exact heq⟩
    exact (Finset.mem_sdiff.mp hz).2 hz_in
  have hne_end2 : z.1 ≠ ij.2.1 + 1 := by
    intro heq
    have hz_in : z ∈ S.biUnion occInner132 := Finset.mem_biUnion.mpr ⟨ij, hij, by
      rw [mem_occInner132_iff hocc]; right; right; left; exact heq⟩
    exact (Finset.mem_sdiff.mp hz).2 hz_in
  rw [Fin.lt_def, Fin.lt_def]
  rcases ht with rfl | rfl <;> constructor <;> omega

private lemma card_keepSet132_filter_lt {n m : ℕ}
    {S : Finset (Fin (2 * n) × Fin (2 * n))}
    (hKeep : (keepSet132 S).card = 2 * m) (y : Fin (2 * m)) :
    ((keepSet132 S).filter (· < ((keepSet132 S).orderIsoOfFin hKeep y).1)).card = y.1 := by
  let Keep := keepSet132 S
  let eKeep := Keep.orderIsoOfFin hKeep
  refine (Finset.card_bij (t := Finset.range y.1)
    (fun z hz ↦ (eKeep.symm ⟨z, (Finset.mem_filter.mp hz).1⟩).1) ?_ ?_ ?_).trans
    (Finset.card_range _)
  · intro z hz
    rcases Finset.mem_filter.mp hz with ⟨hzK, hzlt⟩
    rw [Finset.mem_range, ← Fin.lt_def, ← eKeep.strictMono.lt_iff_lt,
      eKeep.apply_symm_apply]
    exact hzlt
  · intro a ha b hb hab
    have haK := (Finset.mem_filter.mp ha).1
    have hbK := (Finset.mem_filter.mp hb).1
    have hfin : eKeep.symm ⟨a, haK⟩ = eKeep.symm ⟨b, hbK⟩ := Fin.ext hab
    have h1 := congrArg (fun x ↦ (eKeep x).1) hfin
    have ha' := congrArg Subtype.val (eKeep.apply_symm_apply ⟨a, haK⟩)
    have hb' := congrArg Subtype.val (eKeep.apply_symm_apply ⟨b, hbK⟩)
    exact ha'.symm.trans (h1.trans hb')
  · intro a ha
    have ha_lt : a < 2 * m := lt_trans (Finset.mem_range.mp ha) y.2
    refine ⟨(eKeep ⟨a, ha_lt⟩).1, Finset.mem_filter.mpr ⟨(eKeep ⟨a, ha_lt⟩).2, ?_⟩, ?_⟩
    · change eKeep ⟨a, ha_lt⟩ < eKeep y
      rw [eKeep.strictMono.lt_iff_lt, Fin.lt_def]
      exact Finset.mem_range.mp ha
    · have hs := congrArg Fin.val (eKeep.symm_apply_apply ⟨a, ha_lt⟩)
      exact hs

private lemma card_occInner132_filter_lt {n : ℕ} (μ : TauCeti.PerfectMatching (Fin (2 * n)))
    {S : Finset (Fin (2 * n) × Fin (2 * n))} (hS_sub : S ⊆ occurrenceFinset μ pattern132)
    {z : Fin (2 * n)} (hz : z ∈ keepSet132 S)
    {ij : Fin (2 * n) × Fin (2 * n)} (hij : ij ∈ S) :
    ((occInner132 ij).filter (· < z)).card =
      (if ij.1 < z then 2 else 0) + (if ij.2 < z then 2 else 0) := by
  have hocc := (mem_occurrenceFinset μ pattern132 ij).mp (hS_sub hij)
  have h1 := hocc.left_add_le
  have h2 := hocc.right_add_le
  have hc : ij.1.1 + 2 < 2 * n ∧ ij.2.1 + 2 < 2 * n := ⟨by omega, by omega⟩
  have g1 := keepSet132_gap hS_sub hz hij (t := 1) (Or.inl rfl)
  have g2 := keepSet132_gap hS_sub hz hij (t := 2) (Or.inr rfl)
  let p1 : Fin (2 * n) := ⟨ij.1.1 + 1, by omega⟩
  let p2 : Fin (2 * n) := ⟨ij.1.1 + 2, hc.1⟩
  let q1 : Fin (2 * n) := ⟨ij.2.1 + 1, by omega⟩
  let q2 : Fin (2 * n) := ⟨ij.2.1 + 2, hc.2⟩
  have hsplit : occInner132 ij = {p1, p2} ∪ {q1, q2} := by
    rw [occInner132_eq hc]
    ext w
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]
    tauto
  have hdisj_pq : Disjoint ({p1, p2} : Finset (Fin (2 * n))) {q1, q2} := by
    rw [Finset.disjoint_left]; intro w hw1 hw2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw1 hw2
    rcases hw1 with rfl | rfl <;> rcases hw2 with h | h <;>
      have := congrArg Fin.val h <;> dsimp [p1, p2, q1, q2] at this <;> omega
  rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint
    (hdisj_pq.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  have hp12 : p1 ≠ p2 := fun h ↦ by
    have := congrArg Fin.val h; dsimp [p1, p2] at this; omega
  have hq12 : q1 ≠ q2 := fun h ↦ by
    have := congrArg Fin.val h; dsimp [q1, q2] at this; omega
  have hp_card : (({p1, p2} : Finset (Fin (2 * n))).filter (· < z)).card =
      if ij.1 < z then 2 else 0 := by
    by_cases hlt : ij.1 < z
    · have hf : ({p1, p2} : Finset (Fin (2 * n))).filter (· < z) = {p1, p2} := by
        rw [Finset.filter_eq_self]; intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact Fin.lt_def.mpr (g1.1.mpr hlt)
        · exact Fin.lt_def.mpr (g2.1.mpr hlt)
      rw [hf, Finset.card_pair hp12]
      simp [hlt]
    · have hf : ({p1, p2} : Finset (Fin (2 * n))).filter (· < z) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact fun h ↦ hlt (g1.1.mp (Fin.lt_def.mp h))
        · exact fun h ↦ hlt (g2.1.mp (Fin.lt_def.mp h))
      rw [hf, Finset.card_empty]
      simp [hlt]
  have hq_card : (({q1, q2} : Finset (Fin (2 * n))).filter (· < z)).card =
      if ij.2 < z then 2 else 0 := by
    by_cases hlt : ij.2 < z
    · have hf : ({q1, q2} : Finset (Fin (2 * n))).filter (· < z) = {q1, q2} := by
        rw [Finset.filter_eq_self]; intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact Fin.lt_def.mpr (g1.2.mpr hlt)
        · exact Fin.lt_def.mpr (g2.2.mpr hlt)
      rw [hf, Finset.card_pair hq12]
      simp [hlt]
    · have hf : ({q1, q2} : Finset (Fin (2 * n))).filter (· < z) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact fun h ↦ hlt (g1.2.mp (Fin.lt_def.mp h))
        · exact fun h ↦ hlt (g2.2.mp (Fin.lt_def.mp h))
      rw [hf, Finset.card_empty]
      simp [hlt]
  rw [hp_card, hq_card]

private lemma sum_fst_lt_keepSet132 {n m : ℕ} (μ : TauCeti.PerfectMatching (Fin (2 * n)))
    {S : Finset (Fin (2 * n) × Fin (2 * n))} (hS_sub : S ⊆ occurrenceFinset μ pattern132)
    (hKeep : (keepSet132 S).card = 2 * m) (y : Fin (2 * m)) :
    (∑ ij ∈ S, if ij.1 < ((keepSet132 S).orderIsoOfFin hKeep y).1 then 2 else 0) =
      2 * (Finset.univ.filter fun i : Fin y.1 ↦
        Fin.castLE y.2.le i ∈ contractMarked132 μ hS_sub hKeep).card := by
  let eKeep := (keepSet132 S).orderIsoOfFin hKeep
  rw [← Finset.sum_filter (s := S)
      (p := fun ij : Fin (2 * n) × Fin (2 * n) ↦ ij.1 < (eKeep y).1) (f := fun _ ↦ 2),
    Finset.sum_const, smul_eq_mul, mul_comm]
  congr 1
  refine Finset.card_bij (fun ij hij ↦
    ⟨(eKeep.symm ⟨ij.1,
      (endpoints_mem_keepSet132 μ hS_sub (Finset.mem_filter.mp hij).1).1⟩).1, by
      have hlt : ij.1 < (eKeep y).1 := (Finset.mem_filter.mp hij).2
      have hsub : (⟨ij.1,
          (endpoints_mem_keepSet132 μ hS_sub (Finset.mem_filter.mp hij).1).1⟩ :
          keepSet132 S) < eKeep y := Subtype.mk_lt_mk.mpr hlt
      have hlt' : eKeep.symm ⟨ij.1,
          (endpoints_mem_keepSet132 μ hS_sub (Finset.mem_filter.mp hij).1).1⟩ < y := by
        rw [← eKeep.strictMono.lt_iff_lt, eKeep.apply_symm_apply]
        exact hsub
      exact Fin.lt_def.mp hlt'⟩) ?_ ?_ ?_
  · intro ij hij
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [mem_contractMarked132_iff]
    refine ⟨ij, (Finset.mem_filter.mp hij).1, ?_⟩
    let u := eKeep.symm
      ⟨ij.1, (endpoints_mem_keepSet132 μ hS_sub (Finset.mem_filter.mp hij).1).1⟩
    have hlt_u : u < y := by
      have hsub : (⟨ij.1,
          (endpoints_mem_keepSet132 μ hS_sub (Finset.mem_filter.mp hij).1).1⟩ :
          keepSet132 S) < eKeep y :=
        Subtype.mk_lt_mk.mpr (Finset.mem_filter.mp hij).2
      dsimp only [u]
      rw [← eKeep.strictMono.lt_iff_lt, eKeep.apply_symm_apply]
      exact hsub
    have hf : (Fin.castLE y.2.le ⟨u.1, Fin.lt_def.mp hlt_u⟩ : Fin (2 * m)) = u :=
      Fin.ext rfl
    rw [hf]
    exact congrArg Subtype.val (eKeep.apply_symm_apply _)
  · intro a ha b hb hab
    have ha' := (Finset.mem_filter.mp ha).1
    have hb' := (Finset.mem_filter.mp hb).1
    have hfin : (eKeep.symm ⟨a.1, (endpoints_mem_keepSet132 μ hS_sub ha').1⟩) =
        eKeep.symm ⟨b.1, (endpoints_mem_keepSet132 μ hS_sub hb').1⟩ :=
      Fin.ext (congrArg (Fin.val (n := y.1)) hab)
    have h1 := congrArg (fun x ↦ (eKeep x).1) hfin
    have ha1 := congrArg Subtype.val
      (eKeep.apply_symm_apply ⟨a.1, (endpoints_mem_keepSet132 μ hS_sub ha').1⟩)
    have hb1 := congrArg Subtype.val
      (eKeep.apply_symm_apply ⟨b.1, (endpoints_mem_keepSet132 μ hS_sub hb').1⟩)
    have h1' : a.1 = b.1 := ha1.symm.trans (h1.trans hb1)
    have h2 := ((mem_occurrenceFinset μ pattern132 a).mp (hS_sub ha')).unique_right
      (by omega) (congrArg Fin.val h1' ▸
        (mem_occurrenceFinset μ pattern132 b).mp (hS_sub hb'))
    exact Prod.ext h1' (Fin.ext h2)
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [mem_contractMarked132_iff] at hi
    rcases hi with ⟨ij, hij, hij_eq⟩
    refine ⟨ij, Finset.mem_filter.mpr ⟨hij, ?_⟩, ?_⟩
    · have hlt : (eKeep (Fin.castLE y.2.le i)).1 < (eKeep y).1 :=
        Fin.lt_def.mpr (eKeep.strictMono (Fin.lt_def.mpr i.2))
      exact hij_eq ▸ hlt
    · apply Fin.ext
      change (eKeep.symm ⟨ij.1, (endpoints_mem_keepSet132 μ hS_sub hij).1⟩).1 = i.1
      have hsub : eKeep (Fin.castLE y.2.le i) =
          ⟨ij.1, (endpoints_mem_keepSet132 μ hS_sub hij).1⟩ := Subtype.ext hij_eq
      have heq : eKeep.symm ⟨ij.1, (endpoints_mem_keepSet132 μ hS_sub hij).1⟩ =
          Fin.castLE y.2.le i := by
        rw [← hsub, eKeep.symm_apply_apply]
      rw [heq]; rfl

private lemma sum_snd_lt_keepSet132 {n m : ℕ} (μ : TauCeti.PerfectMatching (Fin (2 * n)))
    {S : Finset (Fin (2 * n) × Fin (2 * n))} (hS_sub : S ⊆ occurrenceFinset μ pattern132)
    (hKeep : (keepSet132 S).card = 2 * m) (y : Fin (2 * m)) :
    (∑ ij ∈ S, if ij.2 < ((keepSet132 S).orderIsoOfFin hKeep y).1 then 2 else 0) =
      2 * (Finset.univ.filter fun i : Fin y.1 ↦
        (contractMatching132 μ hS_sub hKeep).val (Fin.castLE y.2.le i) ∈
          contractMarked132 μ hS_sub hKeep).card := by
  let eKeep := (keepSet132 S).orderIsoOfFin hKeep
  rw [← Finset.sum_filter (s := S)
      (p := fun ij : Fin (2 * n) × Fin (2 * n) ↦ ij.2 < (eKeep y).1) (f := fun _ ↦ 2),
    Finset.sum_const, smul_eq_mul, mul_comm]
  congr 1
  refine Finset.card_bij (fun ij hij ↦
    ⟨(eKeep.symm ⟨ij.2,
      (endpoints_mem_keepSet132 μ hS_sub (Finset.mem_filter.mp hij).1).2⟩).1, by
      have hlt : ij.2 < (eKeep y).1 := (Finset.mem_filter.mp hij).2
      have hsub : (⟨ij.2,
          (endpoints_mem_keepSet132 μ hS_sub (Finset.mem_filter.mp hij).1).2⟩ :
          keepSet132 S) < eKeep y := Subtype.mk_lt_mk.mpr hlt
      have hlt' : eKeep.symm ⟨ij.2,
          (endpoints_mem_keepSet132 μ hS_sub (Finset.mem_filter.mp hij).1).2⟩ < y := by
        rw [← eKeep.strictMono.lt_iff_lt, eKeep.apply_symm_apply]
        exact hsub
      exact Fin.lt_def.mp hlt'⟩) ?_ ?_ ?_
  · intro ij hij
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [val_mem_contractMarked132_iff]
    refine ⟨ij, (Finset.mem_filter.mp hij).1, ?_⟩
    let u := eKeep.symm
      ⟨ij.2, (endpoints_mem_keepSet132 μ hS_sub (Finset.mem_filter.mp hij).1).2⟩
    have hlt_u : u < y := by
      have hsub : (⟨ij.2,
          (endpoints_mem_keepSet132 μ hS_sub (Finset.mem_filter.mp hij).1).2⟩ :
          keepSet132 S) < eKeep y :=
        Subtype.mk_lt_mk.mpr (Finset.mem_filter.mp hij).2
      dsimp only [u]
      rw [← eKeep.strictMono.lt_iff_lt, eKeep.apply_symm_apply]
      exact hsub
    have hf : (Fin.castLE y.2.le ⟨u.1, Fin.lt_def.mp hlt_u⟩ : Fin (2 * m)) = u :=
      Fin.ext rfl
    rw [hf]
    exact congrArg Subtype.val (eKeep.apply_symm_apply _)
  · intro a ha b hb hab
    have ha' := (Finset.mem_filter.mp ha).1
    have hb' := (Finset.mem_filter.mp hb).1
    have hfin : (eKeep.symm ⟨a.2, (endpoints_mem_keepSet132 μ hS_sub ha').2⟩) =
        eKeep.symm ⟨b.2, (endpoints_mem_keepSet132 μ hS_sub hb').2⟩ :=
      Fin.ext (congrArg (Fin.val (n := y.1)) hab)
    have h2 := congrArg (fun x ↦ (eKeep x).1) hfin
    have ha2 := congrArg Subtype.val
      (eKeep.apply_symm_apply ⟨a.2, (endpoints_mem_keepSet132 μ hS_sub ha').2⟩)
    have hb2 := congrArg Subtype.val
      (eKeep.apply_symm_apply ⟨b.2, (endpoints_mem_keepSet132 μ hS_sub hb').2⟩)
    have h2' : a.2 = b.2 := ha2.symm.trans (h2.trans hb2)
    have ha_occ := (mem_occurrenceFinset μ pattern132 a).mp (hS_sub ha')
    have hb_occ := (mem_occurrenceFinset μ pattern132 b).mp (hS_sub hb')
    rcases (hasOccurrence_pattern132_iff μ a.1.1 a.2.1).mp ha_occ with
      ⟨_, _, ha0, _, _, ha_0, _, _⟩
    rcases (hasOccurrence_pattern132_iff μ b.1.1 b.2.1).mp hb_occ with
      ⟨_, _, hb0, _, _, hb_0, _, _⟩
    have h1 : a.1 = b.1 := by
      have hμa : μ.val a.1 = a.2 := Fin.ext (by
        have hf : (⟨a.1.1, ha0⟩ : Fin (2 * n)) = a.1 := Fin.ext rfl
        rw [← hf]; exact ha_0)
      have hμb : μ.val b.1 = b.2 := Fin.ext (by
        have hf : (⟨b.1.1, hb0⟩ : Fin (2 * n)) = b.1 := Fin.ext rfl
        rw [← hf]; exact hb_0)
      exact μ.val.injective (hμa.trans (h2'.trans hμb.symm))
    exact Prod.ext h1 h2'
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [val_mem_contractMarked132_iff] at hi
    rcases hi with ⟨ij, hij, hij_eq⟩
    refine ⟨ij, Finset.mem_filter.mpr ⟨hij, ?_⟩, ?_⟩
    · have hlt : (eKeep (Fin.castLE y.2.le i)).1 < (eKeep y).1 :=
        Fin.lt_def.mpr (eKeep.strictMono (Fin.lt_def.mpr i.2))
      exact hij_eq ▸ hlt
    · apply Fin.ext
      change (eKeep.symm ⟨ij.2, (endpoints_mem_keepSet132 μ hS_sub hij).2⟩).1 = i.1
      have hsub : eKeep (Fin.castLE y.2.le i) =
          ⟨ij.2, (endpoints_mem_keepSet132 μ hS_sub hij).2⟩ := Subtype.ext hij_eq
      have heq : eKeep.symm ⟨ij.2, (endpoints_mem_keepSet132 μ hS_sub hij).2⟩ =
          Fin.castLE y.2.le i := by
        rw [← hsub, eKeep.symm_apply_apply]
      rw [heq]; rfl

private lemma sum_thickenWeight_castLE {m : ℕ} (ν : TauCeti.PerfectMatching (Fin (2 * m)))
    (A : Finset (Fin (2 * m))) (y : Fin (2 * m)) :
    ∑ i : Fin y.1, thickenWeight ν A (Fin.castLE y.2.le i) =
      y.1 + 2 * (Finset.univ.filter fun i : Fin y.1 ↦
        Fin.castLE y.2.le i ∈ A ∨ ν.val (Fin.castLE y.2.le i) ∈ A).card := by
  let P : Finset (Fin y.1) := Finset.univ.filter fun i : Fin y.1 ↦
    Fin.castLE y.2.le i ∈ A ∨ ν.val (Fin.castLE y.2.le i) ∈ A
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
    (p := fun i : Fin y.1 ↦
      Fin.castLE y.2.le i ∈ A ∨ ν.val (Fin.castLE y.2.le i) ∈ A)]
  have hs3_term : ∀ i ∈ P, thickenWeight ν A (Fin.castLE y.2.le i) = 3 := fun i hi ↦
    thickenWeight_eq_three (Finset.mem_filter.mp hi).2
  have hs3 : ∑ i ∈ P, thickenWeight ν A (Fin.castLE y.2.le i) = 3 * P.card := by
    rw [Finset.sum_congr rfl hs3_term, Finset.sum_const, smul_eq_mul, mul_comm]
  have hs1_term : ∀ i ∈ Finset.univ.filter (fun i : Fin y.1 ↦
        ¬ (Fin.castLE y.2.le i ∈ A ∨ ν.val (Fin.castLE y.2.le i) ∈ A)),
      thickenWeight ν A (Fin.castLE y.2.le i) = 1 := fun i hi ↦
    thickenWeight_eq_one (Finset.mem_filter.mp hi).2
  have hs1 : ∑ i ∈ Finset.univ.filter (fun i : Fin y.1 ↦
        ¬ (Fin.castLE y.2.le i ∈ A ∨ ν.val (Fin.castLE y.2.le i) ∈ A)),
      thickenWeight ν A (Fin.castLE y.2.le i) = y.1 - P.card := by
    rw [Finset.sum_congr rfl hs1_term, Finset.sum_const, smul_eq_mul,
      mul_one, Finset.filter_not, Finset.card_sdiff,
      Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  have hP_le : P.card ≤ y.1 := by
    simpa [Fintype.card_fin] using Finset.card_le_univ P
  change _ = y.1 + 2 * P.card
  rw [hs3, hs1]
  omega

/-- The `y`-th surviving vertex in `keepSet132 S` matches the `y`-th copy-0 coordinate of
`thickenFinEquiv` applied to `(contractMatching132, contractMarked132)`. -/
theorem orderIsoOfFin_keepSet132_eq_thicken {n m : ℕ}
    (μ : TauCeti.PerfectMatching (Fin (2 * n)))
    {S : Finset (Fin (2 * n) × Fin (2 * n))} (hS_sub : S ⊆ occurrenceFinset μ pattern132)
    (hKeep : (keepSet132 S).card = 2 * m) (y : Fin (2 * m)) :
    ((keepSet132 S).orderIsoOfFin hKeep y).1.1 =
      (thickenFinEquiv (contractMatching132 μ hS_sub hKeep)
        (contractMarked132_subset μ hS_sub hKeep)
        ⟨y, ⟨0, thickenWeight_pos _ _ y⟩⟩).1 := by
  let Keep := keepSet132 S
  let eKeep := Keep.orderIsoOfFin hKeep
  let ν := contractMatching132 μ hS_sub hKeep
  let A := contractMarked132 μ hS_sub hKeep
  have hA_sub := contractMarked132_subset μ hS_sub hKeep
  have hInn_disj : (S : Set (Fin (2 * n) × Fin (2 * n))).PairwiseDisjoint occInner132 :=
    fun a ha b hb hne ↦
      (occBlock132_pairwiseDisjoint μ hS_sub ha hb hne).mono
        occInner132_subset_block occInner132_subset_block
  rw [thickenFinEquiv_val, Nat.add_zero]
  have hbelow : (Finset.univ.filter fun z : Fin (2 * n) ↦ z < (eKeep y).1).card =
      (eKeep y).1.1 := by
    refine (Finset.card_bij (t := Finset.range (eKeep y).1.1) (fun z _ ↦ z.1) ?_ ?_ ?_).trans
      (Finset.card_range _)
    · intro z hz; exact Finset.mem_range.mpr (Fin.lt_def.mp (Finset.mem_filter.mp hz).2)
    · intro _ _ _ _ h; exact Fin.ext h
    · intro a ha
      have ha_lt := Finset.mem_range.mp ha
      exact ⟨⟨a, by have := (eKeep y).1.2; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr ha_lt⟩, rfl⟩
  rw [← hbelow]
  have hpart : (Finset.univ.filter fun z : Fin (2 * n) ↦ z < (eKeep y).1) =
      (Keep.filter (· < (eKeep y).1)) ∪
        ((S.biUnion occInner132).filter (· < (eKeep y).1)) := by
    ext z
    simp only [Keep, keepSet132_def, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_sdiff]
    tauto
  have hdisj_part : Disjoint (Keep.filter (· < (eKeep y).1))
      ((S.biUnion occInner132).filter (· < (eKeep y).1)) := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    have hzK : z ∈ keepSet132 S := (Finset.mem_filter.mp hz1).1
    rw [mem_keepSet132_iff] at hzK
    exact hzK (Finset.mem_filter.mp hz2).1
  rw [hpart, Finset.card_union_of_disjoint hdisj_part]
  have hKeep_lt : (Keep.filter (· < (eKeep y).1)).card = y.1 :=
    card_keepSet132_filter_lt hKeep y
  have hInn_lt : ((S.biUnion occInner132).filter (· < (eKeep y).1)).card =
      2 * (Finset.univ.filter fun i : Fin y.1 ↦
        Fin.castLE y.2.le i ∈ A ∨ ν.val (Fin.castLE y.2.le i) ∈ A).card := by
    have hfilt_bi : (S.biUnion occInner132).filter (· < (eKeep y).1) =
        S.biUnion fun ij ↦ (occInner132 ij).filter (· < (eKeep y).1) := by
      ext z; simp only [Finset.mem_filter, Finset.mem_biUnion]; tauto
    have hdisj_f : (S : Set (Fin (2 * n) × Fin (2 * n))).PairwiseDisjoint
        fun ij ↦ (occInner132 ij).filter (· < (eKeep y).1) := fun a ha b hb hne ↦
      (hInn_disj ha hb hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    rw [hfilt_bi, Finset.card_biUnion hdisj_f]
    have hcard_each : ∀ ij ∈ S, ((occInner132 ij).filter (· < (eKeep y).1)).card =
        (if ij.1 < (eKeep y).1 then 2 else 0) +
          (if ij.2 < (eKeep y).1 then 2 else 0) := fun ij hij ↦
      card_occInner132_filter_lt μ hS_sub (eKeep y).2 hij
    rw [Finset.sum_congr rfl hcard_each, Finset.sum_add_distrib,
      sum_fst_lt_keepSet132 μ hS_sub hKeep y, sum_snd_lt_keepSet132 μ hS_sub hKeep y]
    have hdisj_i : Disjoint
        (Finset.univ.filter fun i : Fin y.1 ↦ Fin.castLE y.2.le i ∈ A)
        (Finset.univ.filter fun i : Fin y.1 ↦ ν.val (Fin.castLE y.2.le i) ∈ A) := by
      rw [Finset.disjoint_filter]
      intro i _ h1 h2
      have hs1 : isStart ν (Fin.castLE y.2.le i) := (Finset.mem_filter.mp (hA_sub h1)).2
      have hs2 : isStart ν (ν.val (Fin.castLE y.2.le i)) :=
        (Finset.mem_filter.mp (hA_sub h2)).2
      exact (isStart_iff_not_isEnd ν _).mp hs2 ((isEnd_apply_iff_isStart ν _).mpr hs1)
    have hunion_i :
        (Finset.univ.filter fun i : Fin y.1 ↦ Fin.castLE y.2.le i ∈ A) ∪
        (Finset.univ.filter fun i : Fin y.1 ↦ ν.val (Fin.castLE y.2.le i) ∈ A) =
        (Finset.univ.filter fun i : Fin y.1 ↦
          Fin.castLE y.2.le i ∈ A ∨ ν.val (Fin.castLE y.2.le i) ∈ A) := by
      ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← mul_add, ← Finset.card_union_of_disjoint hdisj_i, hunion_i]
  rw [hKeep_lt, hInn_lt, sum_thickenWeight_castLE]

end ClusterContraction132

end Papers.arxiv_2404_18802
