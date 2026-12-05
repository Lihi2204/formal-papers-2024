module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Kupavskii, "Structure of non-trivial
   intersecting families", arXiv:2412.07974, https://arxiv.org/abs/2412.07974, DOI:
   https://doi.org/10.1090/proc/17238. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_07974.Prelims
public import PaperLib.Combinatorics.SetFamily.LovaszShadow

/-!
# Restricted Shifting, Shadow Bounds (Proposition 2.3), and Reverse-Shift Stability

This module formalizes the shifting and Lovász shadow machinery from Sections 2.2 and 3 of Andrey
Kupavskii, *Structure of non-trivial intersecting families* (`arXiv:2412.07974`), under standard
Lean axioms:

- **Coordinate-sum potential and restricted shifting**: `familyCoordSum`,
  `familyCoordSum_coordShift_lt`, `subset_coordShift_of_forall_mem`, `IsShiftedOnPrefix`,
  `IsShiftedAwayFromZero`, and `exists_shiftedOnPrefix`.
- **Shadow inclusion on shifted slices**: `shadow_slice_subset_slice_insert` and
  `card_shadow_slice_le`.
- **Proposition 2.3**: `prop_slice_card_le`, bounding the slice cardinality on shifted families via
  Lovász's version of the Kruskal–Katona theorem.
- **Shift-continuity of common intersections**: `card_commonInter_coordShift_le_add_one` and
  `exists_shifted_with_minimal_commonInter`.
- **Reverse-shift stability**: `eq_maxIntersectingWithAvoid_of_card_avoid_eq` and
  `eq_familyH_three_of_coordShift_eq`.
-/

namespace Papers.arxiv_2412_07974

open Finset
open scoped FinsetFamily

private def coordSum {n : ℕ} (A : Finset (Fin n)) : ℕ :=
  ∑ x ∈ A, x.val

private lemma coordSum_insert_erase_lt {n : ℕ} {i j : Fin n} (hij : i < j) {A : Finset (Fin n)}
    (hi : i ∉ A) (hj : j ∈ A) :
    coordSum (insert i (A.erase j)) < coordSum A := by
  have hi_er : i ∉ A.erase j := fun h ↦ hi (mem_of_mem_erase h)
  have h1 : coordSum (insert i (A.erase j)) = i.val + coordSum (A.erase j) := by
    simp [coordSum, sum_insert hi_er]
  have h2 : coordSum A = j.val + coordSum (A.erase j) := by
    simp only [coordSum]; rw [← add_sum_erase A (fun x : Fin n ↦ x.val) hj]
  have : i.val < j.val := hij
  omega

private lemma coordShift_mem_of_eq {α : Type*} [DecidableEq α] {i j : α}
    {ℱ : Finset (Finset α)} (hsh : Finset.coordShift i j ℱ = ℱ) {A : Finset α}
    (hA : A ∈ ℱ) (hi : i ∉ A) (hj : j ∈ A) :
    insert i (A.erase j) ∈ ℱ := by
  rcases Finset.mem_coordShift.mp (hsh.symm ▸ hA) with ⟨_, h⟩ | ⟨hnot, _⟩
  · exact h hi hj
  · exact (hnot hA).elim

private lemma zero_ne_of_pos {n : ℕ} (hn : 0 < n) (x : Fin n) (hx : 1 ≤ x.val) :
    (⟨0, hn⟩ : Fin n) ≠ x := fun h ↦ by
  have := congrArg Fin.val h; dsimp at this; omega

private lemma link_coordShift_of_ne {α : Type*} [DecidableEq α] {i j x : α}
    (hxi : x ≠ i) (hxj : x ≠ j) (ℱ : Finset (Finset α)) :
    link (Finset.coordShift i j ℱ) x = Finset.coordShift i j (link ℱ x) := by
  ext A
  simp only [mem_link, Finset.mem_coordShift]
  have hcij : insert i ((insert x A).erase j) = insert x (insert i (A.erase j)) := by
    rw [erase_insert_of_ne hxj, insert_comm]
  have hcji : insert j ((insert x A).erase i) = insert x (insert j (A.erase i)) := by
    rw [erase_insert_of_ne hxi, insert_comm]
  constructor
  · rintro ⟨hxA, ⟨hF, h1⟩ | ⟨hFn, hiA, hjA, h2⟩⟩
    · refine Or.inl ⟨⟨hxA, hF⟩, fun hi hj ↦ ⟨by simp [hxi, hxA], ?_⟩⟩
      rw [← hcij]; exact h1 (by simp [hxi.symm, hi]) (mem_insert_of_mem hj)
    · refine Or.inr ⟨fun h ↦ hFn h.2, by simpa [hxi.symm] using hiA,
        by simpa [hxj.symm] using hjA, by simp [hxj, hxA], ?_⟩
      rwa [← hcji]
  · rintro (⟨⟨hxA, hF⟩, h1⟩ | ⟨hAn, hiA, hjA, hx2, h2⟩)
    · refine ⟨hxA, Or.inl ⟨hF, fun hi hj ↦ ?_⟩⟩
      rw [hcij]
      exact (h1 (fun h ↦ hi (mem_insert_of_mem h)) (by simpa [hxj.symm] using hj)).2
    · have hxA : x ∉ A := fun h ↦ hx2 (mem_insert_of_mem (mem_erase.mpr ⟨hxi, h⟩))
      refine ⟨hxA, Or.inr ⟨fun h ↦ hAn ⟨hxA, h⟩, mem_insert_of_mem hiA,
        by simp [hxj.symm, hjA], by rwa [hcji]⟩⟩

private lemma choose_le_choose_of_add_le {m a b : ℕ} (hab : a ≤ b) (hsum : a + b ≤ m) :
    m.choose a ≤ m.choose b := by
  induction hba : b - a generalizing a b with
  | zero => rw [show a = b by omega]
  | succ r ih =>
    have hstep : m.choose a ≤ m.choose (a + 1) := by
      have hmul := Nat.choose_succ_right_eq m a
      have hle : m.choose a * (a + 1) ≤ m.choose (a + 1) * (a + 1) := by
        rw [hmul]; exact Nat.mul_le_mul_left _ (by omega)
      exact Nat.le_of_mul_le_mul_right hle (by omega)
    rcases eq_or_lt_of_le hsum with heq | hlt
    · rw [show a = m - b by omega, Nat.choose_symm (by omega)]
    · exact hstep.trans (ih (a := a + 1) (b := b) (by omega) (by omega) (by omega))

@[expose] public section

/-! ### 1. Coordinate-sum potential, restricted shifting, and reverse-shift stability -/

/-- The coordinate-sum potential `∑_{A ∈ ℱ} ∑_{x ∈ A} x.val` used to terminate shifting. -/
def familyCoordSum {n : ℕ} (ℱ : Finset (Finset (Fin n))) : ℕ :=
  ∑ A ∈ ℱ, ∑ x ∈ A, x.val

lemma familyCoordSum_def {n : ℕ} (ℱ : Finset (Finset (Fin n))) :
    familyCoordSum ℱ = ∑ A ∈ ℱ, ∑ x ∈ A, x.val := by
  rw [familyCoordSum]

/-- Shifting `ℱ` from `j` to `i < j` strictly decreases `familyCoordSum` whenever `ℱ` changes. -/
lemma familyCoordSum_coordShift_lt {n : ℕ} {i j : Fin n} (hij : i < j)
    {ℱ : Finset (Finset (Fin n))} (hne : Finset.coordShift i j ℱ ≠ ℱ) :
    familyCoordSum (Finset.coordShift i j ℱ) < familyCoordSum ℱ := by
  have hij_ne : i ≠ j := ne_of_lt hij
  let f : Finset (Fin n) → Finset (Fin n) := fun A ↦ insert i (A.erase j)
  let S := ℱ.filter fun A ↦ i ∉ A ∧ j ∈ A ∧ f A ∉ ℱ
  let K := ℱ.filter fun A ↦ ¬ (i ∉ A ∧ j ∈ A ∧ f A ∉ ℱ)
  have hdisj_KS : Disjoint K S := disjoint_filter.mpr fun _ _ h1 h2 ↦ h1 h2
  have hℱ_eq : ℱ = K ∪ S := by ext A; simp only [K, S, mem_union, mem_filter]; tauto
  have hdisj_KfS : Disjoint K (S.image f) := by
    rw [Finset.disjoint_left]; intro B hBK hBS
    obtain ⟨A, hAS, rfl⟩ := mem_image.mp hBS
    exact (mem_filter.mp hAS).2.2.2 (mem_filter.mp hBK).1
  have hsh_eq : Finset.coordShift i j ℱ = K ∪ S.image f := by
    ext B
    simp only [Finset.mem_coordShift, mem_union, mem_image, K, S, mem_filter, f]
    constructor
    · rintro (⟨hB, h1⟩ | ⟨hBn, hiB, hjB, h2⟩)
      · exact Or.inl ⟨hB, fun ⟨hi, hj, hfn⟩ ↦ hfn (h1 hi hj)⟩
      · have hrec : insert i ((insert j (B.erase i)).erase j) = B := by
          rw [erase_insert (fun h ↦ hjB (mem_of_mem_erase h)), insert_erase hiB]
        exact Or.inr ⟨insert j (B.erase i),
          ⟨h2, by simp [hij_ne], mem_insert_self _ _, by rwa [hrec]⟩, hrec⟩
    · rintro (⟨hB, hnot⟩ | ⟨A, ⟨_, hiA, hjA, hfn⟩, rfl⟩)
      · exact Or.inl ⟨hB, fun hi hj ↦ by by_contra hfn; exact hnot ⟨hi, hj, hfn⟩⟩
      · refine Or.inr ⟨hfn, mem_insert_self _ _, by simp [hij_ne.symm], ?_⟩
        rwa [erase_insert (fun h ↦ hiA (mem_of_mem_erase h)), insert_erase hjA]
  have hf_inj : Set.InjOn f S := by
    intro A₁ hA₁ A₂ hA₂ hEq
    have h1 := (mem_filter.mp (mem_coe.mp hA₁)).2
    have h2 := (mem_filter.mp (mem_coe.mp hA₂)).2
    have her : A₁.erase j = A₂.erase j := by
      have := congrArg (·.erase i) hEq
      simpa [f, erase_insert (fun h ↦ h1.1 (mem_of_mem_erase h)),
        erase_insert (fun h ↦ h2.1 (mem_of_mem_erase h))] using this
    rw [← insert_erase h1.2.1, ← insert_erase h2.2.1, her]
  have hSne : S.Nonempty := by
    by_contra h; rw [not_nonempty_iff_eq_empty] at h
    exact hne (by rw [hsh_eq, hℱ_eq, h, image_empty])
  have hsum_lt : ∑ A ∈ S, coordSum (f A) < ∑ A ∈ S, coordSum A :=
    Finset.sum_lt_sum_of_nonempty hSne fun A hA ↦
      let ⟨_, hiA, hjA, _⟩ := mem_filter.mp hA
      coordSum_insert_erase_lt hij hiA hjA
  rw [familyCoordSum_def, familyCoordSum_def]
  change ∑ B ∈ Finset.coordShift i j ℱ, coordSum B < ∑ A ∈ ℱ, coordSum A
  rw [hsh_eq, sum_union hdisj_KfS, sum_image hf_inj]
  conv_rhs => rw [hℱ_eq, sum_union hdisj_KS]
  omega

/-- Any subfamily `ℳ ⊆ ℱ` whose members all contain `i` is preserved by `coordShift i j`. -/
lemma subset_coordShift_of_forall_mem {n : ℕ} {i j : Fin n} {ℱ ℳ : Finset (Finset (Fin n))}
    (hℳ : ℳ ⊆ ℱ) (hi : ∀ M ∈ ℳ, i ∈ M) :
    ℳ ⊆ Finset.coordShift i j ℱ :=
  fun M hM ↦ Finset.mem_coordShift.mpr (Or.inl ⟨hℳ hM, fun hni ↦ (hni (hi M hM)).elim⟩)

/-- `ℱ` is invariant under all left-shifts `S_{i, j}` with `i` in the 1-indexed prefix `[2, t + 1]`
and `i < j`. -/
def IsShiftedOnPrefix (n t : ℕ) (ℱ : Finset (Finset (Fin n))) : Prop :=
  ∀ i j : Fin n, 1 ≤ i.val → i.val ≤ t → i < j → Finset.coordShift i j ℱ = ℱ

lemma isShiftedOnPrefix_def (n t : ℕ) (ℱ : Finset (Finset (Fin n))) :
    IsShiftedOnPrefix n t ℱ =
      ∀ i j : Fin n, 1 ≤ i.val → i.val ≤ t → i < j → Finset.coordShift i j ℱ = ℱ := by
  rw [IsShiftedOnPrefix]

@[simp]
lemma isShiftedOnPrefix_iff {n t : ℕ} {ℱ : Finset (Finset (Fin n))} :
    IsShiftedOnPrefix n t ℱ ↔
      ∀ i j : Fin n, 1 ≤ i.val → i.val ≤ t → i < j → Finset.coordShift i j ℱ = ℱ := by
  rw [IsShiftedOnPrefix]

/-- `ℱ` is invariant under all left-shifts `S_{i, j}` on `[2, n]` (leaving coordinate `0` fixed). -/
def IsShiftedAwayFromZero (n : ℕ) (ℱ : Finset (Finset (Fin n))) : Prop :=
  ∀ i j : Fin n, 1 ≤ i.val → i < j → Finset.coordShift i j ℱ = ℱ

lemma isShiftedAwayFromZero_def (n : ℕ) (ℱ : Finset (Finset (Fin n))) :
    IsShiftedAwayFromZero n ℱ =
      ∀ i j : Fin n, 1 ≤ i.val → i < j → Finset.coordShift i j ℱ = ℱ := by
  rw [IsShiftedAwayFromZero]

@[simp]
lemma isShiftedAwayFromZero_iff {n : ℕ} {ℱ : Finset (Finset (Fin n))} :
    IsShiftedAwayFromZero n ℱ ↔
      ∀ i j : Fin n, 1 ≤ i.val → i < j → Finset.coordShift i j ℱ = ℱ := by
  rw [IsShiftedAwayFromZero]

/-- If `ℳ ⊆ avoid ℱ 0` has the same cardinality as `avoid ℱ 0` and `#ℱ` equals the maximum
possible cardinality `#(maxIntersectingWithAvoid n k ℳ)`, then `ℱ = maxIntersectingWithAvoid n k ℳ`.
-/
lemma eq_maxIntersectingWithAvoid_of_card_avoid_eq {n k : ℕ} (hn : 0 < n)
    {ℱ ℳ : Finset (Finset (Fin n))} (hsz : (ℱ : Set (Finset (Fin n))).Sized k)
    (hint : (ℱ : Set (Finset (Fin n))).Intersecting)
    (hℳ : ℳ ⊆ avoid ℱ ⟨0, hn⟩) (hav : #(avoid ℱ ⟨0, hn⟩) = #ℳ)
    (hcard : #ℱ = #(maxIntersectingWithAvoid n k ℳ)) :
    ℱ = maxIntersectingWithAvoid n k ℳ := by
  have hav_eq : avoid ℱ ⟨0, hn⟩ = ℳ := (eq_of_subset_of_card_le hℳ hav.le).symm
  exact eq_of_subset_of_card_le (subset_maxIntersectingWithAvoid hn hsz hint hav_eq) hcard.ge

/-- One-step reverse-shift stability for `ℋ_3` (`k = 4`, `n > 8`): if `coordShift i j ℱ = ℋ_3`
for `i ∈ [2, 4]`, `i < j`, and `avoid ℱ 0` contains a subfamily `ℳ` with common intersection
`[2, 4]`, then `ℱ = ℋ_3`. -/
lemma eq_familyH_three_of_coordShift_eq {n : ℕ} (hn : 8 < n) {i j : Fin n}
    (hi1 : 1 ≤ i.val) (hi3 : i.val ≤ 3) (hij : i < j) {ℱ ℳ : Finset (Finset (Fin n))}
    (hsz : (ℱ : Set (Finset (Fin n))).Sized 4)
    (hint : (ℱ : Set (Finset (Fin n))).Intersecting)
    (hℳ : ℳ ⊆ avoid ℱ ⟨0, by omega⟩)
    (hci : commonInter n ℳ = finIcc n 2 4)
    (hsh : Finset.coordShift i j ℱ = familyH n 4 3) :
    ℱ = familyH n 4 3 := by
  have hn0 : 0 < n := by omega
  have h0i : (⟨0, hn0⟩ : Fin n) ≠ i := zero_ne_of_pos hn0 i hi1
  have h0j : (⟨0, hn0⟩ : Fin n) ≠ j := zero_ne_of_pos hn0 j (by have : i.val < j.val := hij; omega)
  have hav_sh : Finset.coordShift i j (avoid ℱ ⟨0, hn0⟩) = avoid (familyH n 4 3) ⟨0, hn0⟩ := by
    rw [← avoid_coordShift_of_ne h0i h0j, hsh]
  have hlink_sh : Finset.coordShift i j (link ℱ ⟨0, hn0⟩) = link (familyH n 4 3) ⟨0, hn0⟩ := by
    rw [← link_coordShift_of_ne h0i h0j, hsh]
  have hav_card : #(avoid ℱ ⟨0, hn0⟩) = #(avoid (familyH n 4 3) ⟨0, hn0⟩) := by
    rw [← hav_sh, Finset.card_coordShift]
  have hfinish : avoid ℱ ⟨0, hn0⟩ = avoid (familyH n 4 3) ⟨0, hn0⟩ → ℱ = familyH n 4 3 := by
    intro hav_eq
    have hE : familyH n 4 3 = maxIntersectingWithAvoid n 4 (avoid (familyH n 4 3) ⟨0, hn0⟩) := by
      rw [← familyE_top_eq_familyH (n := n) (k := 4) (by omega) (by omega),
        avoid_familyE (by omega) hn0, familyE_def]
    rw [hE]
    refine eq_maxIntersectingWithAvoid_of_card_avoid_eq hn0 hsz hint
      (hav_eq ▸ Subset.rfl) hav_card (by rw [← hE, ← hsh, Finset.card_coordShift])
  by_cases hj3 : j.val ≤ 3
  · refine hfinish (eq_of_subset_of_card_le ?_ hav_card.le).symm
    intro B hB
    have hjB : j ∈ B := by
      rw [avoid_familyH hn0, mem_filter] at hB
      exact hB.2 (by rw [mem_finIcc]; omega)
    rcases Finset.mem_coordShift.mp (hav_sh.symm ▸ hB) with ⟨hBℱ, _⟩ | ⟨_, _, hjnot, _⟩
    · exact hBℱ
    · exact (hjnot hjB).elim
  · have hi_icc : i ∈ finIcc n 2 4 := by rw [mem_finIcc]; omega
    have hj_not_icc : j ∉ finIcc n 2 4 := by rw [mem_finIcc]; omega
    have hM₁_ex : ∃ M₁ ∈ ℳ, j ∉ M₁ := by
      by_contra h; push Not at h; exact hj_not_icc (hci ▸ mem_commonInter.mpr h)
    obtain ⟨M₁, hM₁_mem, hjM₁⟩ := hM₁_ex
    have hM₁_av : M₁ ∈ avoid ℱ ⟨0, hn0⟩ := hℳ hM₁_mem
    have hM₁_sub : finIcc n 2 4 ⊆ M₁ := hci ▸ commonInter_subset_of_mem hM₁_mem
    obtain ⟨y₁, hy₁_eq⟩ := card_eq_one.mp (show #(M₁ \ finIcc n 2 4) = 1 by
      rw [card_sdiff_of_subset hM₁_sub, hsz (mem_avoid.mp hM₁_av).1,
        card_finIcc (by omega) (by omega) (by omega)])
    have hM₁_eq : M₁ = insert y₁ (finIcc n 2 4) := by
      rw [← union_sdiff_of_subset hM₁_sub, hy₁_eq, union_comm, singleton_union]
    have hall_i : ∀ A ∈ avoid ℱ ⟨0, hn0⟩, i ∈ A := by
      intro A hA
      by_contra hiA
      have hA_notsh : A ∉ Finset.coordShift i j (avoid ℱ ⟨0, hn0⟩) := by
        rw [hav_sh, avoid_familyH hn0, mem_filter]; exact fun h ↦ hiA (h.2 hi_icc)
      have hjA_and : j ∈ A ∧ insert i (A.erase j) ∉ avoid ℱ ⟨0, hn0⟩ := by
        by_contra h; push Not at h
        exact hA_notsh (Finset.mem_coordShift.mpr (Or.inl ⟨hA, fun _ hjA ↦ h hjA⟩))
      obtain ⟨hjA, hB_not⟩ := hjA_and
      set B : Finset (Fin n) := insert i (A.erase j)
      have hB_sh : B ∈ avoid (familyH n 4 3) ⟨0, hn0⟩ := by
        rw [← hav_sh, Finset.mem_coordShift]; right
        refine ⟨hB_not, mem_insert_self _ _, by simp [B, ne_of_gt hij], ?_⟩
        rwa [erase_insert (fun h ↦ hiA (mem_of_mem_erase h)), insert_erase hjA]
      have hB_sub : finIcc n 2 4 ⊆ B := (mem_filter.mp (avoid_familyH hn0 ▸ hB_sh)).2
      have hB_card : #B = 4 := (mem_powersetCard.mp (mem_filter.mp (avoid_familyH hn0 ▸ hB_sh)).1).2
      obtain ⟨x, hx_eq⟩ := card_eq_one.mp (show #(B \ finIcc n 2 4) = 1 by
        rw [card_sdiff_of_subset hB_sub, hB_card, card_finIcc (by omega) (by omega) (by omega)])
      have hB_eq : B = insert x (finIcc n 2 4) := by
        rw [← union_sdiff_of_subset hB_sub, hx_eq, union_comm, singleton_union]
      have hA_eq : A = insert j (B.erase i) := by
        rw [erase_insert (fun h ↦ hiA (mem_of_mem_erase h)), insert_erase hjA]
      set W : Finset (Fin n) := finIcc n 5 n \ {j, x, y₁}
      have hW_card : 2 ≤ #W := by
        have h3 : #({j, x, y₁} : Finset (Fin n)) ≤ 3 :=
          (card_insert_le _ _).trans (by linarith [card_le_two (a := x) (b := y₁)])
        have hsub_le : #W + #(finIcc n 5 n ∩ {j, x, y₁}) = #(finIcc n 5 n) :=
          card_sdiff_add_card_inter (finIcc n 5 n) {j, x, y₁}
        have hinter_le : #(finIcc n 5 n ∩ {j, x, y₁}) ≤ 3 :=
          (card_le_card inter_subset_right).trans h3
        rw [card_finIcc (by omega) (by omega) le_rfl] at hsub_le
        omega
      obtain ⟨u, huW, v, hvW, huv⟩ := one_lt_card.mp (by omega : 1 < #W)
      obtain ⟨hu5, hunot⟩ := mem_sdiff.mp huW
      obtain ⟨hv5, hvnot⟩ := mem_sdiff.mp hvW
      have hu_icc : u ∉ finIcc n 2 4 := by rw [mem_finIcc] at hu5 ⊢; omega
      have hv_icc : v ∉ finIcc n 2 4 := by rw [mem_finIcc] at hv5 ⊢; omega
      have hui : u ≠ i := fun h ↦ hu_icc (h ▸ hi_icc)
      have hvi : v ≠ i := fun h ↦ hv_icc (h ▸ hi_icc)
      set S₁ : Finset (Fin n) := {i, u, v}
      set S₂ : Finset (Fin n) := {j, u, v}
      have hS₁_linkH : S₁ ∈ link (familyH n 4 3) ⟨0, hn0⟩ := by
        rw [link_familyH (by omega) (by omega) (by omega), mem_filter, mem_powersetCard,
          subset_erase]
        refine ⟨⟨⟨subset_univ _, ?_⟩,
          by rw [card_insert_of_notMem (by simp [hui.symm, hvi.symm]), card_pair huv]⟩,
          fun hdisj ↦ Finset.disjoint_left.mp hdisj (mem_insert_self _ _) hi_icc⟩
        simp only [S₁, mem_insert, mem_singleton, not_or]
        exact ⟨h0i, fun h ↦ zero_notMem_finIcc (by omega) hn0 (h ▸ hu5),
          fun h ↦ zero_notMem_finIcc (by omega) hn0 (h ▸ hv5)⟩
      have hS_or : S₁ ∈ link ℱ ⟨0, hn0⟩ ∨ S₂ ∈ link ℱ ⟨0, hn0⟩ := by
        rw [← hlink_sh, Finset.mem_coordShift] at hS₁_linkH
        rcases hS₁_linkH with ⟨h1, _⟩ | ⟨_, _, _, h2⟩
        · exact Or.inl h1
        · have her : insert j (S₁.erase i) = S₂ := by
            rw [show S₁ = insert i {u, v} from rfl, erase_insert (by simp [hui.symm, hvi.symm])]
          exact Or.inr (her ▸ h2)
      have hcross := crossIntersecting_link_avoid hint ⟨0, hn0⟩
      rcases hS_or with hS₁ | hS₂
      · refine hcross hS₁ hA (Finset.disjoint_left.mpr fun z hzS hzA ↦ ?_)
        simp only [S₁, mem_insert, mem_singleton] at hzS
        rcases hzS with rfl | rfl | rfl
        · exact hiA hzA
        · rw [hA_eq, mem_insert, mem_erase, hB_eq, mem_insert] at hzA
          rcases hzA with h | ⟨_, h | h⟩
          · exact hunot (by simp [h])
          · exact hunot (by simp [h])
          · exact hu_icc h
        · rw [hA_eq, mem_insert, mem_erase, hB_eq, mem_insert] at hzA
          rcases hzA with h | ⟨_, h | h⟩
          · exact hvnot (by simp [h])
          · exact hvnot (by simp [h])
          · exact hv_icc h
      · refine hcross hS₂ hM₁_av (Finset.disjoint_left.mpr fun z hzS hzM ↦ ?_)
        simp only [S₂, mem_insert, mem_singleton] at hzS
        rcases hzS with rfl | rfl | rfl
        · exact hjM₁ hzM
        · rcases mem_insert.mp (hM₁_eq ▸ hzM) with h | h
          · exact hunot (by simp [h])
          · exact hu_icc h
        · rcases mem_insert.mp (hM₁_eq ▸ hzM) with h | h
          · exact hvnot (by simp [h])
          · exact hv_icc h
    exact hfinish (eq_of_subset_of_card_le
      (hav_sh ▸ subset_coordShift_of_forall_mem Subset.rfl hall_i) hav_card.ge)

/-- Existence of a prefix-shifted family `𝒢` preserving size, `avoid 0` size, uniformity,
intersection, and a common-intersection subfamily `ℳ ⊆ avoid ℱ 0`, together with reverse-shift
stability when `k = 4`, `t = 3`, `n > 8`, `commonInter n ℳ = [2, 4]`, and `𝒢 = ℋ_3`. -/
lemma exists_shiftedOnPrefix {n k t : ℕ} (hn : 0 < n) {ℱ ℳ : Finset (Finset (Fin n))}
    (hsz : (ℱ : Set (Finset (Fin n))).Sized k)
    (hint : (ℱ : Set (Finset (Fin n))).Intersecting)
    (hℳ : ℳ ⊆ avoid ℱ ⟨0, hn⟩)
    (hℳ_ci : ∀ M ∈ ℳ, finIcc n 2 (t + 1) ⊆ M) :
    ∃ 𝒢 : Finset (Finset (Fin n)),
      #𝒢 = #ℱ ∧
      #(avoid 𝒢 ⟨0, hn⟩) = #(avoid ℱ ⟨0, hn⟩) ∧
      (𝒢 : Set (Finset (Fin n))).Sized k ∧
      (𝒢 : Set (Finset (Fin n))).Intersecting ∧
      ℳ ⊆ avoid 𝒢 ⟨0, hn⟩ ∧
      IsShiftedOnPrefix n t 𝒢 ∧
      (k = 4 → t = 3 → 2 * 4 < n → commonInter n ℳ = finIcc n 2 4 →
        𝒢 = familyH n 4 3 → ℱ = familyH n 4 3) := by
  induction hm : familyCoordSum ℱ using Nat.strong_induction_on generalizing ℱ with
  | ind m ih =>
    by_cases hsh : IsShiftedOnPrefix n t ℱ
    · exact ⟨ℱ, rfl, rfl, hsz, hint, hℳ, hsh, fun _ _ _ _ h ↦ h⟩
    · rw [isShiftedOnPrefix_iff] at hsh; push Not at hsh
      obtain ⟨i, j, hi1, hit, hij, hne⟩ := hsh
      have h0i := zero_ne_of_pos hn i hi1
      have h0j := zero_ne_of_pos hn j (by have : i.val < j.val := hij; omega)
      have hℳ' : ℳ ⊆ avoid (Finset.coordShift i j ℱ) ⟨0, hn⟩ := by
        rw [avoid_coordShift_of_ne h0i h0j]
        exact subset_coordShift_of_forall_mem hℳ fun M hM ↦ hℳ_ci M hM (by rw [mem_finIcc]; omega)
      obtain ⟨𝒢, hcard, hav, hszG, hintG, hℳG, hshG, hrev⟩ :=
        ih _ (hm ▸ familyCoordSum_coordShift_lt hij hne)
          hsz.coordShift (hint.coordShift (ne_of_lt hij)) hℳ' rfl
      refine ⟨𝒢, hcard.trans (Finset.card_coordShift i j ℱ),
        hav.trans (card_avoid_coordShift_of_ne h0i h0j ℱ), hszG, hintG, hℳG, hshG, ?_⟩
      intro hk4 ht3 hn8 hci hG
      have hsh' := hrev hk4 ht3 hn8 hci hG
      subst hk4 ht3
      exact eq_familyH_three_of_coordShift_eq hn8 hi1 hit hij hsz hint hℳ hci hsh'

/-! ### 2. Shadow inclusion on shifted slices (`eqcard`) -/

/-- For a prefix-shifted family `ℱ`, the shadow of `slice n ℱ S i` is contained in
`slice n ℱ (insert ⟨i - 1, _⟩ S) i`. -/
lemma shadow_slice_subset_slice_insert {n t i : ℕ} (hi2 : 2 ≤ i) (hit : i ≤ t + 1) (hin : i ≤ n)
    {ℱ : Finset (Finset (Fin n))} (hsh : IsShiftedOnPrefix n t ℱ)
    {S : Finset (Fin n)} (hS : S ⊆ finIcc n 2 (i - 1)) :
    ∂ (slice n ℱ S i) ⊆ slice n ℱ (insert ⟨i - 1, by omega⟩ S) i := by
  intro F' hF'
  obtain ⟨j, hjF', hj_mem⟩ := Finset.mem_shadow_iff_insert_mem.mp hF'
  obtain ⟨hsub, hU⟩ := mem_slice.mp hj_mem
  let p : Fin n := ⟨i - 1, by omega⟩
  have hj_icc : j ∈ finIcc n (i + 1) n := hsub (mem_insert_self j F')
  have hpj : p < j := by
    rw [mem_finIcc] at hj_icc; exact Fin.lt_def.mpr (by dsimp [p]; omega)
  have hp_not_ins : p ∉ insert j F' := fun hp ↦ by
    have := hsub hp; rw [mem_finIcc] at this; dsimp [p] at this; omega
  have hp_not_S : p ∉ S := fun hp ↦ by
    have := hS hp; rw [mem_finIcc] at this; dsimp [p] at this; omega
  have hj_not_S : j ∉ S := fun hjS ↦ by
    have h1 := hS hjS; rw [mem_finIcc] at h1 hj_icc; omega
  have hmem' : insert p ((insert j F' ∪ S).erase j) ∈ ℱ :=
    coordShift_mem_of_eq
      ((isShiftedOnPrefix_iff.mp hsh) p j (by dsimp [p]; omega) (by dsimp [p]; omega) hpj)
      hU (by rw [mem_union, not_or]; exact ⟨hp_not_ins, hp_not_S⟩)
      (mem_union_left S (mem_insert_self j F'))
  have heq : insert p ((insert j F' ∪ S).erase j) = F' ∪ insert p S := by
    ext x; simp only [mem_insert, mem_erase, mem_union]
    constructor
    · rintro (rfl | ⟨hne, (rfl | hxF') | hxS⟩)
      · exact Or.inr (Or.inl rfl)
      · exact (hne rfl).elim
      · exact Or.inl hxF'
      · exact Or.inr (Or.inr hxS)
    · rintro (hxF' | rfl | hxS)
      · exact Or.inr ⟨fun h ↦ hjF' (h ▸ hxF'), Or.inl (Or.inr hxF')⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨fun h ↦ hj_not_S (h ▸ hxS), Or.inr hxS⟩
  exact mem_slice.mpr ⟨(subset_insert j F').trans hsub, heq ▸ hmem'⟩

/-- Cardinality inequality `#(∂ (slice n ℱ S i)) ≤ #(slice n ℱ (insert ⟨i - 1, _⟩ S) i)`. -/
lemma card_shadow_slice_le {n t i : ℕ} (hi2 : 2 ≤ i) (hit : i ≤ t + 1) (hin : i ≤ n)
    {ℱ : Finset (Finset (Fin n))} (hsh : IsShiftedOnPrefix n t ℱ)
    {S : Finset (Fin n)} (hS : S ⊆ finIcc n 2 (i - 1)) :
    #(∂ (slice n ℱ S i)) ≤ #(slice n ℱ (insert ⟨i - 1, by omega⟩ S) i) :=
  card_le_card (shadow_slice_subset_slice_insert hi2 hit hin hsh hS)

/-! ### 3. Proposition 2.3 (`eqcard2`) -/

/-- For `k ≥ 4`, `2k < n`, `t ≥ 3`, `i ∈ {2, 3, 4}`, and a prefix-shifted `k`-uniform family `ℱ`
with `#(avoid ℱ 0) ≤ (n - 4).choose (k - 3)`, the slice `slice n (avoid ℱ 0) [2, i - 1] i` has
size at most `(n - 5).choose (k - 3)`. -/
theorem prop_slice_card_le {n k t i : ℕ} (hk : 4 ≤ k) (h2k : 2 * k < n) (ht : 3 ≤ t)
    (hi2 : 2 ≤ i) (hi4 : i ≤ 4) {ℱ : Finset (Finset (Fin n))}
    (hsz : (ℱ : Set (Finset (Fin n))).Sized k) (hsh : IsShiftedOnPrefix n t ℱ)
    (hav : #(avoid ℱ ⟨0, by omega⟩) ≤ (n - 4).choose (k - 3)) :
    #(slice n (avoid ℱ ⟨0, by omega⟩) (finIcc n 2 (i - 1)) i) ≤ (n - 5).choose (k - 3) := by
  have hn0 : 0 < n := by omega
  set ℬ := avoid ℱ ⟨0, hn0⟩
  set S := finIcc n 2 (i - 1)
  set S' := finIcc n 2 i
  set 𝒦 := slice n ℬ S i
  set 𝒦' := slice n ℬ S' i
  let p : Fin n := ⟨i - 1, by omega⟩
  have hS'_eq : insert p S = S' := by
    have := finIcc_insert_succ (n := n) (a := 2) (b := i - 1) (by omega) (by omega)
    simpa [p, S, S', show i - 1 + 1 = i by omega] using this
  have hsh_ℬ : IsShiftedOnPrefix n t ℬ := by
    rw [isShiftedOnPrefix_iff]; intro a b ha1 hat hab
    rw [← avoid_coordShift_of_ne (zero_ne_of_pos hn0 a ha1)
      (zero_ne_of_pos hn0 b (by have : a.val < b.val := hab; omega)),
      (isShiftedOnPrefix_iff.mp hsh) a b ha1 hat hab]
  have hshad_le : #(∂ 𝒦) ≤ #𝒦' := by
    rw [show 𝒦' = slice n ℬ (insert p S) i by rw [hS'_eq]]
    exact card_shadow_slice_le hi2 (by omega) (by omega) hsh_ℬ Subset.rfl
  have hsum_le : #𝒦 + #𝒦' ≤ #ℬ := by
    have hinj : ∀ T ⊆ S', Set.InjOn (· ∪ T) (slice n ℬ T i) := fun T hT F₁ hF₁ F₂ hF₂ hEq ↦ by
      have hd₁ : Disjoint F₁ T := (disjoint_finIcc_of_lt (by omega : i < i + 1)).symm.mono
        (mem_slice.mp (mem_coe.mp hF₁)).1 hT
      have hd₂ : Disjoint F₂ T := (disjoint_finIcc_of_lt (by omega : i < i + 1)).symm.mono
        (mem_slice.mp (mem_coe.mp hF₂)).1 hT
      simpa [union_sdiff_cancel_right hd₁, union_sdiff_cancel_right hd₂] using congrArg (· \ T) hEq
    have hsub₁ : 𝒦.image (· ∪ S) ⊆ ℬ := fun _ hA ↦
      let ⟨_, hF, hEq⟩ := mem_image.mp hA; hEq ▸ (mem_slice.mp hF).2
    have hsub₂ : 𝒦'.image (· ∪ S') ⊆ ℬ := fun _ hA ↦
      let ⟨_, hF, hEq⟩ := mem_image.mp hA; hEq ▸ (mem_slice.mp hF).2
    have hdisj : Disjoint (𝒦.image (· ∪ S)) (𝒦'.image (· ∪ S')) := by
      rw [Finset.disjoint_left]; intro _ hA₁ hA₂
      obtain ⟨F₁, hF₁, rfl⟩ := mem_image.mp hA₁
      obtain ⟨F₂, _, hEq⟩ := mem_image.mp hA₂
      have hp_in : p ∈ F₁ ∪ S := hEq ▸ mem_union_right F₂ (by rw [mem_finIcc]; dsimp [p]; omega)
      rcases mem_union.mp hp_in with hpF₁ | hpS
      · have := (mem_slice.mp hF₁).1 hpF₁; rw [mem_finIcc] at this; dsimp [p] at this; omega
      · rw [mem_finIcc] at hpS; dsimp [p] at hpS; omega
    calc #𝒦 + #𝒦' = #(𝒦.image (· ∪ S)) + #(𝒦'.image (· ∪ S')) := by
          rw [card_image_of_injOn (hinj S (finIcc_subset_finIcc le_rfl (by omega))),
            card_image_of_injOn (hinj S' Subset.rfl)]
      _ = #(𝒦.image (· ∪ S) ∪ 𝒦'.image (· ∪ S')) := (card_union_of_disjoint hdisj).symm
      _ ≤ #ℬ := card_le_card (union_subset hsub₁ hsub₂)
  set m : ℕ := k - i + 2
  have h𝒦_sz : (𝒦 : Set (Finset (Fin n))).Sized m := by
    intro F hF
    obtain ⟨hFsub, hFU⟩ := mem_slice.mp (mem_coe.mp hF)
    have hdisj : Disjoint F S :=
      (disjoint_finIcc_of_lt (by omega : i - 1 < i + 1)).symm.mono_left hFsub
    have hcardU : #(F ∪ S) = k := hsz (mem_avoid.mp hFU).1
    rw [card_union_of_disjoint hdisj, card_finIcc (by omega) (by omega) (by omega)] at hcardU
    omega
  by_contra hgt; push Not at hgt
  set c : ℕ := (n - 5).choose (k - 3)
  have hc_pos : 0 < c := Nat.choose_pos (by omega)
  have hpas : (n - 4).choose (k - 3) = (n - 5).choose (k - 4) + (n - 5).choose (k - 3) := by
    have := Nat.choose_succ_succ (n - 5) (k - 4)
    rwa [Nat.succ_eq_add_one, Nat.succ_eq_add_one,
      show n - 5 + 1 = n - 4 by omega, show k - 4 + 1 = k - 3 by omega] at this
  obtain ⟨x, hx_ge, hx_eq⟩ := Ring.exists_choose_real_eq (r := m) (by omega) (Nat.cast_nonneg c)
  have hxm : (m : ℝ) ≤ x := by
    by_contra hlt; push Not at hlt
    have hmono := Ring.strictMonoOn_choose_real (r := m) (by omega) hx_ge
      (Set.mem_Ici.mpr (by exact_mod_cast (by omega : m - 1 ≤ m))) hlt
    have hm1 : Ring.choose (m : ℝ) m = 1 := by
      simpa using (Ring.choose_real_eq_natCast_iff (r := m) (t := m) (s := (m : ℝ))
        (by omega) le_rfl (by exact_mod_cast (by omega : m - 1 ≤ m))).mpr rfl
    dsimp only at hmono
    rw [hx_eq, hm1] at hmono
    have : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc_pos
    linarith
  have hx_lt : x < ((n - 4 : ℕ) : ℝ) := by
    have hc_lt : c < (n - 4).choose m := by
      have hpos4 : 0 < (n - 5).choose (k - 4) := Nat.choose_pos (by omega)
      have hle_m := choose_le_choose_of_add_le (m := n - 4) (a := k - 3) (b := m)
        (by omega) (by omega)
      omega
    have hnat : Ring.choose ((n - 4 : ℕ) : ℝ) m = ((n - 4).choose m : ℝ) :=
      (Ring.choose_real_eq_natCast_iff (r := m) (t := n - 4) (s := ((n - 4 : ℕ) : ℝ))
        (by omega) (by omega) (by exact_mod_cast (by omega : m - 1 ≤ n - 4))).mpr rfl
    by_contra hle; push Not at hle
    have h1 : ((n - 4).choose m : ℝ) ≤ (c : ℝ) := by
      rw [← hnat, ← hx_eq]
      rcases eq_or_lt_of_le hle with heq | hlt'
      · rw [heq]
      · exact (Ring.strictMonoOn_choose_real (r := m) (by omega)
          (Set.mem_Ici.mpr (by exact_mod_cast (by omega : m - 1 ≤ n - 4))) hx_ge hlt').le
    have h2 : (c : ℝ) < ((n - 4).choose m : ℝ) := by exact_mod_cast hc_lt
    linarith
  have hlov : Ring.choose x (m - 1) ≤ (#(∂ 𝒦) : ℝ) :=
    Finset.choose_pred_le_card_shadow (by omega) hxm h𝒦_sz
      (by rw [hx_eq]; exact_mod_cast hgt.le)
  have hrec : (m : ℝ) * (c : ℝ) = (x - ((m - 1 : ℕ) : ℝ)) * Ring.choose x (m - 1) := by
    have h := Ring.choose_real_sub_one_add_one x (m - 1)
    have hm_cast : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast (by omega : m - 1 + 1 = m)
    rwa [hm_cast, show m - 1 + 1 = m by omega, hx_eq] at h
  have habs : c * (k - 3) = (n - 5).choose (k - 4) * (n - k - 1) := by
    have h := Nat.choose_succ_right_eq (n - 5) (k - 4)
    rwa [show k - 4 + 1 = k - 3 by omega, show n - 5 - (k - 4) = n - k - 1 by omega] at h
  have hshad_gt_real : ((n - 5).choose (k - 4) : ℝ) < Ring.choose x (m - 1) := by
    have hnonneg : 0 ≤ Ring.choose x (m - 1) := Ring.choose_real_nonneg_of_sub_one_le
      (le_trans (by exact_mod_cast (by omega : m - 1 - 1 ≤ m - 1)) hx_ge)
    have hdiff_le : x - ((m - 1 : ℕ) : ℝ) ≤ ((n - k - 1 : ℕ) : ℝ) := by
      have hcast : ((n - 4 : ℕ) : ℝ) ≤ (((n - k - 1) + (m - 1) : ℕ) : ℝ) := by
        exact_mod_cast (by omega : n - 4 ≤ (n - k - 1) + (m - 1))
      push_cast at hcast; linarith
    have habs_r : ((n - 5).choose (k - 4) : ℝ) * ((n - k - 1 : ℕ) : ℝ) =
        (c : ℝ) * ((k - 3 : ℕ) : ℝ) := by exact_mod_cast habs.symm
    have hmul_lt : ((n - 5).choose (k - 4) : ℝ) * ((n - k - 1 : ℕ) : ℝ) <
        ((n - k - 1 : ℕ) : ℝ) * Ring.choose x (m - 1) :=
      calc ((n - 5).choose (k - 4) : ℝ) * ((n - k - 1 : ℕ) : ℝ)
          = (c : ℝ) * ((k - 3 : ℕ) : ℝ) := habs_r
        _ < (c : ℝ) * (m : ℝ) :=
            mul_lt_mul_of_pos_left (by exact_mod_cast (by omega : k - 3 < m))
              (by exact_mod_cast hc_pos)
        _ = (x - ((m - 1 : ℕ) : ℝ)) * Ring.choose x (m - 1) := by rw [mul_comm, hrec]
        _ ≤ ((n - k - 1 : ℕ) : ℝ) * Ring.choose x (m - 1) :=
            mul_le_mul_of_nonneg_right hdiff_le hnonneg
    have hnk_pos : (0 : ℝ) < ((n - k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - k - 1)
    nlinarith
  have hshad_gt : (n - 5).choose (k - 4) < #(∂ 𝒦) := by
    exact_mod_cast hshad_gt_real.trans_le hlov
  omega

/-! ### 4. Shift-continuity of common intersections and minimal subfamily existence -/

/-- A single coordinate shift increases the cardinality of the common intersection by at most `1`.
-/
lemma card_commonInter_coordShift_le_add_one {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (ℬ : Finset (Finset (Fin n))) :
    #(commonInter n (Finset.coordShift i j ℬ)) ≤ #(commonInter n ℬ) + 1 := by
  have hsub : commonInter n (Finset.coordShift i j ℬ) ⊆ insert i (commonInter n ℬ) := by
    intro x hx
    by_cases hxi : x = i
    · subst hxi; exact mem_insert_self x _
    · refine mem_insert_of_mem (mem_commonInter.mpr fun B hB ↦ ?_)
      by_contra hxB
      by_cases hBsh : B ∈ Finset.coordShift i j ℬ
      · exact hxB (mem_commonInter.mp hx B hBsh)
      · have hjB_and : i ∉ B ∧ j ∈ B ∧ insert i (B.erase j) ∉ ℬ := by
          by_contra h; push Not at h
          exact hBsh (Finset.mem_coordShift.mpr (Or.inl ⟨hB, fun hi hj ↦ h hi hj⟩))
        obtain ⟨hiB, hjB, hfn⟩ := hjB_and
        have hB'_mem : insert i (B.erase j) ∈ Finset.coordShift i j ℬ := by
          rw [Finset.mem_coordShift]; right
          refine ⟨hfn, mem_insert_self _ _, by simp [hij.symm], ?_⟩
          rwa [erase_insert (fun h ↦ hiB (mem_of_mem_erase h)), insert_erase hjB]
        rcases mem_insert.mp (mem_commonInter.mp hx _ hB'_mem) with rfl | hx_er
        · exact hxi rfl
        · exact hxB (mem_of_mem_erase hx_er)
  exact (card_le_card hsub).trans (card_insert_le _ _)

/-- Repeated left-shifting on `[2, n]` produces a family `𝒢` preserving `#ℱ`, `#(avoid ℱ 0)`,
`k`-uniformity, and the intersecting property while satisfying `IsShiftedAwayFromZero n 𝒢`. -/
lemma exists_shiftedAwayFromZero {n k : ℕ} (hn : 0 < n) {ℱ : Finset (Finset (Fin n))}
    (hsz : (ℱ : Set (Finset (Fin n))).Sized k)
    (hint : (ℱ : Set (Finset (Fin n))).Intersecting) :
    ∃ 𝒢 : Finset (Finset (Fin n)),
      #𝒢 = #ℱ ∧
      #(avoid 𝒢 ⟨0, hn⟩) = #(avoid ℱ ⟨0, hn⟩) ∧
      (𝒢 : Set (Finset (Fin n))).Sized k ∧
      (𝒢 : Set (Finset (Fin n))).Intersecting ∧
      IsShiftedAwayFromZero n 𝒢 := by
  induction hm : familyCoordSum ℱ using Nat.strong_induction_on generalizing ℱ with
  | ind m ih =>
    by_cases hsh : IsShiftedAwayFromZero n ℱ
    · exact ⟨ℱ, rfl, rfl, hsz, hint, hsh⟩
    · rw [isShiftedAwayFromZero_iff] at hsh
      push Not at hsh
      obtain ⟨i, j, hi1, hij, hne⟩ := hsh
      have h0i := zero_ne_of_pos hn i hi1
      have h0j := zero_ne_of_pos hn j (by
        have hlt : i.val < j.val := hij
        omega)
      obtain ⟨𝒢, hcard, hav, hszG, hintG, hshG⟩ :=
        ih _ (hm ▸ familyCoordSum_coordShift_lt hij hne)
          hsz.coordShift (hint.coordShift (ne_of_lt hij)) rfl
      exact ⟨𝒢, hcard.trans (Finset.card_coordShift i j ℱ),
        hav.trans (card_avoid_coordShift_of_ne h0i h0j ℱ), hszG, hintG, hshG⟩

/-- If `#(commonInter n (avoid ℱ 0)) ≤ t` with `3 ≤ t ≤ k - 1`, then by shifting on `[2, n]` we
obtain a `k`-uniform intersecting family `𝒢` preserving `#ℱ` and `#(avoid ℱ 0)` such that
`avoid 𝒢 0` contains a minimal common-intersection subfamily `ℳ` with `#(commonInter n ℳ) = t`. -/
theorem exists_shifted_with_minimal_commonInter {n k t : ℕ} (hk : 4 ≤ k) (h2k : 2 * k < n)
    (ht3 : 3 ≤ t) (htk : t ≤ k - 1) {ℱ : Finset (Finset (Fin n))}
    (hsz : (ℱ : Set (Finset (Fin n))).Sized k)
    (hint : (ℱ : Set (Finset (Fin n))).Intersecting)
    (hci : #(commonInter n (avoid ℱ ⟨0, by omega⟩)) ≤ t) :
    ∃ 𝒢 : Finset (Finset (Fin n)),
      #𝒢 = #ℱ ∧
      #(avoid 𝒢 ⟨0, by omega⟩) = #(avoid ℱ ⟨0, by omega⟩) ∧
      (𝒢 : Set (Finset (Fin n))).Sized k ∧
      (𝒢 : Set (Finset (Fin n))).Intersecting ∧
      ∃ ℳ ⊆ avoid 𝒢 ⟨0, by omega⟩, IsMinimalCommonInter n ℳ ∧ #(commonInter n ℳ) = t := by
  have hn0 : 0 < n := by omega
  induction hm : familyCoordSum ℱ using Nat.strong_induction_on generalizing ℱ with
  | ind m ih =>
    rcases eq_or_lt_of_le hci with hEq | hlt
    · obtain ⟨ℳ, hℳsub, hℳci, hℳmin⟩ :=
        exists_subset_isMinimalCommonInter n (avoid ℱ ⟨0, hn0⟩)
      exact ⟨ℱ, rfl, rfl, hsz, hint, ℳ, hℳsub, hℳmin, by rw [hℳci, hEq]⟩
    · by_cases hsh : IsShiftedAwayFromZero n ℱ
      · refine ⟨ℱ, rfl, rfl, hsz, hint, ?_⟩
        set ℬ := avoid ℱ ⟨0, hn0⟩
        set r := #(commonInter n ℬ)
        have hℬ_sz : (ℬ : Set (Finset (Fin n))).Sized k := sized_avoid hsz ⟨0, hn0⟩
        have hℬ_ne : ℬ.Nonempty := nonempty_of_card_commonInter_lt (k := k) (by omega) (by omega)
        have hℬ_sh : IsShiftedAwayFromZero n ℬ := by
          rw [isShiftedAwayFromZero_iff]; intro a b ha1 hab
          rw [← avoid_coordShift_of_ne (zero_ne_of_pos hn0 a ha1)
            (zero_ne_of_pos hn0 b (by have : a.val < b.val := hab; omega)),
            (isShiftedAwayFromZero_iff.mp hsh) a b ha1 hab]
        have hci_down : ∀ x ∈ commonInter n ℬ, ∀ y : Fin n, 1 ≤ y.val → y < x →
            y ∈ commonInter n ℬ := fun x hx y hy1 hyx ↦ mem_commonInter.mpr fun B hB ↦ by
          by_contra hyB
          have hB' := coordShift_mem_of_eq ((isShiftedAwayFromZero_iff.mp hℬ_sh) y x hy1 hyx)
            hB hyB (mem_commonInter.mp hx B hB)
          rcases mem_insert.mp (mem_commonInter.mp hx _ hB') with hxy | hx_er
          · exact ne_of_gt hyx hxy
          · exact (mem_erase.mp hx_er).1 rfl
        have hci_eq : commonInter n ℬ = finIcc n 2 (r + 1) := by
          refine eq_of_subset_of_card_le (fun x hx ↦ ?_)
            (by rw [card_finIcc (by omega) (by omega) (by omega)]; omega)
          obtain ⟨B₀, hB₀⟩ := hℬ_ne
          have hx1 : 1 ≤ x.val := by
            by_contra h0
            have hx0 : x = ⟨0, hn0⟩ := Fin.ext (by dsimp; omega)
            exact (mem_avoid.mp hB₀).2 (hx0 ▸ mem_commonInter.mp hx B₀ hB₀)
          rw [mem_finIcc]; refine ⟨by omega, ?_⟩; by_contra hxgt
          have hle_all : finIcc n 2 (r + 2) ⊆ commonInter n ℬ := fun z hz ↦ by
            rw [mem_finIcc] at hz
            rcases eq_or_lt_of_le (by omega : z.val ≤ x.val) with heq | hltz
            · exact Fin.ext heq ▸ hx
            · exact hci_down x hx z (by omega) (Fin.lt_def.mpr hltz)
          have hcard_le := card_le_card hle_all
          rw [card_finIcc (by omega) (by omega) (by omega)] at hcard_le; omega
        set C : Finset (Fin n) := finIcc n 2 (k + 2)
        have hC_card : #C = k + 1 := by rw [card_finIcc (by omega) (by omega) (by omega)]; omega
        let p : Fin n := ⟨r + 1, by omega⟩
        have hB₀_ex : ∃ B ∈ ℬ, p ∉ B := by
          by_contra h; push Not at h
          have : p ∈ finIcc n 2 (r + 1) := hci_eq ▸ mem_commonInter.mpr h
          rw [mem_finIcc] at this; dsimp [p] at this; omega
        have hFp_mem : C.erase p ∈ ℬ := by
          have hshift_down : ∀ s : ℕ, ∀ B ∈ ℬ, p ∉ B → coordSum B = s → C.erase p ∈ ℬ := by
            intro s
            induction s using Nat.strong_induction_on with
            | ind s ihs =>
              intro B hB hpB hsum
              by_cases hEq : B = C.erase p
              · exact hEq ▸ hB
              · have hpC : p ∈ C := by rw [mem_finIcc]; dsimp [p]; omega
                have hCp_card : #(C.erase p) = k := by rw [card_erase_of_mem hpC, hC_card]; omega
                have hB_card : #B = k := hℬ_sz hB
                obtain ⟨u, huCp, huB⟩ := not_subset.mp fun hsub ↦
                  hEq (eq_of_subset_of_card_le hsub (by omega)).symm
                obtain ⟨v, hvB, hvCp⟩ := not_subset.mp fun hsub ↦
                  hEq (eq_of_subset_of_card_le hsub (by omega))
                have huC : u ∈ C := mem_of_mem_erase huCp
                have hup : u ≠ p := (mem_erase.mp huCp).1
                have hvC : v ∉ C := fun h ↦ hvCp (mem_erase.mpr ⟨fun hp ↦ hpB (hp ▸ hvB), h⟩)
                have hv1 : 1 ≤ v.val := by
                  by_contra h0
                  have hv0 : v = ⟨0, hn0⟩ := Fin.ext (by dsimp; omega)
                  exact (mem_avoid.mp hB).2 (hv0 ▸ hvB)
                have huv : u < v := by
                  rw [mem_finIcc] at huC hvC; have := v.isLt; exact Fin.lt_def.mpr (by omega)
                have hu1 : 1 ≤ u.val := by rw [mem_finIcc] at huC; omega
                have hB'_mem := coordShift_mem_of_eq
                  ((isShiftedAwayFromZero_iff.mp hℬ_sh) u v hu1 huv) hB huB hvB
                have hpB' : p ∉ insert u (B.erase v) := by
                  simp only [mem_insert, mem_erase, not_or]
                  exact ⟨hup.symm, fun h ↦ hpB h.2⟩
                exact ihs _ (hsum ▸ coordSum_insert_erase_lt huv huB hvB) _ hB'_mem hpB' rfl
          obtain ⟨B₀, hB₀, hpB₀⟩ := hB₀_ex
          exact hshift_down _ B₀ hB₀ hpB₀ rfl
        have hFq_mem : ∀ q ∈ C, p ≤ q → C.erase q ∈ ℬ := fun q hqC hpq ↦ by
          rcases eq_or_lt_of_le hpq with rfl | hltq
          · exact hFp_mem
          · have hmem' := coordShift_mem_of_eq
              ((isShiftedAwayFromZero_iff.mp hℬ_sh) p q (by dsimp [p]; omega) hltq)
              hFp_mem (notMem_erase p C) (mem_erase.mpr ⟨ne_of_gt hltq, hqC⟩)
            have heq : insert p ((C.erase p).erase q) = C.erase q := by
              rw [Finset.erase_right_comm, insert_erase (mem_erase.mpr ⟨ne_of_lt hltq,
                by rw [mem_finIcc]; dsimp [p]; omega⟩)]
            rwa [heq] at hmem'
        set I : Finset (Fin n) := finIcc n (r + 2) (r + 1 + (k + 1 - t))
        have hIC : I ⊆ C := finIcc_subset_finIcc (by omega) (by omega)
        have hIcard : #I = k + 1 - t := by
          rw [card_finIcc (by omega) (by omega) (by omega)]; omega
        have hIne : I.Nonempty := card_pos.mp (by omega)
        set ℳ : Finset (Finset (Fin n)) := I.image fun x ↦ C.erase x
        have hℳ_sub : ℳ ⊆ ℬ := fun _ hM ↦ by
          obtain ⟨x, hxI, rfl⟩ := mem_image.mp hM
          exact hFq_mem x (hIC hxI) (Fin.le_def.mpr (by rw [mem_finIcc] at hxI; dsimp [p]; omega))
        have hℳ_ci : commonInter n ℳ = C \ I := by
          ext y
          simp only [mem_commonInter, mem_sdiff, ℳ, mem_image, forall_exists_index, and_imp,
            forall_apply_eq_imp_iff₂]
          constructor
          · intro hy
            obtain ⟨x₀, hx₀⟩ := hIne
            exact ⟨mem_of_mem_erase (hy x₀ hx₀), fun hyI ↦ (mem_erase.mp (hy y hyI)).1 rfl⟩
          · rintro ⟨hyC, hyI⟩ x hxI
            exact mem_erase.mpr ⟨fun h ↦ hyI (h ▸ hxI), hyC⟩
        have hℳ_min : IsMinimalCommonInter n ℳ := by
          rw [isMinimalCommonInter_iff]; intro M' hM'
          obtain ⟨x, hxI, rfl⟩ := mem_image.mp hM'
          have hx_er : x ∈ commonInter n (ℳ.erase (C.erase x)) := mem_commonInter.mpr fun M hM ↦ by
            obtain ⟨hne, hMℳ⟩ := mem_erase.mp hM
            obtain ⟨y, hyI, rfl⟩ := mem_image.mp hMℳ
            exact mem_erase.mpr ⟨fun h ↦ hne (congrArg _ h.symm), hIC hxI⟩
          have hx_not : x ∉ commonInter n ℳ := by rw [hℳ_ci, mem_sdiff]; exact fun h ↦ h.2 hxI
          exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨commonInter_anti (erase_subset _ _), fun hEq ↦ hx_not (hEq ▸ hx_er)⟩)
        exact ⟨ℳ, hℳ_sub, hℳ_min, by rw [hℳ_ci, card_sdiff_of_subset hIC, hC_card, hIcard]; omega⟩
      · rw [isShiftedAwayFromZero_iff] at hsh; push Not at hsh
        obtain ⟨i, j, hi1, hij, hne⟩ := hsh
        have h0i := zero_ne_of_pos hn0 i hi1
        have h0j := zero_ne_of_pos hn0 j (by have : i.val < j.val := hij; omega)
        have hci' : #(commonInter n (avoid (Finset.coordShift i j ℱ) ⟨0, hn0⟩)) ≤ t := by
          rw [avoid_coordShift_of_ne h0i h0j]
          exact (card_commonInter_coordShift_le_add_one (ne_of_lt hij) _).trans (by omega)
        obtain ⟨𝒢, hcard, hav, hszG, hintG, ℳ, hℳsub, hℳmin, hℳci⟩ :=
          ih _ (hm ▸ familyCoordSum_coordShift_lt hij hne)
            hsz.coordShift (hint.coordShift (ne_of_lt hij)) hci' rfl
        exact ⟨𝒢, hcard.trans (Finset.card_coordShift i j ℱ),
          hav.trans (card_avoid_coordShift_of_ne h0i h0j ℱ), hszG, hintG, ℳ, hℳsub, hℳmin, hℳci⟩

end

end Papers.arxiv_2412_07974
