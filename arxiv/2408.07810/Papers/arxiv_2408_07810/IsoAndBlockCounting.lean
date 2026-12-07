module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ethan Partida, "Shifted and Threshold
   Matroids", arXiv:2408.07810 (v2), https://arxiv.org/abs/2408.07810v2, DOI:
   https://doi.org/10.1016/j.dam.2025.08.038. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Matroid.ShiftedDuality
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Nat.Choose.Basic
public import Papers.arxiv_2408_07810.BlockDecomposition

import Mathlib.Tactic.FinCases
import Papers.arxiv_2408_07810.GapAndColoopShifts

/-!
# Shifted Matroid Isomorphism Uniqueness, Block-Gap Counting, and Asymptotic Threshold Density

Formalizes Section 6.1 (and Theorem A) of Ethan Partida, *Shifted and threshold
matroids* (`arXiv:2408.07810v2`, `submission.tex`, lines 744–801),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2408_07810.lowerSchubertMatroid_isIso_iff_eq`
- `Papers.arxiv_2408_07810.existsUnique_lowerSchubertMatroid_iso_of_isShifted`
- `Papers.arxiv_2408_07810.card_shifted_isoClasses`
- `Papers.arxiv_2408_07810.IsThresholdCase1`, `IsThresholdCase2`, `IsThresholdCase3a`,
  `IsThresholdCase3b`, `IsThresholdCase3c`, `IsThresholdCase4a`, `IsThresholdCase4b`,
  `Papers.arxiv_2408_07810.IsThresholdBlockPattern`
- `Papers.arxiv_2408_07810.isThresholdBlockPattern_iff_reducedColoopShift`
- `Papers.arxiv_2408_07810.pascal_threshold_enumeration_identity`
- `Papers.arxiv_2408_07810.card_isThresholdBlockPattern`
- `Papers.arxiv_2408_07810.tendsto_threshold_div_shifted_atTop`

## Source correspondence

- Lemma 6.1 (L749–755): `lowerSchubertMatroid_isIso_iff_eq`,
  `existsUnique_lowerSchubertMatroid_iso_of_isShifted`.
- Theorem B (L757–791): `IsThresholdBlockPattern`,
  `isThresholdBlockPattern_iff_reducedColoopShift`, `card_isThresholdBlockPattern`,
  `pascal_threshold_enumeration_identity`.
- Theorem A (L795–801): `card_shifted_isoClasses`,
  `tendsto_threshold_div_shifted_atTop`.
-/

public section

namespace Papers.arxiv_2408_07810

/-! ### Section 1: Isomorphism Uniqueness for Lower Schubert Matroids -/

private def permInvSet {n : ℕ} (π : Equiv.Perm (Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ π p.2 < π p.1

private lemma strictMono_of_permInvSet_empty {n : ℕ} {π : Equiv.Perm (Fin n)}
    (h : permInvSet π = ∅) : StrictMono π := fun i j hij ↦ by
  by_contra hle; push Not at hle
  have hlt : π j < π i := lt_of_le_of_ne hle fun heq ↦ hij.ne (π.injective heq).symm
  exact Finset.notMem_empty (i, j) (h ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, hlt⟩)

private lemma eq_one_of_strictMono_perm {n : ℕ} {π : Equiv.Perm (Fin n)} (hsm : StrictMono π) :
    π = 1 := by
  ext i
  have himg : (Finset.univ.filter fun j : Fin n ↦ j.val < i.val).image π =
      Finset.univ.filter fun k : Fin n ↦ k.val < (π i).val := by
    ext k; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨by rintro ⟨j, hj, rfl⟩; exact Fin.lt_def.mp (hsm (Fin.lt_def.mpr hj)),
      fun hk ↦ ⟨π.symm k, Fin.lt_def.mp (hsm.lt_iff_lt.mp (by simpa using Fin.lt_def.mpr hk)),
        π.apply_symm_apply k⟩⟩
  have hcard := congrArg Finset.card himg
  rw [Finset.card_image_of_injective _ π.injective, Fin.card_filter_val_lt,
    Fin.card_filter_val_lt, Nat.min_eq_right i.isLt.le, Nat.min_eq_right (π i).isLt.le] at hcard
  exact hcard.symm

private lemma exists_adj_inversion_of_permInvSet_nonempty {n : ℕ} {π : Equiv.Perm (Fin n)}
    (hne : (permInvSet π).Nonempty) :
    ∃ a : Fin n, ∃ ha : a.val + 1 < n, π ⟨a.val + 1, ha⟩ < π a := by
  by_contra hall; push Not at hall
  have hmono : ∀ d i j : ℕ, (hi : i < n) → (hj : j < n) → j - i = d → i ≤ j →
      π ⟨i, hi⟩ ≤ π ⟨j, hj⟩ := fun d ↦ by
    induction d with
    | zero =>
      intro i j hi hj hd hij; obtain rfl : i = j := by omega
      exact le_rfl
    | succ d ih =>
      intro i j hi hj hd hij; have h1 : i + 1 < n := by omega
      exact (hall ⟨i, hi⟩ h1).trans (ih (i + 1) j h1 hj (by omega) (by omega))
  obtain ⟨⟨i, j⟩, hp⟩ := hne; rw [permInvSet, Finset.mem_filter] at hp
  exact not_le_of_gt hp.2.2 (hmono (j.val - i.val) i.val j.val i.isLt j.isLt rfl hp.2.1.le)

private lemma permInvSet_card_mul_swap_lt {n : ℕ} {π : Equiv.Perm (Fin n)}
    {a : Fin n} {ha : a.val + 1 < n} (hinv : π ⟨a.val + 1, ha⟩ < π a) :
    (permInvSet (π * Equiv.swap a ⟨a.val + 1, ha⟩)).card < (permInvSet π).card := by
  let b : Fin n := ⟨a.val + 1, ha⟩; let σ : Equiv.Perm (Fin n) := Equiv.swap a b
  have hab : a < b := Fin.lt_def.mpr (Nat.lt_succ_self a.val)
  have hmem : (a, b) ∈ permInvSet π := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, hinv⟩
  have hval : ∀ x : Fin n,
      (σ x).val = if x = a then a.val + 1 else if x = b then a.val else x.val := fun x ↦ by
    simp only [σ, Equiv.swap_apply_def]; split_ifs <;> simp [b]
  have hle : (permInvSet (π * σ)).card ≤ ((permInvSet π).erase (a, b)).card := by
    refine Finset.card_le_card_of_injOn (fun p ↦ (σ p.1, σ p.2)) (fun p hp ↦ ?_)
      fun p₁ _ p₂ _ heq ↦ Prod.ext (σ.injective (congrArg Prod.fst heq))
        (σ.injective (congrArg Prod.snd heq))
    obtain ⟨_, hij, hpi⟩ := Finset.mem_filter.mp hp
    have hne_ab : p ≠ (a, b) := by
      rintro rfl
      simp only [Equiv.Perm.mul_apply, σ, Equiv.swap_apply_right, Equiv.swap_apply_left] at hpi
      exact lt_asymm hinv hpi
    have hne_ab' : p.1 = a → p.2 ≠ b := fun h1 h2 ↦ hne_ab (Prod.ext h1 h2)
    have hσ_lt : σ p.1 < σ p.2 := Fin.lt_def.mpr (by
      rw [hval p.1, hval p.2]
      have h1 : p.1.val < p.2.val := Fin.lt_def.mp hij
      rcases eq_or_ne p.1 a with h1a | h1a <;> rcases eq_or_ne p.1 b with h1b | h1b <;>
        rcases eq_or_ne p.2 a with h2a | h2a <;> rcases eq_or_ne p.2 b with h2b | h2b <;>
        simp_all [b, Fin.ext_iff] <;> omega)
    have hne_res : (σ p.1, σ p.2) ≠ (a, b) := fun heq ↦ by
      have h1 : p.1 = b := by
        have := congrArg (fun q : Fin n × Fin n ↦ σ q.1) heq; simpa [σ] using this
      have h2 : p.2 = a := by
        have := congrArg (fun q : Fin n × Fin n ↦ σ q.2) heq; simpa [σ] using this
      exact lt_asymm hab (h1 ▸ h2 ▸ hij)
    rw [permInvSet, Finset.mem_coe, Finset.mem_erase, Finset.mem_filter]
    exact ⟨hne_res, Finset.mem_univ _, hσ_lt, by simpa [Equiv.Perm.mul_apply] using hpi⟩
  exact lt_of_le_of_lt hle (Finset.card_erase_lt_of_mem hmem)

private lemma mapEquiv_mul_swap_eq {n : ℕ} (M : Matroid (Fin n)) (π : Equiv.Perm (Fin n))
    (a b : Fin n) :
    (M.mapEquiv π).mapEquiv (Equiv.swap (π a) (π b)) = M.mapEquiv (π * Equiv.swap a b) := by
  have hcomm : Equiv.swap (π a) (π b) * π = π * Equiv.swap a b := by
    ext y; simp only [Equiv.Perm.mul_apply]
    by_cases hya : y = a; · subst hya; simp
    by_cases hyb : y = b; · subst hyb; simp
    rw [Equiv.swap_apply_of_ne_of_ne hya hyb,
      Equiv.swap_apply_of_ne_of_ne (fun h ↦ hya (π.injective h)) (fun h ↦ hyb (π.injective h))]
  refine Matroid.ext_isBase ?_ fun B _ ↦ ?_
  · rw [Matroid.mapEquiv_ground_eq, Matroid.mapEquiv_ground_eq, Matroid.mapEquiv_ground_eq,
      ← Set.image_comp]
    change ⇑(Equiv.swap (π a) (π b) * π) '' M.E = _
    rw [hcomm]
  · simp only [Matroid.mapEquiv_isBase_iff, ← Set.image_comp]
    change M.IsBase (⇑(Equiv.swap (π a) (π b) * π).symm '' B) ↔
      M.IsBase (⇑(π * Equiv.swap a b).symm '' B)
    rw [hcomm]

private lemma eq_of_mapEquiv_lowerSchubertMatroid {n : ℕ} {T T' : Finset (Fin n)} :
    ∀ (k : ℕ) (π : Equiv.Perm (Fin n)), (permInvSet π).card = k →
      (Matroid.lowerSchubertMatroid T).mapEquiv π = Matroid.lowerSchubertMatroid T' → T = T' := by
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro π hk hmap
    by_cases h0 : k = 0
    · subst h0
      have hπ1 : π = 1 :=
        eq_one_of_strictMono_perm (strictMono_of_permInvSet_empty (Finset.card_eq_zero.mp hk))
      subst hπ1
      have heq : Matroid.lowerSchubertMatroid T = Matroid.lowerSchubertMatroid T' := by
        rw [← hmap]; exact Matroid.ext_isBase (by simp) fun B _ ↦ by
          simp [Matroid.mapEquiv_isBase_iff, Equiv.Perm.one_def]
      exact Finset.GaleLe.antisymm
        ((Matroid.lowerSchubertMatroid_isBase_coe_iff T' T).mp
          (heq ▸ Matroid.lowerSchubertMatroid_isBase_self T))
        ((Matroid.lowerSchubertMatroid_isBase_coe_iff T T').mp
          (heq ▸ Matroid.lowerSchubertMatroid_isBase_self T'))
    · obtain ⟨a, ha, hinv⟩ := exists_adj_inversion_of_permInvSet_nonempty
        (Finset.card_pos.mp (hk ▸ Nat.pos_of_ne_zero h0))
      let b : Fin n := ⟨a.val + 1, ha⟩
      have hvic₁ : (Matroid.lowerSchubertMatroid T').VicinalLe (π a) (π b) := by
        have hvic_ab := Matroid.lowerSchubertMatroid_vicinalLe_of_le T
          (show a ≤ b from Fin.le_def.mpr (Nat.le_succ a.val))
        rw [Matroid.vicinalLe_iff_exchange] at hvic_ab ⊢
        refine ⟨Set.mem_univ _, Set.mem_univ _, fun B hB hpb hpa ↦ ?_⟩
        rw [← hmap, Matroid.mapEquiv_isBase_iff] at hB ⊢
        have hb_mem : b ∈ π.symm '' B := ⟨π b, hpb, π.symm_apply_apply b⟩
        have ha_not : a ∉ π.symm '' B := by
          rintro ⟨y, hy, hya⟩; exact hpa (hya ▸ (π.apply_symm_apply y).symm ▸ hy)
        have hswap := hvic_ab.2.2 _ hB hb_mem ha_not
        have himg : π.symm '' insert (π a) (B \ {π b}) = insert a ((π.symm '' B) \ {b}) := by
          ext x; simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_sdiff,
            Set.mem_singleton_iff]
          constructor
          · rintro ⟨y, rfl | ⟨hyB, hypb⟩, rfl⟩
            · exact Or.inl (π.symm_apply_apply a)
            · exact Or.inr ⟨⟨y, hyB, rfl⟩, fun h ↦ hypb (by rw [← h, π.apply_symm_apply])⟩
          · rintro (hx | ⟨⟨y, hyB, rfl⟩, hxb⟩)
            · rw [hx]; exact ⟨π a, Or.inl rfl, π.symm_apply_apply a⟩
            · exact ⟨y, Or.inr ⟨hyB, fun h ↦ hxb (by rw [h, π.symm_apply_apply])⟩, rfl⟩
        rwa [himg]
      have hvic₂ : (Matroid.lowerSchubertMatroid T').VicinalLe (π b) (π a) :=
        Matroid.lowerSchubertMatroid_vicinalLe_of_le T' hinv.le
      have hcomp : (Matroid.lowerSchubertMatroid T).mapEquiv (π * Equiv.swap a b) =
          Matroid.lowerSchubertMatroid T' := by
        rw [← mapEquiv_mul_swap_eq, hmap, Matroid.mapEquiv_swap_eq_of_vicinalLe hvic₁ hvic₂]
      exact ih _ (hk ▸ permInvSet_card_mul_swap_lt hinv) (π * Equiv.swap a b) rfl hcomp

/-- **Isomorphism uniqueness for shifted matroids**: two lower Schubert
matroids on `Fin n` are isomorphic if and only if they have the exact same defining basis. -/
theorem lowerSchubertMatroid_isIso_iff_eq {n : ℕ} (T T' : Finset (Fin n)) :
    (Matroid.lowerSchubertMatroid T).IsIso (Matroid.lowerSchubertMatroid T') ↔ T = T' := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun h ↦ h ▸ Matroid.isIso_refl _⟩
  let π : Equiv.Perm (Fin n) :=
    { toFun := fun x ↦ (e.toEquiv ⟨x, Set.mem_univ x⟩).1
      invFun := fun y ↦ (e.toEquiv.symm ⟨y, Set.mem_univ y⟩).1
      left_inv := fun x ↦ congrArg Subtype.val (e.toEquiv.symm_apply_apply ⟨x, Set.mem_univ x⟩)
      right_inv := fun y ↦ congrArg Subtype.val (e.toEquiv.apply_symm_apply ⟨y, Set.mem_univ y⟩) }
  have hmap : (Matroid.lowerSchubertMatroid T).mapEquiv π = Matroid.lowerSchubertMatroid T' := by
    refine Matroid.ext_isBase (by simp) fun B _ ↦ ?_
    rw [Matroid.mapEquiv_isBase_iff, ← e.symm.isBase_image_iff (Set.subset_univ B)]
    have himg : π.symm '' B = e.symm.image B := by
      ext y; simp only [Set.mem_image, Matroid.Iso.image_def, Matroid.Iso.symm_toEquiv,
        Set.mem_preimage, Subtype.exists]
      exact ⟨fun ⟨b, hb, hy⟩ ↦ ⟨_, (e.toEquiv.symm ⟨b, Set.mem_univ b⟩).2,
          ⟨b, Set.mem_univ b, hb, rfl⟩, hy⟩,
        fun ⟨_, _, ⟨b, _, hb, heq⟩, hy⟩ ↦ ⟨b, hb, by subst hy; exact congrArg Subtype.val heq⟩⟩
    rw [himg]
  exact eq_of_mapEquiv_lowerSchubertMatroid (permInvSet π).card π rfl hmap

/-- Every finite shifted matroid `M` on `n` elements is isomorphic to
`Matroid.lowerSchubertMatroid T` for a unique defining basis `T : Finset (Fin n)`. -/
theorem existsUnique_lowerSchubertMatroid_iso_of_isShifted {α : Type*} {M : Matroid α}
    (hM : M.IsShifted) {n : ℕ} (hn : M.E.ncard = n) :
    ∃! T : Finset (Fin n), M.IsIso (Matroid.lowerSchubertMatroid T) := by
  obtain ⟨m, Tm, ⟨e⟩⟩ := (Matroid.isShifted_iff M).mp hM
  have hnc := e.ncard_image (Set.Subset.refl _)
  rw [Matroid.Iso.image_ground, Matroid.lowerSchubertMatroid_ground,
    Set.ncard_univ, Nat.card_fin, hn] at hnc
  subst hnc
  exact ⟨Tm, ⟨e⟩, fun T' h' ↦ (lowerSchubertMatroid_isIso_iff_eq T' Tm).mp (h'.symm.trans ⟨e⟩)⟩

/-- The number of nonempty defining bases `T : Finset (Fin n)` (and hence of positive-rank
shifted matroid isomorphism classes on `[n]`) is `2 ^ n - 1`. -/
theorem card_shifted_isoClasses (n : ℕ) :
    (Finset.univ.filter fun T : Finset (Fin n) ↦ T.Nonempty).card = 2 ^ n - 1 := by
  have heq : (Finset.univ.filter fun T : Finset (Fin n) ↦ T.Nonempty) =
      (Finset.univ : Finset (Finset (Fin n))).erase ∅ := by
    ext T; simp [Finset.nonempty_iff_ne_empty]
  rw [heq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_finset, Fintype.card_fin]

/-! ### Section 2: Seven-Case Threshold Block-Gap Predicate and Partition -/

/-- Case 1 of Theorem B: `T` has `1` block. -/
def IsThresholdCase1 {n : ℕ} (T : Finset (Fin n)) : Prop := (blocks T).length = 1

/-- Case 2 of Theorem B: `T` has `2` blocks. -/
def IsThresholdCase2 {n : ℕ} (T : Finset (Fin n)) : Prop := (blocks T).length = 2

/-- Case 3a of Theorem B: `T` has `3` blocks and contains `0`. -/
def IsThresholdCase3a {n : ℕ} (T : Finset (Fin n)) : Prop :=
  (blocks T).length = 3 ∧ ∃ hn : NeZero n, have := hn; (0 : Fin n) ∈ T

/-- Case 3b of Theorem B: `T` has `3` blocks, omits `0`, and its second
block has size `1`. -/
def IsThresholdCase3b {n : ℕ} (T : Finset (Fin n)) : Prop :=
  ∃ (hlen : (blocks T).length = 3) (hn : NeZero n),
    have := hn; (0 : Fin n) ∉ T ∧ ((blocks T)[1]'(by omega)).card = 1

/-- Case 3c of Theorem B: `T` has `3` blocks, omits `0`, its second block
has at least `2` elements, and its second gap has size `1`. -/
def IsThresholdCase3c {n : ℕ} (T : Finset (Fin n)) : Prop :=
  ∃ (hlen : (blocks T).length = 3) (hn : NeZero n) (h0 : have := hn; (0 : Fin n) ∉ T),
    2 ≤ ((blocks T)[1]'(by omega)).card ∧
      ((gaps T)[1]'(by have := hn; exact lt_length_gaps_of_zero_notMem h0 (by omega))).card = 1

/-- Case 4a of Theorem B: `T` has `4` blocks, contains `0`, and its third
block has size `1`. -/
def IsThresholdCase4a {n : ℕ} (T : Finset (Fin n)) : Prop :=
  ∃ (hlen : (blocks T).length = 4) (hn : NeZero n),
    have := hn; (0 : Fin n) ∈ T ∧ ((blocks T)[2]'(by omega)).card = 1

/-- Case 4b of Theorem B: `T` has `4` blocks, contains `0`, its third block
has at least `2` elements, and its second gap has size `1`. -/
def IsThresholdCase4b {n : ℕ} (T : Finset (Fin n)) : Prop :=
  ∃ (hlen : (blocks T).length = 4) (hn : NeZero n),
    have := hn; (0 : Fin n) ∈ T ∧ 2 ≤ ((blocks T)[2]'(by omega)).card ∧
      ∃ hg : 1 < (gaps T).length, ((gaps T)[1]'hg).card = 1

/-- Union of the seven mutually exclusive block-gap threshold cases. -/
def IsThresholdBlockPattern {n : ℕ} (T : Finset (Fin n)) : Prop :=
  IsThresholdCase1 T ∨ IsThresholdCase2 T ∨ IsThresholdCase3a T ∨ IsThresholdCase3b T ∨
    IsThresholdCase3c T ∨ IsThresholdCase4a T ∨ IsThresholdCase4b T

instance instDecidablePredIsThresholdCase1 (n : ℕ) :
    DecidablePred (IsThresholdCase1 (n := n)) :=
  fun T ↦ inferInstanceAs (Decidable ((blocks T).length = 1))

instance instDecidablePredIsThresholdCase2 (n : ℕ) :
    DecidablePred (IsThresholdCase2 (n := n)) :=
  fun T ↦ inferInstanceAs (Decidable ((blocks T).length = 2))

instance instDecidablePredIsThresholdCase3a (n : ℕ) :
    DecidablePred (IsThresholdCase3a (n := n)) := fun T ↦
  if hn : n = 0 then
    isFalse fun h ↦ by
      unfold IsThresholdCase3a at h
      obtain ⟨_, hn0, _⟩ := h
      exact hn0.out hn
  else
    have : NeZero n := ⟨hn⟩
    decidable_of_iff ((blocks T).length = 3 ∧ (0 : Fin n) ∈ T) (by
      unfold IsThresholdCase3a
      exact ⟨fun ⟨hl, h0⟩ ↦ ⟨hl, ‹_›, h0⟩, fun ⟨hl, _, h0⟩ ↦ ⟨hl, h0⟩⟩)

instance instDecidablePredIsThresholdCase3b (n : ℕ) :
    DecidablePred (IsThresholdCase3b (n := n)) := fun T ↦
  if hn : n = 0 then
    isFalse fun h ↦ by
      unfold IsThresholdCase3b at h
      obtain ⟨_, hn0, _⟩ := h
      exact hn0.out hn
  else if hl : (blocks T).length = 3 then
    have : NeZero n := ⟨hn⟩
    decidable_of_iff ((0 : Fin n) ∉ T ∧ ((blocks T)[1]'(by omega)).card = 1) (by
      unfold IsThresholdCase3b
      exact ⟨fun h ↦ ⟨hl, ‹_›, h⟩, fun ⟨_, _, h⟩ ↦ h⟩)
  else
    isFalse fun h ↦ by
      unfold IsThresholdCase3b at h
      obtain ⟨hl', _⟩ := h
      exact hl hl'

/-- Any `T` satisfying `IsThresholdCase3c` has `1 < (gaps T).length`. -/
theorem one_lt_length_gaps_of_isThresholdCase3c {n : ℕ} {T : Finset (Fin n)}
    (h : IsThresholdCase3c T) : 1 < (gaps T).length := by
  obtain ⟨hlen, hn, h0, _, _⟩ := h
  have := hn
  exact lt_length_gaps_of_zero_notMem h0 (by omega)

instance instDecidablePredIsThresholdCase3c (n : ℕ) :
    DecidablePred (IsThresholdCase3c (n := n)) := fun T ↦
  if hn : n = 0 then
    isFalse fun h ↦ by
      unfold IsThresholdCase3c at h
      obtain ⟨_, hn0, _⟩ := h
      exact hn0.out hn
  else if hl : (blocks T).length = 3 then
    have : NeZero n := ⟨hn⟩
    if h0 : (0 : Fin n) ∉ T then
      if hg : 1 < (gaps T).length then
        decidable_of_iff (2 ≤ ((blocks T)[1]'(by omega)).card ∧ ((gaps T)[1]'hg).card = 1) (by
          unfold IsThresholdCase3c
          exact ⟨fun h ↦ ⟨hl, ‹_›, h0, h⟩, fun ⟨_, _, _, h⟩ ↦ h⟩)
      else
        isFalse fun h ↦ hg (one_lt_length_gaps_of_isThresholdCase3c h)
    else
      isFalse fun h ↦ by
        unfold IsThresholdCase3c at h
        obtain ⟨_, _, h0', _⟩ := h
        exact h0 h0'
  else
    isFalse fun h ↦ by
      unfold IsThresholdCase3c at h
      obtain ⟨hl', _⟩ := h
      exact hl hl'

instance instDecidablePredIsThresholdCase4a (n : ℕ) :
    DecidablePred (IsThresholdCase4a (n := n)) := fun T ↦
  if hn : n = 0 then
    isFalse fun h ↦ by
      unfold IsThresholdCase4a at h
      obtain ⟨_, hn0, _⟩ := h
      exact hn0.out hn
  else if hl : (blocks T).length = 4 then
    have : NeZero n := ⟨hn⟩
    decidable_of_iff ((0 : Fin n) ∈ T ∧ ((blocks T)[2]'(by omega)).card = 1) (by
      unfold IsThresholdCase4a
      exact ⟨fun h ↦ ⟨hl, ‹_›, h⟩, fun ⟨_, _, h⟩ ↦ h⟩)
  else
    isFalse fun h ↦ by
      unfold IsThresholdCase4a at h
      obtain ⟨hl', _⟩ := h
      exact hl hl'

instance instDecidablePredIsThresholdCase4b (n : ℕ) :
    DecidablePred (IsThresholdCase4b (n := n)) := fun T ↦
  if hn : n = 0 then
    isFalse fun h ↦ by
      unfold IsThresholdCase4b at h
      obtain ⟨_, hn0, _⟩ := h
      exact hn0.out hn
  else if hl : (blocks T).length = 4 then
    have : NeZero n := ⟨hn⟩
    if h0 : (0 : Fin n) ∈ T then
      if hg : 1 < (gaps T).length then
        decidable_of_iff
          (2 ≤ ((blocks T)[2]'(by omega)).card ∧ ((gaps T)[1]'hg).card = 1)
          (by
            unfold IsThresholdCase4b
            exact ⟨fun h ↦ ⟨hl, ‹_›, h0, h.1, hg, h.2⟩,
              fun ⟨_, _, _, hc, _, hgc⟩ ↦ ⟨hc, hgc⟩⟩)
      else
        isFalse fun h ↦ by
          unfold IsThresholdCase4b at h
          obtain ⟨_, _, _, _, hg', _⟩ := h
          exact hg hg'
    else
      isFalse fun h ↦ by
        unfold IsThresholdCase4b at h
        obtain ⟨_, _, h0', _⟩ := h
        exact h0 h0'
  else
    isFalse fun h ↦ by
      unfold IsThresholdCase4b at h
      obtain ⟨hl', _⟩ := h
      exact hl hl'

instance instDecidablePredIsThresholdBlockPattern (n : ℕ) :
    DecidablePred (IsThresholdBlockPattern (n := n)) := fun T ↦
  inferInstanceAs (Decidable (IsThresholdCase1 T ∨ IsThresholdCase2 T ∨ IsThresholdCase3a T ∨
    IsThresholdCase3b T ∨ IsThresholdCase3c T ∨ IsThresholdCase4a T ∨ IsThresholdCase4b T))

/-- Any threshold block pattern `T` is nonempty. -/
theorem IsThresholdBlockPattern.nonempty {n : ℕ} {T : Finset (Fin n)}
    (h : IsThresholdBlockPattern T) : T.Nonempty := by
  rw [← length_blocks_pos_iff]
  unfold IsThresholdBlockPattern IsThresholdCase1 IsThresholdCase2 IsThresholdCase3a
    IsThresholdCase3b IsThresholdCase3c IsThresholdCase4a IsThresholdCase4b at h
  rcases h with h1 | h2 | ⟨h3, _⟩ | ⟨h3, _⟩ | ⟨h3, _⟩ | ⟨h4, _⟩ | ⟨h4, _⟩ <;> omega

/-- Equivalence between `IsThresholdBlockPattern T` and the coloop-shifted block/gap threshold
criterion on `FlaggedWeyl.reducedColoopShift T`. -/
theorem isThresholdBlockPattern_iff_reducedColoopShift {n : ℕ} (T : Finset (Fin n)) :
    IsThresholdBlockPattern T ↔
      T.Nonempty ∧
        (let T' := FlaggedWeyl.reducedColoopShift T
         (blocks T').length ≤ 2 ∨
           ∃ h : (blocks T').length = 3,
             ((blocks T')[1]'(by omega)).card = 1 ∨
               ∃ hg : 1 < (gaps T').length, ((gaps T')[1]'hg).card = 1) := by
  dsimp only; let T' := FlaggedWeyl.reducedColoopShift T
  change _ ↔ T.Nonempty ∧ ((blocks T').length ≤ 2 ∨
    ∃ h : (blocks T').length = 3, ((blocks T')[1]'(by omega)).card = 1 ∨
      ∃ hg : 1 < (gaps T').length, ((gaps T')[1]'hg).card = 1)
  constructor
  · intro hT; have hTne := hT.nonempty; refine ⟨hTne, ?_⟩
    obtain ⟨x₀, _⟩ := hTne; have _ : NeZero n := ⟨(Nat.zero_lt_of_lt x₀.isLt).ne'⟩
    rcases hT with h1 | h2 | ⟨h3, hn, h0⟩ | ⟨h3, hn, h0, hb1⟩ | ⟨h3, hn, h0, _, hg1⟩ |
        ⟨h4, hn, h0, hb2⟩ | ⟨h4, hn, h0, _, hg, hg1⟩
    · rw [IsThresholdCase1] at h1; by_cases h0 : (0 : Fin n) ∈ T
      · left; rw [length_blocks_reducedColoopShift_of_zero_mem h0, h1]; decide
      · left; rw [length_blocks_reducedColoopShift_of_zero_notMem h0, h1]; decide
    · rw [IsThresholdCase2] at h2; by_cases h0 : (0 : Fin n) ∈ T
      · left; rw [length_blocks_reducedColoopShift_of_zero_mem h0, h2]; decide
      · left; rw [length_blocks_reducedColoopShift_of_zero_notMem h0, h2]
    · have _ := hn; left; rw [length_blocks_reducedColoopShift_of_zero_mem h0, h3]
    · have _ := hn; refine Or.inr ⟨by rw [length_blocks_reducedColoopShift_of_zero_notMem h0, h3],
        Or.inl ?_⟩
      rwa [card_getElem_blocks_reducedColoopShift_of_zero_notMem h0 (r := 1) (by omega)]
    · have _ := hn
      have hg : 1 < (gaps T).length := lt_length_gaps_of_zero_notMem h0 (r := 0) (by omega)
      exact Or.inr ⟨by rw [length_blocks_reducedColoopShift_of_zero_notMem h0, h3],
        Or.inr ⟨(length_gaps_reducedColoopShift T) ▸ hg,
          (card_getElem_gaps_reducedColoopShift T hg) ▸ hg1⟩⟩
    · have _ := hn; refine Or.inr ⟨by rw [length_blocks_reducedColoopShift_of_zero_mem h0, h4],
        Or.inl ?_⟩
      rwa [card_getElem_blocks_reducedColoopShift_of_zero_mem h0 (r := 1) (by omega)]
    · have _ := hn
      exact Or.inr ⟨by rw [length_blocks_reducedColoopShift_of_zero_mem h0, h4],
        Or.inr ⟨(length_gaps_reducedColoopShift T) ▸ hg,
          (card_getElem_gaps_reducedColoopShift T hg) ▸ hg1⟩⟩
  · rintro ⟨hTne, hcond⟩; have ⟨x₀, _⟩ := hTne
    have _ : NeZero n := ⟨(Nat.zero_lt_of_lt x₀.isLt).ne'⟩
    have hpos := length_blocks_pos_iff.mpr hTne
    by_cases h0 : (0 : Fin n) ∈ T
    · have hlen' : (blocks T').length = (blocks T).length - 1 :=
        length_blocks_reducedColoopShift_of_zero_mem h0
      rcases hcond with hle2 | ⟨hlen3, hb1 | ⟨hg', hg1⟩⟩
      · rw [hlen'] at hle2
        rcases (by omega : (blocks T).length = 1 ∨ (blocks T).length = 2 ∨ (blocks T).length = 3)
            with h1 | h2 | h3
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (Or.inl ⟨h3, ‹_›, h0⟩))
      · have h4 : (blocks T).length = 4 := by omega
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h4, ‹_›, h0, by
          rwa [← card_getElem_blocks_reducedColoopShift_of_zero_mem h0 (r := 1) (by omega)]⟩)))))
      · have h4 : (blocks T).length = 4 := by omega
        have hg : 1 < (gaps T).length := by rwa [← length_gaps_reducedColoopShift T]
        have hg1' : ((gaps T)[1]'hg).card = 1 :=
          (card_getElem_gaps_reducedColoopShift T hg).symm.trans hg1
        by_cases hb2 : ((blocks T)[2]'(by omega)).card = 1
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h4, ‹_›, h0, hb2⟩)))))
        · have := Finset.card_pos.mpr (getElem_blocks_nonempty (T := T) 2 (by omega))
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr ⟨h4, ‹_›, h0, by omega, hg, hg1'⟩)))))
    · have hlen' : (blocks T').length = (blocks T).length :=
        length_blocks_reducedColoopShift_of_zero_notMem h0
      rcases hcond with hle2 | ⟨hlen3, hb1 | ⟨hg', hg1⟩⟩
      · rw [hlen'] at hle2
        rcases (by omega : (blocks T).length = 1 ∨ (blocks T).length = 2) with h1 | h2
        exacts [Or.inl h1, Or.inr (Or.inl h2)]
      · have h3 : (blocks T).length = 3 := by omega
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h3, ‹_›, h0, by
          rwa [← card_getElem_blocks_reducedColoopShift_of_zero_notMem h0 (r := 1) (by omega)]⟩)))
      · have h3 : (blocks T).length = 3 := by omega
        have hg : 1 < (gaps T).length := lt_length_gaps_of_zero_notMem h0 (r := 0) (by omega)
        have hg1' : ((gaps T)[1]'hg).card = 1 :=
          (card_getElem_gaps_reducedColoopShift T hg).symm.trans hg1
        by_cases hb1 : ((blocks T)[1]'(by omega)).card = 1
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h3, ‹_›, h0, hb1⟩)))
        · have := Finset.card_pos.mpr (getElem_blocks_nonempty (T := T) 1 (by omega))
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h3, ‹_›, h0, by omega, hg1'⟩))))

/-! ### Section 3: Exact Seven-Case Enumeration via `Finset.card_bij` -/

private def bMin {n : ℕ} (T : Finset (Fin n)) (r : ℕ) : ℕ :=
  if hr : r < (blocks T).length then
    (((blocks T)[r]'hr).min' (getElem_blocks_nonempty r hr)).val
  else 0

private def bMax {n : ℕ} (T : Finset (Fin n)) (r : ℕ) : ℕ :=
  if hr : r < (blocks T).length then
    (((blocks T)[r]'hr).max' (getElem_blocks_nonempty r hr)).val
  else 0

private lemma bMin_le_bMax {n : ℕ} (T : Finset (Fin n)) {r : ℕ} (hr : r < (blocks T).length) :
    bMin T r ≤ bMax T r := by
  simp only [bMin, bMax, hr, ↓reduceDIte]
  exact Fin.le_def.mp (Finset.min'_le _ _ (Finset.max'_mem _ (getElem_blocks_nonempty r hr)))

private lemma bMax_lt_n {n : ℕ} (T : Finset (Fin n)) {r : ℕ} (hr : r < (blocks T).length) :
    bMax T r < n := by
  simp only [bMax, hr, ↓reduceDIte]; exact (((blocks T)[r]'hr).max' _).isLt

private lemma bMax_add_one_lt_bMin {n : ℕ} (T : Finset (Fin n)) {r : ℕ}
    (hr : r + 1 < (blocks T).length) : bMax T r + 1 < bMin T (r + 1) := by
  simp only [bMax, bMin, hr, Nat.lt_of_succ_lt hr, ↓reduceDIte]
  exact max'_getElem_blocks_add_one_lt_min'_succ hr

private lemma bMin_eq_bMax_of_card_one {n : ℕ} (T : Finset (Fin n)) {r : ℕ}
    (hr : r < (blocks T).length) (hc : ((blocks T)[r]'hr).card = 1) : bMin T r = bMax T r := by
  simp only [bMin, bMax, hr, ↓reduceDIte]
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hc; simp [hx]

private lemma bMin_lt_bMax_of_two_le_card {n : ℕ} (T : Finset (Fin n)) {r : ℕ}
    (hr : r < (blocks T).length) (hc : 2 ≤ ((blocks T)[r]'hr).card) : bMin T r < bMax T r := by
  have h1 := (getElem_blocks_isContiguousFinset r hr).card_eq
  have h2 := bMin_le_bMax T hr; simp only [bMin, bMax, hr, ↓reduceDIte] at h2 ⊢; omega

private lemma bMin_zero_eq_zero {n : ℕ} [NeZero n] (T : Finset (Fin n)) (h0 : (0 : Fin n) ∈ T)
    (hr : 0 < (blocks T).length) : bMin T 0 = 0 := by
  simp only [bMin, hr, ↓reduceDIte]
  obtain ⟨j, hj, h0j⟩ := mem_blocks_index_of_mem h0
  rcases Nat.eq_zero_or_pos j with rfl | hjpos
  · exact Nat.le_zero.mp (Fin.le_def.mp (Finset.min'_le _ _ h0j))
  · have := val_add_one_lt_of_lt_blocks hjpos hj
      (Finset.min'_mem _ (getElem_blocks_nonempty 0 hr)) h0j
    simp at this

private lemma bMin_zero_pos {n : ℕ} [NeZero n] (T : Finset (Fin n)) (h0 : (0 : Fin n) ∉ T)
    (hr : 0 < (blocks T).length) : 0 < bMin T 0 := by
  simp only [bMin, hr, ↓reduceDIte]
  exact Nat.pos_of_ne_zero fun hz ↦
    h0 ((Fin.ext hz : _ = (0 : Fin n)) ▸ getElem_blocks_subset 0 hr (Finset.min'_mem _ _))

private lemma bchain3 {n : ℕ} (T : Finset (Fin n)) (h : (blocks T).length = 3) :
    bMin T 0 ≤ bMax T 0 ∧ bMax T 0 + 1 < bMin T 1 ∧ bMin T 1 ≤ bMax T 1 ∧
      bMax T 1 + 1 < bMin T 2 ∧ bMin T 2 ≤ bMax T 2 ∧ bMax T 2 < n :=
  ⟨bMin_le_bMax T (r := 0) (by omega), bMax_add_one_lt_bMin T (r := 0) (by omega),
    bMin_le_bMax T (r := 1) (by omega), bMax_add_one_lt_bMin T (r := 1) (by omega),
    bMin_le_bMax T (r := 2) (by omega), bMax_lt_n T (r := 2) (by omega)⟩

private lemma bchain4 {n : ℕ} (T : Finset (Fin n)) (h : (blocks T).length = 4) :
    bMin T 0 ≤ bMax T 0 ∧ bMax T 0 + 1 < bMin T 1 ∧ bMin T 1 ≤ bMax T 1 ∧
      bMax T 1 + 1 < bMin T 2 ∧ bMin T 2 ≤ bMax T 2 ∧ bMax T 2 + 1 < bMin T 3 ∧
      bMin T 3 ≤ bMax T 3 ∧ bMax T 3 < n :=
  ⟨bMin_le_bMax T (r := 0) (by omega), bMax_add_one_lt_bMin T (r := 0) (by omega),
    bMin_le_bMax T (r := 1) (by omega), bMax_add_one_lt_bMin T (r := 1) (by omega),
    bMin_le_bMax T (r := 2) (by omega), bMax_add_one_lt_bMin T (r := 2) (by omega),
    bMin_le_bMax T (r := 3) (by omega), bMax_lt_n T (r := 3) (by omega)⟩

private lemma eq_of_bMin_bMax_eq {n : ℕ} {T₁ T₂ : Finset (Fin n)}
    (hlen : (blocks T₁).length = (blocks T₂).length)
    (h : ∀ i, i < (blocks T₁).length → bMin T₁ i = bMin T₂ i ∧ bMax T₁ i = bMax T₂ i) :
    T₁ = T₂ := by
  rw [← foldr_union_blocks T₁, ← foldr_union_blocks T₂]; congr 1
  refine List.ext_getElem hlen fun i hi₁ hi₂ ↦ ?_
  rw [(getElem_blocks_isContiguousFinset i hi₁).eq_Icc_min'_max',
    (getElem_blocks_isContiguousFinset i hi₂).eq_Icc_min'_max']
  have hbm := h i hi₁; simp only [bMin, bMax, hi₁, hi₂, ↓reduceDIte] at hbm
  congr 1; exacts [Fin.ext hbm.1, Fin.ext hbm.2]

private def blocksOfPairs {n : ℕ} (ps : List (Fin n × Fin n)) : Finset (Fin n) :=
  (ps.map fun p ↦ Finset.Icc p.1 p.2).foldr (· ∪ ·) ∅

private lemma blocks_blocksOfPairs {n : ℕ} (ps : List (Fin n × Fin n))
    (hle : ∀ p ∈ ps, p.1 ≤ p.2)
    (hsep : ∀ (r : ℕ) (hr : r + 1 < ps.length), (ps[r]).2.val + 1 < (ps[r + 1]).1.val) :
    blocks (blocksOfPairs ps) = ps.map fun p ↦ Finset.Icc p.1 p.2 := by
  refine (eq_blocks_of_forall_lt (fun B hB ↦ ?_) (fun r hr x hx y hy ↦ ?_) rfl).symm
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hB; exact isContiguousFinset_Icc (hle p hp)
  · simp only [List.length_map] at hr; simp only [List.getElem_map, Finset.mem_Icc] at hx hy
    have := Fin.le_def.mp hx.2; have := Fin.le_def.mp hy.1; have := hsep r hr; omega

private lemma mem_blocksOfPairs_iff {n : ℕ} {ps : List (Fin n × Fin n)} {x : Fin n} :
    x ∈ blocksOfPairs ps ↔ ∃ p ∈ ps, x ∈ Finset.Icc p.1 p.2 := by
  induction ps with
  | nil => simp [blocksOfPairs]
  | cons p ps ih =>
    simp only [blocksOfPairs, List.map_cons, List.foldr_cons, Finset.mem_union, List.mem_cons]
    rw [show (List.map (fun p ↦ Finset.Icc p.1 p.2) ps).foldr (· ∪ ·) ∅ = blocksOfPairs ps from rfl,
      ih]
    exact ⟨by rintro (hx | ⟨q, hq, hxq⟩); exacts [⟨p, Or.inl rfl, hx⟩, ⟨q, Or.inr hq, hxq⟩],
      by rintro ⟨q, rfl | hq, hxq⟩; exacts [Or.inl hxq, Or.inr ⟨q, hq, hxq⟩]⟩

private lemma bMin_bMax_blocksOfPairs {n : ℕ} {ps : List (Fin n × Fin n)}
    (hle : ∀ p ∈ ps, p.1 ≤ p.2)
    (hblk : blocks (blocksOfPairs ps) = ps.map fun p ↦ Finset.Icc p.1 p.2)
    {r : ℕ} (hr : r < ps.length) :
    bMin (blocksOfPairs ps) r = (ps[r]'hr).1.val ∧
      bMax (blocksOfPairs ps) r = (ps[r]'hr).2.val := by
  have ht : r < (blocks (blocksOfPairs ps)).length := by rw [hblk, List.length_map]; exact hr
  have hget : (blocks (blocksOfPairs ps))[r]'ht = Finset.Icc (ps[r]'hr).1 (ps[r]'hr).2 := by
    simp [hblk]
  have hp := hle _ (List.getElem_mem hr)
  have hmin : ((blocks (blocksOfPairs ps))[r]'ht).min' (getElem_blocks_nonempty r ht) =
      (ps[r]'hr).1 :=
    (show ((blocks (blocksOfPairs ps))[r]'ht).min' _ =
      (Finset.Icc (ps[r]'hr).1 (ps[r]'hr).2).min' (hget ▸ getElem_blocks_nonempty r ht)
      by congr 1).trans (le_antisymm (Finset.min'_le _ _ (Finset.mem_Icc.mpr ⟨le_rfl, hp⟩))
        (Finset.le_min' _ _ _ fun _ hx ↦ (Finset.mem_Icc.mp hx).1))
  have hmax : ((blocks (blocksOfPairs ps))[r]'ht).max' (getElem_blocks_nonempty r ht) =
      (ps[r]'hr).2 :=
    (show ((blocks (blocksOfPairs ps))[r]'ht).max' _ =
      (Finset.Icc (ps[r]'hr).1 (ps[r]'hr).2).max' (hget ▸ getElem_blocks_nonempty r ht)
      by congr 1).trans (le_antisymm (Finset.max'_le _ _ _ fun _ hx ↦ (Finset.mem_Icc.mp hx).2)
        (Finset.le_max' _ _ (Finset.mem_Icc.mpr ⟨hp, le_rfl⟩)))
  simp only [bMin, bMax, ht, ↓reduceDIte, hmin, hmax, and_self]

private lemma blocksOfPairs3 {n : ℕ} [NeZero n] (a₀ b₀ a₁ b₁ a₂ b₂ : Fin n)
    (h₀ : a₀ ≤ b₀) (h₀₁ : b₀.val + 1 < a₁.val) (h₁ : a₁ ≤ b₁)
    (h₁₂ : b₁.val + 1 < a₂.val) (h₂ : a₂ ≤ b₂) :
    let T := blocksOfPairs [(a₀, b₀), (a₁, b₁), (a₂, b₂)]
    (blocks T).length = 3 ∧
      bMin T 0 = a₀.val ∧ bMax T 0 = b₀.val ∧ bMin T 1 = a₁.val ∧ bMax T 1 = b₁.val ∧
      bMin T 2 = a₂.val ∧ bMax T 2 = b₂.val ∧
      (a₀ = 0 → (0 : Fin n) ∈ T) ∧ (0 < a₀.val → (0 : Fin n) ∉ T) := by
  let ps := [(a₀, b₀), (a₁, b₁), (a₂, b₂)]
  have hle : ∀ p ∈ ps, p.1 ≤ p.2 := fun p hp ↦ by
    simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl; exacts [h₀, h₁, h₂]
  have hblk := blocks_blocksOfPairs ps hle fun r hr ↦ by
    rcases (by simp [ps] at hr; omega : r = 0 ∨ r = 1) with rfl | rfl <;> assumption
  have hb0 := bMin_bMax_blocksOfPairs hle hblk (r := 0) (by simp [ps])
  have hb1 := bMin_bMax_blocksOfPairs hle hblk (r := 1) (by simp [ps])
  have hb2 := bMin_bMax_blocksOfPairs hle hblk (r := 2) (by simp [ps])
  refine ⟨by simp [hblk, ps], hb0.1, hb0.2, hb1.1, hb1.2, hb2.1, hb2.2, ?_, ?_⟩
  · rintro rfl; exact mem_blocksOfPairs_iff.mpr
      ⟨(0, b₀), List.mem_cons_self, Finset.mem_Icc.mpr ⟨le_rfl, h₀⟩⟩
  · intro ha0 hmem; obtain ⟨p, hp, hxp⟩ := mem_blocksOfPairs_iff.mp hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> simp only [Finset.mem_Icc, Fin.le_def, Fin.val_zero] at hxp
    · omega
    · have := Fin.le_def.mp h₀; omega
    · have := Fin.le_def.mp h₀; have := Fin.le_def.mp h₁; omega

private lemma blocksOfPairs4 {n : ℕ} [NeZero n] (a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ : Fin n)
    (h₀ : a₀ ≤ b₀) (h₀₁ : b₀.val + 1 < a₁.val) (h₁ : a₁ ≤ b₁)
    (h₁₂ : b₁.val + 1 < a₂.val) (h₂ : a₂ ≤ b₂) (h₂₃ : b₂.val + 1 < a₃.val) (h₃ : a₃ ≤ b₃) :
    let T := blocksOfPairs [(a₀, b₀), (a₁, b₁), (a₂, b₂), (a₃, b₃)]
    (blocks T).length = 4 ∧
      bMin T 0 = a₀.val ∧ bMax T 0 = b₀.val ∧ bMin T 1 = a₁.val ∧ bMax T 1 = b₁.val ∧
      bMin T 2 = a₂.val ∧ bMax T 2 = b₂.val ∧ bMin T 3 = a₃.val ∧ bMax T 3 = b₃.val ∧
      (a₀ = 0 → (0 : Fin n) ∈ T) := by
  let ps := [(a₀, b₀), (a₁, b₁), (a₂, b₂), (a₃, b₃)]
  have hle : ∀ p ∈ ps, p.1 ≤ p.2 := fun p hp ↦ by
    simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl; exacts [h₀, h₁, h₂, h₃]
  have hblk := blocks_blocksOfPairs ps hle fun r hr ↦ by
    rcases (by simp [ps] at hr; omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl <;> assumption
  have hb0 := bMin_bMax_blocksOfPairs hle hblk (r := 0) (by simp [ps])
  have hb1 := bMin_bMax_blocksOfPairs hle hblk (r := 1) (by simp [ps])
  have hb2 := bMin_bMax_blocksOfPairs hle hblk (r := 2) (by simp [ps])
  have hb3 := bMin_bMax_blocksOfPairs hle hblk (r := 3) (by simp [ps])
  refine ⟨by simp [hblk, ps], hb0.1, hb0.2, hb1.1, hb1.2, hb2.1, hb2.2, hb3.1, hb3.2, ?_⟩
  rintro rfl; exact mem_blocksOfPairs_iff.mpr
    ⟨(0, b₀), List.mem_cons_self, Finset.mem_Icc.mpr ⟨le_rfl, h₀⟩⟩

private lemma card_getElem_blocks_eq {n : ℕ} (T : Finset (Fin n)) {r : ℕ}
    (hr : r < (blocks T).length) : ((blocks T)[r]'hr).card = bMax T r + 1 - bMin T r := by
  simpa only [bMin, bMax, hr, ↓reduceDIte] using (getElem_blocks_isContiguousFinset r hr).card_eq

private lemma card_gap1_of_zero_notMem {n : ℕ} [NeZero n] {T : Finset (Fin n)}
    (h0 : (0 : Fin n) ∉ T) (hr : 1 < (blocks T).length) :
    ((gaps T)[1]'(lt_length_gaps_of_zero_notMem h0 hr)).card = bMin T 1 - bMax T 0 - 1 := by
  simpa only [bMin, bMax, show 0 < (blocks T).length by omega, hr, ↓reduceDIte] using
    card_getElem_gaps_succ_of_zero_notMem h0 (r := 0) hr

private lemma card_gap1_of_zero_mem {n : ℕ} [NeZero n] {T : Finset (Fin n)}
    (h0 : (0 : Fin n) ∈ T) (hs : 2 < (blocks T).length) :
    ∃ hg : 1 < (gaps T).length, ((gaps T)[1]'hg).card = bMin T 2 - bMax T 1 - 1 := by
  let ℓ := (blocks T).length; have hℓ : 0 < ℓ := by omega
  let last : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
  let Gmid : List (Finset (Fin n)) := List.ofFn fun r : Fin (ℓ - 1) ↦
    Finset.univ.filter fun x : Fin n ↦ bMax T r.val < x.val ∧ x.val < bMin T (r.val + 1)
  let Gend : List (Finset (Fin n)) :=
    if last ∈ T then [] else [Finset.univ.filter fun x : Fin n ↦ bMax T (ℓ - 1) < x.val]
  have hlast_gt : last ∉ T → bMax T (ℓ - 1) < last.val := fun hnot ↦ by
    have hle := bMax_lt_n T (r := ℓ - 1) (by omega)
    refine lt_of_le_of_ne (by dsimp [last]; omega) fun heq ↦ hnot ?_
    have hm : (((blocks T)[ℓ - 1]'(by omega)).max' (getElem_blocks_nonempty _ _)) = last := by
      refine Fin.ext ?_; simpa [bMax, show ℓ - 1 < (blocks T).length by omega] using heq
    exact hm ▸ getElem_blocks_subset (ℓ - 1) (by omega) (Finset.max'_mem _ _)
  have hgaps : Gmid ++ Gend = gaps T := by
    rw [gaps_eq_blocks_sdiff]
    refine eq_blocks_of_forall_lt (fun B hB ↦ ?_) (fun r hr x hx y hy ↦ ?_) ?_
    · simp only [Gmid, Gend, List.mem_append, List.mem_ofFn] at hB
      rcases hB with ⟨r, rfl⟩ | hB
      · have hsep := bMax_add_one_lt_bMin T (r := r.val) (by omega)
        have hbn := bMax_lt_n T (r := r.val + 1) (by omega)
        have hbm := bMin_le_bMax T (r := r.val + 1) (by omega)
        exact isContiguousFinset_iff.mpr
          ⟨⟨⟨bMax T r.val + 1, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩,
            fun _ _ _ ha hc hab hbc ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              lt_of_lt_of_le (Finset.mem_filter.mp ha).2.1 hab,
              lt_of_le_of_lt hbc (Finset.mem_filter.mp hc).2.2⟩⟩
      · split_ifs at hB with hl; · simp at hB
        simp only [List.mem_singleton] at hB; subst hB
        exact isContiguousFinset_iff.mpr
          ⟨⟨last, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlast_gt hl⟩⟩,
            fun _ _ _ ha _ hab _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              lt_of_lt_of_le (Finset.mem_filter.mp ha).2 hab⟩⟩
    · have hrG : r < Gmid.length := by
        have hlen : (Gmid ++ Gend).length = (ℓ - 1) + if last ∈ T then 0 else 1 := by
          simp [Gmid, Gend]; split_ifs <;> simp
        rw [hlen] at hr; split_ifs at hr <;> simp [Gmid] <;> omega
      have hx' : x ∈ Gmid[r]'hrG := by simpa [List.getElem_append_left hrG] using hx
      have hxlt : x.val < bMin T (r + 1) := by
        simp only [Gmid, List.getElem_ofFn, Finset.mem_filter, Finset.mem_univ, true_and] at hx'
        exact hx'.2
      have hbm := bMin_le_bMax T (r := r + 1) (by simp [Gmid] at hrG; omega)
      have hygt : bMax T (r + 1) < y.val := by
        rcases lt_or_ge (r + 1) Gmid.length with hr1 | hr1
        · have hy' : y ∈ Gmid[r + 1]'hr1 := by simpa [List.getElem_append_left hr1] using hy
          simp only [Gmid, List.getElem_ofFn, Finset.mem_filter, Finset.mem_univ, true_and] at hy'
          exact hy'.1
        · have hre : r + 1 = ℓ - 1 := by simp [Gmid] at hrG hr1; omega
          have hl : last ∉ T := fun hm ↦ by
            simp only [List.length_append, Gmid, Gend, hm, ↓reduceIte, List.length_ofFn,
              List.length_nil, add_zero] at hr; omega
          have hy' : y ∈ Gend[r + 1 - Gmid.length]'(by simp [Gend, hl, Gmid] at *; omega) := by
            simpa [List.getElem_append_right hr1] using hy
          have hidx : r + 1 - Gmid.length = 0 := by simp [Gmid]; omega
          simp only [Gend, hl, ↓reduceIte, hidx, List.getElem_singleton, Finset.mem_filter,
            Finset.mem_univ, true_and] at hy'
          rwa [hre]
      omega
    · have hf : ∀ (L : List (Finset (Fin n))) (z : Fin n),
          z ∈ L.foldr (· ∪ ·) ∅ ↔ ∃ B ∈ L, z ∈ B := fun L z ↦ by induction L <;> simp [*]
      ext x; rw [hf]; simp only [Gmid, Gend, List.mem_append, List.mem_ofFn, Finset.mem_sdiff,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨B, ⟨r, rfl⟩ | hB, hxB⟩
        · intro hxT; obtain ⟨j, hj, hxBj⟩ := mem_blocks_index_of_mem hxT
          have hxflt := (Finset.mem_filter.mp hxB).2
          rcases le_or_gt j r.val with hjr | hjr
          · have hle : x.val ≤ bMax T r.val := by
              rcases eq_or_lt_of_le hjr with rfl | hlt
              · simpa [bMax, hj] using Fin.le_def.mp (Finset.le_max' _ x hxBj)
              · have := val_add_one_lt_of_lt_blocks hlt (by omega : r.val < ℓ)
                  hxBj (Finset.max'_mem _ (getElem_blocks_nonempty r.val (by omega)))
                simp only [bMax, show r.val < (blocks T).length by omega, ↓reduceDIte]; omega
            omega
          · have hge : bMin T (r.val + 1) ≤ x.val := by
              rcases eq_or_lt_of_le (show r.val + 1 ≤ j by omega) with rfl | hlt
              · simpa [bMin, hj] using Fin.le_def.mp (Finset.min'_le _ x hxBj)
              · have := val_add_one_lt_of_lt_blocks hlt hj
                  (Finset.min'_mem _ (getElem_blocks_nonempty (r.val + 1) (by omega))) hxBj
                simp only [bMin, show r.val + 1 < (blocks T).length by omega, ↓reduceDIte]; omega
            omega
        · split_ifs at hB with hl; · simp at hB
          simp only [List.mem_singleton] at hB; subst hB
          exact fun hxT ↦ by
            have hlt := (Finset.mem_filter.mp hxB).2
            have hle := Fin.le_def.mp (le_last_max'_of_mem hℓ hxT)
            have hlm : (blocks T).length - 1 < (blocks T).length := by omega
            dsimp only [ℓ] at hlt
            simp only [bMax, hlm, ↓reduceDIte] at hlt; exact not_lt_of_ge hle hlt
      · intro hxnot
        have h0_mem : ∀ (r : ℕ) (hr : r < ℓ), bMin T r ≤ x.val → x.val ≤ bMax T r → False :=
          fun r hr h1 h2 ↦ by
            have hr' : r < (blocks T).length := hr
            exact hxnot (getElem_blocks_subset r hr
              ((isContiguousFinset_iff.mp (getElem_blocks_isContiguousFinset r hr)).2
                (Finset.min'_mem _ _) (Finset.max'_mem _ _)
                (Fin.le_def.mpr (by simp only [bMin, hr', ↓reduceDIte] at h1; exact h1))
                (Fin.le_def.mpr (by simp only [bMax, hr', ↓reduceDIte] at h2; exact h2))))
        let S := Finset.univ.filter fun r : Fin ℓ ↦ bMax T r.val < x.val
        have hSne : S.Nonempty := ⟨⟨0, hℓ⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          by_contra hle; push Not at hle
          exact h0_mem 0 hℓ (by rw [bMin_zero_eq_zero T h0 hℓ]; omega) hle⟩⟩
        let rm := S.max' hSne
        have hrm : bMax T rm.val < x.val := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
        rcases lt_or_ge rm.val (ℓ - 1) with hrm_lt | hrm_ge
        · have hnot : ⟨rm.val + 1, by omega⟩ ∉ S := fun hm ↦
            not_le_of_gt (Nat.lt_succ_self rm.val) (Fin.le_def.mp (Finset.le_max' S _ hm))
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
          have hxlt : x.val < bMin T (rm.val + 1) := by
            by_contra hge; exact h0_mem (rm.val + 1) (by omega) (by omega) hnot
          exact ⟨_, Or.inl ⟨⟨rm.val, hrm_lt⟩, rfl⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrm, hxlt⟩⟩
        · have hrm_eq : rm.val = ℓ - 1 := by omega
          have hl : last ∉ T := fun hm ↦ by
            have := le_last_max'_of_mem hℓ hm
            have hxn : x.val ≤ last.val := by have := x.isLt; dsimp [last]; omega
            have hrm' : bMax T (ℓ - 1) < x.val := hrm_eq ▸ hrm
            dsimp only [ℓ] at hrm'
            simp only [bMax, show (blocks T).length - 1 < (blocks T).length by omega,
              ↓reduceDIte] at hrm'
            have := Fin.le_def.mp this
            omega
          exact ⟨Finset.univ.filter fun x : Fin n ↦ bMax T (ℓ - 1) < x.val,
            Or.inr (by simp [hl]), by
              rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
              rw [← hrm_eq]; exact hrm⟩
  have hg : 1 < (gaps T).length := by rw [← hgaps, List.length_append]; simp [Gmid]; omega
  refine ⟨hg, ?_⟩
  have hget : (gaps T)[1]'hg = Gmid[1]'(by simp [Gmid]; omega) := by
    simp only [← hgaps]
    exact List.getElem_append_left (by simp [Gmid]; omega)
  rw [hget]; simp only [Gmid, List.getElem_ofFn]
  have hsep := bMax_add_one_lt_bMin T (r := 1) (by omega)
  simp only [Nat.reduceAdd] at hsep
  have hn := bMin_le_bMax T (r := 2) (by omega)
  have hbn := bMax_lt_n T (r := 2) (by omega)
  let lo : Fin n := ⟨bMax T 1 + 1, by omega⟩; let hi : Fin n := ⟨bMin T 2 - 1, by omega⟩
  have hIcc : (Finset.univ.filter fun x : Fin n ↦ bMax T 1 < x.val ∧ x.val < bMin T 2) =
      Finset.Icc lo hi := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc, Fin.le_def]
    dsimp [lo, hi]; omega
  rw [hIcc, Fin.card_Icc]; dsimp [lo, hi]; omega

private lemma eq_of_strictMono_image_eq {m k : ℕ} {f g : Fin k → Fin m}
    (hf : StrictMono f) (hg : StrictMono g)
    (heq : Finset.univ.image f = Finset.univ.image g) : f = g := by
  by_contra hne
  let S := Finset.univ.filter fun i : Fin k ↦ f i ≠ g i
  have hSne : S.Nonempty := by
    by_contra hemp; apply hne; funext i
    exact not_not.mp fun h ↦ hemp ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
  let i := S.min' hSne
  have hmin : ∀ j : Fin k, j < i → f j = g j := fun j hj ↦ by
    by_contra hne'
    exact not_le_of_gt hj (Finset.min'_le S j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne'⟩))
  rcases lt_or_gt_of_ne (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2 with hlt | hlt
  · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (heq ▸ Finset.mem_image_of_mem f (Finset.mem_univ i))
    have hji : j < i := hg.lt_iff_lt.mp (hj.symm ▸ hlt)
    exact hji.ne (hf.injective ((hmin j hji).trans hj))
  · obtain ⟨j, _, hj⟩ :=
      Finset.mem_image.mp (heq.symm ▸ Finset.mem_image_of_mem g (Finset.mem_univ i))
    have hji : j < i := hf.lt_iff_lt.mp (hj.symm ▸ hlt)
    exact hji.ne (hg.injective ((hmin j hji).symm.trans hj))

private lemma card_filter_eq_choose_of_natVec {n m k : ℕ}
    (P : Finset (Fin n) → Prop) [DecidablePred P] (encode : Finset (Fin n) → (Fin k → ℕ))
    (hlt : ∀ T, P T → ∀ i, encode T i < m) (hsm : ∀ T, P T → StrictMono (encode T))
    (hinj : ∀ T₁ T₂, P T₁ → P T₂ → encode T₁ = encode T₂ → T₁ = T₂)
    (hsurj : ∀ s : Fin k → Fin m, StrictMono s → ∃ T, P T ∧ ∀ i, encode T i = (s i).val) :
    (Finset.univ.filter P).card = Nat.choose m k := by
  rw [← Fintype.card_fin m, ← Finset.card_univ (α := Fin m), ← Finset.card_powersetCard k]
  let φ : ∀ T, T ∈ Finset.univ.filter P → Fin k → Fin m :=
    fun T hT i ↦ ⟨encode T i, hlt T (Finset.mem_filter.mp hT).2 i⟩
  have hφ_sm : ∀ T hT, StrictMono (φ T hT) := fun T hT _ _ hij ↦
    Fin.lt_def.mpr (hsm T (Finset.mem_filter.mp hT).2 hij)
  refine Finset.card_bij (fun T hT ↦ Finset.univ.image (φ T hT))
    (fun T hT ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
      rw [Finset.card_image_of_injective _ (hφ_sm T hT).injective, Finset.card_univ,
        Fintype.card_fin]⟩)
    (fun T₁ h₁ T₂ h₂ heq ↦ hinj T₁ T₂ (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2
      (funext fun i ↦ congrArg (fun f : Fin k → Fin m ↦ (f i).val)
        (eq_of_strictMono_image_eq (hφ_sm T₁ h₁) (hφ_sm T₂ h₂) heq)))
    (fun S hS ↦ by
      let s := S.orderEmbOfFin (Finset.mem_powersetCard.mp hS).2
      obtain ⟨T, hPT, hTs⟩ := hsurj s s.strictMono
      refine ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPT⟩, ?_⟩
      have heq : φ T (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPT⟩) = s :=
        funext fun i ↦ Fin.ext (hTs i)
      rw [heq, Finset.image_orderEmbOfFin_univ])

private lemma card_case1 (n : ℕ) :
    (Finset.univ.filter (IsThresholdCase1 (n := n))).card = Nat.choose (n + 1) 2 :=
  card_filter_eq_choose_of_natVec (IsThresholdCase1 (n := n)) (fun T ↦ ![bMin T 0, bMax T 0 + 1])
    (fun T hT i ↦ by
      unfold IsThresholdCase1 at hT
      have := bMin_le_bMax T (r := 0) (by omega); have := bMax_lt_n T (r := 0) (by omega)
      fin_cases i <;> dsimp <;> omega)
    (fun T hT ↦ Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
      unfold IsThresholdCase1 at hT; have := bMin_le_bMax T (r := 0) (by omega)
      fin_cases i; dsimp; omega)
    (fun T₁ T₂ h₁ h₂ heq ↦ by
      unfold IsThresholdCase1 at h₁ h₂
      have e0 := congrFun heq 0; have e1 := congrFun heq 1; dsimp at e0 e1
      exact eq_of_bMin_bMax_eq (by omega) fun i hi ↦ by
        obtain rfl : i = 0 := by omega
        exact ⟨e0, by omega⟩)
    (fun s hsm ↦ by
      have h01 := Fin.lt_def.mp (hsm (by decide : (0 : Fin 2) < 1)); have h1n := (s 1).isLt
      let a₀ : Fin n := ⟨(s 0).val, by omega⟩; let b₀ : Fin n := ⟨(s 1).val - 1, by omega⟩
      have hab : a₀ ≤ b₀ := Fin.le_def.mpr (by dsimp [a₀, b₀]; omega)
      let ps := [(a₀, b₀)]
      have hle : ∀ p ∈ ps, p.1 ≤ p.2 := fun p hp ↦ by
        simp only [ps, List.mem_singleton] at hp; subst hp; exact hab
      have hblk := blocks_blocksOfPairs ps hle fun r hr ↦ by simp [ps] at hr
      have hb0 := bMin_bMax_blocksOfPairs hle hblk (r := 0) (by simp [ps])
      refine ⟨blocksOfPairs ps, by simp [IsThresholdCase1, hblk, ps], fun i ↦ ?_⟩
      fin_cases i <;> dsimp <;>
        simp only [hb0.1, hb0.2, ps, List.getElem_cons_zero, a₀, b₀]; omega)

private lemma card_case2 (n : ℕ) :
    (Finset.univ.filter (IsThresholdCase2 (n := n))).card = Nat.choose (n + 1) 4 :=
  card_filter_eq_choose_of_natVec (IsThresholdCase2 (n := n))
    (fun T ↦ ![bMin T 0, bMax T 0 + 1, bMin T 1, bMax T 1 + 1])
    (fun T hT i ↦ by
      unfold IsThresholdCase2 at hT
      have := bMin_le_bMax T (r := 0) (by omega); have := bMax_lt_n T (r := 0) (by omega)
      have := bMin_le_bMax T (r := 1) (by omega); have := bMax_lt_n T (r := 1) (by omega)
      fin_cases i <;> dsimp <;> omega)
    (fun T hT ↦ Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
      unfold IsThresholdCase2 at hT
      have := bMin_le_bMax T (r := 0) (by omega); have := bMin_le_bMax T (r := 1) (by omega)
      have := bMax_add_one_lt_bMin T (r := 0) (by omega)
      fin_cases i <;> dsimp <;> omega)
    (fun T₁ T₂ h₁ h₂ heq ↦ by
      unfold IsThresholdCase2 at h₁ h₂
      have hv := fun i : Fin 4 ↦ congrFun heq i
      have e0 := hv 0; have e1 := hv 1; have e2 := hv 2; have e3 := hv 3; dsimp at e0 e1 e2 e3
      exact eq_of_bMin_bMax_eq (by omega) fun i hi ↦ by
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> omega)
    (fun s hsm ↦ by
      have h01 := Fin.lt_def.mp (hsm (by decide : (0 : Fin 4) < 1))
      have h12 := Fin.lt_def.mp (hsm (by decide : (1 : Fin 4) < 2))
      have h23 := Fin.lt_def.mp (hsm (by decide : (2 : Fin 4) < 3)); have h3n := (s 3).isLt
      let a₀ : Fin n := ⟨(s 0).val, by omega⟩; let b₀ : Fin n := ⟨(s 1).val - 1, by omega⟩
      let a₁ : Fin n := ⟨(s 2).val, by omega⟩; let b₁ : Fin n := ⟨(s 3).val - 1, by omega⟩
      let ps := [(a₀, b₀), (a₁, b₁)]
      have hle : ∀ p ∈ ps, p.1 ≤ p.2 := fun p hp ↦ by
        simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        exacts [Fin.le_def.mpr (by dsimp [a₀, b₀]; omega),
          Fin.le_def.mpr (by dsimp [a₁, b₁]; omega)]
      have hblk := blocks_blocksOfPairs ps hle fun r hr ↦ by
        obtain rfl : r = 0 := by simp [ps] at hr; omega
        dsimp [ps, b₀, a₁]; omega
      have hb0 := bMin_bMax_blocksOfPairs hle hblk (r := 0) (by simp [ps])
      have hb1 := bMin_bMax_blocksOfPairs hle hblk (r := 1) (by simp [ps])
      refine ⟨blocksOfPairs ps, by simp [IsThresholdCase2, hblk, ps], fun i ↦ ?_⟩
      fin_cases i <;> dsimp <;> simp only [hb0.1, hb0.2, hb1.1, hb1.2, ps,
        List.getElem_cons_zero, List.getElem_cons_succ, a₀, b₀, a₁, b₁] <;> omega)

private lemma fin5_coords {u v : Fin 5 → ℕ} (heq : u = v) :
    u 0 = v 0 ∧ u 1 = v 1 ∧ u 2 = v 2 ∧ u 3 = v 3 ∧ u 4 = v 4 :=
  ⟨congrFun heq 0, congrFun heq 1, congrFun heq 2, congrFun heq 3, congrFun heq 4⟩

private lemma eq_of_blocks3_bMin_bMax {n : ℕ} {T₁ T₂ : Finset (Fin n)}
    (h₁ : (blocks T₁).length = 3) (h₂ : (blocks T₂).length = 3)
    (hb : (bMin T₁ 0 = bMin T₂ 0 ∧ bMax T₁ 0 = bMax T₂ 0) ∧
      (bMin T₁ 1 = bMin T₂ 1 ∧ bMax T₁ 1 = bMax T₂ 1) ∧
      (bMin T₁ 2 = bMin T₂ 2 ∧ bMax T₁ 2 = bMax T₂ 2)) : T₁ = T₂ :=
  eq_of_bMin_bMax_eq (h₁.trans h₂.symm) fun i hi ↦ by
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    exacts [hb.1, hb.2.1, hb.2.2]

private lemma card_case3a (n : ℕ) :
    (Finset.univ.filter (IsThresholdCase3a (n := n))).card = Nat.choose n 5 :=
  card_filter_eq_choose_of_natVec (IsThresholdCase3a (n := n))
    (fun T ↦ ![bMax T 0, bMin T 1 - 1, bMax T 1, bMin T 2 - 1, bMax T 2])
    (fun T ⟨h3, _⟩ i ↦ by have := bchain3 T h3; fin_cases i <;> dsimp <;> omega)
    (fun T ⟨h3, _⟩ ↦ Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
      have := bchain3 T h3; fin_cases i <;> dsimp <;> omega)
    (fun T₁ T₂ ⟨h3₁, hn₁, h0₁⟩ ⟨h3₂, hn₂, h0₂⟩ heq ↦ by
      have _ := hn₁; have _ := hn₂
      have := bMin_zero_eq_zero T₁ h0₁ (by omega); have := bMin_zero_eq_zero T₂ h0₂ (by omega)
      have := bchain3 T₁ h3₁; have := bchain3 T₂ h3₂
      obtain ⟨e0, e1, e2, e3, e4⟩ := fin5_coords heq; dsimp at e0 e1 e2 e3 e4
      exact eq_of_blocks3_bMin_bMax h3₁ h3₂
        ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩)
    (fun s hsm ↦ by
      have _ : NeZero n := ⟨(Nat.zero_lt_of_lt (s 0).isLt).ne'⟩
      have h01 := Fin.lt_def.mp (hsm (by decide : (0 : Fin 5) < 1))
      have h12 := Fin.lt_def.mp (hsm (by decide : (1 : Fin 5) < 2))
      have h23 := Fin.lt_def.mp (hsm (by decide : (2 : Fin 5) < 3))
      have h34 := Fin.lt_def.mp (hsm (by decide : (3 : Fin 5) < 4))
      let a₀ : Fin n := 0; let b₀ : Fin n := s 0
      let a₁ : Fin n := ⟨(s 1).val + 1, by have := (s 2).isLt; omega⟩; let b₁ : Fin n := s 2
      let a₂ : Fin n := ⟨(s 3).val + 1, by have := (s 4).isLt; omega⟩; let b₂ : Fin n := s 4
      obtain ⟨hl, _, h0b, h1a, h1b, h2a, h2b, h0in, _⟩ := blocksOfPairs3 a₀ b₀ a₁ b₁ a₂ b₂
        (Fin.zero_le _) (by dsimp [b₀, a₁]; omega) (Fin.le_def.mpr (by dsimp [a₁, b₁]; omega))
        (by dsimp [b₁, a₂]; omega) (Fin.le_def.mpr (by dsimp [a₂, b₂]; omega))
      refine ⟨_, ⟨hl, ‹_›, h0in rfl⟩, fun i ↦ ?_⟩
      fin_cases i <;> dsimp <;> simp only [h0b, h1a, h1b, h2a, h2b, b₀, a₁, b₁, a₂, b₂] <;> omega)

private lemma card_case3b (n : ℕ) :
    (Finset.univ.filter (IsThresholdCase3b (n := n))).card = Nat.choose (n - 1) 5 :=
  card_filter_eq_choose_of_natVec (IsThresholdCase3b (n := n))
    (fun T ↦ ![bMin T 0 - 1, bMax T 0, bMin T 1 - 1, bMin T 2 - 2, bMax T 2 - 1])
    (fun T ⟨h3, hn, h0, _⟩ i ↦ by
      have _ := hn; have := bMin_zero_pos T h0 (by omega); have := bchain3 T h3
      fin_cases i <;> dsimp <;> omega)
    (fun T ⟨h3, hn, h0, hc1⟩ ↦ Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
      have _ := hn; have := bMin_zero_pos T h0 (by omega); have := bchain3 T h3
      have := bMin_eq_bMax_of_card_one T (r := 1) (by omega) hc1
      fin_cases i <;> dsimp <;> omega)
    (fun T₁ T₂ ⟨h3₁, hn₁, h0₁, hc₁⟩ ⟨h3₂, hn₂, h0₂, hc₂⟩ heq ↦ by
      have _ := hn₁; have _ := hn₂
      have := bMin_zero_pos T₁ h0₁ (by omega); have := bMin_zero_pos T₂ h0₂ (by omega)
      have := bchain3 T₁ h3₁; have := bchain3 T₂ h3₂
      have := bMin_eq_bMax_of_card_one T₁ (r := 1) (by omega) hc₁
      have := bMin_eq_bMax_of_card_one T₂ (r := 1) (by omega) hc₂
      obtain ⟨e0, e1, e2, e3, e4⟩ := fin5_coords heq; dsimp at e0 e1 e2 e3 e4
      exact eq_of_blocks3_bMin_bMax h3₁ h3₂
        ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩)
    (fun s hsm ↦ by
      have h01 := Fin.lt_def.mp (hsm (by decide : (0 : Fin 5) < 1))
      have h12 := Fin.lt_def.mp (hsm (by decide : (1 : Fin 5) < 2))
      have h23 := Fin.lt_def.mp (hsm (by decide : (2 : Fin 5) < 3))
      have h34 := Fin.lt_def.mp (hsm (by decide : (3 : Fin 5) < 4))
      have h4n : (s 4).val + 1 < n := by have := (s 4).isLt; omega
      have _ : NeZero n := ⟨by omega⟩
      let a₀ : Fin n := ⟨(s 0).val + 1, by omega⟩; let b₀ : Fin n := ⟨(s 1).val, by omega⟩
      let a₁ : Fin n := ⟨(s 2).val + 1, by omega⟩
      let a₂ : Fin n := ⟨(s 3).val + 2, by omega⟩; let b₂ : Fin n := ⟨(s 4).val + 1, h4n⟩
      let T := blocksOfPairs [(a₀, b₀), (a₁, a₁), (a₂, b₂)]
      obtain ⟨hl, h0a, h0b, h1a, h1b, h2a, h2b, _, h0not⟩ := blocksOfPairs3 a₀ b₀ a₁ a₁ a₂ b₂
        (Fin.le_def.mpr (by dsimp [a₀, b₀]; omega)) (by dsimp [b₀, a₁]; omega) le_rfl
        (by dsimp [a₁, a₂]; omega) (Fin.le_def.mpr (by dsimp [a₂, b₂]; omega))
      have hlen3 : (blocks T).length = 3 := hl
      have hc1 : ((blocks T)[1]'(by omega)).card = 1 := by
        dsimp only [T] at *; rw [card_getElem_blocks_eq, h1a, h1b]; omega
      refine ⟨T, ⟨hl, ‹_›, h0not (by dsimp [a₀]; omega), hc1⟩, fun i ↦ ?_⟩
      fin_cases i <;> dsimp <;>
        simp only [T, h0a, h0b, h1a, h2a, h2b, a₀, b₀, a₁, a₂, b₂] <;> omega)

private lemma card_case3c (n : ℕ) :
    (Finset.univ.filter (IsThresholdCase3c (n := n))).card = Nat.choose (n - 2) 5 :=
  card_filter_eq_choose_of_natVec (IsThresholdCase3c (n := n))
    (fun T ↦ ![bMin T 0 - 1, bMax T 0, bMax T 1 - 2, bMin T 2 - 3, bMax T 2 - 2])
    (fun T ⟨h3, hn, h0, hc1, _⟩ i ↦ by
      have _ := hn; have := bMin_zero_pos T h0 (by omega); have := bchain3 T h3
      have := bMin_lt_bMax_of_two_le_card T (r := 1) (by omega) hc1
      fin_cases i <;> dsimp <;> omega)
    (fun T ⟨h3, hn, h0, hc1, hg1⟩ ↦ Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
      have _ := hn; have := bMin_zero_pos T h0 (by omega); have := bchain3 T h3
      have := bMin_lt_bMax_of_two_le_card T (r := 1) (by omega) hc1
      have hgap := (card_gap1_of_zero_notMem h0 (by omega)).symm.trans hg1
      fin_cases i <;> dsimp <;> omega)
    (fun T₁ T₂ ⟨h3₁, hn₁, h0₁, _, hg₁⟩ ⟨h3₂, hn₂, h0₂, _, hg₂⟩ heq ↦ by
      have _ := hn₁; have _ := hn₂
      have := bMin_zero_pos T₁ h0₁ (by omega); have := bMin_zero_pos T₂ h0₂ (by omega)
      have := bchain3 T₁ h3₁; have := bchain3 T₂ h3₂
      have := (card_gap1_of_zero_notMem h0₁ (by omega)).symm.trans hg₁
      have := (card_gap1_of_zero_notMem h0₂ (by omega)).symm.trans hg₂
      obtain ⟨e0, e1, e2, e3, e4⟩ := fin5_coords heq; dsimp at e0 e1 e2 e3 e4
      exact eq_of_blocks3_bMin_bMax h3₁ h3₂
        ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩)
    (fun s hsm ↦ by
      have h01 := Fin.lt_def.mp (hsm (by decide : (0 : Fin 5) < 1))
      have h12 := Fin.lt_def.mp (hsm (by decide : (1 : Fin 5) < 2))
      have h23 := Fin.lt_def.mp (hsm (by decide : (2 : Fin 5) < 3))
      have h34 := Fin.lt_def.mp (hsm (by decide : (3 : Fin 5) < 4))
      have h4n : (s 4).val + 2 < n := by have := (s 4).isLt; omega
      have _ : NeZero n := ⟨by omega⟩
      let a₀ : Fin n := ⟨(s 0).val + 1, by omega⟩; let b₀ : Fin n := ⟨(s 1).val, by omega⟩
      let a₁ : Fin n := ⟨(s 1).val + 2, by omega⟩; let b₁ : Fin n := ⟨(s 2).val + 2, by omega⟩
      let a₂ : Fin n := ⟨(s 3).val + 3, by omega⟩; let b₂ : Fin n := ⟨(s 4).val + 2, h4n⟩
      let T := blocksOfPairs [(a₀, b₀), (a₁, b₁), (a₂, b₂)]
      obtain ⟨hl, h0a, h0b, h1a, h1b, h2a, h2b, _, h0not⟩ := blocksOfPairs3 a₀ b₀ a₁ b₁ a₂ b₂
        (Fin.le_def.mpr (by dsimp [a₀, b₀]; omega)) (by dsimp [b₀, a₁]; omega)
        (Fin.le_def.mpr (by dsimp [a₁, b₁]; omega)) (by dsimp [b₁, a₂]; omega)
        (Fin.le_def.mpr (by dsimp [a₂, b₂]; omega))
      have h0T : (0 : Fin n) ∉ T := h0not (by dsimp [a₀]; omega)
      have hlen3 : (blocks T).length = 3 := hl
      have hc1 : 2 ≤ ((blocks T)[1]'(by omega)).card := by
        dsimp only [T] at *; rw [card_getElem_blocks_eq, h1a, h1b]; dsimp [a₁, b₁]; omega
      have hg1 : ((gaps T)[1]'(lt_length_gaps_of_zero_notMem h0T (by omega))).card = 1 := by
        dsimp only [T] at *; rw [card_gap1_of_zero_notMem h0T (by omega), h0b, h1a]
        dsimp [b₀, a₁]; omega
      refine ⟨T, ⟨hl, ‹_›, h0T, hc1, hg1⟩, fun i ↦ ?_⟩
      fin_cases i <;> dsimp <;>
        simp only [T, h0a, h0b, h1b, h2a, h2b, a₀, b₀, b₁, a₂, b₂] <;> omega)

private lemma card_case4a (n : ℕ) :
    (Finset.univ.filter (IsThresholdCase4a (n := n))).card = Nat.choose (n - 1) 6 :=
  card_filter_eq_choose_of_natVec (IsThresholdCase4a (n := n))
    (fun T ↦ ![bMax T 0, bMin T 1 - 1, bMax T 1, bMin T 2 - 1, bMin T 3 - 2, bMax T 3 - 1])
    (fun T ⟨h4, hn, _⟩ i ↦ by
      have _ := hn; have := bchain4 T h4; fin_cases i <;> dsimp <;> omega)
    (fun T ⟨h4, hn, _, hc2⟩ ↦ Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
      have _ := hn; have := bchain4 T h4; have := bMin_eq_bMax_of_card_one T (r := 2) (by omega) hc2
      fin_cases i <;> dsimp <;> omega)
    (fun T₁ T₂ ⟨h4₁, hn₁, h0₁, hc₁⟩ ⟨h4₂, hn₂, h0₂, hc₂⟩ heq ↦ by
      have _ := hn₁; have _ := hn₂
      have := bMin_zero_eq_zero T₁ h0₁ (by omega); have := bMin_zero_eq_zero T₂ h0₂ (by omega)
      have := bchain4 T₁ h4₁; have := bchain4 T₂ h4₂
      have := bMin_eq_bMax_of_card_one T₁ (r := 2) (by omega) hc₁
      have := bMin_eq_bMax_of_card_one T₂ (r := 2) (by omega) hc₂
      have hv := fun i : Fin 6 ↦ congrFun heq i
      have e0 := hv 0; have e1 := hv 1; have e2 := hv 2; have e3 := hv 3
      have e4 := hv 4; have e5 := hv 5; dsimp at e0 e1 e2 e3 e4 e5
      exact eq_of_bMin_bMax_eq (by omega) fun i hi ↦ by
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> omega)
    (fun s hsm ↦ by
      have h01 := Fin.lt_def.mp (hsm (by decide : (0 : Fin 6) < 1))
      have h12 := Fin.lt_def.mp (hsm (by decide : (1 : Fin 6) < 2))
      have h23 := Fin.lt_def.mp (hsm (by decide : (2 : Fin 6) < 3))
      have h34 := Fin.lt_def.mp (hsm (by decide : (3 : Fin 6) < 4))
      have h45 := Fin.lt_def.mp (hsm (by decide : (4 : Fin 6) < 5))
      have h5n : (s 5).val + 1 < n := by have := (s 5).isLt; omega
      have _ : NeZero n := ⟨by omega⟩
      let a₀ : Fin n := 0; let b₀ : Fin n := ⟨(s 0).val, by omega⟩
      let a₁ : Fin n := ⟨(s 1).val + 1, by omega⟩; let b₁ : Fin n := ⟨(s 2).val, by omega⟩
      let a₂ : Fin n := ⟨(s 3).val + 1, by omega⟩
      let a₃ : Fin n := ⟨(s 4).val + 2, by omega⟩; let b₃ : Fin n := ⟨(s 5).val + 1, h5n⟩
      let T := blocksOfPairs [(a₀, b₀), (a₁, b₁), (a₂, a₂), (a₃, b₃)]
      obtain ⟨hl, _, h0b, h1a, h1b, h2a, h2b, h3a, h3b, h0in⟩ :=
        blocksOfPairs4 a₀ b₀ a₁ b₁ a₂ a₂ a₃ b₃ (Fin.zero_le _) (by dsimp [b₀, a₁]; omega)
          (Fin.le_def.mpr (by dsimp [a₁, b₁]; omega)) (by dsimp [b₁, a₂]; omega) le_rfl
          (by dsimp [a₂, a₃]; omega) (Fin.le_def.mpr (by dsimp [a₃, b₃]; omega))
      have hlen4 : (blocks T).length = 4 := hl
      have hc2 : ((blocks T)[2]'(by omega)).card = 1 := by
        dsimp only [T] at *; rw [card_getElem_blocks_eq, h2a, h2b]; omega
      refine ⟨T, ⟨hl, ‹_›, h0in rfl, hc2⟩, fun i ↦ ?_⟩
      fin_cases i <;> dsimp <;>
        simp only [T, h0b, h1a, h1b, h2a, h3a, h3b, b₀, a₁, b₁, a₂, a₃, b₃] <;> omega)

private lemma card_case4b (n : ℕ) :
    (Finset.univ.filter (IsThresholdCase4b (n := n))).card = Nat.choose (n - 2) 6 :=
  card_filter_eq_choose_of_natVec (IsThresholdCase4b (n := n))
    (fun T ↦ ![bMax T 0, bMin T 1 - 1, bMax T 1, bMax T 2 - 2, bMin T 3 - 3, bMax T 3 - 2])
    (fun T ⟨h4, hn, _, hc2, _⟩ i ↦ by
      have _ := hn; have := bchain4 T h4
      have := bMin_lt_bMax_of_two_le_card T (r := 2) (by omega) hc2
      fin_cases i <;> dsimp <;> omega)
    (fun T ⟨h4, hn, h0, hc2, hg, hg1⟩ ↦ Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
      have _ := hn; have := bchain4 T h4
      have := bMin_lt_bMax_of_two_le_card T (r := 2) (by omega) hc2
      obtain ⟨_, hgap⟩ := card_gap1_of_zero_mem h0 (by omega)
      have := hgap.symm.trans hg1; fin_cases i <;> dsimp <;> omega)
    (fun T₁ T₂ ⟨h4₁, hn₁, h0₁, _, _, hg₁⟩ ⟨h4₂, hn₂, h0₂, _, _, hg₂⟩ heq ↦ by
      have _ := hn₁; have _ := hn₂
      have := bMin_zero_eq_zero T₁ h0₁ (by omega); have := bMin_zero_eq_zero T₂ h0₂ (by omega)
      have := bchain4 T₁ h4₁; have := bchain4 T₂ h4₂
      obtain ⟨_, hgap₁⟩ := card_gap1_of_zero_mem h0₁ (by omega)
      obtain ⟨_, hgap₂⟩ := card_gap1_of_zero_mem h0₂ (by omega)
      have := hgap₁.symm.trans hg₁; have := hgap₂.symm.trans hg₂
      have hv := fun i : Fin 6 ↦ congrFun heq i
      have e0 := hv 0; have e1 := hv 1; have e2 := hv 2; have e3 := hv 3
      have e4 := hv 4; have e5 := hv 5; dsimp at e0 e1 e2 e3 e4 e5
      exact eq_of_bMin_bMax_eq (by omega) fun i hi ↦ by
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> omega)
    (fun s hsm ↦ by
      have h01 := Fin.lt_def.mp (hsm (by decide : (0 : Fin 6) < 1))
      have h12 := Fin.lt_def.mp (hsm (by decide : (1 : Fin 6) < 2))
      have h23 := Fin.lt_def.mp (hsm (by decide : (2 : Fin 6) < 3))
      have h34 := Fin.lt_def.mp (hsm (by decide : (3 : Fin 6) < 4))
      have h45 := Fin.lt_def.mp (hsm (by decide : (4 : Fin 6) < 5))
      have h5n : (s 5).val + 2 < n := by have := (s 5).isLt; omega
      have _ : NeZero n := ⟨by omega⟩
      let a₀ : Fin n := 0; let b₀ : Fin n := ⟨(s 0).val, by omega⟩
      let a₁ : Fin n := ⟨(s 1).val + 1, by omega⟩; let b₁ : Fin n := ⟨(s 2).val, by omega⟩
      let a₂ : Fin n := ⟨(s 2).val + 2, by omega⟩; let b₂ : Fin n := ⟨(s 3).val + 2, by omega⟩
      let a₃ : Fin n := ⟨(s 4).val + 3, by omega⟩; let b₃ : Fin n := ⟨(s 5).val + 2, h5n⟩
      let T := blocksOfPairs [(a₀, b₀), (a₁, b₁), (a₂, b₂), (a₃, b₃)]
      obtain ⟨hl, _, h0b, h1a, h1b, h2a, h2b, h3a, h3b, h0in⟩ :=
        blocksOfPairs4 a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ (Fin.zero_le _) (by dsimp [b₀, a₁]; omega)
          (Fin.le_def.mpr (by dsimp [a₁, b₁]; omega)) (by dsimp [b₁, a₂]; omega)
          (Fin.le_def.mpr (by dsimp [a₂, b₂]; omega)) (by dsimp [b₂, a₃]; omega)
          (Fin.le_def.mpr (by dsimp [a₃, b₃]; omega))
      have h0T := h0in rfl
      have hlen4 : (blocks T).length = 4 := hl
      have hc2 : 2 ≤ ((blocks T)[2]'(by omega)).card := by
        dsimp only [T] at *; rw [card_getElem_blocks_eq, h2a, h2b]; dsimp [a₂, b₂]; omega
      obtain ⟨hg, hgap⟩ := card_gap1_of_zero_mem h0T (by omega)
      have hg1 : ((gaps T)[1]'hg).card = 1 := by
        dsimp only [T] at *; rw [hgap, h1b, h2a]; dsimp [b₁, a₂]; omega
      refine ⟨T, ⟨hl, ‹_›, h0T, hc2, hg, hg1⟩, fun i ↦ ?_⟩
      fin_cases i <;> dsimp <;>
        simp only [T, h0b, h1a, h1b, h2b, h3a, h3b, b₀, a₁, b₁, b₂, a₃, b₃] <;> omega)

/-! ### Section 4: Pascal Identity and Asymptotic Vanishing -/

/-- Pascal identity simplifying the seven-class threshold enumeration sum
(`submission.tex`, L788). -/
theorem pascal_threshold_enumeration_identity (n : ℕ) :
    Nat.choose (n + 1) 2 + Nat.choose (n + 1) 4 + Nat.choose n 5 +
        Nat.choose (n - 1) 5 + Nat.choose (n - 2) 5 + Nat.choose (n - 1) 6 +
        Nat.choose (n - 2) 6 =
      Nat.choose (n + 1) 2 + Nat.choose (n + 1) 4 + Nat.choose (n + 1) 6 +
        Nat.choose (n - 1) 6 := by
  rcases n with _ | _ | m
  · decide
  · decide
  · have h1 := (Nat.choose_succ_succ' m 5).symm
    have h2 := (Nat.choose_succ_succ' (m + 1) 5).symm
    have h3 := (Nat.choose_succ_succ' (m + 2) 5).symm
    simp only [Nat.reduceAdd, Nat.add_assoc] at h1 h2 h3 ⊢
    rw [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]; omega

/-- Exact threshold enumeration theorem: the number of subsets
`T ⊆ Fin n` satisfying `IsThresholdBlockPattern` equals
$\binom{n+1}{2} + \binom{n+1}{4} + \binom{n+1}{6} + \binom{n-1}{6}$. -/
theorem card_isThresholdBlockPattern (n : ℕ) :
    (Finset.univ.filter (IsThresholdBlockPattern (n := n))).card =
      Nat.choose (n + 1) 2 + Nat.choose (n + 1) 4 + Nat.choose (n + 1) 6 +
        Nat.choose (n - 1) 6 := by
  let S1 := Finset.univ.filter (IsThresholdCase1 (n := n))
  let S2 := Finset.univ.filter (IsThresholdCase2 (n := n))
  let S3a := Finset.univ.filter (IsThresholdCase3a (n := n))
  let S3b := Finset.univ.filter (IsThresholdCase3b (n := n))
  let S3c := Finset.univ.filter (IsThresholdCase3c (n := n))
  let S4a := Finset.univ.filter (IsThresholdCase4a (n := n))
  let S4b := Finset.univ.filter (IsThresholdCase4b (n := n))
  have hunion : Finset.univ.filter (IsThresholdBlockPattern (n := n)) =
      S1 ∪ S2 ∪ S3a ∪ S3b ∪ S3c ∪ S4a ∪ S4b := by
    ext T; simp only [S1, S2, S3a, S3b, S3c, S4a, S4b, Finset.mem_filter, Finset.mem_union,
      Finset.mem_univ, true_and, IsThresholdBlockPattern]; tauto
  let hd (P Q : Finset (Fin n) → Prop) [DecidablePred P] [DecidablePred Q]
      (h : ∀ T, P T → Q T → False) :
      Disjoint (Finset.univ.filter P) (Finset.univ.filter Q) :=
    Finset.disjoint_left.mpr fun T h1 h2 ↦
      h T (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have h12 : Disjoint S1 S2 := hd _ _ fun _ h1 h2 ↦ by
    rw [IsThresholdCase1, IsThresholdCase2] at *; omega
  have h12_3a : Disjoint (S1 ∪ S2) S3a := Finset.disjoint_union_left.mpr
    ⟨hd _ _ fun _ h1 ⟨h2, _⟩ ↦ by rw [IsThresholdCase1] at h1; omega,
     hd _ _ fun _ h1 ⟨h2, _⟩ ↦ by rw [IsThresholdCase2] at h1; omega⟩
  have h3a_3b : Disjoint (S1 ∪ S2 ∪ S3a) S3b := Finset.disjoint_union_left.mpr
    ⟨Finset.disjoint_union_left.mpr
      ⟨hd _ _ fun _ h1 ⟨h2, _⟩ ↦ by rw [IsThresholdCase1] at h1; omega,
       hd _ _ fun _ h1 ⟨h2, _⟩ ↦ by rw [IsThresholdCase2] at h1; omega⟩,
     hd _ _ fun _ ⟨_, hn1, h01⟩ ⟨_, hn2, h02, _⟩ ↦ h02 (Subsingleton.elim hn1 hn2 ▸ h01)⟩
  have h3b_3c : Disjoint (S1 ∪ S2 ∪ S3a ∪ S3b) S3c := Finset.disjoint_union_left.mpr
    ⟨Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
      ⟨hd _ _ fun _ h1 ⟨h2, _⟩ ↦ by rw [IsThresholdCase1] at h1; omega,
       hd _ _ fun _ h1 ⟨h2, _⟩ ↦ by rw [IsThresholdCase2] at h1; omega⟩,
       hd _ _ fun _ ⟨_, hn1, h01⟩ ⟨_, hn2, h02, _⟩ ↦ h02 (Subsingleton.elim hn1 hn2 ▸ h01)⟩,
     hd _ _ fun _ ⟨_, _, _, hc1⟩ ⟨_, _, _, hc2, _⟩ ↦ by omega⟩
  have h3c_4a : Disjoint (S1 ∪ S2 ∪ S3a ∪ S3b ∪ S3c) S4a :=
    Finset.disjoint_left.mpr fun T h1 h2 ↦ by
      simp only [S1, S2, S3a, S3b, S3c, S4a, Finset.mem_union, Finset.mem_filter, IsThresholdCase1,
        IsThresholdCase2, IsThresholdCase3a, IsThresholdCase3b, IsThresholdCase3c,
        IsThresholdCase4a] at h1 h2
      obtain ⟨_, _, _⟩ := h2
      rcases h1 with (((⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h, _⟩) | ⟨_, h, _⟩) | ⟨_, h, _⟩ <;> omega
  have h4a_4b : Disjoint (S1 ∪ S2 ∪ S3a ∪ S3b ∪ S3c ∪ S4a) S4b :=
    Finset.disjoint_left.mpr fun T h1 h2 ↦ by
      simp only [S1, S2, S3a, S3b, S3c, S4a, S4b, Finset.mem_union, Finset.mem_filter,
        IsThresholdCase1, IsThresholdCase2, IsThresholdCase3a, IsThresholdCase3b,
        IsThresholdCase3c, IsThresholdCase4a, IsThresholdCase4b] at h1 h2
      obtain ⟨_, _, _, _, hc2, _⟩ := h2
      rcases h1 with
          ((((⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h, _⟩) | ⟨_, h, _⟩) | ⟨_, h, _⟩) | ⟨_, _, _, _, hc1⟩ <;>
        omega
  rw [hunion, Finset.card_union_of_disjoint h4a_4b, Finset.card_union_of_disjoint h3c_4a,
    Finset.card_union_of_disjoint h3b_3c, Finset.card_union_of_disjoint h3a_3b,
    Finset.card_union_of_disjoint h12_3a, Finset.card_union_of_disjoint h12,
    card_case1, card_case2, card_case3a, card_case3b, card_case3c, card_case4a, card_case4b]
  exact pascal_threshold_enumeration_identity n

/-- **Asymptotic threshold density**: almost all shifted matroids are
not threshold. -/
theorem tendsto_threshold_div_shifted_atTop :
    Filter.Tendsto
      (fun n : ℕ ↦
        ((Nat.choose (n + 1) 2 + Nat.choose (n + 1) 4 + Nat.choose (n + 1) 6 +
            Nat.choose (n - 1) 6 : ℝ) / ((2 : ℝ) ^ n - 1)))
      Filter.atTop (nhds 0) := by
  let g : ℕ → ℝ := fun n ↦ 16 * (((n + 1 : ℝ) ^ 6) / (2 : ℝ) ^ (n + 1))
  have hg : Filter.Tendsto g Filter.atTop (nhds 0) := by
    have h0 := (tendsto_pow_const_div_const_pow_of_one_lt (6 : ℕ) (by norm_num : (1 : ℝ) < 2)).comp
      (Filter.tendsto_add_atTop_nat 1)
    simpa [g] using h0.const_mul (16 : ℝ)
  refine squeeze_zero' (Filter.Eventually.of_forall fun n ↦ ?_) ?_ hg
  · by_cases hn : n = 0
    · subst hn; norm_num
    · have hpow : (1 : ℝ) < (2 : ℝ) ^ n := one_lt_pow₀ (by norm_num) hn; positivity
  · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have ch_le : ∀ k ≤ 6, Nat.choose (n + 1) k ≤ (n + 1) ^ 6 := fun k hk ↦
      (Nat.choose_le_pow (n + 1) k).trans (Nat.pow_le_pow_right (by omega) hk)
    have hnum_le : ((Nat.choose (n + 1) 2 + Nat.choose (n + 1) 4 + Nat.choose (n + 1) 6 +
        Nat.choose (n - 1) 6 : ℕ) : ℝ) ≤ 4 * (n + 1 : ℝ) ^ 6 := by
      have hc2 := ch_le 2 (by decide); have hc4 := ch_le 4 (by decide)
      have hc6 := ch_le 6 (by decide)
      have hc6' := (Nat.choose_le_choose 6 (by omega : n - 1 ≤ n + 1)).trans hc6
      exact_mod_cast (by omega : Nat.choose (n + 1) 2 + Nat.choose (n + 1) 4 +
        Nat.choose (n + 1) 6 + Nat.choose (n - 1) 6 ≤ 4 * (n + 1) ^ 6)
    have hpow2 : (2 : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast Nat.le_self_pow (by omega) 2
    have hden_ge : (1 / 2 : ℝ) * (2 : ℝ) ^ n ≤ (2 : ℝ) ^ n - 1 := by linarith
    have hden_pos : 0 < (1 / 2 : ℝ) * (2 : ℝ) ^ n := by positivity
    calc ((Nat.choose (n + 1) 2 + Nat.choose (n + 1) 4 + Nat.choose (n + 1) 6 +
            Nat.choose (n - 1) 6 : ℝ) / ((2 : ℝ) ^ n - 1))
        ≤ (4 * (n + 1 : ℝ) ^ 6) / ((1 / 2 : ℝ) * (2 : ℝ) ^ n) := by gcongr; exact_mod_cast hnum_le
      _ = g n := by simp only [g, pow_succ]; ring

end Papers.arxiv_2408_07810
