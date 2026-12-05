module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gianni Bosi, Asier Estevan, Magali Zuanon,
   "Partial representations of orderings", arXiv:2401.13383, https://arxiv.org/abs/2401.13383,
   DOI: https://doi.org/10.1142/S0218488518500228. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.Bases
public import Mathlib.Topology.Order.Basic
public import Papers.arxiv_2401_13383.Defs

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Two-Line Topological Preorder Counterexample

This module formalizes Example `\label{counterexample}` (`main.tex` L997–1117) of Bosi, Estevan,
and Zuanon, *Partial representations of orderings* (`arXiv:2401.13383`), under standard Lean
axioms.

## Source correspondence

- `main.tex` L997–1117: `exCounterStrict`, `exCounterRel`,
  `exCounterPreorder`, `preorderWidth_exCounterRel`, `hasPreorderWidth_exCounterRel`,
  `isNearCompletePreorder_exCounterRel`, `exCounterTop`, `isOpen_interval_orderTopology_exCounter`,
  `nhds_exCounterTop_eq_orderTopology`, `mem_nhds_exCounterTop_zero_iff`,
  `secondCountableTopology_exCounterTop`, `not_isClosed_upContourSet_exCounter`,
  `not_isOpen_lowerStrictSet_exCounter`, `not_isContinuousPFun_exCounterU3Raw`,
  `isContinuousPartialRichterPelegRep_exCounter`,
  `not_exists_continuous_isMultiUtilityRep_exCounter`,
  `not_exists_continuous_isRichterPelegMultiUtilityRep_exCounter`.

## Formalization Notes

- Example `\label{counterexample}` (`main.tex` L1086–1098): the unshifted formula `exCounterU3Raw`
  is discontinuous at `(0, 0)` (`not_isContinuousPFun_exCounterU3Raw`); subtracting `1` on the
  upper branch (`exCounterU3`, `exCounterU4`) restores continuity while preserving all comparisons
  (`isContinuousPartialRichterPelegRep_exCounter`).
-/

public section

namespace Papers.arxiv_2401_13383

open Filter Order Prod Set Topology

section TwoLineCounterexample

/-- Strict two-line relation on `ℝ × Bool`: `(x, i) ≺ (y, j)` iff either `i = j` and `x < y`, or
`i ≠ j`, `x ≤ 0`, and `1 < y`. -/
def exCounterStrict (a b : ℝ × Bool) : Prop :=
  (a.1 < b.1 ∧ a.2 = b.2) ∨ (a.1 ≤ 0 ∧ 1 < b.1 ∧ a.2 ≠ b.2)
@[simp, grind =] lemma exCounterStrict_iff {a b : ℝ × Bool} :
    exCounterStrict a b ↔ (a.1 < b.1 ∧ a.2 = b.2) ∨ (a.1 ≤ 0 ∧ 1 < b.1 ∧ a.2 ≠ b.2) := Iff.rfl
/-- Reflexive closure of `exCounterStrict` on `ℝ × Bool`. -/
def exCounterRel (a b : ℝ × Bool) : Prop := a = b ∨ exCounterStrict a b
@[simp, grind =] lemma exCounterRel_iff {a b : ℝ × Bool} :
    exCounterRel a b ↔ a = b ∨ exCounterStrict a b := Iff.rfl

private lemma exCounterStrict_irrefl (a : ℝ × Bool) : ¬ exCounterStrict a a :=
  fun h ↦ h.elim (fun ⟨h, _⟩ ↦ lt_irrefl _ h) fun ⟨_, _, h⟩ ↦ h rfl
private lemma exCounterStrict_asymm {a b : ℝ × Bool} (hab : exCounterStrict a b) :
    ¬ exCounterStrict b a := by
  rcases hab with ⟨hlt, heq⟩ | ⟨hle, hgt, hne⟩ <;> rintro (⟨hlt', heq'⟩ | ⟨hle', _, hne'⟩); exacts
    [lt_asymm hlt hlt', hne' heq.symm, hne heq'.symm, by linarith]
private lemma exCounterStrict_trans {a b c : ℝ × Bool} (hab : exCounterStrict a b)
    (hbc : exCounterStrict b c) : exCounterStrict a c := by
  rcases hab with ⟨h1, e1⟩ | ⟨ha0, hb1, ne1⟩ <;> rcases hbc with ⟨h2, e2⟩ | ⟨hb0, hc1, ne2⟩; exacts
    [Or.inl ⟨h1.trans h2, e1.trans e2⟩, Or.inr ⟨h1.le.trans hb0, hc1, e1 ▸ ne2⟩,
      Or.inr ⟨ha0, hb1.trans h2, e2 ▸ ne1⟩, by linarith]

/-- `exCounterRel` is a preorder on `ℝ × Bool`. -/
theorem isPreorder_exCounterRel : IsPreorder (ℝ × Bool) exCounterRel :=
  { refl := fun _ ↦ Or.inl rfl
    trans := fun _ _ _ hab hbc ↦ hab.elim (fun e ↦ e ▸ hbc) fun hab' ↦
      hbc.elim (fun e ↦ e ▸ Or.inr hab') fun hbc' ↦ Or.inr (exCounterStrict_trans hab' hbc') }
local instance instIsPreorderExCounterRel : IsPreorder (ℝ × Bool) exCounterRel :=
  isPreorder_exCounterRel

/-- `exCounterRel` is antisymmetric. -/
theorem exCounterRel_antisymm {a b : ℝ × Bool} (hab : exCounterRel a b)
    (hba : exCounterRel b a) : a = b :=
  hab.elim id fun hab' ↦ hba.elim Eq.symm fun hba' ↦ (exCounterStrict_asymm hab' hba').elim

/-- The strict part of `exCounterRel` coincides with `exCounterStrict`. -/
@[grind =] lemma strictPart_exCounterRel_iff {a b : ℝ × Bool} :
    StrictPart exCounterRel a b ↔ exCounterStrict a b := by
  rw [strictPart_iff, exCounterRel_iff, exCounterRel_iff]
  exact ⟨fun ⟨hab, hnba⟩ ↦ hab.resolve_left fun e ↦ hnba (Or.inl e.symm),
    fun hab ↦ ⟨Or.inr hab, fun h ↦ h.elim (fun e ↦ exCounterStrict_irrefl b (e ▸ hab))
      (exCounterStrict_asymm hab)⟩⟩

/-- Bundled `Preorder` structure on `ℝ × Bool` induced by `exCounterRel` and `exCounterStrict`. -/
@[instance_reducible] def exCounterPreorder : Preorder (ℝ × Bool) where
  le := exCounterRel
  lt := exCounterStrict
  le_refl _ := Or.inl rfl
  le_trans _ _ _ := isPreorder_exCounterRel.trans _ _ _
  lt_iff_le_not_ge _ _ := (strictPart_exCounterRel_iff).symm.trans strictPart_iff

/-- `exCounterRel` has no isolated points. -/
theorem isolatedPoints_exCounterRel : isolatedPoints exCounterRel = ∅ := by
  ext x; simp only [mem_isolatedPoints_iff, isRelIsolated_iff, mem_empty_iff_false, iff_false]
  intro h
  have h1 := h (y := (x.1 + 1, x.2)) (fun heq ↦ by linarith [congr_arg Prod.fst heq])
  exact h1.1 (Or.inr (Or.inl ⟨by linarith, rfl⟩))

/-- The width of `(ℝ × Bool, exCounterRel)` is `2`, hence `exCounterRel` is near-complete. -/
theorem preorderWidth_exCounterRel :
    preorderWidth exCounterRel = 2 ∧ IsNearComplete exCounterRel := by
  have hw : preorderWidth exCounterRel = 2 := le_antisymm
    (by
      rw [preorderWidth_def]; refine iSup₂_le fun Y hY ↦ ?_
      rw [isStrictAntichain_iff] at hY
      have hinj : Function.Injective (fun y : Y ↦ y.1.2) := fun ⟨a, ha⟩ ⟨b, hb⟩ heq ↦ by
        apply Subtype.ext; by_contra hne
        exact (lt_or_gt_of_ne fun hf ↦ hne (Prod.ext hf heq)).elim
          (fun h ↦ hY ha hb (strictPart_exCounterRel_iff.mpr (Or.inl ⟨h, heq⟩)))
          fun h ↦ hY hb ha (strictPart_exCounterRel_iff.mpr (Or.inl ⟨h, heq.symm⟩))
      exact (ENat.card_le_card_of_injective hinj).trans_eq
        (by rw [ENat.card_eq_coe_fintype_card, Fintype.card_bool]; rfl))
    (Set.encard_pair (by simp : ((0 : ℝ), false) ≠ (0, true)) ▸
      encard_le_preorderWidth (by
        rw [isStrictAntichain_iff]; rintro a (rfl | rfl) b (rfl | rfl) hsp <;>
          (rcases strictPart_exCounterRel_iff.mp hsp with ⟨h, _⟩ | ⟨_, h, _⟩ <;> linarith)))
  exact ⟨hw, isNearComplete_iff.mpr (hw ▸ ENat.natCast_lt_top 2)⟩

/-- `exCounterRel` has canonical preorder width `2` (`Order.HasPreorderWidth exCounterRel 2`). -/
theorem hasPreorderWidth_exCounterRel : HasPreorderWidth exCounterRel 2 := by
  have : Std.Antisymm exCounterRel := ⟨fun _ _ ↦ exCounterRel_antisymm⟩
  refine hasPreorderWidth_of_preorderWidth_eq preorderWidth_exCounterRel.1
    ⟨{(0, false), (0, true)}, Set.toFinite _, ?_,
      Set.ncard_pair (by simp : ((0 : ℝ), false) ≠ (0, true))⟩
  rw [isStrictAntichain_iff]
  rintro a (rfl | rfl) b (rfl | rfl) hsp <;>
    (rcases strictPart_exCounterRel_iff.mp hsp with ⟨h, _⟩ | ⟨_, h, _⟩ <;> linarith)

/-- `exCounterRel` is near-complete (`Order.IsNearCompletePreorder exCounterRel`). -/
theorem isNearCompletePreorder_exCounterRel : IsNearCompletePreorder exCounterRel :=
  have : Std.Antisymm exCounterRel := ⟨fun _ _ ↦ exCounterRel_antisymm⟩
  (isNearComplete_of_hasPreorderWidth hasPreorderWidth_exCounterRel).1

/-- Modified order topology on `ℝ × Bool` with Euclidean neighborhoods away from `0` and coupled
neighborhoods `(-ε, ε) × {i} ∪ (1, 1 + ε) × {!i}` at `(0, i)`. -/
@[instance_reducible] def exCounterTop : TopologicalSpace (ℝ × Bool) where
  IsOpen S :=
    (∀ x : ℝ, x ≠ 0 → ∀ i : Bool, (x, i) ∈ S → ∃ ε > 0, ∀ y : ℝ, |y - x| < ε → (y, i) ∈ S) ∧
    (∀ i : Bool, (0, i) ∈ S → ∃ ε > 0,
      (∀ x : ℝ, |x| < ε → (x, i) ∈ S) ∧ (∀ y : ℝ, 1 < y → y < 1 + ε → (y, !i) ∈ S))
  isOpen_univ := ⟨fun _ _ _ _ ↦ ⟨1, zero_lt_one, fun _ _ ↦ trivial⟩,
    fun _ _ ↦ ⟨1, zero_lt_one, fun _ _ ↦ trivial, fun _ _ _ ↦ trivial⟩⟩
  isOpen_inter S T hS hT := ⟨fun x hx i ⟨hxS, hxT⟩ ↦
      let ⟨ε₁, hε₁, h₁⟩ := hS.1 x hx i hxS; let ⟨ε₂, hε₂, h₂⟩ := hT.1 x hx i hxT
      ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun y hy ↦
        ⟨h₁ y (hy.trans_le (min_le_left _ _)), h₂ y (hy.trans_le (min_le_right _ _))⟩⟩,
    fun i ⟨h0S, h0T⟩ ↦
      let ⟨ε₁, hε₁, h₁a, h₁b⟩ := hS.2 i h0S; let ⟨ε₂, hε₂, h₂a, h₂b⟩ := hT.2 i h0T
      ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun x hx ↦
        ⟨h₁a x (hx.trans_le (min_le_left _ _)), h₂a x (hx.trans_le (min_le_right _ _))⟩,
        fun y hy1 hy2 ↦ ⟨h₁b y hy1 (by linarith [min_le_left ε₁ ε₂]),
          h₂b y hy1 (by linarith [min_le_right ε₁ ε₂])⟩⟩⟩
  isOpen_sUnion 𝒜 h𝒜 := ⟨fun x hx i ⟨S, hS𝒜, hxS⟩ ↦
      let ⟨ε, hε, h⟩ := (h𝒜 S hS𝒜).1 x hx i hxS; ⟨ε, hε, fun y hy ↦ ⟨S, hS𝒜, h y hy⟩⟩,
    fun i ⟨S, hS𝒜, h0S⟩ ↦
      let ⟨ε, hε, ha, hb⟩ := (h𝒜 S hS𝒜).2 i h0S
      ⟨ε, hε, fun x hx ↦ ⟨S, hS𝒜, ha x hx⟩, fun y hy1 hy2 ↦ ⟨S, hS𝒜, hb y hy1 hy2⟩⟩⟩

lemma isOpen_exCounterTop_iff {S : Set (ℝ × Bool)} :
    @IsOpen (ℝ × Bool) exCounterTop S ↔
      (∀ x : ℝ, x ≠ 0 → ∀ i : Bool, (x, i) ∈ S → ∃ ε > 0, ∀ y : ℝ, |y - x| < ε → (y, i) ∈ S) ∧
      (∀ i : Bool, (0, i) ∈ S → ∃ ε > 0,
        (∀ x : ℝ, |x| < ε → (x, i) ∈ S) ∧ (∀ y : ℝ, 1 < y → y < 1 + ε → (y, !i) ∈ S)) := Iff.rfl

private def awayOpen (c ε : ℝ) (j : Bool) : Set (ℝ × Bool) := {p | |p.1 - c| < ε ∧ p.2 = j}
private def zeroOpen (ε : ℝ) (i : Bool) : Set (ℝ × Bool) :=
  {p | (|p.1| < ε ∧ p.2 = i) ∨ (1 < p.1 ∧ p.1 < 1 + ε ∧ p.2 = !i)}
private lemma isOpen_awayOpen {c ε : ℝ} (hc : ε ≤ |c|) (j : Bool) :
    @IsOpen (ℝ × Bool) exCounterTop (awayOpen c ε j) :=
  isOpen_exCounterTop_iff.mpr ⟨fun x _ _ ⟨hx, hij⟩ ↦
    ⟨ε - |x - c|, sub_pos.mpr hx, fun y hy ↦ ⟨by linarith [abs_sub_le y x c], hij⟩⟩,
    fun _ ⟨h0, _⟩ ↦ by simp only [zero_sub, abs_neg] at h0; linarith⟩
private lemma isOpen_zeroOpen {ε : ℝ} (hε : 0 < ε) (i : Bool) :
    @IsOpen (ℝ × Bool) exCounterTop (zeroOpen ε i) := by
  rw [isOpen_exCounterTop_iff]; refine ⟨fun x _ j hmem ↦ ?_, fun k hk ↦ ?_⟩
  · rcases hmem with ⟨hx, rfl⟩ | ⟨hx1, hx2, rfl⟩
    · exact ⟨ε - |x|, sub_pos.mpr hx, fun y hy ↦ Or.inl
        ⟨by linarith [show |y| ≤ |y - x| + |x| by simpa using abs_sub_le y x 0], rfl⟩⟩
    · exact ⟨min (x - 1) (1 + ε - x), lt_min (sub_pos.mpr hx1) (sub_pos.mpr hx2),
        fun y hy ↦ Or.inr ⟨by linarith [(abs_lt.mp (hy.trans_le (min_le_left _ _))).1],
          by linarith [(abs_lt.mp (hy.trans_le (min_le_right _ _))).2], rfl⟩⟩
  · rcases hk with ⟨_, rfl⟩ | ⟨h1, _, _⟩
    exacts [⟨ε, hε, fun x hx ↦ Or.inl ⟨hx, rfl⟩, fun y hy1 hy2 ↦ Or.inr ⟨hy1, hy2, rfl⟩⟩,
      by linarith]

/-- Every Euclidean interval `(c - ε, c + ε) × {j}` equals the order interval `Ioo (c - ε, j)
(c + ε, j)` of `exCounterPreorder`, hence is open in the order topology
`@Preorder.topology (ℝ × Bool) exCounterPreorder`. -/
theorem isOpen_interval_orderTopology_exCounter (c ε : ℝ) (j : Bool) :
    @IsOpen (ℝ × Bool) (@Preorder.topology (ℝ × Bool) exCounterPreorder)
      {p : ℝ × Bool | |p.1 - c| < ε ∧ p.2 = j} := by
  let _ : Preorder (ℝ × Bool) := exCounterPreorder
  let _ : TopologicalSpace (ℝ × Bool) := Preorder.topology (ℝ × Bool)
  have : OrderTopology (ℝ × Bool) := ⟨rfl⟩
  have heq : {p : ℝ × Bool | |p.1 - c| < ε ∧ p.2 = j} =
      Ioo (c - ε, j) (c + ε, j) := by
    ext ⟨y, k⟩
    simp only [mem_ofPred, mem_Ioo, abs_sub_lt_iff]
    refine ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
    · subst h3; exact ⟨Or.inl ⟨by linarith, rfl⟩, Or.inl ⟨by linarith, rfl⟩⟩
    · rcases h1 with ⟨ha, rfl⟩ | ⟨_, hy1, hjk⟩ <;> rcases h2 with ⟨hb, hkj⟩ | ⟨hy0, _, hkj⟩
      · exact ⟨⟨by linarith, by linarith⟩, rfl⟩
      · exact (hkj rfl).elim
      · exact (hjk hkj.symm).elim
      · linarith
  rw [heq]
  exact isOpen_Ioo' (c - ε, j) (c + ε, j)

/-- Away from `(0, false)` and `(0, true)`, the neighborhood filter in `exCounterTop` coincides
with the neighborhood filter of the order topology `@Preorder.topology (ℝ × Bool)
exCounterPreorder`. -/
theorem nhds_exCounterTop_eq_orderTopology {x : ℝ} (hx : x ≠ 0) (i : Bool) :
    @nhds (ℝ × Bool) exCounterTop (x, i) =
      @nhds (ℝ × Bool) (@Preorder.topology (ℝ × Bool) exCounterPreorder) (x, i) := by
  let τO : TopologicalSpace (ℝ × Bool) := @Preorder.topology (ℝ × Bool) exCounterPreorder
  have hgen : ∀ S : Set (ℝ × Bool), @IsOpen (ℝ × Bool) τO S → (x, i) ∈ S →
      S ∈ @nhds (ℝ × Bool) exCounterTop (x, i) := by
    intro S hS hmem
    induction hS with
    | basic s hs =>
      rcases hs with ⟨⟨a, j⟩, rfl | rfl⟩
      · have hex : ∃ ε > 0, ε ≤ |x| ∧ awayOpen x ε i ⊆
            @Ioi (ℝ × Bool) exCounterPreorder (a, j) := by
          rcases hmem with ⟨hax, rfl⟩ | ⟨ha0, hx1, _⟩
          · refine ⟨min (x - a) |x|, lt_min (sub_pos.mpr hax) (abs_pos.mpr hx), min_le_right _ _,
              fun ⟨y, k⟩ ⟨hy, hki⟩ ↦ ?_⟩
            dsimp at hki hy; subst hki
            exact Or.inl ⟨by linarith [(abs_lt.mp (hy.trans_le (min_le_left _ _))).1], rfl⟩
          · refine ⟨min (x - 1) |x|, lt_min (sub_pos.mpr hx1) (abs_pos.mpr hx), min_le_right _ _,
              fun ⟨y, k⟩ ⟨hy, hki⟩ ↦ ?_⟩
            dsimp at hki hy; subst hki
            exact Or.inr ⟨ha0, by linarith [(abs_lt.mp (hy.trans_le (min_le_left _ _))).1],
              by assumption⟩
        rcases hex with ⟨ε, hε, hεx, hsub⟩
        exact @mem_nhds_iff (ℝ × Bool) exCounterTop _ _ |>.mpr
          ⟨awayOpen x ε i, hsub, isOpen_awayOpen hεx i, by simpa [awayOpen] using hε⟩
      · have hex : ∃ ε > 0, ε ≤ |x| ∧ awayOpen x ε i ⊆
            @Iio (ℝ × Bool) exCounterPreorder (a, j) := by
          rcases hmem with ⟨hxa, rfl⟩ | ⟨hx0, ha1, hne⟩
          · refine ⟨min (a - x) |x|, lt_min (sub_pos.mpr hxa) (abs_pos.mpr hx), min_le_right _ _,
              fun ⟨y, k⟩ ⟨hy, hki⟩ ↦ ?_⟩
            dsimp at hki hy; subst hki
            exact Or.inl ⟨by linarith [(abs_lt.mp (hy.trans_le (min_le_left _ _))).2], rfl⟩
          · have hxneg : x < 0 := lt_of_le_of_ne hx0 hx
            refine ⟨|x|, abs_pos.mpr hx, le_rfl, fun ⟨y, k⟩ ⟨hy, hki⟩ ↦ ?_⟩
            dsimp at hki hy; subst hki
            rw [abs_of_neg hxneg] at hy
            exact Or.inr ⟨by linarith [(abs_lt.mp hy).2], ha1, hne⟩
        rcases hex with ⟨ε, hε, hεx, hsub⟩
        exact @mem_nhds_iff (ℝ × Bool) exCounterTop _ _ |>.mpr
          ⟨awayOpen x ε i, hsub, isOpen_awayOpen hεx i, by simpa [awayOpen] using hε⟩
    | univ => exact Filter.univ_mem
    | inter _ _ _ _ ih1 ih2 => exact Filter.inter_mem (ih1 hmem.1) (ih2 hmem.2)
    | sUnion _ _ ih =>
      rcases hmem with ⟨U, hU, hxU⟩
      exact Filter.mem_of_superset (ih U hU hxU) (subset_sUnion_of_mem hU)
  ext S
  rw [@mem_nhds_iff _ exCounterTop, @mem_nhds_iff _ τO]
  refine ⟨fun ⟨U, hUS, hU, hxU⟩ ↦ ?_, fun ⟨U, hUS, hU, hxU⟩ ↦
    @mem_nhds_iff (ℝ × Bool) exCounterTop _ _ |>.mp (Filter.mem_of_superset (hgen U hU hxU) hUS)⟩
  obtain ⟨ε, hε, hsub⟩ := (isOpen_exCounterTop_iff.mp hU).1 x hx i hxU
  refine ⟨awayOpen x ε i, fun ⟨y, k⟩ ⟨hy, hkj⟩ ↦ ?_,
    isOpen_interval_orderTopology_exCounter x ε i, by simpa [awayOpen] using hε⟩
  dsimp at hkj; subst hkj
  exact hUS (hsub y hy)

/-- Explicit neighborhood description at `(0, i)` in `exCounterTop`: neighborhoods of `(0, i)`
are precisely supersets of `(-ε, ε) × {i} ∪ (1, 1 + ε) × {!i}` for `ε > 0`. -/
theorem mem_nhds_exCounterTop_zero_iff {N : Set (ℝ × Bool)} {i : Bool} :
    N ∈ @nhds (ℝ × Bool) exCounterTop (0, i) ↔
      ∃ ε > 0, ∀ p : ℝ × Bool,
        ((|p.1| < ε ∧ p.2 = i) ∨ (1 < p.1 ∧ p.1 < 1 + ε ∧ p.2 = !i)) → p ∈ N := by
  rw [@mem_nhds_iff _ exCounterTop]
  refine ⟨fun ⟨S, hSN, hS, h0S⟩ ↦ ?_, fun ⟨ε, hε, hsub⟩ ↦
    ⟨zeroOpen ε i, fun p hp ↦ hsub p hp, isOpen_zeroOpen hε i, Or.inl ⟨by simpa using hε, rfl⟩⟩⟩
  obtain ⟨ε, hε, ha, hb⟩ := (isOpen_exCounterTop_iff.mp hS).2 i h0S
  refine ⟨ε, hε, fun ⟨y, k⟩ hmem ↦ hSN ?_⟩
  rcases hmem with ⟨hy, rfl⟩ | ⟨hy1, hy2, rfl⟩
  exacts [ha y hy, hb y hy1 hy2]

/-- Countable basis of `exCounterTop` indexed by rational centers and positive rational radii. -/
def exCounterCountableBasis : Set (Set (ℝ × Bool)) :=
  {B | ∃ (q r : ℚ) (j : Bool), 0 < r ∧ r ≤ |q| ∧ B = {p | |p.1 - (q : ℝ)| < (r : ℝ) ∧ p.2 = j}} ∪
    {B | ∃ (r : ℚ) (i : Bool), 0 < r ∧
      B = {p | (|p.1| < (r : ℝ) ∧ p.2 = i) ∨ (1 < p.1 ∧ p.1 < 1 + (r : ℝ) ∧ p.2 = !i)}}

/-- `exCounterCountableBasis` is countable and forms a topological basis of `exCounterTop`, so
`(ℝ × Bool, exCounterTop)` is second-countable. -/
theorem secondCountableTopology_exCounterTop :
    exCounterCountableBasis.Countable ∧
      @TopologicalSpace.IsTopologicalBasis (ℝ × Bool) exCounterTop exCounterCountableBasis ∧
      @SecondCountableTopology (ℝ × Bool) exCounterTop := by
  have hcount : exCounterCountableBasis.Countable := by
    have h1 : {B : Set (ℝ × Bool) | ∃ (q r : ℚ) (j : Bool), 0 < r ∧ r ≤ |q| ∧
        B = {p | |p.1 - (q : ℝ)| < (r : ℝ) ∧ p.2 = j}}.Countable := by
      refine Set.Countable.mono ?_ ((countable_univ (α := ℚ × ℚ × Bool)).image
        fun p : ℚ × ℚ × Bool ↦ awayOpen (p.1 : ℝ) (p.2.1 : ℝ) p.2.2)
      rintro _ ⟨q, r, j, _, _, rfl⟩
      exact ⟨(q, r, j), mem_univ _, rfl⟩
    have h2 : {B : Set (ℝ × Bool) | ∃ (r : ℚ) (i : Bool), 0 < r ∧
        B = {p | (|p.1| < (r : ℝ) ∧ p.2 = i) ∨
          (1 < p.1 ∧ p.1 < 1 + (r : ℝ) ∧ p.2 = !i)}}.Countable := by
      refine Set.Countable.mono ?_ ((countable_univ (α := ℚ × Bool)).image
        fun p : ℚ × Bool ↦ zeroOpen (p.1 : ℝ) p.2)
      rintro _ ⟨r, i, _, rfl⟩
      exact ⟨(r, i), mem_univ _, rfl⟩
    exact h1.union h2
  have hbasis : @TopologicalSpace.IsTopologicalBasis (ℝ × Bool) exCounterTop
      exCounterCountableBasis := by
    refine @TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds _ exCounterTop _ ?_ ?_
    · rintro B (⟨q, r, j, _, hrq, rfl⟩ | ⟨r, i, hr, rfl⟩)
      exacts [isOpen_awayOpen (by simpa [Rat.cast_abs] using (Rat.cast_le (K := ℝ).mpr hrq)) j,
        isOpen_zeroOpen (Rat.cast_pos.mpr hr) i]
    · rintro ⟨x, j⟩ S hxS hS
      by_cases hx0 : x = 0
      · subst hx0; obtain ⟨ε, hε, ha, hb⟩ := (isOpen_exCounterTop_iff.mp hS).2 j hxS
        obtain ⟨r, hr0, hrε⟩ := exists_rat_btwn hε
        refine ⟨zeroOpen (r : ℝ) j, Or.inr ⟨r, j, Rat.cast_pos.mp hr0, rfl⟩,
          Or.inl ⟨by simpa using hr0, rfl⟩, ?_⟩
        rintro ⟨y, k⟩ (⟨hy, rfl⟩ | ⟨hy1, hy2, rfl⟩); exacts [ha y (hy.trans hrε),
          hb y hy1 (by linarith)]
      · obtain ⟨ε, hε, ha⟩ := (isOpen_exCounterTop_iff.mp hS).1 x hx0 j hxS
        let η : ℝ := min (ε / 3) (|x| / 3)
        have hη : 0 < η := lt_min (by linarith) (by linarith [abs_pos.mpr hx0])
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x - η < x + η by linarith)
        obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show η < 2 * η by linarith)
        have hxq : |x - (q : ℝ)| < η := abs_lt.mpr ⟨by linarith, by linarith⟩
        have hrq : (r : ℝ) ≤ |(q : ℝ)| := by
          linarith [min_le_right (ε / 3) (|x| / 3),
            show |x| ≤ |x - (q : ℝ)| + |(q : ℝ)| by simpa using abs_sub_le x (q : ℝ) 0]
        refine ⟨awayOpen (q : ℝ) (r : ℝ) j, Or.inl ⟨q, r, j, Rat.cast_pos.mp (hη.trans hr1),
          Rat.cast_le (K := ℝ).mp (by simpa [Rat.cast_abs] using hrq), rfl⟩, ⟨hxq.trans hr1, rfl⟩,
          fun ⟨y, k⟩ ⟨hyq, hkj⟩ ↦ ?_⟩
        dsimp at hkj; subst hkj
        refine ha y ?_
        linarith [min_le_left (ε / 3) (|x| / 3), show |y - x| ≤ |y - (q : ℝ)| + |x - (q : ℝ)| by
          simpa [abs_sub_comm] using abs_sub_le y (q : ℝ) x]
  exact ⟨hcount, hbasis, @TopologicalSpace.IsTopologicalBasis.secondCountableTopology _ exCounterTop
    _ hbasis hcount⟩

private noncomputable def exCounterSeq (i : Bool) (n : ℕ) : ℝ × Bool := (1 + 1 / ((n : ℝ) + 1), !i)
private lemma tendsto_exCounterSeq (i : Bool) :
    Tendsto (exCounterSeq i) atTop (@nhds (ℝ × Bool) exCounterTop (0, i)) ∧
      Tendsto (exCounterSeq i) atTop (@nhds (ℝ × Bool) exCounterTop (1, !i)) := by
  have hlim := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  refine ⟨(@tendsto_nhds _ exCounterTop).mpr fun S hS hmem ↦ ?_,
    (@tendsto_nhds _ exCounterTop).mpr fun S hS hmem ↦ ?_⟩
  · obtain ⟨ε, hε, _, hb⟩ := (isOpen_exCounterTop_iff.mp hS).2 i hmem
    filter_upwards [Metric.tendsto_nhds.mp hlim ε hε] with n hn
    have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
    rw [Real.dist_eq, sub_zero, abs_of_pos hpos] at hn
    exact hb _ (by linarith) (by linarith)
  · obtain ⟨ε, hε, ha⟩ := (isOpen_exCounterTop_iff.mp hS).1 1 one_ne_zero (!i) hmem
    filter_upwards [Metric.tendsto_nhds.mp hlim ε hε] with n hn
    have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
    rw [Real.dist_eq, sub_zero, abs_of_pos hpos] at hn
    exact ha _ (by rw [add_sub_cancel_left, abs_of_pos hpos]; exact hn)

/-- Neither `upContourSet exCounterRel (0, false)` nor `upContourSet exCounterRel (0, true)` is
closed in `exCounterTop`, so `exCounterRel` is not topologically regular. -/
theorem not_isClosed_upContourSet_exCounter :
    (∀ i : Bool, ¬ @IsClosed (ℝ × Bool) exCounterTop (upContourSet exCounterRel (0, i))) ∧
      ¬ @IsRegularPreorder (ℝ × Bool) exCounterTop exCounterRel := by
  have hncl : ∀ i : Bool, ¬ @IsClosed (ℝ × Bool) exCounterTop (upContourSet exCounterRel (0, i)) :=
    fun i hcl ↦ by
      have hne : i ≠ !i := by cases i <;> decide
      have hlim := @IsClosed.mem_of_tendsto _ exCounterTop _ _ _ _ _ _ hcl
        (tendsto_exCounterSeq i).2 (Eventually.of_forall fun n : ℕ ↦ mem_upContourSet_iff.mpr
          (Or.inr (Or.inr ⟨le_rfl, show 1 < 1 + 1 / ((n : ℝ) + 1) by
            linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity], hne⟩)))
      rcases exCounterRel_iff.mp (mem_upContourSet_iff.mp hlim) with heq | (⟨_, heq⟩ | ⟨_, h, _⟩)
      exacts [by norm_num at heq, hne heq, by linarith]
  exact ⟨hncl, fun hreg ↦
    hncl false ((@isRegularPreorder_iff _ exCounterTop _).mp hreg (0, false)).1⟩

/-- Neither `lowerStrictSet exCounterRel (3 / 2, false)` nor
`lowerStrictSet exCounterRel (3 / 2, true)` is open in `exCounterTop`. -/
theorem not_isOpen_lowerStrictSet_exCounter (i : Bool) :
    ¬ @IsOpen (ℝ × Bool) exCounterTop (lowerStrictSet exCounterRel (3 / 2, i)) := fun hop ↦ by
  have hne : (!i) ≠ i := by cases i <;> decide
  obtain ⟨ε, hε, ha, _⟩ := (isOpen_exCounterTop_iff.mp hop).2 (!i)
    (mem_lowerStrictSet_iff.mpr
      (strictPart_exCounterRel_iff.mpr (Or.inr ⟨le_rfl, by norm_num, hne⟩)))
  rcases strictPart_exCounterRel_iff.mp (mem_lowerStrictSet_iff.mp
      (ha (ε / 2) (by rw [abs_of_pos (by linarith)]; linarith))) with ⟨_, h⟩ | ⟨_, _, _⟩
  exacts [hne h, by linarith]

private noncomputable def exCounterLine (i : Bool) : ℝ × Bool →. ℝ :=
  mkPFun {p | p.2 = i} fun p ↦ p.1.1
private noncomputable def exCounterCross (i : Bool) : ℝ × Bool →. ℝ :=
  mkPFun {p | (p.1 ≤ 0 ∧ p.2 = i) ∨ (1 < p.1 ∧ p.2 = !i)} fun p ↦
    if p.1.2 = i then p.1.1 else p.1.1 - 1

/-- First partial function `u₁` on `ℝ × Bool`, projecting the `false` line. -/
noncomputable def exCounterU1 : ℝ × Bool →. ℝ := exCounterLine false
/-- Second partial function `u₂` on `ℝ × Bool`, projecting the `true` line. -/
noncomputable def exCounterU2 : ℝ × Bool →. ℝ := exCounterLine true
/-- Unshifted partial function `u₃_raw` assigning `x` on both branches. -/
noncomputable def exCounterU3Raw : ℝ × Bool →. ℝ :=
  mkPFun {p | (p.1 ≤ 0 ∧ p.2 = false) ∨ (1 < p.1 ∧ p.2 = true)} fun p ↦ p.1.1
/-- Shifted continuous partial function `u₃` subtracting `1` on `(1, +∞) × {true}`. -/
noncomputable def exCounterU3 : ℝ × Bool →. ℝ := exCounterCross false
/-- Shifted continuous partial function `u₄` subtracting `1` on `(1, +∞) × {false}`. -/
noncomputable def exCounterU4 : ℝ × Bool →. ℝ := exCounterCross true
/-- Four-element continuous partial Richter–Peleg multi-utility family on `ℝ × Bool`. -/
noncomputable def exCounterFamily : Set (ℝ × Bool →. ℝ) :=
  {exCounterU1, exCounterU2, exCounterU3, exCounterU4}

/-- Disproof of continuity of the unshifted formula `exCounterU3Raw` in `exCounterTop`. -/
theorem not_isContinuousPFun_exCounterU3Raw :
    ¬ @IsContinuousPFun (ℝ × Bool) ℝ exCounterTop _ exCounterU3Raw := by
  intro hcont; rw [@isContinuousPFun_iff _ _ exCounterTop _] at hcont
  let τD : TopologicalSpace exCounterU3Raw.Dom := exCounterTop.induced Subtype.val
  have h0 : (0, false) ∈ exCounterU3Raw.Dom := Or.inl ⟨le_rfl, rfl⟩
  let s : ℕ → exCounterU3Raw.Dom := fun n ↦ ⟨exCounterSeq false n, Or.inr
    ⟨show 1 < 1 + 1 / ((n : ℝ) + 1) by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity],
      rfl⟩⟩
  have hs : Tendsto s atTop (@nhds _ τD ⟨(0, false), h0⟩) := by
    rw [@nhds_induced _ _ exCounterTop Subtype.val, tendsto_comap_iff]
    exact (tendsto_exCounterSeq false).1
  have hlim1 : Tendsto (exCounterU3Raw.asSubtype ∘ s) atTop (𝓝 (1 : ℝ)) := by
    have hfun : exCounterU3Raw.asSubtype ∘ s = fun n : ℕ ↦ 1 + 1 / ((n : ℝ) + 1) := rfl
    rw [hfun]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique
    ((@Continuous.tendsto _ _ τD _ _ hcont ⟨(0, false), h0⟩).comp hs) hlim1
  norm_num at h01

private lemma continuous_on_subspace_exCounter {D : Set (ℝ × Bool)} {f : D → ℝ}
    (hball : ∀ (q : D), ∀ ε > 0, ∃ S : Set (ℝ × Bool),
      @IsOpen (ℝ × Bool) exCounterTop S ∧ q.1 ∈ S ∧ ∀ p : D, p.1 ∈ S → |f p - f q| < ε) :
    @Continuous D ℝ (exCounterTop.induced Subtype.val) _ f := by
  let τD : TopologicalSpace D := exCounterTop.induced Subtype.val
  rw [@Metric.continuous_iff' _ _ _ τD]; intro q ε hε
  obtain ⟨S, hS, hqS, hsub⟩ := hball q ε hε
  have hnhds : {p : D | p.1 ∈ S} ∈ @nhds D τD q := by
    rw [@nhds_induced _ _ exCounterTop Subtype.val]
    exact Filter.mem_comap.mpr ⟨S, @IsOpen.mem_nhds _ exCounterTop _ _ hS hqS, Subset.rfl⟩
  exact Filter.mem_of_superset hnhds fun p hpS ↦ by
    change dist (f p) (f q) < ε; rw [Real.dist_eq]; exact hsub p hpS

private lemma isContinuousPFun_exCounterLine (i : Bool) :
    @IsContinuousPFun (ℝ × Bool) ℝ exCounterTop _ (exCounterLine i) := by
  rw [exCounterLine, @isContinuousPFun_mkPFun_iff _ _ exCounterTop _]
  refine continuous_on_subspace_exCounter fun ⟨⟨x, j⟩, hj⟩ ε hε ↦ ?_
  have hji : j = i := hj; subst hji
  by_cases hx : x = 0
  · subst hx; refine ⟨zeroOpen ε j, isOpen_zeroOpen hε j, Or.inl ⟨by simpa using hε, rfl⟩, ?_⟩
    rintro ⟨⟨y, k⟩, hk⟩ (⟨hy, _⟩ | ⟨_, _, hkj⟩)
    · simpa using hy
    · have hkj' : k = j := hk; subst hkj'; exact ((by cases k <;> decide : k ≠ !k) hkj).elim
  · exact ⟨awayOpen x (min ε |x|) j, isOpen_awayOpen (min_le_right _ _) j,
      ⟨by simp [lt_min hε (abs_pos.mpr hx)], rfl⟩,
      fun ⟨⟨_, _⟩, _⟩ ⟨hy, _⟩ ↦ hy.trans_le (min_le_left _ _)⟩

private lemma isContinuousPFun_exCounterCross (i : Bool) :
    @IsContinuousPFun (ℝ × Bool) ℝ exCounterTop _ (exCounterCross i) := by
  rw [exCounterCross, @isContinuousPFun_mkPFun_iff _ _ exCounterTop _]
  refine continuous_on_subspace_exCounter fun ⟨⟨x, j⟩, hq⟩ ε hε ↦ ?_
  by_cases hx : x = 0
  · subst hx
    have hji : j = i := hq.elim And.right fun ⟨h1, _⟩ ↦ (by dsimp at h1; linarith)
    subst hji; refine ⟨zeroOpen ε j, isOpen_zeroOpen hε j, Or.inl ⟨by simpa using hε, rfl⟩, ?_⟩
    rintro ⟨⟨y, k⟩, _⟩ (⟨hy, hkj⟩ | ⟨hy1, hy2, hkj⟩)
    · dsimp at hkj; subst hkj; simpa using hy
    · dsimp at hkj hy1 hy2; subst hkj
      have hne : ¬ ((!j) = j) := by cases j <;> decide
      change |(if (!j) = j then y else y - 1) - (if j = j then 0 else 0 - 1)| < ε
      simp only [↓reduceIte, ite_eq_right_iff.mpr fun h ↦ (hne h).elim, sub_zero]
      rw [abs_of_pos (by linarith)]; linarith
  · refine ⟨awayOpen x (min ε |x|) j, isOpen_awayOpen (min_le_right _ _) j,
      ⟨by simp [lt_min hε (abs_pos.mpr hx)], rfl⟩, fun ⟨⟨y, k⟩, _⟩ ⟨hy, hkj⟩ ↦ ?_⟩
    dsimp at hkj hy; subst hkj
    change |(if k = i then y else y - 1) - (if k = i then x else x - 1)| < ε
    split_ifs <;> simpa using hy.trans_le (min_le_left _ _)

private lemma exCounter_member_iff {u : ℝ × Bool →. ℝ} (hu : u ∈ exCounterFamily)
    {a b : ℝ × Bool} (ha : a ∈ u.Dom) (hb : b ∈ u.Dom) :
    (exCounterRel a b ↔ u.asSubtype ⟨a, ha⟩ ≤ u.asSubtype ⟨b, hb⟩) ∧
      (exCounterStrict a b ↔ u.asSubtype ⟨a, ha⟩ < u.asSubtype ⟨b, hb⟩) := by
  have hline (i : Bool) (ha : a ∈ (exCounterLine i).Dom) (hb : b ∈ (exCounterLine i).Dom) :
      (exCounterRel a b ↔ (exCounterLine i).asSubtype ⟨a, ha⟩ ≤
        (exCounterLine i).asSubtype ⟨b, hb⟩) ∧
      (exCounterStrict a b ↔ (exCounterLine i).asSubtype ⟨a, ha⟩ <
        (exCounterLine i).asSubtype ⟨b, hb⟩) := by
    rcases a with ⟨x, ia⟩; rcases b with ⟨y, ib⟩; have hia : ia = i := ha; have hib : ib = i := hb
    change (exCounterRel (x, ia) (y, ib) ↔ x ≤ y) ∧ (exCounterStrict (x, ia) (y, ib) ↔ x < y)
    rw [hia, hib]; simp [le_iff_eq_or_lt]
  have hcross (i : Bool) (ha : a ∈ (exCounterCross i).Dom) (hb : b ∈ (exCounterCross i).Dom) :
      (exCounterRel a b ↔ (exCounterCross i).asSubtype ⟨a, ha⟩ ≤
        (exCounterCross i).asSubtype ⟨b, hb⟩) ∧
      (exCounterStrict a b ↔ (exCounterCross i).asSubtype ⟨a, ha⟩ <
        (exCounterCross i).asSubtype ⟨b, hb⟩) := by
    rcases a with ⟨x, ia⟩; rcases b with ⟨y, ib⟩
    have hda : (x ≤ 0 ∧ ia = i) ∨ (1 < x ∧ ia = !i) := ha
    have hdb : (y ≤ 0 ∧ ib = i) ∨ (1 < y ∧ ib = !i) := hb
    change (exCounterRel (x, ia) (y, ib) ↔
        (if ia = i then x else x - 1) ≤ (if ib = i then y else y - 1)) ∧
      (exCounterStrict (x, ia) (y, ib) ↔
        (if ia = i then x else x - 1) < (if ib = i then y else y - 1))
    have hni : (!i) ≠ i := by cases i <;> decide
    rcases hda with ⟨hx, hia⟩ | ⟨hx, hia⟩ <;> rcases hdb with ⟨hy, hib⟩ | ⟨hy, hib⟩ <;>
      rw [hia, hib]
    · simp [le_iff_eq_or_lt]
    · simp only [↓reduceIte, ite_eq_right_iff.mpr fun h ↦ (hni h).elim, exCounterRel_iff,
        exCounterStrict_iff, Prod.mk.injEq, hni.symm, and_false, ne_eq, not_false_eq_true,
        and_true, false_or]
      exact ⟨⟨fun _ ↦ by linarith, fun _ ↦ ⟨hx, hy⟩⟩, ⟨fun _ ↦ by linarith, fun _ ↦ ⟨hx, hy⟩⟩⟩
    · simp only [↓reduceIte, exCounterRel_iff, exCounterStrict_iff, Prod.mk.injEq, hni, and_false,
        ne_eq, not_false_eq_true, and_true, false_or]
      exact ⟨⟨fun ⟨h, _⟩ ↦ by linarith, fun h ↦ by linarith⟩,
        ⟨fun ⟨h, _⟩ ↦ by linarith, fun h ↦ by linarith⟩⟩
    · rw [ite_eq_right_iff.mpr fun h ↦ (hni h).elim]; simp [sub_lt_sub_iff_right, le_iff_eq_or_lt]
  rcases hu with rfl | rfl | rfl | rfl
  exacts [hline false ha hb, hline true ha hb, hcross false ha hb, hcross true ha hb]

/-- The shifted 4-function family `exCounterFamily = {u₁, u₂, u₃, u₄}` is a finite continuous
partial Richter–Peleg multi-utility representation of `exCounterRel` in `exCounterTop`. -/
theorem isContinuousPartialRichterPelegRep_exCounter :
    exCounterFamily.Finite ∧
      @IsContinuousPartialRichterPelegRep (ℝ × Bool) exCounterTop exCounterRel exCounterFamily := by
  have hcont : ∀ u ∈ exCounterFamily, @IsContinuousPFun (ℝ × Bool) ℝ exCounterTop _ u := by
    rintro u (rfl | rfl | rfl | rfl)
    exacts [isContinuousPFun_exCounterLine false, isContinuousPFun_exCounterLine true,
      isContinuousPFun_exCounterCross false, isContinuousPFun_exCounterCross true]
  have hcover : ∀ ⦃a b : ℝ × Bool⦄, exCounterStrict a b →
      ∃ u ∈ exCounterFamily, a ∈ u.Dom ∧ b ∈ u.Dom := by
    rintro ⟨x, i⟩ ⟨y, j⟩ (⟨_, rfl⟩ | ⟨hx, hy, hne⟩)
    · cases i; exacts [⟨exCounterU1, Or.inl rfl, rfl, rfl⟩,
        ⟨exCounterU2, Or.inr (Or.inl rfl), rfl, rfl⟩]
    · cases i <;> cases j; exacts [(hne rfl).elim,
        ⟨exCounterU3, Or.inr (Or.inr (Or.inl rfl)), Or.inl ⟨hx, rfl⟩, Or.inr ⟨hy, rfl⟩⟩,
        ⟨exCounterU4, Or.inr (Or.inr (Or.inr rfl)), Or.inl ⟨hx, rfl⟩, Or.inr ⟨hy, rfl⟩⟩,
        (hne rfl).elim]
  refine ⟨((finite_singleton _).insert _ |>.insert _).insert _,
    @isContinuousPartialRichterPelegRep_iff _ exCounterTop _ _ |>.mpr ⟨?_, hcont⟩⟩
  rw [isPartialRichterPelegRep_iff, isPartialMultiUtilityRep_iff]
  refine ⟨⟨⟨fun _ ↦ Or.inl rfl⟩, fun a b hne ↦ ⟨fun hab ↦ ?_, fun ⟨⟨u, hu, hle⟩, _⟩ ↦ ?_⟩⟩,
    fun a b hsp ↦ ?_⟩
  · obtain ⟨u, hu, ha, hb⟩ := hcover (hab.resolve_left hne)
    exact ⟨⟨u, hu, pFunLeAt_iff.mpr ⟨ha, hb, (exCounter_member_iff hu ha hb).1.mp hab⟩⟩,
      fun v hv hav hbv ↦ (exCounter_member_iff hv hav hbv).1.mp hab⟩
  · rcases pFunLeAt_iff.mp hle with ⟨ha, hb, hle⟩; exact (exCounter_member_iff hu ha hb).1.mpr hle
  · have hstr := strictPart_exCounterRel_iff.mp hsp; obtain ⟨u, hu, ha, hb⟩ := hcover hstr
    exact ⟨⟨u, hu, pFunLtAt_iff.mpr ⟨ha, hb, (exCounter_member_iff hu ha hb).2.mp hstr⟩⟩,
      fun v hv hav hbv ↦ (exCounter_member_iff hv hav hbv).2.mp hstr⟩

/-- `(ℝ × Bool, exCounterRel, exCounterTop)` admits no continuous total multi-utility
representation `U : Set (ℝ × Bool → ℝ)`, even of infinite cardinality. -/
theorem not_exists_continuous_isMultiUtilityRep_exCounter :
    ¬ ∃ U : Set (ℝ × Bool → ℝ), IsMultiUtility exCounterRel U ∧
      ∀ u ∈ U, @Continuous (ℝ × Bool) ℝ exCounterTop _ u := by
  rintro ⟨U, hU, hcont⟩
  have heq : ∀ u ∈ U, u (0, false) = u (1, true) := fun u hu ↦ tendsto_nhds_unique
    ((@Continuous.tendsto _ _ exCounterTop _ _ (hcont u hu) _).comp (tendsto_exCounterSeq false).1)
    ((@Continuous.tendsto _ _ exCounterTop _ _ (hcont u hu) _).comp (tendsto_exCounterSeq false).2)
  have hbad : exCounterRel (0, true) (0, false) := hU.rel_iff_forall_le.mpr fun u hu ↦
    ((hU.isIsotonic hu).le_of_rel (x := (0, true)) (y := (1, true))
      (Or.inr (Or.inl ⟨zero_lt_one, rfl⟩))).trans_eq (heq u hu).symm
  rcases exCounterRel_iff.mp hbad with h | h
  · simp at h
  · rcases exCounterStrict_iff.mp h with ⟨_, h⟩ | ⟨_, h, _⟩
    · simp at h
    · norm_num at h

/-- Corollary: `(ℝ × Bool, exCounterRel, exCounterTop)` admits no continuous total Richter–Peleg
multi-utility representation, even of infinite cardinality. -/
theorem not_exists_continuous_isRichterPelegMultiUtilityRep_exCounter :
    ¬ ∃ U : Set (ℝ × Bool → ℝ), IsRichterPelegMultiUtility exCounterRel U ∧
      ∀ u ∈ U, @Continuous (ℝ × Bool) ℝ exCounterTop _ u :=
  fun ⟨U, hRP, hcont⟩ ↦
    not_exists_continuous_isMultiUtilityRep_exCounter ⟨U, hRP.isMultiUtility, hcont⟩

end TwoLineCounterexample

end Papers.arxiv_2401_13383
