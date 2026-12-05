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

public import Papers.arxiv_2404_18802.RNAStructure
public import PaperLib.Combinatorics.Enumerative.Motzkin
public import PaperLib.Combinatorics.Enumerative.PlanarMatching.Nesting
import PaperLib.Combinatorics.Enumerative.PlanarMatching.DyckWord
import Mathlib.Data.Finset.Sort
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# RNA shapes, Motzkin enumeration, pattern survival, and PDB shape profiles

This module formalizes the RNA shape (Rødland collapsed structure) theory of Section 3 and Table 4
of Biane, Hampikian, Kirgizov, and Nurligareev (`arXiv:2404.18802`).

## Main declarations

* `Papers.arxiv_2404_18802.isShapeKeptVertex`, `Papers.arxiv_2404_18802.shapeKeptSet`,
  `Papers.arxiv_2404_18802.rnaShapeSize`, `Papers.arxiv_2404_18802.shapeKeptOrderIso`,
  `Papers.arxiv_2404_18802.rnaShape`: Rødland's collapsed structure / RNA shape reduction on any
  perfect matching of size `n`.
* `Papers.arxiv_2404_18802.rnaShape_avoids_pattern21`,
  `Papers.arxiv_2404_18802.isNoncrossingMatching_rnaShape`,
  `Papers.arxiv_2404_18802.rnaShape_eq_self_of_avoids_pattern21`: every RNA shape avoids
  `pattern21`, non-crossingness is preserved, and `pattern21`-avoiding matchings are fixed points.
* `Papers.arxiv_2404_18802.card_isNonCrossing_avoid_pattern21`: non-crossing `21`-avoiding
  matchings of size `n ≥ 1` (`TauCeti.PlanarMatching (2 * n)`) are counted by the Motzkin number
  `Nat.motzkin (n - 1)`.
* `Papers.arxiv_2404_18802.occurrenceCount_pattern132_eq_zero_of_avoid_pattern21`,
  `Papers.arxiv_2404_18802.occurrenceCount_pattern321_eq_zero_of_avoid_pattern21`,
  `Papers.arxiv_2404_18802.occurrenceCount_pattern213_eq_zero_of_avoid_pattern21`: containment
  avoidance of `132`, `321`, `213`, contrasted with survival witnesses for `123`, `231`, `312`.
* Concrete verified shapes and pattern profiles for Section 3 (the example
  `..(((.((..(((....))).(((.....))))))))..` reducing to `(()())`) and PDB entries `4M4O`,
  `5U3G`, and `7K16` from Table 4.

## Source correspondence

* Section 3 (`..(((.((..(((....))).(((.....))))))))..`, Motzkin enumeration of single-bracket RNA
  shapes, Rødland's collapsed structures, and containment avoidance of `132`, `321`, `213`)
* Table 4, extended RNA shape profiles of `4M4O`, `5U3G`, and `7K16`

## Formalization Notes

None.
-/

public section

open scoped Nat

namespace Papers.arxiv_2404_18802

section RNAShapeReduction

/-- A vertex `x` of a perfect matching `μ` is kept in the RNA shape (Rødland collapsed structure)
iff its arc `(a, b) = (min x (μ x), max x (μ x))` does not immediately enclose `(a + 1, b - 1)`
with `a + 2 < b`. -/
def isShapeKeptVertex {n : ℕ} (μ : TauCeti.PerfectMatching (Fin (2 * n))) (x : Fin (2 * n)) :
    Prop :=
  let a := min x (μ.val x); let b := max x (μ.val x)
  ¬ (a.1 + 2 < b.1 ∧ ∃ ha1 : a.1 + 1 < 2 * n, (μ.val ⟨a.1 + 1, ha1⟩).1 = b.1 - 1)

/-- Defining equivalence for `isShapeKeptVertex`. -/
theorem isShapeKeptVertex_def {n : ℕ} (μ : TauCeti.PerfectMatching (Fin (2 * n)))
    (x : Fin (2 * n)) :
    isShapeKeptVertex μ x ↔
      ¬ ((min x (μ.val x)).1 + 2 < (max x (μ.val x)).1 ∧
        ∃ ha1 : (min x (μ.val x)).1 + 1 < 2 * n,
          (μ.val ⟨(min x (μ.val x)).1 + 1, ha1⟩).1 = (max x (μ.val x)).1 - 1) := by rfl

/-- Decidability of `isShapeKeptVertex`. -/
instance instDecidableIsShapeKeptVertex {n : ℕ} (μ : TauCeti.PerfectMatching (Fin (2 * n)))
    (x : Fin (2 * n)) : Decidable (isShapeKeptVertex μ x) :=
  decidable_of_iff _ (isShapeKeptVertex_def μ x).symm

/-- A vertex is kept in the RNA shape iff its matched partner is kept. -/
@[simp]
theorem isShapeKeptVertex_apply {n : ℕ} (μ : TauCeti.PerfectMatching (Fin (2 * n)))
    (x : Fin (2 * n)) : isShapeKeptVertex μ (μ.val x) ↔ isShapeKeptVertex μ x := by
  simp only [isShapeKeptVertex_def, μ.apply_apply, min_comm (μ.val x) x, max_comm (μ.val x) x]

/-- A vertex `x` is kept in the RNA shape iff the left endpoint `min x (μ x)` of its arc does
not start a `pattern21` occurrence. -/
theorem isShapeKeptVertex_iff_not_isPattern21Start {n : ℕ}
    (μ : TauCeti.PerfectMatching (Fin (2 * n))) (x : Fin (2 * n)) :
    isShapeKeptVertex μ x ↔ ¬ isPattern21Start μ (min x (μ.val x)) := by
  rw [isShapeKeptVertex_def, isPattern21Start_def, not_iff_not]
  have hlt : min x (μ.val x) < max x (μ.val x) := by
    rcases lt_or_gt_of_ne (μ.apply_ne x).symm with h | h <;>
      simpa [min_eq_left h.le, max_eq_right h.le, min_eq_right h.le, max_eq_left h.le] using h
  have hval : μ.val (min x (μ.val x)) = max x (μ.val x) := by
    rcases le_total x (μ.val x) with h | h <;>
      simp [min_eq_left h, max_eq_right h, min_eq_right h, max_eq_left h, μ.apply_apply]
  have := Fin.lt_def.mp hlt; have := congrArg Fin.val hval
  exact ⟨fun ⟨_, ha1, hp⟩ ↦ ⟨ha1, by omega, by omega⟩,
    fun ⟨ha1, _, hp⟩ ↦ ⟨by omega, ha1, by omega⟩⟩

/-- The finite set of vertices of `μ` kept by RNA shape reduction. -/
def shapeKeptSet {n : ℕ} (μ : TauCeti.PerfectMatching (Fin (2 * n))) : Finset (Fin (2 * n)) :=
  Finset.univ.filter (isShapeKeptVertex μ)

/-- Membership characterization for `shapeKeptSet`. -/
@[simp, grind =]
theorem mem_shapeKeptSet {n : ℕ} (μ : TauCeti.PerfectMatching (Fin (2 * n))) (x : Fin (2 * n)) :
    x ∈ shapeKeptSet μ ↔ isShapeKeptVertex μ x := by simp [shapeKeptSet]

/-- The number of arcs (size) of the RNA shape of `μ`. -/
def rnaShapeSize {n : ℕ} (μ : TauCeti.PerfectMatching (Fin (2 * n))) : ℕ :=
  (Finset.univ.filter fun x ↦ isStart μ x ∧ isShapeKeptVertex μ x).card

/-- Defining equation for `rnaShapeSize`. -/
theorem rnaShapeSize_def {n : ℕ} (μ : TauCeti.PerfectMatching (Fin (2 * n))) :
    rnaShapeSize μ = (Finset.univ.filter fun x ↦ isStart μ x ∧ isShapeKeptVertex μ x).card :=
  by rfl

/-- Each arc of `μ` either survives in the RNA shape or starts a `pattern21` occurrence. -/
theorem rnaShapeSize_add_occurrenceCount_pattern21 {n : ℕ}
    (μ : TauCeti.PerfectMatching (Fin (2 * n))) :
    rnaShapeSize μ + occurrenceCount μ pattern21 = n := by
  rw [rnaShapeSize_def, occurrenceCount_pattern21_eq_card_start]
  have hpat : Finset.univ.filter (isPattern21Start μ) =
      Finset.univ.filter fun x ↦ isStart μ x ∧ ¬ isShapeKeptVertex μ x := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; constructor
    · intro hp; rcases (isPattern21Start_def μ x).mp hp with ⟨_, _, _⟩
      have hxs : isStart μ x := (isStart_iff μ x).mpr (Fin.lt_def.mpr (by omega))
      have hm := min_eq_left (le_of_lt ((isStart_iff μ x).mp hxs))
      exact ⟨hxs, fun hk ↦ (hm ▸ (isShapeKeptVertex_iff_not_isPattern21Start μ x).mp hk) hp⟩
    · rintro ⟨hxs, hnk⟩; have hm := min_eq_left (le_of_lt ((isStart_iff μ x).mp hxs))
      exact by_contra fun hp ↦
        hnk ((isShapeKeptVertex_iff_not_isPattern21Start μ x).mpr (by rwa [hm]))
  rw [hpat, ← Finset.card_union_of_disjoint
    (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2.2 h1.2)]
  rw [show (Finset.univ.filter fun x ↦ isStart μ x ∧ isShapeKeptVertex μ x) ∪
      (Finset.univ.filter fun x ↦ isStart μ x ∧ ¬ isShapeKeptVertex μ x) =
      Finset.univ.filter (isStart μ) from by ext x; simp; tauto, card_filter_isStart]

/-- A matching's RNA shape keeps `2 * rnaShapeSize μ` vertices. -/
theorem card_shapeKeptSet {n : ℕ} (μ : TauCeti.PerfectMatching (Fin (2 * n))) :
    (shapeKeptSet μ).card = 2 * rnaShapeSize μ := by
  have hbij : (Finset.univ.filter fun x ↦ isStart μ x ∧ isShapeKeptVertex μ x).card =
      (Finset.univ.filter fun x ↦ isEnd μ x ∧ isShapeKeptVertex μ x).card :=
    Finset.card_bij (fun x _ ↦ μ.val x)
      (fun x hx ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact ⟨(isEnd_apply_iff_isStart μ x).mpr hx.1, (isShapeKeptVertex_apply μ x).mpr hx.2⟩)
      (fun _ _ _ _ h ↦ μ.val.injective h)
      fun y hy ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        exact ⟨μ.val y, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (isStart_apply_iff_isEnd μ y).mpr hy.1, (isShapeKeptVertex_apply μ y).mpr hy.2⟩,
          μ.apply_apply y⟩
  have hdisj : Disjoint (Finset.univ.filter fun x ↦ isStart μ x ∧ isShapeKeptVertex μ x)
      (Finset.univ.filter fun x ↦ isEnd μ x ∧ isShapeKeptVertex μ x) :=
    Finset.disjoint_filter.mpr fun x _ h1 h2 ↦ (isStart_iff_not_isEnd μ x).mp h1.1 h2.1
  have hunion : (Finset.univ.filter fun x ↦ isStart μ x ∧ isShapeKeptVertex μ x) ∪
      (Finset.univ.filter fun x ↦ isEnd μ x ∧ isShapeKeptVertex μ x) = shapeKeptSet μ := by
    ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_shapeKeptSet, isEnd_iff_not_isStart, isStart_iff]; simp [← or_and_right, lt_or_ge]
  rw [← hunion, Finset.card_union_of_disjoint hdisj, ← hbij, rnaShapeSize_def]; omega

/-- Order isomorphism reindexing the kept vertices of `μ` onto `Fin (2 * rnaShapeSize μ)`. -/
def shapeKeptOrderIso {n : ℕ} (μ : TauCeti.PerfectMatching (Fin (2 * n))) :
    Fin (2 * rnaShapeSize μ) ≃o ↥(shapeKeptSet μ) :=
  (shapeKeptSet μ).orderIsoOfFin (card_shapeKeptSet μ)

/-- The RNA shape (Rødland collapsed structure) of a perfect matching `μ`. -/
def rnaShape {n : ℕ} (μ : TauCeti.PerfectMatching (Fin (2 * n))) :
    TauCeti.PerfectMatching (Fin (2 * rnaShapeSize μ)) :=
  TauCeti.PerfectMatching.ofInvolutive
    (f := fun i ↦ let x := shapeKeptOrderIso μ i
      (shapeKeptOrderIso μ).symm ⟨μ.val x.1, (mem_shapeKeptSet μ _).mpr
        ((isShapeKeptVertex_apply μ x.1).mpr ((mem_shapeKeptSet μ x.1).mp x.2))⟩)
    (fun i ↦ by
      simp only [OrderIso.apply_symm_apply]
      exact (shapeKeptOrderIso μ).symm_apply_eq.mpr
        (Subtype.ext (by dsimp; exact μ.apply_apply _)))
    fun i heq ↦ by
      have h1 := congrArg (fun j ↦ (shapeKeptOrderIso μ j).1) heq
      dsimp at h1; rw [OrderIso.apply_symm_apply] at h1; exact μ.apply_ne _ h1

/-- Compatibility of `shapeKeptOrderIso` with matching partners in `rnaShape μ` and `μ`. -/
@[simp]
theorem shapeKeptOrderIso_rnaShape_val {n : ℕ} (μ : TauCeti.PerfectMatching (Fin (2 * n)))
    (i : Fin (2 * rnaShapeSize μ)) :
    (shapeKeptOrderIso μ ((rnaShape μ).val i)).1 = μ.val (shapeKeptOrderIso μ i).1 :=
  (congrArg (fun j ↦ (shapeKeptOrderIso μ j).1)
    (TauCeti.PerfectMatching.ofInvolutive_apply _ _ i)).trans
    (congrArg Subtype.val ((shapeKeptOrderIso μ).apply_symm_apply _))

/-- A shape index `i` is a starting point in `rnaShape μ` iff its underlying kept vertex is a
starting point in `μ`. -/
theorem isStart_rnaShape_iff {n : ℕ} (μ : TauCeti.PerfectMatching (Fin (2 * n)))
    (i : Fin (2 * rnaShapeSize μ)) :
    isStart (rnaShape μ) i ↔ isStart μ (shapeKeptOrderIso μ i).1 := by
  rw [isStart_iff, isStart_iff, ← shapeKeptOrderIso_rnaShape_val μ i]
  exact ((shapeKeptOrderIso μ).lt_iff_lt).symm

private theorem kept_gap_all_start {n : ℕ} {μ : TauCeti.PerfectMatching (Fin (2 * n))}
    {a a' b : Fin (2 * n)} (ha'b : a' < b) (hμa : μ.val a = b)
    (hnone : ∀ z : Fin (2 * n), a < z → z < a' → ¬ isShapeKeptVertex μ z) :
    ∀ x : Fin (2 * n), a < x → x < a' → x < μ.val x := by
  have hdesc : ∀ k (x : Fin (2 * n)), x.1 - a.1 = k → a < x → x < a' → μ.val x < x → False :=
    fun k ↦ Nat.strong_induction_on k fun k ih x hk hax hxa' hμx ↦ by
      have hnk := hnone x hax hxa'
      rw [isShapeKeptVertex_def, not_not, min_eq_right hμx.le, max_eq_left hμx.le] at hnk
      rcases hnk with ⟨_, ha1, hpartner⟩; have := Fin.lt_def.mp hax
      let x' : Fin (2 * n) := ⟨x.1 - 1, by omega⟩
      have hμx' : μ.val x' = ⟨(μ.val x).1 + 1, ha1⟩ := μ.apply_eq_of_apply_eq (Fin.ext hpartner)
      rcases eq_or_lt_of_le (Fin.le_def.mpr (by dsimp [x']; omega) : a ≤ x') with heq | hlt'
      · have h1 := congrArg Fin.val (hμa.symm.trans (heq ▸ hμx')); dsimp at h1
        have := Fin.lt_def.mp ha'b; have := Fin.lt_def.mp hxa'; have := Fin.lt_def.mp hμx; omega
      · exact ih (x'.1 - a.1) (by dsimp [x'] at *; omega) x' rfl hlt'
          (lt_trans (Fin.lt_def.mpr (by dsimp [x']; omega)) hxa')
          (by rw [hμx', Fin.lt_def]; dsimp [x']; omega)
  exact fun x hax hxa' ↦ by_contra fun hnot ↦
    hdesc (x.1 - a.1) x rfl hax hxa' (lt_of_le_of_ne (not_lt.mp hnot) (μ.apply_ne x))

private theorem kept_gap_all_end {n : ℕ} {μ : TauCeti.PerfectMatching (Fin (2 * n))}
    {a b' b : Fin (2 * n)} (hab' : a < b') (hμb : μ.val b = a)
    (hnone : ∀ z : Fin (2 * n), b' < z → z < b → ¬ isShapeKeptVertex μ z) :
    ∀ y : Fin (2 * n), b' < y → y < b → μ.val y < y := by
  have hasc : ∀ k (y : Fin (2 * n)), b.1 - y.1 = k → b' < y → y < b → y < μ.val y → False :=
    fun k ↦ Nat.strong_induction_on k fun k ih y hk hb'y hyb hyμ ↦ by
      have hnk := hnone y hb'y hyb
      rw [isShapeKeptVertex_def, not_not, min_eq_left hyμ.le, max_eq_right hyμ.le] at hnk
      rcases hnk with ⟨_, hy1, hpartner⟩; have := Fin.lt_def.mp hyb
      let y' : Fin (2 * n) := ⟨y.1 + 1, hy1⟩
      rcases eq_or_lt_of_le (Fin.le_def.mpr (by dsimp [y']; omega) : y' ≤ b) with heq | hlt'
      · have h1 : (μ.val y').1 = a.1 :=
          (congrArg (fun z ↦ (μ.val z).1) heq).trans (congrArg Fin.val hμb)
        dsimp [y'] at h1; rw [hpartner] at h1
        have := Fin.lt_def.mp hab'; have := Fin.lt_def.mp hb'y; have := Fin.lt_def.mp hyμ; omega
      · exact ih (b.1 - y'.1) (by dsimp [y'] at *; omega) y' rfl
          (lt_trans hb'y (Fin.lt_def.mpr (by dsimp [y']; omega))) hlt'
          (by rw [Fin.lt_def, hpartner]; dsimp [y']; omega)
  exact fun y hb'y hyb ↦ by_contra fun hnot ↦
    hasc (b.1 - y.1) y rfl hb'y hyb (lt_of_le_of_ne (not_lt.mp hnot) (μ.apply_ne y).symm)

/-- Every RNA shape `rnaShape μ` (whether `μ` is crossing or non-crossing) avoids `pattern21`. -/
theorem rnaShape_avoids_pattern21 {n : ℕ} (μ : TauCeti.PerfectMatching (Fin (2 * n))) :
    occurrenceCount (rnaShape μ) pattern21 = 0 := by
  by_contra hne
  obtain ⟨i, hi⟩ := Finset.card_pos.mp
    (occurrenceCount_pattern21_eq_card_start (rnaShape μ) ▸ Nat.pos_of_ne_zero hne)
  rcases (isPattern21Start_def (rnaShape μ) i).mp (Finset.mem_filter.mp hi).2 with
    ⟨hi1, hlt_i1, heq_val⟩
  let e := shapeKeptOrderIso μ; let i' : Fin (2 * rnaShapeSize μ) := ⟨i.1 + 1, hi1⟩
  let j' := (rnaShape μ).val i'; let j := (rnaShape μ).val i
  have haa' : (e i).1 < (e i').1 := e.strictMono (Fin.lt_def.mpr (by dsimp [i']; omega))
  have ha'b' : (e i').1 < (e j').1 := e.strictMono (Fin.lt_def.mpr hlt_i1)
  have hb'b : (e j').1 < (e j).1 := e.strictMono (Fin.lt_def.mpr (by dsimp [j, j', i']; omega))
  let a := (e i).1; let a' := (e i').1; let b' := (e j').1; let b := (e j).1
  have hμa : μ.val a = b := (shapeKeptOrderIso_rnaShape_val μ i).symm
  have hμa' : μ.val a' = b' := (shapeKeptOrderIso_rnaShape_val μ i').symm
  have hμb := μ.apply_eq_of_apply_eq hμa; have hμb' := μ.apply_eq_of_apply_eq hμa'
  have hnone (u v : Fin (2 * rnaShapeSize μ)) (huv : v.1 = u.1 + 1) (z : Fin (2 * n))
      (huz : (e u).1 < z) (hzv : z < (e v).1) : ¬ isShapeKeptVertex μ z := fun hzk ↦ by
    have hek : (e (e.symm ⟨z, (mem_shapeKeptSet μ z).mpr hzk⟩)).1 = z :=
      congrArg Subtype.val (e.apply_symm_apply _)
    have := Fin.lt_def.mp (e.lt_iff_lt.mp (Subtype.coe_lt_coe.mp (hek ▸ huz)))
    have := Fin.lt_def.mp (e.lt_iff_lt.mp (Subtype.coe_lt_coe.mp (hek ▸ hzv))); omega
  have hnoneL := hnone i i' rfl; have hnoneR := hnone j' j heq_val
  have hall_s := kept_gap_all_start (lt_trans ha'b' hb'b) hμa hnoneL
  have hall_e := kept_gap_all_end (lt_trans haa' ha'b') hμb hnoneR
  have ha_lt := Fin.lt_def.mp haa'; have hb_lt := Fin.lt_def.mp hb'b
  have hwalkL : ∀ t < a'.1 - a.1,
      t < b.1 - b'.1 ∧ ∀ hx : a'.1 - t < 2 * n, (μ.val ⟨a'.1 - t, hx⟩).1 = b'.1 + t := fun t ↦ by
    induction t with
    | zero => exact fun _ ↦ ⟨by omega, fun _ ↦ congrArg Fin.val hμa'⟩
    | succ t ih =>
      intro ht1; obtain ⟨_, hprev⟩ := ih (by omega)
      let x : Fin (2 * n) := ⟨a'.1 - (t + 1), by have := a'.2; omega⟩
      have hax : a < x := Fin.lt_def.mpr (by dsimp [x]; omega)
      have hxa' : x < a' := Fin.lt_def.mpr (by dsimp [x]; omega)
      have hnx := hnoneL x hax hxa'; have hxs := hall_s x hax hxa'
      rw [isShapeKeptVertex_def, not_not, min_eq_left hxs.le, max_eq_right hxs.le] at hnx
      rcases hnx with ⟨hlt2, hx1, hpartner⟩
      rw [(Fin.ext (by dsimp [x]; omega) :
          (⟨x.1 + 1, hx1⟩ : Fin (2 * n)) = ⟨a'.1 - t, by omega⟩), hprev (by omega)] at hpartner
      have hv : (μ.val x).1 = b'.1 + (t + 1) := by have := hlt2; omega
      have : b'.1 + (t + 1) ≠ b.1 := fun hbeq ↦
        (ne_of_gt hax) (μ.val.injective ((Fin.ext (hv ▸ hbeq)).trans hμa.symm))
      exact ⟨by omega, fun _ ↦ hv⟩
  have hwalkR : ∀ t < b.1 - b'.1,
      t < a'.1 - a.1 ∧ ∀ hy : b'.1 + t < 2 * n, (μ.val ⟨b'.1 + t, hy⟩).1 = a'.1 - t := fun t ↦ by
    induction t with
    | zero => exact fun _ ↦ ⟨by omega, fun _ ↦ congrArg Fin.val hμb'⟩
    | succ t ih =>
      intro ht1; obtain ⟨_, hprev⟩ := ih (by omega)
      let y : Fin (2 * n) := ⟨b'.1 + (t + 1), by have := b.2; omega⟩
      have hb'y : b' < y := Fin.lt_def.mpr (by dsimp [y]; omega)
      have hyb : y < b := Fin.lt_def.mpr (by dsimp [y]; omega)
      have hny := hnoneR y hb'y hyb; have hye := hall_e y hb'y hyb
      rw [isShapeKeptVertex_def, not_not, min_eq_right hye.le, max_eq_left hye.le] at hny
      rcases hny with ⟨_, hy1, hpartner⟩
      have h1 := congrArg Fin.val (μ.apply_eq_of_apply_eq (Fin.ext hpartner
        : μ.val ⟨(μ.val y).1 + 1, hy1⟩ = ⟨y.1 - 1, by dsimp [y]; omega⟩))
      rw [(Fin.ext (by change b'.1 + (t + 1) - 1 = b'.1 + t; omega) :
          (⟨y.1 - 1, by dsimp [y]; omega⟩ : Fin (2 * n)) = ⟨b'.1 + t, by omega⟩),
        hprev (by omega)] at h1
      have hv : (μ.val y).1 = a'.1 - (t + 1) := by dsimp at h1; omega
      have : a'.1 - (t + 1) ≠ a.1 := fun haeq ↦
        (ne_of_lt hyb) (μ.val.injective ((Fin.ext (hv ▸ haeq)).trans hμb.symm))
      exact ⟨by omega, fun _ ↦ hv⟩
  have hd_eq : a'.1 - a.1 = b.1 - b'.1 := by_contra fun hne_d ↦ (lt_or_gt_of_ne hne_d).elim
    (fun h ↦ lt_irrefl _ (hwalkR _ h).1) (fun h ↦ lt_irrefl _ (hwalkL _ h).1)
  let t0 := a'.1 - a.1 - 1
  have hlast := (hwalkL t0 (by dsimp [t0]; omega)).2 (by dsimp [t0]; have := a'.2; omega)
  rw [(Fin.ext (by dsimp [t0]; omega) :
    (⟨a'.1 - t0, by dsimp [t0]; have := a'.2; omega⟩ : Fin (2 * n)) =
      ⟨a.1 + 1, by omega⟩)] at hlast
  have ha_kept := (mem_shapeKeptSet μ a).mp (e i).2
  have hab := lt_trans haa' (lt_trans ha'b' hb'b)
  rw [isShapeKeptVertex_def, hμa, min_eq_left hab.le, max_eq_right hab.le] at ha_kept
  exact ha_kept
    ⟨by have := Fin.lt_def.mp ha'b'; omega, by omega, by rw [hlast]; dsimp [t0]; omega⟩

/-- RNA shape reduction preserves the non-crossing property. -/
theorem isNoncrossingMatching_rnaShape {n : ℕ} {μ : TauCeti.PerfectMatching (Fin (2 * n))}
    (hnc : μ.val.IsNoncrossingMatching) : (rnaShape μ).val.IsNoncrossingMatching :=
  hnc.of_semiconj (fun _ _ h ↦ (shapeKeptOrderIso μ).strictMono h)
    fun i ↦ shapeKeptOrderIso_rnaShape_val μ i

/-- If `μ` avoids `pattern21`, its RNA shape has the same size `n`. -/
theorem rnaShapeSize_eq_of_avoids_pattern21 {n : ℕ}
    {μ : TauCeti.PerfectMatching (Fin (2 * n))} (h : occurrenceCount μ pattern21 = 0) :
    rnaShapeSize μ = n := by have := rnaShapeSize_add_occurrenceCount_pattern21 μ; omega

private theorem orderIso_fin_unique {K : ℕ} {α : Type*} [LinearOrder α] (e₁ e₂ : Fin K ≃o α) :
    e₁ = e₂ := by
  have hmono (g : Fin K → Fin K) (hg : StrictMono g) (i : Fin K) : i ≤ g i := by
    have hind : ∀ m (hm : m < K), (⟨m, hm⟩ : Fin K) ≤ g ⟨m, hm⟩ := fun m ↦ by
      induction m with
      | zero => exact fun _ ↦ Fin.le_def.mpr (Nat.zero_le _)
      | succ m ih =>
        intro hm; have := Fin.le_def.mp (ih (by omega))
        have := Fin.lt_def.mp (hg (Fin.lt_def.mpr (by dsimp; omega) :
          (⟨m, by omega⟩ : Fin K) < ⟨m + 1, hm⟩))
        rw [Fin.le_def]; dsimp at *; omega
    exact hind i.1 i.2
  ext i; let h : Fin K ≃o Fin K := e₁.trans e₂.symm
  simpa [h] using congrArg e₂ (le_antisymm
    (by simpa [h] using hmono h.symm h.symm.strictMono (h i)) (hmono h h.strictMono i))

/-- Every `pattern21`-avoiding matching equals its own RNA shape up to the canonical vertex
reindexing `finCongr`. -/
theorem rnaShape_eq_self_of_avoids_pattern21 {n : ℕ}
    {μ : TauCeti.PerfectMatching (Fin (2 * n))} (h : occurrenceCount μ pattern21 = 0) :
    TauCeti.PerfectMatching.congr
        (finCongr (by rw [rnaShapeSize_eq_of_avoids_pattern21 h])) (rnaShape μ) = μ := by
  have hsz := rnaShapeSize_eq_of_avoids_pattern21 h
  have huniv : shapeKeptSet μ = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [card_shapeKeptSet, hsz, Fintype.card_fin])
  let e2 : Fin (2 * rnaShapeSize μ) ≃o ↥(shapeKeptSet μ) :=
    { toEquiv := ⟨fun i ↦ ⟨⟨i.1, by omega⟩, by rw [huniv]; exact Finset.mem_univ _⟩,
        fun x ↦ ⟨x.1.1, by omega⟩, fun _ ↦ Fin.ext rfl, fun _ ↦ Subtype.ext (Fin.ext rfl)⟩
      map_rel_iff' := fun {_ _} ↦ by rfl }
  have he := orderIso_fin_unique (shapeKeptOrderIso μ) e2
  refine Subtype.ext (Equiv.ext fun x ↦ Fin.ext ?_)
  rw [TauCeti.PerfectMatching.congr_val_apply]
  let i : Fin (2 * rnaShapeSize μ) := (finCongr (by rw [hsz])).symm x
  have hpartner := congrArg Fin.val (shapeKeptOrderIso_rnaShape_val μ i)
  have hi1 : (shapeKeptOrderIso μ i).1 = x := by rw [he]; rfl
  have hi2 : ((shapeKeptOrderIso μ ((rnaShape μ).val i)).1).1 = ((rnaShape μ).val i).1 := by
    rw [he]; rfl
  rwa [hi1, hi2] at hpartner

end RNAShapeReduction

section MotzkinEnumeration

/-- The set of non-crossing `pattern21`-avoiding matchings of size `n`. -/
def ncAvoidSet (n : ℕ) : Finset (TauCeti.PlanarMatching (2 * n)) :=
  Finset.univ.filter fun μ ↦ occurrenceCount μ.1 pattern21 = 0

/-- Membership characterization for `ncAvoidSet`. -/
@[simp, grind =]
theorem mem_ncAvoidSet {n : ℕ} (μ : TauCeti.PlanarMatching (2 * n)) :
    μ ∈ ncAvoidSet n ↔ occurrenceCount μ.1 pattern21 = 0 := by simp [ncAvoidSet]

/-- The number of non-crossing `pattern21`-avoiding matchings of size `n`. -/
def ncAvoidCount (n : ℕ) : ℕ := (ncAvoidSet n).card

/-- Defining equation for `ncAvoidCount`. -/
theorem ncAvoidCount_def (n : ℕ) : ncAvoidCount n = (ncAvoidSet n).card := by rfl

/-- The set of irreducible non-crossing `pattern21`-avoiding matchings of size `n` (those
containing the outer arc `(0, 2 * n - 1)`). -/
def outerNcAvoidSet (n : ℕ) : Finset (TauCeti.PlanarMatching (2 * n)) :=
  (ncAvoidSet n).filter fun μ ↦ PaperLib.PlanarMatching.IsIrreducible μ

/-- Membership characterization for `outerNcAvoidSet`. -/
@[simp, grind =]
theorem mem_outerNcAvoidSet {n : ℕ} (μ : TauCeti.PlanarMatching (2 * n)) :
    μ ∈ outerNcAvoidSet n ↔
      occurrenceCount μ.1 pattern21 = 0 ∧ PaperLib.PlanarMatching.IsIrreducible μ := by
  simp [outerNcAvoidSet]

/-- The number of irreducible non-crossing `pattern21`-avoiding matchings of size `n`. -/
def outerNcAvoidCount (n : ℕ) : ℕ := (outerNcAvoidSet n).card

/-- Defining equation for `outerNcAvoidCount`. -/
theorem outerNcAvoidCount_def (n : ℕ) : outerNcAvoidCount n = (outerNcAvoidSet n).card := by rfl

/-- There is 1 non-crossing `pattern21`-avoiding matching of size 0. -/
theorem ncAvoidCount_zero : ncAvoidCount 0 = 1 := by
  have huniv : ncAvoidSet 0 = Finset.univ := by
    ext μ; simp only [mem_ncAvoidSet, Finset.mem_univ, iff_true]
    have := occurrenceCount_le (n := 0) (p := 2) (by omega) μ.1 pattern21; omega
  rw [ncAvoidCount_def, huniv, Finset.card_univ]
  exact (Fintype.card_congr (TauCeti.PlanarMatching.cast (rfl : 2 * 0 = 0) :
    TauCeti.PlanarMatching (2 * 0) ≃ TauCeti.PlanarMatching 0)).trans Fintype.card_unique

/-- There are 0 irreducible non-crossing `pattern21`-avoiding matchings of size 0. -/
theorem outerNcAvoidCount_zero : outerNcAvoidCount 0 = 0 := by
  rw [outerNcAvoidCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro μ hμ
  obtain ⟨hk, _⟩ := PaperLib.PlanarMatching.isIrreducible_iff.mp ((mem_outerNcAvoidSet μ).mp hμ).2
  omega

/-- There is 1 irreducible non-crossing `pattern21`-avoiding matching of size 1. -/
theorem outerNcAvoidCount_one : outerNcAvoidCount 1 = 1 := by
  have hsingle : outerNcAvoidSet 1 = {TauCeti.PlanarMatching.nested 1} := by
    ext μ
    simp only [mem_outerNcAvoidSet, Finset.mem_singleton]
    constructor
    · intro _
      apply TauCeti.PlanarMatching.ext
      intro a
      have h0 : (μ.1.val 0).1 = 1 := by
        have hne : (μ.1.val 0).1 ≠ 0 := fun h ↦ μ.1.apply_ne 0 (Fin.ext h)
        have := (μ.1.val 0).2
        omega
      have h1 : (μ.1.val 1).1 = 0 :=
        congrArg Fin.val (μ.1.apply_eq_of_apply_eq (Fin.ext h0 : μ.1.val 0 = 1))
      fin_cases a
      · apply Fin.ext; simpa [TauCeti.PlanarMatching.nested_val] using h0
      · apply Fin.ext; simpa [TauCeti.PlanarMatching.nested_val] using h1
    · rintro rfl
      refine ⟨?_, ?_⟩
      · have := occurrenceCount_pattern21_lt (n := 1) (by omega) (TauCeti.PlanarMatching.nested 1).1
        omega
      · exact PaperLib.PlanarMatching.isIrreducible_iff.mpr
          ⟨by omega, by simp [TauCeti.PlanarMatching.nested_val]⟩
  rw [outerNcAvoidCount_def, hsingle, Finset.card_singleton]

private theorem avoid21_of_not_start {n : ℕ} {μ : TauCeti.PerfectMatching (Fin (2 * n))}
    (h : ∀ i : Fin (2 * n), ¬ isPattern21Start μ i) : occurrenceCount μ pattern21 = 0 :=
  occurrenceCount_pattern21_eq_card_start μ ▸ Finset.card_eq_zero.mpr
    (Finset.eq_empty_iff_forall_notMem.mpr fun i hi ↦ h i (Finset.mem_filter.mp hi).2)

private theorem not_isPattern21Start_of_avoid21 {n : ℕ}
    {μ : TauCeti.PerfectMatching (Fin (2 * n))} (h : occurrenceCount μ pattern21 = 0)
    (i : Fin (2 * n)) : ¬ isPattern21Start μ i := fun hi ↦ by
  have := (occurrenceCount_pattern21_eq_card_start μ).symm ▸
    Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩; omega

private theorem cast_val_nat {k l : ℕ} (h : k = l) (x : TauCeti.PlanarMatching k) (i : Fin l) :
    ((TauCeti.PlanarMatching.cast h x).1.val i).1 = (x.1.val (Fin.cast h.symm i)).1 := by
  have h1 := TauCeti.PlanarMatching.cast_apply_val_apply h x (Fin.cast h.symm i)
  have h2 : Fin.cast h (Fin.cast h.symm i) = i := Fin.ext rfl
  rw [h2] at h1
  rw [h1]
  rfl

private theorem isIrreducible_cast_iff {k l : ℕ} (h : k = l) (x : TauCeti.PlanarMatching k) :
    PaperLib.PlanarMatching.IsIrreducible (TauCeti.PlanarMatching.cast h x) ↔
      PaperLib.PlanarMatching.IsIrreducible x := by
  subst h
  rw [TauCeti.PlanarMatching.cast_refl]
  rfl

private theorem cast_nest_val_zero {m : ℕ} (h : 2 * m + 2 = 2 * (m + 1))
    (x : TauCeti.PlanarMatching (2 * m)) :
    ((TauCeti.PlanarMatching.cast h (PaperLib.PlanarMatching.nest x)).1.val ⟨0, by omega⟩).1 =
      2 * m + 1 := by
  rw [cast_val_nat]
  have h0 : Fin.cast h.symm ⟨0, by omega⟩ = (0 : Fin (2 * m + 2)) := Fin.ext rfl
  rw [h0, PaperLib.PlanarMatching.nest_val_zero]
  simp

private theorem cast_nest_val_last {m : ℕ} (h : 2 * m + 2 = 2 * (m + 1))
    (x : TauCeti.PlanarMatching (2 * m)) :
    ((TauCeti.PlanarMatching.cast h
      (PaperLib.PlanarMatching.nest x)).1.val ⟨2 * m + 1, by omega⟩).1 = 0 := by
  rw [cast_val_nat]
  have hlast : Fin.cast h.symm ⟨2 * m + 1, by omega⟩ = Fin.last (2 * m + 1) := Fin.ext rfl
  rw [hlast, PaperLib.PlanarMatching.nest_val_last]
  simp

private theorem cast_nest_val_mid {m : ℕ} (h : 2 * m + 2 = 2 * (m + 1))
    (x : TauCeti.PlanarMatching (2 * m)) (y : Fin (2 * m)) :
    ((TauCeti.PlanarMatching.cast h
      (PaperLib.PlanarMatching.nest x)).1.val ⟨y.1 + 1, by omega⟩).1 = (x.1.val y).1 + 1 := by
  rw [cast_val_nat]
  have hy : Fin.cast h.symm ⟨y.1 + 1, by omega⟩ = y.castSucc.succ := Fin.ext rfl
  rw [hy, PaperLib.PlanarMatching.nest_val_succ_castSucc]
  simp

private theorem avoid21_cast_nest_iff {m : ℕ} (hm : 1 ≤ m) (h : 2 * m + 2 = 2 * (m + 1))
    (x : TauCeti.PlanarMatching (2 * m)) :
    occurrenceCount (TauCeti.PlanarMatching.cast h (PaperLib.PlanarMatching.nest x)).1 pattern21 =
      0 ↔ occurrenceCount x.1 pattern21 = 0 ∧ ¬ PaperLib.PlanarMatching.IsIrreducible x := by
  let ν := TauCeti.PlanarMatching.cast h (PaperLib.PlanarMatching.nest x)
  have hirr : PaperLib.PlanarMatching.IsIrreducible x ↔
      (x.1.val ⟨0, by omega⟩).1 = 2 * m - 1 := by
    rw [PaperLib.PlanarMatching.isIrreducible_iff]
    exact ⟨fun ⟨_, hval⟩ ↦ hval, fun hval ↦ ⟨by omega, hval⟩⟩
  have hzero : isPattern21Start ν.1 ⟨0, by omega⟩ ↔
      PaperLib.PlanarMatching.IsIrreducible x := by
    rw [isPattern21Start_def, hirr]
    have hv0 := cast_nest_val_zero h x
    have hv1 := cast_nest_val_mid h x ⟨0, by omega⟩
    have h0ne : (x.1.val ⟨0, by omega⟩).1 ≠ 0 :=
      fun h0 ↦ x.1.apply_ne ⟨0, by omega⟩ (Fin.ext h0)
    have hfin1 : (⟨(⟨0, by omega⟩ : Fin (2 * (m + 1))).1 + 1, by dsimp; omega⟩ :
        Fin (2 * (m + 1))) = ⟨(⟨0, by omega⟩ : Fin (2 * m)).1 + 1, by dsimp; omega⟩ :=
      Fin.ext rfl
    constructor
    · rintro ⟨_, _, heq⟩
      rw [hv0, hfin1, hv1] at heq
      omega
    · intro hx0
      refine ⟨by dsimp; omega, ?_, ?_⟩
      · rw [hfin1, hv1]
        dsimp
        omega
      · rw [hv0, hfin1, hv1]
        omega
  constructor
  · intro h21
    refine ⟨avoid21_of_not_start fun y hy ↦ ?_, fun hx_irr ↦
      not_isPattern21Start_of_avoid21 h21 ⟨0, by omega⟩ (hzero.mpr hx_irr)⟩
    rcases (isPattern21Start_def x.1 y).mp hy with ⟨hy1, hlt, heq⟩
    have hnext : (⟨(⟨y.1 + 1, by omega⟩ : Fin (2 * (m + 1))).1 + 1, by dsimp; omega⟩ :
        Fin (2 * (m + 1))) = ⟨(⟨y.1 + 1, hy1⟩ : Fin (2 * m)).1 + 1, by dsimp; omega⟩ :=
      Fin.ext rfl
    refine not_isPattern21Start_of_avoid21 h21 ⟨y.1 + 1, by omega⟩
      ((isPattern21Start_def ν.1 _).mpr ⟨by dsimp; omega, ?_, ?_⟩)
    · rw [hnext, cast_nest_val_mid]
      dsimp
      omega
    · rw [cast_nest_val_mid, hnext, cast_nest_val_mid]
      omega
  · rintro ⟨h21, hnot_irr⟩
    refine avoid21_of_not_start fun i hi ↦ ?_
    rcases Nat.eq_zero_or_pos i.1 with hi0 | _
    · exact hnot_irr (hzero.mp ((Fin.ext hi0 : i = ⟨0, by omega⟩) ▸ hi))
    · rcases (isPattern21Start_def ν.1 i).mp hi with ⟨hi1, hlt, heq⟩
      have hi_lt : i.1 < 2 * m := by
        by_contra hge
        have hilast : i.1 = 2 * m := by omega
        have hfin : (⟨i.1 + 1, hi1⟩ : Fin (2 * (m + 1))) = ⟨2 * m + 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hfin, cast_nest_val_last] at hlt
        omega
      let y : Fin (2 * m) := ⟨i.1 - 1, by omega⟩
      have hy1 : y.1 + 1 < 2 * m := by dsimp [y]; omega
      have hfi : i = ⟨y.1 + 1, by omega⟩ := Fin.ext (by dsimp [y]; omega)
      have hfi1 : (⟨i.1 + 1, hi1⟩ : Fin (2 * (m + 1))) =
          ⟨(⟨y.1 + 1, hy1⟩ : Fin (2 * m)).1 + 1, by dsimp; omega⟩ :=
        Fin.ext (by dsimp [y]; omega)
      have hlt' : (⟨(⟨y.1 + 1, hy1⟩ : Fin (2 * m)).1 + 1, by dsimp; omega⟩ :
          Fin (2 * (m + 1))).1 < (ν.1.val ⟨(⟨y.1 + 1, hy1⟩ : Fin (2 * m)).1 + 1,
            by dsimp; omega⟩).1 := by
        rw [← hfi1]; exact hlt
      have heq' : (ν.1.val ⟨y.1 + 1, by omega⟩).1 =
          (ν.1.val ⟨(⟨y.1 + 1, hy1⟩ : Fin (2 * m)).1 + 1, by dsimp; omega⟩).1 + 1 := by
        rw [← hfi, ← hfi1]; exact heq
      rw [cast_nest_val_mid, cast_nest_val_mid] at heq'
      rw [cast_nest_val_mid] at hlt'
      exact not_isPattern21Start_of_avoid21 h21 y
        ((isPattern21Start_def x.1 y).mpr ⟨hy1, by dsimp [y] at hlt' ⊢; omega, by omega⟩)

private theorem cast_append_val_lt {k l n : ℕ} (h : 2 * k + 2 * l = 2 * n)
    (μ₁ : TauCeti.PlanarMatching (2 * k)) (μ₂ : TauCeti.PlanarMatching (2 * l))
    {i : Fin (2 * n)} (hi : i.1 < 2 * k) :
    ((TauCeti.PlanarMatching.cast h (μ₁.append μ₂)).1.val i).1 = (μ₁.1.val ⟨i.1, hi⟩).1 := by
  rw [cast_val_nat]
  have hcast : Fin.cast h.symm i = Fin.castAdd (2 * l) ⟨i.1, hi⟩ := Fin.ext rfl
  rw [hcast, TauCeti.PlanarMatching.append_val_castAdd]
  rfl

private theorem cast_append_val_ge {k l n : ℕ} (h : 2 * k + 2 * l = 2 * n)
    (μ₁ : TauCeti.PlanarMatching (2 * k)) (μ₂ : TauCeti.PlanarMatching (2 * l))
    {i : Fin (2 * n)} (hi : 2 * k ≤ i.1) :
    ((TauCeti.PlanarMatching.cast h (μ₁.append μ₂)).1.val i).1 =
      2 * k + (μ₂.1.val ⟨i.1 - 2 * k, by omega⟩).1 := by
  rw [cast_val_nat]
  have hcast : Fin.cast h.symm i = Fin.natAdd (2 * k) ⟨i.1 - 2 * k, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  rw [hcast, TauCeti.PlanarMatching.append_val_natAdd]
  rfl

private theorem avoid21_cast_append_iff {k l n : ℕ} (h : 2 * k + 2 * l = 2 * n)
    (μ₁ : TauCeti.PlanarMatching (2 * k)) (μ₂ : TauCeti.PlanarMatching (2 * l)) :
    occurrenceCount (TauCeti.PlanarMatching.cast h (μ₁.append μ₂)).1 pattern21 = 0 ↔
      occurrenceCount μ₁.1 pattern21 = 0 ∧ occurrenceCount μ₂.1 pattern21 = 0 := by
  let ν := TauCeti.PlanarMatching.cast h (μ₁.append μ₂)
  constructor
  · intro h21
    refine ⟨avoid21_of_not_start fun i hi ↦ ?_, avoid21_of_not_start fun j hj ↦ ?_⟩
    · rcases (isPattern21Start_def μ₁.1 i).mp hi with ⟨hi1, hlt, heq⟩
      have hi1_n : (⟨i.1, by omega⟩ : Fin (2 * n)).1 + 1 < 2 * n := by dsimp; omega
      have hfi : (⟨(⟨i.1, by omega⟩ : Fin (2 * n)).1 + 1, hi1_n⟩ : Fin (2 * n)) =
          ⟨i.1 + 1, by omega⟩ := Fin.ext rfl
      refine not_isPattern21Start_of_avoid21 h21 ⟨i.1, by omega⟩
        ((isPattern21Start_def ν.1 _).mpr ⟨hi1_n, ?_, ?_⟩)
      · rw [hfi, cast_append_val_lt h μ₁ μ₂ hi1]
        exact hlt
      · rw [cast_append_val_lt h μ₁ μ₂ i.2, hfi, cast_append_val_lt h μ₁ μ₂ hi1]
        exact heq
    · rcases (isPattern21Start_def μ₂.1 j).mp hj with ⟨hj1, hlt, heq⟩
      have hj_lt : (⟨2 * k + j.1, by omega⟩ : Fin (2 * n)).1 + 1 < 2 * n := by dsimp; omega
      have hfi : (⟨(⟨2 * k + j.1, by omega⟩ : Fin (2 * n)).1 + 1, hj_lt⟩ : Fin (2 * n)) =
          ⟨2 * k + (j.1 + 1), by omega⟩ := Fin.ext (by dsimp; omega)
      refine not_isPattern21Start_of_avoid21 h21 ⟨2 * k + j.1, by omega⟩
        ((isPattern21Start_def ν.1 _).mpr ⟨hj_lt, ?_, ?_⟩)
      · rw [hfi, cast_append_val_ge h μ₁ μ₂ (by dsimp; omega)]
        have hsub : (⟨2 * k + (j.1 + 1) - 2 * k, by omega⟩ : Fin (2 * l)) = ⟨j.1 + 1, hj1⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hsub]
        dsimp
        omega
      · rw [cast_append_val_ge h μ₁ μ₂ (by dsimp; omega),
          hfi, cast_append_val_ge h μ₁ μ₂ (by dsimp; omega)]
        have hsub0 : (⟨2 * k + j.1 - 2 * k, by omega⟩ : Fin (2 * l)) = j :=
          Fin.ext (by dsimp; omega)
        have hsub1 : (⟨2 * k + (j.1 + 1) - 2 * k, by omega⟩ : Fin (2 * l)) = ⟨j.1 + 1, hj1⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hsub0, hsub1]
        omega
  · rintro ⟨h1, h2⟩
    refine avoid21_of_not_start fun i hi ↦ ?_
    rcases (isPattern21Start_def ν.1 i).mp hi with ⟨hi1, hlt, heq⟩
    by_cases hi1_lt : i.1 + 1 < 2 * k
    · have hi_lt : i.1 < 2 * k := by omega
      rw [cast_append_val_lt h μ₁ μ₂ (i := ⟨i.1 + 1, hi1⟩) hi1_lt] at hlt heq
      rw [cast_append_val_lt h μ₁ μ₂ hi_lt] at heq
      exact not_isPattern21Start_of_avoid21 h1 ⟨i.1, hi_lt⟩
        ((isPattern21Start_def μ₁.1 _).mpr ⟨hi1_lt, hlt, heq⟩)
    · by_cases hi_lt : i.1 < 2 * k
      · rw [cast_append_val_lt h μ₁ μ₂ hi_lt,
          cast_append_val_ge h μ₁ μ₂ (i := ⟨i.1 + 1, hi1⟩) (by dsimp; omega)] at heq
        have := (μ₁.1.val ⟨i.1, hi_lt⟩).2
        omega
      · have hi_ge : 2 * k ≤ i.1 := by omega
        let j : Fin (2 * l) := ⟨i.1 - 2 * k, by omega⟩
        have hj1 : j.1 + 1 < 2 * l := by dsimp [j]; omega
        rw [cast_append_val_ge h μ₁ μ₂ (i := ⟨i.1 + 1, hi1⟩) (by dsimp; omega)] at hlt heq
        rw [cast_append_val_ge h μ₁ μ₂ hi_ge] at heq
        have hsub0 : (⟨i.1 - 2 * k, by omega⟩ : Fin (2 * l)) = j := rfl
        have hsub1 : (⟨i.1 + 1 - 2 * k, by omega⟩ : Fin (2 * l)) = ⟨j.1 + 1, hj1⟩ :=
          Fin.ext (by dsimp [j]; omega)
        rw [hsub0] at heq
        rw [hsub1] at hlt heq
        exact not_isPattern21Start_of_avoid21 h2 j
          ((isPattern21Start_def μ₂.1 j).mpr ⟨hj1, by dsimp [j] at hlt ⊢; omega, by omega⟩)

/-- Adding `outerNcAvoidCount (k + 1)` and `outerNcAvoidCount k` gives `ncAvoidCount k` via
outer-arc nesting (`PaperLib.PlanarMatching.nest`). -/
theorem outerNcAvoidCount_succ_add :
    ∀ k : ℕ, outerNcAvoidCount (k + 1) + outerNcAvoidCount k = ncAvoidCount k
  | 0 => by rw [outerNcAvoidCount_one, outerNcAvoidCount_zero, ncAvoidCount_zero]
  | k + 1 => by
    have hk : 1 ≤ k + 1 := by omega
    have h2 : 2 * (k + 1) + 2 = 2 * (k + 1 + 1) := by omega
    have hbij : (ncAvoidSet (k + 1) \ outerNcAvoidSet (k + 1)).card =
        (outerNcAvoidSet (k + 1 + 1)).card := by
      refine Finset.card_bij
        (fun x _ ↦ TauCeti.PlanarMatching.cast h2 (PaperLib.PlanarMatching.nest x)) ?_ ?_ ?_
      · intro x hx
        rcases Finset.mem_sdiff.mp hx with ⟨hx_nc, hx_not_out⟩
        have hx21 : occurrenceCount x.1 pattern21 = 0 := (mem_ncAvoidSet x).mp hx_nc
        have hx_not_irr : ¬ PaperLib.PlanarMatching.IsIrreducible x := fun hirr ↦
          hx_not_out ((mem_outerNcAvoidSet x).mpr ⟨hx21, hirr⟩)
        refine (mem_outerNcAvoidSet _).mpr ⟨(avoid21_cast_nest_iff hk h2 x).mpr ⟨hx21, hx_not_irr⟩,
          (isIrreducible_cast_iff h2 (PaperLib.PlanarMatching.nest x)).mpr
            (PaperLib.PlanarMatching.isIrreducible_nest x)⟩
      · intro x₁ _ x₂ _ h12
        exact PaperLib.PlanarMatching.nest_injective
          ((TauCeti.PlanarMatching.cast h2).injective h12)
      · intro ν hν
        rcases (mem_outerNcAvoidSet ν).mp hν with ⟨hν21, hν_irr⟩
        let ν' : TauCeti.PlanarMatching (2 * (k + 1) + 2) :=
          TauCeti.PlanarMatching.cast h2.symm ν
        have hν'_irr : PaperLib.PlanarMatching.IsIrreducible ν' :=
          (isIrreducible_cast_iff h2.symm ν).mpr hν_irr
        let x := (PaperLib.PlanarMatching.nestEquiv (2 * (k + 1))).symm ⟨ν', hν'_irr⟩
        have hxnest : PaperLib.PlanarMatching.nest x = ν' :=
          PaperLib.PlanarMatching.nest_nestEquiv_symm_apply ⟨ν', hν'_irr⟩
        have hcast_eq : TauCeti.PlanarMatching.cast h2 (PaperLib.PlanarMatching.nest x) = ν := by
          rw [hxnest]
          dsimp [ν']
          rw [TauCeti.PlanarMatching.cast_cast, TauCeti.PlanarMatching.cast_refl]
          rfl
        have h21_pair := (avoid21_cast_nest_iff hk h2 x).mp (hcast_eq ▸ hν21)
        exact ⟨x, Finset.mem_sdiff.mpr ⟨(mem_ncAvoidSet x).mpr h21_pair.1,
          fun hout ↦ h21_pair.2 ((mem_outerNcAvoidSet x).mp hout).2⟩, hcast_eq⟩
    have hsub : outerNcAvoidSet (k + 1) ⊆ ncAvoidSet (k + 1) :=
      fun _ hμ ↦ (Finset.mem_filter.mp hμ).1
    have hcard := Finset.card_sdiff (s := outerNcAvoidSet (k + 1)) (t := ncAvoidSet (k + 1))
    rw [Finset.inter_eq_left.mpr hsub, hbij] at hcard
    have := Finset.card_le_card hsub
    rw [outerNcAvoidCount_def, outerNcAvoidCount_def, ncAvoidCount_def]
    omega

/-- First-arc convolution recurrence for `ncAvoidCount` (`1 ≤ n`) via
`PaperLib.PlanarMatching.firstArcEquiv` and `TauCeti.PlanarMatching.append`. -/
theorem ncAvoidCount_eq_sum :
    ∀ n : ℕ, 1 ≤ n →
      ncAvoidCount n = ∑ k ∈ Finset.Icc 1 n, outerNcAvoidCount k * ncAvoidCount (n - k)
  | 0, hn => by omega
  | m + 1, _ => by
    let kOf : TauCeti.PlanarMatching (2 * (m + 1)) → ℕ :=
      fun ν ↦ (PaperLib.PlanarMatching.firstArcEquiv m ν).1.1 + 1
    have hkOf_mem : ∀ ν ∈ ncAvoidSet (m + 1), kOf ν ∈ Finset.Icc 1 (m + 1) := fun ν _ ↦
      Finset.mem_Icc.mpr ⟨by dsimp [kOf]; omega,
        by dsimp [kOf]; have := (PaperLib.PlanarMatching.firstArcEquiv m ν).1.2; omega⟩
    rw [ncAvoidCount_def, Finset.card_eq_sum_card_fiberwise hkOf_mem]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hkm⟩
    have hk_eq : 2 * k + 2 * (m + 1 - k) = 2 * (m + 1) := by omega
    rw [outerNcAvoidCount_def, ncAvoidCount_def, ← Finset.card_product]
    refine (Finset.card_bij
      (fun p _ ↦ TauCeti.PlanarMatching.cast hk_eq (p.1.append p.2)) ?_ ?_ ?_).symm
    · intro p hp
      rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
      rcases (mem_outerNcAvoidSet p.1).mp hp1 with ⟨h21_1, hirr_1⟩
      have h21_2 : occurrenceCount p.2.1 pattern21 = 0 := (mem_ncAvoidSet p.2).mp hp2
      refine Finset.mem_filter.mpr ⟨(mem_ncAvoidSet _).mpr
        ((avoid21_cast_append_iff hk_eq p.1 p.2).mpr ⟨h21_1, h21_2⟩), ?_⟩
      obtain ⟨_, h0_val⟩ := PaperLib.PlanarMatching.isIrreducible_iff.mp hirr_1
      have hv0 := PaperLib.PlanarMatching.val_zero_eq_two_mul_firstArcEquiv_fst m
        (TauCeti.PlanarMatching.cast hk_eq (p.1.append p.2))
      have h0_append : ((TauCeti.PlanarMatching.cast hk_eq (p.1.append p.2)).1.val 0 : ℕ) =
          (p.1.1.val ⟨0, by omega⟩ : ℕ) := by
        have hlt0 : (0 : Fin (2 * (m + 1))).1 < 2 * k := by dsimp; omega
        simpa using cast_append_val_lt hk_eq p.1 p.2 (i := (0 : Fin (2 * (m + 1)))) hlt0
      dsimp [kOf]
      omega
    · intro p₁ _ p₂ _ heq
      have hagg : p₁.1.append p₁.2 = p₂.1.append p₂.2 :=
        (TauCeti.PlanarMatching.cast hk_eq).injective heq
      have h1 : p₁.1 = p₂.1 := by
        apply TauCeti.PlanarMatching.ext
        intro x
        have hx := congrArg
          (fun M : TauCeti.PlanarMatching (2 * k + 2 * (m + 1 - k)) ↦
            M.1.val (Fin.castAdd (2 * (m + 1 - k)) x)) hagg
        rw [TauCeti.PlanarMatching.append_val_castAdd,
          TauCeti.PlanarMatching.append_val_castAdd] at hx
        exact Fin.ext (by simpa using congrArg Fin.val hx)
      have h2 : p₁.2 = p₂.2 := by
        rw [h1] at hagg
        exact PaperLib.PlanarMatching.append_left_cancel hagg
      exact Prod.ext h1 h2
    · intro ν hν
      rcases Finset.mem_filter.mp hν with ⟨hν_nc, hkν⟩
      let dec := PaperLib.PlanarMatching.firstArcEquiv m ν
      have hdec_eq : (PaperLib.PlanarMatching.firstArcEquiv m).symm dec = ν :=
        (PaperLib.PlanarMatching.firstArcEquiv m).symm_apply_apply ν
      have hi_k : dec.1.1 + 1 = k := hkν
      have hk_left : 2 * dec.1.1 + 2 = 2 * k := by omega
      have hk_right : 2 * (m - dec.1.1) = 2 * (m + 1 - k) := by omega
      let μ₁ : TauCeti.PlanarMatching (2 * k) :=
        TauCeti.PlanarMatching.cast hk_left (PaperLib.PlanarMatching.nest dec.2.1)
      let μ₂ : TauCeti.PlanarMatching (2 * (m + 1 - k)) :=
        TauCeti.PlanarMatching.cast hk_right dec.2.2
      have hsymm := PaperLib.PlanarMatching.firstArcEquiv_symm_eq_cast_nest_append
        m dec.1 dec.2.1 dec.2.2
      have hglue : TauCeti.PlanarMatching.cast hk_eq (μ₁.append μ₂) = ν := by
        rw [← hdec_eq, show (PaperLib.PlanarMatching.firstArcEquiv m).symm dec =
            TauCeti.PlanarMatching.cast (by omega : 2 * dec.1.1 + 2 + 2 * (m - dec.1.1) =
              2 * (m + 1)) ((PaperLib.PlanarMatching.nest dec.2.1).append dec.2.2) from hsymm]
        apply TauCeti.PlanarMatching.ext
        intro x
        apply Fin.ext
        by_cases hx : x.1 < 2 * k
        · rw [cast_append_val_lt hk_eq μ₁ μ₂ hx, cast_val_nat, cast_val_nat]
          have hfx : Fin.cast (by omega : 2 * (m + 1) = 2 * dec.1.1 + 2 + 2 * (m - dec.1.1)) x =
              Fin.castAdd (2 * (m - dec.1.1)) ⟨x.1, by omega⟩ := Fin.ext rfl
          rw [hfx, TauCeti.PlanarMatching.append_val_castAdd]
          have hfin : Fin.cast hk_left.symm ⟨x.1, hx⟩ = ⟨x.1, by omega⟩ := Fin.ext rfl
          rw [hfin]
          rfl
        · rw [cast_append_val_ge hk_eq μ₁ μ₂ (by omega), cast_val_nat, cast_val_nat]
          have hfx : Fin.cast (by omega : 2 * (m + 1) = 2 * dec.1.1 + 2 + 2 * (m - dec.1.1)) x =
              Fin.natAdd (2 * dec.1.1 + 2) ⟨x.1 - (2 * dec.1.1 + 2), by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hfx, TauCeti.PlanarMatching.append_val_natAdd]
          dsimp
          have hfin : (⟨x.1 - 2 * k, by omega⟩ : Fin (2 * (m - dec.1.1))) =
              ⟨x.1 - (2 * dec.1.1 + 2), by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hfin]
          omega
      have h21_ν : occurrenceCount ν.1 pattern21 = 0 := (mem_ncAvoidSet ν).mp hν_nc
      have h21_both := (avoid21_cast_append_iff hk_eq μ₁ μ₂).mp (hglue ▸ h21_ν)
      refine ⟨(μ₁, μ₂), Finset.mem_product.mpr ⟨(mem_outerNcAvoidSet μ₁).mpr ⟨h21_both.1,
        (isIrreducible_cast_iff hk_left (PaperLib.PlanarMatching.nest dec.2.1)).mpr
          (PaperLib.PlanarMatching.isIrreducible_nest dec.2.1)⟩,
        (mem_ncAvoidSet μ₂).mpr h21_both.2⟩, hglue⟩

/-- Non-crossing `pattern21`-avoiding matchings of size `n ≥ 1` (`TauCeti.PlanarMatching (2 * n)`)
are counted by the Motzkin number `Nat.motzkin (n - 1)`. -/
theorem card_isNonCrossing_avoid_pattern21 (n : ℕ) (hn : 1 ≤ n) :
    (Finset.univ.filter fun μ : TauCeti.PlanarMatching (2 * n) ↦
      occurrenceCount μ.1 pattern21 = 0).card = Nat.motzkin (n - 1) := by
  let S : PowerSeries ℤ := PowerSeries.mk fun k ↦ (ncAvoidCount k : ℤ)
  let T : PowerSeries ℤ := PowerSeries.mk fun k ↦ (outerNcAvoidCount k : ℤ)
  let M : PowerSeries ℤ := PowerSeries.mk fun m ↦ (ncAvoidCount (m + 1) : ℤ)
  have hTS : (1 + PowerSeries.X) * T = PowerSeries.X * S := by
    ext k; cases k with
    | zero => simp [T, S, outerNcAvoidCount_zero]
    | succ k =>
      have hrec : (outerNcAvoidCount (k + 1) : ℤ) + (outerNcAvoidCount k : ℤ) =
          (ncAvoidCount k : ℤ) := by exact_mod_cast outerNcAvoidCount_succ_add k
      rw [add_mul, one_mul, map_add, PowerSeries.coeff_mk, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_mk, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, hrec]
  have hS_rec : S = 1 + T * S := by
    ext k; cases k with
    | zero => simp [S, T, ncAvoidCount_zero, outerNcAvoidCount_zero]
    | succ k =>
      have hsum : (ncAvoidCount (k + 1) : ℤ) = ∑ j ∈ Finset.Icc 1 (k + 1),
          (outerNcAvoidCount j : ℤ) * (ncAvoidCount (k + 1 - j) : ℤ) := by
        exact_mod_cast ncAvoidCount_eq_sum (k + 1) (by omega)
      simp only [map_add, PowerSeries.coeff_one, Nat.add_one_ne_zero, ↓reduceIte, zero_add]
      rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun x y ↦ PowerSeries.coeff x T * PowerSeries.coeff y S), hsum]
      simp only [T, S, PowerSeries.coeff_mk]
      rw [Finset.sum_range_succ', outerNcAvoidCount_zero, Nat.cast_zero, zero_mul, add_zero]
      exact (Finset.sum_bij (fun j _ ↦ j + 1)
        (fun j hj ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩)
        (fun _ _ _ _ h ↦ by omega)
        (fun j hj ↦ ⟨j - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega),
          by have := Finset.mem_Icc.mp hj; omega⟩)
        (fun j _ ↦ by rw [show k + 1 - (j + 1) = k - j by omega])).symm
  have hS_M : S = 1 + PowerSeries.X * M := by
    ext k; cases k with
    | zero => simp [S, M, ncAvoidCount_zero]
    | succ k =>
      simp only [map_add, PowerSeries.coeff_one, Nat.add_one_ne_zero, ↓reduceIte, zero_add]
      rw [PowerSeries.coeff_mk, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]
  have hquad : PowerSeries.X * M =
      PowerSeries.X * (PowerSeries.X ^ 2 * M ^ 2 + PowerSeries.X * M + 1) := by
    have hmul : (1 + PowerSeries.X) * S = (1 + PowerSeries.X) + (1 + PowerSeries.X) * T * S := by
      nth_rw 1 [hS_rec]; ring
    rw [hTS, hS_M] at hmul
    nth_rw 1 [show PowerSeries.X * M = (1 + PowerSeries.X) * (1 + PowerSeries.X * M) -
      (1 + PowerSeries.X + PowerSeries.X ^ 2 * M) from by ring]
    rw [hmul]; ring
  have hM_eq : PowerSeries.X ^ 2 * M ^ 2 + PowerSeries.X * M + 1 = M := by
    ext m; have hm := congrArg (PowerSeries.coeff (m + 1)) hquad
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul] at hm; exact hm.symm
  have hc := congrArg (PowerSeries.coeff (n - 1)) (PowerSeries.eq_motzkinSeries_iff.mpr hM_eq)
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_motzkinSeries, show n - 1 + 1 = n by omega] at hc
  simpa [ncAvoidCount_def, ncAvoidSet] using Int.ofNat.inj hc

end MotzkinEnumeration

section PatternSurvivalAndExamples

/-- Any matching avoiding `pattern21` avoids `pattern132`. -/
theorem occurrenceCount_pattern132_eq_zero_of_avoid_pattern21 {m : ℕ}
    {ν : TauCeti.PerfectMatching (Fin (2 * m))} (h : occurrenceCount ν pattern21 = 0) :
    occurrenceCount ν pattern132 = 0 := by
  rw [occurrenceCount_eq_zero_iff (by omega) ν pattern132]; intro i j hij
  rcases (hasOccurrence_pattern132_iff ν i j).mp hij with ⟨_, _, _, hi1, hi2, _, h1, h2⟩
  exact (occurrenceCount_eq_zero_iff (by omega) ν pattern21).mp h (i + 1) (j + 1)
    ((hasOccurrence_pattern21_iff ν (i + 1) (j + 1)).mpr
      ⟨by omega, by omega, hi1, hi2, by simpa using h1, by simpa using h2⟩)

/-- Any matching avoiding `pattern21` avoids `pattern321`. -/
theorem occurrenceCount_pattern321_eq_zero_of_avoid_pattern21 {m : ℕ}
    {ν : TauCeti.PerfectMatching (Fin (2 * m))} (h : occurrenceCount ν pattern21 = 0) :
    occurrenceCount ν pattern321 = 0 := by
  rw [occurrenceCount_eq_zero_iff (by omega) ν pattern321]; intro i j hij
  rcases (hasOccurrence_pattern321_iff ν i j).mp hij with ⟨_, _, hi0, hi1, _, h0, h1, _⟩
  exact (occurrenceCount_eq_zero_iff (by omega) ν pattern21).mp h i (j + 1)
    ((hasOccurrence_pattern21_iff ν i (j + 1)).mpr ⟨by omega, by omega, hi0, hi1, h0, h1⟩)

/-- Any matching avoiding `pattern21` avoids `pattern213`. -/
theorem occurrenceCount_pattern213_eq_zero_of_avoid_pattern21 {m : ℕ}
    {ν : TauCeti.PerfectMatching (Fin (2 * m))} (h : occurrenceCount ν pattern21 = 0) :
    occurrenceCount ν pattern213 = 0 := by
  rw [occurrenceCount_eq_zero_iff (by omega) ν pattern213]; intro i j hij
  rcases (hasOccurrence_def ν pattern213 i j).mp hij with ⟨_, _, hmatch⟩
  exact (occurrenceCount_eq_zero_iff (by omega) ν pattern21).mp h i j
    ((hasOccurrence_pattern21_iff ν i j).mpr ⟨by omega, by omega, by omega, by omega,
      by simpa using hmatch 0, by simpa using hmatch 1⟩)

/-- Every RNA shape avoids `pattern132`. -/
theorem rnaShape_avoids_pattern132 {n : ℕ} (μ : TauCeti.PerfectMatching (Fin (2 * n))) :
    occurrenceCount (rnaShape μ) pattern132 = 0 :=
  occurrenceCount_pattern132_eq_zero_of_avoid_pattern21 (rnaShape_avoids_pattern21 μ)

/-- Every RNA shape avoids `pattern321`. -/
theorem rnaShape_avoids_pattern321 {n : ℕ} (μ : TauCeti.PerfectMatching (Fin (2 * n))) :
    occurrenceCount (rnaShape μ) pattern321 = 0 :=
  occurrenceCount_pattern321_eq_zero_of_avoid_pattern21 (rnaShape_avoids_pattern21 μ)

/-- Every RNA shape avoids `pattern213`. -/
theorem rnaShape_avoids_pattern213 {n : ℕ} (μ : TauCeti.PerfectMatching (Fin (2 * n))) :
    occurrenceCount (rnaShape μ) pattern213 = 0 :=
  occurrenceCount_pattern213_eq_zero_of_avoid_pattern21 (rnaShape_avoids_pattern21 μ)

private theorem occurrenceCount_ofPerm_three_avoid21 (π : Equiv.Perm (Fin 3))
    (hnone : ∀ i : Fin 2, (π⁻¹ ⟨i.1, by omega⟩).1 ≠ (π⁻¹ ⟨i.1 + 1, by omega⟩).1 + 1) :
    occurrenceCount (ofPerm π) pattern21 = 0 ∧ 0 < occurrenceCount (ofPerm π) π := by
  refine ⟨avoid21_of_not_start fun i hi ↦ ?_, occurrenceCount_def _ _ ▸ Finset.card_pos.mpr
    ⟨(⟨0, by omega⟩, ⟨3, by omega⟩),
      (mem_occurrenceFinset _ _ _).mpr (hasOccurrence_ofPerm_self π)⟩⟩
  rcases (isPattern21Start_def _ i).mp hi with ⟨hi1, _, heq⟩
  have hi3 : i.1 + 1 < 3 := by_contra fun _ ↦ by
    have hv := ofPerm_val_right π ⟨i.1 + 1 - 3, by omega⟩
    rw [(Fin.ext (by dsimp; omega) :
      (⟨3 + (i.1 + 1 - 3), by omega⟩ : Fin 6) = ⟨i.1 + 1, hi1⟩)] at hv
    have := (π ⟨i.1 + 1 - 3, by omega⟩).2; omega
  have h0 : ((ofPerm π).val i).1 = 3 + (π⁻¹ ⟨i.1, by omega⟩).1 :=
    ofPerm_val_left π ⟨i.1, by omega⟩
  have h1 : ((ofPerm π).val ⟨i.1 + 1, hi1⟩).1 = 3 + (π⁻¹ ⟨i.1 + 1, hi3⟩).1 :=
    ofPerm_val_left π ⟨i.1 + 1, hi3⟩
  exact hnone ⟨i.1, by omega⟩ (by dsimp at *; omega)

/-- Survival witness for `pattern123`: `ofPerm pattern123` avoids `pattern21` and contains
`pattern123` (hence equals its own RNA shape). -/
theorem occurrenceCount_ofPerm_pattern123_avoid_21 :
    occurrenceCount (ofPerm pattern123) pattern21 = 0 ∧
      0 < occurrenceCount (ofPerm pattern123) pattern123 :=
  occurrenceCount_ofPerm_three_avoid21 pattern123 (fun i ↦ by fin_cases i <;> simp)

/-- Survival witness for `pattern231`: `ofPerm pattern231` avoids `pattern21` and contains
`pattern231` (hence equals its own RNA shape). -/
theorem occurrenceCount_ofPerm_pattern231_avoid_21 :
    occurrenceCount (ofPerm pattern231) pattern21 = 0 ∧
      0 < occurrenceCount (ofPerm pattern231) pattern231 :=
  occurrenceCount_ofPerm_three_avoid21 pattern231 (fun i ↦ by fin_cases i <;> simp)

/-- Survival witness for `pattern312`: `ofPerm pattern312` avoids `pattern21` and contains
`pattern312` (hence equals its own RNA shape). -/
theorem occurrenceCount_ofPerm_pattern312_avoid_21 :
    occurrenceCount (ofPerm pattern312) pattern21 = 0 ∧
      0 < occurrenceCount (ofPerm pattern312) pattern312 :=
  occurrenceCount_ofPerm_three_avoid21 pattern312 (fun i ↦ by fin_cases i <;> simp)

private theorem rnaShape_ofPerm_three (π : Equiv.Perm (Fin 3))
    (h : occurrenceCount (ofPerm π) pattern21 = 0) :
    rnaShapeSize (ofPerm π) = 3 ∧
      TauCeti.PerfectMatching.congr
        (finCongr (by rw [rnaShapeSize_eq_of_avoids_pattern21 h]))
        (rnaShape (ofPerm π)) = ofPerm π :=
  ⟨rnaShapeSize_eq_of_avoids_pattern21 h, rnaShape_eq_self_of_avoids_pattern21 h⟩

/-- `rnaShape (ofPerm pattern123)` has size `3` and equals `ofPerm pattern123`. -/
theorem rnaShape_ofPerm_pattern123 :
    rnaShapeSize (ofPerm pattern123) = 3 ∧ TauCeti.PerfectMatching.congr
      (finCongr (by rw [rnaShapeSize_eq_of_avoids_pattern21
        occurrenceCount_ofPerm_pattern123_avoid_21.1]))
      (rnaShape (ofPerm pattern123)) = ofPerm pattern123 :=
  rnaShape_ofPerm_three pattern123 occurrenceCount_ofPerm_pattern123_avoid_21.1

/-- `rnaShape (ofPerm pattern231)` has size `3` and equals `ofPerm pattern231`. -/
theorem rnaShape_ofPerm_pattern231 :
    rnaShapeSize (ofPerm pattern231) = 3 ∧ TauCeti.PerfectMatching.congr
      (finCongr (by rw [rnaShapeSize_eq_of_avoids_pattern21
        occurrenceCount_ofPerm_pattern231_avoid_21.1]))
      (rnaShape (ofPerm pattern231)) = ofPerm pattern231 :=
  rnaShape_ofPerm_three pattern231 occurrenceCount_ofPerm_pattern231_avoid_21.1

/-- `rnaShape (ofPerm pattern312)` has size `3` and equals `ofPerm pattern312`. -/
theorem rnaShape_ofPerm_pattern312 :
    rnaShapeSize (ofPerm pattern312) = 3 ∧ TauCeti.PerfectMatching.congr
      (finCongr (by rw [rnaShapeSize_eq_of_avoids_pattern21
        occurrenceCount_ofPerm_pattern312_avoid_21.1]))
      (rnaShape (ofPerm pattern312)) = ofPerm pattern312 :=
  rnaShape_ofPerm_three pattern312 occurrenceCount_ofPerm_pattern312_avoid_21.1

private def isKeptCoordFn (f : ℕ → ℕ) (x : ℕ) : Bool :=
  decide (¬ (min x (f x) + 2 < max x (f x) ∧ f (min x (f x) + 1) = max x (f x) - 1))

private def shapeKeptVerts (n : ℕ) (f : ℕ → ℕ) : List ℕ :=
  (List.range (2 * n)).filter (isKeptCoordFn f)

private def listIdxOf (x : ℕ) : List ℕ → ℕ
  | [] => 0 | a :: t => if a = x then 0 else listIdxOf x t + 1

private theorem listIdxOf_getElem :
    ∀ {l : List ℕ}, l.Nodup → ∀ k (hk : k < l.length), listIdxOf l[k] l = k
  | [], _, _, hk => by simp at hk
  | _ :: _, _, 0, _ => by simp [listIdxOf]
  | a :: t, hnd, k + 1, hk => by
    have hcons := List.nodup_cons.mp hnd; have hk' : k < t.length := by simp at hk; omega
    simp only [List.getElem_cons_succ, listIdxOf,
      show a ≠ t[k]'hk' from fun h ↦ hcons.1 (h ▸ List.getElem_mem hk'), ↓reduceIte,
      listIdxOf_getElem hcons.2 k hk']

private theorem getD_eq_getElem_of_lt :
    ∀ (l : List ℕ) (d k : ℕ) (hk : k < l.length), l.getD k d = l[k]
  | [], _, _, hk => by simp at hk
  | _ :: _, _, 0, _ => rfl
  | _ :: t, d, k + 1, hk => getD_eq_getElem_of_lt t d k (by simp at hk; omega)

private def shapePartnerFn (f : ℕ → ℕ) (verts : List ℕ) (idx : ℕ) : ℕ :=
  listIdxOf (f (verts.getD idx 0)) verts

private theorem isShapeKeptVertex_iff_isKeptCoordFn {n : ℕ}
    {μ : TauCeti.PerfectMatching (Fin (2 * n))} {f : ℕ → ℕ}
    (hf : ∀ x : Fin (2 * n), (μ.val x).1 = f x.1) (x : Fin (2 * n)) :
    isShapeKeptVertex μ x ↔ isKeptCoordFn f x.1 = true := by
  have ha1_lt : (min x (μ.val x)).1 + 1 < 2 * n := by
    rcases lt_or_gt_of_ne (μ.apply_ne x).symm with h | h
    · rw [min_eq_left h.le]; have := Fin.lt_def.mp h; omega
    · rw [min_eq_right h.le]; have := Fin.lt_def.mp h; omega
  have ⟨hmin, hmax⟩ :
      (min x (μ.val x)).1 = min x.1 (f x.1) ∧ (max x (μ.val x)).1 = max x.1 (f x.1) := by
    rw [← hf x]; rcases le_total x (μ.val x) with h | h <;>
      have h' := Fin.le_def.mp h <;> simp [h, h']
  rw [isShapeKeptVertex_def]
  simp only [isKeptCoordFn, decide_eq_true_eq, not_iff_not, ← hmin, ← hmax]
  exact ⟨fun ⟨h1, ha1, h2⟩ ↦ ⟨h1, by rwa [← hf ⟨_, ha1⟩]⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, ha1_lt, by rwa [hf ⟨_, ha1_lt⟩]⟩⟩

private theorem rnaShape_eval_table {n m : ℕ}
    {μ : TauCeti.PerfectMatching (Fin (2 * n))} {f : ℕ → ℕ}
    (hf : ∀ x : Fin (2 * n), (μ.val x).1 = f x.1)
    {verts table : List ℕ} (hverts : verts = shapeKeptVerts n f) (hlen : verts.length = 2 * m)
    (htable : ∀ j : Fin (2 * m), table.getD j.1 0 = shapePartnerFn f verts j.1) :
    ∃ _ : rnaShapeSize μ = m,
      ∀ idx : Fin (2 * rnaShapeSize μ), ((rnaShape μ).val idx).1 = table.getD idx.1 0 := by
  have hpw : verts.Pairwise (· < ·) := hverts ▸ List.pairwise_lt_range.filter _
  have hmem_iff (x : Fin (2 * n)) : x.1 ∈ verts ↔ x ∈ shapeKeptSet μ := by
    rw [hverts, shapeKeptVerts, List.mem_filter, List.mem_range, mem_shapeKeptSet,
      isShapeKeptVertex_iff_isKeptCoordFn hf]; exact and_iff_right x.2
  let toFun : Fin (2 * m) → ↥(shapeKeptSet μ) := fun i ↦
    have hi : i.1 < verts.length := hlen.symm ▸ i.2
    ⟨⟨verts[i.1]'hi, by
        have hm : verts[i.1]'hi ∈ shapeKeptVerts n f := by
          rw [← hverts]; exact List.getElem_mem hi
        rw [shapeKeptVerts, List.mem_filter, List.mem_range] at hm; exact hm.1⟩,
      (hmem_iff _).mp (List.getElem_mem hi)⟩
  have hstrict : StrictMono toFun := fun a b hab ↦ List.pairwise_iff_getElem.mp hpw
    a.1 b.1 (hlen.symm ▸ a.2) (hlen.symm ▸ b.2) (Fin.lt_def.mp hab)
  have hsurj : Function.Surjective toFun := fun ⟨x, hx⟩ ↦ by
    rcases List.mem_iff_getElem.mp ((hmem_iff x).mpr hx) with ⟨k, hk, hvk⟩
    exact ⟨⟨k, hlen ▸ hk⟩, Subtype.ext (Fin.ext hvk)⟩
  let e' : Fin (2 * m) ≃o ↥(shapeKeptSet μ) :=
    ⟨Equiv.ofBijective toFun ⟨hstrict.injective, hsurj⟩, @fun _ _ ↦ hstrict.le_iff_le⟩
  have hsz : rnaShapeSize μ = m := by
    have h1 := Fintype.card_congr (shapeKeptOrderIso μ).toEquiv
    have h2 := Fintype.card_congr e'.toEquiv; rw [Fintype.card_fin] at h1 h2; omega
  let e'' : Fin (2 * rnaShapeSize μ) ≃o ↥(shapeKeptSet μ) :=
    ⟨(finCongr (congrArg (2 * ·) hsz)).trans e'.toEquiv,
      @fun _ _ ↦ by change e' _ ≤ e' _ ↔ _; rw [e'.le_iff_le]; rfl⟩
  have hlen' : 2 * rnaShapeSize μ = verts.length := (congrArg (2 * ·) hsz).trans hlen.symm
  have hcoord (idx : Fin (2 * rnaShapeSize μ)) :
      ((shapeKeptOrderIso μ idx).1).1 = verts[idx.1]'(hlen' ▸ idx.2) := by
    rw [orderIso_fin_unique (shapeKeptOrderIso μ) e'']; rfl
  refine ⟨hsz, fun idx ↦ ?_⟩
  have h1 := congrArg Fin.val (shapeKeptOrderIso_rnaShape_val μ idx)
  rw [hcoord ((rnaShape μ).val idx), hf (shapeKeptOrderIso μ idx).1, hcoord idx] at h1
  rw [htable ⟨idx.1, by omega⟩, shapePartnerFn,
    getD_eq_getElem_of_lt verts 0 idx.1 (hlen' ▸ idx.2), ← h1]
  exact (listIdxOf_getElem (hpw.imp ne_of_lt) (((rnaShape μ).val idx).1)
    (hlen' ▸ ((rnaShape μ).val idx).2)).symm

private theorem rnaShape_congr_eq_fn {n m : ℕ}
    {μ : TauCeti.PerfectMatching (Fin (2 * n))} {ν : TauCeti.PerfectMatching (Fin (2 * m))}
    {table : List ℕ} (hsz : rnaShapeSize μ = m)
    (hv : ∀ idx : Fin (2 * rnaShapeSize μ), ((rnaShape μ).val idx).1 = table.getD idx.1 0)
    (hrhs : ∀ x : Fin (2 * m), (ν.val x).1 = table.getD x.1 0) :
    TauCeti.PerfectMatching.congr (finCongr (congrArg (2 * ·) hsz)) (rnaShape μ) = ν :=
  Subtype.ext (Equiv.ext fun x ↦ Fin.ext <| by
    rw [TauCeti.PerfectMatching.congr_val_apply]
    change ((rnaShape μ).val ((finCongr (congrArg (2 * ·) hsz)).symm x)).1 = (ν.val x).1
    rw [hv _, hrhs x]; rfl)

private theorem shape_pos_of_table {n m p : ℕ} {μ : TauCeti.PerfectMatching (Fin (2 * n))}
    {table : List ℕ} (hp : 0 < p) (hsz : rnaShapeSize μ = m)
    (hv : ∀ idx : Fin (2 * rnaShapeSize μ), ((rnaShape μ).val idx).1 = table.getD idx.1 0)
    {π : Equiv.Perm (Fin p)} {invVals : Fin p → ℕ} (hinv : ∀ s : Fin p, (π⁻¹ s).1 = invVals s)
    (i j : ℕ) (hij : i + p ≤ j) (hjm : j + p ≤ 2 * m)
    (hmatch : ∀ s : Fin p, table.getD (i + s.1) 0 = j + invVals s) :
    0 < occurrenceCount (rnaShape μ) π :=
  pos_occurrenceCount_of_fn hp (f := fun k ↦ table.getD k 0) hv hinv i j hij (by omega) hmatch

private theorem shape_avoid_of_table {n m p : ℕ} {μ : TauCeti.PerfectMatching (Fin (2 * n))}
    {table : List ℕ} (hp : 0 < p) (hsz : rnaShapeSize μ = m)
    (hv : ∀ idx : Fin (2 * rnaShapeSize μ), ((rnaShape μ).val idx).1 = table.getD idx.1 0)
    {π : Equiv.Perm (Fin p)} {invVals : Fin p → ℕ} (hinv : ∀ s : Fin p, (π⁻¹ s).1 = invVals s)
    (hnone : ∀ j : Fin (2 * m),
      hasPatternCheckAt (fun k ↦ table.getD k 0) m p invVals hp j.1 = false) :
    occurrenceCount (rnaShape μ) π = 0 :=
  occurrenceCount_eq_zero_of_fn hp (f := fun k ↦ table.getD k 0) hv hinv fun idx ↦ by
    simpa [hsz] using hnone ⟨idx.1, by have := idx.2; omega⟩

/-- Extended dot-bracket example `..(((.((..(((....))).(((.....))))))))..` whose RNA shape is
`(()())`. -/
def shapeExampleStr : String := "..(((.((..(((....))).(((.....)))))))).."

/-- The dot-collapsed size-11 perfect matching for `shapeExampleStr`. -/
def shapeExampleMatching : TauCeti.PerfectMatching (Fin (2 * 11)) :=
  parsedCollapsedMatching shapeExampleStr 11 (by decide) (by decide)

private def shapeExamplePairs : List (ℕ × ℕ) :=
  (dotBracketPairList (collapseDots ((parseDotBracket shapeExampleStr).getD []))).get (by decide)

private def shapeExampleTable : List ℕ := [5, 2, 1, 4, 3, 0]

private theorem shapeExampleMatching_val (x : Fin 22) :
    (shapeExampleMatching.val x).1 = pairListPartner shapeExamplePairs x.1 :=
  parsedCollapsedMatching_val_apply shapeExampleStr 11 (by decide) (by decide)
    (Option.some_get (by decide : (dotBracketPairList _).isSome = true)).symm x

private theorem shapeExample_rnaShape_bridge :
    ∃ _ : rnaShapeSize shapeExampleMatching = 3,
      ∀ idx : Fin (2 * rnaShapeSize shapeExampleMatching),
        ((rnaShape shapeExampleMatching).val idx).1 = shapeExampleTable.getD idx.1 0 :=
  rnaShape_eval_table shapeExampleMatching_val rfl (by decide) (by decide)

/-- `shapeExampleMatching` reduces to an RNA shape of size `3`. -/
theorem shapeExample_rnaShapeSize : rnaShapeSize shapeExampleMatching = 3 :=
  shapeExample_rnaShape_bridge.1

/-- The RNA shape of `..(((.((..(((....))).(((.....))))))))..` is `(()())`. -/
theorem shapeExample_rnaShape :
    TauCeti.PerfectMatching.congr (finCongr (by rw [shapeExample_rnaShapeSize]))
      (rnaShape shapeExampleMatching) =
      parsedCollapsedMatching "(()())" 3 (by decide) (by decide) :=
  rnaShape_congr_eq_fn shapeExample_rnaShapeSize shapeExample_rnaShape_bridge.2 fun x ↦ by
    rw [parsedCollapsedMatching_val_apply "(()())" 3 (by decide) (by decide)
      (Option.some_get (by decide : (dotBracketPairList _).isSome = true)).symm x]
    fin_cases x <;> decide

private def inv12 : Fin 2 → ℕ | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1
private def inv21 : Fin 2 → ℕ | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 0
private def inv123 : Fin 3 → ℕ | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 2
private def inv132 : Fin 3 → ℕ | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 1
private def inv213 : Fin 3 → ℕ | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 2
private def inv231 : Fin 3 → ℕ | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 1
private def inv312 : Fin 3 → ℕ | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 0
private def inv321 : Fin 3 → ℕ | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 0

private theorem inv12_eq (s : Fin 2) : (pattern12⁻¹ s).1 = inv12 s := by
  fin_cases s <;> simp [inv12]
private theorem inv21_eq (s : Fin 2) : (pattern21⁻¹ s).1 = inv21 s := by
  fin_cases s <;> simp [inv21]
private theorem inv123_eq (s : Fin 3) : (pattern123⁻¹ s).1 = inv123 s := by
  fin_cases s <;> simp [inv123]
private theorem inv132_eq (s : Fin 3) : (pattern132⁻¹ s).1 = inv132 s := by
  fin_cases s <;> simp [inv132]
private theorem inv213_eq (s : Fin 3) : (pattern213⁻¹ s).1 = inv213 s := by
  fin_cases s <;> simp [inv213]
private theorem inv231_eq (s : Fin 3) : (pattern231⁻¹ s).1 = inv231 s := by
  fin_cases s <;> simp [inv231]
private theorem inv312_eq (s : Fin 3) : (pattern312⁻¹ s).1 = inv312 s := by
  fin_cases s <;> simp [inv312]
private theorem inv321_eq (s : Fin 3) : (pattern321⁻¹ s).1 = inv321 s := by
  fin_cases s <;> simp [inv321]

private def pdb4M4OShapeTable : List ℕ := [5, 3, 4, 1, 2, 0]

private theorem pdb4M4O_rnaShape_bridge :
    ∃ _ : rnaShapeSize pdb4M4OMatching = 3, ∀ idx : Fin (2 * rnaShapeSize pdb4M4OMatching),
      ((rnaShape pdb4M4OMatching).val idx).1 = pdb4M4OShapeTable.getD idx.1 0 :=
  rnaShape_eval_table pdb4M4OMatching_val rfl (by decide) (by decide)

private theorem ofPerm_pattern231_val (x : Fin 6) :
    ((ofPerm pattern231).val x).1 = pdb4M4OShapeTable.getD x.1 0 := by
  fin_cases x
  · exact (ofPerm_val_left pattern231 0).trans (by simp; rfl)
  · exact (ofPerm_val_left pattern231 1).trans (by simp; rfl)
  · exact (ofPerm_val_left pattern231 2).trans (by simp; rfl)
  · exact (ofPerm_val_right pattern231 0).trans (by simp; rfl)
  · exact (ofPerm_val_right pattern231 1).trans (by simp; rfl)
  · exact (ofPerm_val_right pattern231 2).trans (by simp; rfl)

/-- The RNA shape of PDB `4M4O` has size `3`. -/
theorem pdb4M4O_rnaShapeSize : rnaShapeSize pdb4M4OMatching = 3 := pdb4M4O_rnaShape_bridge.1

/-- The RNA shape of PDB `4M4O` equals `ofPerm pattern231`. -/
theorem pdb4M4O_rnaShape_eq :
    TauCeti.PerfectMatching.congr (finCongr (by rw [pdb4M4O_rnaShapeSize]))
      (rnaShape pdb4M4OMatching) = ofPerm pattern231 :=
  rnaShape_congr_eq_fn pdb4M4O_rnaShapeSize pdb4M4O_rnaShape_bridge.2 ofPerm_pattern231_val

/-- Pattern profile for the RNA shape of PDB `4M4O`: positive for `12` and `231`, and zero for
`21`, `132`, `321`, `213`, `312`, `123`. -/
theorem pdb4M4O_rnaShape_profile :
    0 < occurrenceCount (rnaShape pdb4M4OMatching) pattern12 ∧
    0 < occurrenceCount (rnaShape pdb4M4OMatching) pattern231 ∧
    occurrenceCount (rnaShape pdb4M4OMatching) pattern21 = 0 ∧
    occurrenceCount (rnaShape pdb4M4OMatching) pattern132 = 0 ∧
    occurrenceCount (rnaShape pdb4M4OMatching) pattern321 = 0 ∧
    occurrenceCount (rnaShape pdb4M4OMatching) pattern213 = 0 ∧
    occurrenceCount (rnaShape pdb4M4OMatching) pattern312 = 0 ∧
    occurrenceCount (rnaShape pdb4M4OMatching) pattern123 = 0 :=
  have hv := pdb4M4O_rnaShape_bridge.2; have hsz := pdb4M4O_rnaShapeSize
  ⟨shape_pos_of_table (by decide) hsz hv inv12_eq 1 3 (by omega) (by omega) (by decide),
    shape_pos_of_table (by decide) hsz hv inv231_eq 0 3 (by omega) (by omega) (by decide),
    rnaShape_avoids_pattern21 _, rnaShape_avoids_pattern132 _, rnaShape_avoids_pattern321 _,
    rnaShape_avoids_pattern213 _, shape_avoid_of_table (by decide) hsz hv inv312_eq (by decide),
    shape_avoid_of_table (by decide) hsz hv inv123_eq (by decide)⟩

private def pdb5U3GShapeTable : List ℕ := [1, 0, 3, 2, 8, 9, 7, 6, 4, 5]

private theorem pdb5U3GDSSR_rnaShape_bridge :
    ∃ _ : rnaShapeSize pdb5U3GDSSRMatching = 5,
      ∀ idx : Fin (2 * rnaShapeSize pdb5U3GDSSRMatching),
        ((rnaShape pdb5U3GDSSRMatching).val idx).1 = pdb5U3GShapeTable.getD idx.1 0 :=
  rnaShape_eval_table pdb5U3GDSSRMatching_val rfl (by decide) (by decide)

private theorem pdb5U3GFR3D_rnaShape_bridge :
    ∃ _ : rnaShapeSize pdb5U3GFR3DMatching = 5,
      ∀ idx : Fin (2 * rnaShapeSize pdb5U3GFR3DMatching),
        ((rnaShape pdb5U3GFR3DMatching).val idx).1 = pdb5U3GShapeTable.getD idx.1 0 :=
  rnaShape_eval_table pdb5U3GFR3DMatching_val rfl (by decide) (by decide)

/-- Both `x3DNA-DSSR` and `FR3D-python` representations of PDB `5U3G` have RNA shape size `5`. -/
theorem pdb5U3G_rnaShapeSize :
    rnaShapeSize pdb5U3GDSSRMatching = 5 ∧ rnaShapeSize pdb5U3GFR3DMatching = 5 :=
  ⟨pdb5U3GDSSR_rnaShape_bridge.1, pdb5U3GFR3D_rnaShape_bridge.1⟩

/-- The RNA shapes of PDB `5U3G` under `x3DNA-DSSR` and `FR3D-python` are identical. -/
theorem pdb5U3G_rnaShape_eq :
    TauCeti.PerfectMatching.congr
        (finCongr (by rw [pdb5U3G_rnaShapeSize.1, pdb5U3G_rnaShapeSize.2]))
        (rnaShape pdb5U3GDSSRMatching) = rnaShape pdb5U3GFR3DMatching :=
  rnaShape_congr_eq_fn (pdb5U3G_rnaShapeSize.1.trans pdb5U3G_rnaShapeSize.2.symm)
    pdb5U3GDSSR_rnaShape_bridge.2 pdb5U3GFR3D_rnaShape_bridge.2

private theorem pdb5U3G_shape_profile_one {n : ℕ}
    {μ : TauCeti.PerfectMatching (Fin (2 * n))} (hsz : rnaShapeSize μ = 5)
    (hv : ∀ idx : Fin (2 * rnaShapeSize μ),
      ((rnaShape μ).val idx).1 = pdb5U3GShapeTable.getD idx.1 0) :
    0 < occurrenceCount (rnaShape μ) pattern12 ∧ 0 < occurrenceCount (rnaShape μ) pattern312 ∧
    occurrenceCount (rnaShape μ) pattern21 = 0 ∧ occurrenceCount (rnaShape μ) pattern132 = 0 ∧
    occurrenceCount (rnaShape μ) pattern321 = 0 ∧ occurrenceCount (rnaShape μ) pattern213 = 0 ∧
    occurrenceCount (rnaShape μ) pattern231 = 0 ∧ occurrenceCount (rnaShape μ) pattern123 = 0 :=
  ⟨shape_pos_of_table (by decide) hsz hv inv12_eq 4 8 (by omega) (by omega) (by decide),
    shape_pos_of_table (by decide) hsz hv inv312_eq 4 7 (by omega) (by omega) (by decide),
    rnaShape_avoids_pattern21 _, rnaShape_avoids_pattern132 _, rnaShape_avoids_pattern321 _,
    rnaShape_avoids_pattern213 _, shape_avoid_of_table (by decide) hsz hv inv231_eq (by decide),
    shape_avoid_of_table (by decide) hsz hv inv123_eq (by decide)⟩

/-- Pattern profile for the RNA shapes of PDB `5U3G` (`DSSR` and `FR3D`): positive for `12` and
`312`, and zero for `21`, `132`, `321`, `213`, `231`, `123`. -/
theorem pdb5U3G_rnaShape_profile :
    0 < occurrenceCount (rnaShape pdb5U3GDSSRMatching) pattern12 ∧
    0 < occurrenceCount (rnaShape pdb5U3GDSSRMatching) pattern312 ∧
    occurrenceCount (rnaShape pdb5U3GDSSRMatching) pattern21 = 0 ∧
    occurrenceCount (rnaShape pdb5U3GDSSRMatching) pattern132 = 0 ∧
    occurrenceCount (rnaShape pdb5U3GDSSRMatching) pattern321 = 0 ∧
    occurrenceCount (rnaShape pdb5U3GDSSRMatching) pattern213 = 0 ∧
    occurrenceCount (rnaShape pdb5U3GDSSRMatching) pattern231 = 0 ∧
    occurrenceCount (rnaShape pdb5U3GDSSRMatching) pattern123 = 0 ∧
    0 < occurrenceCount (rnaShape pdb5U3GFR3DMatching) pattern12 ∧
    0 < occurrenceCount (rnaShape pdb5U3GFR3DMatching) pattern312 ∧
    occurrenceCount (rnaShape pdb5U3GFR3DMatching) pattern21 = 0 ∧
    occurrenceCount (rnaShape pdb5U3GFR3DMatching) pattern132 = 0 ∧
    occurrenceCount (rnaShape pdb5U3GFR3DMatching) pattern321 = 0 ∧
    occurrenceCount (rnaShape pdb5U3GFR3DMatching) pattern213 = 0 ∧
    occurrenceCount (rnaShape pdb5U3GFR3DMatching) pattern231 = 0 ∧
    occurrenceCount (rnaShape pdb5U3GFR3DMatching) pattern123 = 0 :=
  let hD := pdb5U3G_shape_profile_one pdb5U3G_rnaShapeSize.1 pdb5U3GDSSR_rnaShape_bridge.2
  let hF := pdb5U3G_shape_profile_one pdb5U3G_rnaShapeSize.2 pdb5U3GFR3D_rnaShape_bridge.2
  ⟨hD.1, hD.2.1, hD.2.2.1, hD.2.2.2.1, hD.2.2.2.2.1, hD.2.2.2.2.2.1,
    hD.2.2.2.2.2.2.1, hD.2.2.2.2.2.2.2, hF⟩

private def pdb7K16ShapeTable : List ℕ := [7, 8, 3, 2, 6, 9, 4, 0, 1, 5]

private theorem pdb7K16DSSR_rnaShape_bridge :
    ∃ _ : rnaShapeSize pdb7K16DSSRMatching = 5,
      ∀ idx : Fin (2 * rnaShapeSize pdb7K16DSSRMatching),
        ((rnaShape pdb7K16DSSRMatching).val idx).1 = pdb7K16ShapeTable.getD idx.1 0 :=
  rnaShape_eval_table pdb7K16DSSRMatching_val rfl (by decide) (by decide)

private theorem pdb7K16FR3D_rnaShape_bridge :
    ∃ _ : rnaShapeSize pdb7K16FR3DMatching = 5,
      ∀ idx : Fin (2 * rnaShapeSize pdb7K16FR3DMatching),
        ((rnaShape pdb7K16FR3DMatching).val idx).1 = pdb7K16ShapeTable.getD idx.1 0 :=
  rnaShape_eval_table pdb7K16FR3DMatching_val rfl (by decide) (by decide)

/-- Both `x3DNA-DSSR` and `FR3D-python` representations of PDB `7K16` have RNA shape size `5`. -/
theorem pdb7K16_rnaShapeSize :
    rnaShapeSize pdb7K16DSSRMatching = 5 ∧ rnaShapeSize pdb7K16FR3DMatching = 5 :=
  ⟨pdb7K16DSSR_rnaShape_bridge.1, pdb7K16FR3D_rnaShape_bridge.1⟩

/-- The RNA shapes of PDB `7K16` under `x3DNA-DSSR` and `FR3D-python` are identical. -/
theorem pdb7K16_rnaShape_eq :
    TauCeti.PerfectMatching.congr
        (finCongr (by rw [pdb7K16_rnaShapeSize.1, pdb7K16_rnaShapeSize.2]))
        (rnaShape pdb7K16DSSRMatching) = rnaShape pdb7K16FR3DMatching :=
  rnaShape_congr_eq_fn (pdb7K16_rnaShapeSize.1.trans pdb7K16_rnaShapeSize.2.symm)
    pdb7K16DSSR_rnaShape_bridge.2 pdb7K16FR3D_rnaShape_bridge.2

private theorem pdb7K16_shape_profile_one {n : ℕ}
    {μ : TauCeti.PerfectMatching (Fin (2 * n))} (hsz : rnaShapeSize μ = 5)
    (hv : ∀ idx : Fin (2 * rnaShapeSize μ),
      ((rnaShape μ).val idx).1 = pdb7K16ShapeTable.getD idx.1 0) :
    0 < occurrenceCount (rnaShape μ) pattern12 ∧ occurrenceCount (rnaShape μ) pattern21 = 0 ∧
    occurrenceCount (rnaShape μ) pattern123 = 0 ∧ occurrenceCount (rnaShape μ) pattern321 = 0 ∧
    occurrenceCount (rnaShape μ) pattern132 = 0 ∧ occurrenceCount (rnaShape μ) pattern213 = 0 ∧
    occurrenceCount (rnaShape μ) pattern231 = 0 ∧ occurrenceCount (rnaShape μ) pattern312 = 0 :=
  ⟨shape_pos_of_table (by decide) hsz hv inv12_eq 0 7 (by omega) (by omega) (by decide),
    rnaShape_avoids_pattern21 _, shape_avoid_of_table (by decide) hsz hv inv123_eq (by decide),
    rnaShape_avoids_pattern321 _, rnaShape_avoids_pattern132 _, rnaShape_avoids_pattern213 _,
    shape_avoid_of_table (by decide) hsz hv inv231_eq (by decide),
    shape_avoid_of_table (by decide) hsz hv inv312_eq (by decide)⟩

/-- Pattern profile for the RNA shapes of PDB `7K16` (`DSSR` and `FR3D`): both gain `pattern12`
and avoid all of `21`, `123`, `321`, `132`, `213`, `231`, `312` (whereas neither original
matching contains `pattern12`). -/
theorem pdb7K16_rnaShape_profile :
    occurrenceCount pdb7K16DSSRMatching pattern12 = 0 ∧
    occurrenceCount pdb7K16FR3DMatching pattern12 = 0 ∧
    0 < occurrenceCount (rnaShape pdb7K16DSSRMatching) pattern12 ∧
    occurrenceCount (rnaShape pdb7K16DSSRMatching) pattern21 = 0 ∧
    occurrenceCount (rnaShape pdb7K16DSSRMatching) pattern123 = 0 ∧
    occurrenceCount (rnaShape pdb7K16DSSRMatching) pattern321 = 0 ∧
    occurrenceCount (rnaShape pdb7K16DSSRMatching) pattern132 = 0 ∧
    occurrenceCount (rnaShape pdb7K16DSSRMatching) pattern213 = 0 ∧
    occurrenceCount (rnaShape pdb7K16DSSRMatching) pattern231 = 0 ∧
    occurrenceCount (rnaShape pdb7K16DSSRMatching) pattern312 = 0 ∧
    0 < occurrenceCount (rnaShape pdb7K16FR3DMatching) pattern12 ∧
    occurrenceCount (rnaShape pdb7K16FR3DMatching) pattern21 = 0 ∧
    occurrenceCount (rnaShape pdb7K16FR3DMatching) pattern123 = 0 ∧
    occurrenceCount (rnaShape pdb7K16FR3DMatching) pattern321 = 0 ∧
    occurrenceCount (rnaShape pdb7K16FR3DMatching) pattern132 = 0 ∧
    occurrenceCount (rnaShape pdb7K16FR3DMatching) pattern213 = 0 ∧
    occurrenceCount (rnaShape pdb7K16FR3DMatching) pattern231 = 0 ∧
    occurrenceCount (rnaShape pdb7K16FR3DMatching) pattern312 = 0 :=
  let h0D := occurrenceCount_eq_zero_of_fn (n := 17) (by decide)
    pdb7K16DSSRMatching_val inv12_eq (by decide)
  let h0F := occurrenceCount_eq_zero_of_fn (n := 16) (by decide)
    pdb7K16FR3DMatching_val inv12_eq (by decide)
  let hD := pdb7K16_shape_profile_one pdb7K16_rnaShapeSize.1 pdb7K16DSSR_rnaShape_bridge.2
  let hF := pdb7K16_shape_profile_one pdb7K16_rnaShapeSize.2 pdb7K16FR3D_rnaShape_bridge.2
  ⟨h0D, h0F, hD.1, hD.2.1, hD.2.2.1, hD.2.2.2.1, hD.2.2.2.2.1, hD.2.2.2.2.2.1,
    hD.2.2.2.2.2.2.1, hD.2.2.2.2.2.2.2, hF⟩

end PatternSurvivalAndExamples

end Papers.arxiv_2404_18802
