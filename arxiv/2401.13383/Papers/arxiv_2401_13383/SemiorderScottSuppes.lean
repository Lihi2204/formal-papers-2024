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

public import Mathlib.Topology.Order.Basic
public import Papers.arxiv_2401_13383.Defs

import Mathlib.Data.Set.Finite.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.Hom.Basic
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Partial Scott–Suppes Theory for Semiorders

Formalizes Section 4.1 (`main.tex` L1413–1543) of Bosi, Estevan, and Zuanon, *Partial
representations of orderings* (`arXiv:2401.13383`), covering partial and continuous partial
(Richter–Peleg) Scott–Suppes representations, non-regular semiorders, and infinite cardinality
requirements under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2401_13383.isPartialRPSSRep_lift_of_isScottSuppesRep`,
  `Papers.arxiv_2401_13383.isPartialSSRep_lift_of_isScottSuppesRep`: lifting classical
  Scott–Suppes representations to partial (Richter–Peleg) Scott–Suppes representations.
- `Papers.arxiv_2401_13383.SeqZeroSpace`, `Papers.arxiv_2401_13383.eseqRel`,
  `Papers.arxiv_2401_13383.exists_semiorder_partialRichterPeleg_not_scottSuppes`,
  `Papers.arxiv_2401_13383.isPartialSSRep_eseqRel`,
  `Papers.arxiv_2401_13383.not_isPartialRPSSRep_eseqUV`,
  `Papers.arxiv_2401_13383.isPartialRPSSRep_eseqRel`,
  `Papers.arxiv_2401_13383.exists_partialSS_and_partialRPSS_not_scottSuppes`: non-regular
  semiorder on $\{1/n\}_{n \ge 1} \cup \{0\}$ separating classical Scott–Suppes, finite partial
  SS, and partial RPSS representability.
- `Papers.arxiv_2401_13383.infinite_of_isPartialRPSSRep_not_isRegularSemiorder`: any partial
  RPSS-representation of a non-regular semiorder has infinite cardinality.
- `Papers.arxiv_2401_13383.isContinuousPartialRPSSRep_lift_of_isScottSuppesRep`,
  `Papers.arxiv_2401_13383.isContinuousPartialSSRep_lift_of_isScottSuppesRep`,
  `Papers.arxiv_2401_13383.EscSpace`, `Papers.arxiv_2401_13383.escRel`,
  `Papers.arxiv_2401_13383.not_exists_continuous_isScottSuppesRep_escRel`,
  `Papers.arxiv_2401_13383.isPartialRPSSRep_escRel`,
  `Papers.arxiv_2401_13383.isContinuousPartialRPSSRep_escRel`,
  `Papers.arxiv_2401_13383.isContinuousPartialSSRep_escRel`,
  `Papers.arxiv_2401_13383.exists_continuous_partialSS_and_partialRPSS_not_scottSuppes`:
  3-function continuous partial RPSS- and SS-representations on $\mathbb{R} \setminus (0, 1/2]$
  where continuous Scott–Suppes fails.

## Source correspondence

- `main.tex` L1413–1415: `exists_semiorder_partialRichterPeleg_not_scottSuppes`.
- `main.tex` L1454–1481: `isPartialRPSSRep_lift_of_isScottSuppesRep`,
  `isPartialSSRep_lift_of_isScottSuppesRep`, `SeqZeroSpace`, `eseqRel`, `isPartialSSRep_eseqRel`,
  `not_isPartialRPSSRep_eseqUV`, `isPartialRPSSRep_eseqRel`,
  `exists_partialSS_and_partialRPSS_not_scottSuppes`.
- `main.tex` L1486–1543: `infinite_of_isPartialRPSSRep_not_isRegularSemiorder`,
  `isContinuousPartialRPSSRep_lift_of_isScottSuppesRep`,
  `isContinuousPartialSSRep_lift_of_isScottSuppesRep`, `EscSpace`, `escRel`,
  `not_exists_continuous_isScottSuppesRep_escRel`, `isPartialRPSSRep_escRel`,
  `isContinuousPartialRPSSRep_escRel`, `isContinuousPartialSSRep_escRel`,
  `exists_continuous_partialSS_and_partialRPSS_not_scottSuppes`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_13383

open Order Set

private lemma isPartialRPSSRep_of_pair_cover {X : Type*} {R : X → X → Prop} {U : Set (X →. ℝ)}
    (hcov : ∀ x y : X, ∃ u ∈ U, x ∈ u.Dom ∧ y ∈ u.Dom)
    (hle : ∀ v ∈ U, ∀ (x y : X) (hx : x ∈ v.Dom) (hy : y ∈ v.Dom),
      v.asSubtype ⟨x, hx⟩ ≤ v.asSubtype ⟨y, hy⟩ + 1 ↔ R x y)
    (hlt : ∀ v ∈ U, ∀ (x y : X) (hx : x ∈ v.Dom) (hy : y ∈ v.Dom),
      v.asSubtype ⟨x, hx⟩ + 1 < v.asSubtype ⟨y, hy⟩ ↔ StrictPart R x y) :
    IsPartialRPSSRep R U := by
  rw [isPartialRPSSRep_iff]
  refine ⟨fun x y ↦ ⟨fun hxy ↦ ?_, fun ⟨⟨u, huU, hx, hy, hu⟩, _⟩ ↦ (hle u huU x y hx hy).mp hu⟩,
    fun x y ↦ ⟨fun hxy ↦ ?_, fun ⟨⟨u, huU, hx, hy, hu⟩, _⟩ ↦ (hlt u huU x y hx hy).mp hu⟩⟩
  · rcases hcov x y with ⟨u, huU, hx, hy⟩
    exact ⟨⟨u, huU, hx, hy, (hle u huU x y hx hy).mpr hxy⟩,
      fun v hvU hxv hyv ↦ (hle v hvU x y hxv hyv).mpr hxy⟩
  · rcases hcov x y with ⟨u, huU, hx, hy⟩
    exact ⟨⟨u, huU, hx, hy, (hlt u huU x y hx hy).mpr hxy⟩,
      fun v hvU hxv hyv ↦ (hlt v hvU x y hxv hyv).mpr hxy⟩

/-- Every Scott–Suppes representation lifts to a singleton partial RPSS-representation. -/
theorem isPartialRPSSRep_lift_of_isScottSuppesRep {X : Type*} {R : X → X → Prop} {u : X → ℝ}
    (hu : IsScottSuppesRep R u) : IsPartialRPSSRep R {PFun.lift u} :=
  isPartialRPSSRep_of_pair_cover (fun _ _ ↦ ⟨PFun.lift u, rfl, trivial, trivial⟩)
    (by rintro _ rfl x y _ _; exact (isScottSuppesRep_iff.mp hu x y).symm)
    (by rintro _ rfl x y _ _; exact hu.strictPart_iff.symm)
/-- Every Scott–Suppes representation lifts to a singleton partial SS-representation. -/
theorem isPartialSSRep_lift_of_isScottSuppesRep {X : Type*} {R : X → X → Prop} {u : X → ℝ}
    (hu : IsScottSuppesRep R u) : IsPartialSSRep R {PFun.lift u} :=
  (isPartialRPSSRep_lift_of_isScottSuppesRep hu).isPartialSSRep

/-- The subset `{1/n}_{n ∈ ℕ⁺} ∪ {0} ⊆ ℝ`. -/
abbrev SeqZeroSpace : Type := {x : ℝ // x = 0 ∨ ∃ n : ℕ, 0 < n ∧ x = 1 / (n : ℝ)}
/-- The point `0` in `SeqZeroSpace`. -/
def eseqZero : SeqZeroSpace := ⟨0, Or.inl rfl⟩
lemma eseqZero_def : eseqZero = ⟨0, Or.inl rfl⟩ := by rfl
@[simp, grind =] lemma val_eseqZero : eseqZero.1 = 0 := by rfl
/-- The point `1 / n` (`0 < n`) in `SeqZeroSpace`. -/
noncomputable def eseqInv (n : ℕ) (hn : 0 < n) : SeqZeroSpace := ⟨1 / (n : ℝ), Or.inr ⟨n, hn, rfl⟩⟩
lemma eseqInv_def (n : ℕ) (hn : 0 < n) :
    eseqInv n hn = ⟨1 / (n : ℝ), Or.inr ⟨n, hn, rfl⟩⟩ := by rfl
@[simp, grind =] lemma val_eseqInv (n : ℕ) (hn : 0 < n) : (eseqInv n hn).1 = 1 / (n : ℝ) := by rfl
private lemma seqZeroSpace_nonneg (x : SeqZeroSpace) : 0 ≤ x.1 := by
  rcases x.2 with hx | ⟨n, _, hx⟩ <;> [simp [hx]; (rw [hx]; positivity)]

/-- The reverse-real total order `1 ≺ 1/2 ≺ ⋯ ≺ 1/n ≺ 1/(n+1) ≺ ⋯ ≺ 0` on `SeqZeroSpace`. -/
def eseqRel (x y : SeqZeroSpace) : Prop := y.1 ≤ x.1
lemma eseqRel_def (x y : SeqZeroSpace) : eseqRel x y = (y.1 ≤ x.1) := by rfl
@[simp, grind =] lemma eseqRel_iff {x y : SeqZeroSpace} : eseqRel x y ↔ y.1 ≤ x.1 := Iff.rfl
/-- Explicit case decomposition of `eseqRel` on `{1/n} ∪ {0}`. -/
lemma eseqRel_cases_iff {x y : SeqZeroSpace} :
    eseqRel x y ↔ y.1 = 0 ∨ (x.1 ≠ 0 ∧ y.1 ≠ 0 ∧ y.1 ≤ x.1) := by
  rw [eseqRel_iff]; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_cases hy : y.1 = 0
    · exact Or.inl hy
    · exact Or.inr ⟨by linarith [lt_of_le_of_ne (seqZeroSpace_nonneg y) (Ne.symm hy)], hy, h⟩
  · rcases h with hy | ⟨_, _, hle⟩ <;> [simp [hy, seqZeroSpace_nonneg x]; exact hle]
@[grind =] lemma strictPart_eseqRel_iff {x y : SeqZeroSpace} :
    StrictPart eseqRel x y ↔ y.1 < x.1 := by
  rw [Order.strictPart_iff, eseqRel_iff, eseqRel_iff, not_le]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h.le, h⟩⟩
/-- Chain ordering `1/n ≺ 1/m ↔ n < m` and `1/n ≺ 0` on `SeqZeroSpace`. -/
theorem strictPart_eseqRel_chain {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    (StrictPart eseqRel (eseqInv n hn) (eseqInv m hm) ↔ n < m) ∧
      StrictPart eseqRel (eseqInv n hn) eseqZero :=
  ⟨by rw [strictPart_eseqRel_iff, val_eseqInv, val_eseqInv,
        one_div_lt_one_div (Nat.cast_pos.mpr hm) (Nat.cast_pos.mpr hn)]; exact Nat.cast_lt,
    by rw [strictPart_eseqRel_iff, val_eseqInv, val_eseqZero]; positivity⟩

/-- `eseqRel` is a total linear order on `SeqZeroSpace`. -/
theorem isLinearOrder_eseqRel : IsLinearOrder SeqZeroSpace eseqRel :=
  { refl := fun _ ↦ le_rfl, trans := fun _ _ _ h₁ h₂ ↦ le_trans h₂ h₁,
    antisymm := fun _ _ h₁ h₂ ↦ Subtype.ext (le_antisymm h₂ h₁),
    total := fun x y ↦ le_total y.1 x.1 }
/-- `eseqRel` is a preference relation (total preorder) on `SeqZeroSpace`. -/
theorem isPreferenceRel_eseqRel : IsPreferenceRel eseqRel :=
  isPreferenceRel_iff.mpr ⟨fun x y ↦ le_total y.1 x.1, fun _ _ _ hxy hyz ↦ le_trans hyz hxy⟩
/-- `eseqRel` is a semiorder on `SeqZeroSpace`. -/
theorem isSemiorder_eseqRel : IsSemiorder eseqRel := isPreferenceRel_eseqRel.isSemiorder
/-- `eseqRel` fails to be a regular semiorder because `1/(n+1) ≺ 1/(n+2) ≺ ⋯ ≺ 0`. -/
theorem not_isRegularSemiorder_eseqRel : ¬ IsRegularSemiorder eseqRel := by
  rw [isRegularSemiorder_iff, isSeqRegularStrict_iff]; rintro ⟨_, _, hnoAsc⟩
  exact hnoAsc ⟨eseqZero, fun n ↦ eseqInv (n + 1) (Nat.succ_pos n),
    fun n ↦ ((strictPart_eseqRel_chain (Nat.succ_pos n) (Nat.succ_pos (n + 1))).1).mpr
      (Nat.lt_succ_self (n + 1)),
    fun n ↦ (strictPart_eseqRel_chain (Nat.succ_pos n) (Nat.succ_pos n)).2⟩
/-- `eseqRel` admits no classical Scott–Suppes representation. -/
theorem not_exists_isScottSuppesRep_eseqRel :
    ¬ ∃ u : SeqZeroSpace → ℝ, IsScottSuppesRep eseqRel u :=
  fun h ↦ not_isRegularSemiorder_eseqRel (scottSuppes_implies_isRegularSemiorder h)

/-- Existence of a semiorder admitting a partial Richter–Peleg multi-utility representation but no
Scott–Suppes representation. -/
theorem exists_semiorder_partialRichterPeleg_not_scottSuppes :
    IsSemiorder eseqRel ∧ (∃ U : Set (SeqZeroSpace →. ℝ), IsPartialRichterPelegRep eseqRel U) ∧
      ¬ ∃ u : SeqZeroSpace → ℝ, IsScottSuppesRep eseqRel u := by
  let f : SeqZeroSpace → ℝ := fun z ↦ -z.1
  refine ⟨isSemiorder_eseqRel, ⟨{PFun.lift f}, ?_⟩, not_exists_isScottSuppesRep_eseqRel⟩
  rw [← image_singleton, isPartialRichterPelegRep_lift_iff (singleton_nonempty f),
    isRichterPelegMultiUtility_iff]
  refine ⟨IsMultiUtility.of_forall_iff fun x y ↦ ?_, fun u hu ↦ ?_⟩
  · simp only [mem_singleton_iff, forall_eq, eseqRel_iff, f, neg_le_neg_iff]
  · rw [mem_singleton_iff.mp hu, isRichterPelegUtility_iff]
    exact ⟨isIsotonic_iff.mpr fun x y hxy ↦ neg_le_neg (eseqRel_iff.mp hxy),
      fun x y ⟨hxy, hnyx⟩ ↦ neg_lt_neg (lt_of_le_not_ge (eseqRel_iff.mp hxy)
        fun h ↦ hnyx (eseqRel_iff.mpr h))⟩

/-- First partial function `u` on `SeqZeroSpace`: maps `1/n` to `2n`, undefined at `0`. -/
noncomputable def eseqU : SeqZeroSpace →. ℝ := mkPFun {x : SeqZeroSpace | x.1 ≠ 0} fun x ↦ 2 / x.1.1
lemma eseqU_def : eseqU = mkPFun {x : SeqZeroSpace | x.1 ≠ 0} fun x ↦ 2 / x.1.1 := by rfl
@[simp, grind =] lemma dom_eseqU : eseqU.Dom = {x : SeqZeroSpace | x.1 ≠ 0} := by rfl
@[simp, grind =] lemma asSubtype_eseqU (x : eseqU.Dom) : eseqU.asSubtype x = 2 / x.1.1 := by rfl
/-- Second partial function `v` on `SeqZeroSpace`: maps `1/n` to `0` and `0` to `2`. -/
noncomputable def eseqV : SeqZeroSpace →. ℝ :=
  PFun.lift fun x : SeqZeroSpace ↦ if x.1 = 0 then (2 : ℝ) else 0
theorem eseqV_def :
    eseqV = PFun.lift fun x : SeqZeroSpace ↦ if x.1 = 0 then (2 : ℝ) else 0 := by rfl
@[simp, grind =] lemma dom_eseqV : eseqV.Dom = univ := by rw [eseqV_def]; rfl
lemma mem_dom_eseqV (x : SeqZeroSpace) : x ∈ eseqV.Dom := by rw [dom_eseqV]; trivial
@[simp, grind =] theorem asSubtype_eseqV (x : eseqV.Dom) :
    eseqV.asSubtype x = if x.1.1 = 0 then (2 : ℝ) else 0 := by rfl

/-- Domain and value specification of `eseqU` and `eseqV` on `{1/n}_{n ≥ 1} ∪ {0}`. -/
theorem eseqUV_spec (n : ℕ) (hn : 0 < n) :
    eseqZero ∉ eseqU.Dom ∧
      (∃ h : eseqInv n hn ∈ eseqU.Dom, eseqU.asSubtype ⟨eseqInv n hn, h⟩ = 2 * (n : ℝ)) ∧
      eseqV.asSubtype ⟨eseqInv n hn, mem_dom_eseqV _⟩ = 0 ∧
      eseqV.asSubtype ⟨eseqZero, mem_dom_eseqV _⟩ = 2 := by
  have hne : (1 / (n : ℝ)) ≠ 0 := one_div_ne_zero (Nat.cast_ne_zero.mpr hn.ne')
  refine ⟨by simp, ⟨hne, by rw [asSubtype_eseqU, val_eseqInv]; field_simp⟩,
    by rw [asSubtype_eseqV]; exact ite_eq_right_iff.mpr fun h ↦ False.elim (hne h), by simp⟩

private lemma eseq_pos_nat (x : SeqZeroSpace) (hx : x.1 ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ x.1 = 1 / (n : ℝ) ∧ 2 / x.1 = 2 * (n : ℝ) := by
  rcases x.2 with h0 | ⟨n, hn, hinv⟩
  · exact False.elim (hx h0)
  · have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    exact ⟨n, hn, hinv, by rw [hinv]; field_simp⟩
private lemma two_mul_nat_le_iff {nx ny : ℕ} (hnx : 0 < nx) (hny : 0 < ny) :
    2 * (nx : ℝ) ≤ 2 * (ny : ℝ) + 1 ↔ 1 / (ny : ℝ) ≤ 1 / (nx : ℝ) := by
  rw [one_div_le_one_div (Nat.cast_pos.mpr hny) (Nat.cast_pos.mpr hnx)]
  refine ⟨fun hle ↦ ?_, fun _ ↦ by linarith⟩
  by_contra hnot
  have : (ny : ℝ) + 1 ≤ (nx : ℝ) := by exact_mod_cast Nat.cast_lt.mp (not_le.mp hnot)
  linarith
private lemma two_mul_nat_lt_iff {nx ny : ℕ} (hnx : 0 < nx) (hny : 0 < ny) :
    2 * (nx : ℝ) + 1 < 2 * (ny : ℝ) ↔ 1 / (ny : ℝ) < 1 / (nx : ℝ) := by
  rw [one_div_lt_one_div (Nat.cast_pos.mpr hny) (Nat.cast_pos.mpr hnx)]
  refine ⟨fun _ ↦ by linarith, fun hlt ↦ ?_⟩
  have : (nx : ℝ) + 1 ≤ (ny : ℝ) := by exact_mod_cast Nat.cast_lt.mp hlt
  linarith
private lemma eseqU_le_iff {x y : SeqZeroSpace} (hx : x ∈ eseqU.Dom) (hy : y ∈ eseqU.Dom) :
    eseqU.asSubtype ⟨x, hx⟩ ≤ eseqU.asSubtype ⟨y, hy⟩ + 1 ↔ eseqRel x y := by
  rcases eseq_pos_nat x hx with ⟨nx, hnx, hxeq, hx2⟩
  rcases eseq_pos_nat y hy with ⟨ny, hny, hyeq, hy2⟩
  rw [asSubtype_eseqU, asSubtype_eseqU, hx2, hy2, eseqRel_iff, hxeq, hyeq]
  exact two_mul_nat_le_iff hnx hny
private lemma eseqU_lt_iff {x y : SeqZeroSpace} (hx : x ∈ eseqU.Dom) (hy : y ∈ eseqU.Dom) :
    eseqU.asSubtype ⟨x, hx⟩ + 1 < eseqU.asSubtype ⟨y, hy⟩ ↔ StrictPart eseqRel x y := by
  rcases eseq_pos_nat x hx with ⟨nx, hnx, hxeq, hx2⟩
  rcases eseq_pos_nat y hy with ⟨ny, hny, hyeq, hy2⟩
  rw [asSubtype_eseqU, asSubtype_eseqU, hx2, hy2, strictPart_eseqRel_iff, hxeq, hyeq]
  exact two_mul_nat_lt_iff hnx hny

/-- `{eseqU, eseqV}` is a partial Scott–Suppes representation of `eseqRel`. -/
theorem isPartialSSRep_eseqRel : IsPartialSSRep eseqRel {eseqU, eseqV} := by
  rw [isPartialSSRep_iff]
  have hall_le (x y : SeqZeroSpace) (hxy : eseqRel x y)
      (w : SeqZeroSpace →. ℝ) (hw : w ∈ ({eseqU, eseqV} : Set (SeqZeroSpace →. ℝ)))
      (hx : x ∈ w.Dom) (hy : y ∈ w.Dom) : w.asSubtype ⟨x, hx⟩ ≤ w.asSubtype ⟨y, hy⟩ + 1 := by
    rcases hw with rfl | rfl
    · exact (eseqU_le_iff hx hy).mpr hxy
    · rw [asSubtype_eseqV, asSubtype_eseqV]
      by_cases hx0 : x.1 = 0 <;> by_cases hy0 : y.1 = 0 <;>
        simp only [hx0, hy0, ↓reduceIte] <;> norm_num
      linarith [lt_of_le_of_ne (seqZeroSpace_nonneg y) (Ne.symm hy0), eseqRel_iff.mp hxy]
  refine ⟨fun x y ↦ ⟨fun hxy ↦ ⟨⟨eseqV, Or.inr rfl, mem_dom_eseqV x, mem_dom_eseqV y,
    hall_le x y hxy eseqV (Or.inr rfl) _ _⟩, hall_le x y hxy⟩, fun ⟨_, hall⟩ ↦ ?_⟩,
    fun x y ↦ ⟨fun hxy ↦ ⟨?_, hall_le x y hxy.1⟩, fun ⟨⟨w, hw, hx, hy, hlt⟩, _⟩ ↦ ?_⟩⟩
  · by_contra hnot; rw [eseqRel_iff, not_le] at hnot
    by_cases hx0 : x.1 = 0
    · have hv := hall eseqV (Or.inr rfl) (mem_dom_eseqV x) (mem_dom_eseqV y)
      rw [asSubtype_eseqV, asSubtype_eseqV] at hv; split_ifs at hv <;> linarith
    · by_cases hy0 : y.1 = 0
      · linarith [seqZeroSpace_nonneg x]
      · exact hnot.not_ge (eseqRel_iff.mp ((eseqU_le_iff hx0 hy0).mp (hall eseqU (Or.inl rfl) _ _)))
  · by_cases hy0 : y.1 = 0
    · have hx0 : x.1 ≠ 0 := by linarith [strictPart_eseqRel_iff.mp hxy]
      refine ⟨eseqV, Or.inr rfl, mem_dom_eseqV x, mem_dom_eseqV y, ?_⟩
      rw [asSubtype_eseqV, asSubtype_eseqV]; simp [hx0, hy0]
    · have hx0 : x.1 ≠ 0 := by linarith [strictPart_eseqRel_iff.mp hxy, seqZeroSpace_nonneg y]
      exact ⟨eseqU, Or.inl rfl, hx0, hy0, (eseqU_lt_iff _ _).mpr hxy⟩
  · rcases hw with rfl | rfl
    · exact (eseqU_lt_iff hx hy).mp hlt
    · rw [strictPart_eseqRel_iff]; rw [asSubtype_eseqV, asSubtype_eseqV] at hlt
      by_cases hx0 : x.1 = 0 <;> by_cases hy0 : y.1 = 0 <;>
        simp only [hx0, hy0, ↓reduceIte] at hlt <;>
        first | linarith | (rw [hy0]; exact lt_of_le_of_ne (seqZeroSpace_nonneg x) (Ne.symm hx0))

/-- `{eseqU, eseqV}` is not a partial RPSS-representation because `1 ≺ 1/2` while `eseqV` takes
value `0` on both `1` and `1/2`. -/
theorem not_isPartialRPSSRep_eseqUV : ¬ IsPartialRPSSRep eseqRel {eseqU, eseqV} := fun hRP ↦ by
  have h12 := ((strictPart_eseqRel_chain Nat.one_pos (by omega : 0 < 2)).1).mpr (by omega)
  have hlt := (((isPartialRPSSRep_iff.mp hRP).2 _ _).mp h12).2 eseqV (Or.inr rfl)
    (mem_dom_eseqV _) (mem_dom_eseqV _)
  rw [asSubtype_eseqV, asSubtype_eseqV] at hlt; norm_num [val_eseqInv] at hlt

/-- Truncated partial utility `w_N` on `SeqZeroSpace`: defined on `{1/k | 1 ≤ k ≤ N + 1} ∪ {0}`
with `w_N(1/k) = 2k` and `w_N(0) = 2(N + 1) + 2`. -/
noncomputable def eseqW (N : ℕ) : SeqZeroSpace →. ℝ :=
  mkPFun {x : SeqZeroSpace | x.1 = 0 ∨ 1 / ((N : ℝ) + 1) ≤ x.1}
    fun x ↦ if x.1.1 = 0 then 2 * ((N : ℝ) + 1) + 2 else 2 / x.1.1
theorem eseqW_def (N : ℕ) :
    eseqW N = mkPFun {x : SeqZeroSpace | x.1 = 0 ∨ 1 / ((N : ℝ) + 1) ≤ x.1}
      fun x ↦ if x.1.1 = 0 then 2 * ((N : ℝ) + 1) + 2 else 2 / x.1.1 := by rfl
@[simp, grind =] lemma dom_eseqW (N : ℕ) :
    (eseqW N).Dom = {x : SeqZeroSpace | x.1 = 0 ∨ 1 / ((N : ℝ) + 1) ≤ x.1} := by rfl
@[simp, grind =] theorem asSubtype_eseqW (N : ℕ) (x : (eseqW N).Dom) :
    (eseqW N).asSubtype x = if x.1.1 = 0 then 2 * ((N : ℝ) + 1) + 2 else 2 / x.1.1 := by rfl
private lemma eseqW_cases {N : ℕ} {z : SeqZeroSpace} (hz : z ∈ (eseqW N).Dom) :
    (z.1 = 0 ∧ (eseqW N).asSubtype ⟨z, hz⟩ = 2 * ((N : ℝ) + 1) + 2) ∨
      ∃ n : ℕ, 0 < n ∧ (n : ℝ) ≤ (N : ℝ) + 1 ∧ z.1 = 1 / (n : ℝ) ∧
        (eseqW N).asSubtype ⟨z, hz⟩ = 2 * (n : ℝ) := by
  by_cases hz0 : z.1 = 0
  · exact Or.inl ⟨hz0, by rw [asSubtype_eseqW]; simp [hz0]⟩
  · rcases eseq_pos_nat z hz0 with ⟨n, hn, hzeq, hz2⟩
    have hzN : 1 / ((N : ℝ) + 1) ≤ 1 / (n : ℝ) := hzeq ▸ hz.resolve_left hz0
    exact Or.inr ⟨n, hn, (one_div_le_one_div (by positivity) (Nat.cast_pos.mpr hn)).mp hzN,
      hzeq, by rw [asSubtype_eseqW, ite_eq_right_iff.mpr fun h ↦ False.elim (hz0 h), hz2]⟩

/-- The countable family `Set.range eseqW` is a partial RPSS-representation of `eseqRel`. -/
theorem isPartialRPSSRep_eseqRel : IsPartialRPSSRep eseqRel (range eseqW) := by
  have hmem (x : SeqZeroSpace) : ∃ M : ℕ, ∀ N ≥ M, x ∈ (eseqW N).Dom := by
    rcases x.2 with h0 | ⟨n, hn, hinv⟩
    · exact ⟨0, fun N _ ↦ Or.inl h0⟩
    · exact ⟨n, fun N hN ↦ Or.inr (hinv ▸ one_div_le_one_div_of_le
        (Nat.cast_pos.mpr hn) (by linarith [show (n : ℝ) ≤ N from Nat.cast_le.mpr hN]))⟩
  refine isPartialRPSSRep_of_pair_cover ?_ ?_ ?_
  · intro x y; rcases hmem x with ⟨Mx, hMx⟩; rcases hmem y with ⟨My, hMy⟩
    exact ⟨eseqW (max Mx My), ⟨max Mx My, rfl⟩, hMx _ (le_max_left _ _), hMy _ (le_max_right _ _)⟩
  · rintro _ ⟨N, rfl⟩ x y hx hy
    rcases eseqW_cases hx with ⟨hx0, hwx⟩ | ⟨nx, hnx, hnxN, hxeq, hwx⟩ <;>
      rcases eseqW_cases hy with ⟨hy0, hwy⟩ | ⟨ny, hny, hnyN, hyeq, hwy⟩ <;>
      rw [hwx, hwy, eseqRel_iff]
    · simp [hx0, hy0]
    · rw [hx0, hyeq]; have : (0 : ℝ) < 1 / (ny : ℝ) := by positivity
      exact ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩
    · rw [hxeq, hy0]; exact ⟨fun _ ↦ by positivity, fun _ ↦ by linarith⟩
    · rw [hxeq, hyeq]; exact two_mul_nat_le_iff hnx hny
  · rintro _ ⟨N, rfl⟩ x y hx hy
    rcases eseqW_cases hx with ⟨hx0, hwx⟩ | ⟨nx, hnx, hnxN, hxeq, hwx⟩ <;>
      rcases eseqW_cases hy with ⟨hy0, hwy⟩ | ⟨ny, hny, hnyN, hyeq, hwy⟩ <;>
      rw [hwx, hwy, strictPart_eseqRel_iff]
    · simp [hx0, hy0]
    · rw [hx0, hyeq]; have : (0 : ℝ) ≤ 1 / (ny : ℝ) := by positivity
      exact ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩
    · rw [hxeq, hy0]; exact ⟨fun _ ↦ by positivity, fun _ ↦ by linarith⟩
    · rw [hxeq, hyeq]; exact two_mul_nat_lt_iff hnx hny

/-- Converse failure for Scott–Suppes vs. partial (Richter–Peleg) Scott–Suppes representability:
`eseqRel` admits both a finite partial SS-representation and a partial RPSS-representation, yet no
classical Scott–Suppes representation. -/
theorem exists_partialSS_and_partialRPSS_not_scottSuppes :
    IsSemiorder eseqRel ∧
      (∃ U : Set (SeqZeroSpace →. ℝ), U.Finite ∧ IsPartialSSRep eseqRel U) ∧
      (∃ W : Set (SeqZeroSpace →. ℝ), IsPartialRPSSRep eseqRel W) ∧
      ¬ ∃ u : SeqZeroSpace → ℝ, IsScottSuppesRep eseqRel u :=
  ⟨isSemiorder_eseqRel,
    ⟨{eseqU, eseqV}, (finite_singleton eseqV).insert eseqU, isPartialSSRep_eseqRel⟩,
    ⟨range eseqW, isPartialRPSSRep_eseqRel⟩, not_exists_isScottSuppesRep_eseqRel⟩

private noncomputable def natSeqOfInfinite {M : Set ℕ} (hM : M.Infinite) : ℕ → ℕ
  | 0 => hM.nonempty.some
  | k + 1 => (hM.exists_gt (natSeqOfInfinite hM k)).choose
private lemma natSeqOfInfinite_mem {M : Set ℕ} (hM : M.Infinite) :
    ∀ k : ℕ, natSeqOfInfinite hM k ∈ M
  | 0 => hM.nonempty.some_mem
  | k + 1 => (hM.exists_gt (natSeqOfInfinite hM k)).choose_spec.1
private lemma strictMono_natSeqOfInfinite {M : Set ℕ} (hM : M.Infinite) :
    StrictMono (natSeqOfInfinite hM) :=
  strictMono_nat_of_lt_succ fun k ↦ (hM.exists_gt (natSeqOfInfinite hM k)).choose_spec.2
private lemma strictChain_lt {X : Type*} {P : X → X → Prop}
    (htr : ∀ ⦃a b c : X⦄, P a b → P b c → P a c) {s : ℕ → X}
    (hstep : ∀ n : ℕ, P (s n) (s (n + 1))) (i j : ℕ) (hij : i < j) : P (s i) (s j) := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hij with hlt | rfl <;>
      [exact htr (ih hlt) (hstep j); exact hstep i]

private lemma not_finite_of_unit_step_seq {X : Type*} {U : Set (X →. ℝ)} (hFin : U.Finite)
    {s : ℕ → X} {z : X} (hex : ∀ n : ℕ, ∃ u : U, s n ∈ u.1.Dom ∧ z ∈ u.1.Dom) (sgn : ℝ → ℝ)
    (hstep : ∀ (u : U) (i j : ℕ) (hi : s i ∈ u.1.Dom) (hj : s j ∈ u.1.Dom),
      i < j → sgn (u.1.asSubtype ⟨s i, hi⟩) + 1 < sgn (u.1.asSubtype ⟨s j, hj⟩))
    (hbdd : ∀ (u : U) (n : ℕ) (hn : s n ∈ u.1.Dom) (hz : z ∈ u.1.Dom),
      sgn (u.1.asSubtype ⟨s n, hn⟩) < sgn (u.1.asSubtype ⟨z, hz⟩)) : False := by
  classical
  have _ : Finite U := hFin.to_subtype
  let g : ℕ → U := fun n ↦ (hex n).choose
  rcases Finite.exists_infinite_fiber g with ⟨u₀, hu₀⟩
  have hM : (g ⁻¹' {u₀}).Infinite := Set.infinite_coe_iff.mp hu₀
  let m := natSeqOfInfinite hM
  have hm : ∀ k : ℕ, g (m k) = u₀ := natSeqOfInfinite_mem hM
  have hsDom : ∀ k : ℕ, s (m k) ∈ u₀.1.Dom := fun k ↦ hm k ▸ (hex (m k)).choose_spec.1
  have hzDom : z ∈ u₀.1.Dom := hm 0 ▸ (hex (m 0)).choose_spec.2
  have hind (k : ℕ) : sgn (u₀.1.asSubtype ⟨s (m 0), hsDom 0⟩) + (k : ℝ) ≤
      sgn (u₀.1.asSubtype ⟨s (m k), hsDom k⟩) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hk := hstep u₀ (m k) (m (k + 1)) (hsDom k) (hsDom (k + 1))
        (strictMono_natSeqOfInfinite hM (Nat.lt_succ_self k))
      push_cast; linarith
  rcases exists_nat_gt (sgn (u₀.1.asSubtype ⟨z, hzDom⟩) -
    sgn (u₀.1.asSubtype ⟨s (m 0), hsDom 0⟩)) with ⟨K, hK⟩
  linarith [hind K, hbdd u₀ (m K) (hsDom K) hzDom]

/-- Every partial RPSS-representation of a non-regular semiorder has infinite cardinality. -/
theorem infinite_of_isPartialRPSSRep_not_isRegularSemiorder {X : Type*} {R : X → X → Prop}
    {U : Set (X →. ℝ)} (hSemi : IsSemiorder R) (hNotReg : ¬ IsRegularSemiorder R)
    (hRPSS : IsPartialRPSSRep R U) : U.Infinite := by
  classical
  intro hFin
  have hNotSeq : ¬ IsSeqRegularStrict (StrictPart R) :=
    fun hSeq ↦ hNotReg (isRegularSemiorder_iff.mpr ⟨hSemi, hSeq⟩)
  rw [isSeqRegularStrict_iff, not_and_or, not_not, not_not] at hNotSeq
  have hRP2 := (isPartialRPSSRep_iff.mp hRPSS).2
  rcases hNotSeq with ⟨x, s, hdesc, hbound⟩ | ⟨y, s, hasc, hbound⟩
  · refine not_finite_of_unit_step_seq hFin (s := s) (z := x)
      (fun n ↦ by rcases (hRP2 x (s n)).mp (hbound n) with ⟨⟨u, hu, hx, hs, _⟩, _⟩;
                  exact ⟨⟨u, hu⟩, hs, hx⟩)
      Neg.neg (fun u i j hi hj hij ↦ ?_)
      (fun u n hn hx ↦ by linarith [((hRP2 x (s n)).mp (hbound n)).2 u.1 u.2 hx hn])
    have hstr := strictChain_lt (P := flip (StrictPart R))
      (fun _ _ _ h1 h2 ↦ hSemi.strictPart_trans h2 h1) hdesc i j hij
    linarith [((hRP2 _ _).mp hstr).2 u.1 u.2 hj hi]
  · refine not_finite_of_unit_step_seq hFin (s := s) (z := y)
      (fun n ↦ by rcases (hRP2 (s n) y).mp (hbound n) with ⟨⟨u, hu, hs, hy, _⟩, _⟩;
                  exact ⟨⟨u, hu⟩, hs, hy⟩)
      (fun r ↦ r) (fun u i j hi hj hij ↦ ?_)
      (fun u n hn hy ↦ by linarith [((hRP2 (s n) y).mp (hbound n)).2 u.1 u.2 hn hy])
    have hstr := strictChain_lt (P := StrictPart R)
      (fun _ _ _ h1 h2 ↦ hSemi.strictPart_trans h1 h2) hasc i j hij
    exact ((hRP2 _ _).mp hstr).2 u.1 u.2 hi hj

/-- Any continuous Scott–Suppes representation lifts to a continuous singleton partial
RPSS-representation. -/
theorem isContinuousPartialRPSSRep_lift_of_isScottSuppesRep {X : Type*} [TopologicalSpace X]
    {R : X → X → Prop} {u : X → ℝ} (hu : IsScottSuppesRep R u) (hcont : Continuous u) :
    IsContinuousPartialRPSSRep R {PFun.lift u} :=
  isContinuousPartialRPSSRep_iff.mpr ⟨isPartialRPSSRep_lift_of_isScottSuppesRep hu,
    by rintro _ rfl; exact isContinuousPFun_lift_iff.mpr hcont⟩
/-- Any continuous Scott–Suppes representation lifts to a continuous singleton partial
SS-representation. -/
theorem isContinuousPartialSSRep_lift_of_isScottSuppesRep {X : Type*} [TopologicalSpace X]
    {R : X → X → Prop} {u : X → ℝ} (hu : IsScottSuppesRep R u) (hcont : Continuous u) :
    IsContinuousPartialSSRep R {PFun.lift u} :=
  isContinuousPartialSSRep_iff.mpr ⟨isPartialSSRep_lift_of_isScottSuppesRep hu,
    by rintro _ rfl; exact isContinuousPFun_lift_iff.mpr hcont⟩

/-- The underlying set `ℝ \ (0, 1/2]` equipped with the induced Euclidean linear order. -/
abbrev EscSpace : Type := {x : ℝ // x ≤ 0 ∨ (1 / 2 : ℝ) < x}
/-- The unit-threshold semiorder `x ≤ y + 1` restricted to `EscSpace = ℝ \ (0, 1/2]`. -/
def escRel (x y : EscSpace) : Prop := x.1 ≤ y.1 + 1
lemma escRel_def (x y : EscSpace) : escRel x y = (x.1 ≤ y.1 + 1) := by rfl
@[simp, grind =] lemma escRel_iff {x y : EscSpace} : escRel x y ↔ x.1 ≤ y.1 + 1 := Iff.rfl
/-- `escRel` is a semiorder on `EscSpace`. -/
theorem isSemiorder_escRel : IsSemiorder escRel := by
  have heq : escRel = thresholdRel (Subtype.val : EscSpace → ℝ) 1 := by
    ext x y; simp [thresholdRel_iff]
  exact heq ▸ isSemiorder_thresholdRel Subtype.val zero_le_one
@[grind =] lemma strictPart_escRel_iff {x y : EscSpace} :
    StrictPart escRel x y ↔ x.1 + 1 < y.1 := by
  rw [isSemiorder_escRel.strictPart_iff_not, escRel_iff, not_le]

private abbrev τEsc : TopologicalSpace EscSpace := Preorder.topology EscSpace
private noncomputable def escCollapseInv (y : ℝ) : EscSpace :=
  if hy : y ≤ 0 then ⟨y, Or.inl hy⟩ else ⟨y + 1 / 2, Or.inr (by linarith)⟩
private lemma val_escCollapseInv (y : ℝ) :
    (escCollapseInv y).1 = if y ≤ 0 then y else y + 1 / 2 := by
  dsimp [escCollapseInv]; split_ifs <;> rfl
private noncomputable def escCollapseOrderIso : EscSpace ≃o ℝ where
  toFun x := if x.1 ≤ 0 then x.1 else x.1 - 1 / 2
  invFun := escCollapseInv
  left_inv x := by
    ext; change (escCollapseInv (if x.1 ≤ 0 then x.1 else x.1 - 1 / 2)).1 = x.1
    rw [val_escCollapseInv]; rcases x.2 with h | h <;> split_ifs <;> linarith
  right_inv y := by
    change (if (escCollapseInv y).1 ≤ 0 then (escCollapseInv y).1
      else (escCollapseInv y).1 - 1 / 2) = y
    rw [val_escCollapseInv]; split_ifs <;> linarith
  map_rel_iff' {x y} := by
    change (if x.1 ≤ 0 then x.1 else x.1 - 1 / 2) ≤
      (if y.1 ≤ 0 then y.1 else y.1 - 1 / 2) ↔ x ≤ y
    rw [← Subtype.coe_le_coe]; rcases x.2 with hx | hx <;> rcases y.2 with hy | hy <;>
      split_ifs <;> exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
private lemma escCollapse_of_le {z : EscSpace} (hz : z.1 ≤ 0) : escCollapseOrderIso z = z.1 :=
  ite_eq_left_iff.mpr fun h ↦ False.elim (h hz)
private lemma escCollapse_of_gt {z : EscSpace} (hz : ¬ z.1 ≤ 0) :
    escCollapseOrderIso z = z.1 - 1 / 2 :=
  ite_eq_right_iff.mpr fun h ↦ False.elim (hz h)
private lemma orderTopology_escSpace : @OrderTopology EscSpace τEsc _ :=
  @OrderTopology.mk EscSpace τEsc _ rfl
private lemma continuous_escCollapse : @Continuous EscSpace ℝ τEsc _ escCollapseOrderIso :=
  @OrderIso.continuous EscSpace ℝ _ _ τEsc _ orderTopology_escSpace _ escCollapseOrderIso
private lemma continuous_escCollapse_symm :
    @Continuous ℝ EscSpace _ τEsc escCollapseOrderIso.symm :=
  @OrderIso.continuous ℝ EscSpace _ _ _ τEsc _ orderTopology_escSpace escCollapseOrderIso.symm

/-- Endowed with the intrinsic order topology `Preorder.topology EscSpace`, the semiorder `escRel`
admits no continuous Scott–Suppes representation. -/
theorem not_exists_continuous_isScottSuppesRep_escRel :
    ¬ ∃ f : EscSpace → ℝ,
        @Continuous EscSpace ℝ (Preorder.topology EscSpace) _ f ∧ IsScottSuppesRep escRel f := by
  rintro ⟨f, hfCont, hfSS⟩
  let g : ℝ → ℝ := f ∘ escCollapseOrderIso.symm
  have hgCont : Continuous g :=
    @Continuous.comp ℝ EscSpace ℝ _ τEsc _ _ _ hfCont continuous_escCollapse_symm
  let p15 : EscSpace := ⟨3 / 2, Or.inr (by norm_num)⟩
  let zeroPt : EscSpace := ⟨0, Or.inl le_rfl⟩
  have hS : IsClosed {t : ℝ | f p15 ≤ g t + 1} :=
    isClosed_le continuous_const (hgCont.add continuous_const)
  have hIoi : Ioi (0 : ℝ) ⊆ {t : ℝ | f p15 ≤ g t + 1} := fun t (ht : 0 < t) ↦ by
    refine (isScottSuppesRep_iff.mp hfSS p15 _).mp (escRel_iff.mpr ?_)
    change (3 / 2 : ℝ) ≤ (escCollapseInv t).1 + 1; rw [val_escCollapseInv]; split_ifs <;> linarith
  have h0cl : (0 : ℝ) ∈ closure (Ioi (0 : ℝ)) := Metric.mem_closure_iff.mpr fun ε hε ↦
    ⟨ε / 2, mem_Ioi.mpr (by positivity),
      by rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos (by positivity)]; linarith⟩
  have hlim : f p15 ≤ g 0 + 1 := hS.closure_subset (closure_mono hIoi h0cl)
  have hg0 : g 0 = f zeroPt := congrArg f (Subtype.ext (by
    change (escCollapseInv 0).1 = 0; rw [val_escCollapseInv]; simp))
  have hrel0 : escRel p15 zeroPt := (isScottSuppesRep_iff.mp hfSS p15 zeroPt).mpr (hg0 ▸ hlim)
  rw [escRel_iff] at hrel0; norm_num [p15, zeroPt] at hrel0

/-- First partial function `u` on `EscSpace`: maps `x ≠ 0` to `x`, undefined at `0`. -/
def escU : EscSpace →. ℝ := mkPFun {x : EscSpace | x.1 ≠ 0} fun x ↦ x.1.1
lemma escU_def : escU = mkPFun {x : EscSpace | x.1 ≠ 0} fun x ↦ x.1.1 := by rfl
@[simp, grind =] lemma dom_escU : escU.Dom = {x : EscSpace | x.1 ≠ 0} := by rfl
@[simp, grind =] lemma asSubtype_escU (x : escU.Dom) : escU.asSubtype x = x.1.1 := by rfl
/-- Second partial function `v` on `EscSpace`: maps `x ∉ (1/2, 1]` to `x`, undefined on
`(1/2, 1]`. -/
def escV : EscSpace →. ℝ := mkPFun {x : EscSpace | ¬ ((1 / 2 : ℝ) < x.1 ∧ x.1 ≤ 1)} fun x ↦ x.1.1
lemma escV_def :
    escV = mkPFun {x : EscSpace | ¬ ((1 / 2 : ℝ) < x.1 ∧ x.1 ≤ 1)} fun x ↦ x.1.1 := by rfl
@[simp, grind =] lemma dom_escV :
    escV.Dom = {x : EscSpace | ¬ ((1 / 2 : ℝ) < x.1 ∧ x.1 ≤ 1)} := by rfl
@[simp, grind =] lemma asSubtype_escV (x : escV.Dom) : escV.asSubtype x = x.1.1 := by rfl
/-- Third partial function `w` on `EscSpace`: maps `0` to `1/2` and `x ∈ (1/2, 1]` to `x`,
undefined elsewhere. -/
noncomputable def escW : EscSpace →. ℝ :=
  mkPFun {x : EscSpace | x.1 = 0 ∨ ((1 / 2 : ℝ) < x.1 ∧ x.1 ≤ 1)}
    fun x ↦ if x.1.1 = 0 then 1 / 2 else x.1.1
theorem escW_def :
    escW = mkPFun {x : EscSpace | x.1 = 0 ∨ ((1 / 2 : ℝ) < x.1 ∧ x.1 ≤ 1)}
      fun x ↦ if x.1.1 = 0 then 1 / 2 else x.1.1 := by rfl
@[simp, grind =] lemma dom_escW :
    escW.Dom = {x : EscSpace | x.1 = 0 ∨ ((1 / 2 : ℝ) < x.1 ∧ x.1 ≤ 1)} := by rfl
@[simp, grind =] theorem asSubtype_escW (x : escW.Dom) :
    escW.asSubtype x = if x.1.1 = 0 then 1 / 2 else x.1.1 := by rfl

/-- `{escU, escV, escW}` is a partial RPSS-representation of `escRel`. -/
theorem isPartialRPSSRep_escRel : IsPartialRPSSRep escRel {escU, escV, escW} := by
  refine isPartialRPSSRep_of_pair_cover ?_ ?_ ?_
  · intro x y; by_cases hx0 : x.1 = 0
    · by_cases hyI : (1 / 2 : ℝ) < y.1 ∧ y.1 ≤ 1
      · exact ⟨escW, Or.inr (Or.inr rfl), Or.inl hx0, Or.inr hyI⟩
      · exact ⟨escV, Or.inr (Or.inl rfl), by change ¬ (_ ∧ _); rw [hx0]; norm_num, hyI⟩
    · by_cases hy0 : y.1 = 0
      · by_cases hxI : (1 / 2 : ℝ) < x.1 ∧ x.1 ≤ 1
        · exact ⟨escW, Or.inr (Or.inr rfl), Or.inr hxI, Or.inl hy0⟩
        · exact ⟨escV, Or.inr (Or.inl rfl), hxI, by change ¬ (_ ∧ _); rw [hy0]; norm_num⟩
      · exact ⟨escU, Or.inl rfl, hx0, hy0⟩
  · rintro g (rfl | rfl | rfl) x y hx hy
    · rw [asSubtype_escU, asSubtype_escU, escRel_iff]
    · rw [asSubtype_escV, asSubtype_escV, escRel_iff]
    · rw [asSubtype_escW, asSubtype_escW, escRel_iff]
      rcases hx with hx0 | ⟨hx1, hx2⟩ <;> rcases hy with hy0 | ⟨hy1, hy2⟩ <;>
        split_ifs <;> exact ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩
  · rintro g (rfl | rfl | rfl) x y hx hy
    · rw [asSubtype_escU, asSubtype_escU, strictPart_escRel_iff]
    · rw [asSubtype_escV, asSubtype_escV, strictPart_escRel_iff]
    · rw [asSubtype_escW, asSubtype_escW, strictPart_escRel_iff]
      rcases hx with hx0 | ⟨hx1, hx2⟩ <;> rcases hy with hy0 | ⟨hy1, hy2⟩ <;>
        split_ifs <;> exact ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩

private lemma continuous_val_of_threshold {D : Set EscSpace} (c : ℝ)
    (hsep : ∀ x : D, (x.1.1 ≤ 0 ∧ escCollapseOrderIso x.1 < c) ∨
      (¬ x.1.1 ≤ 0 ∧ c < escCollapseOrderIso x.1)) :
    @IsContinuousPFun EscSpace ℝ τEsc _ (mkPFun D fun x ↦ x.1.1) := by
  rw [@isContinuousPFun_mkPFun_iff EscSpace ℝ τEsc _]
  refine (@continuous_def D ℝ (τEsc.induced Subtype.val) _ _).mpr fun V hV ↦ ?_
  let f₁ : EscSpace → ℝ := fun z ↦ escCollapseOrderIso z
  let f₂ : EscSpace → ℝ := fun z ↦ escCollapseOrderIso z + 1 / 2
  have hpre : (fun x : D ↦ x.1.1) ⁻¹' V = Subtype.val ⁻¹'
      (((f₁ ⁻¹' Iio c) ∩ f₁ ⁻¹' V) ∪ ((f₁ ⁻¹' Ioi c) ∩ f₂ ⁻¹' V)) := by
    ext x; simp only [mem_preimage, mem_union, mem_inter_iff, mem_Iio, mem_Ioi, f₁, f₂]
    rcases hsep x with ⟨hle, hlt⟩ | ⟨hgt, hgt'⟩
    · rw [escCollapse_of_le hle] at hlt ⊢
      exact ⟨fun h ↦ Or.inl ⟨hlt, h⟩, fun h ↦ h.elim And.right fun ⟨h1, _⟩ ↦ by linarith⟩
    · rw [escCollapse_of_gt hgt] at hgt' ⊢
      refine ⟨fun h ↦ Or.inr ⟨hgt', ?_⟩,
        fun h ↦ h.elim (fun ⟨h1, _⟩ ↦ by linarith) fun ⟨_, h2⟩ ↦ ?_⟩ <;> [convert h using 1;
        convert h2 using 1] <;> ring
  rw [hpre]
  have hc₁ := (@continuous_def EscSpace ℝ τEsc _ _).mp continuous_escCollapse
  have hc₂ := (@continuous_def EscSpace ℝ τEsc _ f₂).mp
    (@Continuous.comp EscSpace ℝ ℝ τEsc _ _ _ _
      (continuous_id.add continuous_const) continuous_escCollapse)
  exact @isOpen_induced D EscSpace τEsc Subtype.val _
    (@IsOpen.union EscSpace _ _ τEsc
      (@IsOpen.inter EscSpace τEsc _ _ (hc₁ _ isOpen_Iio) (hc₁ V hV))
      (@IsOpen.inter EscSpace τEsc _ _ (hc₁ _ isOpen_Ioi) (hc₂ V hV)))

/-- Endowed with the intrinsic order topology `Preorder.topology EscSpace`, `{escU, escV, escW}`
is a continuous partial RPSS-representation of `escRel`. -/
theorem isContinuousPartialRPSSRep_escRel :
    @IsContinuousPartialRPSSRep EscSpace (Preorder.topology EscSpace)
      escRel {escU, escV, escW} := by
  rw [@isContinuousPartialRPSSRep_iff EscSpace τEsc]
  refine ⟨isPartialRPSSRep_escRel, ?_⟩
  rintro g (rfl | rfl | rfl)
  · rw [escU_def]; refine continuous_val_of_threshold 0 fun x ↦ ?_
    rcases x.1.2 with hle0 | hgt05
    · exact Or.inl ⟨hle0, by rw [escCollapse_of_le hle0]; exact lt_of_le_of_ne hle0 x.2⟩
    · have hnot : ¬ x.1.1 ≤ 0 := by linarith
      exact Or.inr ⟨hnot, by rw [escCollapse_of_gt hnot]; linarith⟩
  · rw [escV_def]; refine continuous_val_of_threshold (1 / 4) fun x ↦ ?_
    rcases x.1.2 with hle0 | hgt05
    · exact Or.inl ⟨hle0, by rw [escCollapse_of_le hle0]; linarith⟩
    · have hgt1 : 1 < x.1.1 := not_le.mp fun hle1 ↦ x.2 ⟨hgt05, hle1⟩
      have hnot : ¬ x.1.1 ≤ 0 := by linarith
      exact Or.inr ⟨hnot, by rw [escCollapse_of_gt hnot]; linarith⟩
  · rw [escW_def, @isContinuousPFun_mkPFun_iff EscSpace ℝ τEsc _]
    let DW := {x : EscSpace | x.1 = 0 ∨ ((1 / 2 : ℝ) < x.1 ∧ x.1 ≤ 1)}
    have hf₂ : @Continuous EscSpace ℝ τEsc _ (fun z ↦ escCollapseOrderIso z + 1 / 2) :=
      @Continuous.comp EscSpace ℝ ℝ τEsc _ _ _ _
        (continuous_id.add continuous_const) continuous_escCollapse
    have heq : (fun x : DW ↦ if x.1.1 = 0 then (1 / 2 : ℝ) else x.1.1) =
        fun x : DW ↦ escCollapseOrderIso x.1 + 1 / 2 := by
      ext x; rcases x.2 with hx0 | ⟨hx1, _⟩
      · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hx0),
          escCollapse_of_le (by linarith), hx0]; norm_num
      · rw [ite_eq_right_iff.mpr fun h ↦ by linarith, escCollapse_of_gt (by linarith)]; ring
    rw [heq]
    exact @Continuous.comp DW EscSpace ℝ (τEsc.induced Subtype.val) τEsc _ _ _ hf₂
      (@continuous_induced_dom DW EscSpace Subtype.val τEsc)

/-- Endowed with the intrinsic order topology `Preorder.topology EscSpace`, `{escU, escV, escW}`
is also a continuous partial SS-representation of `escRel`. -/
theorem isContinuousPartialSSRep_escRel :
    @IsContinuousPartialSSRep EscSpace (Preorder.topology EscSpace)
      escRel {escU, escV, escW} :=
  @IsContinuousPartialRPSSRep.isContinuousPartialSSRep EscSpace (Preorder.topology EscSpace)
    escRel {escU, escV, escW} isContinuousPartialRPSSRep_escRel

/-- Combined topological separation theorem (`main.tex` L1508–1543): there exists a semiorder on a
topological space admitting finite continuous partial SS- and RPSS-representations yet no continuous
classical Scott–Suppes representation. -/
theorem exists_continuous_partialSS_and_partialRPSS_not_scottSuppes :
    ∃ (X : Type) (τ : TopologicalSpace X) (R : X → X → Prop),
      IsSemiorder R ∧
      (¬ ∃ f : X → ℝ, @Continuous X ℝ τ _ f ∧ IsScottSuppesRep R f) ∧
      (∃ U : Set (X →. ℝ), U.Finite ∧ @IsContinuousPartialSSRep X τ R U) ∧
      (∃ U : Set (X →. ℝ), U.Finite ∧ @IsContinuousPartialRPSSRep X τ R U) :=
  ⟨EscSpace, Preorder.topology EscSpace, escRel, isSemiorder_escRel,
    not_exists_continuous_isScottSuppesRep_escRel,
    ⟨{escU, escV, escW}, Set.toFinite _, isContinuousPartialSSRep_escRel⟩,
    ⟨{escU, escV, escW}, Set.toFinite _, isContinuousPartialRPSSRep_escRel⟩⟩

end Papers.arxiv_2401_13383
