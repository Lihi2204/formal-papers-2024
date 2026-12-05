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

public import Mathlib.Algebra.Order.Floor.Ring
public import Papers.arxiv_2401_13383.Defs

import Mathlib.Topology.Algebra.Ring.Real

/-!
# Partial Richter–Peleg Representations of Semiorders

Formalizes the Section 4 preamble and Examples `\label{Esemiz}` and `\label{Erpsemi}` of Bosi,
Estevan, and Zuanon, *Partial representations of orderings* (`arXiv:2401.13383`), covering
partial Richter–Peleg multi-utility representations of intransitive unit-threshold semiorders on
`ℤ` and `ℝ` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2401_13383.intUnitSemiorder`, `Papers.arxiv_2401_13383.intSemiU`,
  `Papers.arxiv_2401_13383.intSemiV`, `Papers.arxiv_2401_13383.intSemiW`,
  `Papers.arxiv_2401_13383.not_exists_isMultiUtilityRep_intUnitSemiorder`,
  `Papers.arxiv_2401_13383.isPartialRichterPelegRep_intUnitSemiorder`: unit-threshold semiorder
  on `ℤ`, nonexistence of total multi-utility representations, and its 3-function partial
  Richter–Peleg multi-utility representation.
- `Papers.arxiv_2401_13383.realUnitSemiorder`, `Papers.arxiv_2401_13383.rawRealSemiPFun`,
  `Papers.arxiv_2401_13383.not_isPartialMultiUtilityRep_rawRealSemiPFun`,
  `Papers.arxiv_2401_13383.realUnitRepFamily`,
  `Papers.arxiv_2401_13383.isPartialRichterPelegRep_realUnitSemiorder`: unit-threshold semiorder
  on `ℝ`, disproof of the 2-periodic family, and repaired interval/two-point family.

## Source correspondence

- `main.tex` L1124–1159: `intUnitSemiorder`,
  `isSemiorder_intUnitSemiorder`, `not_isTrans_intUnitSemiorder`,
  `not_exists_isMultiUtilityRep_intUnitSemiorder`, `intSemiU`, `intSemiV`, `intSemiW`,
  `isPartialRichterPelegRep_intUnitSemiorder`.
- `main.tex` L1269–1285: `realUnitSemiorder`,
  `isSemiorder_realUnitSemiorder`, `not_isTrans_realUnitSemiorder`, `rawRealSemiPFun`,
  `rawRealSemiPFun_spec`, `not_both_mem_dom_rawRealSemiPFun_add_odd`,
  `not_isPartialMultiUtilityRep_rawRealSemiPFun`, `realUnitRepFamily`,
  `isPartialRichterPelegRep_realUnitSemiorder`,
  `exists_isPartialRichterPelegRep_realUnitSemiorder`.

## Formalization Notes

In Example `\label{Erpsemi}` (`main.tex` L1269–1285), the 2-periodic family `rawRealSemiPFun`
over $r \in [0, 2)$ leaves every odd integer shift `x + (2m + 1)` uncovered
(`not_both_mem_dom_rawRealSemiPFun_add_odd`, `not_isPartialMultiUtilityRep_rawRealSemiPFun`);
`realUnitRepFamily` repairs this (`isPartialRichterPelegRep_realUnitSemiorder`).
-/

public section

namespace Papers.arxiv_2401_13383

open Order Set

private lemma isPartialRichterPelegRep_of_pair_cover {X : Type*} {R : X → X → Prop}
    (hrefl : Std.Refl R) {U : Set (X →. ℝ)} (hcov : ∀ x y : X, ∃ u ∈ U, x ∈ u.Dom ∧ y ∈ u.Dom)
    (hle : ∀ v ∈ U, ∀ (x y : X) (hx : x ∈ v.Dom) (hy : y ∈ v.Dom),
      v.asSubtype ⟨x, hx⟩ ≤ v.asSubtype ⟨y, hy⟩ ↔ R x y)
    (hlt : ∀ v ∈ U, ∀ (x y : X) (hx : x ∈ v.Dom) (hy : y ∈ v.Dom),
      v.asSubtype ⟨x, hx⟩ < v.asSubtype ⟨y, hy⟩ ↔ StrictPart R x y) :
    IsPartialRichterPelegRep R U := by
  rw [isPartialRichterPelegRep_iff, isPartialMultiUtilityRep_iff]
  refine ⟨⟨hrefl, fun x y _ ↦ ⟨fun hxy ↦ ?_, fun ⟨⟨u, huU, hle_u⟩, _⟩ ↦ ?_⟩⟩, fun x y hxy ↦ ?_⟩
  · rcases hcov x y with ⟨u, huU, hx, hy⟩
    exact ⟨⟨u, huU, pFunLeAt_iff.mpr ⟨hx, hy, (hle u huU x y hx hy).mpr hxy⟩⟩,
      fun v hvU hxv hyv ↦ (hle v hvU x y hxv hyv).mpr hxy⟩
  · rcases pFunLeAt_iff.mp hle_u with ⟨hx, hy, hu⟩; exact (hle u huU x y hx hy).mp hu
  · rcases hcov x y with ⟨u, huU, hx, hy⟩
    exact ⟨⟨u, huU, pFunLtAt_iff.mpr ⟨hx, hy, (hlt u huU x y hx hy).mpr hxy⟩⟩,
      fun v hvU hxv hyv ↦ (hlt v hvU x y hxv hyv).mpr hxy⟩

/-- The unit-threshold semiorder `n ≤ m + 1` on `ℤ`. -/
def intUnitSemiorder (n m : ℤ) : Prop := n ≤ m + 1
lemma intUnitSemiorder_def (n m : ℤ) : intUnitSemiorder n m = (n ≤ m + 1) := by rfl
@[simp, grind =] lemma intUnitSemiorder_iff {n m : ℤ} : intUnitSemiorder n m ↔ n ≤ m + 1 := Iff.rfl

/-- `intUnitSemiorder` is a semiorder on `ℤ`. -/
theorem isSemiorder_intUnitSemiorder : IsSemiorder intUnitSemiorder := by
  have heq : intUnitSemiorder = thresholdRel (id : ℤ → ℤ) 1 := by ext; simp [thresholdRel_iff]
  exact heq ▸ isSemiorder_thresholdRel id (by omega)

/-- Strict comparison in `intUnitSemiorder` holds iff `n + 1 < m`. -/
@[grind =] lemma strictPart_intUnitSemiorder_iff {n m : ℤ} :
    StrictPart intUnitSemiorder n m ↔ n + 1 < m := by
  rw [isSemiorder_intUnitSemiorder.strictPart_iff_not, intUnitSemiorder_iff]; omega

/-- `intUnitSemiorder` is not transitive (`2 ≤ 1 + 1` and `1 ≤ 0 + 1`, yet `¬ (2 ≤ 0 + 1)`). -/
theorem not_isTrans_intUnitSemiorder : ¬ IsTrans ℤ intUnitSemiorder := fun ⟨htr⟩ ↦ by
  have h := htr 2 1 0 (by simp) (by simp); simp at h

/-- Being intransitive, `intUnitSemiorder` admits no total multi-utility representation. -/
theorem not_exists_isMultiUtilityRep_intUnitSemiorder :
    ¬ ∃ U : Set (ℤ → ℝ), Order.IsMultiUtility intUnitSemiorder U :=
  fun ⟨_, hU⟩ ↦ not_isTrans_intUnitSemiorder hU.isPreorder.toIsTrans

/-- First partial utility `u` on `ℤ`: maps `3n` and `3n + 1` to `n`, undefined at `3n + 2`. -/
def intSemiU : ℤ →. ℝ := mkPFun {m : ℤ | m % 3 ≠ 2} fun m ↦ ((m.1 / 3 : ℤ) : ℝ)
lemma intSemiU_def : intSemiU = mkPFun {m : ℤ | m % 3 ≠ 2} fun m ↦ ((m.1 / 3 : ℤ) : ℝ) := by rfl
@[simp, grind =] lemma dom_intSemiU : intSemiU.Dom = {m : ℤ | m % 3 ≠ 2} := by rfl
@[simp, grind =] lemma asSubtype_intSemiU (m : intSemiU.Dom) :
    intSemiU.asSubtype m = ((m.1 / 3 : ℤ) : ℝ) := by rfl

/-- Second partial utility `v` on `ℤ`: maps `3n + 1` and `3n + 2` to `n`, undefined at `3n`. -/
def intSemiV : ℤ →. ℝ := mkPFun {m : ℤ | (m - 1) % 3 ≠ 2} fun m ↦ (((m.1 - 1) / 3 : ℤ) : ℝ)
lemma intSemiV_def :
    intSemiV = mkPFun {m : ℤ | (m - 1) % 3 ≠ 2} fun m ↦ (((m.1 - 1) / 3 : ℤ) : ℝ) := by rfl
@[simp, grind =] lemma dom_intSemiV : intSemiV.Dom = {m : ℤ | (m - 1) % 3 ≠ 2} := by rfl
@[simp, grind =] lemma asSubtype_intSemiV (m : intSemiV.Dom) :
    intSemiV.asSubtype m = (((m.1 - 1) / 3 : ℤ) : ℝ) := by rfl

/-- Third partial utility `w` on `ℤ`: maps `3n + 2` and `3n + 3` to `n`, undefined at `3n + 1`. -/
def intSemiW : ℤ →. ℝ := mkPFun {m : ℤ | (m - 2) % 3 ≠ 2} fun m ↦ (((m.1 - 2) / 3 : ℤ) : ℝ)
lemma intSemiW_def :
    intSemiW = mkPFun {m : ℤ | (m - 2) % 3 ≠ 2} fun m ↦ (((m.1 - 2) / 3 : ℤ) : ℝ) := by rfl
@[simp, grind =] lemma dom_intSemiW : intSemiW.Dom = {m : ℤ | (m - 2) % 3 ≠ 2} := by rfl
@[simp, grind =] lemma asSubtype_intSemiW (m : intSemiW.Dom) :
    intSemiW.asSubtype m = (((m.1 - 2) / 3 : ℤ) : ℝ) := by rfl

/-- Domain and value specification of `intSemiU` on residue classes modulo `3`. -/
theorem intSemiU_spec (n : ℤ) : 3 * n ∈ intSemiU.Dom ∧ 3 * n + 1 ∈ intSemiU.Dom ∧
    3 * n + 2 ∉ intSemiU.Dom ∧ (∀ h, intSemiU.asSubtype ⟨3 * n, h⟩ = n) ∧
    (∀ h, intSemiU.asSubtype ⟨3 * n + 1, h⟩ = n) := by
  simp only [dom_intSemiU, mem_ofPred_eq, asSubtype_intSemiU, Int.cast_inj]
  refine ⟨?_, ?_, ?_, fun _ ↦ ?_, fun _ ↦ ?_⟩ <;> omega

/-- Domain and value specification of `intSemiV` on residue classes modulo `3`. -/
theorem intSemiV_spec (n : ℤ) : 3 * n + 1 ∈ intSemiV.Dom ∧ 3 * n + 2 ∈ intSemiV.Dom ∧
    3 * n ∉ intSemiV.Dom ∧ (∀ h, intSemiV.asSubtype ⟨3 * n + 1, h⟩ = n) ∧
    (∀ h, intSemiV.asSubtype ⟨3 * n + 2, h⟩ = n) := by
  simp only [dom_intSemiV, mem_ofPred_eq, asSubtype_intSemiV, Int.cast_inj]
  refine ⟨?_, ?_, ?_, fun _ ↦ ?_, fun _ ↦ ?_⟩ <;> omega

/-- Domain and value specification of `intSemiW` on residue classes modulo `3`. -/
theorem intSemiW_spec (n : ℤ) : 3 * n + 2 ∈ intSemiW.Dom ∧ 3 * n + 3 ∈ intSemiW.Dom ∧
    3 * n + 1 ∉ intSemiW.Dom ∧ (∀ h, intSemiW.asSubtype ⟨3 * n + 2, h⟩ = n) ∧
    (∀ h, intSemiW.asSubtype ⟨3 * n + 3, h⟩ = n) := by
  simp only [dom_intSemiW, mem_ofPred_eq, asSubtype_intSemiW, Int.cast_inj]
  refine ⟨?_, ?_, ?_, fun _ ↦ ?_, fun _ ↦ ?_⟩ <;> omega

/-- `{intSemiU, intSemiV, intSemiW}` is a partial Richter–Peleg multi-utility representation of
`intUnitSemiorder`. -/
theorem isPartialRichterPelegRep_intUnitSemiorder :
    IsPartialRichterPelegRep intUnitSemiorder {intSemiU, intSemiV, intSemiW} := by
  refine isPartialRichterPelegRep_of_pair_cover isSemiorder_intUnitSemiorder.stdRefl ?_ ?_ ?_
  · intro x y; by_cases hu : x % 3 ≠ 2 ∧ y % 3 ≠ 2
    · exact ⟨intSemiU, Or.inl rfl, hu.1, hu.2⟩
    · by_cases hv : (x - 1) % 3 ≠ 2 ∧ (y - 1) % 3 ≠ 2
      · exact ⟨intSemiV, Or.inr (Or.inl rfl), hv.1, hv.2⟩
      · exact ⟨intSemiW, Or.inr (Or.inr rfl), by change (x - 2) % 3 ≠ 2; omega,
          by change (y - 2) % 3 ≠ 2; omega⟩
  · rintro g (rfl | rfl | rfl) x y hx hy <;>
      simp only [dom_intSemiU, dom_intSemiV, dom_intSemiW, mem_ofPred_eq] at hx hy <;>
      simp only [asSubtype_intSemiU, asSubtype_intSemiV, asSubtype_intSemiW, Int.cast_le,
        intUnitSemiorder_iff] <;> omega
  · rintro g (rfl | rfl | rfl) x y hx hy <;>
      simp only [dom_intSemiU, dom_intSemiV, dom_intSemiW, mem_ofPred_eq] at hx hy <;>
      simp only [asSubtype_intSemiU, asSubtype_intSemiV, asSubtype_intSemiW, Int.cast_lt,
        strictPart_intUnitSemiorder_iff] <;> omega

/-- The unit-threshold semiorder `x ≤ y + 1` on `ℝ`. -/
def realUnitSemiorder (x y : ℝ) : Prop := x ≤ y + 1
lemma realUnitSemiorder_def (x y : ℝ) : realUnitSemiorder x y = (x ≤ y + 1) := by rfl
@[simp, grind =] lemma realUnitSemiorder_iff {x y : ℝ} :
    realUnitSemiorder x y ↔ x ≤ y + 1 := Iff.rfl

/-- `realUnitSemiorder` is a semiorder on `ℝ`. -/
theorem isSemiorder_realUnitSemiorder : IsSemiorder realUnitSemiorder := by
  have heq : realUnitSemiorder = thresholdRel (id : ℝ → ℝ) 1 := by ext; simp [thresholdRel_iff]
  exact heq ▸ isSemiorder_thresholdRel id zero_le_one

/-- Strict comparison in `realUnitSemiorder` holds iff `x + 1 < y`. -/
@[grind =] lemma strictPart_realUnitSemiorder_iff {x y : ℝ} :
    StrictPart realUnitSemiorder x y ↔ x + 1 < y := by
  rw [isSemiorder_realUnitSemiorder.strictPart_iff_not, realUnitSemiorder_iff, not_le]

/-- `realUnitSemiorder` is not transitive on `ℝ`. -/
theorem not_isTrans_realUnitSemiorder : ¬ IsTrans ℝ realUnitSemiorder := fun ⟨htr⟩ ↦ by
  have h := htr 2 1 0 (by norm_num [realUnitSemiorder_iff]) (by norm_num [realUnitSemiorder_iff])
  norm_num [realUnitSemiorder_iff] at h

/-- The 2-periodic partial function `u_r : ℝ →. ℝ` mapping `[2k + r, 2k + r + 1)` to `2k` and
leaving `[2k + r + 1, 2k + r + 2)` undefined. -/
noncomputable def rawRealSemiPFun (r : ℝ) : ℝ →. ℝ :=
  mkPFun {x : ℝ | ∃ k : ℤ, 2 * (k : ℝ) + r ≤ x ∧ x < 2 * (k : ℝ) + r + 1}
    fun x ↦ ((2 * ⌊(x.1 - r) / 2⌋ : ℤ) : ℝ)
lemma rawRealSemiPFun_def (r : ℝ) :
    rawRealSemiPFun r = mkPFun {x : ℝ | ∃ k : ℤ, 2 * (k : ℝ) + r ≤ x ∧ x < 2 * (k : ℝ) + r + 1}
      fun x ↦ ((2 * ⌊(x.1 - r) / 2⌋ : ℤ) : ℝ) := by rfl
@[simp, grind =] lemma dom_rawRealSemiPFun (r : ℝ) :
    (rawRealSemiPFun r).Dom =
      {x : ℝ | ∃ k : ℤ, 2 * (k : ℝ) + r ≤ x ∧ x < 2 * (k : ℝ) + r + 1} := by rfl
@[simp, grind =] lemma asSubtype_rawRealSemiPFun (r : ℝ) (x : (rawRealSemiPFun r).Dom) :
    (rawRealSemiPFun r).asSubtype x = ((2 * ⌊(x.1 - r) / 2⌋ : ℤ) : ℝ) := by rfl

/-- Explicit four-branch specification of `rawRealSemiPFun r` on `[4n + r, 4n + r + 4)`. -/
theorem rawRealSemiPFun_spec (r : ℝ) (n : ℤ) :
    (∀ x ∈ Ico (4 * (n : ℝ) + r) (4 * (n : ℝ) + r + 1),
      ∃ hx : x ∈ (rawRealSemiPFun r).Dom,
        (rawRealSemiPFun r).asSubtype ⟨x, hx⟩ = 4 * (n : ℝ)) ∧
    (∀ x ∈ Ico (4 * (n : ℝ) + r + 1) (4 * (n : ℝ) + r + 2), x ∉ (rawRealSemiPFun r).Dom) ∧
    (∀ x ∈ Ico (4 * (n : ℝ) + r + 2) (4 * (n : ℝ) + r + 3),
      ∃ hx : x ∈ (rawRealSemiPFun r).Dom,
        (rawRealSemiPFun r).asSubtype ⟨x, hx⟩ = 4 * (n : ℝ) + 2) ∧
    (∀ x ∈ Ico (4 * (n : ℝ) + r + 3) (4 * (n : ℝ) + r + 4), x ∉ (rawRealSemiPFun r).Dom) := by
  have hin (m : ℤ) (x : ℝ) (h₁ : 2 * (m : ℝ) + r ≤ x) (h₂ : x < 2 * (m : ℝ) + r + 1) :
      ∃ hx : x ∈ (rawRealSemiPFun r).Dom, (rawRealSemiPFun r).asSubtype ⟨x, hx⟩ = 2 * (m : ℝ) :=
    ⟨⟨m, h₁, h₂⟩, by rw [asSubtype_rawRealSemiPFun,
      show ⌊(x - r) / 2⌋ = m from Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩]; push_cast; rfl⟩
  have hout (m : ℤ) (x : ℝ) (h₁ : 2 * (m : ℝ) + r + 1 ≤ x) (h₂ : x < 2 * (m : ℝ) + r + 2)
      (hmem : x ∈ (rawRealSemiPFun r).Dom) : False := by
    rcases hmem with ⟨k, hk₁, hk₂⟩
    have : m < k := by exact_mod_cast (show (m : ℝ) < k by linarith)
    have : k < m + 1 := by exact_mod_cast (show (k : ℝ) < m + 1 by linarith)
    omega
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ hout (2 * n) x (by push_cast; linarith [hx.1])
    (by push_cast; linarith [hx.2]), fun x hx ↦ ?_,
    fun x hx ↦ hout (2 * n + 1) x (by push_cast; linarith [hx.1]) (by push_cast; linarith [hx.2])⟩
  · rcases hin (2 * n) x (by push_cast; linarith [hx.1]) (by push_cast; linarith [hx.2]) with
      ⟨h, hv⟩; exact ⟨h, by rw [hv]; push_cast; ring⟩
  · rcases hin (2 * n + 1) x (by push_cast; linarith [hx.1]) (by push_cast; linarith [hx.2]) with
      ⟨h, hv⟩; exact ⟨h, by rw [hv]; push_cast; ring⟩

/-- No `rawRealSemiPFun r` is defined at both `x` and `x + (2m + 1)` for any odd integer shift. -/
theorem not_both_mem_dom_rawRealSemiPFun_add_odd (r x : ℝ) (m : ℤ) :
    ¬ (x ∈ (rawRealSemiPFun r).Dom ∧ x + (2 * (m : ℝ) + 1) ∈ (rawRealSemiPFun r).Dom) := by
  rintro ⟨⟨k, hk₁, hk₂⟩, ⟨l, hl₁, hl₂⟩⟩
  have : k + m < l := by exact_mod_cast (show (k + m : ℝ) < l by linarith)
  have : l < k + m + 1 := by exact_mod_cast (show (l : ℝ) < k + m + 1 by linarith)
  omega

/-- Concrete counterexample to `{rawRealSemiPFun r | r ∈ [0, 2)}`: both `1 ≤ 0 + 1` and `0 + 1 < 3`
hold in `realUnitSemiorder`, yet no `u_r` is defined on `(1, 0)` or on `(0, 3)`. -/
theorem not_isPartialMultiUtilityRep_rawRealSemiPFun :
    realUnitSemiorder 1 0 ∧ StrictPart realUnitSemiorder 0 3 ∧
      (∀ r ∈ Ico (0 : ℝ) 2,
        ¬ (1 ∈ (rawRealSemiPFun r).Dom ∧ 0 ∈ (rawRealSemiPFun r).Dom) ∧
        ¬ (0 ∈ (rawRealSemiPFun r).Dom ∧ 3 ∈ (rawRealSemiPFun r).Dom)) ∧
      ¬ IsPartialMultiUtilityRep realUnitSemiorder (rawRealSemiPFun '' Ico (0 : ℝ) 2) := by
  have h10 : realUnitSemiorder 1 0 := by norm_num [realUnitSemiorder_iff]
  have hdom (r : ℝ) : ¬ (1 ∈ (rawRealSemiPFun r).Dom ∧ 0 ∈ (rawRealSemiPFun r).Dom) ∧
      ¬ (0 ∈ (rawRealSemiPFun r).Dom ∧ 3 ∈ (rawRealSemiPFun r).Dom) :=
    ⟨fun ⟨h1, h0⟩ ↦ not_both_mem_dom_rawRealSemiPFun_add_odd r 0 0 ⟨h0, by simpa using h1⟩,
      fun ⟨h0, h3⟩ ↦ not_both_mem_dom_rawRealSemiPFun_add_odd r 0 1
        ⟨h0, by convert h3 using 1; norm_num⟩⟩
  refine ⟨h10, by norm_num [strictPart_realUnitSemiorder_iff], fun r _ ↦ hdom r, fun hRep ↦ ?_⟩
  rcases ((isPartialMultiUtilityRep_iff.mp hRep).2 (by norm_num : (1 : ℝ) ≠ 0) |>.mp h10).1 with
    ⟨_, ⟨r, _, rfl⟩, hle⟩
  rcases pFunLeAt_iff.mp hle with ⟨h1, h0, _⟩; exact (hdom r).1 ⟨h1, h0⟩

/-- Repaired family of partial functions on `ℝ`, combining constant unit-interval partial utilities
with two-point step partial utilities across strict threshold gaps `p + 1 < q`. -/
noncomputable def realUnitRepFamily : Set (ℝ →. ℝ) :=
  {u | ∃ a : ℝ, u = mkPFun (Icc a (a + 1)) fun _ ↦ 0} ∪
    {u | ∃ (p q : ℝ), p + 1 < q ∧ u = mkPFun ({p, q} : Set ℝ) fun z ↦ if z.1 = p then 0 else 1}
theorem realUnitRepFamily_def :
    realUnitRepFamily = {u | ∃ a : ℝ, u = mkPFun (Icc a (a + 1)) fun _ ↦ 0} ∪
      {u | ∃ (p q : ℝ), p + 1 < q ∧
        u = mkPFun ({p, q} : Set ℝ) fun z ↦ if z.1 = p then 0 else 1} := by rfl

/-- `realUnitRepFamily` is a partial Richter–Peleg multi-utility representation of
`realUnitSemiorder`. -/
theorem isPartialRichterPelegRep_realUnitSemiorder :
    IsPartialRichterPelegRep realUnitSemiorder realUnitRepFamily := by
  refine isPartialRichterPelegRep_of_pair_cover isSemiorder_realUnitSemiorder.stdRefl ?_ ?_ ?_
  · intro x y; by_cases hxy : x + 1 < y
    · exact ⟨mkPFun ({x, y} : Set ℝ) fun z ↦ if z.1 = x then 0 else 1,
        Or.inr ⟨x, y, hxy, rfl⟩, Or.inl rfl, Or.inr rfl⟩
    · by_cases hyx : y + 1 < x
      · exact ⟨mkPFun ({y, x} : Set ℝ) fun z ↦ if z.1 = y then 0 else 1,
          Or.inr ⟨y, x, hyx, rfl⟩, Or.inr rfl, Or.inl rfl⟩
      · refine ⟨mkPFun (Icc (min x y) (min x y + 1)) fun _ ↦ 0, Or.inl ⟨min x y, rfl⟩,
          ⟨min_le_left x y, ?_⟩, ⟨min_le_right x y, ?_⟩⟩ <;>
          (rcases le_total x y with h | h <;> simp only [min_eq_left, min_eq_right, h] <;> linarith)
  · rintro _ (⟨a, rfl⟩ | ⟨p, q, hpq, rfl⟩) x y hx hy
    · simp only [dom_mkPFun, mem_Icc] at hx hy; simp only [asSubtype_mkPFun, realUnitSemiorder_iff]
      exact ⟨fun _ ↦ by linarith [hx.2, hy.1], fun _ ↦ le_rfl⟩
    · simp only [dom_mkPFun, mem_insert_iff, mem_singleton_iff] at hx hy
      simp only [asSubtype_mkPFun, realUnitSemiorder_iff]
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> split_ifs <;>
        refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩ <;> first | contradiction | linarith
  · rintro _ (⟨a, rfl⟩ | ⟨p, q, hpq, rfl⟩) x y hx hy
    · simp only [dom_mkPFun, mem_Icc] at hx hy
      simp only [asSubtype_mkPFun, strictPart_realUnitSemiorder_iff]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith [hx.1, hy.2]⟩
    · simp only [dom_mkPFun, mem_insert_iff, mem_singleton_iff] at hx hy
      simp only [asSubtype_mkPFun, strictPart_realUnitSemiorder_iff]
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> split_ifs <;>
        refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩ <;> first | contradiction | linarith

/-- Existence of a partial Richter–Peleg multi-utility representation for `realUnitSemiorder`. -/
theorem exists_isPartialRichterPelegRep_realUnitSemiorder :
    ∃ U : Set (ℝ →. ℝ), IsPartialRichterPelegRep realUnitSemiorder U :=
  ⟨realUnitRepFamily, isPartialRichterPelegRep_realUnitSemiorder⟩

end Papers.arxiv_2401_13383
