module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paolo Giordano, "A mathematical definition
   of complex adaptive system as interaction space", arXiv:2407.02181 (v1),
   https://arxiv.org/abs/2407.02181. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Data.Fin.Tuple.Sort

/-!
# Von Thünen Impedance Zones and Disjoint Concentric Rings

This module formalizes the generalized Von Thünen land-use and interaction-space model from
Paolo Giordano, *A mathematical definition of complex adaptive system as interaction space*
(`arXiv:2407.02181v1`), under standard Lean axioms. It covers locational land value, ideal rent,
good locations, real and extended-real lower and upper impedance boundaries, net land-value gain,
counterexamples to the unguarded quantifier in the compiled J.H. von Thünen disjoint-zones
statement, the sharp repaired two-commodity and multi-commodity ordered concentric zone theorems,
and a three-ring planar benchmark economy.

## Main declarations

- `Papers.arxiv_2407_02181.landValue`, `Papers.arxiv_2407_02181.idealRent`,
  `Papers.arxiv_2407_02181.IsGoodLocation`: locational rent, ideal rent across `B` commodities,
  and good locations in `A`.
- `Papers.arxiv_2407_02181.goodImpedanceSet`,
  `Papers.arxiv_2407_02181.lowerImpedanceBoundary`,
  `Papers.arxiv_2407_02181.upperImpedanceBoundary`,
  `Papers.arxiv_2407_02181.lowerImpedanceENNReal`,
  `Papers.arxiv_2407_02181.upperImpedanceENNReal`: impedance sets and lower/upper zone
  boundaries in `ℝ` and `ℝ≥0∞`.
- `Papers.arxiv_2407_02181.netValueGain`: net land-value gain `Δη_b(x, y) = L_b(y) - L_b(x)`.
- `Papers.arxiv_2407_02181.not_exists_both_good_of_forall_netValueGain_ge`,
  `Papers.arxiv_2407_02181.exists_landUse_counterexample_unguarded_zones`: disproofs of the
  compiled unguarded `∀ x, y ∈ A` hypotheses.
- `Papers.arxiv_2407_02181.vonThunen_disjoint_impedance_zones`,
  `Papers.arxiv_2407_02181.vonThunen_ordered_impedance_zones`,
  `Papers.arxiv_2407_02181.exists_three_ring_vonThunen_benchmark`: sharp repaired disjoint and
  ordered concentric impedance-zone theorems and three-ring planar benchmark.

## Source correspondence

- `IS_cas.tex` (`arXiv:2407.02181v1`), Section 7.1: `landValue`, `idealRent`,
  `zero_lt_idealRent`, `IsGoodLocation`,
  `goodImpedanceSet`, `lowerImpedanceBoundary`, `upperImpedanceBoundary`,
  `lowerImpedanceENNReal`, `upperImpedanceENNReal`, `mem_impedanceZone_of_isGoodLocation`,
  `lowerImpedanceBoundary_lt_upper_of_ne`.
- `IS_cas.tex` (`arXiv:2407.02181v1`), Section 7.1.2: `netValueGain`,
  `sub_const_cost_sub_eq_netValueGain`,
  `eq_sub_cost_of_isGoodLocation_of_netValueGain_le`, `vonThunen_disjoint_impedance_zones`,
  `vonThunen_ordered_impedance_zones`, `exists_three_ring_vonThunen_benchmark`.

## Formalization Notes

In `IS_cas.tex` (`arXiv:2407.02181v1`), Theorem 5 (`\label{eq:Tr}`–`\label{eq:LV}`) states
`Δη_β(x, y) ≥ Δη_b(x, y)` for all `x, y ∈ A` without restricting to `j(y) < j(x)` (derived in
`\label{eq:3_14}`) and omits nonemptiness of good-location sets. Requiring `Δη_β(x, y) ≥
Δη_b(x, y)` and `L_β(y) - k_β ≠ L_b(y) - k_b` for all `x, y ∈ A` prevents `β` and `b` from both
having good locations (`not_exists_both_good_of_forall_netValueGain_ge`), falsifying the zone
ordering (`exists_landUse_counterexample_unguarded_zones`). Guarding `\label{eq:Tr}` by
`j(y) < j(x)` with nonempty bounded-above good-location sets yields the sharp theorems
`vonThunen_disjoint_impedance_zones` and `vonThunen_ordered_impedance_zones`. See
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2407_02181

open scoped ENNReal

/-! ### Locational rent, ideal rent, good locations, and impedance boundaries -/

/-- Locational rent (land value) at location `x` with respect to market `x_m`, given yield
`yield`, unit market price `price`, unit production cost `prodCost`, transportation cost
schedule `transCost`, and pairwise impedance `impedance`. -/
def landValue {Loc : Type*} (yield : Loc → ℝ) (price : ℝ) (prodCost : Loc → ℝ)
    (transCost : ℝ → ℝ) (impedance : Loc → Loc → ℝ) (x x_m : Loc) : ℝ :=
  yield x * (price - prodCost x - transCost (impedance x x_m))

lemma landValue_def {Loc : Type*} (yield : Loc → ℝ) (price : ℝ) (prodCost : Loc → ℝ)
    (transCost : ℝ → ℝ) (impedance : Loc → Loc → ℝ) :
    landValue yield price prodCost transCost impedance =
      fun x x_m ↦ yield x * (price - prodCost x - transCost (impedance x x_m)) := by rfl

@[simp]
lemma landValue_apply {Loc : Type*} (yield : Loc → ℝ) (price : ℝ) (prodCost : Loc → ℝ)
    (transCost : ℝ → ℝ) (impedance : Loc → Loc → ℝ) (x x_m : Loc) :
    landValue yield price prodCost transCost impedance x x_m =
      yield x * (price - prodCost x - transCost (impedance x x_m)) := by rfl

/-- Ideal rent `R(x) = max_{b} (L_b(x) - k_b(x))` across `B` commodities at location `x`. -/
def idealRent {Loc : Type*} {B : ℕ} [NeZero B] (L k : Fin B → Loc → ℝ) (x : Loc) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun b ↦ L b x - k b x)

lemma idealRent_def {Loc : Type*} {B : ℕ} [NeZero B] (L k : Fin B → Loc → ℝ) :
    idealRent L k =
      fun x ↦ Finset.univ.sup' Finset.univ_nonempty (fun b ↦ L b x - k b x) := by rfl

/-- Every commodity's net value `L_b(x) - k_b(x)` is bounded above by the ideal rent `R(x)`. -/
theorem sub_le_idealRent {Loc : Type*} {B : ℕ} [NeZero B] (L k : Fin B → Loc → ℝ)
    (b : Fin B) (x : Loc) : L b x - k b x ≤ idealRent L k x :=
  Finset.le_sup' (fun c ↦ L c x - k c x) (Finset.mem_univ b)

/-- The ideal rent at `x` is at most `r` if and only if every commodity's net value at `x` is at
most `r`. -/
@[simp]
theorem idealRent_le_iff {Loc : Type*} {B : ℕ} [NeZero B] (L k : Fin B → Loc → ℝ)
    (x : Loc) (r : ℝ) : idealRent L k x ≤ r ↔ ∀ b : Fin B, L b x - k b x ≤ r := by
  simp [idealRent_def]

/-- At every location `x`, at least one commodity `b : Fin B` attains the ideal rent. -/
theorem exists_eq_idealRent {Loc : Type*} {B : ℕ} [NeZero B] (L k : Fin B → Loc → ℝ) (x : Loc) :
    ∃ b : Fin B, idealRent L k x = L b x - k b x := by
  obtain ⟨b, _, hb⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun c : Fin B ↦ L c x - k c x)
  exact ⟨b, hb⟩

/-- The ideal rent at `x` equals `L_b(x) - k_b(x)` if and only if commodity `b` maximizes net
value across all commodities at `x`. -/
theorem idealRent_eq_iff {Loc : Type*} {B : ℕ} [NeZero B] (L k : Fin B → Loc → ℝ)
    (b : Fin B) (x : Loc) :
    idealRent L k x = L b x - k b x ↔ ∀ β : Fin B, L β x - k β x ≤ L b x - k b x := by
  refine ⟨fun h β ↦ ?_, fun h ↦
    le_antisymm ((idealRent_le_iff L k x _).mpr h) (sub_le_idealRent L k b x)⟩
  simpa [h] using sub_le_idealRent L k β x

/-- Whenever life cost is strictly smaller than locational value for every commodity at `x`, the
ideal rent at `x` is strictly positive. -/
theorem zero_lt_idealRent {Loc : Type*} {B : ℕ} [NeZero B] (L k : Fin B → Loc → ℝ)
    (x : Loc) (h : ∀ b : Fin B, k b x < L b x) : 0 < idealRent L k x :=
  lt_of_lt_of_le (sub_pos.mpr (h 0)) (sub_le_idealRent L k 0 x)

/-- Location `x` is a good location in `A` for producing commodity `b` if `x ∈ A` and `b`
attains the ideal rent at `x`. -/
def IsGoodLocation {Loc : Type*} {B : ℕ} [NeZero B] (L k : Fin B → Loc → ℝ)
    (A : Set Loc) (b : Fin B) (x : Loc) : Prop :=
  x ∈ A ∧ idealRent L k x = L b x - k b x

lemma isGoodLocation_def {Loc : Type*} {B : ℕ} [NeZero B] (L k : Fin B → Loc → ℝ)
    (A : Set Loc) (b : Fin B) :
    IsGoodLocation L k A b = fun x ↦ x ∈ A ∧ idealRent L k x = L b x - k b x := by rfl

@[simp]
lemma isGoodLocation_iff {Loc : Type*} {B : ℕ} [NeZero B] (L k : Fin B → Loc → ℝ)
    (A : Set Loc) (b : Fin B) (x : Loc) :
    IsGoodLocation L k A b x ↔ x ∈ A ∧ idealRent L k x = L b x - k b x := by rfl

/-- Characterization of good locations in terms of pairwise net-value dominance over all `β`. -/
theorem isGoodLocation_iff_forall_le {Loc : Type*} {B : ℕ} [NeZero B]
    (L k : Fin B → Loc → ℝ) (A : Set Loc) (b : Fin B) (x : Loc) :
    IsGoodLocation L k A b x ↔ x ∈ A ∧ ∀ β : Fin B, L β x - k β x ≤ L b x - k b x := by
  rw [isGoodLocation_iff, idealRent_eq_iff]

/-- Every feasible location `x ∈ A` is a good location for at least one commodity `b : Fin B`. -/
theorem exists_isGoodLocation_of_mem {Loc : Type*} {B : ℕ} [NeZero B]
    (L k : Fin B → Loc → ℝ) (A : Set Loc) {x : Loc} (hx : x ∈ A) :
    ∃ b : Fin B, IsGoodLocation L k A b x :=
  let ⟨b, hb⟩ := exists_eq_idealRent L k x; ⟨b, hx, hb⟩

/-- Set of impedance values `j(x)` attained at locations `x ∈ A` that are good for `b`. -/
def goodImpedanceSet {Loc : Type*} {B : ℕ} [NeZero B] (L k : Fin B → Loc → ℝ)
    (A : Set Loc) (j : Loc → ℝ) (b : Fin B) : Set ℝ :=
  j '' {x | IsGoodLocation L k A b x}

lemma goodImpedanceSet_def {Loc : Type*} {B : ℕ} [NeZero B] (L k : Fin B → Loc → ℝ)
    (A : Set Loc) (j : Loc → ℝ) (b : Fin B) :
    goodImpedanceSet L k A j b = j '' {x | IsGoodLocation L k A b x} := by rfl

@[simp]
lemma mem_goodImpedanceSet_iff {Loc : Type*} {B : ℕ} [NeZero B] (L k : Fin B → Loc → ℝ)
    (A : Set Loc) (j : Loc → ℝ) (b : Fin B) (r : ℝ) :
    r ∈ goodImpedanceSet L k A j b ↔ ∃ x, IsGoodLocation L k A b x ∧ j x = r := by
  simp [goodImpedanceSet_def]

private lemma bddBelow_goodImpedanceSet {Loc : Type*} {B : ℕ} [NeZero B]
    (L k : Fin B → Loc → ℝ) (A : Set Loc) (j : Loc → ℝ) (b : Fin B) (hj : ∀ z ∈ A, 0 ≤ j z) :
    BddBelow (goodImpedanceSet L k A j b) :=
  ⟨0, by rintro r ⟨x, hx, rfl⟩; exact hj x hx.1⟩

/-- Real-valued lower impedance boundary `\underline{r}_b`, defined as the infimum of `j(x)`
over locations `x ∈ A` that are good for commodity `b`. -/
noncomputable def lowerImpedanceBoundary {Loc : Type*} {B : ℕ} [NeZero B]
    (L k : Fin B → Loc → ℝ) (A : Set Loc) (j : Loc → ℝ) (b : Fin B) : ℝ :=
  sInf (goodImpedanceSet L k A j b)

lemma lowerImpedanceBoundary_def {Loc : Type*} {B : ℕ} [NeZero B]
    (L k : Fin B → Loc → ℝ) (A : Set Loc) (j : Loc → ℝ) (b : Fin B) :
    lowerImpedanceBoundary L k A j b = sInf (goodImpedanceSet L k A j b) := by rfl

/-- Real-valued upper impedance boundary `\overline{r}_b`, defined as the supremum of `j(x)`
over locations `x ∈ A` that are good for commodity `b`. -/
noncomputable def upperImpedanceBoundary {Loc : Type*} {B : ℕ} [NeZero B]
    (L k : Fin B → Loc → ℝ) (A : Set Loc) (j : Loc → ℝ) (b : Fin B) : ℝ :=
  sSup (goodImpedanceSet L k A j b)

lemma upperImpedanceBoundary_def {Loc : Type*} {B : ℕ} [NeZero B]
    (L k : Fin B → Loc → ℝ) (A : Set Loc) (j : Loc → ℝ) (b : Fin B) :
    upperImpedanceBoundary L k A j b = sSup (goodImpedanceSet L k A j b) := by rfl

/-- Extended nonnegative real lower impedance boundary in `ℝ≥0∞`, taking value `∞` on empty
good-location sets. -/
noncomputable def lowerImpedanceENNReal {Loc : Type*} {B : ℕ} [NeZero B]
    (L k : Fin B → Loc → ℝ) (A : Set Loc) (j : Loc → ℝ) (b : Fin B) : ℝ≥0∞ :=
  ⨅ x : {x // IsGoodLocation L k A b x}, ENNReal.ofReal (j x.1)

lemma lowerImpedanceENNReal_def {Loc : Type*} {B : ℕ} [NeZero B]
    (L k : Fin B → Loc → ℝ) (A : Set Loc) (j : Loc → ℝ) (b : Fin B) :
    lowerImpedanceENNReal L k A j b =
      ⨅ x : {x // IsGoodLocation L k A b x}, ENNReal.ofReal (j x.1) := by rfl

/-- Extended nonnegative real upper impedance boundary in `ℝ≥0∞`, taking value `0` on empty
good-location sets and `∞` on unbounded ones. -/
noncomputable def upperImpedanceENNReal {Loc : Type*} {B : ℕ} [NeZero B]
    (L k : Fin B → Loc → ℝ) (A : Set Loc) (j : Loc → ℝ) (b : Fin B) : ℝ≥0∞ :=
  ⨆ x : {x // IsGoodLocation L k A b x}, ENNReal.ofReal (j x.1)

lemma upperImpedanceENNReal_def {Loc : Type*} {B : ℕ} [NeZero B]
    (L k : Fin B → Loc → ℝ) (A : Set Loc) (j : Loc → ℝ) (b : Fin B) :
    upperImpedanceENNReal L k A j b =
      ⨆ x : {x // IsGoodLocation L k A b x}, ENNReal.ofReal (j x.1) := by rfl

/-- Any location `x` that is good for commodity `b` lies in the nonnegative impedance zone
`0 ≤ \underline{r}_b ≤ j(x) ≤ \overline{r}_b`. -/
theorem mem_impedanceZone_of_isGoodLocation {Loc : Type*} {B : ℕ} [NeZero B]
    {L k : Fin B → Loc → ℝ} {A : Set Loc} {j : Loc → ℝ} {b : Fin B} {x : Loc}
    (hx : IsGoodLocation L k A b x) (hj : ∀ z ∈ A, 0 ≤ j z)
    (hbdd : BddAbove (goodImpedanceSet L k A j b)) :
    0 ≤ lowerImpedanceBoundary L k A j b ∧
      lowerImpedanceBoundary L k A j b ≤ j x ∧ j x ≤ upperImpedanceBoundary L k A j b := by
  have hmem : j x ∈ goodImpedanceSet L k A j b := ⟨x, hx, rfl⟩
  rw [lowerImpedanceBoundary_def, upperImpedanceBoundary_def]
  refine ⟨le_csInf ⟨j x, hmem⟩ ?_,
    csInf_le (bddBelow_goodImpedanceSet L k A j b hj) hmem, le_csSup hbdd hmem⟩
  rintro r ⟨y, hy, rfl⟩; exact hj y hy.1

/-- If two good locations for commodity `b` have distinct impedances, then the impedance zone of
`b` is strictly non-degenerate (`\underline{r}_b < \overline{r}_b`). -/
theorem lowerImpedanceBoundary_lt_upper_of_ne {Loc : Type*} {B : ℕ} [NeZero B]
    {L k : Fin B → Loc → ℝ} {A : Set Loc} {j : Loc → ℝ} {b : Fin B} {x₁ x₂ : Loc}
    (hx₁ : IsGoodLocation L k A b x₁) (hx₂ : IsGoodLocation L k A b x₂) (hne : j x₁ ≠ j x₂)
    (hj : ∀ z ∈ A, 0 ≤ j z) (hbdd : BddAbove (goodImpedanceSet L k A j b)) :
    lowerImpedanceBoundary L k A j b < upperImpedanceBoundary L k A j b := by
  have hz₁ := mem_impedanceZone_of_isGoodLocation hx₁ hj hbdd
  have hz₂ := mem_impedanceZone_of_isGoodLocation hx₂ hj hbdd
  rcases lt_or_gt_of_ne hne with hlt | hgt <;> linarith

/-- When commodity `b` has at least one good location and `j` is nonnegative on `A`, the real
lower impedance boundary embeds into `ℝ≥0∞` as `lowerImpedanceENNReal`. -/
theorem ofReal_lowerImpedanceBoundary_eq {Loc : Type*} {B : ℕ} [NeZero B]
    {L k : Fin B → Loc → ℝ} {A : Set Loc} {j : Loc → ℝ} {b : Fin B}
    (hne : ∃ x, IsGoodLocation L k A b x) (hj : ∀ z ∈ A, 0 ≤ j z) :
    ENNReal.ofReal (lowerImpedanceBoundary L k A j b) = lowerImpedanceENNReal L k A j b := by
  rw [lowerImpedanceBoundary_def, lowerImpedanceENNReal_def]
  refine le_antisymm (le_iInf fun x ↦ ENNReal.ofReal_le_ofReal
    (csInf_le (bddBelow_goodImpedanceSet L k A j b hj) ⟨x.1, x.2, rfl⟩)) ?_
  obtain ⟨x₀, hx₀⟩ := hne
  set y := ⨅ x : {x // IsGoodLocation L k A b x}, ENNReal.ofReal (j x.1)
  have hy_top : y ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (iInf_le (fun x : {x // IsGoodLocation L k A b x} ↦ ENNReal.ofReal (j x.1)) ⟨x₀, hx₀⟩)
  rw [← ENNReal.ofReal_toReal hy_top]
  refine ENNReal.ofReal_le_ofReal (le_csInf ⟨j x₀, x₀, hx₀, rfl⟩ ?_)
  rintro r ⟨x, hx, rfl⟩
  have hle : y ≤ ENNReal.ofReal (j x) :=
    iInf_le (fun z : {z // IsGoodLocation L k A b z} ↦ ENNReal.ofReal (j z.1)) ⟨x, hx⟩
  simpa [ENNReal.toReal_ofReal (hj x hx.1)] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hle

/-- When commodity `b` has a nonempty bounded-above good-location impedance set and `j` is
nonnegative on `A`, the real upper impedance boundary embeds into `ℝ≥0∞` as
`upperImpedanceENNReal`. -/
theorem ofReal_upperImpedanceBoundary_eq {Loc : Type*} {B : ℕ} [NeZero B]
    {L k : Fin B → Loc → ℝ} {A : Set Loc} {j : Loc → ℝ} {b : Fin B}
    (hne : ∃ x, IsGoodLocation L k A b x) (hj : ∀ z ∈ A, 0 ≤ j z)
    (hbdd : BddAbove (goodImpedanceSet L k A j b)) :
    ENNReal.ofReal (upperImpedanceBoundary L k A j b) = upperImpedanceENNReal L k A j b := by
  rw [upperImpedanceBoundary_def, upperImpedanceENNReal_def]
  set y := ⨆ x : {x // IsGoodLocation L k A b x}, ENNReal.ofReal (j x.1)
  have hy_le : y ≤ ENNReal.ofReal (sSup (goodImpedanceSet L k A j b)) :=
    iSup_le fun x ↦ ENNReal.ofReal_le_ofReal (le_csSup hbdd ⟨x.1, x.2, rfl⟩)
  refine le_antisymm ?_ hy_le
  obtain ⟨x₀, hx₀⟩ := hne
  have hy_top : y ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hy_le
  rw [← ENNReal.ofReal_toReal hy_top]
  refine ENNReal.ofReal_le_ofReal (csSup_le ⟨j x₀, x₀, hx₀, rfl⟩ ?_)
  rintro r ⟨x, hx, rfl⟩
  have hle : ENNReal.ofReal (j x) ≤ y :=
    le_iSup (fun z : {z // IsGoodLocation L k A b z} ↦ ENNReal.ofReal (j z.1)) ⟨x, hx⟩
  simpa [ENNReal.toReal_ofReal (hj x hx.1)] using ENNReal.toReal_mono hy_top hle

/-! ### Net land-value gain and intersection deduction -/

/-- Gain of locational value `Δη_b(x, y) = L_b(y) - L_b(x)` upon passing from `x` to `y`. -/
def netValueGain {Loc : Type*} {B : ℕ} (L : Fin B → Loc → ℝ) (b : Fin B) (x y : Loc) : ℝ :=
  L b y - L b x

lemma netValueGain_def {Loc : Type*} {B : ℕ} (L : Fin B → Loc → ℝ) :
    netValueGain L = fun b x y ↦ L b y - L b x := by rfl

@[simp]
lemma netValueGain_apply {Loc : Type*} {B : ℕ} (L : Fin B → Loc → ℝ) (b : Fin B) (x y : Loc) :
    netValueGain L b x y = L b y - L b x := by rfl

/-- For location-independent life costs `k_0`, `(L_b(y) - k_0(b)) - (L_b(x) - k_0(b))` equals
`netValueGain L b x y`. -/
theorem sub_const_cost_sub_eq_netValueGain {Loc : Type*} {B : ℕ}
    (L : Fin B → Loc → ℝ) (k₀ : Fin B → ℝ) (b : Fin B) (x y : Loc) :
    (L b y - k₀ b) - (L b x - k₀ b) = netValueGain L b x y := by
  simp [netValueGain_apply]

/-- If `x` is good for `β`, `y` is good for `b` under location-independent life costs `k₀`, and
`Δη_b(x, y) ≤ Δη_β(x, y)`, then `β` and `b` have equal net values at `y`. -/
theorem eq_sub_cost_of_isGoodLocation_of_netValueGain_le {Loc : Type*} {B : ℕ} [NeZero B]
    {L : Fin B → Loc → ℝ} {k₀ : Fin B → ℝ} {A : Set Loc} {β b : Fin B} {x y : Loc}
    (hx : IsGoodLocation L (fun c _ ↦ k₀ c) A β x)
    (hy : IsGoodLocation L (fun c _ ↦ k₀ c) A b y)
    (hgain : netValueGain L b x y ≤ netValueGain L β x y) :
    L β y - k₀ β = L b y - k₀ b := by
  have hx_le := ((isGoodLocation_iff_forall_le L (fun c _ ↦ k₀ c) A β x).mp hx).2 b
  have hy_le := ((isGoodLocation_iff_forall_le L (fun c _ ↦ k₀ c) A b y).mp hy).2 β
  rw [netValueGain_apply, netValueGain_apply] at hgain; linarith

/-- Under the hypotheses of `eq_sub_cost_of_isGoodLocation_of_netValueGain_le`, location `y` is
simultaneously a good location for commodity `β`. -/
theorem isGoodLocation_of_isGoodLocation_of_netValueGain_le {Loc : Type*} {B : ℕ} [NeZero B]
    {L : Fin B → Loc → ℝ} {k₀ : Fin B → ℝ} {A : Set Loc} {β b : Fin B} {x y : Loc}
    (hx : IsGoodLocation L (fun c _ ↦ k₀ c) A β x)
    (hy : IsGoodLocation L (fun c _ ↦ k₀ c) A b y)
    (hgain : netValueGain L b x y ≤ netValueGain L β x y) :
    IsGoodLocation L (fun c _ ↦ k₀ c) A β y :=
  ⟨hy.1, hy.2.trans (eq_sub_cost_of_isGoodLocation_of_netValueGain_le hx hy hgain).symm⟩

/-! ### Disproofs of the unguarded quantifier in the compiled Von Thünen statement -/

/-- If `Δη_b(x, y) ≤ Δη_β(x, y)` and `L_β(y) - k_0(β) ≠ L_b(y) - k_0(b)` hold unguardedly for
all `x, y ∈ A`, then `β` and `b` cannot both admit good locations in `A`. -/
theorem not_exists_both_good_of_forall_netValueGain_ge {Loc : Type*} {B : ℕ} [NeZero B]
    {L : Fin B → Loc → ℝ} {k₀ : Fin B → ℝ} {A : Set Loc} {β b : Fin B}
    (hTr : ∀ x ∈ A, ∀ y ∈ A, netValueGain L b x y ≤ netValueGain L β x y)
    (hLV : ∀ y ∈ A, L β y - k₀ β ≠ L b y - k₀ b) :
    ¬ ((∃ x, IsGoodLocation L (fun c _ ↦ k₀ c) A β x) ∧
      (∃ y, IsGoodLocation L (fun c _ ↦ k₀ c) A b y)) := by
  rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
  exact hLV y hy.1 (eq_sub_cost_of_isGoodLocation_of_netValueGain_le hx hy (hTr x hx.1 y hy.1))

/-- Explicit two-commodity planar economy on `A = {0, e_0} ⊆ EuclideanSpace ℝ (Fin 2)` around
market `x_m = 0` satisfying all positivity assumptions, `k_0(c) < L_c(x)` on `A`, and the
literal unguarded `∀ x, y ∈ A` gain and distinct-value conditions, yet violating both the
extended-real zone bound `lowerImpedanceENNReal ... 1 ≤ upperImpedanceENNReal ... 1` and the
real-valued separation `upperImpedanceBoundary ... 0 ≤ lowerImpedanceBoundary ... 1`. -/
theorem exists_landUse_counterexample_unguarded_zones :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let x_m : EuclideanSpace ℝ (Fin 2) := 0
    let A : Set (EuclideanSpace ℝ (Fin 2)) := {0, e₀}
    ∃ (yield : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ) (price : Fin 2 → ℝ)
      (prodCost : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ) (transCost : Fin 2 → ℝ → ℝ)
      (impedance : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ) (k₀ : Fin 2 → ℝ),
      let j : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ impedance x x_m
      let L : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ :=
        fun c x ↦ landValue (yield c) (price c) (prodCost c) (transCost c) impedance x x_m
      (∀ c x, 0 < yield c x) ∧ (∀ c, 0 < price c) ∧ (∀ c x, 0 < prodCost c x) ∧
      (∀ c d, 0 ≤ d → 0 < transCost c d) ∧ (∀ x y, 0 ≤ impedance x y) ∧ (∀ c, 0 < k₀ c) ∧
      (∀ c, ∀ x ∈ A, k₀ c < L c x) ∧
      (∀ x ∈ A, ∀ y ∈ A, netValueGain L 1 x y ≤ netValueGain L 0 x y) ∧
      (∀ y ∈ A, L 0 y - k₀ 0 ≠ L 1 y - k₀ 1) ∧
      lowerImpedanceENNReal L (fun c _ ↦ k₀ c) A j 1 = ∞ ∧
      upperImpedanceENNReal L (fun c _ ↦ k₀ c) A j 1 = 0 ∧
      ¬ (lowerImpedanceENNReal L (fun c _ ↦ k₀ c) A j 1 ≤
          upperImpedanceENNReal L (fun c _ ↦ k₀ c) A j 1) ∧
      ¬ (upperImpedanceBoundary L (fun c _ ↦ k₀ c) A j 0 ≤
          lowerImpedanceBoundary L (fun c _ ↦ k₀ c) A j 1) := by
  intro e₀ x_m A
  refine ⟨fun _ _ ↦ 1, ![10, 8], fun _ _ ↦ 1, fun _ d ↦ d + 1, fun x y ↦ ‖x - y‖, fun _ ↦ 1, ?_⟩
  intro j L
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hL (c : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) : L c x = ![8, 6] c - ‖x‖ := by
    fin_cases c <;> simp [L, landValue_apply, x_m] <;> ring
  have hnormA : ∀ x ∈ A, ‖x‖ ≤ 1 := by rintro x (rfl | rfl) <;> simp [he₀_norm]
  have hnot_good1 (x : EuclideanSpace ℝ (Fin 2)) : ¬ IsGoodLocation L (fun _ _ ↦ 1) A 1 x := by
    intro hx
    have hle := ((isGoodLocation_iff_forall_le L (fun _ _ ↦ 1) A 1 x).mp hx).2 0
    rw [hL, hL] at hle; simp at hle; linarith
  have hempty1 : IsEmpty {x // IsGoodLocation L (fun _ _ ↦ 1) A 1 x} :=
    ⟨fun x ↦ hnot_good1 x.1 x.2⟩
  have hlow1_enn : lowerImpedanceENNReal L (fun _ _ ↦ 1) A j 1 = ∞ := by
    simp [lowerImpedanceENNReal_def]
  have hupp1_enn : upperImpedanceENNReal L (fun _ _ ↦ 1) A j 1 = 0 := by
    simp [upperImpedanceENNReal_def]
  have hgood0_e₀ : IsGoodLocation L (fun _ _ ↦ 1) A 0 e₀ := by
    refine (isGoodLocation_iff_forall_le _ _ _ _ _).mpr ⟨Or.inr rfl, fun β ↦ ?_⟩
    rw [hL, hL]; fin_cases β <;> simp; linarith
  have hbdd0 : BddAbove (goodImpedanceSet L (fun _ _ ↦ 1) A j 0) :=
    ⟨1, by rintro r ⟨x, hx, rfl⟩; simpa [j, x_m] using hnormA x hx.1⟩
  have hupp0_ge : 1 ≤ upperImpedanceBoundary L (fun _ _ ↦ 1) A j 0 := by
    rw [upperImpedanceBoundary_def]
    exact le_csSup hbdd0 ⟨e₀, hgood0_e₀, by simp [j, x_m, he₀_norm]⟩
  have hlow1_real : lowerImpedanceBoundary L (fun _ _ ↦ 1) A j 1 = 0 := by
    have hset : goodImpedanceSet L (fun _ _ ↦ 1) A j 1 = ∅ := by
      ext r; simp only [mem_goodImpedanceSet_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨x, hx, _⟩; exact hnot_good1 x hx
    simp [lowerImpedanceBoundary_def, hset]
  refine ⟨fun _ _ ↦ zero_lt_one, fun c ↦ by fin_cases c <;> norm_num, fun _ _ ↦ zero_lt_one,
    fun _ d hd ↦ by linarith, fun x y ↦ norm_nonneg (x - y), fun _ ↦ zero_lt_one,
    fun c x hx ↦ ?_, fun x _ y _ ↦ ?_, fun y _ ↦ ?_, hlow1_enn, hupp1_enn,
    by simp [hlow1_enn, hupp1_enn], by linarith⟩
  · have hx_le := hnormA x hx; rw [hL]; fin_cases c <;> simp <;> linarith
  · simp [netValueGain_apply, hL]
  · rw [hL, hL]; simp

/-! ### Sharp repaired Von Thünen disjoint and ordered impedance-zone theorems -/

/-- Repaired J.H. von Thünen disjoint-impedance-zones theorem: if life costs `k₀` do not depend
on location, commodity `β` has at least as large a net-value gain as `b` whenever moving to a
strictly lower-impedance location (`j(y) < j(x)`), `β` and `b` never tie on `A`, and both have
nonempty bounded-above good-location impedance sets, then `\underline{r}_β ≤ \overline{r}_β ≤
\underline{r}_b ≤ \overline{r}_b`. -/
theorem vonThunen_disjoint_impedance_zones {Loc : Type*} {B : ℕ} [NeZero B]
    (L : Fin B → Loc → ℝ) (k₀ : Fin B → ℝ) (A : Set Loc) (j : Loc → ℝ) {β b : Fin B}
    (hTr : ∀ x ∈ A, ∀ y ∈ A, j y < j x → netValueGain L b x y ≤ netValueGain L β x y)
    (hLV : ∀ y ∈ A, L β y - k₀ β ≠ L b y - k₀ b)
    (hβ : ∃ x, IsGoodLocation L (fun c _ ↦ k₀ c) A β x)
    (hb : ∃ y, IsGoodLocation L (fun c _ ↦ k₀ c) A b y)
    (hj : ∀ x ∈ A, 0 ≤ j x)
    (hbddβ : BddAbove (goodImpedanceSet L (fun c _ ↦ k₀ c) A j β))
    (hbddb : BddAbove (goodImpedanceSet L (fun c _ ↦ k₀ c) A j b)) :
    lowerImpedanceBoundary L (fun c _ ↦ k₀ c) A j β ≤
        upperImpedanceBoundary L (fun c _ ↦ k₀ c) A j β ∧
      upperImpedanceBoundary L (fun c _ ↦ k₀ c) A j β ≤
        lowerImpedanceBoundary L (fun c _ ↦ k₀ c) A j b ∧
      lowerImpedanceBoundary L (fun c _ ↦ k₀ c) A j b ≤
        upperImpedanceBoundary L (fun c _ ↦ k₀ c) A j b := by
  obtain ⟨x₀, hx₀⟩ := hβ; obtain ⟨y₀, hy₀⟩ := hb
  have hzβ := mem_impedanceZone_of_isGoodLocation hx₀ hj hbddβ
  have hzb := mem_impedanceZone_of_isGoodLocation hy₀ hj hbddb
  refine ⟨by linarith, ?_, by linarith⟩
  by_contra! hlt
  rw [lowerImpedanceBoundary_def, upperImpedanceBoundary_def] at hlt
  have hneβ : (goodImpedanceSet L (fun c _ ↦ k₀ c) A j β).Nonempty := ⟨j x₀, x₀, hx₀, rfl⟩
  have hneb : (goodImpedanceSet L (fun c _ ↦ k₀ c) A j b).Nonempty := ⟨j y₀, y₀, hy₀, rfl⟩
  obtain ⟨rx, ⟨x, hx, rfl⟩, hrx⟩ := exists_lt_of_lt_csSup hneβ hlt
  have hex_y : ∃ ry ∈ goodImpedanceSet L (fun c _ ↦ k₀ c) A j b, ry < j x := by
    by_contra! hge; exact absurd (le_csInf hneb hge) (not_le_of_gt hrx)
  obtain ⟨ry, ⟨y, hy, rfl⟩, hjyx⟩ := hex_y
  exact hLV y hy.1
    (eq_sub_cost_of_isGoodLocation_of_netValueGain_le hx hy (hTr x hx.1 y hy.1 hjyx))

/-- Extended-real formulation of `vonThunen_disjoint_impedance_zones` in `ℝ≥0∞`, valid even
when good-location impedance sets are unbounded above. -/
theorem vonThunen_disjoint_impedance_zones_ennreal {Loc : Type*} {B : ℕ} [NeZero B]
    (L : Fin B → Loc → ℝ) (k₀ : Fin B → ℝ) (A : Set Loc) (j : Loc → ℝ) {β b : Fin B}
    (hTr : ∀ x ∈ A, ∀ y ∈ A, j y < j x → netValueGain L b x y ≤ netValueGain L β x y)
    (hLV : ∀ y ∈ A, L β y - k₀ β ≠ L b y - k₀ b)
    (hβ : ∃ x, IsGoodLocation L (fun c _ ↦ k₀ c) A β x)
    (hb : ∃ y, IsGoodLocation L (fun c _ ↦ k₀ c) A b y)
    (hj : ∀ x ∈ A, 0 ≤ j x) :
    lowerImpedanceENNReal L (fun c _ ↦ k₀ c) A j β ≤
        upperImpedanceENNReal L (fun c _ ↦ k₀ c) A j β ∧
      upperImpedanceENNReal L (fun c _ ↦ k₀ c) A j β ≤
        lowerImpedanceENNReal L (fun c _ ↦ k₀ c) A j b ∧
      lowerImpedanceENNReal L (fun c _ ↦ k₀ c) A j b ≤
        upperImpedanceENNReal L (fun c _ ↦ k₀ c) A j b := by
  obtain ⟨x₀, hx₀⟩ := hβ
  obtain ⟨y₀, hy₀⟩ := hb
  simp only [lowerImpedanceENNReal_def, upperImpedanceENNReal_def]
  let pβ : {x // IsGoodLocation L (fun c _ ↦ k₀ c) A β x} := ⟨x₀, hx₀⟩
  let pb : {x // IsGoodLocation L (fun c _ ↦ k₀ c) A b x} := ⟨y₀, hy₀⟩
  refine ⟨(iInf_le _ pβ).trans (le_iSup (fun z ↦ ENNReal.ofReal (j z.1)) pβ),
    iSup_le fun ⟨x, hx⟩ ↦ le_iInf fun ⟨y, hy⟩ ↦ ?_,
    (iInf_le _ pb).trans (le_iSup (fun z ↦ ENNReal.ofReal (j z.1)) pb)⟩
  by_contra! hlt
  have hjyx : j y < j x :=
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (hj y hy.1)).mp hlt
  exact hLV y hy.1
    (eq_sub_cost_of_isGoodLocation_of_netValueGain_le hx hy (hTr x hx.1 y hy.1 hjyx))

/-- Multi-commodity concentric ordering theorem: if every commodity `b : Fin B` has a nonempty
bounded-above good-location impedance set and every distinct pair of commodities has distinct net
values on `A` and comparable closer-location net-value gains, then there exists a permutation
`σ : Equiv.Perm (Fin B)` ordering all `B` impedance zones monotonically from innermost to
outermost. -/
theorem vonThunen_ordered_impedance_zones {Loc : Type*} {B : ℕ} [NeZero B]
    (L : Fin B → Loc → ℝ) (k₀ : Fin B → ℝ) (A : Set Loc) (j : Loc → ℝ)
    (hne : ∀ b : Fin B, ∃ x, IsGoodLocation L (fun c _ ↦ k₀ c) A b x) (hj : ∀ x ∈ A, 0 ≤ j x)
    (hbdd : ∀ b : Fin B, BddAbove (goodImpedanceSet L (fun c _ ↦ k₀ c) A j b))
    (hLV : ∀ b β : Fin B, b ≠ β → ∀ y ∈ A, L β y - k₀ β ≠ L b y - k₀ b)
    (hTr : ∀ b β : Fin B, b ≠ β →
      (∀ x ∈ A, ∀ y ∈ A, j y < j x → netValueGain L b x y ≤ netValueGain L β x y) ∨
      (∀ x ∈ A, ∀ y ∈ A, j y < j x → netValueGain L β x y ≤ netValueGain L b x y)) :
    ∃ σ : Equiv.Perm (Fin B),
      (∀ i : Fin B,
        lowerImpedanceBoundary L (fun c _ ↦ k₀ c) A j (σ i) ≤
          upperImpedanceBoundary L (fun c _ ↦ k₀ c) A j (σ i)) ∧
      (∀ i k : Fin B, i < k →
        upperImpedanceBoundary L (fun c _ ↦ k₀ c) A j (σ i) ≤
          lowerImpedanceBoundary L (fun c _ ↦ k₀ c) A j (σ k)) := by
  let f : Fin B → ℝ := fun c ↦
    lowerImpedanceBoundary L (fun c _ ↦ k₀ c) A j c +
      upperImpedanceBoundary L (fun c _ ↦ k₀ c) A j c
  let σ : Equiv.Perm (Fin B) := Tuple.sort f
  have hzone (c : Fin B) :
      lowerImpedanceBoundary L (fun c _ ↦ k₀ c) A j c ≤
        upperImpedanceBoundary L (fun c _ ↦ k₀ c) A j c := by
    obtain ⟨x, hx⟩ := hne c
    have hz := mem_impedanceZone_of_isGoodLocation hx hj (hbdd c); linarith
  refine ⟨σ, fun i ↦ hzone (σ i), fun i k hik ↦ ?_⟩
  have hneq : σ k ≠ σ i := σ.injective.ne hik.ne'
  have hmono : f (σ i) ≤ f (σ k) := Tuple.monotone_sort f hik.le
  rcases hTr (σ k) (σ i) hneq with h1 | h2
  · exact (vonThunen_disjoint_impedance_zones L k₀ A j h1 (hLV (σ k) (σ i) hneq)
      (hne (σ i)) (hne (σ k)) hj (hbdd (σ i)) (hbdd (σ k))).2.1
  · have hrev := (vonThunen_disjoint_impedance_zones L k₀ A j h2 (hLV (σ i) (σ k) hneq.symm)
      (hne (σ k)) (hne (σ i)) hj (hbdd (σ k)) (hbdd (σ i))).2.1
    have hzi := hzone (σ i); have hzk := hzone (σ k); dsimp [f] at hmono; linarith

/-! ### Three-ring planar land-use benchmark -/

/-- Concrete three-commodity (`B = 3`) planar economy on concentric annular regions in
`EuclideanSpace ℝ (Fin 2)` around `x_m = 0` with linear transport costs `F_b(d) = f_b * d + f₀`,
jointly satisfying all positivity assumptions, all hypotheses of
`vonThunen_ordered_impedance_zones`, and strictly non-degenerate ordered concentric zones
`\underline{r}_b < \overline{r}_b` for all three commodities. -/
theorem exists_three_ring_vonThunen_benchmark :
    ∃ (A : Set (EuclideanSpace ℝ (Fin 2))) (x_m : EuclideanSpace ℝ (Fin 2))
      (yield : Fin 3 → EuclideanSpace ℝ (Fin 2) → ℝ) (price : Fin 3 → ℝ)
      (prodCost : Fin 3 → EuclideanSpace ℝ (Fin 2) → ℝ) (f : Fin 3 → ℝ) (f₀ : ℝ)
      (impedance : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ) (k₀ : Fin 3 → ℝ),
      let transCost : Fin 3 → ℝ → ℝ := fun b d ↦ f b * d + f₀
      let j : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ impedance x x_m
      let L : Fin 3 → EuclideanSpace ℝ (Fin 2) → ℝ :=
        fun b x ↦ landValue (yield b) (price b) (prodCost b) (transCost b) impedance x x_m
      (∀ b x, 0 < yield b x) ∧ (∀ b, 0 < price b) ∧ (∀ b x, 0 < prodCost b x) ∧
      (∀ b, 0 < f b) ∧ 0 < f₀ ∧ (∀ x y, 0 ≤ impedance x y) ∧ (∀ b, 0 < k₀ b) ∧
      (∀ b, ∀ x ∈ A, k₀ b < L b x) ∧
      (∀ b : Fin 3, ∃ x, IsGoodLocation L (fun c _ ↦ k₀ c) A b x) ∧
      (∀ b : Fin 3, BddAbove (goodImpedanceSet L (fun c _ ↦ k₀ c) A j b)) ∧
      (∀ b β : Fin 3, b ≠ β → ∀ y ∈ A, L β y - k₀ β ≠ L b y - k₀ b) ∧
      (∀ b β : Fin 3, b ≠ β →
        (∀ x ∈ A, ∀ y ∈ A, j y < j x → netValueGain L b x y ≤ netValueGain L β x y) ∨
        (∀ x ∈ A, ∀ y ∈ A, j y < j x → netValueGain L β x y ≤ netValueGain L b x y)) ∧
      (∀ b : Fin 3,
        lowerImpedanceBoundary L (fun c _ ↦ k₀ c) A j b <
          upperImpedanceBoundary L (fun c _ ↦ k₀ c) A j b) ∧
      (∀ i k : Fin 3, i < k →
        upperImpedanceBoundary L (fun c _ ↦ k₀ c) A j i ≤
          lowerImpedanceBoundary L (fun c _ ↦ k₀ c) A j k) := by
  let lo : Fin 3 → ℝ := ![0, 4, 7]
  let hi : Fin 3 → ℝ := ![1, 5, 8]
  let A : Set (EuclideanSpace ℝ (Fin 2)) := {x | ∃ b : Fin 3, ‖x‖ ∈ Set.Icc (lo b) (hi b)}
  let pt : ℝ → EuclideanSpace ℝ (Fin 2) := fun r ↦ EuclideanSpace.single 0 r
  refine ⟨A, 0, fun _ _ ↦ 1, ![63, 59, 53], fun _ _ ↦ 1, ![4, 2, 1], 1,
    fun x y ↦ ‖x - y‖, fun _ ↦ 1, ?_⟩
  intro transCost j L
  have hpt_norm (r : ℝ) (hr : 0 ≤ r) : ‖pt r‖ = r := by simp [pt, abs_of_nonneg hr]
  have hL (b : Fin 3) (x : EuclideanSpace ℝ (Fin 2)) :
      L b x = ![61, 57, 51] b - ![4, 2, 1] b * ‖x‖ := by
    fin_cases b <;> simp [L, landValue_apply, transCost] <;> ring
  have hnorm_le : ∀ x ∈ A, ‖x‖ ≤ 8 := by
    rintro x ⟨c, _, hc⟩; fin_cases c <;> simp [hi] at hc <;> linarith
  have hj_nonneg : ∀ z ∈ A, 0 ≤ j z := fun z _ ↦ by simp [j]
  have hbdd (b : Fin 3) : BddAbove (goodImpedanceSet L (fun _ _ ↦ 1) A j b) :=
    ⟨8, by rintro r ⟨x, hx, rfl⟩; simpa [j] using hnorm_le x hx.1⟩
  have hgood (b : Fin 3) {x} (hx : ‖x‖ ∈ Set.Icc (lo b) (hi b)) :
      IsGoodLocation L (fun _ _ ↦ 1) A b x := by
    rcases hx with ⟨h0, h1⟩
    refine (isGoodLocation_iff_forall_le _ _ _ _ _).mpr ⟨⟨b, h0, h1⟩, fun β ↦ ?_⟩
    rw [hL, hL]; fin_cases b <;> fin_cases β <;> simp [lo, hi] at h0 h1 ⊢ <;> linarith
  have hmem (b : Fin 3) :
      ‖pt (lo b)‖ ∈ Set.Icc (lo b) (hi b) ∧ ‖pt (hi b)‖ ∈ Set.Icc (lo b) (hi b) := by
    fin_cases b <;> constructor <;>
      (rw [hpt_norm _ (by norm_num [lo, hi])]; constructor <;> norm_num [lo, hi])
  have hne (b : Fin 3) : ∃ x, IsGoodLocation L (fun _ _ ↦ 1) A b x :=
    ⟨pt (lo b), hgood b (hmem b).1⟩
  have hLV : ∀ b β : Fin 3, b ≠ β → ∀ y ∈ A, L β y - 1 ≠ L b y - 1 := by
    rintro b β hne_b y ⟨c, hy0, hy1⟩
    rw [hL, hL]
    fin_cases c <;> fin_cases b <;> fin_cases β <;>
      simp [lo, hi] at hne_b hy0 hy1 ⊢ <;> linarith
  have hTr_ord : ∀ b β : Fin 3, β < b →
      ∀ x ∈ A, ∀ y ∈ A, j y < j x → netValueGain L b x y ≤ netValueGain L β x y := by
    intro b β hlt x _ y _ hjyx
    have hnyx : ‖y‖ < ‖x‖ := by simpa [j] using hjyx
    rw [netValueGain_apply, netValueGain_apply, hL, hL, hL, hL]
    fin_cases β <;> fin_cases b <;> simp at hlt ⊢ <;> linarith
  have hTr : ∀ b β : Fin 3, b ≠ β →
      (∀ x ∈ A, ∀ y ∈ A, j y < j x → netValueGain L b x y ≤ netValueGain L β x y) ∨
      (∀ x ∈ A, ∀ y ∈ A, j y < j x → netValueGain L β x y ≤ netValueGain L b x y) :=
    fun b β hne_b ↦ (lt_or_gt_of_ne hne_b).imp (hTr_ord β b) (hTr_ord b β) |> Or.symm
  have hstrict (b : Fin 3) :
      lowerImpedanceBoundary L (fun _ _ ↦ 1) A j b <
        upperImpedanceBoundary L (fun _ _ ↦ 1) A j b := by
    refine lowerImpedanceBoundary_lt_upper_of_ne (hgood b (hmem b).1)
      (hgood b (hmem b).2) ?_ hj_nonneg (hbdd b)
    fin_cases b <;> (simp only [j, sub_zero]; rw [hpt_norm _ (by norm_num [lo, hi]),
      hpt_norm _ (by norm_num [lo, hi])]; norm_num [lo, hi])
  refine ⟨fun _ _ ↦ zero_lt_one, fun b ↦ by fin_cases b <;> norm_num, fun _ _ ↦ zero_lt_one,
    fun b ↦ by fin_cases b <;> norm_num, zero_lt_one, fun x y ↦ norm_nonneg (x - y),
    fun _ ↦ zero_lt_one, fun b x hx ↦ ?_, hne, hbdd, hLV, hTr, hstrict, fun i k hik ↦ ?_⟩
  · have hx8 := hnorm_le x hx; rw [hL]; fin_cases b <;> simp <;> linarith
  · exact (vonThunen_disjoint_impedance_zones L (fun _ ↦ 1) A j (hTr_ord k i hik)
      (hLV k i hik.ne') (hne i) (hne k) hj_nonneg (hbdd i) (hbdd k)).2.1

end Papers.arxiv_2407_02181
