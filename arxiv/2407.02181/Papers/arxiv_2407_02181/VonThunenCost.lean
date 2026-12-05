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

public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_2407_02181.EvolutionPrinciple
public import Papers.arxiv_2407_02181.VonThunenZones

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FinCases

/-!
# Von Thünen Cost Minimization and Configuration Characterization

This module formalizes the cost-minimization side of the generalized Von Thünen economy and
interaction-space model from Paolo Giordano, *A mathematical definition of complex adaptive system
as interaction space* (`arXiv:2407.02181v1`), under standard Lean axioms. It covers the economy
configuration space and its eight-way rent-value-ideal inequality partition, unit tenant costs and
renter profit losses with baseline threshold bounds, expected costs and losses under positive
probability distributions and their unification-force bridges, the dominated two-location economy
without von Thünen placements or minimizers, the equivalence between simultaneous cost/loss
minimization and von Thünen placements, injective good-location existence characterizations, the
real-estate tax model, and a four-company planar benchmark economy.

## Main declarations

- `Papers.arxiv_2407_02181.EconomyPlacement`, `Papers.arxiv_2407_02181.CompanyIndex`,
  `Papers.arxiv_2407_02181.IsEconomyRentOrder`, `Papers.arxiv_2407_02181.economySpace`,
  `Papers.arxiv_2407_02181.IsVonThunenPlacement`: placements, eight-way rent order, economy
  configuration space, and von Thünen placements.
- `Papers.arxiv_2407_02181.tenantUnitCost`, `Papers.arxiv_2407_02181.renterCommodityLoss`,
  `Papers.arxiv_2407_02181.renterMarketLoss`, `Papers.arxiv_2407_02181.expectedTenantCost`,
  `Papers.arxiv_2407_02181.expectedRenterCommodityLoss`,
  `Papers.arxiv_2407_02181.expectedRenterMarketLoss`: unit and expected tenant costs and renter
  profit losses with baseline threshold and unification-force characterizations.
- `Papers.arxiv_2407_02181.no_vonThunenPlacement_two_loc_dominated`,
  `Papers.arxiv_2407_02181.minimizes_costs_iff_isVonThunenPlacement`,
  `Papers.arxiv_2407_02181.exists_isVonThunenPlacement_iff`,
  `Papers.arxiv_2407_02181.exists_isVonThunenPlacement_of_goodLocations`: dominated
  counterexample, simultaneous minimizer characterization, and existence criteria.
- `Papers.arxiv_2407_02181.renterTaxCost`, `Papers.arxiv_2407_02181.expectedRenterTaxCost`,
  `Papers.arxiv_2407_02181.minimizes_tenant_and_tax_costs_iff`,
  `Papers.arxiv_2407_02181.exists_multiCompany_vonThunen_cost_benchmark`: real-estate tax cost
  minimization and multi-company planar benchmark.

## Source correspondence

- `IS_cas.tex` (`arXiv:2407.02181v1`), Section 7.2.1: `EconomyPlacement`, `CompanyIndex`,
  `IsEconomyRentOrder`,
  `isEconomyRentOrder_iff_true`, `isEconomyRentOrder_vonThunen_iff_not_strict`, `economySpace`,
  `mem_economySpace_iff`, `IsVonThunenPlacement`.
- `IS_cas.tex` (`arXiv:2407.02181v1`), Section 7.2.1: `tenantUnitCost`,
  `renterCommodityLoss`, `renterMarketLoss`, `expectedTenantCost`, `expectedRenterCommodityLoss`,
  `expectedRenterMarketLoss`, `neg_expectedTenantCost_eq_unificationForceReal`,
  `le_expectedTenantCost`, `expectedTenantCost_eq_iff`, `expectedTenantCost_eq_iff_le`.
- `IS_cas.tex` (`arXiv:2407.02181v1`), Section 7.2.1:
  `no_vonThunenPlacement_two_loc_dominated`, `minimizes_costs_iff_isVonThunenPlacement`,
  `exists_isVonThunenPlacement_iff`, `exists_isVonThunenPlacement_of_goodLocations`,
  `renterTaxCost`, `expectedRenterTaxCost`, `minimizes_tenant_and_tax_costs_iff`,
  `exists_multiCompany_vonThunen_cost_benchmark`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_02181

open MeasureTheory ProbabilityTheory

/-! ### Economy configuration space and eight-way rent-value-ideal ordering -/

/-- Placement `(x, r)` of an economy with `B` commodities and company counts `n : Fin B → ℕ` on
`Loc`, assigning locations `p.1 b a : Loc` and applied rents `p.2 b a : ℝ`. -/
abbrev EconomyPlacement (Loc : Type*) {B : ℕ} (n : Fin B → ℕ) : Type _ :=
  (∀ b : Fin B, Fin (n b) → Loc) × (∀ b : Fin B, Fin (n b) → ℝ)

/-- Index `(b, a)` of company `a : Fin (n b)` producing commodity `b : Fin B`. -/
abbrev CompanyIndex {B : ℕ} (n : Fin B → ℕ) : Type := Σ b : Fin B, Fin (n b)

section EconomySpace

variable {Loc : Type*} {B : ℕ} [NeZero B] (L k : Fin B → Loc → ℝ)

/-- Eight-way admissible ordering among applied rent `r`, net land value `L b loc - k b loc`, and
ideal rent `idealRent L k loc`. -/
def IsEconomyRentOrder (b : Fin B) (loc : Loc) (r : ℝ) : Prop :=
  let v := L b loc - k b loc
  let R := idealRent L k loc
  (r = v ∧ v = R) ∨ (r = v ∧ v < R) ∨ (r < v ∧ v = R) ∨ (r < v ∧ v < R) ∨
  (v < r ∧ v = R) ∨ (r = R ∧ v < R) ∨ (R < r ∧ v < R) ∨ (r < R ∧ v < r)

lemma isEconomyRentOrder_def (b : Fin B) (loc : Loc) (r : ℝ) :
    IsEconomyRentOrder L k b loc r = (let v := L b loc - k b loc; let R := idealRent L k loc
      (r = v ∧ v = R) ∨ (r = v ∧ v < R) ∨ (r < v ∧ v = R) ∨ (r < v ∧ v < R) ∨
      (v < r ∧ v = R) ∨ (r = R ∧ v < R) ∨ (R < r ∧ v < R) ∨ (r < R ∧ v < r)) := by rfl

/-- Because `L b loc - k b loc ≤ idealRent L k loc`, every real rent `r` satisfies one of the
eight rent-value-ideal ordering branches. -/
theorem isEconomyRentOrder_iff_true (b : Fin B) (loc : Loc) (r : ℝ) :
    IsEconomyRentOrder L k b loc r ↔ True := by
  simp only [iff_true, isEconomyRentOrder_def]
  rcases lt_or_eq_of_le (sub_le_idealRent L k b loc) with hvR | hvR
  · rcases lt_trichotomy r (L b loc - k b loc) with hrv | rfl | hvr
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hrv, hvR⟩)))
    · exact Or.inr (Or.inl ⟨rfl, hvR⟩)
    · rcases lt_trichotomy r (idealRent L k loc) with hrR | rfl | hRr
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hrR, hvr⟩))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hvR⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hRr, hvR⟩))))))
  · rcases lt_trichotomy r (L b loc - k b loc) with hrv | rfl | hvr
    · exact Or.inr (Or.inr (Or.inl ⟨hrv, hvR⟩))
    · exact Or.inl ⟨rfl, hvR⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hvr, hvR⟩))))

/-- The von Thünen equality holds if and only if none of the three strict cost/loss inequalities
holds. -/
theorem isEconomyRentOrder_vonThunen_iff_not_strict (b : Fin B) (loc : Loc) (r : ℝ) :
    (r = L b loc - k b loc ∧ L b loc - k b loc = idealRent L k loc) ↔
      ¬ (L b loc - k b loc < r ∨ r < L b loc - k b loc ∨ r < idealRent L k loc) := by
  have hvR := sub_le_idealRent L k b loc
  refine ⟨fun ⟨hre, hR⟩ ↦ by rw [hre, ← hR]; simp, fun h ↦ ?_⟩
  push Not at h
  have hre : r = L b loc - k b loc := le_antisymm h.1 h.2.1
  exact ⟨hre, le_antisymm hvR (hre ▸ h.2.2)⟩

/-- Configuration space `M` of placements `(x, r)` with locations in `A`, distinct locations per
commodity sector, and admissible rent-value-ideal ordering. -/
def economySpace (A : Set Loc) (n : Fin B → ℕ) : Set (EconomyPlacement Loc n) :=
  {p | (∀ b a, p.1 b a ∈ A) ∧ (∀ b, Function.Injective (p.1 b)) ∧
    (∀ b a, IsEconomyRentOrder L k b (p.1 b a) (p.2 b a))}

lemma economySpace_def (A : Set Loc) (n : Fin B → ℕ) :
    economySpace L k A n = {p | (∀ b a, p.1 b a ∈ A) ∧ (∀ b, Function.Injective (p.1 b)) ∧
      (∀ b a, IsEconomyRentOrder L k b (p.1 b a) (p.2 b a))} := by rfl

/-- Membership in `economySpace` reduces to locations in `A` and sector-wise injectivity. -/
@[simp]
theorem mem_economySpace_iff (A : Set Loc) (n : Fin B → ℕ) (p : EconomyPlacement Loc n) :
    p ∈ economySpace L k A n ↔ (∀ b a, p.1 b a ∈ A) ∧ (∀ b, Function.Injective (p.1 b)) := by
  simp [economySpace_def, isEconomyRentOrder_iff_true]

/-- A placement `p = (x, r)` is a von Thünen placement if every company's rent equals both its
commodity's net land value and the ideal rent at its location. -/
def IsVonThunenPlacement {n : Fin B → ℕ} (p : EconomyPlacement Loc n) : Prop :=
  ∀ b a, p.2 b a = L b (p.1 b a) - k b (p.1 b a) ∧
    L b (p.1 b a) - k b (p.1 b a) = idealRent L k (p.1 b a)

lemma isVonThunenPlacement_def {n : Fin B → ℕ} (p : EconomyPlacement Loc n) :
    IsVonThunenPlacement L k p = (∀ b a, p.2 b a = L b (p.1 b a) - k b (p.1 b a) ∧
      L b (p.1 b a) - k b (p.1 b a) = idealRent L k (p.1 b a)) := by rfl

@[simp]
lemma isVonThunenPlacement_iff {n : Fin B → ℕ} (p : EconomyPlacement Loc n) :
    IsVonThunenPlacement L k p ↔ ∀ b a, p.2 b a = L b (p.1 b a) - k b (p.1 b a) ∧
      L b (p.1 b a) - k b (p.1 b a) = idealRent L k (p.1 b a) := by rfl

end EconomySpace

/-! ### Unit tenant cost and renter profit losses -/

section UnitCosts

variable {Loc : Type*} {B : ℕ} (L k : Fin B → Loc → ℝ)

/-- Unit cost `c_t(loc, r)` paid by a tenant producing commodity `b` at `loc` under rent `r`. -/
noncomputable def tenantUnitCost (c0t : ℝ) (b : Fin B) (loc : Loc) (r : ℝ) : ℝ :=
  if L b loc - k b loc < r then r - (L b loc - k b loc) else c0t

lemma tenantUnitCost_def (c0t : ℝ) : tenantUnitCost L k c0t =
    fun b loc r ↦ if L b loc - k b loc < r then r - (L b loc - k b loc) else c0t := by rfl

@[simp]
lemma tenantUnitCost_apply (c0t : ℝ) (b : Fin B) (loc : Loc) (r : ℝ) :
    tenantUnitCost L k c0t b loc r =
      if L b loc - k b loc < r then r - (L b loc - k b loc) else c0t := by rfl

/-- Under the small-baseline condition for `c0t`, `tenantUnitCost` is at least `c0t`. -/
theorem le_tenantUnitCost (c0t : ℝ) (b : Fin B) (loc : Loc) (r : ℝ)
    (hc0 : L b loc - k b loc < r → c0t < tenantUnitCost L k c0t b loc r) :
    c0t ≤ tenantUnitCost L k c0t b loc r :=
  (lt_or_ge (L b loc - k b loc) r).elim (fun h ↦ (hc0 h).le) fun h ↦ by simp [not_lt.mpr h]

/-- Under the small-baseline condition, `tenantUnitCost = c0t` iff `r ≤ L b loc - k b loc`. -/
theorem tenantUnitCost_eq_iff (c0t : ℝ) (b : Fin B) (loc : Loc) (r : ℝ)
    (hc0 : L b loc - k b loc < r → c0t < tenantUnitCost L k c0t b loc r) :
    tenantUnitCost L k c0t b loc r = c0t ↔ r ≤ L b loc - k b loc :=
  ⟨fun heq ↦ by by_contra hlt; exact (hc0 (not_le.mp hlt)).ne' heq, fun hle ↦ by
    simp [not_lt.mpr hle]⟩

/-- When `c0t = 0`, the small-baseline condition for `tenantUnitCost` holds unconditionally. -/
theorem zero_lt_tenantUnitCost_of_lt (b : Fin B) (loc : Loc) (r : ℝ)
    (hr : L b loc - k b loc < r) : 0 < tenantUnitCost L k 0 b loc r := by
  simp [hr, sub_pos.mpr hr]

/-- Unit profit loss `l_r^1(loc, r)` of the renter at `loc` for commodity `b` under rent `r`. -/
noncomputable def renterCommodityLoss (l1r : ℝ) (b : Fin B) (loc : Loc) (r : ℝ) : ℝ :=
  if r < L b loc - k b loc then (L b loc - k b loc) - r else l1r

lemma renterCommodityLoss_def (l1r : ℝ) : renterCommodityLoss L k l1r =
    fun b loc r ↦ if r < L b loc - k b loc then (L b loc - k b loc) - r else l1r := by rfl

@[simp]
lemma renterCommodityLoss_apply (l1r : ℝ) (b : Fin B) (loc : Loc) (r : ℝ) :
    renterCommodityLoss L k l1r b loc r =
      if r < L b loc - k b loc then (L b loc - k b loc) - r else l1r := by rfl

/-- Under the small-baseline condition for `l1r`, `renterCommodityLoss` is at least `l1r`. -/
theorem le_renterCommodityLoss (l1r : ℝ) (b : Fin B) (loc : Loc) (r : ℝ)
    (hl1 : r < L b loc - k b loc → l1r < renterCommodityLoss L k l1r b loc r) :
    l1r ≤ renterCommodityLoss L k l1r b loc r :=
  (lt_or_ge r (L b loc - k b loc)).elim (fun h ↦ (hl1 h).le) fun h ↦ by simp [not_lt.mpr h]

/-- Under the baseline condition, `renterCommodityLoss = l1r` iff `L b loc - k b loc ≤ r`. -/
theorem renterCommodityLoss_eq_iff (l1r : ℝ) (b : Fin B) (loc : Loc) (r : ℝ)
    (hl1 : r < L b loc - k b loc → l1r < renterCommodityLoss L k l1r b loc r) :
    renterCommodityLoss L k l1r b loc r = l1r ↔ L b loc - k b loc ≤ r :=
  ⟨fun heq ↦ by by_contra hlt; exact (hl1 (not_le.mp hlt)).ne' heq, fun hle ↦ by
    simp [not_lt.mpr hle]⟩

/-- When `l1r = 0`, the baseline condition for `renterCommodityLoss` holds unconditionally. -/
theorem zero_lt_renterCommodityLoss_of_lt (b : Fin B) (loc : Loc) (r : ℝ)
    (hr : r < L b loc - k b loc) : 0 < renterCommodityLoss L k 0 b loc r := by
  simp [hr, sub_pos.mpr hr]

/-- Unit profit loss `l_r^2(loc, r)` of the renter at `loc` relative to the ideal rent. -/
noncomputable def renterMarketLoss [NeZero B] (l2r : ℝ) (loc : Loc) (r : ℝ) : ℝ :=
  if r < idealRent L k loc then idealRent L k loc - r else l2r

lemma renterMarketLoss_def [NeZero B] (l2r : ℝ) : renterMarketLoss L k l2r =
    fun loc r ↦ if r < idealRent L k loc then idealRent L k loc - r else l2r := by rfl

@[simp]
lemma renterMarketLoss_apply [NeZero B] (l2r : ℝ) (loc : Loc) (r : ℝ) :
    renterMarketLoss L k l2r loc r =
      if r < idealRent L k loc then idealRent L k loc - r else l2r := by rfl

/-- Under the small-baseline condition for `l2r`, `renterMarketLoss` is at least `l2r`. -/
theorem le_renterMarketLoss [NeZero B] (l2r : ℝ) (loc : Loc) (r : ℝ)
    (hl2 : r < idealRent L k loc → l2r < renterMarketLoss L k l2r loc r) :
    l2r ≤ renterMarketLoss L k l2r loc r :=
  (lt_or_ge r (idealRent L k loc)).elim (fun h ↦ (hl2 h).le) fun h ↦ by simp [not_lt.mpr h]

/-- Under the small-baseline condition, `renterMarketLoss = l2r` iff `idealRent L k loc ≤ r`. -/
theorem renterMarketLoss_eq_iff [NeZero B] (l2r : ℝ) (loc : Loc) (r : ℝ)
    (hl2 : r < idealRent L k loc → l2r < renterMarketLoss L k l2r loc r) :
    renterMarketLoss L k l2r loc r = l2r ↔ idealRent L k loc ≤ r :=
  ⟨fun heq ↦ by by_contra hlt; exact (hl2 (not_le.mp hlt)).ne' heq, fun hle ↦ by
    simp [not_lt.mpr hle]⟩

/-- When `l2r = 0`, the small-baseline condition for `renterMarketLoss` holds unconditionally. -/
theorem zero_lt_renterMarketLoss_of_lt [NeZero B] (loc : Loc) (r : ℝ)
    (hr : r < idealRent L k loc) : 0 < renterMarketLoss L k 0 loc r := by
  simp [hr, sub_pos.mpr hr]

end UnitCosts

/-! ### Expected costs and profit losses under non-degenerate probability weights -/

private lemma le_double_sum {B : ℕ} {n : Fin B → ℕ} {w : CompanyIndex n → ℝ} (hw : IsProbDist w)
    {f : ∀ b, Fin (n b) → ℝ} {c : ℝ} (hf : ∀ b a, c ≤ f b a) :
    c ≤ ∑ b : Fin B, ∑ a : Fin (n b), w ⟨b, a⟩ * f b a := by
  rw [← Fintype.sum_sigma (f := fun idx : CompanyIndex n ↦ w idx * f idx.1 idx.2)]
  calc
    c = (∑ i, w i) * c := by rw [hw.sum_eq_one, one_mul]
    _ = ∑ i, w i * c := Finset.sum_mul _ _ _
    _ ≤ ∑ i, w i * f i.1 i.2 :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hf i.1 i.2) (hw.nonneg i)

private lemma double_sum_eq_iff {B : ℕ} {n : Fin B → ℕ} {w : CompanyIndex n → ℝ}
    (hw : IsProbDist w) (hw_pos : ∀ i, 0 < w i) {f : ∀ b, Fin (n b) → ℝ} {c : ℝ}
    (hf : ∀ b a, c ≤ f b a) :
    (∑ b : Fin B, ∑ a : Fin (n b), w ⟨b, a⟩ * f b a) = c ↔ ∀ b a, f b a = c := by
  rw [← Fintype.sum_sigma (f := fun idx : CompanyIndex n ↦ w idx * f idx.1 idx.2)]
  refine ⟨fun hsum b a ↦ ?_, fun heq ↦ by
    simp_rw [fun i : CompanyIndex n ↦ heq i.1 i.2, ← Finset.sum_mul, hw.sum_eq_one, one_mul]⟩
  have hdiff : ∑ j : CompanyIndex n, w j * (f j.1 j.2 - c) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, hw.sum_eq_one, one_mul,
      sub_self]
  have hnn : ∀ j ∈ Finset.univ, 0 ≤ w j * (f j.1 j.2 - c) := fun j _ ↦
    mul_nonneg (hw.nonneg j) (sub_nonneg.mpr (hf j.1 j.2))
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hdiff ⟨b, a⟩ (Finset.mem_univ _)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left (hw_pos ⟨b, a⟩).ne')

private lemma neg_sum_companyIndex_eq_unificationForceReal {B : ℕ} {n : Fin B → ℕ}
    {w : CompanyIndex n → ℝ} (hw : IsProbDist w) (g : CompanyIndex n → ℝ) :
    -(∑ b : Fin B, ∑ a : Fin (n b), w ⟨b, a⟩ * g ⟨b, a⟩) =
      unificationForceReal hw.toPMF.toMeasure.toProbabilityMeasure g := by
  have : MeasurableSingletonClass (CompanyIndex n) :=
    ⟨fun _ ↦ MeasurableSpace.measurableSet_iInf.mpr fun _ ↦ trivial⟩
  rw [← Fintype.sum_sigma (f := fun idx : CompanyIndex n ↦ w idx * g idx),
    unificationForceReal_eq_neg_sum, neg_inj]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  rw [Measure.coe_toProbabilityMeasure, measureReal_def,
    PMF.toMeasure_apply_singleton _ idx (measurableSet_singleton idx), hw.toReal_toPMF_apply]

section ExpectedCosts

variable {Loc : Type*} {B : ℕ} (L k : Fin B → Loc → ℝ) {n : Fin B → ℕ}

/-- Expected tenant cost `C_t(p)` averaged across all companies against weights `w`. -/
noncomputable def expectedTenantCost (c0t : ℝ)
    (w : EconomyPlacement Loc n → CompanyIndex n → ℝ) (p : EconomyPlacement Loc n) : ℝ :=
  ∑ b : Fin B, ∑ a : Fin (n b), w p ⟨b, a⟩ * tenantUnitCost L k c0t b (p.1 b a) (p.2 b a)

lemma expectedTenantCost_def (c0t : ℝ) (w : EconomyPlacement Loc n → CompanyIndex n → ℝ) :
    expectedTenantCost L k c0t w = fun p ↦ ∑ b : Fin B, ∑ a : Fin (n b),
      w p ⟨b, a⟩ * tenantUnitCost L k c0t b (p.1 b a) (p.2 b a) := by rfl

@[simp]
lemma expectedTenantCost_apply (c0t : ℝ) (w : EconomyPlacement Loc n → CompanyIndex n → ℝ)
    (p : EconomyPlacement Loc n) : expectedTenantCost L k c0t w p = ∑ b : Fin B, ∑ a : Fin (n b),
      w p ⟨b, a⟩ * tenantUnitCost L k c0t b (p.1 b a) (p.2 b a) := by rfl

/-- Negating `expectedTenantCost` equals `unificationForceReal` on `CompanyIndex n`. -/
theorem neg_expectedTenantCost_eq_unificationForceReal (c0t : ℝ)
    (w : EconomyPlacement Loc n → CompanyIndex n → ℝ) (p : EconomyPlacement Loc n)
    (hw : IsProbDist (w p)) :
    -expectedTenantCost L k c0t w p =
      unificationForceReal hw.toPMF.toMeasure.toProbabilityMeasure
        (fun idx ↦ tenantUnitCost L k c0t idx.1 (p.1 idx.1 idx.2) (p.2 idx.1 idx.2)) := by
  rw [expectedTenantCost_apply]
  exact neg_sum_companyIndex_eq_unificationForceReal hw
    (fun idx ↦ tenantUnitCost L k c0t idx.1 (p.1 idx.1 idx.2) (p.2 idx.1 idx.2))

/-- Expected commodity-specific renter profit loss `L_r^1(p)` across all companies `(b, a)`. -/
noncomputable def expectedRenterCommodityLoss (l1r : ℝ)
    (w : EconomyPlacement Loc n → CompanyIndex n → ℝ) (p : EconomyPlacement Loc n) : ℝ :=
  ∑ b : Fin B, ∑ a : Fin (n b), w p ⟨b, a⟩ * renterCommodityLoss L k l1r b (p.1 b a) (p.2 b a)

lemma expectedRenterCommodityLoss_def (l1r : ℝ)
    (w : EconomyPlacement Loc n → CompanyIndex n → ℝ) :
    expectedRenterCommodityLoss L k l1r w = fun p ↦ ∑ b : Fin B, ∑ a : Fin (n b),
      w p ⟨b, a⟩ * renterCommodityLoss L k l1r b (p.1 b a) (p.2 b a) := by rfl

@[simp]
lemma expectedRenterCommodityLoss_apply (l1r : ℝ)
    (w : EconomyPlacement Loc n → CompanyIndex n → ℝ) (p : EconomyPlacement Loc n) :
    expectedRenterCommodityLoss L k l1r w p = ∑ b : Fin B, ∑ a : Fin (n b),
      w p ⟨b, a⟩ * renterCommodityLoss L k l1r b (p.1 b a) (p.2 b a) := by rfl

/-- Negating `expectedRenterCommodityLoss` equals `unificationForceReal` on `CompanyIndex n`. -/
theorem neg_expectedRenterCommodityLoss_eq_unificationForceReal (l1r : ℝ)
    (w : EconomyPlacement Loc n → CompanyIndex n → ℝ) (p : EconomyPlacement Loc n)
    (hw : IsProbDist (w p)) :
    -expectedRenterCommodityLoss L k l1r w p =
      unificationForceReal hw.toPMF.toMeasure.toProbabilityMeasure
        (fun idx ↦ renterCommodityLoss L k l1r idx.1 (p.1 idx.1 idx.2) (p.2 idx.1 idx.2)) := by
  rw [expectedRenterCommodityLoss_apply]
  exact neg_sum_companyIndex_eq_unificationForceReal hw
    (fun idx ↦ renterCommodityLoss L k l1r idx.1 (p.1 idx.1 idx.2) (p.2 idx.1 idx.2))

/-- Expected market-wide renter profit loss `L_r^2(p)` across all companies `(b, a)`. -/
noncomputable def expectedRenterMarketLoss [NeZero B] (l2r : ℝ)
    (w : EconomyPlacement Loc n → CompanyIndex n → ℝ) (p : EconomyPlacement Loc n) : ℝ :=
  ∑ b : Fin B, ∑ a : Fin (n b), w p ⟨b, a⟩ * renterMarketLoss L k l2r (p.1 b a) (p.2 b a)

lemma expectedRenterMarketLoss_def [NeZero B] (l2r : ℝ)
    (w : EconomyPlacement Loc n → CompanyIndex n → ℝ) :
    expectedRenterMarketLoss L k l2r w = fun p ↦ ∑ b : Fin B, ∑ a : Fin (n b),
      w p ⟨b, a⟩ * renterMarketLoss L k l2r (p.1 b a) (p.2 b a) := by rfl

@[simp]
lemma expectedRenterMarketLoss_apply [NeZero B] (l2r : ℝ)
    (w : EconomyPlacement Loc n → CompanyIndex n → ℝ) (p : EconomyPlacement Loc n) :
    expectedRenterMarketLoss L k l2r w p = ∑ b : Fin B, ∑ a : Fin (n b),
      w p ⟨b, a⟩ * renterMarketLoss L k l2r (p.1 b a) (p.2 b a) := by rfl

/-- Negating `expectedRenterMarketLoss` equals `unificationForceReal` on `CompanyIndex n`. -/
theorem neg_expectedRenterMarketLoss_eq_unificationForceReal [NeZero B] (l2r : ℝ)
    (w : EconomyPlacement Loc n → CompanyIndex n → ℝ) (p : EconomyPlacement Loc n)
    (hw : IsProbDist (w p)) :
    -expectedRenterMarketLoss L k l2r w p =
      unificationForceReal hw.toPMF.toMeasure.toProbabilityMeasure
        (fun idx ↦ renterMarketLoss L k l2r (p.1 idx.1 idx.2) (p.2 idx.1 idx.2)) := by
  rw [expectedRenterMarketLoss_apply]
  exact neg_sum_companyIndex_eq_unificationForceReal hw
    (fun idx ↦ renterMarketLoss L k l2r (p.1 idx.1 idx.2) (p.2 idx.1 idx.2))

/-- Expected tenant cost is bounded below by `c0t` under any probability distribution at `p`. -/
theorem le_expectedTenantCost (c0t : ℝ) (w : EconomyPlacement Loc n → CompanyIndex n → ℝ)
    (p : EconomyPlacement Loc n) (hw : IsProbDist (w p))
    (hc0 : ∀ b a, L b (p.1 b a) - k b (p.1 b a) < p.2 b a →
      c0t < tenantUnitCost L k c0t b (p.1 b a) (p.2 b a)) :
    c0t ≤ expectedTenantCost L k c0t w p :=
  le_double_sum hw fun b a ↦ le_tenantUnitCost L k c0t b _ _ (hc0 b a)

/-- Under positive weights, `expectedTenantCost = c0t` iff every unit tenant cost equals `c0t`. -/
theorem expectedTenantCost_eq_iff (c0t : ℝ) (w : EconomyPlacement Loc n → CompanyIndex n → ℝ)
    (p : EconomyPlacement Loc n) (hw : IsProbDist (w p)) (hw_pos : ∀ idx, 0 < w p idx)
    (hc0 : ∀ b a, L b (p.1 b a) - k b (p.1 b a) < p.2 b a →
      c0t < tenantUnitCost L k c0t b (p.1 b a) (p.2 b a)) :
    expectedTenantCost L k c0t w p = c0t ↔
      ∀ b a, tenantUnitCost L k c0t b (p.1 b a) (p.2 b a) = c0t :=
  double_sum_eq_iff hw hw_pos fun b a ↦ le_tenantUnitCost L k c0t b _ _ (hc0 b a)

/-- Under positive weights, `expectedTenantCost = c0t` iff rents are at most net land value. -/
theorem expectedTenantCost_eq_iff_le (c0t : ℝ) (w : EconomyPlacement Loc n → CompanyIndex n → ℝ)
    (p : EconomyPlacement Loc n) (hw : IsProbDist (w p)) (hw_pos : ∀ idx, 0 < w p idx)
    (hc0 : ∀ b a, L b (p.1 b a) - k b (p.1 b a) < p.2 b a →
      c0t < tenantUnitCost L k c0t b (p.1 b a) (p.2 b a)) :
    expectedTenantCost L k c0t w p = c0t ↔ ∀ b a, p.2 b a ≤ L b (p.1 b a) - k b (p.1 b a) :=
  (expectedTenantCost_eq_iff L k c0t w p hw hw_pos hc0).trans
    (forall₂_congr fun b a ↦ tenantUnitCost_eq_iff L k c0t b _ _ (hc0 b a))

/-- Expected commodity renter loss is at least `l1r` under any probability distribution. -/
theorem le_expectedRenterCommodityLoss (l1r : ℝ)
    (w : EconomyPlacement Loc n → CompanyIndex n → ℝ) (p : EconomyPlacement Loc n)
    (hw : IsProbDist (w p)) (hl1 : ∀ b a, p.2 b a < L b (p.1 b a) - k b (p.1 b a) →
      l1r < renterCommodityLoss L k l1r b (p.1 b a) (p.2 b a)) :
    l1r ≤ expectedRenterCommodityLoss L k l1r w p :=
  le_double_sum hw fun b a ↦ le_renterCommodityLoss L k l1r b _ _ (hl1 b a)

/-- Under positive weights, `expectedRenterCommodityLoss = l1r` iff each unit loss is `l1r`. -/
theorem expectedRenterCommodityLoss_eq_iff (l1r : ℝ)
    (w : EconomyPlacement Loc n → CompanyIndex n → ℝ) (p : EconomyPlacement Loc n)
    (hw : IsProbDist (w p)) (hw_pos : ∀ idx, 0 < w p idx)
    (hl1 : ∀ b a, p.2 b a < L b (p.1 b a) - k b (p.1 b a) →
      l1r < renterCommodityLoss L k l1r b (p.1 b a) (p.2 b a)) :
    expectedRenterCommodityLoss L k l1r w p = l1r ↔
      ∀ b a, renterCommodityLoss L k l1r b (p.1 b a) (p.2 b a) = l1r :=
  double_sum_eq_iff hw hw_pos fun b a ↦ le_renterCommodityLoss L k l1r b _ _ (hl1 b a)

/-- Under positive weights, `expectedRenterCommodityLoss = l1r` iff rents cover net land value. -/
theorem expectedRenterCommodityLoss_eq_iff_le (l1r : ℝ)
    (w : EconomyPlacement Loc n → CompanyIndex n → ℝ) (p : EconomyPlacement Loc n)
    (hw : IsProbDist (w p)) (hw_pos : ∀ idx, 0 < w p idx)
    (hl1 : ∀ b a, p.2 b a < L b (p.1 b a) - k b (p.1 b a) →
      l1r < renterCommodityLoss L k l1r b (p.1 b a) (p.2 b a)) :
    expectedRenterCommodityLoss L k l1r w p = l1r ↔
      ∀ b a, L b (p.1 b a) - k b (p.1 b a) ≤ p.2 b a :=
  (expectedRenterCommodityLoss_eq_iff L k l1r w p hw hw_pos hl1).trans
    (forall₂_congr fun b a ↦ renterCommodityLoss_eq_iff L k l1r b _ _ (hl1 b a))

/-- Expected market renter loss is bounded below by `l2r` under any probability distribution. -/
theorem le_expectedRenterMarketLoss [NeZero B] (l2r : ℝ)
    (w : EconomyPlacement Loc n → CompanyIndex n → ℝ) (p : EconomyPlacement Loc n)
    (hw : IsProbDist (w p)) (hl2 : ∀ b a, p.2 b a < idealRent L k (p.1 b a) →
      l2r < renterMarketLoss L k l2r (p.1 b a) (p.2 b a)) :
    l2r ≤ expectedRenterMarketLoss L k l2r w p :=
  le_double_sum hw fun b a ↦ le_renterMarketLoss L k l2r _ _ (hl2 b a)

/-- Under positive weights, `expectedRenterMarketLoss = l2r` iff each market loss equals `l2r`. -/
theorem expectedRenterMarketLoss_eq_iff [NeZero B] (l2r : ℝ)
    (w : EconomyPlacement Loc n → CompanyIndex n → ℝ) (p : EconomyPlacement Loc n)
    (hw : IsProbDist (w p)) (hw_pos : ∀ idx, 0 < w p idx)
    (hl2 : ∀ b a, p.2 b a < idealRent L k (p.1 b a) →
      l2r < renterMarketLoss L k l2r (p.1 b a) (p.2 b a)) :
    expectedRenterMarketLoss L k l2r w p = l2r ↔
      ∀ b a, renterMarketLoss L k l2r (p.1 b a) (p.2 b a) = l2r :=
  double_sum_eq_iff hw hw_pos fun b a ↦ le_renterMarketLoss L k l2r _ _ (hl2 b a)

/-- Under non-degenerate weights, `expectedRenterMarketLoss = l2r` iff rents cover ideal rent. -/
theorem expectedRenterMarketLoss_eq_iff_le [NeZero B] (l2r : ℝ)
    (w : EconomyPlacement Loc n → CompanyIndex n → ℝ) (p : EconomyPlacement Loc n)
    (hw : IsProbDist (w p)) (hw_pos : ∀ idx, 0 < w p idx)
    (hl2 : ∀ b a, p.2 b a < idealRent L k (p.1 b a) →
      l2r < renterMarketLoss L k l2r (p.1 b a) (p.2 b a)) :
    expectedRenterMarketLoss L k l2r w p = l2r ↔ ∀ b a, idealRent L k (p.1 b a) ≤ p.2 b a :=
  (expectedRenterMarketLoss_eq_iff L k l2r w p hw hw_pos hl2).trans
    (forall₂_congr fun b a ↦ renterMarketLoss_eq_iff L k l2r _ _ (hl2 b a))

end ExpectedCosts

/-! ### Dominated two-location economy without von Thünen placements or minimizers -/

/-- In a two-commodity, two-location economy where commodity `0` has net land value `1` and
commodity `1` has net land value `2` at both locations, `economySpace` is nonempty, yet admits no
von Thünen placement and no simultaneous expected-cost/loss minimizer. -/
theorem no_vonThunenPlacement_two_loc_dominated {Loc : Type*} (L k : Fin 2 → Loc → ℝ)
    (y₁ y₂ : Loc) (h0 : ∀ x ∈ ({y₁, y₂} : Set Loc), L 0 x - k 0 x = 1)
    (h1 : ∀ x ∈ ({y₁, y₂} : Set Loc), L 1 x - k 1 x = 2)
    (wt wr1 wr2 : EconomyPlacement Loc ![1, 1] → CompanyIndex ![1, 1] → ℝ)
    (hwt : ∀ q ∈ economySpace L k ({y₁, y₂} : Set Loc) ![1, 1],
      IsProbDist (wt q) ∧ ∀ idx, 0 < wt q idx)
    (hwr1 : ∀ q ∈ economySpace L k ({y₁, y₂} : Set Loc) ![1, 1],
      IsProbDist (wr1 q) ∧ ∀ idx, 0 < wr1 q idx)
    (hwr2 : ∀ q ∈ economySpace L k ({y₁, y₂} : Set Loc) ![1, 1],
      IsProbDist (wr2 q) ∧ ∀ idx, 0 < wr2 q idx) :
    (economySpace L k ({y₁, y₂} : Set Loc) ![1, 1]).Nonempty ∧
      (∀ p ∈ economySpace L k ({y₁, y₂} : Set Loc) ![1, 1], ¬ IsVonThunenPlacement L k p) ∧
      (∀ p ∈ economySpace L k ({y₁, y₂} : Set Loc) ![1, 1],
        ¬ (∀ q ∈ economySpace L k ({y₁, y₂} : Set Loc) ![1, 1],
          expectedTenantCost L k 0 wt p ≤ expectedTenantCost L k 0 wt q ∧
          expectedRenterCommodityLoss L k 0 wr1 p ≤ expectedRenterCommodityLoss L k 0 wr1 q ∧
          expectedRenterMarketLoss L k 0 wr2 p ≤ expectedRenterMarketLoss L k 0 wr2 q)) := by
  set A : Set Loc := {y₁, y₂}
  have hideal : ∀ x ∈ A, idealRent L k x = 2 := fun x hx ↦ by
    refine le_antisymm ((idealRent_le_iff L k x 2).mpr fun b ↦ ?_)
      (h1 x hx ▸ sub_le_idealRent L k 1 x)
    fin_cases b <;> simp <;> linarith [h0 x hx, h1 x hx]
  have hne : (economySpace L k A ![1, 1]).Nonempty :=
    ⟨((fun b _ ↦ if b = 0 then y₁ else y₂), fun _ _ ↦ 1),
      (mem_economySpace_iff L k A ![1, 1] _).mpr ⟨fun b _ ↦ by fin_cases b <;> simp [A],
        fun b a₁ a₂ _ ↦ by fin_cases b <;> fin_cases a₁ <;> fin_cases a₂ <;> rfl⟩⟩
  have hnoVT : ∀ p ∈ economySpace L k A ![1, 1], ¬ IsVonThunenPlacement L k p := fun p hp hVT ↦ by
    have hx : p.1 0 ⟨0, by decide⟩ ∈ A := ((mem_economySpace_iff L k A ![1, 1] p).mp hp).1 0 _
    linarith [(hVT 0 ⟨0, by decide⟩).2, h0 _ hx, hideal _ hx]
  refine ⟨hne, hnoVT, fun p hp hmin ↦ ?_⟩
  have hp_mem := (mem_economySpace_iff L k A ![1, 1] p).mp hp
  let q₁ : EconomyPlacement Loc ![1, 1] := (p.1, fun b a ↦ L b (p.1 b a) - k b (p.1 b a))
  let q₂ : EconomyPlacement Loc ![1, 1] := (p.1, fun b a ↦ idealRent L k (p.1 b a))
  have hq₁ : q₁ ∈ economySpace L k A ![1, 1] := (mem_economySpace_iff L k A ![1, 1] q₁).mpr hp_mem
  have hq₂ : q₂ ∈ economySpace L k A ![1, 1] := (mem_economySpace_iff L k A ![1, 1] q₂).mpr hp_mem
  have hp_t : expectedTenantCost L k 0 wt p = 0 :=
    le_antisymm ((hmin q₁ hq₁).1.trans_eq (by simp [q₁]))
      (le_expectedTenantCost L k 0 wt p (hwt p hp).1
        fun b _ ↦ zero_lt_tenantUnitCost_of_lt L k b _ _)
  have hp_r1 : expectedRenterCommodityLoss L k 0 wr1 p = 0 :=
    le_antisymm ((hmin q₁ hq₁).2.1.trans_eq (by simp [q₁]))
      (le_expectedRenterCommodityLoss L k 0 wr1 p (hwr1 p hp).1
        fun b _ ↦ zero_lt_renterCommodityLoss_of_lt L k b _ _)
  have hp_r2 : expectedRenterMarketLoss L k 0 wr2 p = 0 :=
    le_antisymm ((hmin q₂ hq₂).2.2.trans_eq (by simp [q₂]))
      (le_expectedRenterMarketLoss L k 0 wr2 p (hwr2 p hp).1
        fun _ _ ↦ zero_lt_renterMarketLoss_of_lt L k _ _)
  have hle1 := ((expectedTenantCost_eq_iff_le L k 0 wt p (hwt p hp).1 (hwt p hp).2
    fun b _ ↦ zero_lt_tenantUnitCost_of_lt L k b _ _).mp hp_t) 0 ⟨0, by decide⟩
  have hge1 := ((expectedRenterCommodityLoss_eq_iff_le L k 0 wr1 p (hwr1 p hp).1 (hwr1 p hp).2
    fun b _ ↦ zero_lt_renterCommodityLoss_of_lt L k b _ _).mp hp_r1) 0 ⟨0, by decide⟩
  have hge2 := ((expectedRenterMarketLoss_eq_iff_le L k 0 wr2 p (hwr2 p hp).1 (hwr2 p hp).2
    fun _ _ ↦ zero_lt_renterMarketLoss_of_lt L k _ _).mp hp_r2) 0 ⟨0, by decide⟩
  have hr_eq1 : p.2 0 ⟨0, by decide⟩ = 1 :=
    le_antisymm (hle1.trans_eq (h0 _ (hp_mem.1 0 ⟨0, by decide⟩)))
      ((h0 _ (hp_mem.1 0 ⟨0, by decide⟩)).symm.trans_le hge1)
  linarith [hr_eq1, hge2, hideal _ (hp_mem.1 0 ⟨0, by decide⟩)]

/-! ### Characterization of cost/loss minimizers and existence of von Thünen placements -/

/-- A placement `p ∈ economySpace L k A n` simultaneously minimizes `expectedTenantCost`,
`expectedRenterCommodityLoss`, and `expectedRenterMarketLoss` across `economySpace L k A n` if
and only if `p` is a von Thünen placement. -/
theorem minimizes_costs_iff_isVonThunenPlacement {Loc : Type*} {B : ℕ} [NeZero B]
    (L k : Fin B → Loc → ℝ) (A : Set Loc) {n : Fin B → ℕ} (c0t l1r l2r : ℝ)
    (wt wr1 wr2 : EconomyPlacement Loc n → CompanyIndex n → ℝ)
    {p : EconomyPlacement Loc n} (hp : p ∈ economySpace L k A n)
    (hwt : ∀ q ∈ economySpace L k A n, IsProbDist (wt q) ∧ ∀ idx, 0 < wt q idx)
    (hwr1 : ∀ q ∈ economySpace L k A n, IsProbDist (wr1 q) ∧ ∀ idx, 0 < wr1 q idx)
    (hwr2 : ∀ q ∈ economySpace L k A n, IsProbDist (wr2 q) ∧ ∀ idx, 0 < wr2 q idx)
    (hc0 : ∀ q ∈ economySpace L k A n, ∀ b a, L b (q.1 b a) - k b (q.1 b a) < q.2 b a →
      c0t < tenantUnitCost L k c0t b (q.1 b a) (q.2 b a))
    (hl1 : ∀ q ∈ economySpace L k A n, ∀ b a, q.2 b a < L b (q.1 b a) - k b (q.1 b a) →
      l1r < renterCommodityLoss L k l1r b (q.1 b a) (q.2 b a))
    (hl2 : ∀ q ∈ economySpace L k A n, ∀ b a, q.2 b a < idealRent L k (q.1 b a) →
      l2r < renterMarketLoss L k l2r (q.1 b a) (q.2 b a)) :
    (∀ q ∈ economySpace L k A n,
        expectedTenantCost L k c0t wt p ≤ expectedTenantCost L k c0t wt q ∧
        expectedRenterCommodityLoss L k l1r wr1 p ≤ expectedRenterCommodityLoss L k l1r wr1 q ∧
        expectedRenterMarketLoss L k l2r wr2 p ≤ expectedRenterMarketLoss L k l2r wr2 q) ↔
      IsVonThunenPlacement L k p := by
  have hp_mem := (mem_economySpace_iff L k A n p).mp hp
  constructor
  · intro hmin
    let q₁ : EconomyPlacement Loc n := (p.1, fun b a ↦ L b (p.1 b a) - k b (p.1 b a))
    let q₂ : EconomyPlacement Loc n := (p.1, fun b a ↦ idealRent L k (p.1 b a))
    have hq₁ : q₁ ∈ economySpace L k A n := (mem_economySpace_iff L k A n q₁).mpr hp_mem
    have hq₂ : q₂ ∈ economySpace L k A n := (mem_economySpace_iff L k A n q₂).mpr hp_mem
    have hq₁_t : expectedTenantCost L k c0t wt q₁ = c0t :=
      (expectedTenantCost_eq_iff_le L k c0t wt q₁ (hwt q₁ hq₁).1 (hwt q₁ hq₁).2
        (hc0 q₁ hq₁)).mpr fun _ _ ↦ le_rfl
    have hq₁_r1 : expectedRenterCommodityLoss L k l1r wr1 q₁ = l1r :=
      (expectedRenterCommodityLoss_eq_iff_le L k l1r wr1 q₁ (hwr1 q₁ hq₁).1 (hwr1 q₁ hq₁).2
        (hl1 q₁ hq₁)).mpr fun _ _ ↦ le_rfl
    have hq₂_r2 : expectedRenterMarketLoss L k l2r wr2 q₂ = l2r :=
      (expectedRenterMarketLoss_eq_iff_le L k l2r wr2 q₂ (hwr2 q₂ hq₂).1 (hwr2 q₂ hq₂).2
        (hl2 q₂ hq₂)).mpr fun _ _ ↦ le_rfl
    have hp_t := le_antisymm ((hmin q₁ hq₁).1.trans_eq hq₁_t)
      (le_expectedTenantCost L k c0t wt p (hwt p hp).1 (hc0 p hp))
    have hp_r1 := le_antisymm ((hmin q₁ hq₁).2.1.trans_eq hq₁_r1)
      (le_expectedRenterCommodityLoss L k l1r wr1 p (hwr1 p hp).1 (hl1 p hp))
    have hp_r2 := le_antisymm ((hmin q₂ hq₂).2.2.trans_eq hq₂_r2)
      (le_expectedRenterMarketLoss L k l2r wr2 p (hwr2 p hp).1 (hl2 p hp))
    have hle_t := (expectedTenantCost_eq_iff_le L k c0t wt p (hwt p hp).1 (hwt p hp).2
      (hc0 p hp)).mp hp_t
    have hle_r1 := (expectedRenterCommodityLoss_eq_iff_le L k l1r wr1 p (hwr1 p hp).1
      (hwr1 p hp).2 (hl1 p hp)).mp hp_r1
    have hle_r2 := (expectedRenterMarketLoss_eq_iff_le L k l2r wr2 p (hwr2 p hp).1 (hwr2 p hp).2
      (hl2 p hp)).mp hp_r2
    exact fun b a ↦
      have hr_eq : p.2 b a = L b (p.1 b a) - k b (p.1 b a) := le_antisymm (hle_t b a) (hle_r1 b a)
      ⟨hr_eq, le_antisymm (sub_le_idealRent L k b (p.1 b a)) (hr_eq ▸ hle_r2 b a)⟩
  · intro hVT q hq
    have hp_t : expectedTenantCost L k c0t wt p = c0t :=
      (expectedTenantCost_eq_iff_le L k c0t wt p (hwt p hp).1 (hwt p hp).2 (hc0 p hp)).mpr
        fun b a ↦ (hVT b a).1.le
    have hp_r1 : expectedRenterCommodityLoss L k l1r wr1 p = l1r :=
      (expectedRenterCommodityLoss_eq_iff_le L k l1r wr1 p (hwr1 p hp).1 (hwr1 p hp).2
        (hl1 p hp)).mpr fun b a ↦ (hVT b a).1.ge
    have hp_r2 : expectedRenterMarketLoss L k l2r wr2 p = l2r :=
      (expectedRenterMarketLoss_eq_iff_le L k l2r wr2 p (hwr2 p hp).1 (hwr2 p hp).2
        (hl2 p hp)).mpr fun b a ↦ ((hVT b a).1.trans (hVT b a).2).ge
    exact ⟨hp_t.trans_le (le_expectedTenantCost L k c0t wt q (hwt q hq).1 (hc0 q hq)),
      hp_r1.trans_le (le_expectedRenterCommodityLoss L k l1r wr1 q (hwr1 q hq).1 (hl1 q hq)),
      hp_r2.trans_le (le_expectedRenterMarketLoss L k l2r wr2 q (hwr2 q hq).1 (hl2 q hq))⟩

/-- A von Thünen placement exists in `economySpace L k A n` if and only if each commodity `b`
admits `n b` distinct good locations in `A`. -/
theorem exists_isVonThunenPlacement_iff {Loc : Type*} {B : ℕ} [NeZero B]
    (L k : Fin B → Loc → ℝ) (A : Set Loc) (n : Fin B → ℕ) :
    (∃ p ∈ economySpace L k A n, IsVonThunenPlacement L k p) ↔
      ∀ b : Fin B, ∃ f : Fin (n b) ↪ Loc, ∀ a, IsGoodLocation L k A b (f a) := by
  constructor
  · rintro ⟨p, hp, hVT⟩ b
    obtain ⟨hmem, hinj⟩ := (mem_economySpace_iff L k A n p).mp hp
    exact ⟨⟨p.1 b, hinj b⟩,
      fun a ↦ (isGoodLocation_iff L k A b (p.1 b a)).mpr ⟨hmem b a, ((hVT b a).2).symm⟩⟩
  · intro h
    choose f hf using h
    exact ⟨(fun b a ↦ f b a, fun b a ↦ L b (f b a) - k b (f b a)),
      (mem_economySpace_iff L k A n _).mpr
        ⟨fun b a ↦ ((isGoodLocation_iff L k A b _).mp (hf b a)).1, fun b ↦ (f b).injective⟩,
      fun b a ↦ ⟨rfl, ((isGoodLocation_iff L k A b _).mp (hf b a)).2.symm⟩⟩

/-- Single-company specialization: when every commodity has `n b = 1` company and at least one
good location in `A`, a von Thünen placement exists in `economySpace L k A n`. -/
theorem exists_isVonThunenPlacement_of_goodLocations {Loc : Type*} {B : ℕ} [NeZero B]
    (L k : Fin B → Loc → ℝ) (A : Set Loc) {n : Fin B → ℕ} (hn : ∀ b, n b = 1)
    (hgood : ∀ b : Fin B, ∃ y, IsGoodLocation L k A b y) :
    ∃ p ∈ economySpace L k A n, IsVonThunenPlacement L k p := by
  refine (exists_isVonThunenPlacement_iff L k A n).mpr fun b ↦ ?_
  obtain ⟨y, hy⟩ := hgood b
  exact ⟨⟨fun _ ↦ y, fun a₁ a₂ _ ↦ by ext; have := hn b; omega⟩, fun _ ↦ hy⟩

/-! ### Real-estate tax cost model and multi-company planar benchmark -/

/-- Real-estate tax cost `c_r(loc, r)` paid by the property owner when `r < tax loc`. -/
noncomputable def renterTaxCost {Loc : Type*} (tax : Loc → ℝ) (loc : Loc) (r : ℝ) : ℝ :=
  if r < tax loc then tax loc - r else 0

lemma renterTaxCost_def {Loc : Type*} (tax : Loc → ℝ) :
    renterTaxCost tax = fun loc r ↦ if r < tax loc then tax loc - r else 0 := by rfl

@[simp]
lemma renterTaxCost_apply {Loc : Type*} (tax : Loc → ℝ) (loc : Loc) (r : ℝ) :
    renterTaxCost tax loc r = if r < tax loc then tax loc - r else 0 := by rfl

/-- The real-estate tax cost is always nonnegative. -/
theorem renterTaxCost_nonneg {Loc : Type*} (tax : Loc → ℝ) (loc : Loc) (r : ℝ) :
    0 ≤ renterTaxCost tax loc r :=
  (lt_or_ge r (tax loc)).elim (fun h ↦ by simp [h, (sub_pos.mpr h).le])
    fun h ↦ by simp [not_lt.mpr h]

/-- The real-estate tax cost vanishes if and only if the applied rent covers the tax. -/
theorem renterTaxCost_eq_zero_iff {Loc : Type*} (tax : Loc → ℝ) (loc : Loc) (r : ℝ) :
    renterTaxCost tax loc r = 0 ↔ tax loc ≤ r :=
  ⟨fun heq ↦ by
    by_contra hlt
    have hpos : 0 < renterTaxCost tax loc r := by
      simp [not_le.mp hlt, sub_pos.mpr (not_le.mp hlt)]
    exact hpos.ne' heq, fun hle ↦ by simp [not_lt.mpr hle]⟩

/-- Expected real-estate tax cost `C_r(p)` averaged across all companies `(b, a)`. -/
noncomputable def expectedRenterTaxCost {Loc : Type*} {B : ℕ} (tax : Loc → ℝ) {n : Fin B → ℕ}
    (w : EconomyPlacement Loc n → CompanyIndex n → ℝ) (p : EconomyPlacement Loc n) : ℝ :=
  ∑ b : Fin B, ∑ a : Fin (n b), w p ⟨b, a⟩ * renterTaxCost tax (p.1 b a) (p.2 b a)

lemma expectedRenterTaxCost_def {Loc : Type*} {B : ℕ} (tax : Loc → ℝ) {n : Fin B → ℕ}
    (w : EconomyPlacement Loc n → CompanyIndex n → ℝ) : expectedRenterTaxCost tax w = fun p ↦
      ∑ b : Fin B, ∑ a : Fin (n b), w p ⟨b, a⟩ * renterTaxCost tax (p.1 b a) (p.2 b a) := by rfl

@[simp]
lemma expectedRenterTaxCost_apply {Loc : Type*} {B : ℕ} (tax : Loc → ℝ) {n : Fin B → ℕ}
    (w : EconomyPlacement Loc n → CompanyIndex n → ℝ) (p : EconomyPlacement Loc n) :
    expectedRenterTaxCost tax w p =
      ∑ b : Fin B, ∑ a : Fin (n b), w p ⟨b, a⟩ * renterTaxCost tax (p.1 b a) (p.2 b a) := by rfl

/-- In the real-estate tax model with `c0t = 0`, `p ∈ economySpace L k A n` simultaneously
minimizes `expectedTenantCost` and `expectedRenterTaxCost` across `economySpace L k A n` if and
only if every rent lies between `tax` and net land value. -/
theorem minimizes_tenant_and_tax_costs_iff {Loc : Type*} {B : ℕ} [NeZero B]
    (L k : Fin B → Loc → ℝ) (tax : Loc → ℝ) (A : Set Loc) {n : Fin B → ℕ}
    (wt wr : EconomyPlacement Loc n → CompanyIndex n → ℝ)
    {p : EconomyPlacement Loc n} (hp : p ∈ economySpace L k A n)
    (hwt : ∀ q ∈ economySpace L k A n, IsProbDist (wt q) ∧ ∀ idx, 0 < wt q idx)
    (hwr : ∀ q ∈ economySpace L k A n, IsProbDist (wr q) ∧ ∀ idx, 0 < wr q idx) :
    (∀ q ∈ economySpace L k A n,
        expectedTenantCost L k 0 wt p ≤ expectedTenantCost L k 0 wt q ∧
        expectedRenterTaxCost tax wr p ≤ expectedRenterTaxCost tax wr q) ↔
      ∀ b a, tax (p.1 b a) ≤ p.2 b a ∧ p.2 b a ≤ L b (p.1 b a) - k b (p.1 b a) := by
  have hp_mem := (mem_economySpace_iff L k A n p).mp hp
  have htax_le : ∀ q ∈ economySpace L k A n, 0 ≤ expectedRenterTaxCost tax wr q :=
    fun q hq ↦ le_double_sum (hwr q hq).1 fun _ _ ↦ renterTaxCost_nonneg tax _ _
  have htax_eq : ∀ q ∈ economySpace L k A n,
      expectedRenterTaxCost tax wr q = 0 ↔ ∀ b a, tax (q.1 b a) ≤ q.2 b a := fun q hq ↦
    (double_sum_eq_iff (hwr q hq).1 (hwr q hq).2 fun _ _ ↦ renterTaxCost_nonneg tax _ _).trans
      (forall₂_congr fun _ _ ↦ renterTaxCost_eq_zero_iff tax _ _)
  constructor
  · intro hmin
    let q₁ : EconomyPlacement Loc n := (p.1, fun b a ↦ L b (p.1 b a) - k b (p.1 b a))
    let q₂ : EconomyPlacement Loc n := (p.1, fun b a ↦ tax (p.1 b a))
    have hq₁ : q₁ ∈ economySpace L k A n := (mem_economySpace_iff L k A n q₁).mpr hp_mem
    have hq₂ : q₂ ∈ economySpace L k A n := (mem_economySpace_iff L k A n q₂).mpr hp_mem
    have hp_t := le_antisymm ((hmin q₁ hq₁).1.trans_eq (by simp [q₁]))
      (le_expectedTenantCost L k 0 wt p (hwt p hp).1 fun b _ ↦
        zero_lt_tenantUnitCost_of_lt L k b _ _)
    have hp_r := le_antisymm ((hmin q₂ hq₂).2.trans_eq ((htax_eq q₂ hq₂).mpr fun _ _ ↦ le_rfl))
      (htax_le p hp)
    have hle_t := (expectedTenantCost_eq_iff_le L k 0 wt p (hwt p hp).1 (hwt p hp).2
      fun b _ ↦ zero_lt_tenantUnitCost_of_lt L k b _ _).mp hp_t
    exact fun b a ↦ ⟨(htax_eq p hp).mp hp_r b a, hle_t b a⟩
  · intro hbounds q hq
    have hp_t : expectedTenantCost L k 0 wt p = 0 :=
      (expectedTenantCost_eq_iff_le L k 0 wt p (hwt p hp).1 (hwt p hp).2
        fun b _ ↦ zero_lt_tenantUnitCost_of_lt L k b _ _).mpr fun b a ↦ (hbounds b a).2
    have hp_r : expectedRenterTaxCost tax wr p = 0 := (htax_eq p hp).mpr fun b a ↦ (hbounds b a).1
    exact ⟨hp_t.trans_le (le_expectedTenantCost L k 0 wt q (hwt q hq).1 fun b _ ↦
      zero_lt_tenantUnitCost_of_lt L k b _ _), hp_r.trans_le (htax_le q hq)⟩

/-- Multi-company planar benchmark (`B = 2`, `n = ![2, 2]`, four distinct locations in
`EuclideanSpace ℝ (Fin 2)`) where a von Thünen placement in `economySpace` exists and minimizes
`expectedTenantCost`, `expectedRenterCommodityLoss`, and `expectedRenterMarketLoss`. -/
theorem exists_multiCompany_vonThunen_cost_benchmark :
    ∃ (S : Finset (EuclideanSpace ℝ (Fin 2))) (L k : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (w : EconomyPlacement (EuclideanSpace ℝ (Fin 2)) ![2, 2] → CompanyIndex ![2, 2] → ℝ)
      (p : EconomyPlacement (EuclideanSpace ℝ (Fin 2)) ![2, 2]),
      S.card = 4 ∧
      (∀ q ∈ economySpace L k (S : Set (EuclideanSpace ℝ (Fin 2))) ![2, 2],
        IsProbDist (w q) ∧ ∀ idx, 0 < w q idx) ∧
      p ∈ economySpace L k (S : Set (EuclideanSpace ℝ (Fin 2))) ![2, 2] ∧
      IsVonThunenPlacement L k p ∧
      (∀ q ∈ economySpace L k (S : Set (EuclideanSpace ℝ (Fin 2))) ![2, 2],
        expectedTenantCost L k 0 w p ≤ expectedTenantCost L k 0 w q ∧
        expectedRenterCommodityLoss L k 0 w p ≤ expectedRenterCommodityLoss L k 0 w q ∧
        expectedRenterMarketLoss L k 0 w p ≤ expectedRenterMarketLoss L k 0 w q) := by
  let pt : ℝ → EuclideanSpace ℝ (Fin 2) := fun r ↦ EuclideanSpace.single 0 r
  have hpt_inj : Function.Injective pt := fun r s hrs ↦ by
    simpa [pt] using congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hrs
  let S : Finset (EuclideanSpace ℝ (Fin 2)) := ({1, -1, 4, -4} : Finset ℝ).map ⟨pt, hpt_inj⟩
  let L : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun b x ↦
    landValue (fun _ ↦ 1) (![22, 18] b) (fun _ ↦ 1) (fun d ↦ ![3, 1] b * d + 1)
      (fun u v ↦ ‖u - v‖) x 0
  let k : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ _ ↦ 1
  let w : EconomyPlacement (EuclideanSpace ℝ (Fin 2)) ![2, 2] → CompanyIndex ![2, 2] → ℝ :=
    fun _ _ ↦ 1 / 4
  let loc : ∀ b : Fin 2, Fin (![2, 2] b) → EuclideanSpace ℝ (Fin 2)
    | 0, a => if a.1 = 0 then pt 1 else pt (-1)
    | 1, a => if a.1 = 0 then pt 4 else pt (-4)
  let rent : ∀ b : Fin 2, Fin (![2, 2] b) → ℝ | 0, _ => 16 | 1, _ => 11
  let p : EconomyPlacement (EuclideanSpace ℝ (Fin 2)) ![2, 2] := (loc, rent)
  have hScard : S.card = 4 := by
    rw [Finset.card_map, Finset.card_insert_of_notMem (by norm_num),
      Finset.card_insert_of_notMem (by norm_num), Finset.card_insert_of_notMem (by norm_num),
      Finset.card_singleton]
  have hpt_norm (r : ℝ) : ‖pt r‖ = |r| := by simp [pt]
  have hL (b : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
      L b x - k b x = ![19, 15] b - ![3, 1] b * ‖x‖ := by
    fin_cases b <;> simp [L, k, landValue_apply] <;> ring
  have hw_prob : IsProbDist (fun _ : CompanyIndex ![2, 2] ↦ (1 / 4 : ℝ)) := by
    refine isProbDist_iff.mpr ⟨fun _ ↦ by norm_num, ?_⟩
    rw [Fintype.sum_sigma (f := fun _ : CompanyIndex ![2, 2] ↦ (1 / 4 : ℝ))]
    simp [Fin.sum_univ_two]; norm_num
  have hw_all : ∀ q ∈ economySpace L k (S : Set (EuclideanSpace ℝ (Fin 2))) ![2, 2],
      IsProbDist (w q) ∧ ∀ idx, 0 < w q idx := fun _ _ ↦ ⟨hw_prob, fun _ ↦ by norm_num⟩
  have hp_mem : p ∈ economySpace L k (S : Set (EuclideanSpace ℝ (Fin 2))) ![2, 2] := by
    refine (mem_economySpace_iff L k (S : Set (EuclideanSpace ℝ (Fin 2))) ![2, 2] p).mpr
      ⟨fun b a ↦ by fin_cases b <;> fin_cases a <;> simp [p, loc, S],
       fun b a₁ a₂ heq ↦ by
         fin_cases b <;> fin_cases a₁ <;> fin_cases a₂ <;>
           simp [p, loc, hpt_inj.eq_iff] at heq ⊢ <;> norm_num at heq⟩
  have hVT : IsVonThunenPlacement L k p := fun b a ↦ by
    have hval : p.2 b a = L b (p.1 b a) - k b (p.1 b a) ∧
        ∀ β : Fin 2, L β (p.1 b a) - k β (p.1 b a) ≤ L b (p.1 b a) - k b (p.1 b a) := by
      fin_cases b <;> fin_cases a <;>
        (refine ⟨by simp [p, loc, rent, hL, hpt_norm]; norm_num, fun β ↦ ?_⟩;
         (fin_cases β <;> simp [p, loc, hL, hpt_norm]); norm_num)
    exact ⟨hval.1, ((idealRent_eq_iff L k b (p.1 b a)).mpr hval.2).symm⟩
  exact ⟨S, L, k, w, p, hScard, hw_all, hp_mem, hVT,
    (minimizes_costs_iff_isVonThunenPlacement L k (S : Set (EuclideanSpace ℝ (Fin 2))) 0 0 0
      w w w hp_mem hw_all hw_all hw_all
      (fun _ _ b _ ↦ zero_lt_tenantUnitCost_of_lt L k b _ _)
      (fun _ _ b _ ↦ zero_lt_renterCommodityLoss_of_lt L k b _ _)
      (fun _ _ _ _ ↦ zero_lt_renterMarketLoss_of_lt L k _ _)).mpr hVT⟩

end Papers.arxiv_2407_02181
