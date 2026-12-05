module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed S. Alahmed, Guido Cavraro, Andrey
   Bernstein, Lang Tong, "A Decentralized Market Mechanism for Energy Communities under
   Operating Envelopes", arXiv:2402.17201 (v1), https://arxiv.org/abs/2402.17201v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

import Mathlib.Analysis.Calculus.Deriv.Slope
import Papers.arxiv_2402_17201.UtilityCalculus

/-!
# Energy Community Model, Axiomatic Pricing, and Stackelberg Game

Core mathematical model for energy communities under DSO-imposed aggregate and member-level
operating envelopes (OEs) and net energy metering (NEM X), formalizing Section II of
`arXiv:2402.17201v1` (`ECmodel.tex`).

## Main declarations

- `EnergyCommunity`: community members, device bundles, utility functions, NEM X buy/sell rates,
  member-level OEs, and aggregate OEs.
- `totalCons`, `memberBox`, `netCons`, `aggCons`, `aggNetCons`, `rTotal`, `memberUtility`:
  consumption, renewable generation, net consumption, and additive utility maps on
  `EuclideanSpace ℝ κ`.
- `nemPrice`, `nemPayment`: the DSO's NEM X tariff and payment function.
- `PricingPolicy`, `memberSurplus`, `benchmarkSurplus`: two-part pricing rules and surplus
  functions.
- `HasUniformVolumetricCharge`, `IsMonotoneCostCausing`, `IsIndividuallyRational`,
  `IsProfitNeutral`, `ConformsCostCausation`: Axioms 1--4 and the cost-causation principle.
- `IsFollowerOptimal`, `IsAdmissibleMechanism`, `expectedWelfare`, `IsStackelbergEquilibrium`:
  bi-level Stackelberg formulation on a probability space.

## Source correspondence

- `ECmodel.tex` §II-A and §II-B:
  `EnergyCommunity`, `totalCons`, `memberBox`, `netCons`, `aggCons`, `aggNetCons`, `memberUtility`.
- `ECmodel.tex` §II-C (`\label{subsec:benchamrk}`, `\eqref{eq:Pcommunity}`,
  `\eqref{eq:SurplusBench}`, `\eqref{eq:BenchmarkProblem}`): `nemPrice`, `nemPayment`,
  `benchmarkSurplus`, `IsBenchmarkFeasible`, `MemberRealizable`.
- `ECmodel.tex` §II-D (`\label{subsec:costCausation}`, Axioms 1--4, Definition 1):
  `HasUniformVolumetricCharge`, `IsMonotoneCostCausing`, `IsIndividuallyRational`,
  `IsProfitNeutral`, `ConformsCostCausation`.
- `ECmodel.tex` §II-E: `IsFollowerOptimal`, `IsAdmissibleMechanism`,
  `expectedWelfare`, `IsStackelbergEquilibrium`.

## Formalization Notes

None in the model definitions; the domain notation `r_i \in \mathbb{R}_+^K` in
`ECmodel.tex:184` is typed faithfully as scalar `r_i : ℝ`.
-/

public section

namespace Papers.arxiv_2402_17201

open MeasureTheory Set Filter
open scoped Topology

section CommunityModel

/-! ### Energy community structure, resources, and NEM X tariff -/

/-- An energy community with member index `ι` and device bundle index `κ`, comprising NEM X
retail/export rates, per-device consumption box `[dLo i k, dHi i k]`, member-level and aggregate
operating envelopes, and additive strongly concave differentiable non-decreasing device
utilities. -/
@[ext]
structure EnergyCommunity (ι κ : Type*) [Fintype ι] [Fintype κ] where
  /-- NEM X buy (retail) rate `π⁺`. -/
  buyRate : ℝ
  /-- NEM X sell (export) rate `π⁻`. -/
  sellRate : ℝ
  /-- Nonnegativity of the export rate (`π⁻ ≥ 0`). -/
  sell_nonneg : 0 ≤ sellRate
  /-- No-arbitrage rate ordering (`π⁻ ≤ π⁺`). -/
  sell_le_buy : sellRate ≤ buyRate
  /-- Lower consumption limit `d̲_{ik}` for member `i` and device `k`. -/
  dLo : ι → κ → ℝ
  /-- Upper consumption limit `d̄_{ik}` for member `i` and device `k`. -/
  dHi : ι → κ → ℝ
  /-- Nonnegativity of device consumption lower bounds (`0 ≤ d̲_{ik}`). -/
  dLo_nonneg : ∀ i k, 0 ≤ dLo i k
  /-- Compatibility of device consumption bounds (`d̲_{ik} ≤ d̄_{ik}`). -/
  dLo_le_dHi : ∀ i k, dLo i k ≤ dHi i k
  /-- Member-level export operating envelope `z̲_i ≤ 0`. -/
  zLo : ι → ℝ
  /-- Member-level import operating envelope `z̄_i ≥ 0`. -/
  zHi : ι → ℝ
  /-- Nonpositivity of member export envelopes (`z̲_i ≤ 0`). -/
  zLo_nonpos : ∀ i, zLo i ≤ 0
  /-- Nonnegativity of member import envelopes (`0 ≤ z̄_i`). -/
  zHi_nonneg : ∀ i, 0 ≤ zHi i
  /-- Aggregate export operating envelope `z̲_𝒩 ≤ 0` at the PCC. -/
  aggZLo : ℝ
  /-- Aggregate import operating envelope `z̄_𝒩 ≥ 0` at the PCC. -/
  aggZHi : ℝ
  /-- Nonpositivity of the aggregate export envelope (`z̲_𝒩 ≤ 0`). -/
  aggZLo_nonpos : aggZLo ≤ 0
  /-- Nonnegativity of the aggregate import envelope (`0 ≤ z̄_𝒩`). -/
  aggZHi_nonneg : 0 ≤ aggZHi
  /-- Compatibility of aggregate and member import envelopes (`∑ i, z̄_i ≤ z̄_𝒩`). -/
  sum_zHi_le : ∑ i, zHi i ≤ aggZHi
  /-- Compatibility of aggregate and member export envelopes (`z̲_𝒩 ≤ ∑ i, z̲_i`). -/
  aggZLo_le_sum : aggZLo ≤ ∑ i, zLo i
  /-- Separable device utility function `U_{ik}`. -/
  utility : ι → κ → ℝ → ℝ
  /-- Marginal utility function `L_{ik} = U'_{ik}`. -/
  margUtil : ι → κ → ℝ → ℝ
  /-- Strong-concavity modulus `m_{ik} > 0` on `[d̲_{ik}, d̄_{ik}]`. -/
  modulus : ι → κ → ℝ
  /-- Positivity of strong-concavity moduli. -/
  modulus_pos : ∀ i k, 0 < modulus i k
  /-- Differentiability `HasDerivAt (U_{ik}) (L_{ik} d) d` on `[d̲_{ik}, d̄_{ik}]`. -/
  hasDerivAt_utility : ∀ i k, ∀ d ∈ Set.Icc (dLo i k) (dHi i k),
    HasDerivAt (utility i k) (margUtil i k d) d
  /-- Continuity of marginal utility `L_{ik}` on `[d̲_{ik}, d̄_{ik}]`. -/
  continuousOn_margUtil : ∀ i k, ContinuousOn (margUtil i k) (Set.Icc (dLo i k) (dHi i k))
  /-- Strong concavity of `U_{ik}` on `[d̲_{ik}, d̄_{ik}]`. -/
  strongConcaveOn_utility : ∀ i k, StrongConcaveOn (Set.Icc (dLo i k) (dHi i k))
    (modulus i k) (utility i k)
  /-- Non-decreasing utility `U_{ik}` on `[0, ∞)`. -/
  monotoneOn_utility : ∀ i k, MonotoneOn (utility i k) (Set.Ici 0)

namespace EnergyCommunity

variable {ι κ : Type*} [Fintype ι] [Fintype κ] (P : EnergyCommunity ι κ)

/-- Nonnegativity of the retail buy rate (`0 ≤ π⁺`). -/
theorem buy_nonneg : 0 ≤ P.buyRate :=
  P.sell_nonneg.trans P.sell_le_buy

/-- Marginal utility `L_{ik} d` is nonnegative on `[d̲_{ik}, d̄_{ik}]` because `U_{ik}` is
non-decreasing on `[0, ∞)`. -/
theorem margUtil_nonneg {i : ι} {k : κ} {d : ℝ} (hd : d ∈ Set.Icc (P.dLo i k) (P.dHi i k)) :
    0 ≤ P.margUtil i k d := by
  have hdHi_mem : P.dHi i k ∈ Set.Icc (P.dLo i k) (P.dHi i k) := ⟨P.dLo_le_dHi i k, le_rfl⟩
  have hanti : StrictAntiOn (P.margUtil i k) (Set.Icc (P.dLo i k) (P.dHi i k)) :=
    margUtil_strictAntiOn (P.modulus_pos i k) (P.strongConcaveOn_utility i k)
      (P.hasDerivAt_utility i k)
  have hle_end : P.margUtil i k (P.dHi i k) ≤ P.margUtil i k d :=
    hanti.antitoneOn hd hdHi_mem hd.2
  have hderiv := P.hasDerivAt_utility i k (P.dHi i k) hdHi_mem
  have htend : Tendsto (slope (P.utility i k) (P.dHi i k)) (𝓝[>] (P.dHi i k))
      (𝓝 (P.margUtil i k (P.dHi i k))) :=
    (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1 hderiv.hasDerivWithinAt
  have hnonneg_slope : ∀ᶠ y in 𝓝[>] (P.dHi i k), 0 ≤ slope (P.utility i k) (P.dHi i k) y := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hgt : P.dHi i k < y := hy
    have h0_le_hi : 0 ≤ P.dHi i k := (P.dLo_nonneg i k).trans (P.dLo_le_dHi i k)
    have h0_le_y : 0 ≤ y := h0_le_hi.trans hgt.le
    have hU : P.utility i k (P.dHi i k) ≤ P.utility i k y :=
      P.monotoneOn_utility i k h0_le_hi h0_le_y hgt.le
    rw [slope_def_field]
    exact div_nonneg (sub_nonneg.mpr hU) (sub_nonneg.mpr hgt.le)
  exact (ge_of_tendsto htend hnonneg_slope).trans hle_end

/-- Continuity of `U_{ik}` on `[d̲_{ik}, d̄_{ik}]`. -/
theorem continuousOn_utility (i : ι) (k : κ) :
    ContinuousOn (P.utility i k) (Set.Icc (P.dLo i k) (P.dHi i k)) :=
  fun d hd ↦ (P.hasDerivAt_utility i k d hd).continuousAt.continuousWithinAt

/-- Total device consumption `1ᵀ d_i = ∑ k, d_{ik}` for `d : EuclideanSpace ℝ κ`. -/
def totalCons (d : EuclideanSpace ℝ κ) : ℝ := ∑ k, d k

theorem totalCons_def (d : EuclideanSpace ℝ κ) : totalCons d = ∑ k, d k := by
  unfold totalCons; rfl

/-- Device bundle constraint set `𝒟_i = [d̲_i, d̄_i]` in `EuclideanSpace ℝ κ`. -/
def memberBox (i : ι) : Set (EuclideanSpace ℝ κ) :=
  {d | ∀ k, d k ∈ Set.Icc (P.dLo i k) (P.dHi i k)}

theorem memberBox_def (i : ι) :
    P.memberBox i = {d | ∀ k, d k ∈ Set.Icc (P.dLo i k) (P.dHi i k)} := by
  unfold memberBox; rfl

@[simp, grind =]
theorem mem_memberBox_iff {i : ι} {d : EuclideanSpace ℝ κ} :
    d ∈ P.memberBox i ↔ ∀ k, d k ∈ Set.Icc (P.dLo i k) (P.dHi i k) := by
  rw [memberBox_def]; rfl

/-- Lower bound consumption vector `d̲_i` in `EuclideanSpace ℝ κ`. -/
def dLoVec (i : ι) : EuclideanSpace ℝ κ := WithLp.toLp 2 (P.dLo i)

theorem dLoVec_def (i : ι) : P.dLoVec i = WithLp.toLp 2 (P.dLo i) := by
  unfold dLoVec; rfl

@[simp, grind =]
theorem dLoVec_apply (i : ι) (k : κ) : P.dLoVec i k = P.dLo i k := by
  rw [dLoVec_def]

theorem dLoVec_mem_memberBox (i : ι) : P.dLoVec i ∈ P.memberBox i := by
  rw [mem_memberBox_iff]
  intro k
  rw [dLoVec_apply]
  exact ⟨le_rfl, P.dLo_le_dHi i k⟩

/-- Upper bound consumption vector `d̄_i` in `EuclideanSpace ℝ κ`. -/
def dHiVec (i : ι) : EuclideanSpace ℝ κ := WithLp.toLp 2 (P.dHi i)

theorem dHiVec_def (i : ι) : P.dHiVec i = WithLp.toLp 2 (P.dHi i) := by
  unfold dHiVec; rfl

@[simp, grind =]
theorem dHiVec_apply (i : ι) (k : κ) : P.dHiVec i k = P.dHi i k := by
  rw [dHiVec_def]

theorem dHiVec_mem_memberBox (i : ι) : P.dHiVec i ∈ P.memberBox i := by
  rw [mem_memberBox_iff]
  intro k
  rw [dHiVec_apply]
  exact ⟨P.dLo_le_dHi i k, le_rfl⟩

/-- Member net consumption `z_i = 1ᵀ d_i - r_i`. -/
def netCons (d : EuclideanSpace ℝ κ) (r : ℝ) : ℝ := totalCons d - r

theorem netCons_def (d : EuclideanSpace ℝ κ) (r : ℝ) : netCons d r = totalCons d - r := by
  unfold netCons; rfl

/-- Aggregate renewable generation `r_𝒩 = ∑ i, r_i`. -/
def rTotal (r : ι → ℝ) : ℝ := ∑ i, r i

theorem rTotal_def (r : ι → ℝ) : rTotal r = ∑ i, r i := by
  unfold rTotal; rfl

/-- Community aggregate consumption `d_𝒩 = ∑ i, 1ᵀ d_i`. -/
def aggCons (d : ι → EuclideanSpace ℝ κ) : ℝ := ∑ i, totalCons (d i)

theorem aggCons_def (d : ι → EuclideanSpace ℝ κ) : aggCons d = ∑ i, totalCons (d i) := by
  unfold aggCons; rfl

/-- Community aggregate net consumption `z_𝒩 = ∑ i, (1ᵀ d_i - r_i) = d_𝒩 - r_𝒩`. -/
def aggNetCons (d : ι → EuclideanSpace ℝ κ) (r : ι → ℝ) : ℝ := ∑ i, netCons (d i) (r i)

theorem aggNetCons_def (d : ι → EuclideanSpace ℝ κ) (r : ι → ℝ) :
    aggNetCons d r = ∑ i, netCons (d i) (r i) := by
  unfold aggNetCons; rfl

theorem aggNetCons_eq_sub (d : ι → EuclideanSpace ℝ κ) (r : ι → ℝ) :
    aggNetCons d r = aggCons d - rTotal r := by
  simp only [aggNetCons_def, netCons_def, aggCons_def, rTotal_def, Finset.sum_sub_distrib]

/-- Additive utility `U_i(d_i) = ∑ k, U_{ik}(d_{ik})`. -/
def memberUtility (i : ι) (d : EuclideanSpace ℝ κ) : ℝ := ∑ k, P.utility i k (d k)

theorem memberUtility_def (i : ι) (d : EuclideanSpace ℝ κ) :
    P.memberUtility i d = ∑ k, P.utility i k (d k) := by
  unfold memberUtility; rfl

/-- Sum of lower consumption bounds for member `i`. -/
def memberDLo (i : ι) : ℝ := ∑ k, P.dLo i k

theorem memberDLo_def (i : ι) : P.memberDLo i = ∑ k, P.dLo i k := by
  unfold memberDLo; rfl

/-- Sum of upper consumption bounds for member `i`. -/
def memberDHi (i : ι) : ℝ := ∑ k, P.dHi i k

theorem memberDHi_def (i : ι) : P.memberDHi i = ∑ k, P.dHi i k := by
  unfold memberDHi; rfl

/-- Aggregate lower consumption bound `∑ i, ∑ k, d̲_{ik}`. -/
def aggDLo : ℝ := ∑ i, P.memberDLo i

theorem aggDLo_def : P.aggDLo = ∑ i, P.memberDLo i := by
  unfold aggDLo; rfl

/-- Aggregate upper consumption bound `∑ i, ∑ k, d̄_{ik}`. -/
def aggDHi : ℝ := ∑ i, P.memberDHi i

theorem aggDHi_def : P.aggDHi = ∑ i, P.memberDHi i := by
  unfold aggDHi; rfl

theorem memberDLo_nonneg (i : ι) : 0 ≤ P.memberDLo i := by
  rw [memberDLo_def]
  exact Finset.sum_nonneg fun k _ ↦ P.dLo_nonneg i k

theorem memberDLo_le_memberDHi (i : ι) : P.memberDLo i ≤ P.memberDHi i := by
  rw [memberDLo_def, memberDHi_def]
  exact Finset.sum_le_sum fun k _ ↦ P.dLo_le_dHi i k

theorem aggDLo_nonneg : 0 ≤ P.aggDLo := by
  rw [aggDLo_def]
  exact Finset.sum_nonneg fun i _ ↦ P.memberDLo_nonneg i

theorem aggDLo_le_aggDHi : P.aggDLo ≤ P.aggDHi := by
  rw [aggDLo_def, aggDHi_def]
  exact Finset.sum_le_sum fun i _ ↦ P.memberDLo_le_memberDHi i

theorem totalCons_mem_Icc_of_mem_memberBox {i : ι} {d : EuclideanSpace ℝ κ}
    (hd : d ∈ P.memberBox i) :
    totalCons d ∈ Set.Icc (P.memberDLo i) (P.memberDHi i) := by
  rw [mem_memberBox_iff] at hd
  rw [totalCons_def, memberDLo_def, memberDHi_def]
  exact ⟨Finset.sum_le_sum fun k _ ↦ (hd k).1, Finset.sum_le_sum fun k _ ↦ (hd k).2⟩

/-- NEM X volumetric rate `π^{NEM}(z)` (`buyRate` when `z ≥ 0`, `sellRate` when `z < 0`). -/
noncomputable def nemPrice (z : ℝ) : ℝ := if 0 ≤ z then P.buyRate else P.sellRate

theorem nemPrice_def (z : ℝ) :
    P.nemPrice z = if 0 ≤ z then P.buyRate else P.sellRate := by
  unfold nemPrice; rfl

theorem nemPrice_of_nonneg {z : ℝ} (hz : 0 ≤ z) : P.nemPrice z = P.buyRate := by
  rw [nemPrice_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hz h

theorem nemPrice_of_neg {z : ℝ} (hz : z < 0) : P.nemPrice z = P.sellRate := by
  rw [nemPrice_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hz)

/-- NEM X payment function `P^{NEM}(z) = π^{NEM}(z) * z`. -/
noncomputable def nemPayment (z : ℝ) : ℝ := P.nemPrice z * z

theorem nemPayment_def (z : ℝ) : P.nemPayment z = P.nemPrice z * z := by
  unfold nemPayment; rfl

theorem nemPayment_of_nonneg {z : ℝ} (hz : 0 ≤ z) : P.nemPayment z = P.buyRate * z := by
  rw [nemPayment_def, P.nemPrice_of_nonneg hz]

theorem nemPayment_of_neg {z : ℝ} (hz : z < 0) : P.nemPayment z = P.sellRate * z := by
  rw [nemPayment_def, P.nemPrice_of_neg hz]

theorem nemPayment_of_nonpos {z : ℝ} (hz : z ≤ 0) : P.nemPayment z = P.sellRate * z := by
  rcases eq_or_lt_of_le hz with rfl | hlt
  · simp [nemPayment_def]
  · exact P.nemPayment_of_neg hlt

@[simp]
theorem nemPayment_zero : P.nemPayment 0 = 0 := by
  simp [nemPayment_def]

/-- Exact max-of-linear representation `P^{NEM}(z) = max (π⁺ * z) (π⁻ * z)`. -/
theorem nemPayment_eq_max (z : ℝ) :
    P.nemPayment z = max (P.buyRate * z) (P.sellRate * z) := by
  by_cases hz : 0 ≤ z
  · rw [P.nemPayment_of_nonneg hz, max_eq_left]
    exact mul_le_mul_of_nonneg_right P.sell_le_buy hz
  · have hneg : z < 0 := lt_of_not_ge hz
    rw [P.nemPayment_of_neg hneg, max_eq_right]
    exact mul_le_mul_of_nonpos_right P.sell_le_buy hneg.le

/-- Any price `p ∈ [π⁻, π⁺]` satisfies `p * z ≤ P^{NEM}(z)` for all `z : ℝ`. -/
theorem mul_le_nemPayment_of_mem_Icc {p : ℝ} (hp : p ∈ Set.Icc P.sellRate P.buyRate) (z : ℝ) :
    p * z ≤ P.nemPayment z := by
  rw [P.nemPayment_eq_max]
  by_cases hz : 0 ≤ z
  · exact le_max_of_le_left (mul_le_mul_of_nonneg_right hp.2 hz)
  · exact le_max_of_le_right (mul_le_mul_of_nonpos_right hp.1 (le_of_not_ge hz))

/-- NEM X payment is continuous on `ℝ`. -/
theorem continuous_nemPayment : Continuous P.nemPayment := by
  have heq : P.nemPayment = fun z ↦ max (P.buyRate * z) (P.sellRate * z) :=
    funext P.nemPayment_eq_max
  rw [heq]
  exact (continuous_const.mul continuous_id).max (continuous_const.mul continuous_id)

/-- Linear growth bound `|P^{NEM}(z)| ≤ π⁺ * |z|`. -/
theorem abs_nemPayment_le (z : ℝ) : |P.nemPayment z| ≤ P.buyRate * |z| := by
  by_cases hz : 0 ≤ z
  · rw [P.nemPayment_of_nonneg hz, abs_of_nonneg (mul_nonneg P.buy_nonneg hz), abs_of_nonneg hz]
  · have hneg : z < 0 := lt_of_not_ge hz
    rw [P.nemPayment_of_neg hneg, abs_mul, abs_of_nonneg P.sell_nonneg]
    exact mul_le_mul_of_nonneg_right P.sell_le_buy (abs_nonneg z)

end EnergyCommunity

/-! ### Pricing policies, surpluses, feasibility, axioms, and Stackelberg equilibrium -/

/-- A two-part pricing policy `χ` mapping a renewable realization `r : ι → ℝ` to per-member
volumetric charges `volumetric r i : ℝ → ℝ` and non-volumetric charges `nonVolumetric r i : ℝ`
(so total payment is `volumetric r i z + nonVolumetric r i`). -/
@[ext]
structure PricingPolicy (ι : Type*) where
  /-- Volumetric payment function `P̃_i^χ(r; z_i)`. -/
  volumetric : (ι → ℝ) → ι → ℝ → ℝ
  /-- Non-volumetric (lump-sum) charge; rewards correspond to negative values. -/
  nonVolumetric : (ι → ℝ) → ι → ℝ

namespace PricingPolicy

/-- Total payment `P_i^χ(r; z) = P̃_i^χ(r; z) + nonVolumetric r i`. -/
def payment {ι : Type*} (χ : PricingPolicy ι) (r : ι → ℝ) (i : ι) (z : ℝ) : ℝ :=
  χ.volumetric r i z + χ.nonVolumetric r i

theorem payment_def {ι : Type*} (χ : PricingPolicy ι) (r : ι → ℝ) (i : ι) (z : ℝ) :
    χ.payment r i z = χ.volumetric r i z + χ.nonVolumetric r i := by
  unfold payment; rfl

end PricingPolicy

section VolumetricAxioms

variable {ι : Type*}

/-- Uniform volumetric charge across community members (`z_1 = z_2 ⇒ P̃_i(z_1) = P̃_j(z_2)`). -/
def HasUniformVolumetricCharge (χ : PricingPolicy ι) (r : ι → ℝ) : Prop :=
  ∀ i j : ι, ∀ z₁ z₂ : ℝ, z₁ = z₂ → χ.volumetric r i z₁ = χ.volumetric r j z₂

theorem hasUniformVolumetricCharge_def (χ : PricingPolicy ι) (r : ι → ℝ) :
    HasUniformVolumetricCharge χ r =
      (∀ i j : ι, ∀ z₁ z₂ : ℝ, z₁ = z₂ → χ.volumetric r i z₁ = χ.volumetric r j z₂) := by
  unfold HasUniformVolumetricCharge; rfl

@[simp, grind =]
theorem hasUniformVolumetricCharge_iff {χ : PricingPolicy ι} {r : ι → ℝ} :
    HasUniformVolumetricCharge χ r ↔
      ∀ i j : ι, ∀ z₁ z₂ : ℝ, z₁ = z₂ → χ.volumetric r i z₁ = χ.volumetric r j z₂ := by
  rw [hasUniformVolumetricCharge_def]

/-- Monotonicity and cost-causation of the volumetric payment (`Monotone (P̃_i^χ)` and
`P̃_i^χ(0) = 0`). -/
def IsMonotoneCostCausing (χ : PricingPolicy ι) (r : ι → ℝ) : Prop :=
  ∀ i : ι, Monotone (χ.volumetric r i) ∧ χ.volumetric r i 0 = 0

theorem isMonotoneCostCausing_def (χ : PricingPolicy ι) (r : ι → ℝ) :
    IsMonotoneCostCausing χ r =
      (∀ i : ι, Monotone (χ.volumetric r i) ∧ χ.volumetric r i 0 = 0) := by
  unfold IsMonotoneCostCausing; rfl

@[simp, grind =]
theorem isMonotoneCostCausing_iff {χ : PricingPolicy ι} {r : ι → ℝ} :
    IsMonotoneCostCausing χ r ↔
      ∀ i : ι, Monotone (χ.volumetric r i) ∧ χ.volumetric r i 0 = 0 := by
  rw [isMonotoneCostCausing_def]

end VolumetricAxioms

namespace EnergyCommunity

variable {ι κ : Type*} [Fintype ι] [Fintype κ] (P : EnergyCommunity ι κ)

/-- Community member surplus `S_i^χ(d_i | r) = U_i(d_i) - P_i^χ(r; 1ᵀ d_i - r_i)`. -/
def memberSurplus (χ : PricingPolicy ι) (r : ι → ℝ) (i : ι) (d : EuclideanSpace ℝ κ) : ℝ :=
  P.memberUtility i d - χ.payment r i (netCons d (r i))

theorem memberSurplus_def (χ : PricingPolicy ι) (r : ι → ℝ) (i : ι)
    (d : EuclideanSpace ℝ κ) :
    P.memberSurplus χ r i d = P.memberUtility i d - χ.payment r i (netCons d (r i)) := by
  unfold memberSurplus; rfl

/-- Benchmark standalone prosumer surplus
`S_i^{NEM}(d_i | r_i) = U_i(d_i) - P^{NEM}(1ᵀ d_i - r_i)`. -/
noncomputable def benchmarkSurplus (i : ι) (r_i : ℝ) (d : EuclideanSpace ℝ κ) : ℝ :=
  P.memberUtility i d - P.nemPayment (netCons d r_i)

theorem benchmarkSurplus_def (i : ι) (r_i : ℝ) (d : EuclideanSpace ℝ κ) :
    P.benchmarkSurplus i r_i d = P.memberUtility i d - P.nemPayment (netCons d r_i) := by
  unfold benchmarkSurplus; rfl

/-- Feasibility for a benchmark standalone prosumer: `d ∈ 𝒟_i` and `1ᵀ d - r_i ∈ [z̲_i, z̄_i]`. -/
def IsBenchmarkFeasible (i : ι) (r_i : ℝ) (d : EuclideanSpace ℝ κ) : Prop :=
  d ∈ P.memberBox i ∧ netCons d r_i ∈ Set.Icc (P.zLo i) (P.zHi i)

theorem isBenchmarkFeasible_def (i : ι) (r_i : ℝ) (d : EuclideanSpace ℝ κ) :
    P.IsBenchmarkFeasible i r_i d =
      (d ∈ P.memberBox i ∧ netCons d r_i ∈ Set.Icc (P.zLo i) (P.zHi i)) := by
  unfold IsBenchmarkFeasible; rfl

@[simp, grind =]
theorem isBenchmarkFeasible_iff {i : ι} {r_i : ℝ} {d : EuclideanSpace ℝ κ} :
    P.IsBenchmarkFeasible i r_i d ↔
      d ∈ P.memberBox i ∧ netCons d r_i ∈ Set.Icc (P.zLo i) (P.zHi i) := by
  rw [isBenchmarkFeasible_def]

/-- Feasibility for centralized aggregate-OE community operation:
`∀ i, d i ∈ 𝒟_i` and `z_𝒩 ∈ [z̲_𝒩, z̄_𝒩]`. -/
def IsAggregateOEFeasible (r : ι → ℝ) (d : ι → EuclideanSpace ℝ κ) : Prop :=
  (∀ i, d i ∈ P.memberBox i) ∧ aggNetCons d r ∈ Set.Icc P.aggZLo P.aggZHi

theorem isAggregateOEFeasible_def (r : ι → ℝ) (d : ι → EuclideanSpace ℝ κ) :
    P.IsAggregateOEFeasible r d =
      ((∀ i, d i ∈ P.memberBox i) ∧ aggNetCons d r ∈ Set.Icc P.aggZLo P.aggZHi) := by
  unfold IsAggregateOEFeasible; rfl

@[simp, grind =]
theorem isAggregateOEFeasible_iff {r : ι → ℝ} {d : ι → EuclideanSpace ℝ κ} :
    P.IsAggregateOEFeasible r d ↔
      (∀ i, d i ∈ P.memberBox i) ∧ aggNetCons d r ∈ Set.Icc P.aggZLo P.aggZHi := by
  rw [isAggregateOEFeasible_def]

/-- Standing feasibility condition for benchmark prosumer `i` at generation `r_i ≥ 0`:
`z̄_i ≥ 1ᵀ d̲_i - r_i` and `z̲_i ≤ 1ᵀ d̄_i - r_i`. -/
def MemberRealizable (i : ι) (r_i : ℝ) : Prop :=
  0 ≤ r_i ∧ P.memberDLo i - r_i ≤ P.zHi i ∧ P.zLo i ≤ P.memberDHi i - r_i

theorem memberRealizable_def (i : ι) (r_i : ℝ) :
    P.MemberRealizable i r_i =
      (0 ≤ r_i ∧ P.memberDLo i - r_i ≤ P.zHi i ∧ P.zLo i ≤ P.memberDHi i - r_i) := by
  unfold MemberRealizable; rfl

@[simp, grind =]
theorem memberRealizable_iff {i : ι} {r_i : ℝ} :
    P.MemberRealizable i r_i ↔
      0 ≤ r_i ∧ P.memberDLo i - r_i ≤ P.zHi i ∧ P.zLo i ≤ P.memberDHi i - r_i := by
  rw [memberRealizable_def]

/-- Standing feasibility across all community members for realization `r : ι → ℝ`. -/
def CommunityRealizable (r : ι → ℝ) : Prop :=
  ∀ i, P.MemberRealizable i (r i)

theorem communityRealizable_def (r : ι → ℝ) :
    P.CommunityRealizable r = (∀ i, P.MemberRealizable i (r i)) := by
  unfold CommunityRealizable; rfl

@[simp, grind =]
theorem communityRealizable_iff {r : ι → ℝ} :
    P.CommunityRealizable r ↔ ∀ i, P.MemberRealizable i (r i) := by
  rw [communityRealizable_def]

/-- Under `CommunityRealizable P r`, the aggregate generation satisfies
`aggDLo ≤ r_𝒩 + aggZHi` and `r_𝒩 + aggZLo ≤ aggDHi`. -/
theorem aggDLo_le_rTotal_add_aggZHi {r : ι → ℝ} (hr : P.CommunityRealizable r) :
    P.aggDLo ≤ rTotal r + P.aggZHi := by
  rw [communityRealizable_iff] at hr
  calc
    P.aggDLo = ∑ i, P.memberDLo i := P.aggDLo_def
    _ ≤ ∑ i, (r i + P.zHi i) := Finset.sum_le_sum fun i _ ↦ by linarith [(hr i).2.1]
    _ = rTotal r + ∑ i, P.zHi i := by rw [Finset.sum_add_distrib, rTotal_def]
    _ ≤ rTotal r + P.aggZHi := add_le_add_right P.sum_zHi_le (rTotal r)

/-- Under `CommunityRealizable P r`, `r_𝒩 + aggZLo ≤ aggDHi`. -/
theorem rTotal_add_aggZLo_le_aggDHi {r : ι → ℝ} (hr : P.CommunityRealizable r) :
    rTotal r + P.aggZLo ≤ P.aggDHi := by
  rw [communityRealizable_iff] at hr
  calc
    rTotal r + P.aggZLo ≤ rTotal r + ∑ i, P.zLo i :=
      add_le_add_right P.aggZLo_le_sum (rTotal r)
    _ = ∑ i, (r i + P.zLo i) := by rw [rTotal_def, Finset.sum_add_distrib]
    _ ≤ ∑ i, P.memberDHi i := Finset.sum_le_sum fun i _ ↦ by linarith [(hr i).2.2]
    _ = P.aggDHi := P.aggDHi_def.symm

/-- Individual rationality relative to the standalone benchmark surplus for every member `i`:
each `d i` lies in `𝒟_i` and dominates every benchmark-feasible bundle `db`. -/
def IsIndividuallyRational (χ : PricingPolicy ι) (r : ι → ℝ)
    (d : ι → EuclideanSpace ℝ κ) : Prop :=
  ∀ i : ι, d i ∈ P.memberBox i ∧
    ∀ db, P.IsBenchmarkFeasible i (r i) db →
      P.benchmarkSurplus i (r i) db ≤ P.memberSurplus χ r i (d i)

theorem isIndividuallyRational_def (χ : PricingPolicy ι) (r : ι → ℝ)
    (d : ι → EuclideanSpace ℝ κ) :
    P.IsIndividuallyRational χ r d =
      (∀ i : ι, d i ∈ P.memberBox i ∧
        ∀ db, P.IsBenchmarkFeasible i (r i) db →
          P.benchmarkSurplus i (r i) db ≤ P.memberSurplus χ r i (d i)) := by
  unfold IsIndividuallyRational; rfl

@[simp, grind =]
theorem isIndividuallyRational_iff {χ : PricingPolicy ι} {r : ι → ℝ}
    {d : ι → EuclideanSpace ℝ κ} :
    P.IsIndividuallyRational χ r d ↔
      ∀ i : ι, d i ∈ P.memberBox i ∧
        ∀ db, P.IsBenchmarkFeasible i (r i) db →
          P.benchmarkSurplus i (r i) db ≤ P.memberSurplus χ r i (d i) := by
  rw [isIndividuallyRational_def]

/-- Operator profit neutrality (budget balance) at consumption profile `d`:
`∑ i, P_i^χ(r; z_i) = P^{NEM}(∑ i, z_i)`. -/
def IsProfitNeutral (χ : PricingPolicy ι) (r : ι → ℝ) (d : ι → EuclideanSpace ℝ κ) : Prop :=
  ∑ i, χ.payment r i (netCons (d i) (r i)) = P.nemPayment (aggNetCons d r)

theorem isProfitNeutral_def (χ : PricingPolicy ι) (r : ι → ℝ) (d : ι → EuclideanSpace ℝ κ) :
    P.IsProfitNeutral χ r d =
      (∑ i, χ.payment r i (netCons (d i) (r i)) = P.nemPayment (aggNetCons d r)) := by
  unfold IsProfitNeutral; rfl

@[simp, grind =]
theorem isProfitNeutral_iff {χ : PricingPolicy ι} {r : ι → ℝ}
    {d : ι → EuclideanSpace ℝ κ} :
    P.IsProfitNeutral χ r d ↔
      ∑ i, χ.payment r i (netCons (d i) (r i)) = P.nemPayment (aggNetCons d r) := by
  rw [isProfitNeutral_def]

/-- Conformity with the cost-causation principle: simultaneous satisfaction of uniform volumetric
charges, monotone cost-causing volumetric payments, individual rationality, and profit
neutrality. -/
def ConformsCostCausation (χ : PricingPolicy ι) (r : ι → ℝ)
    (d : ι → EuclideanSpace ℝ κ) : Prop :=
  HasUniformVolumetricCharge χ r ∧ IsMonotoneCostCausing χ r ∧
    P.IsIndividuallyRational χ r d ∧ P.IsProfitNeutral χ r d

theorem conformsCostCausation_def (χ : PricingPolicy ι) (r : ι → ℝ)
    (d : ι → EuclideanSpace ℝ κ) :
    P.ConformsCostCausation χ r d =
      (HasUniformVolumetricCharge χ r ∧ IsMonotoneCostCausing χ r ∧
        P.IsIndividuallyRational χ r d ∧ P.IsProfitNeutral χ r d) := by
  unfold ConformsCostCausation; rfl

@[simp, grind =]
theorem conformsCostCausation_iff {χ : PricingPolicy ι} {r : ι → ℝ}
    {d : ι → EuclideanSpace ℝ κ} :
    P.ConformsCostCausation χ r d ↔
      HasUniformVolumetricCharge χ r ∧ IsMonotoneCostCausing χ r ∧
        P.IsIndividuallyRational χ r d ∧ P.IsProfitNeutral χ r d := by
  rw [conformsCostCausation_def]

/-- Lower-level follower optimality: every member `i` maximizes its individual surplus over
`𝒟_i`. -/
def IsFollowerOptimal (χ : PricingPolicy ι) (r : ι → ℝ)
    (d : ι → EuclideanSpace ℝ κ) : Prop :=
  ∀ i : ι, d i ∈ P.memberBox i ∧
    ∀ d', d' ∈ P.memberBox i → P.memberSurplus χ r i d' ≤ P.memberSurplus χ r i (d i)

theorem isFollowerOptimal_def (χ : PricingPolicy ι) (r : ι → ℝ)
    (d : ι → EuclideanSpace ℝ κ) :
    P.IsFollowerOptimal χ r d =
      (∀ i : ι, d i ∈ P.memberBox i ∧
        ∀ d', d' ∈ P.memberBox i → P.memberSurplus χ r i d' ≤ P.memberSurplus χ r i (d i)) := by
  unfold IsFollowerOptimal; rfl

@[simp, grind =]
theorem isFollowerOptimal_iff {χ : PricingPolicy ι} {r : ι → ℝ}
    {d : ι → EuclideanSpace ℝ κ} :
    P.IsFollowerOptimal χ r d ↔
      ∀ i : ι, d i ∈ P.memberBox i ∧
        ∀ d', d' ∈ P.memberBox i → P.memberSurplus χ r i d' ≤ P.memberSurplus χ r i (d i) := by
  rw [isFollowerOptimal_def]

/-- Realization-wise admissibility of a leader-follower pair `(χ, ψ)` at `r`: follower
optimality, cost-causation conformity, and aggregate operating envelope feasibility. -/
def IsAdmissibleAt (χ : PricingPolicy ι) (ψ : (ι → ℝ) → ι → EuclideanSpace ℝ κ)
    (r : ι → ℝ) : Prop :=
  P.IsFollowerOptimal χ r (ψ r) ∧ P.ConformsCostCausation χ r (ψ r) ∧
    P.IsAggregateOEFeasible r (ψ r)

theorem isAdmissibleAt_def (χ : PricingPolicy ι) (ψ : (ι → ℝ) → ι → EuclideanSpace ℝ κ)
    (r : ι → ℝ) :
    P.IsAdmissibleAt χ ψ r =
      (P.IsFollowerOptimal χ r (ψ r) ∧ P.ConformsCostCausation χ r (ψ r) ∧
        P.IsAggregateOEFeasible r (ψ r)) := by
  unfold IsAdmissibleAt; rfl

@[simp, grind =]
theorem isAdmissibleAt_iff {χ : PricingPolicy ι} {ψ : (ι → ℝ) → ι → EuclideanSpace ℝ κ}
    {r : ι → ℝ} :
    P.IsAdmissibleAt χ ψ r ↔
      P.IsFollowerOptimal χ r (ψ r) ∧ P.ConformsCostCausation χ r (ψ r) ∧
        P.IsAggregateOEFeasible r (ψ r) := by
  rw [isAdmissibleAt_def]

/-- Stochastic admissibility of `(χ, ψ)` under a renewable process `R : Ω → ι → ℝ` on `(Ω, ℙ)`
with integrable member surpluses. -/
def IsAdmissibleMechanism {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    (R : Ω → ι → ℝ) (χ : PricingPolicy ι) (ψ : (ι → ℝ) → ι → EuclideanSpace ℝ κ) : Prop :=
  (∀ ω, P.IsAdmissibleAt χ ψ (R ω)) ∧
    (∀ i, Integrable (fun ω ↦ P.memberSurplus χ (R ω) i (ψ (R ω) i)) ℙ)

theorem isAdmissibleMechanism_def {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    (R : Ω → ι → ℝ) (χ : PricingPolicy ι) (ψ : (ι → ℝ) → ι → EuclideanSpace ℝ κ) :
    P.IsAdmissibleMechanism ℙ R χ ψ =
      ((∀ ω, P.IsAdmissibleAt χ ψ (R ω)) ∧
        (∀ i, Integrable (fun ω ↦ P.memberSurplus χ (R ω) i (ψ (R ω) i)) ℙ)) := by
  unfold IsAdmissibleMechanism; rfl

@[simp, grind =]
theorem isAdmissibleMechanism_iff {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    {R : Ω → ι → ℝ} {χ : PricingPolicy ι} {ψ : (ι → ℝ) → ι → EuclideanSpace ℝ κ} :
    P.IsAdmissibleMechanism ℙ R χ ψ ↔
      (∀ ω, P.IsAdmissibleAt χ ψ (R ω)) ∧
        (∀ i, Integrable (fun ω ↦ P.memberSurplus χ (R ω) i (ψ (R ω) i)) ℙ) := by
  rw [isAdmissibleMechanism_def]

/-- Expected community social welfare `W^{χ,ψ} = ∑ i, 𝔼[S_i^χ(ψ_i(r), r_i)]`. -/
noncomputable def expectedWelfare {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    (R : Ω → ι → ℝ) (χ : PricingPolicy ι) (ψ : (ι → ℝ) → ι → EuclideanSpace ℝ κ) : ℝ :=
  ∑ i, ∫ ω, P.memberSurplus χ (R ω) i (ψ (R ω) i) ∂ℙ

theorem expectedWelfare_def {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    (R : Ω → ι → ℝ) (χ : PricingPolicy ι) (ψ : (ι → ℝ) → ι → EuclideanSpace ℝ κ) :
    P.expectedWelfare ℙ R χ ψ =
      ∑ i, ∫ ω, P.memberSurplus χ (R ω) i (ψ (R ω) i) ∂ℙ := by
  unfold expectedWelfare; rfl

/-- Bi-level Stackelberg equilibrium: `(χ*, ψ*)` is stochastically admissible, `ψ*` is
follower-optimal under `χ*` against all box-feasible policies `ψ`, and `(χ*, ψ*)` maximizes
expected community welfare over all admissible mechanisms `(χ, ψ)`. -/
def IsStackelbergEquilibrium {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    (R : Ω → ι → ℝ) (χStar : PricingPolicy ι)
    (ψStar : (ι → ℝ) → ι → EuclideanSpace ℝ κ) : Prop :=
  P.IsAdmissibleMechanism ℙ R χStar ψStar ∧
    (∀ ψ : (ι → ℝ) → ι → EuclideanSpace ℝ κ,
      (∀ ω i, ψ (R ω) i ∈ P.memberBox i) →
      ∀ ω i, P.memberSurplus χStar (R ω) i (ψ (R ω) i) ≤
        P.memberSurplus χStar (R ω) i (ψStar (R ω) i)) ∧
    (∀ χ ψ, P.IsAdmissibleMechanism ℙ R χ ψ →
      P.expectedWelfare ℙ R χ ψ ≤ P.expectedWelfare ℙ R χStar ψStar)

theorem isStackelbergEquilibrium_def {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    (R : Ω → ι → ℝ) (χStar : PricingPolicy ι)
    (ψStar : (ι → ℝ) → ι → EuclideanSpace ℝ κ) :
    P.IsStackelbergEquilibrium ℙ R χStar ψStar =
      (P.IsAdmissibleMechanism ℙ R χStar ψStar ∧
        (∀ ψ : (ι → ℝ) → ι → EuclideanSpace ℝ κ,
          (∀ ω i, ψ (R ω) i ∈ P.memberBox i) →
          ∀ ω i, P.memberSurplus χStar (R ω) i (ψ (R ω) i) ≤
            P.memberSurplus χStar (R ω) i (ψStar (R ω) i)) ∧
        (∀ χ ψ, P.IsAdmissibleMechanism ℙ R χ ψ →
          P.expectedWelfare ℙ R χ ψ ≤ P.expectedWelfare ℙ R χStar ψStar)) := by
  unfold IsStackelbergEquilibrium; rfl

@[simp, grind =]
theorem isStackelbergEquilibrium_iff {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    {R : Ω → ι → ℝ} {χStar : PricingPolicy ι}
    {ψStar : (ι → ℝ) → ι → EuclideanSpace ℝ κ} :
    P.IsStackelbergEquilibrium ℙ R χStar ψStar ↔
      P.IsAdmissibleMechanism ℙ R χStar ψStar ∧
        (∀ ψ : (ι → ℝ) → ι → EuclideanSpace ℝ κ,
          (∀ ω i, ψ (R ω) i ∈ P.memberBox i) →
          ∀ ω i, P.memberSurplus χStar (R ω) i (ψ (R ω) i) ≤
            P.memberSurplus χStar (R ω) i (ψStar (R ω) i)) ∧
        (∀ χ ψ, P.IsAdmissibleMechanism ℙ R χ ψ →
          P.expectedWelfare ℙ R χ ψ ≤ P.expectedWelfare ℙ R χStar ψStar) := by
  rw [isStackelbergEquilibrium_def]

end EnergyCommunity

end CommunityModel

end Papers.arxiv_2402_17201
