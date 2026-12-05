module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Ngoc Hai, Le Dung Muu, Nguyen Van
   Quy, "A bilevel optimization based algorithm for solving a class of price equilibrium models",
   arXiv:2412.18114, https://arxiv.org/abs/2412.18114. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2412_18114/README.md.
-/

public import Papers.arxiv_2412_18114.Preliminaries

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Two-Sector Parametric Price Equilibrium Model and Cocoercive Reduction

This module formalizes Section 3 and Lemma 4.1 of Nguyen Ngoc Hai, Le Dung Muu, and Nguyen Van Quy,
*A bilevel optimization based algorithm for solving a class of price equilibrium models*
(`arXiv:2412.18114`):

1. **Standard Euclidean price domains**: the nonnegative orthant `nonnegOrthant n` (`ℝⁿ₊`) and
   coordinate boxes `boxSet a b`, proved closed, convex, and nonempty (and a convex cone for
   `nonnegOrthant n`).
2. **Parametric supply/demand equilibrium, MVI, and MCP**: the supply strategy set `supplySet`,
   demand strategy set `demandSet`, excess supply multifunction `excessSupplySet`, multivalued
   variational inequality `IsMVISol`, multivalued complementarity problem `IsMCPSol`, and their
   equivalence `isMVISol_iff_isMCPSol_of_isConvexCone` when `P` is a convex cone.
3. **Budget-constrained utility maximization vs. logarithmic barrier program**:
   `budgetDemandSet_eq_logDemandSet`, proving equivalence of the two demand formulations for
   `α`-positively homogeneous utility functions (`α > 0`, budget `ω > 0`).
4. **Single-valuedness, cocoercivity, and projected fixed-point reformulation (`Lemma 4.1`)**:
   unique attainability of strongly convex parametric programs in finite dimension
   (`existsUnique_argmin_of_strongConvexOn`), `μ_c`- and `μ_t`-cocoercivity and `(1 / μ_c)`- and
   `(1 / μ_t)`-Lipschitz continuity of the induced supply and negated demand maps,
   `μ_F = (1 / 2) * min μ_c μ_t` cocoercivity of `F = S - D`, nonexpansiveness of
   `T p = P_P (p - λ • F p)` for `0 ≤ λ ≤ 2 * μ_F`, and coincidence of `Fix(T)` with `VI(P, F)`.

## Main declarations

- `Papers.arxiv_2412_18114.nonnegOrthant`, `Papers.arxiv_2412_18114.boxSet`.
- `Papers.arxiv_2412_18114.supplySet`, `Papers.arxiv_2412_18114.demandSet`,
  `Papers.arxiv_2412_18114.excessSupplySet`.
- `Papers.arxiv_2412_18114.IsMVISol`, `Papers.arxiv_2412_18114.IsConvexCone`,
  `Papers.arxiv_2412_18114.IsMCPSol`,
  `Papers.arxiv_2412_18114.isMVISol_iff_isMCPSol_of_isConvexCone`.
- `Papers.arxiv_2412_18114.budgetDemandSet`, `Papers.arxiv_2412_18114.logDemandSet`,
  `Papers.arxiv_2412_18114.budgetDemandSet_eq_logDemandSet`.
- `Papers.arxiv_2412_18114.existsUnique_argmin_of_strongConvexOn`,
  `Papers.arxiv_2412_18114.supplyMap_isCocoerciveOn`,
  `Papers.arxiv_2412_18114.neg_demandMap_isCocoerciveOn`,
  `Papers.arxiv_2412_18114.excessSupplyMap_isCocoerciveOn`,
  `Papers.arxiv_2412_18114.projectedForwardOperator`,
  `Papers.arxiv_2412_18114.lipschitzWith_one_projectedForwardOperator`,
  `Papers.arxiv_2412_18114.mem_fixedPoints_projectedForwardOperator_iff`.

## Source correspondence

- `main.tex` (Section 3, lines 169–202, and Lemma 4.1,
  lines 216–218):
  - `MVI(P, F)` and `MCP(P, F)` (lines 177–179): `IsMVISol`, `IsMCPSol`,
    `isMVISol_iff_isMCPSol_of_isConvexCone`.
  - `\label{S1}` and `\label{D1}` (lines 183, 187): `supplySet`, `demandSet`, `excessSupplySet`.
  - `\label{D2}` and `\label{D3}` (lines 194, 199): `budgetDemandSet`, `logDemandSet`,
    `budgetDemandSet_eq_logDemandSet`.
  - `\label{M4a}` (Lemma 4.1, lines 216–218): `supplyMap_isCocoerciveOn`,
    `neg_demandMap_isCocoerciveOn`, `excessSupplyMap_isCocoerciveOn`,
    `projectedForwardOperator`, `lipschitzWith_one_projectedForwardOperator`,
    `mem_fixedPoints_projectedForwardOperator_iff`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2412_18114

section Domains

/-- The nonnegative orthant `ℝⁿ₊ = {x ∈ EuclideanSpace ℝ (Fin n) | ∀ i, 0 ≤ x i}`. -/
def nonnegOrthant (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i, 0 ≤ x i}

/-- Membership characterization for `nonnegOrthant`. -/
@[simp]
lemma mem_nonnegOrthant_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ nonnegOrthant n ↔ ∀ i, 0 ≤ x i :=
  Iff.rfl

/-- Zero belongs to `nonnegOrthant n`. -/
lemma zero_mem_nonnegOrthant (n : ℕ) : (0 : EuclideanSpace ℝ (Fin n)) ∈ nonnegOrthant n :=
  fun _ ↦ le_rfl

/-- `nonnegOrthant n` is nonempty. -/
lemma nonnegOrthant_nonempty (n : ℕ) : (nonnegOrthant n).Nonempty :=
  ⟨0, zero_mem_nonnegOrthant n⟩

/-- `nonnegOrthant n` is closed. -/
theorem isClosed_nonnegOrthant (n : ℕ) : IsClosed (nonnegOrthant n) := by
  have heq : nonnegOrthant n = ⋂ i : Fin n, {x : EuclideanSpace ℝ (Fin n) | 0 ≤ x i} := by
    ext x; simp
  rw [heq]
  exact isClosed_iInter fun i ↦
    isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i)

/-- `nonnegOrthant n` is convex. -/
theorem convex_nonnegOrthant (n : ℕ) : Convex ℝ (nonnegOrthant n) := by
  intro x hx y hy a b ha hb _ i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))

/-- Coordinate rectangle `[a, b] = {x | ∀ i, a i ≤ x i ∧ x i ≤ b i}`
in `EuclideanSpace ℝ (Fin n)`. -/
def boxSet {n : ℕ} (a b : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i, a i ≤ x i ∧ x i ≤ b i}

/-- Membership characterization for `boxSet`. -/
@[simp]
lemma mem_boxSet_iff {n : ℕ} {a b x : EuclideanSpace ℝ (Fin n)} :
    x ∈ boxSet a b ↔ ∀ i, a i ≤ x i ∧ x i ≤ b i :=
  Iff.rfl

/-- `boxSet a b` is nonempty whenever `∀ i, a i ≤ b i`. -/
lemma boxSet_nonempty {n : ℕ} {a b : EuclideanSpace ℝ (Fin n)} (hab : ∀ i, a i ≤ b i) :
    (boxSet a b).Nonempty :=
  ⟨a, fun i ↦ ⟨le_rfl, hab i⟩⟩

/-- `boxSet a b` is closed. -/
theorem isClosed_boxSet {n : ℕ} (a b : EuclideanSpace ℝ (Fin n)) : IsClosed (boxSet a b) := by
  have heq : boxSet a b =
      ⋂ i : Fin n, ({x : EuclideanSpace ℝ (Fin n) | a i ≤ x i} ∩
        {x : EuclideanSpace ℝ (Fin n) | x i ≤ b i}) := by
    ext x; simp
  rw [heq]
  exact isClosed_iInter fun i ↦
    (isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i)).inter
      (isClosed_le (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i) continuous_const)

/-- `boxSet a b` is convex. -/
theorem convex_boxSet {n : ℕ} (a b : EuclideanSpace ℝ (Fin n)) : Convex ℝ (boxSet a b) := by
  intro x hx y hy u v hu hv huv i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have ha_id : a i = u * a i + v * a i := by linear_combination a i * huv.symm
  have hb_id : b i = u * b i + v * b i := by linear_combination b i * huv.symm
  exact ⟨by nlinarith [(hx i).1, (hy i).1], by nlinarith [(hx i).2, (hy i).2]⟩

end Domains

section ModelDefinitions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Supply strategy set `S(p) = argmax { ⟪p, x⟫ - c(x) | x ∈ X }`. -/
def supplySet (X : Set E) (c : E → ℝ) (p : E) : Set E :=
  {x ∈ X | ∀ y ∈ X, inner ℝ p y - c y ≤ inner ℝ p x - c x}

/-- Demand strategy set `D(p) = argmin { ⟪p, x⟫ + t(x) | x ∈ X, u(x) ≥ M }`. -/
def demandSet (X : Set E) (t u : E → ℝ) (M : ℝ) (p : E) : Set E :=
  {x ∈ {z ∈ X | M ≤ u z} | ∀ y ∈ {z ∈ X | M ≤ u z}, inner ℝ p x + t x ≤ inner ℝ p y + t y}

/-- Aggregate excess supply multifunction `F(p) = S(p) - D(p)`. -/
def excessSupplySet (S D : E → Set E) (p : E) : Set E :=
  {q | ∃ s ∈ S p, ∃ d ∈ D p, q = s - d}

/-- Solution predicate for the multivalued variational inequality `MVI(P, F)`:
`p* ∈ P` and there exists `q* ∈ F(p*)` with `⟪q*, p - p*⟫ ≥ 0` for all `p ∈ P`. -/
def IsMVISol (P : Set E) (F : E → Set E) (pStar : E) : Prop :=
  pStar ∈ P ∧ ∃ qStar ∈ F pStar, ∀ p ∈ P, 0 ≤ inner ℝ qStar (p - pStar)

/-- A subset `P : Set E` is a convex cone if `0 ∈ P`, `P + P ⊆ P`, and `ℝ≥0 • P ⊆ P`. -/
def IsConvexCone (P : Set E) : Prop :=
  (0 : E) ∈ P ∧ (∀ x ∈ P, ∀ y ∈ P, x + y ∈ P) ∧ (∀ r : ℝ, 0 ≤ r → ∀ x ∈ P, r • x ∈ P)

/-- `nonnegOrthant n` is a convex cone. -/
theorem isConvexCone_nonnegOrthant (n : ℕ) : IsConvexCone (nonnegOrthant n) := by
  refine ⟨zero_mem_nonnegOrthant n, fun x hx y hy i ↦ ?_, fun r hr x hx i ↦ ?_⟩
  · exact add_nonneg (hx i) (hy i)
  · exact mul_nonneg hr (hx i)

/-- Solution predicate for the multivalued complementarity problem `MCP(P, F)`:
`p* ∈ P` and there exists `q* ∈ F(p*)` with `⟪q*, p*⟫ = 0` and `⟪q*, p⟫ ≥ 0` for all `p ∈ P`. -/
def IsMCPSol (P : Set E) (F : E → Set E) (pStar : E) : Prop :=
  pStar ∈ P ∧ ∃ qStar ∈ F pStar, inner ℝ qStar pStar = 0 ∧ ∀ p ∈ P, 0 ≤ inner ℝ qStar p

/-- When `P` is a convex cone, `MVI(P, F)` and `MCP(P, F)` have the same solution set
(`main.tex:178–179`). -/
theorem isMVISol_iff_isMCPSol_of_isConvexCone {P : Set E} (hP : IsConvexCone P)
    (F : E → Set E) (pStar : E) :
    IsMVISol P F pStar ↔ IsMCPSol P F pStar := by
  rcases hP with ⟨h0, hadd, hsmul⟩
  refine ⟨fun ⟨hp, qStar, hq, hvi⟩ ↦ ⟨hp, qStar, hq, ?_, fun p hpP ↦ ?_⟩,
    fun ⟨hp, qStar, hq, horth, hdual⟩ ↦ ⟨hp, qStar, hq, fun p hpP ↦ ?_⟩⟩
  · have hle0 := hvi 0 h0
    rw [zero_sub, inner_neg_right, neg_nonneg] at hle0
    have hge0 := hvi ((2 : ℝ) • pStar) (hsmul 2 zero_le_two pStar hp)
    rw [show (2 : ℝ) • pStar - pStar = pStar by rw [two_smul, add_sub_cancel_right]] at hge0
    exact le_antisymm hle0 hge0
  · have hge := hvi (p + pStar) (hadd p hpP pStar hp)
    rwa [add_sub_cancel_right] at hge
  · rw [inner_sub_right, horth, sub_zero]
    exact hdual p hpP

/-- Budget-constrained utility maximization set `argmax { u(x) | ⟪p, x⟫ ≤ ω, x ∈ X }`. -/
def budgetDemandSet (X : Set E) (u : E → ℝ) (ω : ℝ) (p : E) : Set E :=
  {x ∈ X | inner ℝ p x ≤ ω ∧ ∀ y ∈ X, inner ℝ p y ≤ ω → u y ≤ u x}

/-- Logarithmic barrier demand set `argmin { ⟪p, x⟫ - (ω / α) ln u(x) | x ∈ X, u(x) > 0 }`. -/
def logDemandSet (X : Set E) (u : E → ℝ) (ω α : ℝ) (p : E) : Set E :=
  {x ∈ X | 0 < u x ∧
    ∀ y ∈ X, 0 < u y → inner ℝ p x - (ω / α) * Real.log (u x) ≤
      inner ℝ p y - (ω / α) * Real.log (u y)}

private lemma log_ray_bound_of_mem_logDemandSet {X : Set E}
    (hX_cone : ∀ r : ℝ, 0 < r → ∀ x ∈ X, r • x ∈ X)
    {u : E → ℝ} {ω α : ℝ} (hα : 0 < α)
    (hu_hom : ∀ r : ℝ, 0 < r → ∀ x ∈ X, u (r • x) = r ^ α * u x)
    {p x : E} (hx : x ∈ X) (hux : 0 < u x)
    (hmin : ∀ y ∈ X, 0 < u y → inner ℝ p x - (ω / α) * Real.log (u x) ≤
      inner ℝ p y - (ω / α) * Real.log (u y))
    {r : ℝ} (hr : 0 < r) :
    ω * Real.log r ≤ (r - 1) * inner ℝ p x := by
  have hur : 0 < u (r • x) := by
    rw [hu_hom r hr x hx]
    exact mul_pos (Real.rpow_pos_of_pos hr α) hux
  have h := hmin (r • x) (hX_cone r hr x hx) hur
  rw [real_inner_smul_right, hu_hom r hr x hx,
    Real.log_mul (Real.rpow_pos_of_pos hr α).ne' hux.ne', Real.log_rpow hr] at h
  have hcancel : (ω / α) * (α * Real.log r + Real.log (u x)) =
      ω * Real.log r + (ω / α) * Real.log (u x) := by
    field_simp
  linarith

private lemma inner_eq_budget_of_mem_logDemandSet {X : Set E}
    (hX_cone : ∀ r : ℝ, 0 < r → ∀ x ∈ X, r • x ∈ X)
    {u : E → ℝ} {ω α : ℝ} (hω : 0 < ω) (hα : 0 < α)
    (hu_hom : ∀ r : ℝ, 0 < r → ∀ x ∈ X, u (r • x) = r ^ α * u x)
    {p x : E} (hx : x ∈ X) (hux : 0 < u x)
    (hmin : ∀ y ∈ X, 0 < u y → inner ℝ p x - (ω / α) * Real.log (u x) ≤
      inner ℝ p y - (ω / α) * Real.log (u y)) :
    inner ℝ p x = ω := by
  have hray := fun {r : ℝ} (hr : 0 < r) ↦
    log_ray_bound_of_mem_logDemandSet hX_cone hα hu_hom hx hux hmin hr
  have hpx_pos : 0 < inner ℝ p x := by
    have h2 := hray zero_lt_two
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    nlinarith
  refine le_antisymm ?_ ?_
  · by_contra hgt
    push Not at hgt
    set t : ℝ := (inner ℝ p x - ω) / (2 * inner ℝ p x)
    have ht_pos : 0 < t := by positivity
    have ht_lt_half : t < 1 / 2 := by
      dsimp [t]
      rw [div_lt_div_iff₀ (by positivity) zero_lt_two]
      linarith
    have h1mt_pos : 0 < 1 - t := by linarith
    have hstep := hray h1mt_pos
    have h1 : inner ℝ p x ≤ ω / (1 - t) := by
      have hlog_inv : -Real.log (1 - t) ≤ (1 - t)⁻¹ - 1 := by
        rw [← Real.log_inv]
        exact Real.log_le_sub_one_of_pos (inv_pos.mpr h1mt_pos)
      have hmul := mul_le_mul_of_nonneg_left hlog_inv hω.le
      have hident : (1 - t)⁻¹ - 1 = t / (1 - t) := by
        field_simp; ring
      rw [hident] at hmul
      have hcomb : t * inner ℝ p x ≤ ω * (t / (1 - t)) := by linarith
      rw [le_div_iff₀ h1mt_pos]
      have this : t * (inner ℝ p x * (1 - t)) ≤ t * ω := by
        have h1' : ω * (t / (1 - t)) * (1 - t) = t * ω := by field_simp
        nlinarith [mul_le_mul_of_nonneg_right hcomb h1mt_pos.le]
      exact le_of_mul_le_mul_left this ht_pos
    rw [le_div_iff₀ h1mt_pos] at h1
    have hcontr : ω < inner ℝ p x * (1 - t) := by
      dsimp [t]
      have heq : inner ℝ p x * (1 - (inner ℝ p x - ω) / (2 * inner ℝ p x)) =
          (inner ℝ p x + ω) / 2 := by
        field_simp; ring
      linarith
    linarith
  · by_contra hlt
    push Not at hlt
    set t : ℝ := (ω - inner ℝ p x) / (2 * inner ℝ p x)
    have ht_pos : 0 < t := by positivity
    have h1pt_pos : 0 < 1 + t := by linarith
    have hlog_inv : -Real.log (1 + t) ≤ (1 + t)⁻¹ - 1 := by
      rw [← Real.log_inv]
      exact Real.log_le_sub_one_of_pos (inv_pos.mpr h1pt_pos)
    have hmul := mul_le_mul_of_nonneg_left hlog_inv hω.le
    have hident : (1 + t)⁻¹ - 1 = -(t / (1 + t)) := by
      field_simp; ring
    rw [hident] at hmul
    have hstep := hray h1pt_pos
    have hcomb : ω * (t / (1 + t)) ≤ t * inner ℝ p x := by linarith
    have h1 : ω ≤ inner ℝ p x * (1 + t) := by
      have h2 : t * ω ≤ t * (inner ℝ p x * (1 + t)) := by
        have h1' : ω * (t / (1 + t)) * (1 + t) = t * ω := by field_simp
        nlinarith [mul_le_mul_of_nonneg_right hcomb h1pt_pos.le]
      exact le_of_mul_le_mul_left h2 ht_pos
    have hcontr : inner ℝ p x * (1 + t) < ω := by
      dsimp [t]
      have heq : inner ℝ p x * (1 + (ω - inner ℝ p x) / (2 * inner ℝ p x)) =
          (inner ℝ p x + ω) / 2 := by
        field_simp; ring
      linarith
    linarith

/-- Equivalence between the budget-constrained utility maximization problem and the
logarithmic barrier program on a cone `X` for an `α`-positively homogeneous utility
`u` (`α > 0`, budget `ω > 0`) at any point `x ∈ X` with `u(x) > 0` (`main.tex:193–201`). -/
theorem budgetDemandSet_eq_logDemandSet {X : Set E}
    (hX_cone : ∀ r : ℝ, 0 < r → ∀ x ∈ X, r • x ∈ X)
    {u : E → ℝ} {ω α : ℝ} (hω : 0 < ω) (hα : 0 < α)
    (hu_hom : ∀ r : ℝ, 0 < r → ∀ x ∈ X, u (r • x) = r ^ α * u x)
    (p : E) {x : E} (hx : x ∈ X) (hux : 0 < u x) :
    x ∈ budgetDemandSet X u ω p ↔ x ∈ logDemandSet X u ω α p := by
  refine ⟨fun ⟨_, hpx_le, hmax⟩ ↦ ⟨hx, hux, fun y hy huy ↦ ?_⟩,
    fun ⟨_, _, hmin⟩ ↦ ⟨hx, ?_, fun y hy hpy_le ↦ ?_⟩⟩
  · have hpx_eq : inner ℝ p x = ω := by
      refine le_antisymm hpx_le ?_
      by_contra hlt
      push Not at hlt
      rcases le_or_gt (inner ℝ p x) 0 with hpx0 | hpxpos
      · have hle := hmax ((2 : ℝ) • x) (hX_cone 2 zero_lt_two x hx)
          (by rw [real_inner_smul_right]; nlinarith)
        rw [hu_hom 2 zero_lt_two x hx] at hle
        have hgt1 : (1 : ℝ) < (2 : ℝ) ^ α := Real.one_lt_rpow one_lt_two hα
        nlinarith
      · set r : ℝ := ω / inner ℝ p x
        have hr_gt1 : 1 < r := (one_lt_div hpxpos).mpr hlt
        have hr_pos : 0 < r := zero_lt_one.trans hr_gt1
        have hle := hmax (r • x) (hX_cone r hr_pos x hx)
          (by rw [real_inner_smul_right]; dsimp [r]; rw [div_mul_cancel₀ _ hpxpos.ne'])
        rw [hu_hom r hr_pos x hx] at hle
        have hgt1 : (1 : ℝ) < r ^ α := Real.one_lt_rpow hr_gt1 hα
        nlinarith
    have hpy_pos : 0 < inner ℝ p y := by
      by_contra hpy0
      push Not at hpy0
      set r : ℝ := (u x / u y + 1) ^ (1 / α)
      have hbase_pos : 0 < u x / u y + 1 := by positivity
      have hr_pos : 0 < r := Real.rpow_pos_of_pos hbase_pos _
      have hr_pow : r ^ α = u x / u y + 1 := by
        dsimp [r]
        rw [← Real.rpow_mul hbase_pos.le, one_div_mul_cancel hα.ne', Real.rpow_one]
      have hle := hmax (r • y) (hX_cone r hr_pos y hy)
        (by rw [real_inner_smul_right]; nlinarith)
      rw [hu_hom r hr_pos y hy, hr_pow] at hle
      have hmul : (u x / u y + 1) * u y = u x + u y := by
        rw [add_mul, div_mul_cancel₀ _ huy.ne', one_mul]
      linarith
    set t : ℝ := ω / inner ℝ p y
    have ht_pos : 0 < t := div_pos hω hpy_pos
    have hty_mem : t • y ∈ X := hX_cone t ht_pos y hy
    have hty_bud : inner ℝ p (t • y) ≤ ω := by
      rw [real_inner_smul_right]; dsimp [t]; rw [div_mul_cancel₀ _ hpy_pos.ne']
    have hu_le : u (t • y) ≤ u x := hmax (t • y) hty_mem hty_bud
    rw [hu_hom t ht_pos y hy] at hu_le
    have hlog_le : Real.log (t ^ α * u y) ≤ Real.log (u x) :=
      Real.log_le_log (mul_pos (Real.rpow_pos_of_pos ht_pos α) huy) hu_le
    rw [Real.log_mul (Real.rpow_pos_of_pos ht_pos α).ne' huy.ne', Real.log_rpow ht_pos] at hlog_le
    have hlog_t : Real.log t = -Real.log (inner ℝ p y / ω) := by
      dsimp [t]
      rw [← inv_div, Real.log_inv]
    have hlog_sub : Real.log (inner ℝ p y / ω) ≤ inner ℝ p y / ω - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hpy_pos hω)
    rw [hlog_t] at hlog_le
    have h2 : Real.log (u y) - Real.log (u x) ≤ α * Real.log (inner ℝ p y / ω) := by linarith
    have h3 : (ω / α) * (Real.log (u y) - Real.log (u x)) ≤
        (ω / α) * (α * (inner ℝ p y / ω - 1)) := by
      refine mul_le_mul_of_nonneg_left (h2.trans ?_) (by positivity)
      exact mul_le_mul_of_nonneg_left hlog_sub hα.le
    have h4 : (ω / α) * (α * (inner ℝ p y / ω - 1)) = inner ℝ p y - ω := by
      field_simp
    linarith
  · exact (inner_eq_budget_of_mem_logDemandSet hX_cone hω hα hu_hom hx hux hmin).le
  · rcases le_or_gt (u y) 0 with huy0 | huy_pos
    · exact huy0.trans hux.le
    · have hpx_eq := inner_eq_budget_of_mem_logDemandSet hX_cone hω hα hu_hom hx hux hmin
      have hmin_y := hmin y hy huy_pos
      have hlog_le : Real.log (u y) ≤ Real.log (u x) := by
        have hmul : (ω / α) * Real.log (u y) ≤ (ω / α) * Real.log (u x) := by linarith
        exact le_of_mul_le_mul_left hmul (div_pos hω hα)
      exact (Real.log_le_log_iff huy_pos hux).mp hlog_le

end ModelDefinitions

section Lemma41

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Existence and uniqueness of the minimizer of a continuous `μ`-strongly convex function
(`μ > 0`) on a nonempty closed convex subset `K` of a finite-dimensional real inner product
space. -/
theorem existsUnique_argmin_of_strongConvexOn {K : Set E} (hKne : K.Nonempty)
    (hKclosed : IsClosed K) (hKconv : Convex ℝ K) {φ : E → ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hφ_sc : StrongConvexOn K μ φ) (hφ_cont : ContinuousOn φ K) :
    ∃! xStar : E, xStar ∈ K ∧ ∀ y ∈ K, φ xStar ≤ φ y := by
  obtain ⟨x₀, hx₀⟩ := hKne
  let B : Set E := K ∩ Metric.closedBall x₀ 4
  have hB_ne : B.Nonempty := ⟨x₀, hx₀, Metric.mem_closedBall_self (by norm_num)⟩
  have hB_comp : IsCompact B :=
    (isCompact_closedBall x₀ 4).of_isClosed_subset
      (hKclosed.inter Metric.isClosed_closedBall) Set.inter_subset_right
  obtain ⟨w₀, hw₀B, hw₀_min⟩ := hB_comp.exists_isMinOn hB_ne (hφ_cont.mono Set.inter_subset_left)
  let R : ℝ := max 4 (2 * (φ x₀ - φ w₀) / μ + 1)
  let S : Set E := K ∩ Metric.closedBall x₀ R
  have hR_ge4 : 4 ≤ R := le_max_left _ _
  have hS_ne : S.Nonempty := ⟨x₀, hx₀, Metric.mem_closedBall_self (by linarith)⟩
  have hS_comp : IsCompact S :=
    (isCompact_closedBall x₀ R).of_isClosed_subset
      (hKclosed.inter Metric.isClosed_closedBall) Set.inter_subset_right
  obtain ⟨xStar, hxStarS, hxStar_min⟩ :=
    hS_comp.exists_isMinOn hS_ne (hφ_cont.mono Set.inter_subset_left)
  have hxStarK : xStar ∈ K := hxStarS.1
  have hmin_all : ∀ y ∈ K, φ xStar ≤ φ y := by
    intro y hy
    by_cases hyS : y ∈ S
    · exact hxStar_min hyS
    · have hy_far : R < ‖y - x₀‖ := by
        rw [Set.mem_inter_iff, Metric.mem_closedBall, dist_eq_norm, not_and_or, not_le] at hyS
        exact hyS.resolve_left (not_not.mpr hy)
      have hy_gt4 : 4 < ‖y - x₀‖ := hR_ge4.trans_lt hy_far
      have hy_pos : 0 < ‖y - x₀‖ := by linarith
      set t : ℝ := 2 / ‖y - x₀‖
      have ht_pos : 0 < t := div_pos zero_lt_two hy_pos
      have ht_lt_half : t < 1 / 2 := by
        dsimp [t]
        rw [div_lt_div_iff₀ hy_pos zero_lt_two]
        linarith
      have h1mt_pos : 0 < 1 - t := by linarith
      set z : E := (1 - t) • x₀ + t • y
      have hzK : z ∈ K := hKconv hx₀ hy h1mt_pos.le ht_pos.le (sub_add_cancel 1 t)
      have hz_norm : ‖z - x₀‖ = 2 := by
        have hz_sub : z - x₀ = t • (y - x₀) := by
          dsimp [z]; rw [sub_smul, one_smul, smul_sub]; abel
        rw [hz_sub, norm_smul, Real.norm_of_nonneg ht_pos.le]
        dsimp [t]; rw [div_mul_cancel₀ _ hy_pos.ne']
      have hzB : z ∈ B := ⟨hzK, by rw [Metric.mem_closedBall, dist_eq_norm, hz_norm]; norm_num⟩
      have hsc := hφ_sc.2 hx₀ hy h1mt_pos.le ht_pos.le (sub_add_cancel 1 t)
      simp only [smul_eq_mul] at hsc
      rw [norm_sub_rev x₀ y] at hsc
      have hw0_le : φ w₀ ≤ φ z := hw₀_min hzB
      have hquad : μ / 2 * ‖y - x₀‖ ≤ (1 - t) * t * (μ / 2 * ‖y - x₀‖ ^ 2) := by
        have hprod : (1 - t) * t * (μ / 2 * ‖y - x₀‖ ^ 2) =
            (1 - t) * (μ * ‖y - x₀‖) := by
          dsimp [t]; field_simp
        rw [hprod]
        nlinarith [mul_pos hμ hy_pos]
      have hφx0_le : φ x₀ ≤ φ y := by
        have h1 : φ w₀ ≤ (1 - t) * φ x₀ + t * φ y - μ / 2 * ‖y - x₀‖ := by linarith
        have h2 : 2 * (φ x₀ - φ w₀) / μ < ‖y - x₀‖ := by
          have h2' : 2 * (φ x₀ - φ w₀) / μ + 1 ≤ R := le_max_right _ _
          linarith
        rw [div_lt_iff₀ hμ] at h2
        nlinarith
      exact (hxStar_min ⟨hx₀, Metric.mem_closedBall_self (by linarith)⟩).trans hφx0_le
  refine ⟨xStar, ⟨hxStarK, hmin_all⟩, fun y ⟨hyK, hymin⟩ ↦ ?_⟩
  by_contra hne
  have hstrict := (hφ_sc.strictConvexOn hμ).2 hxStarK hyK (Ne.symm hne)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hmidK : (1 / 2 : ℝ) • xStar + (1 / 2 : ℝ) • y ∈ K :=
    hKconv hxStarK hyK (by norm_num) (by norm_num) (by norm_num)
  have hmid_le : φ xStar ≤ φ ((1 / 2 : ℝ) • xStar + (1 / 2 : ℝ) • y) := hmin_all _ hmidK
  have heq : φ xStar = φ y := le_antisymm (hmin_all y hyK) (hymin xStar hxStarK)
  simp only [smul_eq_mul] at hstrict
  linarith

private lemma hasGradientAt_inner_left (p x : E) :
    HasGradientAt (fun z ↦ inner ℝ p z) p x :=
  hasGradientAt_iff_hasFDerivAt.mpr (InnerProductSpace.toDual ℝ E p).hasFDerivAt

private lemma nonneg_inner_grad_sub_of_isMinOn {K : Set E} (hKconv : Convex ℝ K)
    {f : E → ℝ} {g xStar y : E} (hxStar : xStar ∈ K) (hy : y ∈ K)
    (hmin : ∀ z ∈ K, f xStar ≤ f z) (hg : HasGradientAt f g xStar) :
    0 ≤ inner ℝ g (y - xStar) := by
  have hfd := hasGradientAt_iff_hasFDerivAt.mp hg
  have hpath : HasDerivAt (fun t : ℝ ↦ xStar + t • (y - xStar)) (y - xStar) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - xStar)).const_add xStar
  have hfd0 : HasFDerivAt f (InnerProductSpace.toDual ℝ E g)
      (xStar + (0 : ℝ) • (y - xStar)) := by
    simpa using hfd
  have hd := (hfd0.comp 0 hpath.hasFDerivAt).hasDerivAt
  simp only [Function.comp_def, ContinuousLinearMap.coe_comp,
    ContinuousLinearMap.toSpanSingleton_apply, one_smul,
    InnerProductSpace.toDual_apply_apply] at hd
  have hsl : Tendsto (slope (fun t : ℝ ↦ f (xStar + t • (y - xStar))) 0)
      (𝓝[>] (0 : ℝ)) (𝓝 (inner ℝ g (y - xStar))) :=
    (hasDerivAt_iff_tendsto_slope.mp hd).mono_left
      (nhdsWithin_mono _ fun t ht ↦ ne_of_gt (Set.mem_Ioi.mp ht))
  refine ge_of_tendsto hsl ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  have hmem : xStar + t • (y - xStar) ∈ K := by
    have hconv := hKconv hxStar hy (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
    convert hconv using 1
    rw [sub_smul, one_smul, smul_sub]; abel
  rw [slope_def_field, zero_smul, add_zero, sub_zero]
  exact div_nonneg (sub_nonneg.mpr (hmin _ hmem)) ht.1.le

/-- Any single-valued selector `s : E → E` of `supplySet X c` (`s p ∈ supplySet X c p`) for a
`μ_c`-strongly convex differentiable function `c` on a convex set `X` is `μ_c`-cocoercive on
`Set.univ` (`Lemma 4.1`). -/
theorem supplyMap_isCocoerciveOn {X : Set E} {c : E → ℝ} {gradC : E → E}
    {μ_c : ℝ} (hc_sc : StrongConvexOn X μ_c c)
    (hgradC : ∀ x ∈ X, HasGradientAt c (gradC x) x)
    {s : E → E} (hs : ∀ p : E, s p ∈ supplySet X c p) :
    IsCocoerciveOn Set.univ μ_c s := by
  intro p₁ _ p₂ _
  have hs1 := hs p₁
  have hs2 := hs p₂
  have hopt : ∀ p q : E, 0 ≤ inner ℝ (gradC (s p) - p) (s q - s p) := by
    intro p q
    have hsp := hs p
    have hsq := hs q
    have hmin_c : ∀ z ∈ X, c (s p) - inner ℝ p (s p) ≤ c z - inner ℝ p z := by
      intro z hz
      have := hsp.2 z hz
      linarith
    have hg_c : HasGradientAt (fun z ↦ c z - inner ℝ p z) (gradC (s p) - p) (s p) := by
      have hsub := (hasGradientAt_iff_hasFDerivAt.mp (hgradC (s p) hsp.1)).sub
        (InnerProductSpace.toDual ℝ E p).hasFDerivAt
      rw [← map_sub] at hsub
      exact hasGradientAt_iff_hasFDerivAt.mpr hsub
    exact nonneg_inner_grad_sub_of_isMinOn hc_sc.1 hsp.1 hsq.1 hmin_c hg_c
  have h1 := hopt p₁ p₂
  have h2 := hopt p₂ p₁
  have hmono := strongConvexOn_inner_sub_le_of_hasGradientAt hc_sc hgradC hs1.1 hs2.1
  rw [show s p₂ - s p₁ = -(s p₁ - s p₂) by abel, inner_neg_right, inner_sub_left] at h1
  rw [inner_sub_left] at h2
  rw [inner_sub_left] at hmono
  rw [real_inner_comm (p₁ - p₂), inner_sub_left]
  linarith

/-- Any single-valued selector `d : E → E` of `demandSet X t u M` (`d p ∈ demandSet X t u M p`)
for a `μ_t`-strongly convex differentiable function `t` on a convex set `X` with concave `u`
satisfies that `-d` is `μ_t`-cocoercive on `Set.univ` (`Lemma 4.1`). -/
theorem neg_demandMap_isCocoerciveOn {X : Set E} {t u : E → ℝ}
    {gradT : E → E} {μ_t M : ℝ} (ht_sc : StrongConvexOn X μ_t t)
    (hu_conc : ConcaveOn ℝ X u)
    (hgradT : ∀ x ∈ X, HasGradientAt t (gradT x) x)
    {d : E → E} (hd : ∀ p : E, d p ∈ demandSet X t u M p) :
    IsCocoerciveOn Set.univ μ_t (fun p ↦ -d p) := by
  let X_D : Set E := {z ∈ X | M ≤ u z}
  have hXD_conv : Convex ℝ X_D := by
    intro x hx y hy a b ha hb hab
    refine ⟨ht_sc.1 hx.1 hy.1 ha hb hab, ?_⟩
    have hu := hu_conc.2 hx.1 hy.1 ha hb hab
    simp only [smul_eq_mul] at hu
    have hM : M = a * M + b * M := by linear_combination M * hab.symm
    nlinarith [hx.2, hy.2]
  intro p₁ _ p₂ _
  have hd1 := hd p₁
  have hd2 := hd p₂
  have hopt : ∀ p q : E, 0 ≤ inner ℝ (p + gradT (d p)) (d q - d p) := by
    intro p q
    have hdp := hd p
    have hdq := hd q
    have hmin_t : ∀ z ∈ X_D, inner ℝ p (d p) + t (d p) ≤ inner ℝ p z + t z := hdp.2
    have hg_t : HasGradientAt (fun z ↦ inner ℝ p z + t z) (p + gradT (d p)) (d p) := by
      have hadd := (InnerProductSpace.toDual ℝ E p).hasFDerivAt.add
        (hasGradientAt_iff_hasFDerivAt.mp (hgradT (d p) hdp.1.1))
      rw [← map_add] at hadd
      exact hasGradientAt_iff_hasFDerivAt.mpr hadd
    exact nonneg_inner_grad_sub_of_isMinOn hXD_conv hdp.1 hdq.1 hmin_t hg_t
  have h1 := hopt p₁ p₂
  have h2 := hopt p₂ p₁
  have hmono := strongConvexOn_inner_sub_le_of_hasGradientAt ht_sc hgradT hd1.1.1 hd2.1.1
  rw [show d p₂ - d p₁ = -(d p₁ - d p₂) by abel, inner_neg_right, inner_add_left] at h1
  rw [inner_add_left] at h2
  rw [inner_sub_left] at hmono
  have hnorm_eq : ‖-d p₁ - -d p₂‖ ^ 2 = ‖d p₁ - d p₂‖ ^ 2 := by
    rw [show -d p₁ - -d p₂ = -(d p₁ - d p₂) by abel, norm_neg]
  have hneg_eq : -d p₁ - -d p₂ = -(d p₁ - d p₂) := by abel
  rw [hnorm_eq, hneg_eq, inner_neg_left, real_inner_comm (p₁ - p₂), inner_sub_left]
  linarith

/-- Combined excess supply operator `F(p) = s(p) - d(p)` is `μ_F = (1 / 2) * min μ_c μ_t`
cocoercive on `Set.univ` (`Lemma 4.1`). -/
theorem excessSupplyMap_isCocoerciveOn {X : Set E}
    {c t u : E → ℝ} {gradC gradT : E → E} {μ_c μ_t M : ℝ}
    (hμc : 0 ≤ μ_c) (hμt : 0 ≤ μ_t)
    (hc_sc : StrongConvexOn X μ_c c) (ht_sc : StrongConvexOn X μ_t t)
    (hu_conc : ConcaveOn ℝ X u)
    (hgradC : ∀ x ∈ X, HasGradientAt c (gradC x) x)
    (hgradT : ∀ x ∈ X, HasGradientAt t (gradT x) x)
    {s d : E → E}
    (hs : ∀ p : E, s p ∈ supplySet X c p)
    (hd : ∀ p : E, d p ∈ demandSet X t u M p) :
    IsCocoerciveOn Set.univ ((1 / 2) * min μ_c μ_t) (fun p ↦ s p - d p) :=
  (supplyMap_isCocoerciveOn hc_sc hgradC hs).sub
    (neg_demandMap_isCocoerciveOn ht_sc hu_conc hgradT hd) hμc hμt

/-- The projected forward operator `T_λ(p) = P_P(p - λ • F(p))` (`Lemma 4.1`). -/
noncomputable def projectedForwardOperator (P : Set E) (hPne : P.Nonempty)
    (hPcomp : IsComplete P) (hPconv : Convex ℝ P) (F : E → E) (lam : ℝ) (p : E) : E :=
  GameTheory.hilbertProjection P hPne hPcomp hPconv (p - lam • F p)

omit [FiniteDimensional ℝ E] in
/-- Nonexpansiveness (`1`-Lipschitz continuity) of `projectedForwardOperator` whenever `F` is
`μ_F`-cocoercive (`0 < μ_F`) and `0 ≤ λ ≤ 2 * μ_F` (`Lemma 4.1`). -/
theorem lipschitzWith_one_projectedForwardOperator (P : Set E) (hPne : P.Nonempty)
    (hPcomp : IsComplete P) (hPconv : Convex ℝ P) {F : E → E} {μ_F lam : ℝ}
    (hF : IsCocoerciveOn Set.univ μ_F F) (hlam0 : 0 ≤ lam) (hlam_le : lam ≤ 2 * μ_F) :
    LipschitzWith 1 (projectedForwardOperator P hPne hPcomp hPconv F lam) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro p₁ p₂
  simp only [NNReal.coe_one, one_mul, dist_eq_norm, projectedForwardOperator]
  have hproj := (GameTheory.lipschitzWith_one_hilbertProjection P hPne hPcomp hPconv).dist_le_mul
    (p₁ - lam • F p₁) (p₂ - lam • F p₂)
  simp only [NNReal.coe_one, one_mul, dist_eq_norm] at hproj
  refine hproj.trans (nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) ?_)
  simp only [← sq]
  have hsplit : (p₁ - lam • F p₁) - (p₂ - lam • F p₂) =
      (p₁ - p₂) - lam • (F p₁ - F p₂) := by
    rw [smul_sub]; abel
  rw [hsplit, norm_sub_sq_real, real_inner_smul_right, norm_smul,
    Real.norm_of_nonneg hlam0, real_inner_comm (F p₁ - F p₂)]
  have hcoco := hF p₁ (Set.mem_univ p₁) p₂ (Set.mem_univ p₂)
  have hstep : 2 * lam * μ_F * ‖F p₁ - F p₂‖ ^ 2 ≤
      2 * (lam * inner ℝ (F p₁ - F p₂) (p₁ - p₂)) := by
    have := mul_le_mul_of_nonneg_left hcoco (show 0 ≤ 2 * lam by positivity)
    linarith
  have hquad : lam ^ 2 * ‖F p₁ - F p₂‖ ^ 2 ≤ 2 * lam * μ_F * ‖F p₁ - F p₂‖ ^ 2 := by
    have hdiff : 0 ≤ lam * (2 * μ_F - lam) * ‖F p₁ - F p₂‖ ^ 2 :=
      mul_nonneg (mul_nonneg hlam0 (sub_nonneg.mpr hlam_le)) (sq_nonneg _)
    linarith
  linarith

omit [FiniteDimensional ℝ E] in
/-- Coincidence of the fixed-point set of `T_λ(p) = P_P(p - λ • F(p))` (for `λ > 0`) with the
solution set of the variational inequality `VI(P, F)` (`Lemma 4.1`). -/
theorem mem_fixedPoints_projectedForwardOperator_iff (P : Set E) (hPne : P.Nonempty)
    (hPcomp : IsComplete P) (hPconv : Convex ℝ P) {F : E → E} {lam : ℝ} (hlam : 0 < lam)
    (pStar : E) :
    pStar ∈ Function.fixedPoints (projectedForwardOperator P hPne hPcomp hPconv F lam) ↔
      GameTheory.IsVariationalInequalitySol P F pStar := by
  simp only [Function.mem_fixedPoints_iff, projectedForwardOperator]
  exact (GameTheory.isVariationalInequalitySol_iff_hilbertProjection_eq
    hPne hPcomp hPconv hlam).symm

end Lemma41

end Papers.arxiv_2412_18114
