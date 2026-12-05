module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Matthias Beck, Mitsuki Hanada, Max Hlavacek,
John Lentfer, Andrés R. Vindas-Meléndez, and Katie Waddle, "Polyhedral geometry of refined
q,t-Catalan numbers", arXiv:2407.21226 (v1), https://arxiv.org/abs/2407.21226 (Journal of
Combinatorics 17 (2026), no. 2, 179-221). Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv-2407.21226/README.md.
-/

public import PaperLib.Geometry.Convex.IntegerPointTransform.GeneratingFunction
public import Papers.arxiv_2407_21226.HookCones

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Data.Fin.VecNotation
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Rational Generating Function and $q,t$-Symmetry for `(k, k + m, k + m, k + m)`-Dyck Paths

This module formalizes the 12 multivariate subcase generating functions $G_{1.1}, \dots, G_{5.2}$
across Parts 1–5 of Section 5, their specialization $z_1 = z_2 = z_3 = 1$, the repaired rational
generating function for $G(x, y, q, t) = \sum_{k, m \ge 0} C_{(k, k+m, k+m, k+m)}(q, t) x^k y^m$
(Theorem 5.2) together with genuine-carrier counterexample witnesses for the overall sign of the
displayed polynomial $M$, and the resulting $q,t$-symmetry of $C_{(k, a, a, a)}(q, t)$ for all
$k \le a$ (settling Conjecture 5.1 in dimension $4$ for $k \le a$), proved under standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-2407.21226».hookDeg`, `Papers.«arxiv-2407.21226».areaHookFour`,
  `Papers.«arxiv-2407.21226».hookFullWeight`, `Papers.«arxiv-2407.21226».hookQtWeight`,
  `Papers.«arxiv-2407.21226».hookEvalZOne`: $(k, m)$-grading and $(z_1, z_2, z_3, q, t)$ weights.
* `Papers.«arxiv-2407.21226».hookGenPart11`–`Papers.«arxiv-2407.21226».hookGenPart52`,
  `Papers.«arxiv-2407.21226».hookGenPart11_mul_denom` through
  `Papers.«arxiv-2407.21226».hookGenPart52_mul_denom`: all 12 subcase rational generating-function
  identities.
* `Papers.«arxiv-2407.21226».hookGenSeries`, `Papers.«arxiv-2407.21226».hookDenom`,
  `Papers.«arxiv-2407.21226».hookPolyM`, `Papers.«arxiv-2407.21226».hookDisplayedM`,
  `Papers.«arxiv-2407.21226».hookNumerator`, `Papers.«arxiv-2407.21226».thm_kaaa_mul_denom`,
  `Papers.«arxiv-2407.21226».thm_kaaa_eq`: repaired Theorem 5.2.
* `Papers.«arxiv-2407.21226».erratum_thm52_constant_term_witness`,
  `Papers.«arxiv-2407.21226».erratum_thm52_positive_witness`: counterexample witnesses at
  $(k, m) = (0, 0)$ and $(k, m) = (1, 1)$ ($\vec{k} = (1, 2, 2, 2)$) for the overall sign of $M$.
* `Papers.«arxiv-2407.21226».refinedQtCatalanPoly_hookFour_symm`,
  `Papers.«arxiv-2407.21226».refinedQtCatalan_hookFour_symm`,
  `Papers.«arxiv-2407.21226».refinedQtCatalan_kaaa_symm_of_le`: $q,t$-symmetry of
  $C_{(k, k+m, k+m, k+m)}(q, t)$ and $C_{(k, a, a, a)}(q, t)$ for $k \le a$.

## Source correspondence

Corresponds to Section 5 (`\label{sec:kaaa}`, `arXiv:2407.21226v1`, lines 1678–1948 of
`paper_v1.tex`): Theorem 5.2 (`\label{thm:kaaa}`), subcase generating functions
$G_{1.1}$–$G_{5.2}$, and Conjecture 5.1 (`\label{conj:k-symmetry}`) in four parts for $k \le a$.
-/

public section

namespace Papers.arxiv_2407_21226

open Combinatorics Convex

/-! ### 1. Grading, weights, degree-fiber finiteness, and generating series -/

/-- Step-shift projection `hookDeg (k, m, a, b, c) = (k, m)` on `ℤ^5`. -/
def hookDeg (p : Fin 5 → ℤ) : Fin 2 → ℕ := ![(p 0).toNat, (p 1).toNat]

theorem hookDeg_def (p : Fin 5 → ℤ) : hookDeg p = ![(p 0).toNat, (p 1).toNat] := by rfl
@[simp, grind =] theorem hookDeg_zero (p : Fin 5 → ℤ) : hookDeg p 0 = (p 0).toNat := by rfl
@[simp, grind =] theorem hookDeg_one (p : Fin 5 → ℤ) : hookDeg p 1 = (p 1).toNat := by rfl

/-- Linear area functional `6k + 3m - 3a - 2b - c` on `ℤ^5`. -/
def areaHookFour (p : Fin 5 → ℤ) : ℤ := 6 * p 0 + 3 * p 1 - 3 * p 2 - 2 * p 3 - p 4

theorem areaHookFour_def (p : Fin 5 → ℤ) :
    areaHookFour p = 6 * p 0 + 3 * p 1 - 3 * p 2 - 2 * p 3 - p 4 := by rfl

theorem areaHookFour_nonneg {p : Fin 5 → ℤ} (hp : p ∈ hookFourValidSet) :
    0 ≤ areaHookFour p := by
  rw [areaHookFour_def]; rw [mem_hookFourValidSet_iff] at hp; omega

/-- Full five-variable weight $z_1^a z_2^b z_3^c q^{\mathrm{area}(p)} t^{\mathrm{bounce}(p)}$ in
`MvPolynomial (Fin 5) ℤ` with variables `(z₁, z₂, z₃, q, t) = (X 0, X 1, X 2, X 3, X 4)`. -/
noncomputable def hookFullWeight (p : Fin 5 → ℤ) : MvPolynomial (Fin 5) ℤ :=
  MvPolynomial.X 0 ^ (p 2).toNat * MvPolynomial.X 1 ^ (p 3).toNat *
    MvPolynomial.X 2 ^ (p 4).toNat * MvPolynomial.X 3 ^ (areaHookFour p).toNat *
    MvPolynomial.X 4 ^ (bounceHookFour (p 0) (p 1) (p 2) (p 3) (p 4)).toNat

theorem hookFullWeight_def (p : Fin 5 → ℤ) :
    hookFullWeight p =
      MvPolynomial.X 0 ^ (p 2).toNat * MvPolynomial.X 1 ^ (p 3).toNat *
        MvPolynomial.X 2 ^ (p 4).toNat * MvPolynomial.X 3 ^ (areaHookFour p).toNat *
        MvPolynomial.X 4 ^ (bounceHookFour (p 0) (p 1) (p 2) (p 3) (p 4)).toNat := by rfl

/-- Specialized two-variable weight $q^{\mathrm{area}(p)} t^{\mathrm{bounce}(p)}$ in
`MvPolynomial (Fin 2) ℤ` with variables `(q, t) = (X 0, X 1)`. -/
noncomputable def hookQtWeight (p : Fin 5 → ℤ) : MvPolynomial (Fin 2) ℤ :=
  MvPolynomial.X 0 ^ (areaHookFour p).toNat *
    MvPolynomial.X 1 ^ (bounceHookFour (p 0) (p 1) (p 2) (p 3) (p 4)).toNat

theorem hookQtWeight_def (p : Fin 5 → ℤ) :
    hookQtWeight p = MvPolynomial.X 0 ^ (areaHookFour p).toNat *
      MvPolynomial.X 1 ^ (bounceHookFour (p 0) (p 1) (p 2) (p 3) (p 4)).toNat := by rfl

/-- Ring homomorphism specializing `(z₁, z₂, z₃, q, t) ↦ (1, 1, 1, q, t)`. -/
noncomputable def hookEvalZOne : MvPolynomial (Fin 5) ℤ →+* MvPolynomial (Fin 2) ℤ :=
  MvPolynomial.eval₂Hom MvPolynomial.C ![1, 1, 1, MvPolynomial.X 0, MvPolynomial.X 1]

theorem hookEvalZOne_def : hookEvalZOne =
    MvPolynomial.eval₂Hom MvPolynomial.C ![1, 1, 1, MvPolynomial.X 0, MvPolynomial.X 1] := by rfl

@[simp, grind =]
theorem hookEvalZOne_hookFullWeight (p : Fin 5 → ℤ) :
    hookEvalZOne (hookFullWeight p) = hookQtWeight p := by
  simp [hookEvalZOne_def, hookFullWeight_def, hookQtWeight_def]

/-- Finiteness of `(k, m)`-degree fibers of `hookFourValidSet`. -/
theorem hasFiniteDegFibers_hookFourValidSet : HasFiniteDegFibers hookFourValidSet hookDeg := by
  rw [hasFiniteDegFibers_iff]; intro e
  let B : Finset (Fin 5 → ℤ) :=
    (Finset.range (e 0 + 1) ×ˢ
      (Finset.range (2 * e 0 + e 1 + 1) ×ˢ Finset.range (3 * e 0 + 2 * e 1 + 1))).image
      fun t : ℕ × ℕ × ℕ ↦ ![(e 0 : ℤ), (e 1 : ℤ), (t.1 : ℤ), (t.2.1 : ℤ), (t.2.2 : ℤ)]
  refine B.finite_toSet.subset fun p ⟨hp, hdeg⟩ ↦ ?_
  rw [mem_hookFourValidSet_iff] at hp
  have h0 := congrFun hdeg 0; have h1 := congrFun hdeg 1
  simp only [hookDeg_zero, hookDeg_one] at h0 h1
  change p ∈ (B : Set (Fin 5 → ℤ)); rw [Finset.mem_coe, Finset.mem_image]
  refine ⟨((p 2).toNat, (p 3).toNat, (p 4).toNat), ?_, by ext i; fin_cases i <;> simp <;> omega⟩
  simp only [Finset.mem_product, Finset.mem_range]; omega

/-- Formal power series $G(x, y, q, t) = \sum_{k, m \ge 0} C_{(k, k+m, k+m, k+m)}(q, t) x^k y^m$
in `MvPowerSeries (Fin 2) (MvPolynomial (Fin 2) ℤ)`. -/
noncomputable def hookGenSeries : MvPowerSeries (Fin 2) (MvPolynomial (Fin 2) ℤ) :=
  fun e ↦ refinedQtCatalan ![e 0, e 0 + e 1, e 0 + e 1, e 0 + e 1]
    (MvPolynomial.X 0) (MvPolynomial.X 1)

theorem hookGenSeries_def :
    hookGenSeries = fun e ↦ refinedQtCatalan ![e 0, e 0 + e 1, e 0 + e 1, e 0 + e 1]
      (MvPolynomial.X 0) (MvPolynomial.X 1) := by rfl

@[simp, grind =]
theorem coeff_hookGenSeries (k m : ℕ) :
    MvPowerSeries.coeff (toExp ![k, m]) hookGenSeries =
      refinedQtCatalan ![k, k + m, k + m, k + m] (MvPolynomial.X 0) (MvPolynomial.X 1) := by
  change hookGenSeries (toExp ![k, m]) = _; rw [hookGenSeries_def]; simp

/-- Identification of `hookGenSeries` with the weighted integer-point series of
`hookFourValidSet`. -/
theorem hookGenSeries_eq_weightedIntPointSeries :
    hookGenSeries = weightedIntPointSeries hookFourValidSet hookDeg hookQtWeight := by
  apply MvPowerSeries.ext; intro e
  rw [coeff_weightedIntPointSeries_finsupp hookQtWeight hasFiniteDegFibers_hookFourValidSet e]
  change refinedQtCatalan ![e 0, e 0 + e 1, e 0 + e 1, e 0 + e 1]
    (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) (MvPolynomial.X 1) = _
  rw [refinedQtCatalan_def]
  refine Finset.sum_bij (fun D _ ↦
    ![(e 0 : ℤ), (e 1 : ℤ), (D.eastRun 0 : ℤ), (D.eastRun 1 : ℤ), (D.eastRun 2 : ℤ)])
    ?_ ?_ ?_ ?_
  · intro D _; rw [Set.Finite.mem_toFinset]
    exact ⟨mem_hookFourValidSet_of_kDyckPath (e 0) (e 1) D, by ext i; fin_cases i <;> simp⟩
  · intro D₁ _ D₂ _ heq
    apply (kDyckPathHookFourEquiv (e 0) (e 1)).injective; apply Subtype.ext
    rw [coe_kDyckPathHookFourEquiv_apply, coe_kDyckPathHookFourEquiv_apply]
    have h2 : D₁.eastRun 0 = D₂.eastRun 0 := Nat.cast_injective (congrFun heq 2)
    have h3 : D₁.eastRun 1 = D₂.eastRun 1 := Nat.cast_injective (congrFun heq 3)
    have h4 : D₁.eastRun 2 = D₂.eastRun 2 := Nat.cast_injective (congrFun heq 4)
    ext j; fin_cases j <;> simp [h2, h3, h4]
  · intro m hm
    obtain ⟨hp, hdeg⟩ := (Set.Finite.mem_toFinset _).mp hm
    rw [mem_hookFourValidSet_iff] at hp
    have d0 := congrFun hdeg 0; have d1 := congrFun hdeg 1
    simp only [hookDeg_zero, hookDeg_one] at d0 d1
    refine ⟨(kDyckPathHookFourEquiv (e 0) (e 1)).symm
      ⟨![(m 2).toNat, (m 3).toNat, (m 4).toNat], by
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; omega⟩,
      Finset.mem_univ _, by ext i; fin_cases i <;> simp <;> omega⟩
  · intro D _; rw [hookQtWeight_def]
    have ha : (areaHookFour ![(e 0 : ℤ), (e 1 : ℤ), (D.eastRun 0 : ℤ), (D.eastRun 1 : ℤ),
        (D.eastRun 2 : ℤ)]).toNat = D.area := by
      have h := kDyckPath_area_hookFour_eq (e 0) (e 1) D
      rw [areaHookFour_def]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; omega
    have hb : (bounceHookFour (e 0 : ℤ) (e 1 : ℤ) (D.eastRun 0 : ℤ) (D.eastRun 1 : ℤ)
        (D.eastRun 2 : ℤ)).toNat = D.bounce := by
      rw [← kDyckPath_bounce_hookFour_eq (e 0) (e 1) D]; exact Int.toNat_natCast _
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ha, hb]

/-- Five-variable generating series on `hookFourValidSet`. -/
noncomputable def hookFullGenSeries : MvPowerSeries (Fin 2) (MvPolynomial (Fin 5) ℤ) :=
  weightedIntPointSeries hookFourValidSet hookDeg hookFullWeight

/-- Subcase generating series $G_{1.1}$. -/
noncomputable def hookGenPart11 : MvPowerSeries (Fin 2) (MvPolynomial (Fin 5) ℤ) :=
  weightedIntPointSeries hookPart11Set hookDeg hookFullWeight
/-- Subcase generating series $G_{1.2}$. -/
noncomputable def hookGenPart12 : MvPowerSeries (Fin 2) (MvPolynomial (Fin 5) ℤ) :=
  weightedIntPointSeries hookPart12Set hookDeg hookFullWeight
/-- Subcase generating series $G_{1.3}$. -/
noncomputable def hookGenPart13 : MvPowerSeries (Fin 2) (MvPolynomial (Fin 5) ℤ) :=
  weightedIntPointSeries hookPart13Set hookDeg hookFullWeight
/-- Subcase generating series $G_2$. -/
noncomputable def hookGenPart2 : MvPowerSeries (Fin 2) (MvPolynomial (Fin 5) ℤ) :=
  weightedIntPointSeries hookPart2Set hookDeg hookFullWeight
/-- Subcase generating series $G_{3.1}$. -/
noncomputable def hookGenPart31 : MvPowerSeries (Fin 2) (MvPolynomial (Fin 5) ℤ) :=
  weightedIntPointSeries hookPart31Set hookDeg hookFullWeight
/-- Subcase generating series $G_{3.2}$. -/
noncomputable def hookGenPart32 : MvPowerSeries (Fin 2) (MvPolynomial (Fin 5) ℤ) :=
  weightedIntPointSeries hookPart32Set hookDeg hookFullWeight
/-- Subcase generating series $G_{3.3}$. -/
noncomputable def hookGenPart33 : MvPowerSeries (Fin 2) (MvPolynomial (Fin 5) ℤ) :=
  weightedIntPointSeries hookPart33Set hookDeg hookFullWeight
/-- Subcase generating series $G_{4.1}$. -/
noncomputable def hookGenPart41 : MvPowerSeries (Fin 2) (MvPolynomial (Fin 5) ℤ) :=
  weightedIntPointSeries hookPart41Set hookDeg hookFullWeight
/-- Subcase generating series $G_{4.2}$. -/
noncomputable def hookGenPart42 : MvPowerSeries (Fin 2) (MvPolynomial (Fin 5) ℤ) :=
  weightedIntPointSeries hookPart42Set hookDeg hookFullWeight
/-- Subcase generating series $G_{4.3}$. -/
noncomputable def hookGenPart43 : MvPowerSeries (Fin 2) (MvPolynomial (Fin 5) ℤ) :=
  weightedIntPointSeries hookPart43Set hookDeg hookFullWeight
/-- Subcase generating series $G_{5.1}$. -/
noncomputable def hookGenPart51 : MvPowerSeries (Fin 2) (MvPolynomial (Fin 5) ℤ) :=
  weightedIntPointSeries hookPart51Set hookDeg hookFullWeight
/-- Subcase generating series $G_{5.2}$. -/
noncomputable def hookGenPart52 : MvPowerSeries (Fin 2) (MvPolynomial (Fin 5) ℤ) :=
  weightedIntPointSeries hookPart52Set hookDeg hookFullWeight

/-- Specializing $z_1 = z_2 = z_3 = 1$ in `hookFullGenSeries` yields `hookGenSeries`. -/
theorem map_hookEvalZOne_hookFullGenSeries :
    MvPowerSeries.map hookEvalZOne hookFullGenSeries = hookGenSeries := by
  have hcomp : (hookEvalZOne ∘ hookFullWeight) = hookQtWeight :=
    funext hookEvalZOne_hookFullWeight
  rw [hookFullGenSeries, weightedIntPointSeries_map_ringHom hookEvalZOne hookFullWeight
    hasFiniteDegFibers_hookFourValidSet, hcomp, hookGenSeries_eq_weightedIntPointSeries]

private lemma sum_fin12 {M : Type*} [AddCommMonoid M] (f : Fin 12 → M) :
    (∑ i : Fin 12, f i) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 +
      f 11 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + (f 9 + (f 10 +
    f 11)))))))))) = _; abel

/-- Additivity of `hookFullGenSeries` across the 12 disjoint bounce subcases. -/
theorem hookFullGenSeries_eq_sum_subcases :
    hookFullGenSeries =
      hookGenPart11 + hookGenPart12 + hookGenPart13 + hookGenPart2 +
      hookGenPart31 + hookGenPart32 + hookGenPart33 +
      hookGenPart41 + hookGenPart42 + hookGenPart43 + hookGenPart51 + hookGenPart52 := by
  have hfin : ∀ i ∈ (Finset.univ : Finset (Fin 12)),
      HasFiniteDegFibers (hookSubcaseSet i) hookDeg := fun i _ ↦
    hasFiniteDegFibers_hookFourValidSet.subset fun p hp ↦
      iUnion_hookSubcaseSet ▸ Set.mem_iUnion.mpr ⟨i, hp⟩
  have h := weightedIntPointSeries_biUnion_finset_disjoint Finset.univ hookSubcaseSet
    hookFullWeight (by simpa using pairwiseDisjoint_hookSubcaseSet) hfin
  have hu : (⋃ i ∈ (Finset.univ : Finset (Fin 12)), hookSubcaseSet i) = hookFourValidSet := by
    simpa using iUnion_hookSubcaseSet
  rw [hu] at h; rw [hookFullGenSeries, h, sum_fin12, hookSubcaseSet_def]; rfl

/-! ### 2. Twelve subcase rational generating-function identities ($G_{1.1}$–$G_{5.2}$) -/

section SubcaseGeneratingFunctions

local notation "PS5" => MvPowerSeries (Fin 2) (MvPolynomial (Fin 5) ℤ)
local notation "x₅" => (MvPowerSeries.X (0 : Fin 2) : PS5)
local notation "y₅" => (MvPowerSeries.X (1 : Fin 2) : PS5)
local notation "z₁" => (MvPowerSeries.C (MvPolynomial.X 0 : MvPolynomial (Fin 5) ℤ) : PS5)
local notation "z₂" => (MvPowerSeries.C (MvPolynomial.X 1 : MvPolynomial (Fin 5) ℤ) : PS5)
local notation "z₃" => (MvPowerSeries.C (MvPolynomial.X 2 : MvPolynomial (Fin 5) ℤ) : PS5)
local notation "q₅" => (MvPowerSeries.C (MvPolynomial.X 3 : MvPolynomial (Fin 5) ℤ) : PS5)
local notation "t₅" => (MvPowerSeries.C (MvPolynomial.X 4 : MvPolynomial (Fin 5) ℤ) : PS5)

private def v1 : Fin 5 → ℤ := ![1, 0, 0, 2, 0]
private def v2 : Fin 5 → ℤ := ![1, 0, 1, 0, 0]
private def v3 : Fin 5 → ℤ := ![1, 0, 0, 0, 0]
private def v4 : Fin 5 → ℤ := ![0, 1, 0, 0, 0]
private def v5 : Fin 5 → ℤ := ![0, 1, 0, 1, 0]
private def v6 : Fin 5 → ℤ := ![1, 0, 1, 1, 0]
private def v7 : Fin 5 → ℤ := ![1, 0, 1, 1, 1]
private def v8 : Fin 5 → ℤ := ![1, 0, 0, 2, 1]
private def v9 : Fin 5 → ℤ := ![1, 0, 1, 0, 2]
private def v10 : Fin 5 → ℤ := ![1, 0, 0, 0, 3]
private def v11 : Fin 5 → ℤ := ![0, 1, 0, 0, 2]
private def v12 : Fin 5 → ℤ := ![0, 1, 0, 1, 1]

@[simp] private lemma hv1 : hookV1 = v1 := hookV1_def
@[simp] private lemma hv2 : hookV2 = v2 := hookV2_def
@[simp] private lemma hv3 : hookV3 = v3 := hookV3_def
@[simp] private lemma hv4 : hookV4 = v4 := hookV4_def
@[simp] private lemma hv5 : hookV5 = v5 := hookV5_def
@[simp] private lemma hv6 : hookV6 = v6 := hookV6_def
@[simp] private lemma hv7 : hookV7 = v7 := hookV7_def
@[simp] private lemma hv8 : hookV8 = v8 := hookV8_def
@[simp] private lemma hv9 : hookV9 = v9 := hookV9_def
@[simp] private lemma hv10 : hookV10 = v10 := hookV10_def
@[simp] private lemma hv11 : hookV11 = v11 := hookV11_def
@[simp] private lemma hv12 : hookV12 = v12 := hookV12_def

private noncomputable def term5 (p : Fin 5 → ℤ) (a b : ℕ) : PS5 :=
  x₅ ^ (p 0).toNat * y₅ ^ (p 1).toNat * z₁ ^ (p 2).toNat * z₂ ^ (p 3).toNat *
    z₃ ^ (p 4).toNat * q₅ ^ a * t₅ ^ b

private lemma C_wt_monomial_eq_term5 (p : Fin 5 → ℤ) (a b : ℕ) :
    (MvPowerSeries.C
        (MvPolynomial.X 0 ^ (p 2).toNat * MvPolynomial.X 1 ^ (p 3).toNat *
          MvPolynomial.X 2 ^ (p 4).toNat * MvPolynomial.X 3 ^ a * MvPolynomial.X 4 ^ b :
            MvPolynomial (Fin 5) ℤ) *
      MvPowerSeries.monomial (toExp (hookDeg p)) 1 : PS5) = term5 p a b := by
  have hm : (MvPowerSeries.monomial (toExp (hookDeg p)) (1 : MvPolynomial (Fin 5) ℤ) : PS5) =
      x₅ ^ (p 0).toNat * y₅ ^ (p 1).toNat := by
    simp only [MvPowerSeries.X_pow_eq, MvPowerSeries.monomial_mul_monomial, one_mul]
    suffices toExp (hookDeg p) =
        Finsupp.single 0 (p 0).toNat + Finsupp.single 1 (p 1).toNat by rw [this]
    apply DFunLike.ext; intro i; fin_cases i <;> simp
  have halg (A : Type) [CommRing A] (u₁ u₂ u₃ u₄ u₅ x y : A) :
      (u₁ * u₂ * u₃ * u₄ * u₅) * (x * y) = x * y * u₁ * u₂ * u₃ * u₄ * u₅ := by ring
  dsimp only [term5]; rw [hm]; simp only [map_mul, map_pow]; exact halg _ _ _ _ _ _ _ _

private lemma toNat_add_sum_smul {r : ℕ} {c : ℤ} (hc : 0 ≤ c) (n : Fin r → ℕ) {g : Fin r → ℤ}
    (hg : ∀ j, 0 ≤ g j) :
    (c + ∑ j, (n j : ℤ) * g j).toNat = c.toNat + ∑ j, n j * (g j).toNat := by
  have hcast : ((c.toNat + ∑ j, n j * (g j).toNat : ℕ) : ℤ) = c + ∑ j, (n j : ℤ) * g j := by
    push_cast; rw [Int.ofNat_toNat, max_eq_left hc]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [Int.ofNat_toNat, max_eq_left (hg j)]
  rw [← hcast, Int.toNat_natCast]

private lemma areaHookFour_add_sum {r : ℕ} (p : Fin 5 → ℤ) (n : Fin r → ℕ)
    (g : Fin r → Fin 5 → ℤ) :
    areaHookFour (p + ∑ j, (n j : ℤ) • g j) =
      areaHookFour p + ∑ j, (n j : ℤ) * areaHookFour (g j) := by
  simp only [areaHookFour_def, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have h : ∀ j : Fin r, (n j : ℤ) * (6 * g j 0 + 3 * g j 1 - 3 * g j 2 - 2 * g j 3 - g j 4) =
      6 * ((n j : ℤ) * g j 0) + 3 * ((n j : ℤ) * g j 1) - 3 * ((n j : ℤ) * g j 2) -
        2 * ((n j : ℤ) * g j 3) - (n j : ℤ) * g j 4 := fun _ ↦ by ring
  simp_rw [h, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]; ring

private lemma ceil2 (n : ℤ) : ⌈(n : ℚ) / 2⌉ = (n + 1) / 2 := by
  have h := Rat.ceil_intCast_div_natCast n 2; norm_num at h; omega
private lemma ceil3 (n : ℤ) : ⌈(n : ℚ) / 3⌉ = (n + 2) / 3 := by
  have h := Rat.ceil_intCast_div_natCast n 3; norm_num at h; omega

private lemma tiled_finset_full_gf {r : ℕ} (C : HalfOpenSimplicialCone 5 r)
    (gens : Fin r → Fin 5 → ℤ) (X : Set (Fin 5 → ℤ)) (S : Finset (Fin 5 → ℤ))
    (B : (Fin 5 → ℤ) → ℤ) (sBounce : Fin r → ℕ) (hgens : C.gens = gens)
    (hX : X = C.tiledSet (S : Set (Fin 5 → ℤ)))
    (hsub : (S : Set (Fin 5 → ℤ)) ⊆ C.parLatticePoints)
    (hvalid : X ⊆ hookFourValidSet)
    (hB : ∀ q ∈ X, bounceHookFour (q 0) (q 1) (q 2) (q 3) (q 4) = B q)
    (hlin : ∀ (p : Fin 5 → ℤ) (n : Fin r → ℕ),
      B (p + ∑ j, (n j : ℤ) • gens j) = B p + ∑ j, (n j : ℤ) * (sBounce j : ℤ))
    (hs : ∀ p ∈ S, ∀ i, 0 ≤ p i := by decide) (hg : ∀ j i, 0 ≤ gens j i := by decide)
    (hpos : ∀ j, 0 < gens j 0 + gens j 1 := by decide)
    (hap : ∀ p ∈ S, 0 ≤ areaHookFour p := by decide)
    (hag : ∀ j, 0 ≤ areaHookFour (gens j) := by decide) :
    (∏ j : Fin r, (1 - term5 (gens j) (areaHookFour (gens j)).toNat (sBounce j))) *
      weightedIntPointSeries X hookDeg hookFullWeight =
    ∑ p ∈ S, term5 p (areaHookFour p).toNat (B p).toNat := by
  let sWt : Fin r → MvPolynomial (Fin 5) ℤ := fun j ↦
    MvPolynomial.X 0 ^ (gens j 2).toNat * MvPolynomial.X 1 ^ (gens j 3).toNat *
      MvPolynomial.X 2 ^ (gens j 4).toNat * MvPolynomial.X 3 ^ (areaHookFour (gens j)).toNat *
      MvPolynomial.X 4 ^ sBounce j
  have hstep : ∀ j, hookDeg (gens j) ≠ 0 := fun j h0 ↦ by
    have c0 := congrFun h0 0; have c1 := congrFun h0 1
    simp only [hookDeg_zero, hookDeg_one, Pi.zero_apply] at c0 c1
    have := hg j 0; have := hg j 1; have := hpos j; omega
  have hp_memX : ∀ p ∈ S, p ∈ X := fun p hp ↦ by
    rw [hX, HalfOpenSimplicialCone.mem_tiledSet_iff]; exact ⟨p, hp, 0, by simp⟩
  have hval (p : Fin 5 → ℤ) (hp : p ∈ S) (n : Fin r → ℕ) (c : Fin 5) :
      (p c + ∑ j, (n j : ℤ) * gens j c).toNat = (p c).toNat + ∑ j, n j * (gens j c).toNat :=
    toNat_add_sum_smul (hs p hp c) n (fun j ↦ hg j c)
  have h := C.prod_one_sub_mul_weightedIntPointSeries_tiledSet hsub S.finite_toSet
    (deg := hookDeg) (wt := hookFullWeight)
    (stepDeg := fun j ↦ hookDeg (gens j)) (stepWt := sWt) hstep
    (fun p hp n ↦ by
      rw [Finset.mem_coe] at hp; rw [hgens]; ext i; fin_cases i <;> simp [hval p hp n])
    (fun p hp n ↦ by
      rw [Finset.mem_coe] at hp
      let m := p + ∑ j, (n j : ℤ) • gens j
      have hm_eq : m = p + ∑ j, (n j : ℤ) • C.gens j := by rw [hgens]
      have hmX : m ∈ X := by
        rw [hX, HalfOpenSimplicialCone.mem_tiledSet_iff]; exact ⟨p, hp, n, hm_eq⟩
      have hpX : p ∈ X := hp_memX p hp
      rw [← hm_eq]
      have hm_c : ∀ c : Fin 5, (m c).toNat = (p c).toNat + ∑ j, n j * (gens j c).toNat :=
        fun c ↦ by
          simp only [m, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          exact hval p hp n c
      have ha : (areaHookFour m).toNat =
          (areaHookFour p).toNat + ∑ j, n j * (areaHookFour (gens j)).toNat := by
        rw [areaHookFour_add_sum]; exact toNat_add_sum_smul (hap p hp) n hag
      have hbp_nn : 0 ≤ B p := by rw [← hB p hpX]; exact bounceHookFour_nonneg (hvalid hpX)
      have hb : (bounceHookFour (m 0) (m 1) (m 2) (m 3) (m 4)).toNat =
          (B p).toNat + ∑ j, n j * sBounce j := by
        rw [hB m hmX, hlin p n]
        simpa using toNat_add_sum_smul hbp_nn n (fun j ↦ Nat.cast_nonneg (sBounce j))
      rw [hookFullWeight_def, hookFullWeight_def, hB p hpX, hm_c 2, hm_c 3, hm_c 4, ha, hb]
      dsimp only [sWt]
      simp only [pow_add, mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum,
        mul_comm _ (n _)]; ring)
  rw [← hX, Finset.finite_toSet_toFinset] at h
  have hL : (∏ j : Fin r, (1 - MvPowerSeries.C (sWt j) *
      MvPowerSeries.monomial (toExp (hookDeg (gens j))) 1)) =
      ∏ j : Fin r, (1 - term5 (gens j) (areaHookFour (gens j)).toNat (sBounce j)) :=
    Finset.prod_congr rfl fun j _ ↦ by rw [C_wt_monomial_eq_term5]
  have hR : (∑ p ∈ S, MvPowerSeries.C (hookFullWeight p) *
      MvPowerSeries.monomial (toExp (hookDeg p)) 1) =
      ∑ p ∈ S, term5 p (areaHookFour p).toNat (B p).toNat :=
    Finset.sum_congr rfl fun p hp ↦ by
      rw [hookFullWeight_def, hB p (hp_memX p hp), C_wt_monomial_eq_term5]
  rwa [hL, hR] at h

private lemma full_cone_tiled {r : ℕ} (C : HalfOpenSimplicialCone 5 r) (S : Finset (Fin 5 → ℤ))
    (hpar : C.parLatticePoints = (S : Set (Fin 5 → ℤ))) :
    C.latticePoints = C.tiledSet (S : Set (Fin 5 → ℤ)) ∧
      (S : Set (Fin 5 → ℤ)) ⊆ C.parLatticePoints :=
  ⟨by rw [← hpar, C.tiledSet_parLatticePoints], by rw [hpar]⟩

private lemma even_cone_tiled (C : HalfOpenSimplicialCone 5 5) (S : Finset (Fin 5 → ℤ))
    (hev : ∀ j, Even (C.gens j 3))
    (hpar : {p ∈ C.parLatticePoints | Even (p 3)} = (S : Set (Fin 5 → ℤ))) :
    {p ∈ C.latticePoints | Even (p 3)} = C.tiledSet (S : Set (Fin 5 → ℤ)) ∧
      (S : Set (Fin 5 → ℤ)) ⊆ C.parLatticePoints :=
  ⟨by rw [← hpar, C.latticePoints_even_eq_tiledSet hev],
    fun p hp ↦ (by rwa [← hpar] at hp : p ∈ {p ∈ C.parLatticePoints | Even (p 3)}).1⟩

private lemma odd_cone_tiled (C : HalfOpenSimplicialCone 5 5) (S : Finset (Fin 5 → ℤ))
    (hev : ∀ j, Even (C.gens j 3))
    (hpar : {p ∈ C.parLatticePoints | Odd (p 3)} = (S : Set (Fin 5 → ℤ))) :
    {p ∈ C.latticePoints | Odd (p 3)} = C.tiledSet (S : Set (Fin 5 → ℤ)) ∧
      (S : Set (Fin 5 → ℤ)) ⊆ C.parLatticePoints :=
  ⟨by rw [← hpar, C.latticePoints_odd_eq_tiledSet hev],
    fun p hp ↦ (by rwa [← hpar] at hp : p ∈ {p ∈ C.parLatticePoints | Odd (p 3)}).1⟩

private lemma sum_finset2 {M : Type*} [AddCommMonoid M] (f : (Fin 5 → ℤ) → M)
    (p₁ p₂ : Fin 5 → ℤ) (h₁₂ : p₁ ≠ p₂ := by decide) :
    (∑ p ∈ ({p₁, p₂} : Finset (Fin 5 → ℤ)), f p) = f p₁ + f p₂ := Finset.sum_pair h₁₂

private lemma sum_finset3 {M : Type*} [AddCommMonoid M] (f : (Fin 5 → ℤ) → M)
    (p₁ p₂ p₃ : Fin 5 → ℤ) (h₁₂ : p₁ ≠ p₂ := by decide) (h₁₃ : p₁ ≠ p₃ := by decide)
    (h₂₃ : p₂ ≠ p₃ := by decide) :
    (∑ p ∈ ({p₁, p₂, p₃} : Finset (Fin 5 → ℤ)), f p) = f p₁ + f p₂ + f p₃ := by
  rw [Finset.sum_insert (by simp [h₁₂, h₁₃]), Finset.sum_pair h₂₃, add_assoc]

private lemma series_union2 {X A B : Set (Fin 5 → ℤ)} (hU : A ∪ B = X) (hd : Disjoint A B)
    (hv : X ⊆ hookFourValidSet) :
    weightedIntPointSeries X hookDeg hookFullWeight =
      weightedIntPointSeries A hookDeg hookFullWeight +
      weightedIntPointSeries B hookDeg hookFullWeight := by
  rw [← hU]
  exact weightedIntPointSeries_union_disjoint hookFullWeight hd
    (hasFiniteDegFibers_hookFourValidSet.subset fun _ hp ↦ hv (hU ▸ Set.mem_union_left _ hp))
    (hasFiniteDegFibers_hookFourValidSet.subset fun _ hp ↦ hv (hU ▸ Set.mem_union_right _ hp))

private lemma pair_tiled_gf {r : ℕ} (C : HalfOpenSimplicialCone 5 r) (gens : Fin r → Fin 5 → ℤ)
    (X : Set (Fin 5 → ℤ)) (q₁ q₂ : Fin 5 → ℤ) (B : (Fin 5 → ℤ) → ℤ) (sB : Fin r → ℕ)
    (hgens : C.gens = gens)
    (htiled : X = C.tiledSet ({q₁, q₂} : Finset (Fin 5 → ℤ)) ∧
      (({q₁, q₂} : Finset (Fin 5 → ℤ)) : Set (Fin 5 → ℤ)) ⊆ C.parLatticePoints)
    (hvalid : X ⊆ hookFourValidSet)
    (hB : ∀ q ∈ X, bounceHookFour (q 0) (q 1) (q 2) (q 3) (q 4) = B q)
    (hlin : ∀ (p : Fin 5 → ℤ) (n : Fin r → ℕ),
      B (p + ∑ j, (n j : ℤ) • gens j) = B p + ∑ j, (n j : ℤ) * (sB j : ℤ))
    (hs : ∀ p ∈ ({q₁, q₂} : Finset (Fin 5 → ℤ)), ∀ i, 0 ≤ p i := by decide)
    (hg : ∀ j i, 0 ≤ gens j i := by decide) (hpos : ∀ j, 0 < gens j 0 + gens j 1 := by decide)
    (hap : ∀ p ∈ ({q₁, q₂} : Finset (Fin 5 → ℤ)), 0 ≤ areaHookFour p := by decide)
    (hag : ∀ j, 0 ≤ areaHookFour (gens j) := by decide) (hne : q₁ ≠ q₂ := by decide) :
    (∏ j : Fin r, (1 - term5 (gens j) (areaHookFour (gens j)).toNat (sB j))) *
      weightedIntPointSeries X hookDeg hookFullWeight =
    term5 q₁ (areaHookFour q₁).toNat (B q₁).toNat +
      term5 q₂ (areaHookFour q₂).toNat (B q₂).toNat := by
  have h := tiled_finset_full_gf C gens X {q₁, q₂} B sB hgens htiled.1 htiled.2 hvalid hB hlin
    hs hg hpos hap hag
  rwa [sum_finset2 _ q₁ q₂ hne] at h

/-- Rational generating function $G_{1.1}$ (Part 1, Case 1). -/
theorem hookGenPart11_mul_denom :
    (1 - x₅ * z₁ * q₅ ^ 3 * t₅ ^ 3) * (1 - y₅ * q₅ ^ 3) * (1 - x₅ * q₅ ^ 6) *
      hookGenPart11 = 1 := by
  obtain ⟨hX, hsub⟩ := full_cone_tiled hookCone11 _ parLatticePoints_hookCone11
  have h := tiled_finset_full_gf hookCone11 ![v2, v4, v3] hookCone11.latticePoints _
    (fun q ↦ 3 * q 2) ![3, 0, 0] (by simp [hookCone11_gens]) hX hsub
    (by rw [latticePoints_hookCone11]; exact fun _ hp ↦ (mem_hookPart11Set_iff.mp hp).1)
    (fun q hq ↦ by
      rw [latticePoints_hookCone11, mem_hookPart11Set_iff] at hq
      exact bounceHookFour_part1_case1 hq.2.1 hq.2.2)
    (fun p n ↦ by simp [Fin.sum_univ_three, v2, v4, v3]; ring)
  rw [latticePoints_hookCone11, Fin.prod_univ_three, Finset.sum_singleton] at h
  dsimp only [v2, v4, v3, areaHookFour, term5] at h; norm_num at h; exact h

/-- Rational generating function $G_{1.2}$ (Part 1, Case 2). -/
theorem hookGenPart12_mul_denom :
    (1 - x₅ * z₃ ^ 3 * q₅ ^ 3 * t₅) * (1 - x₅ * q₅ ^ 6) * (1 - x₅ * z₁ * q₅ ^ 3 * t₅ ^ 3) *
      (1 - y₅ * q₅ ^ 3) * hookGenPart12 =
      x₅ * z₃ * q₅ ^ 3 * t₅ * (q₅ ^ 2 + z₃ * q₅ + z₃ ^ 2) := by
  obtain ⟨hX, hsub⟩ := full_cone_tiled hookCone12 _ parLatticePoints_hookCone12
  have h := tiled_finset_full_gf hookCone12 ![v10, v3, v2, v4] hookCone12.latticePoints _
    (fun q ↦ 3 * q 2 + (q 4 + 2) / 3) ![1, 0, 3, 0] (by simp [hookCone12_gens]) hX hsub
    (by rw [latticePoints_hookCone12]; exact fun _ hp ↦ (mem_hookPart12Set_iff.mp hp).1)
    (fun q hq ↦ by
      rw [latticePoints_hookCone12, mem_hookPart12Set_iff] at hq
      rw [bounceHookFour_part1_case2 hq.2.1 hq.2.2.1 hq.2.2.2, ceil3])
    (fun p n ↦ by simp [Fin.sum_univ_four, v10, v3, v2, v4]; omega)
  rw [latticePoints_hookCone12, Fin.prod_univ_four,
    sum_finset3 _ ![1, 0, 0, 0, 1] ![1, 0, 0, 0, 2] ![1, 0, 0, 0, 3]] at h
  dsimp only [v10, v3, v2, v4, areaHookFour, term5] at h; norm_num at h
  rw [← hookGenPart12] at h; rw [h]
  exact (by intro A _ x z q t; ring : ∀ (A : Type) [CommRing A] (x z q t : A),
    x * z * q ^ 5 * t + x * z ^ 2 * q ^ 4 * t + x * z ^ 3 * q ^ 3 * t =
      x * z * q ^ 3 * t * (q ^ 2 + z * q + z ^ 2)) _ _ _ _ _

private def bounce13 (q : Fin 5 → ℤ) : ℤ := 2 * q 2 + q 0 + (q 4 - 3 * (q 0 - q 2) + 1) / 2

/-- Rational generating function $G_{1.3}$ (Part 1, Case 3). -/
theorem hookGenPart13_mul_denom :
    (1 - x₅ * z₃ ^ 3 * q₅ ^ 3 * t₅) * (1 - y₅ * q₅ ^ 3) * (1 - x₅ * z₁ * q₅ ^ 3 * t₅ ^ 3) *
      (1 - x₅ * z₁ * z₃ ^ 2 * q₅ * t₅ ^ 4) * (1 - y₅ * z₃ ^ 2 * q₅ * t₅) * hookGenPart13 =
      (1 - x₅ * z₁ * z₃ ^ 2 * q₅ * t₅ ^ 4) * (y₅ * z₃ * q₅ ^ 2 * t₅ + y₅ * z₃ ^ 2 * q₅ * t₅) +
      (1 - y₅ * q₅ ^ 3) * (x₅ * z₁ * z₃ * q₅ ^ 2 * t₅ ^ 4 + x₅ * z₁ * z₃ ^ 2 * q₅ * t₅ ^ 4) := by
  have hv13 : hookPart13Set ⊆ hookFourValidSet := fun _ h ↦ (mem_hookPart13Set_iff.mp h).1
  have hb13 (q : Fin 5 → ℤ) (hq : q ∈ hookPart13Set) :
      bounceHookFour (q 0) (q 1) (q 2) (q 3) (q 4) = bounce13 q := by
    obtain ⟨h1, h2, h3⟩ := mem_hookPart13Set_iff.mp hq
    rw [bounceHookFour_part1_case3 h1 h2 h3, ceil2]; rfl
  have hA := pair_tiled_gf hookCone13A ![v10, v4, v2, v11] _ ![0, 1, 0, 0, 1] ![0, 1, 0, 0, 2]
    bounce13 ![1, 0, 3, 1] (by simp [hookCone13A_gens])
    (full_cone_tiled _ _ parLatticePoints_hookCone13A)
    (fun _ hp ↦ hv13 (union_hookCone13 ▸ Set.mem_union_left _ hp))
    (fun q hq ↦ hb13 q (union_hookCone13 ▸ Set.mem_union_left _ hq))
    (fun p n ↦ by simp [bounce13, Fin.sum_univ_four, v10, v4, v2, v11]; omega)
  have hB := pair_tiled_gf hookCone13B ![v10, v2, v9, v11] _ ![1, 0, 1, 0, 1] ![1, 0, 1, 0, 2]
    bounce13 ![1, 3, 4, 1] (by simp [hookCone13B_gens])
    (full_cone_tiled _ _ parLatticePoints_hookCone13B)
    (fun _ hp ↦ hv13 (union_hookCone13 ▸ Set.mem_union_right _ hp))
    (fun q hq ↦ hb13 q (union_hookCone13 ▸ Set.mem_union_right _ hq))
    (fun p n ↦ by simp [bounce13, Fin.sum_univ_four, v10, v2, v9, v11]; omega)
  rw [Fin.prod_univ_four] at hA hB
  dsimp only [v10, v4, v2, v9, v11, areaHookFour, bounce13, term5] at hA hB; norm_num at hA hB
  rw [hookGenPart13, series_union2 union_hookCone13 disjoint_hookCone13A_13B hv13]
  exact (by intro A _ d10 d4 d2 d9 d11 gA gB nA nB eA eB; linear_combination d9 * eA + d4 * eB :
    ∀ (A : Type) [CommRing A] (d10 d4 d2 d9 d11 gA gB nA nB : A),
      d10 * d4 * d2 * d11 * gA = nA → d10 * d2 * d9 * d11 * gB = nB →
      d10 * d4 * d2 * d9 * d11 * (gA + gB) = d9 * nA + d4 * nB) _ _ _ _ _ _ _ _ _ _ hA hB

/-- Rational generating function $G_2$ (Part 2). -/
theorem hookGenPart2_mul_denom :
    (1 - x₅ * z₁ * q₅ ^ 3 * t₅ ^ 3) * (1 - y₅ * q₅ ^ 3) * (1 - x₅ * z₂ ^ 2 * q₅ ^ 2 * t₅ ^ 2) *
      (1 - x₅ * q₅ ^ 6) * hookGenPart2 =
      x₅ * z₂ * q₅ ^ 4 * t₅ ^ 2 + x₅ * z₂ ^ 2 * q₅ ^ 2 * t₅ ^ 2 := by
  obtain ⟨hX, hsub⟩ := full_cone_tiled hookCone2 _ parLatticePoints_hookCone2
  have h := tiled_finset_full_gf hookCone2 ![v2, v4, v1, v3] hookCone2.latticePoints _
    (fun q ↦ 3 * q 2 + 2 * ((q 3 + 1) / 2)) ![3, 0, 2, 0] (by simp [hookCone2_gens]) hX hsub
    (by rw [latticePoints_hookCone2]; exact fun _ hp ↦ (mem_hookPart2Set_iff.mp hp).1)
    (fun q hq ↦ by
      rw [latticePoints_hookCone2, mem_hookPart2Set_iff] at hq
      rw [bounceHookFour_part2 hq.2.1 hq.2.2.1 hq.2.2.2, ceil2])
    (fun p n ↦ by simp [Fin.sum_univ_four, v2, v4, v1, v3]; omega)
  rw [latticePoints_hookCone2, Fin.prod_univ_four,
    sum_finset2 _ ![1, 0, 0, 1, 0] ![1, 0, 0, 2, 0]] at h
  dsimp only [v2, v4, v1, v3, areaHookFour, term5] at h; norm_num at h; exact h

/-- Rational generating function $G_{3.1}$ (Part 3, Case 1). -/
theorem hookGenPart31_mul_denom :
    (1 - y₅ * q₅ ^ 3) * (1 - x₅ * z₂ ^ 2 * q₅ ^ 2 * t₅ ^ 2) * (1 - x₅ * z₁ * q₅ ^ 3 * t₅ ^ 3) *
      (1 - x₅ * z₃ ^ 3 * q₅ ^ 3 * t₅) * (1 - x₅ * q₅ ^ 6) * hookGenPart31 =
      x₅ ^ 2 * z₂ ^ 2 * z₃ * q₅ ^ 7 * t₅ ^ 3 + x₅ ^ 2 * z₂ ^ 2 * z₃ ^ 2 * q₅ ^ 6 * t₅ ^ 3 +
      x₅ ^ 2 * z₂ ^ 2 * z₃ ^ 3 * q₅ ^ 5 * t₅ ^ 3 := by
  obtain ⟨hX, hsub⟩ := even_cone_tiled hookCone34_1 _ even_gens_hookCone34_1
    even_parLatticePoints_hookCone34_1
  have h := tiled_finset_full_gf hookCone34_1 ![v4, v1, v2, v10, v3]
    {p ∈ hookCone34_1.latticePoints | Even (p 3)} _
    (fun q ↦ 3 * q 2 + 2 * ((q 3 + 1) / 2) + (q 4 + 2) / 3) ![0, 2, 3, 1, 0]
    (by simp [hookCone34_1_gens]) hX hsub
    (by rw [even_latticePoints_hookCone34_1]; exact fun _ hp ↦ (mem_hookPart31Set_iff.mp hp).1)
    (fun q hq ↦ by
      rw [even_latticePoints_hookCone34_1, mem_hookPart31Set_iff] at hq
      rw [bounceHookFour_part3_case1 hq.2.1 hq.2.2.1 hq.2.2.2.1 hq.2.2.2.2.1 hq.2.2.2.2.2,
        ceil2, ceil3])
    (fun p n ↦ by simp [Fin.sum_univ_five, v4, v1, v2, v10, v3]; omega)
  rw [even_latticePoints_hookCone34_1, Fin.prod_univ_five,
    sum_finset3 _ ![2, 0, 0, 2, 1] ![2, 0, 0, 2, 2] ![2, 0, 0, 2, 3]] at h
  dsimp only [v4, v1, v2, v10, v3, areaHookFour, term5] at h; norm_num at h; exact h

private def bounce32 (q : Fin 5 → ℤ) : ℤ :=
  2 * q 2 + (q 3 + 1) / 2 + q 0 + (q 4 - 3 * (q 0 - q 2 - (q 3 + 1) / 2) + 1) / 2

/-- Rational generating function $G_{3.2}$ (Part 3, Case 2). -/
theorem hookGenPart32_mul_denom :
    (1 - y₅ * q₅ ^ 3) * (1 - y₅ * z₃ ^ 2 * q₅ * t₅) * (1 - x₅ * z₃ ^ 3 * q₅ ^ 3 * t₅) *
      (1 - x₅ * z₂ ^ 2 * q₅ ^ 2 * t₅ ^ 2) * (1 - x₅ * z₁ * q₅ ^ 3 * t₅ ^ 3) *
      (1 - x₅ * z₁ * z₃ ^ 2 * q₅ * t₅ ^ 4) * hookGenPart32 =
      (1 - x₅ * z₁ * z₃ ^ 2 * q₅ * t₅ ^ 4) *
        (x₅ * y₅ * z₂ ^ 2 * z₃ * q₅ ^ 4 * t₅ ^ 3 + x₅ * y₅ * z₂ ^ 2 * z₃ ^ 2 * q₅ ^ 3 * t₅ ^ 3) +
      (1 - y₅ * q₅ ^ 3) *
        (x₅ ^ 2 * z₁ * z₂ ^ 2 * z₃ * q₅ ^ 4 * t₅ ^ 6 +
          x₅ ^ 2 * z₁ * z₂ ^ 2 * z₃ ^ 2 * q₅ ^ 3 * t₅ ^ 6) := by
  have hv32 : hookPart32Set ⊆ hookFourValidSet := fun _ h ↦ (mem_hookPart32Set_iff.mp h).1
  have hb32 (q : Fin 5 → ℤ) (hq : q ∈ hookPart32Set) :
      bounceHookFour (q 0) (q 1) (q 2) (q 3) (q 4) = bounce32 q := by
    obtain ⟨_, h2, h3, h4, h5, h6⟩ := mem_hookPart32Set_iff.mp hq
    rw [bounceHookFour_part3_case2 h2 h3 h4 h5 h6, ceil2, ceil2]; rfl
  have hA := pair_tiled_gf hookCone34_2A ![v4, v11, v10, v1, v2] _ ![1, 1, 0, 2, 1]
    ![1, 1, 0, 2, 2] bounce32 ![0, 1, 1, 2, 3] (by simp [hookCone34_2A_gens])
    (even_cone_tiled _ _ even_gens_hookCone34_2A even_parLatticePoints_hookCone34_2A)
    (fun _ hp ↦ hv32 (even_union_hookCone34_2 ▸ Set.mem_union_left _ hp))
    (fun q hq ↦ hb32 q (even_union_hookCone34_2 ▸ Set.mem_union_left _ hq))
    (fun p n ↦ by simp [bounce32, Fin.sum_univ_five, v4, v11, v10, v1, v2]; omega)
  have hB := pair_tiled_gf hookCone34_2B ![v11, v10, v1, v2, v9] _ ![2, 0, 1, 2, 1]
    ![2, 0, 1, 2, 2] bounce32 ![1, 1, 2, 3, 4] (by simp [hookCone34_2B_gens])
    (even_cone_tiled _ _ even_gens_hookCone34_2B even_parLatticePoints_hookCone34_2B)
    (fun _ hp ↦ hv32 (even_union_hookCone34_2 ▸ Set.mem_union_right _ hp))
    (fun q hq ↦ hb32 q (even_union_hookCone34_2 ▸ Set.mem_union_right _ hq))
    (fun p n ↦ by simp [bounce32, Fin.sum_univ_five, v11, v10, v1, v2, v9]; omega)
  rw [Fin.prod_univ_five] at hA hB
  dsimp only [v4, v11, v10, v1, v2, v9, areaHookFour, bounce32, term5] at hA hB; norm_num at hA hB
  rw [hookGenPart32, series_union2 even_union_hookCone34_2
    (disjoint_hookCone34_2A_2B.mono (fun _ h ↦ h.1) (fun _ h ↦ h.1)) hv32]
  exact (by
    intro A _ d4 d11 d10 d1 d2 d9 gA gB nA nB eA eB; linear_combination d9 * eA + d4 * eB :
    ∀ (A : Type) [CommRing A] (d4 d11 d10 d1 d2 d9 gA gB nA nB : A),
      d4 * d11 * d10 * d1 * d2 * gA = nA → d11 * d10 * d1 * d2 * d9 * gB = nB →
      d4 * d11 * d10 * d1 * d2 * d9 * (gA + gB) = d9 * nA + d4 * nB) _ _ _ _ _ _ _ _ _ _ _ hA hB

/-- Rational generating function $G_{3.3}$ (Part 3, Case 3). -/
theorem hookGenPart33_mul_denom :
    (1 - x₅ * z₃ ^ 3 * q₅ ^ 3 * t₅) * (1 - y₅ * z₃ ^ 2 * q₅ * t₅) *
      (1 - x₅ * z₁ * z₃ ^ 2 * q₅ * t₅ ^ 4) * (1 - x₅ * z₂ ^ 2 * q₅ ^ 2 * t₅ ^ 2) *
      (1 - x₅ * z₂ ^ 2 * z₃ * q₅ * t₅ ^ 3) * hookGenPart33 =
      x₅ * z₂ ^ 2 * z₃ * q₅ * t₅ ^ 3 := by
  obtain ⟨hX, hsub⟩ := even_cone_tiled hookCone34_3 _ even_gens_hookCone34_3
    even_parLatticePoints_hookCone34_3
  have h := tiled_finset_full_gf hookCone34_3 ![v10, v11, v9, v1, v8]
    {p ∈ hookCone34_3.latticePoints | Even (p 3)} _
    (fun q ↦ q 4 - 2 * q 0 + 4 * q 2 + 4 * ((q 3 + 1) / 2) - q 1) ![1, 1, 4, 2, 3]
    (by simp [hookCone34_3_gens]) hX hsub
    (by rw [even_latticePoints_hookCone34_3]; exact fun _ hp ↦ (mem_hookPart33Set_iff.mp hp).1)
    (fun q hq ↦ by
      rw [even_latticePoints_hookCone34_3, mem_hookPart33Set_iff] at hq
      rw [bounceHookFour_part3_case3 hq.1 hq.2.1 hq.2.2.1 hq.2.2.2.1 hq.2.2.2.2, ceil2])
    (fun p n ↦ by simp [Fin.sum_univ_five, v10, v11, v9, v1, v8]; omega)
  rw [even_latticePoints_hookCone34_3, Fin.prod_univ_five, Finset.sum_singleton] at h
  dsimp only [v10, v11, v9, v1, v8, areaHookFour, term5] at h; norm_num at h; exact h

/-- Rational generating function $G_{4.1}$ (Part 4, Case 1). -/
theorem hookGenPart41_mul_denom :
    (1 - y₅ * q₅ ^ 3) * (1 - x₅ * z₂ ^ 2 * q₅ ^ 2 * t₅ ^ 2) * (1 - x₅ * z₁ * q₅ ^ 3 * t₅ ^ 3) *
      (1 - x₅ * z₃ ^ 3 * q₅ ^ 3 * t₅) * (1 - x₅ * q₅ ^ 6) * hookGenPart41 =
      x₅ * z₂ * z₃ * q₅ ^ 3 * t₅ ^ 2 + x₅ ^ 2 * z₂ * z₃ ^ 2 * q₅ ^ 8 * t₅ ^ 3 +
      x₅ ^ 2 * z₂ * z₃ ^ 3 * q₅ ^ 7 * t₅ ^ 3 := by
  obtain ⟨hX, hsub⟩ := odd_cone_tiled hookCone34_1 _ even_gens_hookCone34_1
    odd_parLatticePoints_hookCone34_1
  have h := tiled_finset_full_gf hookCone34_1 ![v4, v1, v2, v10, v3]
    {p ∈ hookCone34_1.latticePoints | Odd (p 3)} _
    (fun q ↦ 3 * q 2 + 2 * ((q 3 + 1) / 2) + (q 4 + 1) / 3) ![0, 2, 3, 1, 0]
    (by simp [hookCone34_1_gens]) hX hsub
    (by rw [odd_latticePoints_hookCone34_1]; exact fun _ hp ↦ (mem_hookPart41Set_iff.mp hp).1)
    (fun q hq ↦ by
      rw [odd_latticePoints_hookCone34_1, mem_hookPart41Set_iff] at hq
      rw [bounceHookFour_part4_case1 hq.2.1 hq.2.2.1 hq.2.2.2.1 hq.2.2.2.2.1 hq.2.2.2.2.2,
        ceil2, ceil3]; omega)
    (fun p n ↦ by simp [Fin.sum_univ_five, v4, v1, v2, v10, v3]; omega)
  rw [odd_latticePoints_hookCone34_1, Fin.prod_univ_five,
    sum_finset3 _ ![1, 0, 0, 1, 1] ![2, 0, 0, 1, 2] ![2, 0, 0, 1, 3]] at h
  dsimp only [v4, v1, v2, v10, v3, areaHookFour, term5] at h; norm_num at h; exact h

private def bounce42 (q : Fin 5 → ℤ) : ℤ :=
  2 * q 2 + (q 3 + 1) / 2 + q 0 + (q 4 - 3 * (q 0 - q 2 - (q 3 + 1) / 2)) / 2

/-- Rational generating function $G_{4.2}$ (Part 4, Case 2). -/
theorem hookGenPart42_mul_denom :
    (1 - x₅ * z₃ ^ 3 * q₅ ^ 3 * t₅) * (1 - x₅ * z₂ ^ 2 * q₅ ^ 2 * t₅ ^ 2) *
      (1 - y₅ * z₃ ^ 2 * q₅ * t₅) * (1 - x₅ * z₁ * q₅ ^ 3 * t₅ ^ 3) * (1 - y₅ * q₅ ^ 3) *
      (1 - x₅ * z₁ * z₃ ^ 2 * q₅ * t₅ ^ 4) * hookGenPart42 =
      (1 - x₅ * z₁ * z₃ ^ 2 * q₅ * t₅ ^ 4) *
        (x₅ * y₅ * z₂ * z₃ ^ 2 * q₅ ^ 5 * t₅ ^ 3 + x₅ * y₅ * z₂ * z₃ ^ 3 * q₅ ^ 4 * t₅ ^ 3) +
      (1 - y₅ * q₅ ^ 3) *
        (x₅ ^ 2 * z₁ * z₂ * z₃ ^ 2 * q₅ ^ 5 * t₅ ^ 6 +
          x₅ ^ 2 * z₁ * z₂ * z₃ ^ 3 * q₅ ^ 4 * t₅ ^ 6) := by
  have hv42 : hookPart42Set ⊆ hookFourValidSet := fun _ h ↦ (mem_hookPart42Set_iff.mp h).1
  have hb42 (q : Fin 5 → ℤ) (hq : q ∈ hookPart42Set) :
      bounceHookFour (q 0) (q 1) (q 2) (q 3) (q 4) = bounce42 q := by
    obtain ⟨_, h2, h3, h4, h5, h6⟩ := mem_hookPart42Set_iff.mp hq
    rw [bounceHookFour_part4_case2 h2 h3 h4 h5 h6, ceil2, ceil2]; dsimp only [bounce42]; omega
  have hA := pair_tiled_gf hookCone34_2A ![v4, v11, v10, v1, v2] _ ![1, 1, 0, 1, 2]
    ![1, 1, 0, 1, 3] bounce42 ![0, 1, 1, 2, 3] (by simp [hookCone34_2A_gens])
    (odd_cone_tiled _ _ even_gens_hookCone34_2A odd_parLatticePoints_hookCone34_2A)
    (fun _ hp ↦ hv42 (odd_union_hookCone34_2 ▸ Set.mem_union_left _ hp))
    (fun q hq ↦ hb42 q (odd_union_hookCone34_2 ▸ Set.mem_union_left _ hq))
    (fun p n ↦ by simp [bounce42, Fin.sum_univ_five, v4, v11, v10, v1, v2]; omega)
  have hB := pair_tiled_gf hookCone34_2B ![v11, v10, v1, v2, v9] _ ![2, 0, 1, 1, 2]
    ![2, 0, 1, 1, 3] bounce42 ![1, 1, 2, 3, 4] (by simp [hookCone34_2B_gens])
    (odd_cone_tiled _ _ even_gens_hookCone34_2B odd_parLatticePoints_hookCone34_2B)
    (fun _ hp ↦ hv42 (odd_union_hookCone34_2 ▸ Set.mem_union_right _ hp))
    (fun q hq ↦ hb42 q (odd_union_hookCone34_2 ▸ Set.mem_union_right _ hq))
    (fun p n ↦ by simp [bounce42, Fin.sum_univ_five, v11, v10, v1, v2, v9]; omega)
  rw [Fin.prod_univ_five] at hA hB
  dsimp only [v4, v11, v10, v1, v2, v9, areaHookFour, bounce42, term5] at hA hB; norm_num at hA hB
  rw [hookGenPart42, series_union2 odd_union_hookCone34_2
    (disjoint_hookCone34_2A_2B.mono (fun _ h ↦ h.1) (fun _ h ↦ h.1)) hv42]
  exact (by
    intro A _ d4 d11 d10 d1 d2 d9 gA gB nA nB eA eB; linear_combination d9 * eA + d4 * eB :
    ∀ (A : Type) [CommRing A] (d4 d11 d10 d1 d2 d9 gA gB nA nB : A),
      d4 * d11 * d10 * d1 * d2 * gA = nA → d11 * d10 * d1 * d2 * d9 * gB = nB →
      d10 * d1 * d11 * d2 * d4 * d9 * (gA + gB) = d9 * nA + d4 * nB) _ _ _ _ _ _ _ _ _ _ _ hA hB

/-- Rational generating function $G_{4.3}$ (Part 4, Case 3). -/
theorem hookGenPart43_mul_denom :
    (1 - x₅ * z₃ ^ 3 * q₅ ^ 3 * t₅) * (1 - y₅ * z₃ ^ 2 * q₅ * t₅) *
      (1 - x₅ * z₁ * z₃ ^ 2 * q₅ * t₅ ^ 4) * (1 - x₅ * z₂ ^ 2 * q₅ ^ 2 * t₅ ^ 2) *
      (1 - x₅ * z₂ ^ 2 * z₃ * q₅ * t₅ ^ 3) * hookGenPart43 =
      x₅ * z₂ * z₃ ^ 2 * q₅ ^ 2 * t₅ ^ 3 := by
  obtain ⟨hX, hsub⟩ := odd_cone_tiled hookCone34_3 _ even_gens_hookCone34_3
    odd_parLatticePoints_hookCone34_3
  have h := tiled_finset_full_gf hookCone34_3 ![v10, v11, v9, v1, v8]
    {p ∈ hookCone34_3.latticePoints | Odd (p 3)} _
    (fun q ↦ q 4 - 1 - 2 * q 0 + 4 * q 2 + 4 * ((q 3 + 1) / 2) - q 1) ![1, 1, 4, 2, 3]
    (by simp [hookCone34_3_gens]) hX hsub
    (by rw [odd_latticePoints_hookCone34_3]; exact fun _ hp ↦ (mem_hookPart43Set_iff.mp hp).1)
    (fun q hq ↦ by
      rw [odd_latticePoints_hookCone34_3, mem_hookPart43Set_iff] at hq
      rw [bounceHookFour_part4_case3 hq.1 hq.2.1 hq.2.2.1 hq.2.2.2.1 hq.2.2.2.2, ceil2])
    (fun p n ↦ by simp [Fin.sum_univ_five, v10, v11, v9, v1, v8]; omega)
  rw [odd_latticePoints_hookCone34_3, Fin.prod_univ_five, Finset.sum_singleton] at h
  dsimp only [v10, v11, v9, v1, v8, areaHookFour, term5] at h; norm_num at h; exact h

private def bounce51 (q : Fin 5 → ℤ) : ℤ := 5 * q 2 + 2 * q 3 - 2 * q 0 + (q 4 + 1) / 2

/-- Rational generating function $G_{5.1}$ (Part 5, Case 1). -/
theorem hookGenPart51_mul_denom :
    (1 - y₅ * q₅ ^ 3) * (1 - y₅ * z₃ ^ 2 * q₅ * t₅) * (1 - y₅ * z₂ * q₅ * t₅ ^ 2) *
      (1 - x₅ * z₂ ^ 2 * q₅ ^ 2 * t₅ ^ 2) * (1 - x₅ * z₁ * q₅ ^ 3 * t₅ ^ 3) *
      (1 - x₅ * z₁ * z₃ ^ 2 * q₅ * t₅ ^ 4) * (1 - x₅ * z₁ * z₂ * q₅ * t₅ ^ 5) * hookGenPart51 =
      (1 - x₅ * z₁ * z₃ ^ 2 * q₅ * t₅ ^ 4) * (1 - x₅ * z₁ * z₂ * q₅ * t₅ ^ 5) *
        (y₅ * z₂ * q₅ * t₅ ^ 2 + y₅ ^ 2 * z₂ * z₃ * q₅ ^ 3 * t₅ ^ 3) +
      (1 - y₅ * q₅ ^ 3) * (1 - x₅ * z₁ * z₂ * q₅ * t₅ ^ 5) *
        (x₅ * y₅ * z₁ * z₂ * z₃ * q₅ ^ 3 * t₅ ^ 6 +
          x₅ * y₅ * z₁ * z₂ * z₃ ^ 2 * q₅ ^ 2 * t₅ ^ 6) +
      (1 - y₅ * q₅ ^ 3) * (1 - y₅ * z₃ ^ 2 * q₅ * t₅) *
        (x₅ * z₁ * z₂ * q₅ * t₅ ^ 5 + x₅ ^ 2 * z₁ ^ 2 * z₂ * z₃ * q₅ ^ 3 * t₅ ^ 9) := by
  have hv51 : hookPart51Set ⊆ hookFourValidSet := fun _ h ↦ (mem_hookPart51Set_iff.mp h).1
  have hb51 (q : Fin 5 → ℤ) (hq : q ∈ hookPart51Set) :
      bounceHookFour (q 0) (q 1) (q 2) (q 3) (q 4) = bounce51 q := by
    obtain ⟨h1, h2, h3⟩ := mem_hookPart51Set_iff.mp hq
    rw [bounceHookFour_part5_case1 h1 h2 h3, ceil2]; rfl
  have hA := pair_tiled_gf hookCone51A ![v4, v11, v5, v1, v2] _ ![0, 1, 0, 1, 0] ![0, 2, 0, 1, 1]
    bounce51 ![0, 1, 2, 2, 3] (by simp [hookCone51A_gens])
    (full_cone_tiled _ _ parLatticePoints_hookCone51A)
    (fun _ hp ↦ hv51 (union_hookCone51 ▸ Set.mem_union_left _ (Set.mem_union_left _ hp)))
    (fun q hq ↦ hb51 q (union_hookCone51 ▸ Set.mem_union_left _ (Set.mem_union_left _ hq)))
    (fun p n ↦ by simp [bounce51, Fin.sum_univ_five, v4, v11, v5, v1, v2]; omega)
  have hB := pair_tiled_gf hookCone51B ![v11, v5, v1, v2, v9] _ ![1, 1, 1, 1, 1] ![1, 1, 1, 1, 2]
    bounce51 ![1, 2, 2, 3, 4] (by simp [hookCone51B_gens])
    (full_cone_tiled _ _ parLatticePoints_hookCone51B)
    (fun _ hp ↦ hv51 (union_hookCone51 ▸ Set.mem_union_left _ (Set.mem_union_right _ hp)))
    (fun q hq ↦ hb51 q (union_hookCone51 ▸ Set.mem_union_left _ (Set.mem_union_right _ hq)))
    (fun p n ↦ by simp [bounce51, Fin.sum_univ_five, v11, v5, v1, v2, v9]; omega)
  have hC := pair_tiled_gf hookCone51C ![v5, v1, v2, v9, v6] _ ![1, 0, 1, 1, 0] ![2, 0, 2, 1, 1]
    bounce51 ![2, 2, 3, 4, 5] (by simp [hookCone51C_gens])
    (full_cone_tiled _ _ parLatticePoints_hookCone51C)
    (fun _ hp ↦ hv51 (union_hookCone51 ▸ Set.mem_union_right _ hp))
    (fun q hq ↦ hb51 q (union_hookCone51 ▸ Set.mem_union_right _ hq))
    (fun p n ↦ by simp [bounce51, Fin.sum_univ_five, v5, v1, v2, v9, v6]; omega)
  rw [Fin.prod_univ_five] at hA hB hC
  dsimp only [v4, v11, v5, v1, v2, v9, v6, areaHookFour, bounce51, term5] at hA hB hC
  norm_num at hA hB hC
  let S3 : Fin 3 → Set (Fin 5 → ℤ) :=
    ![hookCone51A.latticePoints, hookCone51B.latticePoints, hookCone51C.latticePoints]
  have hu3 : (⋃ i ∈ (Finset.univ : Finset (Fin 3)), S3 i) = hookPart51Set := by
    rw [← union_hookCone51]; ext p
    simp only [Set.mem_iUnion, Finset.mem_univ, exists_const, Set.mem_union]
    exact ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> tauto,
      fun h ↦ by rcases h with (h | h) | h; exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩]⟩
  have hu : hookGenPart51 =
      weightedIntPointSeries hookCone51A.latticePoints hookDeg hookFullWeight +
      weightedIntPointSeries hookCone51B.latticePoints hookDeg hookFullWeight +
      weightedIntPointSeries hookCone51C.latticePoints hookDeg hookFullWeight := by
    have h := weightedIntPointSeries_biUnion_finset_disjoint Finset.univ S3 hookFullWeight
      (by simpa using pairwiseDisjoint_hookCone51) fun i _ ↦
        hasFiniteDegFibers_hookFourValidSet.subset fun p hp ↦
          hv51 (hu3 ▸ Set.mem_iUnion₂.mpr ⟨i, Finset.mem_univ i, hp⟩)
    rw [hu3] at h; rw [hookGenPart51, h, Fin.sum_univ_three]; rfl
  rw [hu]
  exact (by
    intro A _ d4 d11 d5 d1 d2 d9 d6 gA gB gC nA nB nC eA eB eC
    linear_combination d9 * d6 * eA + d4 * d6 * eB + d4 * d11 * eC :
    ∀ (A : Type) [CommRing A] (d4 d11 d5 d1 d2 d9 d6 gA gB gC nA nB nC : A),
      d4 * d11 * d5 * d1 * d2 * gA = nA → d11 * d5 * d1 * d2 * d9 * gB = nB →
      d5 * d1 * d2 * d9 * d6 * gC = nC →
      d4 * d11 * d5 * d1 * d2 * d9 * d6 * (gA + gB + gC) =
        d9 * d6 * nA + d4 * d6 * nB + d4 * d11 * nC) _ _ _ _ _ _ _ _ _ _ _ _ _ _ hA hB hC

private def bounce52 (q : Fin 5 → ℤ) : ℤ := 6 * q 2 + 3 * q 3 - 4 * q 0 + q 4 - q 1

private lemma cone52_gf (C : HalfOpenSimplicialCone 5 5) (gens : Fin 5 → Fin 5 → ℤ)
    (q₀ : Fin 5 → ℤ) (hgens : C.gens = gens)
    (hpar : C.parLatticePoints = ({q₀} : Finset (Fin 5 → ℤ)))
    (hsub52 : C.latticePoints ⊆ hookPart52Set)
    (hs : ∀ p ∈ ({q₀} : Finset (Fin 5 → ℤ)), ∀ i, 0 ≤ p i := by decide)
    (hg : ∀ j i, 0 ≤ gens j i := by decide) (hpos : ∀ j, 0 < gens j 0 + gens j 1 := by decide)
    (hap : ∀ p ∈ ({q₀} : Finset (Fin 5 → ℤ)), 0 ≤ areaHookFour p := by decide)
    (hag : ∀ j, 0 ≤ areaHookFour (gens j) := by decide)
    (hbg : ∀ j, 0 ≤ bounce52 (gens j) := by decide) :
    (∏ j : Fin 5,
        (1 - term5 (gens j) (areaHookFour (gens j)).toNat (bounce52 (gens j)).toNat)) *
      weightedIntPointSeries C.latticePoints hookDeg hookFullWeight =
    term5 q₀ (areaHookFour q₀).toNat (bounce52 q₀).toNat := by
  obtain ⟨hX, hsub⟩ := full_cone_tiled C {q₀} hpar
  have h := tiled_finset_full_gf C gens C.latticePoints {q₀} bounce52
    (fun j ↦ (bounce52 (gens j)).toNat) hgens hX hsub
    (fun _ hp ↦ (mem_hookPart52Set_iff.mp (hsub52 hp)).1)
    (fun q hq ↦ by
      obtain ⟨h1, h2, h3⟩ := mem_hookPart52Set_iff.mp (hsub52 hq)
      exact bounceHookFour_part5_case2 h1 h2 h3)
    (fun p n ↦ by
      have hcast : ∀ j, ((bounce52 (gens j)).toNat : ℤ) = bounce52 (gens j) :=
        fun j ↦ Int.toNat_of_nonneg (hbg j)
      simp_rw [hcast]
      simp only [bounce52, Fin.sum_univ_five, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring)
    hs hg hpos hap hag
  rwa [Finset.sum_singleton] at h

/-- Rational generating function $G_{5.2}$ (Part 5, Case 2). -/
theorem hookGenPart52_mul_denom :
    (1 - y₅ * z₃ ^ 2 * q₅ * t₅) * (1 - y₅ * z₂ * q₅ * t₅ ^ 2) * (1 - y₅ * z₂ * z₃ * t₅ ^ 3) *
      (1 - x₅ * z₂ ^ 2 * q₅ ^ 2 * t₅ ^ 2) * (1 - x₅ * z₂ ^ 2 * z₃ * q₅ * t₅ ^ 3) *
      (1 - x₅ * z₁ * z₃ ^ 2 * q₅ * t₅ ^ 4) * (1 - x₅ * z₁ * z₂ * q₅ * t₅ ^ 5) *
      (1 - x₅ * z₁ * z₂ * z₃ * t₅ ^ 6) * hookGenPart52 =
      (1 - x₅ * z₂ ^ 2 * z₃ * q₅ * t₅ ^ 3) * (1 - x₅ * z₁ * z₂ * q₅ * t₅ ^ 5) *
        (1 - x₅ * z₁ * z₂ * z₃ * t₅ ^ 6) * (y₅ * z₂ * z₃ * t₅ ^ 3) +
      (1 - y₅ * z₂ * q₅ * t₅ ^ 2) * (1 - x₅ * z₁ * z₂ * q₅ * t₅ ^ 5) *
        (1 - x₅ * z₁ * z₂ * z₃ * t₅ ^ 6) * (x₅ * y₅ * z₂ ^ 3 * z₃ ^ 2 * q₅ * t₅ ^ 6) +
      (1 - y₅ * z₃ ^ 2 * q₅ * t₅) * (1 - x₅ * z₂ ^ 2 * z₃ * q₅ * t₅ ^ 3) *
        (1 - x₅ * z₁ * z₂ * z₃ * t₅ ^ 6) * (x₅ * y₅ * z₁ * z₂ ^ 2 * z₃ * q₅ * t₅ ^ 8) +
      (1 - y₅ * z₃ ^ 2 * q₅ * t₅) * (1 - y₅ * z₂ * q₅ * t₅ ^ 2) *
        (1 - x₅ * z₁ * z₂ * z₃ * t₅ ^ 6) * (x₅ ^ 2 * z₁ * z₂ ^ 3 * z₃ * q₅ ^ 2 * t₅ ^ 8) +
      (1 - y₅ * z₃ ^ 2 * q₅ * t₅) * (1 - y₅ * z₂ * q₅ * t₅ ^ 2) *
        (1 - x₅ * z₂ ^ 2 * q₅ ^ 2 * t₅ ^ 2) * (x₅ * z₁ * z₂ * z₃ * t₅ ^ 6) := by
  have hA := cone52_gf hookCone52A ![v11, v5, v12, v1, v9] ![0, 1, 0, 1, 1]
    (by simp [hookCone52A_gens]) parLatticePoints_hookCone52A fun _ hp ↦ union_hookCone52 ▸
      Set.mem_union_left _ (Set.mem_union_left _
        (Set.mem_union_left _ (Set.mem_union_left _ hp)))
  have hB := cone52_gf hookCone52B ![v11, v12, v1, v8, v9] ![1, 1, 0, 3, 2]
    (by simp [hookCone52B_gens]) parLatticePoints_hookCone52B fun _ hp ↦ union_hookCone52 ▸
      Set.mem_union_left _ (Set.mem_union_left _
        (Set.mem_union_left _ (Set.mem_union_right _ hp)))
  have hC := cone52_gf hookCone52C ![v5, v12, v1, v9, v6] ![1, 1, 1, 2, 1]
    (by simp [hookCone52C_gens]) parLatticePoints_hookCone52C fun _ hp ↦
      union_hookCone52 ▸ Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_right _ hp))
  have hD := cone52_gf hookCone52D ![v12, v1, v8, v9, v6] ![2, 0, 1, 3, 1]
    (by simp [hookCone52D_gens]) parLatticePoints_hookCone52D fun _ hp ↦
      union_hookCone52 ▸ Set.mem_union_left _ (Set.mem_union_right _ hp)
  have hE := cone52_gf hookCone52E ![v12, v8, v9, v6, v7] ![1, 0, 1, 1, 1]
    (by simp [hookCone52E_gens]) parLatticePoints_hookCone52E
    fun _ hp ↦ union_hookCone52 ▸ Set.mem_union_right _ hp
  rw [Fin.prod_univ_five] at hA hB hC hD hE
  dsimp only [v11, v5, v12, v1, v8, v9, v6, v7, areaHookFour, bounce52, term5]
    at hA hB hC hD hE
  norm_num at hA hB hC hD hE
  let S5 : Fin 5 → Set (Fin 5 → ℤ) :=
    ![hookCone52A.latticePoints, hookCone52B.latticePoints, hookCone52C.latticePoints,
      hookCone52D.latticePoints, hookCone52E.latticePoints]
  have hu5 : (⋃ i ∈ (Finset.univ : Finset (Fin 5)), S5 i) = hookPart52Set := by
    rw [← union_hookCone52]; ext p
    simp only [Set.mem_iUnion, Finset.mem_univ, exists_const, Set.mem_union]
    exact ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> tauto,
      fun h ↦ by rcases h with (((h | h) | h) | h) | h; exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩, ⟨3, h⟩,
        ⟨4, h⟩]⟩
  have hu : hookGenPart52 =
      weightedIntPointSeries hookCone52A.latticePoints hookDeg hookFullWeight +
      weightedIntPointSeries hookCone52B.latticePoints hookDeg hookFullWeight +
      weightedIntPointSeries hookCone52C.latticePoints hookDeg hookFullWeight +
      weightedIntPointSeries hookCone52D.latticePoints hookDeg hookFullWeight +
      weightedIntPointSeries hookCone52E.latticePoints hookDeg hookFullWeight := by
    have h := weightedIntPointSeries_biUnion_finset_disjoint Finset.univ S5 hookFullWeight
      (by simpa using pairwiseDisjoint_hookCone52) fun i _ ↦
        hasFiniteDegFibers_hookFourValidSet.subset fun p hp ↦
          (mem_hookPart52Set_iff.mp (hu5 ▸ Set.mem_iUnion₂.mpr ⟨i, Finset.mem_univ i, hp⟩)).1
    rw [hu5] at h; rw [hookGenPart52, h, Fin.sum_univ_five]; rfl
  rw [hu]
  exact (by
    intro A _ d11 d5 d12 d1 d8 d9 d6 d7 gA gB gC gD gE nA nB nC nD nE eA eB eC eD eE
    linear_combination d8 * d6 * d7 * eA + d5 * d6 * d7 * eB + d11 * d8 * d7 * eC +
      d11 * d5 * d7 * eD + d11 * d5 * d1 * eE :
    ∀ (A : Type) [CommRing A] (d11 d5 d12 d1 d8 d9 d6 d7 gA gB gC gD gE nA nB nC nD nE : A),
      d11 * d5 * d12 * d1 * d9 * gA = nA → d11 * d12 * d1 * d8 * d9 * gB = nB →
      d5 * d12 * d1 * d9 * d6 * gC = nC → d12 * d1 * d8 * d9 * d6 * gD = nD →
      d12 * d8 * d9 * d6 * d7 * gE = nE →
      d11 * d5 * d12 * d1 * d8 * d9 * d6 * d7 * (gA + gB + gC + gD + gE) =
        d8 * d6 * d7 * nA + d5 * d6 * d7 * nB + d11 * d8 * d7 * nC +
        d11 * d5 * d7 * nD + d11 * d5 * d1 * nE)
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hA hB hC hD hE

end SubcaseGeneratingFunctions

/-! ### 3. Repaired Theorem 5.2, overall-sign erratum witnesses, and $q,t$-symmetry -/

section Theorem52AndSymmetry

local notation "PS2" => MvPowerSeries (Fin 2) (MvPolynomial (Fin 2) ℤ)
local notation "xS" => (MvPowerSeries.X (0 : Fin 2) : PS2)
local notation "yS" => (MvPowerSeries.X (1 : Fin 2) : PS2)
local notation "qS" => (MvPowerSeries.C (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) : PS2)
local notation "tS" => (MvPowerSeries.C (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ) : PS2)

/-- $Y^2$-homogeneous block (`x^3 y^2`, `x^2 y^2`, `x y^2`) of $M(X, Y, Q, T)$ in Theorem 5.2. -/
def hookPolyMY2 {A : Type*} [CommRing A] (X Y Q T : A) : A :=
  ((Q ^ 13 * T ^ 7 + Q ^ 7 * T ^ 13 + Q ^ 12 * T ^ 8 + Q ^ 8 * T ^ 12 +
      Q ^ 9 * T ^ 12 + Q ^ 12 * T ^ 9) +
    (Q ^ 11 * T ^ 11 + Q ^ 10 * T ^ 11 + Q ^ 11 * T ^ 10 +
      Q ^ 9 * T ^ 11 + Q ^ 11 * T ^ 9 + Q ^ 10 * T ^ 10)) * X ^ 3 * Y ^ 2 -
  ((Q ^ 11 * T ^ 5 + Q ^ 5 * T ^ 11 + Q ^ 10 * T ^ 6 + Q ^ 6 * T ^ 10 +
      Q ^ 8 * T ^ 9 + Q ^ 9 * T ^ 8) +
    (Q ^ 7 * T ^ 9 + Q ^ 9 * T ^ 7 + Q ^ 8 * T ^ 8 -
      Q ^ 7 * T ^ 8 - Q ^ 8 * T ^ 7 + Q ^ 7 * T ^ 7)) * X ^ 2 * Y ^ 2 -
  (Q ^ 7 * T ^ 4 + Q ^ 4 * T ^ 7 + Q ^ 6 * T ^ 5 + Q ^ 5 * T ^ 6) * X * Y ^ 2

/-- Upper $Y^1$-block (`-x^3 y - x^2 y`) of $M(X, Y, Q, T)$ in Theorem 5.2. -/
def hookPolyMY1Hi {A : Type*} [CommRing A] (X Y Q T : A) : A :=
  -((Q ^ 12 * T ^ 6 + Q ^ 6 * T ^ 12 + Q ^ 8 * T ^ 11 + Q ^ 11 * T ^ 8 +
      Q ^ 10 * T ^ 8 + Q ^ 8 * T ^ 10) +
    (Q ^ 7 * T ^ 11 + Q ^ 11 * T ^ 7 + Q ^ 7 * T ^ 10 +
      Q ^ 10 * T ^ 7 + 2 * Q ^ 9 * T ^ 9 + Q ^ 8 * T ^ 9 + Q ^ 9 * T ^ 8)) * X ^ 3 * Y -
  ((Q ^ 10 * T ^ 3 + Q ^ 3 * T ^ 10 + Q ^ 5 * T ^ 7 + Q ^ 7 * T ^ 5 -
      Q ^ 5 * T ^ 9 - Q ^ 9 * T ^ 5) +
    (Q ^ 4 * T ^ 9 + Q ^ 9 * T ^ 4 + Q ^ 4 * T ^ 8 + Q ^ 8 * T ^ 4 +
      Q ^ 5 * T ^ 6 + Q ^ 6 * T ^ 5 - Q ^ 8 * T ^ 6 - Q ^ 6 * T ^ 8)) * X ^ 2 * Y

/-- Lower $Y^1$-block (`+x y - y`) of $M(X, Y, Q, T)$ in Theorem 5.2. -/
def hookPolyMY1Lo {A : Type*} [CommRing A] (X Y Q T : A) : A :=
  ((Q * T ^ 8 + Q ^ 8 * T + Q * T ^ 7 + Q ^ 7 * T + Q ^ 6 * T ^ 3 + Q ^ 3 * T ^ 6) +
    (Q ^ 4 * T ^ 5 + Q ^ 5 * T ^ 4 + Q ^ 2 * T ^ 5 + Q ^ 5 * T ^ 2 + 2 * Q ^ 4 * T ^ 4) +
    (Q ^ 5 * T ^ 3 + Q ^ 3 * T ^ 5 + 2 * Q ^ 3 * T ^ 4 + 2 * Q ^ 4 * T ^ 3 +
      Q ^ 7 * T ^ 2 + Q ^ 2 * T ^ 7 + Q ^ 6 * T ^ 2 + Q ^ 2 * T ^ 6)) * X * Y -
  (Q ^ 2 * T + Q * T ^ 2) * Y

/-- $Y^0$-block (`x^3`, `x^2`, `-x`, `-1`) of $M(X, Y, Q, T)$ in Theorem 5.2. -/
def hookPolyMY0 {A : Type*} [CommRing A] (X Q T : A) : A :=
  (Q ^ 9 * T ^ 6 + Q ^ 6 * T ^ 9 + Q ^ 8 * T ^ 7 + Q ^ 7 * T ^ 8 + Q ^ 8 * T ^ 8) * X ^ 3 +
  ((Q ^ 7 * T ^ 3 + Q ^ 3 * T ^ 7 - Q ^ 5 * T ^ 6 - Q ^ 6 * T ^ 5) +
    (Q ^ 4 * T ^ 6 + Q ^ 6 * T ^ 4 + Q ^ 5 * T ^ 5 + Q ^ 4 * T ^ 5 + Q ^ 5 * T ^ 4)) * X ^ 2 -
  ((Q * T ^ 5 + Q ^ 5 * T + Q ^ 2 * T ^ 4 + Q ^ 4 * T ^ 2) +
    (Q * T ^ 4 + Q ^ 4 * T + Q ^ 3 * T ^ 3 + Q ^ 2 * T ^ 3 + Q ^ 3 * T ^ 2)) * X - 1

/-- Generic four-variable polynomial $M(X, Y, Q, T)$ of Theorem 5.2 over any commutative ring. -/
def hookPolyM {A : Type*} [CommRing A] (X Y Q T : A) : A :=
  (hookPolyMY2 X Y Q T + hookPolyMY1Hi X Y Q T) + (hookPolyMY1Lo X Y Q T + hookPolyMY0 X Q T)

private lemma map_hookPolyM (B C : Type) [CommRing B] [CommRing C] (φ : B →+* C) (X Y Q T : B) :
    φ (hookPolyM X Y Q T) = hookPolyM (φ X) (φ Y) (φ Q) (φ T) := by
  dsimp only [hookPolyM, hookPolyMY2, hookPolyMY1Hi, hookPolyMY1Lo, hookPolyMY0]
  simp only [map_add, map_sub, map_neg, map_mul, map_pow, map_one, map_ofNat]

private lemma hookPolyM_symm (A : Type) [CommRing A] (X Y Q T : A) :
    hookPolyM X Y T Q = hookPolyM X Y Q T := by
  dsimp only [hookPolyM, hookPolyMY2, hookPolyMY1Hi, hookPolyMY1Lo, hookPolyMY0]; ring

private lemma hookPolyM_qt_one (A : Type) [CommRing A] (X Y : A) :
    hookPolyM X Y 1 1 =
      ((12 : ℤ) • (X ^ 3 * Y ^ 2) - (8 : ℤ) • (X ^ 2 * Y ^ 2) - (4 : ℤ) • (X ^ 1 * Y ^ 2) -
        (14 : ℤ) • (X ^ 3 * Y ^ 1) - (6 : ℤ) • (X ^ 2 * Y ^ 1)) +
      ((22 : ℤ) • (X ^ 1 * Y ^ 1) - (2 : ℤ) • (X ^ 0 * Y ^ 1) + (5 : ℤ) • (X ^ 3 * Y ^ 0) +
        (5 : ℤ) • (X ^ 2 * Y ^ 0) - (9 : ℤ) • (X ^ 1 * Y ^ 0) - (1 : ℤ) • (X ^ 0 * Y ^ 0)) := by
  simp only [zsmul_eq_mul]
  dsimp only [hookPolyM, hookPolyMY2, hookPolyMY1Hi, hookPolyMY1Lo, hookPolyMY0]; ring

/-- Denominator $(1 - x q^6)(1 - x t^6)(1 - x q^3 t)(1 - x q t^3)(1 - x q^2 t^2)(1 - y q^3)
(1 - y t^3)(1 - y q t)$ of Theorem 5.2. -/
noncomputable def hookDenom : PS2 :=
  (1 - xS * qS ^ 6) * (1 - xS * tS ^ 6) * (1 - xS * qS ^ 3 * tS) * (1 - xS * qS * tS ^ 3) *
    (1 - xS * qS ^ 2 * tS ^ 2) * (1 - yS * qS ^ 3) * (1 - yS * tS ^ 3) * (1 - yS * qS * tS)

/-- The polynomial $M(x, y, q, t)$ verbatim as displayed in Theorem 5.2. -/
noncomputable def hookDisplayedM : PS2 := hookPolyM xS yS qS tS

theorem hookDisplayedM_def : hookDisplayedM = hookPolyM xS yS qS tS := by rfl

/-- Repaired numerator $-M(x, y, q, t)$ of Theorem 5.2, with constant term $+1$. -/
noncomputable def hookNumerator : PS2 := -hookDisplayedM

theorem hookNumerator_def : hookNumerator = -hookDisplayedM := by rfl

private def clearedLHS_123 (A : Type) [CommRing A] (X Y Q T : A) : A :=
  let f1 := 1 - X * Q ^ 2 * T ^ 2; let f2 := 1 - X * Q ^ 3 * T ^ 3
  let f3 := 1 - X * Q ^ 6; let f4 := 1 - Y * Q ^ 3; let f5 := 1 - Y * Q * T ^ 2
  let f6 := 1 - X * Q * T ^ 5; let f7 := 1 - X * T ^ 6; let f8 := 1 - X * Q * T ^ 3
  let f9 := 1 - X * Q * T ^ 4; let f10 := 1 - X * Q ^ 3 * T
  let f11 := 1 - Y * Q * T; let f12 := 1 - Y * T ^ 3
  ((f1 * f5 * f6 * f7 * f8 * f9 * f10 * f11 * f12 * 1 +
      f1 * f5 * f6 * f7 * f8 * f9 * f11 * f12 * (X * Q ^ 3 * T * (Q ^ 2 + Q + 1))) +
    (f1 * f3 * f5 * f6 * f7 * f8 * f12 *
        (f9 * (Y * Q ^ 2 * T + Y * Q * T) + f4 * (X * Q ^ 2 * T ^ 4 + X * Q * T ^ 4)) +
      f5 * f6 * f7 * f8 * f9 * f10 * f11 * f12 * (X * Q ^ 4 * T ^ 2 + X * Q ^ 2 * T ^ 2))) +
  (f5 * f6 * f7 * f8 * f9 * f11 * f12 *
      (X ^ 2 * Q ^ 7 * T ^ 3 + X ^ 2 * Q ^ 6 * T ^ 3 + X ^ 2 * Q ^ 5 * T ^ 3) +
    f3 * f5 * f6 * f7 * f8 * f12 *
      (f9 * (X * Y * Q ^ 4 * T ^ 3 + X * Y * Q ^ 3 * T ^ 3) +
        f4 * (X ^ 2 * Q ^ 4 * T ^ 6 + X ^ 2 * Q ^ 3 * T ^ 6)) +
    f2 * f3 * f4 * f5 * f6 * f7 * f12 * (X * Q * T ^ 3))

private def clearedLHS_45 (A : Type) [CommRing A] (X Y Q T : A) : A :=
  let f1 := 1 - X * Q ^ 2 * T ^ 2; let f2 := 1 - X * Q ^ 3 * T ^ 3
  let f3 := 1 - X * Q ^ 6; let f4 := 1 - Y * Q ^ 3; let f5 := 1 - Y * Q * T ^ 2
  let f6 := 1 - X * Q * T ^ 5; let f7 := 1 - X * T ^ 6; let f8 := 1 - X * Q * T ^ 3
  let f9 := 1 - X * Q * T ^ 4; let f10 := 1 - X * Q ^ 3 * T
  let f11 := 1 - Y * Q * T; let f12 := 1 - Y * T ^ 3
  (f5 * f6 * f7 * f8 * f9 * f11 * f12 *
      (X * Q ^ 3 * T ^ 2 + X ^ 2 * Q ^ 8 * T ^ 3 + X ^ 2 * Q ^ 7 * T ^ 3) +
    f3 * f5 * f6 * f7 * f8 * f12 *
      (f9 * (X * Y * Q ^ 5 * T ^ 3 + X * Y * Q ^ 4 * T ^ 3) +
        f4 * (X ^ 2 * Q ^ 5 * T ^ 6 + X ^ 2 * Q ^ 4 * T ^ 6)) +
    f2 * f3 * f4 * f5 * f6 * f7 * f12 * (X * Q ^ 2 * T ^ 3)) +
  (f3 * f7 * f8 * f10 * f12 *
      (f9 * f6 * (Y * Q * T ^ 2 + Y ^ 2 * Q ^ 3 * T ^ 3) +
        f4 * f6 * (X * Y * Q ^ 3 * T ^ 6 + X * Y * Q ^ 2 * T ^ 6) +
        f4 * f11 * (X * Q * T ^ 5 + X ^ 2 * Q ^ 3 * T ^ 9)) +
    f2 * f3 * f4 * f10 *
      (f8 * f6 * f7 * (Y * T ^ 3) + f5 * f6 * f7 * (X * Y * Q * T ^ 6) +
        f11 * f8 * f7 * (X * Y * Q * T ^ 8) + f11 * f5 * f7 * (X ^ 2 * Q ^ 2 * T ^ 8) +
        f11 * f5 * f1 * (X * T ^ 6)))

private lemma hook_cleared_poly_id (A : Type) [CommRing A] (X Y Q T : A) :
    clearedLHS_123 A X Y Q T + clearedLHS_45 A X Y Q T =
      (1 - X * Q ^ 3 * T ^ 3) * (1 - Y * Q * T ^ 2) * (1 - X * Q * T ^ 5) *
        (1 - X * Q * T ^ 4) * (-hookPolyM X Y Q T) := by
  dsimp only [clearedLHS_123, clearedLHS_45, hookPolyM, hookPolyMY2, hookPolyMY1Hi, hookPolyMY1Lo,
    hookPolyMY0]
  ring

private lemma combine_12_subcases (A : Type) [CommRing A]
    (f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 : A)
    (g11 g12 g13 g2 g31 g32 g33 g41 g42 g43 g51 g52 : A)
    (n11 n12 n13 n2 n31 n32 n33 n41 n42 n43 n51 n52 : A)
    (h11 : f2 * f4 * f3 * g11 = n11) (h12 : f10 * f3 * f2 * f4 * g12 = n12)
    (h13 : f10 * f4 * f2 * f9 * f11 * g13 = n13) (h2 : f2 * f4 * f1 * f3 * g2 = n2)
    (h31 : f4 * f1 * f2 * f10 * f3 * g31 = n31)
    (h32 : f4 * f11 * f10 * f1 * f2 * f9 * g32 = n32)
    (h33 : f10 * f11 * f9 * f1 * f8 * g33 = n33)
    (h41 : f4 * f1 * f2 * f10 * f3 * g41 = n41)
    (h42 : f10 * f1 * f11 * f2 * f4 * f9 * g42 = n42)
    (h43 : f10 * f11 * f9 * f1 * f8 * g43 = n43)
    (h51 : f4 * f11 * f5 * f1 * f2 * f9 * f6 * g51 = n51)
    (h52 : f11 * f5 * f12 * f1 * f8 * f9 * f6 * f7 * g52 = n52) :
    let t1 : A := ((f1 * f5 * f6 * f7 * f8 * f9 * f10 * f11 * f12 * n11 +
          f1 * f5 * f6 * f7 * f8 * f9 * f11 * f12 * n12) +
        (f1 * f3 * f5 * f6 * f7 * f8 * f12 * n13 +
          f5 * f6 * f7 * f8 * f9 * f10 * f11 * f12 * n2)) +
      (f5 * f6 * f7 * f8 * f9 * f11 * f12 * n31 + f3 * f5 * f6 * f7 * f8 * f12 * n32 +
        f2 * f3 * f4 * f5 * f6 * f7 * f12 * n33)
    let t2 : A := (f5 * f6 * f7 * f8 * f9 * f11 * f12 * n41 +
        f3 * f5 * f6 * f7 * f8 * f12 * n42 + f2 * f3 * f4 * f5 * f6 * f7 * f12 * n43) +
      (f3 * f7 * f8 * f10 * f12 * n51 + f2 * f3 * f4 * f10 * n52)
    (f2 * f5 * f6 * f9) * ((f3 * f7 * f10 * f8 * f1 * f4 * f12 * f11) *
      (g11 + g12 + g13 + g2 + g31 + g32 + g33 + g41 + g42 + g43 + g51 + g52)) = t1 + t2 := by
  dsimp only
  linear_combination
    f1 * f5 * f6 * f7 * f8 * f9 * f10 * f11 * f12 * h11 +
    f1 * f5 * f6 * f7 * f8 * f9 * f11 * f12 * h12 +
    f1 * f3 * f5 * f6 * f7 * f8 * f12 * h13 + f5 * f6 * f7 * f8 * f9 * f10 * f11 * f12 * h2 +
    f5 * f6 * f7 * f8 * f9 * f11 * f12 * h31 + f3 * f5 * f6 * f7 * f8 * f12 * h32 +
    f2 * f3 * f4 * f5 * f6 * f7 * f12 * h33 + f5 * f6 * f7 * f8 * f9 * f11 * f12 * h41 +
    f3 * f5 * f6 * f7 * f8 * f12 * h42 + f2 * f3 * f4 * f5 * f6 * f7 * f12 * h43 +
    f3 * f7 * f8 * f10 * f12 * h51 + f2 * f3 * f4 * f10 * h52

/-- Invertibility of `hookDenom` in `MvPowerSeries (Fin 2) (MvPolynomial (Fin 2) ℤ)`. -/
theorem isUnit_hookDenom : IsUnit hookDenom := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff]; dsimp only [hookDenom]
  simp only [map_mul, map_sub, map_one, MvPowerSeries.constantCoeff_X, zero_mul, sub_zero,
    mul_one]
  exact isUnit_one

/-- Unit wrapper for `hookDenom`. -/
noncomputable def hookDenomUnit : PS2ˣ := isUnit_hookDenom.unit

private lemma map_z1 : MvPowerSeries.map hookEvalZOne
    (MvPowerSeries.C (MvPolynomial.X 0 : MvPolynomial (Fin 5) ℤ) :
      MvPowerSeries (Fin 2) (MvPolynomial (Fin 5) ℤ)) = 1 := by
  rw [MvPowerSeries.map_C]; simp [hookEvalZOne_def]
private lemma map_z2 : MvPowerSeries.map hookEvalZOne
    (MvPowerSeries.C (MvPolynomial.X 1 : MvPolynomial (Fin 5) ℤ) :
      MvPowerSeries (Fin 2) (MvPolynomial (Fin 5) ℤ)) = 1 := by
  rw [MvPowerSeries.map_C]; simp [hookEvalZOne_def]
private lemma map_z3 : MvPowerSeries.map hookEvalZOne
    (MvPowerSeries.C (MvPolynomial.X 2 : MvPolynomial (Fin 5) ℤ) :
      MvPowerSeries (Fin 2) (MvPolynomial (Fin 5) ℤ)) = 1 := by
  rw [MvPowerSeries.map_C]; simp [hookEvalZOne_def]
private lemma map_q5 : MvPowerSeries.map hookEvalZOne
    (MvPowerSeries.C (MvPolynomial.X 3 : MvPolynomial (Fin 5) ℤ) :
      MvPowerSeries (Fin 2) (MvPolynomial (Fin 5) ℤ)) = qS := by
  rw [MvPowerSeries.map_C]; simp [hookEvalZOne_def]
private lemma map_t5 : MvPowerSeries.map hookEvalZOne
    (MvPowerSeries.C (MvPolynomial.X 4 : MvPolynomial (Fin 5) ℤ) :
      MvPowerSeries (Fin 2) (MvPolynomial (Fin 5) ℤ)) = tS := by
  rw [MvPowerSeries.map_C]; simp [hookEvalZOne_def]

/-- **Repaired Theorem 5.2 (denominator-cleared form)**:
`hookDenom * hookGenSeries = hookNumerator` (`= -hookDisplayedM`). -/
theorem thm_kaaa_mul_denom : hookDenom * hookGenSeries = hookNumerator := by
  let ev := MvPowerSeries.map (σ := Fin 2) hookEvalZOne
  have m11 := congrArg ev hookGenPart11_mul_denom
  have m12 := congrArg ev hookGenPart12_mul_denom
  have m13 := congrArg ev hookGenPart13_mul_denom
  have m2 := congrArg ev hookGenPart2_mul_denom
  have m31 := congrArg ev hookGenPart31_mul_denom
  have m32 := congrArg ev hookGenPart32_mul_denom
  have m33 := congrArg ev hookGenPart33_mul_denom
  have m41 := congrArg ev hookGenPart41_mul_denom
  have m42 := congrArg ev hookGenPart42_mul_denom
  have m43 := congrArg ev hookGenPart43_mul_denom
  have m51 := congrArg ev hookGenPart51_mul_denom
  have m52 := congrArg ev hookGenPart52_mul_denom
  simp only [ev, map_mul, map_add, map_sub, map_pow, map_one, MvPowerSeries.map_X, map_z1, map_z2,
    map_z3, map_q5, map_t5, one_pow, mul_one,
    one_mul] at m11 m12 m13 m2 m31 m32 m33 m41 m42 m43 m51 m52
  have hsum : hookGenSeries =
      ev hookGenPart11 + ev hookGenPart12 + ev hookGenPart13 + ev hookGenPart2 +
      ev hookGenPart31 + ev hookGenPart32 + ev hookGenPart33 + ev hookGenPart41 +
      ev hookGenPart42 + ev hookGenPart43 + ev hookGenPart51 + ev hookGenPart52 := by
    dsimp only [ev]
    rw [← map_hookEvalZOne_hookFullGenSeries, hookFullGenSeries_eq_sum_subcases]; simp [map_add]
  have hcomb := combine_12_subcases PS2
    (1 - xS * qS ^ 2 * tS ^ 2) (1 - xS * qS ^ 3 * tS ^ 3) (1 - xS * qS ^ 6) (1 - yS * qS ^ 3)
    (1 - yS * qS * tS ^ 2) (1 - xS * qS * tS ^ 5) (1 - xS * tS ^ 6) (1 - xS * qS * tS ^ 3)
    (1 - xS * qS * tS ^ 4) (1 - xS * qS ^ 3 * tS) (1 - yS * qS * tS) (1 - yS * tS ^ 3)
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    m11 m12 m13 m2 m31 m32 m33 m41 m42 m43 m51 m52
  dsimp only at hcomb
  have hpoly := hook_cleared_poly_id PS2 xS yS qS tS
  dsimp only [clearedLHS_123, clearedLHS_45] at hpoly
  have hextra : IsUnit ((1 - xS * qS ^ 3 * tS ^ 3) * (1 - yS * qS * tS ^ 2) *
      (1 - xS * qS * tS ^ 5) * (1 - xS * qS * tS ^ 4)) := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff]
    simp only [map_mul, map_sub, map_one, MvPowerSeries.constantCoeff_X, zero_mul, sub_zero,
      mul_one]; exact isUnit_one
  rw [hookDenom, hookNumerator_def, hookDisplayedM_def, hsum]
  exact hextra.mul_left_cancel (hcomb.trans hpoly)

/-- **Repaired Theorem 5.2 (rational unit-inverse form)**:
`hookGenSeries = ↑hookDenomUnit⁻¹ * hookNumerator`. -/
theorem thm_kaaa_eq : hookGenSeries = ↑hookDenomUnit⁻¹ * hookNumerator := by
  apply isUnit_hookDenom.mul_left_cancel
  have hinv : hookDenom * ↑hookDenomUnit⁻¹ = 1 := isUnit_hookDenom.mul_val_inv
  rw [thm_kaaa_mul_denom, ← mul_assoc, hinv, one_mul]

/-- Ring homomorphism evaluating `q = t = 1` (`MvPolynomial (Fin 2) ℤ →+* ℤ`). -/
noncomputable def hookEvalQTOne : MvPolynomial (Fin 2) ℤ →+* ℤ :=
  MvPolynomial.eval₂Hom (RingHom.id ℤ) ![1, 1]

private lemma coeff11_X_pow (a b : ℕ) :
    MvPowerSeries.coeff (toExp ![1, 1])
      ((MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℤ) ^ a * MvPowerSeries.X 1 ^ b) =
    if a = 1 ∧ b = 1 then 1 else 0 := by
  simp only [MvPowerSeries.X_pow_eq, MvPowerSeries.monomial_mul_monomial, mul_one]
  have he : Finsupp.single (0 : Fin 2) a + Finsupp.single 1 b = toExp ![a, b] := by
    apply DFunLike.ext; intro i; fin_cases i <;> simp
  have hiff : toExp (![1, 1] : Fin 2 → ℕ) = toExp ![a, b] ↔ a = 1 ∧ b = 1 := by
    simp [toExp_inj, funext_iff, Fin.forall_fin_two, eq_comm]
  rw [he, MvPowerSeries.coeff_monomial]; simp only [hiff]

/-- **Constant-term sign erratum witness at `(k, m) = (0, 0)`**:
`[x^0 y^0](hookDenom * hookGenSeries) = 1` whereas `[x^0 y^0] hookDisplayedM = -1`. -/
theorem erratum_thm52_constant_term_witness :
    MvPowerSeries.coeff (toExp ![0, 0]) (hookDenom * hookGenSeries) = 1 ∧
      MvPowerSeries.coeff (toExp ![0, 0]) hookDisplayedM = -1 ∧
      refinedQtCatalan ![0, 0, 0, 0] (1 : ℤ) 1 = 1 := by
  have hm0 : MvPowerSeries.coeff (toExp ![0, 0]) hookDisplayedM = -1 := by
    have hz : toExp (![0, 0] : Fin 2 → ℕ) = 0 := by
      rw [toExp_eq_zero_iff]; ext i; fin_cases i <;> rfl
    rw [hz, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hookDisplayedM_def,
      map_hookPolyM PS2 (MvPolynomial (Fin 2) ℤ) (MvPowerSeries.constantCoeff)]
    simp only [MvPowerSeries.constantCoeff_X, MvPowerSeries.constantCoeff_C]
    dsimp only [hookPolyM, hookPolyMY2, hookPolyMY1Hi, hookPolyMY1Lo, hookPolyMY0]; ring
  refine ⟨by rw [thm_kaaa_mul_denom, hookNumerator_def, map_neg, hm0, neg_neg], hm0, by decide⟩

/-- **Positive-parameter sign erratum witness at `(k, m) = (1, 1)` (`vec{k} = (1, 2, 2, 2)`)**:
at `q = t = 1`, `C_{(1, 2, 2, 2)}(1, 1) = 30`, `[x^1 y^1](hookDenom * hookGenSeries)|_{q=t=1} =
-22`, `[x^1 y^1] hookDisplayedM|_{q=t=1} = 22`, and `hookGenSeries ≠ ↑hookDenomUnit⁻¹ *
hookDisplayedM`. -/
theorem erratum_thm52_positive_witness :
    refinedQtCatalan ![1, 2, 2, 2] (1 : ℤ) 1 = 30 ∧
      hookEvalQTOne (MvPowerSeries.coeff (toExp ![1, 1]) (hookDenom * hookGenSeries)) = -22 ∧
      hookEvalQTOne (MvPowerSeries.coeff (toExp ![1, 1]) hookDisplayedM) = 22 ∧
      MvPowerSeries.coeff (toExp ![1, 1]) (hookDenom * hookGenSeries) ≠
        MvPowerSeries.coeff (toExp ![1, 1]) hookDisplayedM ∧
      hookDenom * hookGenSeries ≠ hookDisplayedM ∧
      hookGenSeries ≠ ↑hookDenomUnit⁻¹ * hookDisplayedM := by
  have hm11 : hookEvalQTOne (MvPowerSeries.coeff (toExp ![1, 1]) hookDisplayedM) = 22 := by
    rw [← MvPowerSeries.coeff_map, hookDisplayedM_def,
      map_hookPolyM PS2 (MvPowerSeries (Fin 2) ℤ) (MvPowerSeries.map (σ := Fin 2) hookEvalQTOne)]
    simp only [MvPowerSeries.map_X, MvPowerSeries.map_C]
    have hq : hookEvalQTOne (MvPolynomial.X 0) = 1 := by simp [hookEvalQTOne]
    have ht : hookEvalQTOne (MvPolynomial.X 1) = 1 := by simp [hookEvalQTOne]
    rw [hq, ht, map_one, hookPolyM_qt_one]
    simp only [map_add, map_sub, map_zsmul, coeff11_X_pow]; norm_num
  have hdg11 :
      hookEvalQTOne (MvPowerSeries.coeff (toExp ![1, 1]) (hookDenom * hookGenSeries)) = -22 := by
    rw [thm_kaaa_mul_denom, hookNumerator_def, map_neg, map_neg, hm11]
  have hne_coeff : MvPowerSeries.coeff (toExp ![1, 1]) (hookDenom * hookGenSeries) ≠
      MvPowerSeries.coeff (toExp ![1, 1]) hookDisplayedM := fun heq ↦ by
    have := congrArg hookEvalQTOne heq; omega
  have hne_mul : hookDenom * hookGenSeries ≠ hookDisplayedM :=
    fun heq ↦ hne_coeff (congrArg _ heq)
  have hinv : hookDenom * ↑hookDenomUnit⁻¹ = 1 := isUnit_hookDenom.mul_val_inv
  refine ⟨by decide, hdg11, hm11, hne_coeff, hne_mul, fun heq ↦ hne_mul ?_⟩
  rw [heq, ← mul_assoc, hinv, one_mul]

/-- Polynomial $q,t$-symmetry of $C_{(k, k+m, k+m, k+m)}(X_0, X_1)$ for all $k, m \in
\mathbb{N}$. -/
theorem refinedQtCatalanPoly_hookFour_symm (k m : ℕ) :
    MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1)
        (refinedQtCatalanPoly ![k, k + m, k + m, k + m]) =
      refinedQtCatalanPoly ![k, k + m, k + m, k + m] := by
  rw [refinedQtCatalanPoly_symm_iff_int]
  let sw : MvPolynomial (Fin 2) ℤ →+* MvPolynomial (Fin 2) ℤ :=
    (MvPolynomial.renameEquiv ℤ (Equiv.swap (0 : Fin 2) 1)).toRingHom
  have hsw0 : sw (MvPolynomial.X 0) = MvPolynomial.X 1 := by simp [sw, MvPolynomial.rename_X]
  have hsw1 : sw (MvPolynomial.X 1) = MvPolynomial.X 0 := by simp [sw, MvPolynomial.rename_X]
  have hden : MvPowerSeries.map sw hookDenom = hookDenom := by
    have halg (A : Type) [CommRing A] (X Y Q T : A) :
        (1 - X * T ^ 6) * (1 - X * Q ^ 6) * (1 - X * T ^ 3 * Q) * (1 - X * T * Q ^ 3) *
          (1 - X * T ^ 2 * Q ^ 2) * (1 - Y * T ^ 3) * (1 - Y * Q ^ 3) * (1 - Y * T * Q) =
        (1 - X * Q ^ 6) * (1 - X * T ^ 6) * (1 - X * Q ^ 3 * T) * (1 - X * Q * T ^ 3) *
          (1 - X * Q ^ 2 * T ^ 2) * (1 - Y * Q ^ 3) * (1 - Y * T ^ 3) * (1 - Y * Q * T) := by ring
    dsimp only [hookDenom]
    simp only [map_mul, map_sub, map_one, map_pow, MvPowerSeries.map_X, MvPowerSeries.map_C,
      hsw0, hsw1]
    exact halg PS2 _ _ _ _
  have hnum : MvPowerSeries.map sw hookNumerator = hookNumerator := by
    rw [hookNumerator_def, map_neg, hookDisplayedM_def,
      map_hookPolyM PS2 PS2 (MvPowerSeries.map (σ := Fin 2) sw), MvPowerSeries.map_X,
      MvPowerSeries.map_X, MvPowerSeries.map_C, MvPowerSeries.map_C, hsw0, hsw1,
      hookPolyM_symm PS2]
  have hmul := congrArg (MvPowerSeries.map sw) thm_kaaa_mul_denom
  rw [map_mul, hden, hnum, ← thm_kaaa_mul_denom] at hmul
  have hcoeff := congrArg (MvPowerSeries.coeff (toExp ![k, m]))
    (isUnit_hookDenom.mul_left_cancel hmul)
  rw [MvPowerSeries.coeff_map, coeff_hookGenSeries, refinedQtCatalan_def, map_sum] at hcoeff
  rw [refinedQtCatalan_def, refinedQtCatalan_def, ← hcoeff]
  exact Finset.sum_congr rfl fun D _ ↦ by simp [hsw0, hsw1]

/-- Commutative-semiring $q,t$-symmetry $C_{(k, k+m, k+m, k+m)}(q, t) =
C_{(k, k+m, k+m, k+m)}(t, q)$ for all $k, m \in \mathbb{N}$. -/
theorem refinedQtCatalan_hookFour_symm {R : Type*} [CommSemiring R] (k m : ℕ) (q t : R) :
    refinedQtCatalan ![k, k + m, k + m, k + m] q t =
      refinedQtCatalan ![k, k + m, k + m, k + m] t q :=
  refinedQtCatalan_symm_of_poly_symm (refinedQtCatalanPoly_hookFour_symm k m) q t

/-- Four-part hook $q,t$-symmetry $C_{(k, a, a, a)}(q, t) = C_{(k, a, a, a)}(t, q)$ for all
$k, a \in \mathbb{N}$ with $k \le a$ (settling Conjecture 5.1 in dimension $4$ when $k \le a$). -/
theorem refinedQtCatalan_kaaa_symm_of_le {R : Type*} [CommSemiring R] (k a : ℕ) (hka : k ≤ a)
    (q t : R) :
    refinedQtCatalan ![k, a, a, a] q t = refinedQtCatalan ![k, a, a, a] t q := by
  have hv : (![k, a, a, a] : Fin 4 → ℕ) = ![k, k + (a - k), k + (a - k), k + (a - k)] := by
    ext i; fin_cases i <;> simp <;> omega
  rw [hv]; exact refinedQtCatalan_hookFour_symm k (a - k) q t

end Theorem52AndSymmetry

end Papers.arxiv_2407_21226
