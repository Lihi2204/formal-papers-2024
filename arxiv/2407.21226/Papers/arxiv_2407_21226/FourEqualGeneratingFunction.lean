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
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Papers.arxiv_2407_21226.FourEqualCones

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Rational Generating Function and $q,t$-Symmetry for $(k, k, k, k)$-Dyck Paths (Theorem 4.1)

This module formalizes the eight refined subcase generating functions $H_{1.1}, \dots, H_{3.3}$,
their specialization $y_1 = y_2 = y_3 = 1$, Theorem 4.1 (`\label{thm:kkkk}`) computing the
rational generating function $H(x, q, t) = \sum_{k \ge 0} C_{(k, k, k, k)}(q, t) x^k$, and the
resulting $q,t$-symmetry of $C_{(k, k, k, k)}(q, t)$ from Section 4 of Beck, Hanada, Hlavacek,
Lentfer, Vindas-Meléndez, and Waddle (`arXiv:2407.21226v1`), proved under standard Lean axioms.

## Main declarations

* `fourDeg` (`fourDeg_def`, `fourDeg_zero`), `areaFourEqual` (`areaFourEqual_def`,
  `areaFourEqual_nonneg`, `bounceFourEqual_nonneg`), `fourFullWeight` (`fourFullWeight_def`),
  `fourQtWeight` (`fourQtWeight_def`), `fourEvalYOne` (`fourEvalYOne_def`,
  `fourEvalYOne_fourFullWeight`), `hasFiniteDegFibers_fourEqualValidSet`: grading and weights.
* `fourFullGenSeries`, `fourRefinedBranchSeries`, `fourGenPart11`–`fourGenPart33`,
  `fourFullGenSeries_eq_sum`, `fourFullGenSeries_eq_sum_subcases`, and
  `fourGenPart11_mul_denom`–`fourGenPart33_mul_denom`: eight subcase generating functions.
* `fourEqualGenSeries` (`fourEqualGenSeries_def`, `coeff_fourEqualGenSeries`,
  `fourEqualGenSeries_eq_weightedIntPointSeries`, `map_fourEvalYOne_fourFullGenSeries`),
  `fourEqualDenom` (`fourEqualDenom_def`, `isUnit_fourEqualDenom`, `fourEqualDenomUnit`,
  `fourEqualDenomUnit_def`), `fourEqualNumerator` (`fourEqualNumerator_def`),
  `thm_kkkk_mul_denom`, `thm_kkkk_eq`: Theorem 4.1.
* `refinedQtCatalanPoly_fourEqual_symm`, `refinedQtCatalan_fourEqual_symm`,
  `partitionQtCatalanPoly_replicate_four_symm`, `partitionQtCatalan_replicate_four_symm`:
  $q,t$-symmetry corollaries for $(k, k, k, k)$-Dyck paths and partition $(k^4)$.

## Source correspondence

Corresponds to Section 4 (`\label{sec:k^4}`, `arXiv:2407.21226v1`, lines 975–994 and 1266–1670 of
`paper_v1.tex`): Theorem 4.1 (`\label{thm:kkkk}`), refined subcase generating functions
$H_{1.1}$–$H_{3.3}$, and $q,t$-symmetry of $C_{(k, k, k, k)}(q, t)$.
-/

public section
namespace Papers.arxiv_2407_21226
open Combinatorics Convex

/-! ### 1. Grading, weights, degree-fiber finiteness, and generating series -/

/-- Univariate $k$-grading `fourDeg (k, a, b, c) = ![(k).toNat]` on `ℤ^4`. -/
def fourDeg (p : Fin 4 → ℤ) : Fin 1 → ℕ := ![(p 0).toNat]
theorem fourDeg_def (p : Fin 4 → ℤ) : fourDeg p = ![(p 0).toNat] := by rfl
@[simp, grind =] theorem fourDeg_zero (p : Fin 4 → ℤ) : fourDeg p 0 = (p 0).toNat := by rfl

/-- Linear area functional `6k - 3a - 2b - c` on `ℤ^4`. -/
def areaFourEqual (p : Fin 4 → ℤ) : ℤ := 6 * p 0 - 3 * p 1 - 2 * p 2 - p 3
theorem areaFourEqual_def (p : Fin 4 → ℤ) :
    areaFourEqual p = 6 * p 0 - 3 * p 1 - 2 * p 2 - p 3 := by rfl

theorem areaFourEqual_nonneg {p : Fin 4 → ℤ} (hp : p ∈ fourEqualValidSet) :
    0 ≤ areaFourEqual p := by
  rw [areaFourEqual_def]; rw [mem_fourEqualValidSet_iff] at hp; omega

theorem bounceFourEqual_nonneg {p : Fin 4 → ℤ} (hp : p ∈ fourEqualValidSet) :
    0 ≤ bounceFourEqual (p 0) (p 1) (p 2) (p 3) := by
  let s := fourEqualSigmaEquiv.symm ⟨p, hp⟩
  have hs : (fourEqualSigmaEquiv s : Fin 4 → ℤ) = p :=
    congrArg Subtype.val (fourEqualSigmaEquiv.apply_symm_apply ⟨p, hp⟩)
  have h0 : p 0 = (s.1 : ℤ) := by rw [← hs, fourEqualSigmaEquiv_apply_zero]
  have h1 : p 1 = (s.2.eastRun 0 : ℤ) := by rw [← hs, fourEqualSigmaEquiv_apply_one]
  have h2 : p 2 = (s.2.eastRun 1 : ℤ) := by rw [← hs, fourEqualSigmaEquiv_apply_two]
  have h3 : p 3 = (s.2.eastRun 2 : ℤ) := by rw [← hs, fourEqualSigmaEquiv_apply_three]
  rw [h0, h1, h2, h3, ← kDyckPath_bounce_fourEqual_eq s.1 s.2]
  exact Nat.cast_nonneg _

/-- Full five-variable weight $y_1^a y_2^b y_3^c q^{\mathrm{area}(p)} t^{\mathrm{bounce}(p)}$ in
`MvPolynomial (Fin 5) ℤ` with variables `(y₁, y₂, y₃, q, t) = (X 0, X 1, X 2, X 3, X 4)`. -/
noncomputable def fourFullWeight (p : Fin 4 → ℤ) : MvPolynomial (Fin 5) ℤ :=
  MvPolynomial.X 0 ^ (p 1).toNat * MvPolynomial.X 1 ^ (p 2).toNat *
    MvPolynomial.X 2 ^ (p 3).toNat * MvPolynomial.X 3 ^ (areaFourEqual p).toNat *
    MvPolynomial.X 4 ^ (bounceFourEqual (p 0) (p 1) (p 2) (p 3)).toNat

theorem fourFullWeight_def (p : Fin 4 → ℤ) :
    fourFullWeight p =
      MvPolynomial.X 0 ^ (p 1).toNat * MvPolynomial.X 1 ^ (p 2).toNat *
        MvPolynomial.X 2 ^ (p 3).toNat * MvPolynomial.X 3 ^ (areaFourEqual p).toNat *
        MvPolynomial.X 4 ^ (bounceFourEqual (p 0) (p 1) (p 2) (p 3)).toNat := by rfl

/-- Specialized two-variable weight $q^{\mathrm{area}(p)} t^{\mathrm{bounce}(p)}$ in
`MvPolynomial (Fin 2) ℤ` with variables `(q, t) = (X 0, X 1)`. -/
noncomputable def fourQtWeight (p : Fin 4 → ℤ) : MvPolynomial (Fin 2) ℤ :=
  MvPolynomial.X 0 ^ (areaFourEqual p).toNat *
    MvPolynomial.X 1 ^ (bounceFourEqual (p 0) (p 1) (p 2) (p 3)).toNat

theorem fourQtWeight_def (p : Fin 4 → ℤ) :
    fourQtWeight p =
      MvPolynomial.X 0 ^ (areaFourEqual p).toNat *
        MvPolynomial.X 1 ^ (bounceFourEqual (p 0) (p 1) (p 2) (p 3)).toNat := by rfl

/-- Ring homomorphism specializing $y_1 = y_2 = y_3 = 1$ and $(q, t) \mapsto (X_0, X_1)$. -/
noncomputable def fourEvalYOne : MvPolynomial (Fin 5) ℤ →+* MvPolynomial (Fin 2) ℤ :=
  MvPolynomial.eval₂Hom MvPolynomial.C ![1, 1, 1, MvPolynomial.X 0, MvPolynomial.X 1]

theorem fourEvalYOne_def : fourEvalYOne =
    MvPolynomial.eval₂Hom MvPolynomial.C ![1, 1, 1, MvPolynomial.X 0, MvPolynomial.X 1] := by rfl

@[simp, grind =]
theorem fourEvalYOne_fourFullWeight (p : Fin 4 → ℤ) :
    fourEvalYOne (fourFullWeight p) = fourQtWeight p := by
  simp [fourEvalYOne_def, fourFullWeight_def, fourQtWeight_def]

/-- Finite degree fibers of `fourDeg` on `fourEqualValidSet`. -/
theorem hasFiniteDegFibers_fourEqualValidSet : HasFiniteDegFibers fourEqualValidSet fourDeg := by
  intro e
  let B : Finset (Fin 4 → ℤ) :=
    (Finset.range (e 0 + 1) ×ˢ
      (Finset.range (2 * e 0 + 1) ×ˢ Finset.range (3 * e 0 + 1))).image
      fun t : ℕ × ℕ × ℕ ↦ ![(e 0 : ℤ), (t.1 : ℤ), (t.2.1 : ℤ), (t.2.2 : ℤ)]
  refine B.finite_toSet.subset fun p ⟨hp, hdeg⟩ ↦ ?_
  rw [mem_fourEqualValidSet_iff] at hp
  have h0 : (p 0).toNat = e 0 := congrFun hdeg 0
  change p ∈ (B : Set (Fin 4 → ℤ)); rw [Finset.mem_coe, Finset.mem_image]
  refine ⟨((p 1).toNat, (p 2).toNat, (p 3).toNat), ?_, by ext i; fin_cases i <;> simp <;> omega⟩
  simp only [Finset.mem_product, Finset.mem_range]; omega

/-- Specialized formal power series $H(x, q, t) = \sum_{k \ge 0} C_{(k, k, k, k)}(q, t) x^k$ in
`PowerSeries (MvPolynomial (Fin 2) ℤ)`. -/
noncomputable def fourEqualGenSeries : PowerSeries (MvPolynomial (Fin 2) ℤ) :=
  PowerSeries.mk fun k ↦ refinedQtCatalan ![k, k, k, k] (MvPolynomial.X 0) (MvPolynomial.X 1)

theorem fourEqualGenSeries_def :
    fourEqualGenSeries = PowerSeries.mk fun k ↦
      refinedQtCatalan ![k, k, k, k] (MvPolynomial.X 0) (MvPolynomial.X 1) := by rfl

@[simp, grind =]
theorem coeff_fourEqualGenSeries (k : ℕ) :
    PowerSeries.coeff k fourEqualGenSeries =
      refinedQtCatalan ![k, k, k, k] (MvPolynomial.X 0) (MvPolynomial.X 1) :=
  PowerSeries.coeff_mk k _

/-- Identification of `fourEqualGenSeries` with the univariate weighted integer-point series of
`fourEqualValidSet`. -/
theorem fourEqualGenSeries_eq_weightedIntPointSeries :
    fourEqualGenSeries =
      mvPowerSeriesFinOneEquiv (MvPolynomial (Fin 2) ℤ)
        (weightedIntPointSeries fourEqualValidSet fourDeg fourQtWeight) := by
  apply PowerSeries.ext; intro k
  rw [coeff_fourEqualGenSeries, coeff_mvPowerSeriesFinOneEquiv,
    coeff_weightedIntPointSeries_finsupp fourQtWeight hasFiniteDegFibers_fourEqualValidSet,
    refinedQtCatalan_def]
  refine Finset.sum_bij (fun (D : KDyckPath ![k, k, k, k]) _ ↦
    ![(k : ℤ), (D.eastRun 0 : ℤ), (D.eastRun 1 : ℤ), (D.eastRun 2 : ℤ)]) ?_ ?_ ?_ ?_
  · intro D _; rw [Set.Finite.mem_toFinset]
    exact ⟨vec_mem_fourEqualValidSet k D, by ext i; fin_cases i; simp⟩
  · intro D₁ _ D₂ _ heq
    apply (kDyckPathFourEqualEquiv k).injective; apply Subtype.ext
    rw [kDyckPathFourEqualEquiv_def, kDyckPathFourEqualEquiv_def]
    have h1 : D₁.eastRun 0 = D₂.eastRun 0 := Nat.cast_injective (congrFun heq 1)
    have h2 : D₁.eastRun 1 = D₂.eastRun 1 := Nat.cast_injective (congrFun heq 2)
    have h3 : D₁.eastRun 2 = D₂.eastRun 2 := Nat.cast_injective (congrFun heq 3)
    ext j; fin_cases j <;> simp [h1, h2, h3]
  · intro m hm
    obtain ⟨hp, hdeg⟩ := (Set.Finite.mem_toFinset _).mp hm
    rw [mem_fourEqualValidSet_iff] at hp
    have d0 : (m 0).toNat = k := by simpa using congrFun hdeg 0
    refine ⟨(kDyckPathFourEqualEquiv k).symm ⟨![(m 1).toNat, (m 2).toNat, (m 3).toNat], by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; omega⟩,
      Finset.mem_univ _, by ext i; fin_cases i <;> simp <;> omega⟩
  · intro D _; rw [fourQtWeight_def]
    have ha : (areaFourEqual ![(k : ℤ), (D.eastRun 0 : ℤ), (D.eastRun 1 : ℤ),
        (D.eastRun 2 : ℤ)]).toNat = D.area := by
      have h := kDyckPath_area_fourEqual_eq k D
      rw [areaFourEqual_def]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; omega
    have hb : (bounceFourEqual (k : ℤ) (D.eastRun 0 : ℤ) (D.eastRun 1 : ℤ)
        (D.eastRun 2 : ℤ)).toNat = D.bounce := by
      rw [← kDyckPath_bounce_fourEqual_eq k D]; exact Int.toNat_natCast _
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ha, hb]

/-- Refined generating series $H(x, y_1, y_2, y_3, q, t)$ on `fourEqualValidSet`. -/
noncomputable def fourFullGenSeries : PowerSeries (MvPolynomial (Fin 5) ℤ) :=
  mvPowerSeriesFinOneEquiv (MvPolynomial (Fin 5) ℤ)
    (weightedIntPointSeries fourEqualValidSet fourDeg fourFullWeight)

/-- Indexed family of the eight refined subcase generating series. -/
noncomputable def fourRefinedBranchSeries (i : Fin 8) : PowerSeries (MvPolynomial (Fin 5) ℤ) :=
  mvPowerSeriesFinOneEquiv (MvPolynomial (Fin 5) ℤ)
    (weightedIntPointSeries (fourBranchFamily i) fourDeg fourFullWeight)

/-- Subcase generating series $H_{1.1}$. -/
noncomputable def fourGenPart11 : PowerSeries (MvPolynomial (Fin 5) ℤ) :=
  mvPowerSeriesFinOneEquiv _ (weightedIntPointSeries fourPart11Set fourDeg fourFullWeight)
/-- Subcase generating series $H_{1.2}$. -/
noncomputable def fourGenPart12 : PowerSeries (MvPolynomial (Fin 5) ℤ) :=
  mvPowerSeriesFinOneEquiv _ (weightedIntPointSeries fourPart12Set fourDeg fourFullWeight)
/-- Subcase generating series $H_{2.1}$. -/
noncomputable def fourGenPart21 : PowerSeries (MvPolynomial (Fin 5) ℤ) :=
  mvPowerSeriesFinOneEquiv _ (weightedIntPointSeries fourPart21Set fourDeg fourFullWeight)
/-- Subcase generating series $H_{2.2}$. -/
noncomputable def fourGenPart22 : PowerSeries (MvPolynomial (Fin 5) ℤ) :=
  mvPowerSeriesFinOneEquiv _ (weightedIntPointSeries fourPart22Set fourDeg fourFullWeight)
/-- Subcase generating series $H_{2.3}$. -/
noncomputable def fourGenPart23 : PowerSeries (MvPolynomial (Fin 5) ℤ) :=
  mvPowerSeriesFinOneEquiv _ (weightedIntPointSeries fourPart23Set fourDeg fourFullWeight)
/-- Subcase generating series $H_{3.1}$. -/
noncomputable def fourGenPart31 : PowerSeries (MvPolynomial (Fin 5) ℤ) :=
  mvPowerSeriesFinOneEquiv _ (weightedIntPointSeries fourPart31Set fourDeg fourFullWeight)
/-- Subcase generating series $H_{3.2}$. -/
noncomputable def fourGenPart32 : PowerSeries (MvPolynomial (Fin 5) ℤ) :=
  mvPowerSeriesFinOneEquiv _ (weightedIntPointSeries fourPart32Set fourDeg fourFullWeight)
/-- Subcase generating series $H_{3.3}$. -/
noncomputable def fourGenPart33 : PowerSeries (MvPolynomial (Fin 5) ℤ) :=
  mvPowerSeriesFinOneEquiv _ (weightedIntPointSeries fourPart33Set fourDeg fourFullWeight)

private lemma map_mvPowerSeriesFinOneEquiv {R R' : Type*} [CommRing R] [CommRing R']
    (f : R →+* R') (g : MvPowerSeries (Fin 1) R) :
    PowerSeries.map f (mvPowerSeriesFinOneEquiv R g) =
      mvPowerSeriesFinOneEquiv R' (MvPowerSeries.map f g) := by
  apply PowerSeries.ext; intro n
  rw [PowerSeries.coeff_map, coeff_mvPowerSeriesFinOneEquiv, coeff_mvPowerSeriesFinOneEquiv,
    MvPowerSeries.coeff_map]

/-- Specializing $y_1 = y_2 = y_3 = 1$ in `fourFullGenSeries` yields `fourEqualGenSeries`. -/
theorem map_fourEvalYOne_fourFullGenSeries :
    PowerSeries.map fourEvalYOne fourFullGenSeries = fourEqualGenSeries := by
  have hcomp : (fourEvalYOne ∘ fourFullWeight) = fourQtWeight :=
    funext fourEvalYOne_fourFullWeight
  rw [fourFullGenSeries, map_mvPowerSeriesFinOneEquiv,
    weightedIntPointSeries_map_ringHom fourEvalYOne fourFullWeight
      hasFiniteDegFibers_fourEqualValidSet,
    hcomp, ← fourEqualGenSeries_eq_weightedIntPointSeries]

private lemma sum_fin8 {M : Type*} [AddCommMonoid M] (f : Fin 8 → M) :
    (∑ i : Fin 8, f i) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + f 7)))))) = _; abel

/-- Additivity of `fourFullGenSeries` as the sum over `fourRefinedBranchSeries`. -/
theorem fourFullGenSeries_eq_sum :
    fourFullGenSeries = ∑ i : Fin 8, fourRefinedBranchSeries i := by
  have hfin : ∀ i ∈ (Finset.univ : Finset (Fin 8)),
      HasFiniteDegFibers (fourBranchFamily i) fourDeg := fun i _ ↦
    hasFiniteDegFibers_fourEqualValidSet.subset fun p hp ↦
      iUnion_fourBranchFamily ▸ Set.mem_iUnion.mpr ⟨i, hp⟩
  have h := weightedIntPointSeries_biUnion_finset_disjoint Finset.univ fourBranchFamily
    fourFullWeight (by simpa using pairwiseDisjoint_fourBranchFamily) hfin
  rw [biUnion_fourBranchFamily] at h
  rw [fourFullGenSeries, h, map_sum]; rfl

/-- Explicit eight-summand decomposition of `fourFullGenSeries`. -/
theorem fourFullGenSeries_eq_sum_subcases :
    fourFullGenSeries =
      fourGenPart11 + fourGenPart12 + fourGenPart21 + fourGenPart22 +
      fourGenPart23 + fourGenPart31 + fourGenPart32 + fourGenPart33 := by
  rw [fourFullGenSeries_eq_sum, sum_fin8]
  simp only [fourRefinedBranchSeries, fourBranchFamily_def]; rfl

/-! ### 2. Eight subcase rational generating-function identities ($H_{1.1}$–$H_{3.3}$) -/

section SubcaseGeneratingFunctions

local notation "R5" => MvPolynomial (Fin 5) ℤ
local notation "PS5" => PowerSeries (MvPolynomial (Fin 5) ℤ)
local notation "x₅" => (PowerSeries.X : PS5)
local notation "y₁" => (PowerSeries.C (MvPolynomial.X 0 : R5) : PS5)
local notation "y₂" => (PowerSeries.C (MvPolynomial.X 1 : R5) : PS5)
local notation "y₃" => (PowerSeries.C (MvPolynomial.X 2 : R5) : PS5)
local notation "q₅" => (PowerSeries.C (MvPolynomial.X 3 : R5) : PS5)
local notation "t₅" => (PowerSeries.C (MvPolynomial.X 4 : R5) : PS5)

private def v1 : Fin 4 → ℤ := ![1, 0, 2, 0]
private def v2 : Fin 4 → ℤ := ![1, 0, 0, 0]
private def v3 : Fin 4 → ℤ := ![1, 1, 0, 0]
private def v4 : Fin 4 → ℤ := ![1, 1, 1, 0]
private def v5 : Fin 4 → ℤ := ![1, 1, 1, 1]
private def v6 : Fin 4 → ℤ := ![1, 0, 2, 1]
private def v7 : Fin 4 → ℤ := ![1, 0, 0, 3]
private def v8 : Fin 4 → ℤ := ![1, 1, 0, 2]
@[local simp] private lemma hv1 : fourGen₁ = v1 := fourGen₁_def
@[local simp] private lemma hv2 : fourGen₂ = v2 := fourGen₂_def
@[local simp] private lemma hv3 : fourGen₃ = v3 := fourGen₃_def
@[local simp] private lemma hv4 : fourGen₄ = v4 := fourGen₄_def
@[local simp] private lemma hv5 : fourGen₅ = v5 := fourGen₅_def
@[local simp] private lemma hv6 : fourGen₆ = v6 := fourGen₆_def
@[local simp] private lemma hv7 : fourGen₇ = v7 := fourGen₇_def
@[local simp] private lemma hv8 : fourGen₈ = v8 := fourGen₈_def

private noncomputable def term5 (p : Fin 4 → ℤ) (a b : ℕ) : PS5 :=
  x₅ ^ (p 0).toNat * y₁ ^ (p 1).toNat * y₂ ^ (p 2).toNat * y₃ ^ (p 3).toNat * q₅ ^ a * t₅ ^ b

private lemma equiv_C_wt_monomial_eq_term5 (p : Fin 4 → ℤ) (a b : ℕ) :
    mvPowerSeriesFinOneEquiv R5
      (MvPowerSeries.C
          (MvPolynomial.X 0 ^ (p 1).toNat * MvPolynomial.X 1 ^ (p 2).toNat *
            MvPolynomial.X 2 ^ (p 3).toNat * MvPolynomial.X 3 ^ a * MvPolynomial.X 4 ^ b : R5) *
        MvPowerSeries.monomial (toExp (fourDeg p)) 1) = term5 p a b := by
  have he : toExp (fourDeg p) = Finsupp.single (0 : Fin 1) (p 0).toNat := by
    apply DFunLike.ext; intro i; fin_cases i; simp [toExp_apply]
  rw [map_mul, mvPowerSeriesFinOneEquiv_C, he, mvPowerSeriesFinOneEquiv_monomial,
    ← PowerSeries.X_pow_eq]
  dsimp only [term5]; simp only [map_mul, map_pow]; ring

private lemma toNat_add_sum_smul {r : ℕ} {c : ℤ} (hc : 0 ≤ c) (n : Fin r → ℕ) {g : Fin r → ℤ}
    (hg : ∀ j, 0 ≤ g j) :
    (c + ∑ j, (n j : ℤ) * g j).toNat = c.toNat + ∑ j, n j * (g j).toNat := by
  have hcast : ((c.toNat + ∑ j, n j * (g j).toNat : ℕ) : ℤ) = c + ∑ j, (n j : ℤ) * g j := by
    push_cast; rw [Int.ofNat_toNat, max_eq_left hc]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [Int.ofNat_toNat, max_eq_left (hg j)]
  rw [← hcast, Int.toNat_natCast]

private lemma areaFourEqual_add_sum {r : ℕ} (p : Fin 4 → ℤ) (n : Fin r → ℕ)
    (g : Fin r → Fin 4 → ℤ) :
    areaFourEqual (p + ∑ j, (n j : ℤ) • g j) =
      areaFourEqual p + ∑ j, (n j : ℤ) * areaFourEqual (g j) := by
  simp only [areaFourEqual_def, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have h : ∀ j : Fin r, (n j : ℤ) * (6 * g j 0 - 3 * g j 1 - 2 * g j 2 - g j 3) =
      6 * ((n j : ℤ) * g j 0) - 3 * ((n j : ℤ) * g j 1) -
        2 * ((n j : ℤ) * g j 2) - (n j : ℤ) * g j 3 := fun _ ↦ by ring
  simp_rw [h, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring

private lemma ceil2 (n : ℤ) : ⌈(n : ℚ) / 2⌉ = (n + 1) / 2 := by
  have h := Rat.ceil_intCast_div_natCast n 2; norm_num at h; omega

private lemma ceil3 (n : ℤ) : ⌈(n : ℚ) / 3⌉ = (n + 2) / 3 := by
  have h := Rat.ceil_intCast_div_natCast n 3; norm_num at h; omega

private lemma tiled_finset_full_gf {r : ℕ} (C : HalfOpenSimplicialCone 4 r)
    (gens : Fin r → Fin 4 → ℤ) (X : Set (Fin 4 → ℤ)) (S : Finset (Fin 4 → ℤ))
    (B : (Fin 4 → ℤ) → ℤ) (sBounce : Fin r → ℕ) (hgens : C.gens = gens)
    (hX : X = C.tiledSet (S : Set (Fin 4 → ℤ)))
    (hsub : (S : Set (Fin 4 → ℤ)) ⊆ C.parLatticePoints)
    (hvalid : X ⊆ fourEqualValidSet)
    (hB : ∀ q ∈ X, bounceFourEqual (q 0) (q 1) (q 2) (q 3) = B q)
    (hlin : ∀ (p : Fin 4 → ℤ) (n : Fin r → ℕ),
      B (p + ∑ j, (n j : ℤ) • gens j) = B p + ∑ j, (n j : ℤ) * (sBounce j : ℤ))
    (hs : ∀ p ∈ S, ∀ i, 0 ≤ p i := by decide) (hg : ∀ j i, 0 ≤ gens j i := by decide)
    (hpos : ∀ j, 0 < gens j 0 := by decide)
    (hap : ∀ p ∈ S, 0 ≤ areaFourEqual p := by decide)
    (hag : ∀ j, 0 ≤ areaFourEqual (gens j) := by decide) :
    (∏ j : Fin r, (1 - term5 (gens j) (areaFourEqual (gens j)).toNat (sBounce j))) *
      mvPowerSeriesFinOneEquiv R5 (weightedIntPointSeries X fourDeg fourFullWeight) =
    ∑ p ∈ S, term5 p (areaFourEqual p).toNat (B p).toNat := by
  let sWt : Fin r → R5 := fun j ↦
    MvPolynomial.X 0 ^ (gens j 1).toNat * MvPolynomial.X 1 ^ (gens j 2).toNat *
      MvPolynomial.X 2 ^ (gens j 3).toNat * MvPolynomial.X 3 ^ (areaFourEqual (gens j)).toNat *
      MvPolynomial.X 4 ^ sBounce j
  have hstep : ∀ j, fourDeg (gens j) ≠ 0 := fun j h0 ↦ by
    have c0 := congrFun h0 0; simp only [fourDeg_zero, Pi.zero_apply] at c0
    have := hpos j; omega
  have hp_memX : ∀ p ∈ S, p ∈ X := fun p hp ↦ by
    rw [hX, HalfOpenSimplicialCone.mem_tiledSet_iff]; exact ⟨p, hp, 0, by simp⟩
  have hval (p : Fin 4 → ℤ) (hp : p ∈ S) (n : Fin r → ℕ) (c : Fin 4) :
      (p c + ∑ j, (n j : ℤ) * gens j c).toNat = (p c).toNat + ∑ j, n j * (gens j c).toNat :=
    toNat_add_sum_smul (hs p hp c) n (fun j ↦ hg j c)
  have h := C.prod_one_sub_mul_weightedIntPointSeries_tiledSet hsub S.finite_toSet
    (deg := fourDeg) (wt := fourFullWeight)
    (stepDeg := fun j ↦ fourDeg (gens j)) (stepWt := sWt) hstep
    (fun p hp n ↦ by
      rw [Finset.mem_coe] at hp; rw [hgens]; ext i; fin_cases i; simp [hval p hp n])
    (fun p hp n ↦ by
      rw [Finset.mem_coe] at hp
      let m := p + ∑ j, (n j : ℤ) • gens j
      have hm_eq : m = p + ∑ j, (n j : ℤ) • C.gens j := by rw [hgens]
      have hmX : m ∈ X := by
        rw [hX, HalfOpenSimplicialCone.mem_tiledSet_iff]; exact ⟨p, hp, n, hm_eq⟩
      have hpX : p ∈ X := hp_memX p hp
      rw [← hm_eq]
      have hm_c : ∀ c : Fin 4, (m c).toNat = (p c).toNat + ∑ j, n j * (gens j c).toNat :=
        fun c ↦ by
          simp only [m, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          exact hval p hp n c
      have ha : (areaFourEqual m).toNat =
          (areaFourEqual p).toNat + ∑ j, n j * (areaFourEqual (gens j)).toNat := by
        rw [areaFourEqual_add_sum]; exact toNat_add_sum_smul (hap p hp) n hag
      have hbp_nn : 0 ≤ B p := by rw [← hB p hpX]; exact bounceFourEqual_nonneg (hvalid hpX)
      have hb : (bounceFourEqual (m 0) (m 1) (m 2) (m 3)).toNat =
          (B p).toNat + ∑ j, n j * sBounce j := by
        rw [hB m hmX, hlin p n]
        simpa using toNat_add_sum_smul hbp_nn n (fun j ↦ Nat.cast_nonneg (sBounce j))
      rw [fourFullWeight_def, fourFullWeight_def, hB p hpX, hm_c 1, hm_c 2, hm_c 3, ha, hb]
      dsimp only [sWt]
      simp only [pow_add, mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum,
        mul_comm _ (n _)]; ring)
  rw [← hX, Finset.finite_toSet_toFinset] at h
  have h' := congrArg (mvPowerSeriesFinOneEquiv R5) h
  rw [map_mul, map_prod, map_sum] at h'
  have hL : (∏ j : Fin r, mvPowerSeriesFinOneEquiv R5
      (1 - MvPowerSeries.C (sWt j) * MvPowerSeries.monomial (toExp (fourDeg (gens j))) 1)) =
      ∏ j : Fin r, (1 - term5 (gens j) (areaFourEqual (gens j)).toNat (sBounce j)) :=
    Finset.prod_congr rfl fun j _ ↦ by rw [map_sub, map_one, equiv_C_wt_monomial_eq_term5]
  have hR : (∑ p ∈ S, mvPowerSeriesFinOneEquiv R5
      (MvPowerSeries.C (fourFullWeight p) * MvPowerSeries.monomial (toExp (fourDeg p)) 1)) =
      ∑ p ∈ S, term5 p (areaFourEqual p).toNat (B p).toNat :=
    Finset.sum_congr rfl fun p hp ↦ by
      rw [fourFullWeight_def, hB p (hp_memX p hp), equiv_C_wt_monomial_eq_term5]
  rwa [hL, hR] at h'

private lemma full_cone_tiled (C : HalfOpenSimplicialCone 4 4) (S : Finset (Fin 4 → ℤ))
    (hpar : C.parLatticePoints = (S : Set (Fin 4 → ℤ))) :
    C.latticePoints = C.tiledSet (S : Set (Fin 4 → ℤ)) ∧
      (S : Set (Fin 4 → ℤ)) ⊆ C.parLatticePoints :=
  ⟨by rw [← hpar, C.tiledSet_parLatticePoints], by rw [hpar]⟩

private lemma even_cone_tiled (C : HalfOpenSimplicialCone 4 4) (S : Finset (Fin 4 → ℤ))
    (hev : ∀ j, Even (C.gens j 2))
    (hpar : {p ∈ C.parLatticePoints | Even (p 2)} = (S : Set (Fin 4 → ℤ))) :
    {p ∈ C.latticePoints | Even (p 2)} = C.tiledSet (S : Set (Fin 4 → ℤ)) ∧
      (S : Set (Fin 4 → ℤ)) ⊆ C.parLatticePoints :=
  ⟨by rw [← hpar, C.latticePoints_even_eq_tiledSet hev],
    fun p hp ↦ (by rwa [← hpar] at hp : p ∈ {p ∈ C.parLatticePoints | Even (p 2)}).1⟩

private lemma odd_cone_tiled (C : HalfOpenSimplicialCone 4 4) (S : Finset (Fin 4 → ℤ))
    (hev : ∀ j, Even (C.gens j 2))
    (hpar : {p ∈ C.parLatticePoints | Odd (p 2)} = (S : Set (Fin 4 → ℤ))) :
    {p ∈ C.latticePoints | Odd (p 2)} = C.tiledSet (S : Set (Fin 4 → ℤ)) ∧
      (S : Set (Fin 4 → ℤ)) ⊆ C.parLatticePoints :=
  ⟨by rw [← hpar, C.latticePoints_odd_eq_tiledSet hev],
    fun p hp ↦ (by rwa [← hpar] at hp : p ∈ {p ∈ C.parLatticePoints | Odd (p 2)}).1⟩

private lemma sum_finset2 {M : Type*} [AddCommMonoid M] (f : (Fin 4 → ℤ) → M)
    (p₁ p₂ : Fin 4 → ℤ) (h₁₂ : p₁ ≠ p₂ := by decide) :
    (∑ p ∈ ({p₁, p₂} : Finset (Fin 4 → ℤ)), f p) = f p₁ + f p₂ := Finset.sum_pair h₁₂

private lemma sum_finset3 {M : Type*} [AddCommMonoid M] (f : (Fin 4 → ℤ) → M)
    (p₁ p₂ p₃ : Fin 4 → ℤ) (h₁₂ : p₁ ≠ p₂ := by decide) (h₁₃ : p₁ ≠ p₃ := by decide)
    (h₂₃ : p₂ ≠ p₃ := by decide) :
    (∑ p ∈ ({p₁, p₂, p₃} : Finset (Fin 4 → ℤ)), f p) = f p₁ + f p₂ + f p₃ := by
  rw [Finset.sum_insert (by simp [h₁₂, h₁₃]), Finset.sum_pair h₂₃, add_assoc]

/-- Rational generating-function identity for $H_{1.1}(x, y_1, y_2, y_3, q, t)$. -/
theorem fourGenPart11_mul_denom :
    (1 - x₅ * y₂ ^ 2 * q₅ ^ 2 * t₅ ^ 2) * (1 - x₅ * y₁ * y₂ * q₅ * t₅ ^ 5) *
      (1 - x₅ * y₂ ^ 2 * y₃ * q₅ * t₅ ^ 3) * (1 - x₅ * y₁ * y₃ ^ 2 * q₅ * t₅ ^ 4) *
      (1 - x₅ * y₁ * y₂ * y₃ * t₅ ^ 6) * fourGenPart11 =
    1 - x₅ ^ 2 * y₁ * y₂ ^ 3 * y₃ * q₅ ^ 2 * t₅ ^ 8 := by
  let B : (Fin 4 → ℤ) → ℤ := fun q ↦ 6 * q 1 + 3 * q 2 + q 3 - 4 * q 0
  have tA := full_cone_tiled fourCone11A {![0, 0, 0, 0]} (by
    rw [parLatticePoints_fourCone11A]; ext p
    simp only [Set.mem_singleton_iff, Finset.coe_singleton]
    exact ⟨fun h ↦ by subst h; ext i; fin_cases i <;> rfl,
      fun h ↦ by subst h; ext i; fin_cases i <;> rfl⟩)
  have hA := tiled_finset_full_gf fourCone11A ![v1, v4, v6, v8] fourCone11A.latticePoints
    {![0, 0, 0, 0]} B ![2, 5, 3, 4] (by simp [fourCone11A_gens]) tA.1 tA.2
    (fun q hq ↦ by rw [latticePoints_fourCone11A] at hq; exact (mem_fourPart11Set_iff.mp hq.1).1)
    (fun q hq ↦ by
      rw [latticePoints_fourCone11A] at hq
      have h11 := mem_fourPart11Set_iff.mp hq.1
      exact bounceFourEqual_part1_case1 h11.2.1 h11.2.2)
    (fun p n ↦ by simp [B, Fin.sum_univ_four, v1, v4, v6, v8]; ring)
  rw [Fin.prod_univ_four, Finset.sum_singleton] at hA
  simp only [term5, areaFourEqual_def, B, v1, v4, v6, v8, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val] at hA; norm_num at hA
  have tB := full_cone_tiled fourCone11B {![1, 1, 1, 1]} (by simp [parLatticePoints_fourCone11B])
  have hB := tiled_finset_full_gf fourCone11B ![v4, v5, v6, v8] fourCone11B.latticePoints
    {![1, 1, 1, 1]} B ![5, 6, 3, 4] (by simp [fourCone11B_gens]) tB.1 tB.2
    (fun q hq ↦ by rw [latticePoints_fourCone11B] at hq; exact (mem_fourPart11Set_iff.mp hq.1).1)
    (fun q hq ↦ by
      rw [latticePoints_fourCone11B] at hq
      have h11 := mem_fourPart11Set_iff.mp hq.1
      exact bounceFourEqual_part1_case1 h11.2.1 h11.2.2)
    (fun p n ↦ by simp [B, Fin.sum_univ_four, v4, v5, v6, v8]; ring)
  rw [Fin.prod_univ_four, Finset.sum_singleton] at hB
  simp only [term5, areaFourEqual_def, B, v4, v5, v6, v8, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val] at hB; norm_num at hB
  have hU : fourGenPart11 =
      mvPowerSeriesFinOneEquiv R5
        (weightedIntPointSeries fourCone11A.latticePoints fourDeg fourFullWeight) +
      mvPowerSeriesFinOneEquiv R5
        (weightedIntPointSeries fourCone11B.latticePoints fourDeg fourFullWeight) := by
    rw [fourGenPart11, ← union_fourCone11A_fourCone11B,
      weightedIntPointSeries_union_disjoint _ disjoint_fourCone11A_fourCone11B
        (hasFiniteDegFibers_fourEqualValidSet.subset fun p hp ↦ by
          rw [latticePoints_fourCone11A] at hp; exact (mem_fourPart11Set_iff.mp hp.1).1)
        (hasFiniteDegFibers_fourEqualValidSet.subset fun p hp ↦ by
          rw [latticePoints_fourCone11B] at hp; exact (mem_fourPart11Set_iff.mp hp.1).1),
      map_add]
  rw [hU]; linear_combination (1 - x₅ * y₁ * y₂ * y₃ * t₅ ^ 6) * hA +
    (1 - x₅ * y₂ ^ 2 * q₅ ^ 2 * t₅ ^ 2) * hB

/-- Rational generating-function identity for $H_{1.2}(x, y_1, y_2, y_3, q, t)$. -/
theorem fourGenPart12_mul_denom :
    (1 - x₅ * y₂ ^ 2 * q₅ ^ 2 * t₅ ^ 2) * (1 - x₅ * y₁ * q₅ ^ 3 * t₅ ^ 3) *
      (1 - x₅ * y₁ * y₂ * q₅ * t₅ ^ 5) * (1 - x₅ * y₁ * y₃ ^ 2 * q₅ * t₅ ^ 4) * fourGenPart12 =
    x₅ * y₁ * q₅ ^ 3 * t₅ ^ 3 + x₅ * y₁ * y₃ * q₅ ^ 2 * t₅ ^ 4 := by
  let B : (Fin 4 → ℤ) → ℤ := fun q ↦ 5 * q 1 + 2 * q 2 + (q 3 + 1) / 2 - 2 * q 0
  have t := full_cone_tiled fourCone12 {![1, 1, 0, 0], ![1, 1, 0, 1]}
    (by simp [parLatticePoints_fourCone12])
  have h := tiled_finset_full_gf fourCone12 ![v1, v3, v4, v8] fourCone12.latticePoints
    {![1, 1, 0, 0], ![1, 1, 0, 1]} B ![2, 3, 5, 4] (by simp [fourCone12_gens]) t.1 t.2
    (fun q hq ↦ by rw [latticePoints_fourCone12, mem_fourPart12Set_iff] at hq; exact hq.1)
    (fun q hq ↦ by
      rw [latticePoints_fourCone12, mem_fourPart12Set_iff] at hq
      rw [bounceFourEqual_part1_case2 hq.2.1 hq.2.2, ceil2])
    (fun p n ↦ by
      simp only [B, Fin.sum_univ_four, Pi.add_apply, Pi.smul_apply, smul_eq_mul, v1, v3, v4, v8,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; omega)
  rw [latticePoints_fourCone12, Fin.prod_univ_four,
    sum_finset2 _ ![1, 1, 0, 0] ![1, 1, 0, 1]] at h
  simp only [term5, areaFourEqual_def, B, v1, v3, v4, v8, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val] at h; norm_num at h
  exact h

/-- Rational generating-function identity for $H_{2.1}(x, y_1, y_2, y_3, q, t)$. -/
theorem fourGenPart21_mul_denom :
    (1 - x₅ * y₂ ^ 2 * q₅ ^ 2 * t₅ ^ 2) * (1 - x₅ * y₂ ^ 2 * y₃ * q₅ * t₅ ^ 3) *
      (1 - x₅ * y₃ ^ 3 * q₅ ^ 3 * t₅) * (1 - x₅ * y₁ * y₃ ^ 2 * q₅ * t₅ ^ 4) * fourGenPart21 =
    x₅ * y₃ ^ 3 * q₅ ^ 3 * t₅ := by
  let B : (Fin 4 → ℤ) → ℤ := fun q ↦ 4 * q 1 + 2 * q 2 + q 3 - 2 * q 0
  have t := even_cone_tiled fourCone21 {![1, 0, 0, 3]}
    (fun j ↦ by fin_cases j <;> simp [fourCone21_gens, v1, v6, v7, v8])
    (by
      ext p; simp only [Set.mem_ofPred, parLatticePoints_fourCone21, Set.mem_insert_iff,
        Set.mem_singleton_iff, Finset.coe_singleton]
      exact ⟨fun ⟨hp, hev⟩ ↦ hp.elim id fun hp' ↦ by
          subst hp'; obtain ⟨m, hm⟩ := hev; simp at hm; omega,
        fun hp ↦ by subst hp; exact ⟨Or.inl rfl, ⟨0, rfl⟩⟩⟩)
  have h := tiled_finset_full_gf fourCone21 ![v1, v6, v7, v8]
    {p ∈ fourCone21.latticePoints | Even (p 2)} {![1, 0, 0, 3]} B ![2, 3, 1, 4]
    (by simp [fourCone21_gens]) t.1 t.2
    (fun q hq ↦ by rw [latticePoints_even_fourCone21, mem_fourPart21Set_iff] at hq; exact hq.1)
    (fun q hq ↦ by
      rw [latticePoints_even_fourCone21, mem_fourPart21Set_iff] at hq
      exact bounceFourEqual_part2_case1 hq.2.1 hq.2.2.1 hq.2.2.2)
    (fun p n ↦ by simp [B, Fin.sum_univ_four, v1, v6, v7, v8]; ring)
  rw [latticePoints_even_fourCone21, Fin.prod_univ_four, Finset.sum_singleton] at h
  simp only [term5, areaFourEqual_def, B, v1, v6, v7, v8, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val] at h; norm_num at h
  exact h

/-- Rational generating-function identity for $H_{2.2}(x, y_1, y_2, y_3, q, t)$. -/
theorem fourGenPart22_mul_denom :
    (1 - x₅ * y₂ ^ 2 * q₅ ^ 2 * t₅ ^ 2) * (1 - x₅ * y₁ * q₅ ^ 3 * t₅ ^ 3) *
      (1 - x₅ * y₃ ^ 3 * q₅ ^ 3 * t₅) * (1 - x₅ * y₁ * y₃ ^ 2 * q₅ * t₅ ^ 4) * fourGenPart22 =
    x₅ ^ 2 * y₁ * y₃ ^ 3 * q₅ ^ 6 * t₅ ^ 4 + x₅ ^ 2 * y₁ * y₃ ^ 4 * q₅ ^ 5 * t₅ ^ 5 := by
  let B : (Fin 4 → ℤ) → ℤ := fun q ↦
    2 * q 1 + q 2 / 2 + q 0 + (3 * q 1 + 3 * (q 2 / 2) + q 3 - 3 * q 0 + 1) / 2
  have t := even_cone_tiled fourCone22 {![2, 1, 0, 3], ![2, 1, 0, 4]}
    (fun j ↦ by fin_cases j <;> simp [fourCone22_gens, v1, v3, v7, v8])
    (by
      ext p; simp only [Set.mem_ofPred, parLatticePoints_fourCone22, Set.mem_insert_iff,
        Set.mem_singleton_iff, Finset.coe_insert, Finset.coe_singleton]
      refine ⟨fun ⟨hp, hev⟩ ↦ ?_, fun hp ↦ ?_⟩
      · rcases hp with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · obtain ⟨m, hm⟩ := hev; simp at hm; omega
        · obtain ⟨m, hm⟩ := hev; simp at hm; omega
      · rcases hp with rfl | rfl <;> exact ⟨by simp, ⟨0, rfl⟩⟩)
  have h := tiled_finset_full_gf fourCone22 ![v1, v3, v7, v8]
    {p ∈ fourCone22.latticePoints | Even (p 2)} {![2, 1, 0, 3], ![2, 1, 0, 4]} B ![2, 3, 1, 4]
    (by simp [fourCone22_gens]) t.1 t.2
    (fun q hq ↦ by rw [latticePoints_even_fourCone22, mem_fourPart22Set_iff] at hq; exact hq.1)
    (fun q hq ↦ by
      rw [latticePoints_even_fourCone22, mem_fourPart22Set_iff] at hq
      rw [bounceFourEqual_part2_case2 hq.2.1 hq.2.2.1 hq.2.2.2.1 hq.2.2.2.2, ceil2])
    (fun p n ↦ by
      simp only [B, Fin.sum_univ_four, Pi.add_apply, Pi.smul_apply, smul_eq_mul, v1, v3, v7, v8,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; omega)
  rw [latticePoints_even_fourCone22, Fin.prod_univ_four,
    sum_finset2 _ ![2, 1, 0, 3] ![2, 1, 0, 4]] at h
  simp only [term5, areaFourEqual_def, B, v1, v3, v7, v8, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val] at h; norm_num at h
  exact h

/-- Rational generating-function identity for $H_{2.3}(x, y_1, y_2, y_3, q, t)$. -/
theorem fourGenPart23_mul_denom :
    (1 - x₅ * y₂ ^ 2 * q₅ ^ 2 * t₅ ^ 2) * (1 - x₅ * q₅ ^ 6) *
      (1 - x₅ * y₁ * q₅ ^ 3 * t₅ ^ 3) * (1 - x₅ * y₃ ^ 3 * q₅ ^ 3 * t₅) * fourGenPart23 =
    x₅ * q₅ ^ 6 + x₅ * y₃ * q₅ ^ 5 * t₅ + x₅ * y₃ ^ 2 * q₅ ^ 4 * t₅ := by
  let B : (Fin 4 → ℤ) → ℤ := fun q ↦ 3 * q 1 + q 2 + (q 3 + 2) / 3
  have t := even_cone_tiled fourCone23 {![1, 0, 0, 0], ![1, 0, 0, 1], ![1, 0, 0, 2]}
    (fun j ↦ by fin_cases j <;> simp [fourCone23_gens, v1, v2, v3, v7])
    (by
      ext p; simp only [Set.mem_ofPred, parLatticePoints_fourCone23, Set.mem_insert_iff,
        Set.mem_singleton_iff, Finset.coe_insert, Finset.coe_singleton]
      refine ⟨fun ⟨hp, hev⟩ ↦ ?_, fun hp ↦ ?_⟩
      · rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · obtain ⟨m, hm⟩ := hev; simp at hm; omega
        · exact Or.inr (Or.inl rfl)
        · obtain ⟨m, hm⟩ := hev; simp at hm; omega
        · exact Or.inr (Or.inr rfl)
        · obtain ⟨m, hm⟩ := hev; simp at hm; omega
      · rcases hp with rfl | rfl | rfl <;> exact ⟨by simp, ⟨0, rfl⟩⟩)
  have h := tiled_finset_full_gf fourCone23 ![v1, v2, v3, v7]
    {p ∈ fourCone23.latticePoints | Even (p 2)} {![1, 0, 0, 0], ![1, 0, 0, 1], ![1, 0, 0, 2]}
    B ![2, 0, 3, 1] (by simp [fourCone23_gens]) t.1 t.2
    (fun q hq ↦ by rw [latticePoints_even_fourCone23, mem_fourPart23Set_iff] at hq; exact hq.1)
    (fun q hq ↦ by
      rw [latticePoints_even_fourCone23, mem_fourPart23Set_iff] at hq
      rw [bounceFourEqual_part2_case3 (mem_fourEqualValidSet_iff.mp hq.1).1
        hq.2.1 hq.2.2.1 hq.2.2.2, ceil3])
    (fun p n ↦ by
      simp only [B, Fin.sum_univ_four, Pi.add_apply, Pi.smul_apply, smul_eq_mul, v1, v2, v3, v7,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; omega)
  rw [latticePoints_even_fourCone23, Fin.prod_univ_four,
    sum_finset3 _ ![1, 0, 0, 0] ![1, 0, 0, 1] ![1, 0, 0, 2]] at h
  simp only [term5, areaFourEqual_def, B, v1, v2, v3, v7, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val] at h; norm_num at h
  exact h

/-- Rational generating-function identity for $H_{3.1}(x, y_1, y_2, y_3, q, t)$. -/
theorem fourGenPart31_mul_denom :
    (1 - x₅ * y₂ ^ 2 * q₅ ^ 2 * t₅ ^ 2) * (1 - x₅ * y₂ ^ 2 * y₃ * q₅ * t₅ ^ 3) *
      (1 - x₅ * y₃ ^ 3 * q₅ ^ 3 * t₅) * (1 - x₅ * y₁ * y₃ ^ 2 * q₅ * t₅ ^ 4) * fourGenPart31 =
    x₅ * y₂ * y₃ * q₅ ^ 3 * t₅ ^ 2 + x₅ * y₂ * y₃ ^ 2 * q₅ ^ 2 * t₅ ^ 3 -
      x₅ ^ 2 * y₂ ^ 3 * y₃ ^ 2 * q₅ ^ 4 * t₅ ^ 5 := by
  let B : (Fin 4 → ℤ) → ℤ := fun q ↦ 4 * q 1 + 2 * q 2 + q 3 - 2 * q 0 + 1
  let wtS : (Fin 4 → ℤ) → R5 := fun p ↦
    MvPolynomial.X 0 ^ (p 1).toNat * MvPolynomial.X 1 ^ (p 2 + 1).toNat *
      MvPolynomial.X 2 ^ (p 3).toNat * MvPolynomial.X 3 ^ (areaFourEqual p).toNat *
      MvPolynomial.X 4 ^ (B p).toNat
  let gens : Fin 4 → Fin 4 → ℤ := ![v1, v6, v7, v8]
  let sBounce : Fin 4 → ℕ := ![2, 3, 1, 4]
  let sWt : Fin 4 → R5 := fun j ↦
    MvPolynomial.X 0 ^ (gens j 1).toNat * MvPolynomial.X 1 ^ (gens j 2).toNat *
      MvPolynomial.X 2 ^ (gens j 3).toNat * MvPolynomial.X 3 ^ (areaFourEqual (gens j)).toNat *
      MvPolynomial.X 4 ^ sBounce j
  have hgens : fourCone31.gens = gens := by simp [fourCone31_gens, gens]
  have hg : ∀ j i, 0 ≤ gens j i := by decide
  have hmain := prod_one_sub_mul_weightedIntPointSeries_fourPart31Set
    (deg := fourDeg) (wt := wtS) (stepDeg := fun j ↦ fourDeg (gens j)) (stepWt := sWt)
    (fun j h0 ↦ by
      have c0 := congrFun h0 0; simp only [fourDeg_zero, Pi.zero_apply] at c0
      have : 0 < gens j 0 := by fin_cases j <;> decide
      omega)
    (fun n ↦ by
      rw [hgens]; ext i; fin_cases i
      change ((![0, 0, -1, 1] : Fin 4 → ℤ) 0 + (∑ j, (n j : ℤ) • gens j) 0).toNat =
        ((![0, 0, -1, 1] : Fin 4 → ℤ) 0).toNat + ∑ j, n j * (gens j 0).toNat
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact toNat_add_sum_smul (by decide) n (fun j ↦ hg j 0))
    (fun n ↦ by
      rw [hgens]
      let p₀ : Fin 4 → ℤ := ![0, 0, -1, 1]
      let m := p₀ + ∑ j, (n j : ℤ) • gens j
      have hm1 : (m 1).toNat = (p₀ 1).toNat + ∑ j, n j * (gens j 1).toNat :=
        toNat_add_sum_smul (by decide) n (fun j ↦ hg j 1)
      have hm2 : (m 2 + 1).toNat = (p₀ 2 + 1).toNat + ∑ j, n j * (gens j 2).toNat := by
        have heq : m 2 + 1 = (p₀ 2 + 1) + ∑ j, (n j : ℤ) * gens j 2 := by
          simp only [m, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [heq]; exact toNat_add_sum_smul (by decide) n (fun j ↦ hg j 2)
      have hm3 : (m 3).toNat = (p₀ 3).toNat + ∑ j, n j * (gens j 3).toNat :=
        toNat_add_sum_smul (by decide) n (fun j ↦ hg j 3)
      have ha : (areaFourEqual m).toNat =
          (areaFourEqual p₀).toNat + ∑ j, n j * (areaFourEqual (gens j)).toNat := by
        rw [areaFourEqual_add_sum]
        exact toNat_add_sum_smul (by decide) n (by decide)
      have hb : (B m).toNat = (B p₀).toNat + ∑ j, n j * sBounce j := by
        have hlin : B m = B p₀ + ∑ j, (n j : ℤ) * (sBounce j : ℤ) := by
          simp only [B, m, p₀, gens, sBounce, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            Fin.sum_univ_four, v1, v6, v7, v8, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val]
          ring
        rw [hlin]; simpa using toNat_add_sum_smul (by decide : (0 : ℤ) ≤ B p₀)
          n (fun j ↦ Nat.cast_nonneg _)
      dsimp only [wtS, sWt]; change _ = wtS p₀ * _
      dsimp only [wtS]; rw [hm1, hm2, hm3, ha, hb]
      simp only [pow_add, mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum,
        mul_comm _ (n _)]; ring)
  have hwtS_eq : weightedIntPointSeries fourPart31Set fourDeg wtS =
      MvPowerSeries.C (MvPolynomial.X 1) *
        weightedIntPointSeries fourPart31Set fourDeg fourFullWeight := by
    have hfin := hasFiniteDegFibers_fourEqualValidSet.subset
      (fun _ hp ↦ (mem_fourPart31Set_iff.mp hp).1)
    apply MvPowerSeries.ext; intro e
    rw [MvPowerSeries.coeff_C_mul, coeff_weightedIntPointSeries_finsupp wtS hfin e,
      coeff_weightedIntPointSeries_finsupp fourFullWeight hfin e, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp31 := ((Set.Finite.mem_toFinset _).mp hp).1
    rw [mem_fourPart31Set_iff] at hp31
    have hb2 : 0 ≤ p 2 := (mem_fourEqualValidSet_iff.mp hp31.1).2.2.1
    have hto2 : (p 2 + 1).toNat = (p 2).toNat + 1 := by omega
    have hBp : bounceFourEqual (p 0) (p 1) (p 2) (p 3) = B p :=
      bounceFourEqual_part3_case1 hp31.2.1 hp31.2.2.1 hp31.2.2.2
    dsimp only [wtS]; rw [fourFullWeight_def, hBp, hto2, pow_succ]; ring
  have hf (j : Fin 4) : mvPowerSeriesFinOneEquiv R5
      (1 - MvPowerSeries.C (sWt j) * MvPowerSeries.monomial (toExp (fourDeg (gens j))) 1) =
      1 - term5 (gens j) (areaFourEqual (gens j)).toNat (sBounce j) := by
    rw [map_sub, map_one, equiv_C_wt_monomial_eq_term5]
  have hp0 : mvPowerSeriesFinOneEquiv R5
      (MvPowerSeries.C (wtS ![0, 0, -1, 1]) *
        MvPowerSeries.monomial (toExp (fourDeg ![0, 0, -1, 1])) 1) = y₃ * q₅ := by
    have h0 : toExp (fourDeg ![0, 0, -1, 1]) = Finsupp.single (0 : Fin 1) 0 := by
      apply DFunLike.ext; intro i; fin_cases i; simp [toExp_apply]
    have hw0 : wtS ![0, 0, -1, 1] = MvPolynomial.X 2 * MvPolynomial.X 3 := by
      dsimp only [wtS, areaFourEqual, B]; norm_num
    rw [map_mul, mvPowerSeriesFinOneEquiv_C, h0, mvPowerSeriesFinOneEquiv_monomial,
      ← PowerSeries.X_pow_eq, pow_zero, mul_one, hw0, map_mul]
  rw [hwtS_eq] at hmain
  have h' := congrArg (mvPowerSeriesFinOneEquiv R5) hmain
  rw [map_mul (mvPowerSeriesFinOneEquiv R5), map_mul (mvPowerSeriesFinOneEquiv R5), map_prod,
    Fin.prod_univ_four, mvPowerSeriesFinOneEquiv_C, hf 0, hf 1, hf 2, hf 3,
    map_mul (mvPowerSeriesFinOneEquiv R5), map_sub, map_one,
    map_mul (mvPowerSeriesFinOneEquiv R5), hf 0, hf 1, hp0] at h'
  simp only [gens, sBounce, term5, areaFourEqual_def, v1, v6, v7, v8, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val] at h'
  norm_num at h'
  change _ * (y₂ * fourGenPart31) = _ at h'
  have hmul : y₂ * ((1 - x₅ * y₂ ^ 2 * q₅ ^ 2 * t₅ ^ 2) * (1 - x₅ * y₂ ^ 2 * y₃ * q₅ * t₅ ^ 3) *
      (1 - x₅ * y₃ ^ 3 * q₅ ^ 3 * t₅) * (1 - x₅ * y₁ * y₃ ^ 2 * q₅ * t₅ ^ 4) * fourGenPart31) =
    y₂ * (x₅ * y₂ * y₃ * q₅ ^ 3 * t₅ ^ 2 + x₅ * y₂ * y₃ ^ 2 * q₅ ^ 2 * t₅ ^ 3 -
      x₅ ^ 2 * y₂ ^ 3 * y₃ ^ 2 * q₅ ^ 4 * t₅ ^ 5) := by linear_combination h'
  apply PowerSeries.ext; intro n
  have hn := congrArg (PowerSeries.coeff n) hmul
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul] at hn
  exact MvPolynomial.isRegular_X.left hn

/-- Rational generating-function identity for $H_{3.2}(x, y_1, y_2, y_3, q, t)$. -/
theorem fourGenPart32_mul_denom :
    (1 - x₅ * y₂ ^ 2 * q₅ ^ 2 * t₅ ^ 2) * (1 - x₅ * y₁ * q₅ ^ 3 * t₅ ^ 3) *
      (1 - x₅ * y₃ ^ 3 * q₅ ^ 3 * t₅) * (1 - x₅ * y₁ * y₃ ^ 2 * q₅ * t₅ ^ 4) * fourGenPart32 =
    x₅ ^ 2 * y₁ * y₂ * y₃ * q₅ ^ 6 * t₅ ^ 5 + x₅ ^ 2 * y₁ * y₂ * y₃ ^ 2 * q₅ ^ 5 * t₅ ^ 6 := by
  let B : (Fin 4 → ℤ) → ℤ := fun q ↦
    2 * q 1 + (q 2 + 1) / 2 + q 0 + (3 * q 1 + 3 * ((q 2 + 1) / 2) + q 3 - 3 * q 0) / 2
  have t := odd_cone_tiled fourCone32 {![2, 1, 1, 1], ![2, 1, 1, 2]}
    (fun j ↦ by fin_cases j <;> simp [fourCone32_gens, v1, v3, v7, v8])
    (by
      ext p; simp only [Set.mem_ofPred, parLatticePoints_fourCone32, Set.mem_insert_iff,
        Set.mem_singleton_iff, Finset.coe_insert, Finset.coe_singleton]
      refine ⟨fun ⟨hp, hodd⟩ ↦ ?_, fun hp ↦ ?_⟩
      · rcases hp with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · obtain ⟨m, hm⟩ := hodd; simp at hm; omega
        · obtain ⟨m, hm⟩ := hodd; simp at hm; omega
      · rcases hp with rfl | rfl <;> exact ⟨by simp, ⟨0, rfl⟩⟩)
  have h := tiled_finset_full_gf fourCone32 ![v1, v3, v7, v8]
    {p ∈ fourCone32.latticePoints | Odd (p 2)} {![2, 1, 1, 1], ![2, 1, 1, 2]} B ![2, 3, 1, 4]
    (by simp [fourCone32_gens]) t.1 t.2
    (fun q hq ↦ by rw [latticePoints_odd_fourCone32, mem_fourPart32Set_iff] at hq; exact hq.1)
    (fun q hq ↦ by
      rw [latticePoints_odd_fourCone32, mem_fourPart32Set_iff] at hq
      rw [bounceFourEqual_part3_case2 hq.2.1 hq.2.2.1 hq.2.2.2.1 hq.2.2.2.2, ceil2]
      dsimp [B]; omega)
    (fun p n ↦ by
      simp only [B, Fin.sum_univ_four, Pi.add_apply, Pi.smul_apply, smul_eq_mul, v1, v3, v7, v8,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; omega)
  rw [latticePoints_odd_fourCone32, Fin.prod_univ_four,
    sum_finset2 _ ![2, 1, 1, 1] ![2, 1, 1, 2]] at h
  simp only [term5, areaFourEqual_def, B, v1, v3, v7, v8, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val] at h; norm_num at h
  exact h

/-- Rational generating-function identity for $H_{3.3}(x, y_1, y_2, y_3, q, t)$. -/
theorem fourGenPart33_mul_denom :
    (1 - x₅ * y₂ ^ 2 * q₅ ^ 2 * t₅ ^ 2) * (1 - x₅ * q₅ ^ 6) *
      (1 - x₅ * y₁ * q₅ ^ 3 * t₅ ^ 3) * (1 - x₅ * y₃ ^ 3 * q₅ ^ 3 * t₅) * fourGenPart33 =
    x₅ * y₂ * q₅ ^ 4 * t₅ ^ 2 + x₅ ^ 2 * y₂ * y₃ * q₅ ^ 9 * t₅ ^ 2 +
      x₅ ^ 2 * y₂ * y₃ ^ 2 * q₅ ^ 8 * t₅ ^ 3 := by
  let B : (Fin 4 → ℤ) → ℤ := fun q ↦ 3 * q 1 + q 2 + 1 + (q 3 + 1) / 3
  have t := odd_cone_tiled fourCone33 {![1, 0, 1, 0], ![2, 0, 1, 1], ![2, 0, 1, 2]}
    (fun j ↦ by fin_cases j <;> simp [fourCone33_gens, v1, v2, v3, v7])
    (by
      ext p; simp only [Set.mem_ofPred, parLatticePoints_fourCone33, Set.mem_insert_iff,
        Set.mem_singleton_iff, Finset.coe_insert, Finset.coe_singleton]
      refine ⟨fun ⟨hp, hodd⟩ ↦ ?_, fun hp ↦ ?_⟩
      · rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
        · obtain ⟨m, hm⟩ := hodd; simp at hm; omega
        · exact Or.inl rfl
        · obtain ⟨m, hm⟩ := hodd; simp at hm; omega
        · exact Or.inr (Or.inl rfl)
        · obtain ⟨m, hm⟩ := hodd; simp at hm; omega
        · exact Or.inr (Or.inr rfl)
      · rcases hp with rfl | rfl | rfl <;> exact ⟨by simp, ⟨0, rfl⟩⟩)
  have h := tiled_finset_full_gf fourCone33 ![v1, v2, v3, v7]
    {p ∈ fourCone33.latticePoints | Odd (p 2)} {![1, 0, 1, 0], ![2, 0, 1, 1], ![2, 0, 1, 2]}
    B ![2, 0, 3, 1] (by simp [fourCone33_gens]) t.1 t.2
    (fun q hq ↦ by rw [latticePoints_odd_fourCone33, mem_fourPart33Set_iff] at hq; exact hq.1)
    (fun q hq ↦ by
      rw [latticePoints_odd_fourCone33, mem_fourPart33Set_iff] at hq
      rw [bounceFourEqual_part3_case3 (mem_fourEqualValidSet_iff.mp hq.1).1
        hq.2.1 hq.2.2.1 hq.2.2.2, ceil3]
      dsimp [B]; omega)
    (fun p n ↦ by
      simp only [B, Fin.sum_univ_four, Pi.add_apply, Pi.smul_apply, smul_eq_mul, v1, v2, v3, v7,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; omega)
  rw [latticePoints_odd_fourCone33, Fin.prod_univ_four,
    sum_finset3 _ ![1, 0, 1, 0] ![2, 0, 1, 1] ![2, 0, 1, 2]] at h
  simp only [term5, areaFourEqual_def, B, v1, v2, v3, v7, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val] at h; norm_num at h
  exact h

end SubcaseGeneratingFunctions

/-! ### 3. Theorem 4.1 (`\label{thm:kkkk}`) and $q,t$-symmetry of $C_{(k, k, k, k)}(q, t)$ -/

section Theorem41AndSymmetry

local notation "PS2" => PowerSeries (MvPolynomial (Fin 2) ℤ)
local notation "x₂" => (PowerSeries.X : PS2)
local notation "q₂" => (PowerSeries.C (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) : PS2)
local notation "t₂" => (PowerSeries.C (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ) : PS2)

private def polyN {A : Type*} [CommRing A] (X Q T : A) : A :=
  1 +
    (Q ^ 5 * T + Q * T ^ 5 + Q ^ 4 * T ^ 2 + Q ^ 2 * T ^ 4 + Q ^ 4 * T + Q * T ^ 4 +
      Q ^ 3 * T ^ 2 + Q ^ 2 * T ^ 3 + Q ^ 3 * T ^ 3) * X +
    (-Q ^ 7 * T ^ 3 - Q ^ 3 * T ^ 7 + Q ^ 6 * T ^ 5 + Q ^ 5 * T ^ 6 - Q ^ 6 * T ^ 4 -
      Q ^ 4 * T ^ 6 - Q ^ 5 * T ^ 5 - Q ^ 5 * T ^ 4 - Q ^ 4 * T ^ 5) * X ^ 2 -
    (Q ^ 8 * T ^ 8 + Q ^ 9 * T ^ 6 + Q ^ 6 * T ^ 9 + Q ^ 8 * T ^ 7 + Q ^ 7 * T ^ 8) * X ^ 3

/-- Five-factor denominator $(1 - q^3 t x)(1 - q t^3 x)(1 - q^2 t^2 x)(1 - q^6 x)(1 - t^6 x)$ of
Theorem 4.1 in `PowerSeries (MvPolynomial (Fin 2) ℤ)`. -/
noncomputable def fourEqualDenom : PowerSeries (MvPolynomial (Fin 2) ℤ) :=
  (1 - q₂ ^ 3 * t₂ * x₂) * (1 - q₂ * t₂ ^ 3 * x₂) * (1 - q₂ ^ 2 * t₂ ^ 2 * x₂) *
    (1 - q₂ ^ 6 * x₂) * (1 - t₂ ^ 6 * x₂)

theorem fourEqualDenom_def :
    fourEqualDenom =
      (1 - q₂ ^ 3 * t₂ * x₂) * (1 - q₂ * t₂ ^ 3 * x₂) * (1 - q₂ ^ 2 * t₂ ^ 2 * x₂) *
        (1 - q₂ ^ 6 * x₂) * (1 - t₂ ^ 6 * x₂) := by rfl

/-- Numerator polynomial $N(x, q, t)$ of Theorem 4.1 in `PowerSeries (MvPolynomial (Fin 2) ℤ)`. -/
noncomputable def fourEqualNumerator : PowerSeries (MvPolynomial (Fin 2) ℤ) :=
  1 +
    (q₂ ^ 5 * t₂ + q₂ * t₂ ^ 5 + q₂ ^ 4 * t₂ ^ 2 + q₂ ^ 2 * t₂ ^ 4 + q₂ ^ 4 * t₂ +
      q₂ * t₂ ^ 4 + q₂ ^ 3 * t₂ ^ 2 + q₂ ^ 2 * t₂ ^ 3 + q₂ ^ 3 * t₂ ^ 3) * x₂ +
    (-q₂ ^ 7 * t₂ ^ 3 - q₂ ^ 3 * t₂ ^ 7 + q₂ ^ 6 * t₂ ^ 5 + q₂ ^ 5 * t₂ ^ 6 -
      q₂ ^ 6 * t₂ ^ 4 - q₂ ^ 4 * t₂ ^ 6 - q₂ ^ 5 * t₂ ^ 5 - q₂ ^ 5 * t₂ ^ 4 -
      q₂ ^ 4 * t₂ ^ 5) * x₂ ^ 2 -
    (q₂ ^ 8 * t₂ ^ 8 + q₂ ^ 9 * t₂ ^ 6 + q₂ ^ 6 * t₂ ^ 9 + q₂ ^ 8 * t₂ ^ 7 +
      q₂ ^ 7 * t₂ ^ 8) * x₂ ^ 3

theorem fourEqualNumerator_def :
    fourEqualNumerator =
      1 +
        (q₂ ^ 5 * t₂ + q₂ * t₂ ^ 5 + q₂ ^ 4 * t₂ ^ 2 + q₂ ^ 2 * t₂ ^ 4 + q₂ ^ 4 * t₂ +
          q₂ * t₂ ^ 4 + q₂ ^ 3 * t₂ ^ 2 + q₂ ^ 2 * t₂ ^ 3 + q₂ ^ 3 * t₂ ^ 3) * x₂ +
        (-q₂ ^ 7 * t₂ ^ 3 - q₂ ^ 3 * t₂ ^ 7 + q₂ ^ 6 * t₂ ^ 5 + q₂ ^ 5 * t₂ ^ 6 -
          q₂ ^ 6 * t₂ ^ 4 - q₂ ^ 4 * t₂ ^ 6 - q₂ ^ 5 * t₂ ^ 5 - q₂ ^ 5 * t₂ ^ 4 -
          q₂ ^ 4 * t₂ ^ 5) * x₂ ^ 2 -
        (q₂ ^ 8 * t₂ ^ 8 + q₂ ^ 9 * t₂ ^ 6 + q₂ ^ 6 * t₂ ^ 9 + q₂ ^ 8 * t₂ ^ 7 +
          q₂ ^ 7 * t₂ ^ 8) * x₂ ^ 3 := by rfl

private lemma fourEqualNumerator_eq_polyN : fourEqualNumerator = polyN x₂ q₂ t₂ := by rfl

private lemma cleared_thm41_of_subcases (A : Type) [CommRing A] (X Q T : A)
    (g11 g12 g21 g22 g23 g31 g32 g33 : A)
    (h11 : (1 - X * Q ^ 2 * T ^ 2) * (1 - X * Q * T ^ 5) * (1 - X * Q * T ^ 3) *
      (1 - X * Q * T ^ 4) * (1 - X * T ^ 6) * g11 = 1 - X ^ 2 * Q ^ 2 * T ^ 8)
    (h12 : (1 - X * Q ^ 2 * T ^ 2) * (1 - X * Q ^ 3 * T ^ 3) * (1 - X * Q * T ^ 5) *
      (1 - X * Q * T ^ 4) * g12 = X * Q ^ 3 * T ^ 3 + X * Q ^ 2 * T ^ 4)
    (h21 : (1 - X * Q ^ 2 * T ^ 2) * (1 - X * Q * T ^ 3) * (1 - X * Q ^ 3 * T) *
      (1 - X * Q * T ^ 4) * g21 = X * Q ^ 3 * T)
    (h22 : (1 - X * Q ^ 2 * T ^ 2) * (1 - X * Q ^ 3 * T ^ 3) * (1 - X * Q ^ 3 * T) *
      (1 - X * Q * T ^ 4) * g22 = X ^ 2 * Q ^ 6 * T ^ 4 + X ^ 2 * Q ^ 5 * T ^ 5)
    (h23 : (1 - X * Q ^ 2 * T ^ 2) * (1 - X * Q ^ 6) * (1 - X * Q ^ 3 * T ^ 3) *
      (1 - X * Q ^ 3 * T) * g23 = X * Q ^ 6 + X * Q ^ 5 * T + X * Q ^ 4 * T)
    (h31 : (1 - X * Q ^ 2 * T ^ 2) * (1 - X * Q * T ^ 3) * (1 - X * Q ^ 3 * T) *
      (1 - X * Q * T ^ 4) * g31 =
      X * Q ^ 3 * T ^ 2 + X * Q ^ 2 * T ^ 3 - X ^ 2 * Q ^ 4 * T ^ 5)
    (h32 : (1 - X * Q ^ 2 * T ^ 2) * (1 - X * Q ^ 3 * T ^ 3) * (1 - X * Q ^ 3 * T) *
      (1 - X * Q * T ^ 4) * g32 = X ^ 2 * Q ^ 6 * T ^ 5 + X ^ 2 * Q ^ 5 * T ^ 6)
    (h33 : (1 - X * Q ^ 2 * T ^ 2) * (1 - X * Q ^ 6) * (1 - X * Q ^ 3 * T ^ 3) *
      (1 - X * Q ^ 3 * T) * g33 =
      X * Q ^ 4 * T ^ 2 + X ^ 2 * Q ^ 9 * T ^ 2 + X ^ 2 * Q ^ 8 * T ^ 3) :
    ((1 - X * Q * T ^ 5) * (1 - X * Q * T ^ 4) * (1 - X * Q ^ 3 * T ^ 3)) *
      (((1 - Q ^ 3 * T * X) * (1 - Q * T ^ 3 * X) * (1 - Q ^ 2 * T ^ 2 * X) *
          (1 - Q ^ 6 * X) * (1 - T ^ 6 * X)) *
        (g11 + g12 + g21 + g22 + g23 + g31 + g32 + g33)) =
    ((1 - X * Q * T ^ 5) * (1 - X * Q * T ^ 4) * (1 - X * Q ^ 3 * T ^ 3)) * polyN X Q T := by
  dsimp only [polyN]
  linear_combination
    (1 - X * Q ^ 6) * (1 - X * Q ^ 3 * T ^ 3) * (1 - X * Q ^ 3 * T) * h11 +
    (1 - X * Q ^ 6) * (1 - X * T ^ 6) * (1 - X * Q * T ^ 3) * (1 - X * Q ^ 3 * T) * h12 +
    (1 - X * Q ^ 6) * (1 - X * Q ^ 3 * T ^ 3) * (1 - X * Q * T ^ 5) * (1 - X * T ^ 6) * h21 +
    (1 - X * Q ^ 6) * (1 - X * Q * T ^ 5) * (1 - X * T ^ 6) * (1 - X * Q * T ^ 3) * h22 +
    (1 - X * Q * T ^ 5) * (1 - X * T ^ 6) * (1 - X * Q * T ^ 3) * (1 - X * Q * T ^ 4) * h23 +
    (1 - X * Q ^ 6) * (1 - X * Q ^ 3 * T ^ 3) * (1 - X * Q * T ^ 5) * (1 - X * T ^ 6) * h31 +
    (1 - X * Q ^ 6) * (1 - X * Q * T ^ 5) * (1 - X * T ^ 6) * (1 - X * Q * T ^ 3) * h32 +
    (1 - X * Q * T ^ 5) * (1 - X * T ^ 6) * (1 - X * Q * T ^ 3) * (1 - X * Q * T ^ 4) * h33

/-- **Theorem 4.1 (denominator-cleared form)**:
`fourEqualDenom * fourEqualGenSeries = fourEqualNumerator`. -/
theorem thm_kkkk_mul_denom : fourEqualDenom * fourEqualGenSeries = fourEqualNumerator := by
  have hy0 : PowerSeries.map fourEvalYOne (PowerSeries.C (MvPolynomial.X 0)) = 1 := by
    rw [PowerSeries.map_C]; simp [fourEvalYOne_def]
  have hy1 : PowerSeries.map fourEvalYOne (PowerSeries.C (MvPolynomial.X 1)) = 1 := by
    rw [PowerSeries.map_C]; simp [fourEvalYOne_def]
  have hy2 : PowerSeries.map fourEvalYOne (PowerSeries.C (MvPolynomial.X 2)) = 1 := by
    rw [PowerSeries.map_C]; simp [fourEvalYOne_def]
  have hq : PowerSeries.map fourEvalYOne (PowerSeries.C (MvPolynomial.X 3)) = q₂ := by
    rw [PowerSeries.map_C]; simp [fourEvalYOne_def]
  have ht : PowerSeries.map fourEvalYOne (PowerSeries.C (MvPolynomial.X 4)) = t₂ := by
    rw [PowerSeries.map_C]; simp [fourEvalYOne_def]
  have m11 := congrArg (PowerSeries.map fourEvalYOne) fourGenPart11_mul_denom
  have m12 := congrArg (PowerSeries.map fourEvalYOne) fourGenPart12_mul_denom
  have m21 := congrArg (PowerSeries.map fourEvalYOne) fourGenPart21_mul_denom
  have m22 := congrArg (PowerSeries.map fourEvalYOne) fourGenPart22_mul_denom
  have m23 := congrArg (PowerSeries.map fourEvalYOne) fourGenPart23_mul_denom
  have m31 := congrArg (PowerSeries.map fourEvalYOne) fourGenPart31_mul_denom
  have m32 := congrArg (PowerSeries.map fourEvalYOne) fourGenPart32_mul_denom
  have m33 := congrArg (PowerSeries.map fourEvalYOne) fourGenPart33_mul_denom
  simp only [map_mul, map_add, map_sub, map_pow, map_one, PowerSeries.map_X,
    hy0, hy1, hy2, hq, ht, one_pow, mul_one] at m11 m12 m21 m22 m23 m31 m32 m33
  have hsum : fourEqualGenSeries =
      PowerSeries.map fourEvalYOne fourGenPart11 + PowerSeries.map fourEvalYOne fourGenPart12 +
      PowerSeries.map fourEvalYOne fourGenPart21 + PowerSeries.map fourEvalYOne fourGenPart22 +
      PowerSeries.map fourEvalYOne fourGenPart23 + PowerSeries.map fourEvalYOne fourGenPart31 +
      PowerSeries.map fourEvalYOne fourGenPart32 +
      PowerSeries.map fourEvalYOne fourGenPart33 := by
    rw [← map_fourEvalYOne_fourFullGenSeries, fourFullGenSeries_eq_sum_subcases]
    simp only [map_add]
  have hcomb := cleared_thm41_of_subcases PS2 x₂ q₂ t₂ _ _ _ _ _ _ _ _
    m11 m12 m21 m22 m23 m31 m32 m33
  rw [← hsum, ← fourEqualDenom_def, ← fourEqualNumerator_eq_polyN] at hcomb
  have hextra : IsUnit
      ((1 - x₂ * q₂ * t₂ ^ 5) * (1 - x₂ * q₂ * t₂ ^ 4) * (1 - x₂ * q₂ ^ 3 * t₂ ^ 3)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp only [map_mul, map_sub, map_one, PowerSeries.constantCoeff_X,
      zero_mul, sub_zero, mul_one]
    exact isUnit_one
  exact hextra.mul_left_cancel hcomb

/-- `fourEqualDenom` is a unit in `PowerSeries (MvPolynomial (Fin 2) ℤ)`. -/
theorem isUnit_fourEqualDenom : IsUnit fourEqualDenom := by
  rw [PowerSeries.isUnit_iff_constantCoeff, fourEqualDenom_def]
  simp only [map_mul, map_sub, map_one, PowerSeries.constantCoeff_X, mul_zero, sub_zero, mul_one]
  exact isUnit_one

/-- Unit wrapper for `fourEqualDenom` in `(PowerSeries (MvPolynomial (Fin 2) ℤ))ˣ`. -/
noncomputable def fourEqualDenomUnit : (PowerSeries (MvPolynomial (Fin 2) ℤ))ˣ :=
  isUnit_fourEqualDenom.unit

theorem fourEqualDenomUnit_def : fourEqualDenomUnit = isUnit_fourEqualDenom.unit := by rfl

/-- **Theorem 4.1 (rational unit-inverse form)**:
`fourEqualGenSeries = ↑fourEqualDenomUnit⁻¹ * fourEqualNumerator`. -/
theorem thm_kkkk_eq : fourEqualGenSeries = ↑fourEqualDenomUnit⁻¹ * fourEqualNumerator := by
  apply isUnit_fourEqualDenom.mul_left_cancel
  have hinv : fourEqualDenom * ↑fourEqualDenomUnit⁻¹ = 1 := isUnit_fourEqualDenom.mul_val_inv
  rw [thm_kkkk_mul_denom, ← mul_assoc, hinv, one_mul]

/-- Polynomial $q,t$-symmetry of $C_{(k, k, k, k)}(X_0, X_1)$ for all $k \in \mathbb{N}$. -/
theorem refinedQtCatalanPoly_fourEqual_symm (k : ℕ) :
    MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (refinedQtCatalanPoly ![k, k, k, k]) =
      refinedQtCatalanPoly ![k, k, k, k] := by
  rw [refinedQtCatalanPoly_symm_iff_int]
  let sw : MvPolynomial (Fin 2) ℤ →+* MvPolynomial (Fin 2) ℤ :=
    (MvPolynomial.renameEquiv ℤ (Equiv.swap (0 : Fin 2) 1)).toRingHom
  have hsw0 : sw (MvPolynomial.X 0) = MvPolynomial.X 1 := by simp [sw, MvPolynomial.rename_X]
  have hsw1 : sw (MvPolynomial.X 1) = MvPolynomial.X 0 := by simp [sw, MvPolynomial.rename_X]
  have hden : PowerSeries.map sw fourEqualDenom = fourEqualDenom := by
    have halg (A : Type) [CommRing A] (X Q T : A) :
        (1 - T ^ 3 * Q * X) * (1 - T * Q ^ 3 * X) * (1 - T ^ 2 * Q ^ 2 * X) *
          (1 - T ^ 6 * X) * (1 - Q ^ 6 * X) =
        (1 - Q ^ 3 * T * X) * (1 - Q * T ^ 3 * X) * (1 - Q ^ 2 * T ^ 2 * X) *
          (1 - Q ^ 6 * X) * (1 - T ^ 6 * X) := by ring
    rw [fourEqualDenom_def]
    simp only [map_mul, map_sub, map_one, map_pow, PowerSeries.map_X, PowerSeries.map_C,
      hsw0, hsw1]
    exact halg PS2 _ _ _
  have hnum : PowerSeries.map sw fourEqualNumerator = fourEqualNumerator := by
    have halg (A : Type) [CommRing A] (X Q T : A) : polyN X T Q = polyN X Q T := by
      dsimp only [polyN]; ring
    rw [fourEqualNumerator_eq_polyN]
    dsimp only [polyN]
    simp only [map_add, map_sub, map_neg, map_mul, map_one, map_pow, PowerSeries.map_X,
      PowerSeries.map_C, hsw0, hsw1]
    exact halg PS2 x₂ q₂ t₂
  have hmul := congrArg (PowerSeries.map sw) thm_kkkk_mul_denom
  rw [map_mul, hden, hnum, ← thm_kkkk_mul_denom] at hmul
  have hcoeff := congrArg (PowerSeries.coeff k) (isUnit_fourEqualDenom.mul_left_cancel hmul)
  rw [PowerSeries.coeff_map, coeff_fourEqualGenSeries, refinedQtCatalan_def, map_sum] at hcoeff
  rw [refinedQtCatalan_def, refinedQtCatalan_def, ← hcoeff]
  exact Finset.sum_congr rfl fun D _ ↦ by simp [hsw0, hsw1]

/-- Commutative-semiring $q,t$-symmetry $C_{(k, k, k, k)}(q, t) = C_{(k, k, k, k)}(t, q)$ for all
$k \in \mathbb{N}$. -/
theorem refinedQtCatalan_fourEqual_symm {R : Type*} [CommSemiring R] (k : ℕ) (q t : R) :
    refinedQtCatalan ![k, k, k, k] q t = refinedQtCatalan ![k, k, k, k] t q :=
  refinedQtCatalan_symm_of_poly_symm (refinedQtCatalanPoly_fourEqual_symm k) q t

/-- Polynomial $q,t$-symmetry of `partitionQtCatalanPoly (List.replicate 4 k)` for all
$k \in \mathbb{N}$. -/
theorem partitionQtCatalanPoly_replicate_four_symm (k : ℕ) :
    MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1)
        (partitionQtCatalanPoly (List.replicate 4 k)) =
      partitionQtCatalanPoly (List.replicate 4 k) := by
  have hk : (fun _ : Fin 4 ↦ k) = ![k, k, k, k] := by ext i; fin_cases i <;> rfl
  rw [partitionQtCatalanPoly_replicate, hk]
  exact refinedQtCatalanPoly_fourEqual_symm k

/-- Partition $q,t$-symmetry $C_{(k, k, k, k)}(q, t) = C_{(k, k, k, k)}(t, q)$ for
`List.replicate 4 k` over any commutative semiring `R`. -/
theorem partitionQtCatalan_replicate_four_symm {R : Type*} [CommSemiring R] (k : ℕ) (q t : R) :
    partitionQtCatalan (List.replicate 4 k) q t =
      partitionQtCatalan (List.replicate 4 k) t q :=
  partitionQtCatalan_symm_of_poly_symm (partitionQtCatalanPoly_replicate_four_symm k) q t

end Theorem41AndSymmetry

end Papers.arxiv_2407_21226
