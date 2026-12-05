/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Pokora, "On Poincaré polynomials for
   plane curves with quasi‐homogeneous singularities", arXiv:2412.08436,
   https://arxiv.org/abs/2412.08436, DOI: https://doi.org/10.1112/blms.70112. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_08436.GlobalInvariants
public import Mathlib.Algebra.Polynomial.Splits

import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Basic Definitions, Weak Combinatorics, and du Plessis--Wall Freeness Criterion

Formalization of Sections 1 and 2 of Piotr Pokora, *"On Poincaré polynomials for plane curves with
quasi-homogeneous singularities"* (`arXiv:2412.08436`, Bull. London Math. Soc. 2025):
1. Smooth plane curves (`IsSmoothPlaneCurve`), reduced plane curve arrangements
   (`IsCurveArrangement`), point multiplicities (`pointMult`), weak combinatorics
   $W(C) = \{k_1, \dots, k_l; n_2, \dots, n_t\}$ (`degCount`, `singCount`,
   `SameWeakCombinatorics`), ordinary and quasi-homogeneous singularities
   (`HasOnlyOrdinarySingularities`, `HasOnlyOrdinaryQuasiHomogeneousSingularities`), and the
   combinatorial Bézout identity;
2. Numerical Terao's Conjecture (`NumericalTeraosConjecture`, Conjecture 1.1), the reduced
   Poincaré polynomial $\pi_0(\mathcal{L}; t)$ (Definition 1.2), the combinatorial Poincaré
   polynomial $\mathfrak{P}(\mathcal{CL}; t)$ (Definition 1.4), and the general curve Poincaré
   polynomial $\mathfrak{P}(C; t)$ (Section 3 Remark);
3. Section 2 definitions and the du Plessis--Wall freeness criterion (`duPlessisWall_theorem` and
   `duPlessisWall_mdr_theorem`, Theorem 2.5 / `\ref{dddp}`).

## Main declarations
- `Papers.«arxiv-2412.08436».IsSmoothPlaneCurve`, `IsCurveArrangement`, `arrangementPoly`,
  `pointMult`, `singCount`, `degCount`, `SameWeakCombinatorics`,
  `HasOnlyOrdinarySingularities`, `HasOnlyOrdinaryQuasiHomogeneousSingularities`
- `Papers.«arxiv-2412.08436».sum_choose_two_singCount_eq`
- `Papers.«arxiv-2412.08436».NumericalTeraosConjecture`
- `Papers.«arxiv-2412.08436».reducedPoincarePoly`, `combinatorialPoincarePoly`,
  `curvePoincarePoly`, `curvePoincarePoly_eq_mul_of_isFreePlaneCurve`,
  `curvePoincarePoly_splits_of_isFreePlaneCurve`
- `Papers.«arxiv-2412.08436».duPlessisWall_theorem`, `duPlessisWall_mdr_theorem`

## Source correspondence
- Section 1 (`source.tex`, lines 82--148): `IsSmoothPlaneCurve`, `IsCurveArrangement`,
  `degCount`, `singCount`, `SameWeakCombinatorics`, `NumericalTeraosConjecture` (Conjecture 1.1),
  `reducedPoincarePoly` (Definition 1.2), `combinatorialPoincarePoly` (Definition 1.4).
- Section 2 (`source.tex`, lines 149--196): `totalTjurinaNumber`, `mdr`, `IsFreePlaneCurve`,
  `planeCurveExponents`, and `duPlessisWall_theorem` (Theorem `\ref{dddp}`).
- Section 3 (`source.tex`, lines 327--333): `curvePoincarePoly` and splitting for free curves.

## Formalization notes
- Theorem `\ref{dddp}` (`source.tex`, lines 188--196) states `(d-1)^2 - d_1(d - d_1 - 1) = τ(C)` iff
  `C` is free without explicitly stating `d_1 = mdr(f)` in the hypothesis (only in the conclusion).
  See `Papers/arxiv-2412.08436/README.md` (`## Formalization Notes`) for a concrete 7-line
  counterexample with `mdr(f) = 2`, `τ(C) = 27`, and `d_1 = 3`, and `duPlessisWall_theorem` /
  `duPlessisWall_mdr_theorem` for the sharp statements.
-/

@[expose] public section

universe u v

namespace Papers.arxiv_2412_08436

open Finset MvPolynomial
open TauCeti (analyticGerms)
open scoped BigOperators MvPowerSeries

/-- Abbreviation for the projective plane `ℙ²(ℂ) = Projectivization ℂ (Fin 3 → ℂ)`. -/
abbrev ProjPlane := Projectivization ℂ (Fin 3 → ℂ)

/-- Abbreviation for the homogeneous coordinate ring `ℂ[X₀, X₁, X₂]` of `ℙ²(ℂ)`. -/
abbrev PlanePoly := MvPolynomial (Fin 3) ℂ

/-! ### 1. Smooth plane curves and curve arrangements -/

section Arrangements

/-- A ternary polynomial `f ∈ ℂ[X₀, X₁, X₂]` defines a **smooth plane curve** of degree `d`
if `d ≥ 1`, `f` is homogeneous of degree `d`, irreducible, and has empty projective singular
locus `projSingLocus f = ∅`. -/
def IsSmoothPlaneCurve (d : ℕ) (f : PlanePoly) : Prop :=
  1 ≤ d ∧ f.IsHomogeneous d ∧ Irreducible f ∧ projSingLocus f = ∅

/-- Definitional unfolding of `IsSmoothPlaneCurve`. -/
theorem isSmoothPlaneCurve_def (d : ℕ) (f : PlanePoly) :
    IsSmoothPlaneCurve d f ↔ 1 ≤ d ∧ f.IsHomogeneous d ∧ Irreducible f ∧ projSingLocus f = ∅ :=
  Iff.rfl

theorem IsSmoothPlaneCurve.one_le_deg {d : ℕ} {f : PlanePoly} (hf : IsSmoothPlaneCurve d f) :
    1 ≤ d := hf.1

theorem IsSmoothPlaneCurve.isHomogeneous {d : ℕ} {f : PlanePoly} (hf : IsSmoothPlaneCurve d f) :
    f.IsHomogeneous d := hf.2.1

theorem IsSmoothPlaneCurve.irreducible {d : ℕ} {f : PlanePoly} (hf : IsSmoothPlaneCurve d f) :
    Irreducible f := hf.2.2.1

theorem IsSmoothPlaneCurve.projSingLocus_eq_empty {d : ℕ} {f : PlanePoly}
    (hf : IsSmoothPlaneCurve d f) : projSingLocus f = ∅ := hf.2.2.2

theorem IsSmoothPlaneCurve.prime {d : ℕ} {f : PlanePoly} (hf : IsSmoothPlaneCurve d f) :
    Prime f := UniqueFactorizationMonoid.irreducible_iff_prime.mp hf.irreducible

theorem IsSmoothPlaneCurve.squarefree {d : ℕ} {f : PlanePoly} (hf : IsSmoothPlaneCurve d f) :
    Squarefree f := hf.prime.squarefree

theorem IsSmoothPlaneCurve.ne_zero {d : ℕ} {f : PlanePoly} (hf : IsSmoothPlaneCurve d f) :
    f ≠ 0 := hf.irreducible.ne_zero

/-- Two smooth plane curves with distinct projective zero loci are relatively prime in
`ℂ[X₀, X₁, X₂]`. -/
theorem IsSmoothPlaneCurve.isRelPrime_of_projZeroLocus_ne {d e : ℕ} {f g : PlanePoly}
    (hf : IsSmoothPlaneCurve d f) (hg : IsSmoothPlaneCurve e g)
    (hne : projZeroLocus f ≠ projZeroLocus g) : IsRelPrime f g := by
  rw [UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors hf.ne_zero]
  intro p hpf hpg hp
  obtain ⟨u, hu⟩ := (hp.irreducible.associated_of_dvd hf.irreducible hpf).symm.trans
    (hp.irreducible.associated_of_dvd hg.irreducible hpg)
  obtain ⟨c, hc0, hc_eq⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp (Units.isUnit u)
  apply hne; rw [← hu, hc_eq, mul_comm, projZeroLocus_C_mul hc0.ne_zero]

private lemma linearSubst_coe_inv_cancel_basic (A : GL (Fin 3) ℂ) (p : PlanePoly) :
    linearSubst A.1⁻¹ (linearSubst A.1 p) = p := by
  rw [← linearSubst_mul_apply, ← Matrix.GeneralLinearGroup.coe_inv, ← Units.val_mul,
    mul_inv_cancel, Units.val_one, linearSubst_one, AlgHom.id_apply]

/-- Every point on a smooth plane curve defines a smooth local analytic branch. -/
theorem IsSmoothPlaneCurve.isSmoothBranchAt {d : ℕ} {f : PlanePoly}
    (hf : IsSmoothPlaneCurve d f) {p : ProjPlane} (hp : p ∈ projZeroLocus f) :
    IsSmoothBranchAt p f := by
  rw [isSmoothBranchAt_def, isSmoothBranch_iff, ← Nat.cast_one (R := ℕ∞),
    order_eq_nat_iff_le_order_and_ne_zero, Nat.cast_one]
  let A := frameAt p; let F := linearSubst A.1 f
  let δ := TauCeti.dehomogenize (R := ℂ) (2 : Fin 3)
  have hF : F.IsHomogeneous d := (isHomogeneous_linearSubst_iff A).mpr hf.isHomogeneous
  have hA : IsFrameAt A p := isFrameAt_frameAt p
  have h001 : (2 : Fin 3).insertNth 1 (0 : Fin 2 → ℂ) = ![0, 0, 1] := by
    ext i; fin_cases i <;> rfl
  have hF0 : eval (![0, 0, 1] : Fin 3 → ℂ) F = 0 := by
    rw [eval_linearSubst]; exact (mem_projZeroLocus_mk hf.isHomogeneous _ _).mp (hA.symm ▸ hp)
  have hcp : chartPoly A f = δ F := chartPoly_eq_dehomogenize_linearSubst A f
  have hconst : eval 0 (δ F) = 0 := by rw [TauCeti.eval_dehomogenize, h001, hF0]
  refine ⟨MvPowerSeries.nat_le_order fun m hm ↦ ?_, fun hhom0 ↦ ?_⟩
  · have hm0 : m = 0 := by
      ext j
      have hdeg := hm
      rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at hdeg
      fin_cases j <;> simp <;> omega
    subst hm0
    rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, localGermAt_def, chartGerm_def, hcp,
      constantCoeff_taylorMvPowerSeries, eval_ofMvPolynomial, hconst]
  · have hex_j : ∃ j : Fin 2, eval 0 (pderiv j (δ F)) ≠ 0 := by
      by_contra! hall
      have hFk (k : Fin 3) : eval (![0, 0, 1] : Fin 3 → ℂ) (pderiv k F) = 0 :=
        h001 ▸ ((TauCeti.forall_eval_pderiv_eq_zero_iff_dehomogenize (2 : Fin 3) hF 0 hconst).mpr
          hall k)
      have hsing : p ∈ projSingLocus f := by
        rw [mem_projSingLocus_iff_forall_pderiv hf.isHomogeneous hf.one_le_deg]; intro i
        rw [← hA, mem_projZeroLocus_mk hf.isHomogeneous.pderiv,
          ← linearSubst_coe_inv_cancel_basic A f, pderiv_linearSubst, map_sum]
        exact Finset.sum_eq_zero fun k _ ↦ by
          rw [map_mul, eval_C, eval_linearSubst, Matrix.mulVec_mulVec,
            ← Matrix.GeneralLinearGroup.coe_inv, ← Units.val_mul, inv_mul_cancel,
            Units.val_one, Matrix.one_mulVec, hFk k, mul_zero]
      rw [hf.projSingLocus_eq_empty] at hsing; exact hsing
    obtain ⟨j, hj⟩ := hex_j
    have hp0 := congrArg (MvPolynomial.pderiv j) hhom0
    rw [← homogeneousComponentPolynomial_pderiv 0 j, map_zero,
      homogeneousComponentPolynomial_zero_degree, MvPolynomial.C_eq_zero, localGermAt_def,
      chartGerm_def, hcp, taylorMvPowerSeries_pderiv, analyticGermPDeriv_ofMvPolynomial,
      constantCoeff_taylorMvPowerSeries, eval_ofMvPolynomial] at hp0
    exact hj hp0

/-- A finite family of smooth plane curves `{C_i}_{i ∈ s}` of degrees `deg i` forms a **plane
curve arrangement** if their projective zero loci are pairwise distinct. -/
def IsCurveArrangement {ι : Type*} (s : Finset ι) (deg : ι → ℕ) (C : ι → PlanePoly) : Prop :=
  (∀ i ∈ s, IsSmoothPlaneCurve (deg i) (C i)) ∧
    (s : Set ι).Pairwise fun i j ↦ projZeroLocus (C i) ≠ projZeroLocus (C j)

/-- Defining homogeneous polynomial `f = ∏ i ∈ s, C i` of a plane curve arrangement. -/
noncomputable def arrangementPoly {ι : Type*} (s : Finset ι) (C : ι → PlanePoly) : PlanePoly :=
  ∏ i ∈ s, C i

theorem arrangementPoly_def {ι : Type*} (s : Finset ι) (C : ι → PlanePoly) :
    arrangementPoly s C = ∏ i ∈ s, C i := rfl

/-- The arrangement polynomial `arrangementPoly s C` is homogeneous of degree `∑ i ∈ s, deg i`. -/
theorem IsCurveArrangement.isHomogeneous {ι : Type*} {s : Finset ι} {deg : ι → ℕ}
    {C : ι → PlanePoly} (hC : IsCurveArrangement s deg C) :
    (arrangementPoly s C).IsHomogeneous (∑ i ∈ s, deg i) :=
  IsHomogeneous.prod s C deg fun i hi ↦ (hC.1 i hi).isHomogeneous

/-- Every nonempty curve arrangement has positive total degree `1 ≤ ∑ i ∈ s, deg i`. -/
theorem IsCurveArrangement.one_le_sum_deg {ι : Type*} {s : Finset ι} {deg : ι → ℕ}
    {C : ι → PlanePoly} (hC : IsCurveArrangement s deg C) (hs : s.Nonempty) :
    1 ≤ ∑ i ∈ s, deg i := by
  obtain ⟨i₀, hi₀⟩ := hs
  exact (hC.1 i₀ hi₀).one_le_deg.trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi₀)

/-- The arrangement polynomial of any curve arrangement is squarefree. -/
theorem IsCurveArrangement.squarefree {ι : Type*} {s : Finset ι} {deg : ι → ℕ}
    {C : ι → PlanePoly} (hC : IsCurveArrangement s deg C) :
    Squarefree (arrangementPoly s C) := by
  classical
  obtain ⟨hsmooth, hpair⟩ := hC
  induction s using Finset.induction_on with
  | empty => simp [arrangementPoly_def]
  | @insert a t hat ih =>
    rw [arrangementPoly_def, Finset.prod_insert hat, squarefree_mul_iff]
    have ha := hsmooth a (Finset.mem_insert_self a t)
    have ht : ∀ i ∈ t, IsSmoothPlaneCurve (deg i) (C i) :=
      fun i hi ↦ hsmooth i (Finset.mem_insert_of_mem hi)
    refine ⟨IsRelPrime.prod_right fun j hj ↦ ?_, ha.squarefree,
      ih ht (hpair.mono (Finset.coe_subset.mpr (Finset.subset_insert a t)))⟩
    exact ha.isRelPrime_of_projZeroLocus_ne (ht j hj)
      (hpair (Finset.mem_coe.mpr (Finset.mem_insert_self a t))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hj)) (fun h ↦ hat (h ▸ hj)))

/-- Components of the arrangement passing through `p ∈ ℙ²(ℂ)`. -/
noncomputable def pointBranchFinset {ι : Type*} (s : Finset ι) (C : ι → PlanePoly)
    (p : ProjPlane) : Finset ι := by
  classical
  exact s.filter (fun i ↦ p ∈ projZeroLocus (C i))

@[simp] theorem mem_pointBranchFinset_iff {ι : Type*} {s : Finset ι} {C : ι → PlanePoly}
    {p : ProjPlane} {i : ι} :
    i ∈ pointBranchFinset s C p ↔ i ∈ s ∧ p ∈ projZeroLocus (C i) := by
  classical
  dsimp [pointBranchFinset]; simp only [Finset.mem_filter]

/-- Multiplicity `mult_p(C)` of `p ∈ ℙ²(ℂ)` in the curve arrangement, i.e., the number of
components passing through `p`. -/
noncomputable def pointMult {ι : Type*} (s : Finset ι) (C : ι → PlanePoly) (p : ProjPlane) : ℕ :=
  (pointBranchFinset s C p).card

theorem pointMult_def {ι : Type*} (s : Finset ι) (C : ι → PlanePoly) (p : ProjPlane) :
    pointMult s C p = (pointBranchFinset s C p).card := rfl

/-- The point multiplicity never exceeds the number of arrangement components. -/
theorem pointMult_le_card {ι : Type*} (s : Finset ι) (C : ι → PlanePoly) (p : ProjPlane) :
    pointMult s C p ≤ s.card := by
  classical
  exact Finset.card_le_card (Finset.filter_subset _ s)

/-- Number `n_r` of `r`-fold singular points of the arrangement (`r ≥ 2`). -/
noncomputable def singCount {ι : Type*} (s : Finset ι) (C : ι → PlanePoly) (r : ℕ) : ℕ := by
  classical
  exact ((projSingFinset (arrangementPoly s C)).filter (fun p ↦ pointMult s C p = r)).card

theorem singCount_eq_card_filter {ι : Type*} (s : Finset ι) (C : ι → PlanePoly) (r : ℕ)
    [DecidablePred (fun p ↦ pointMult s C p = r)] :
    singCount s C r =
      ((projSingFinset (arrangementPoly s C)).filter (fun p ↦ pointMult s C p = r)).card := by
  classical
  dsimp [singCount]; congr!

/-- There are no `r`-fold points when `r` exceeds the number of components `s.card`. -/
theorem singCount_eq_zero_of_card_lt {ι : Type*} (s : Finset ι) (C : ι → PlanePoly) {r : ℕ}
    (hr : s.card < r) : singCount s C r = 0 := by
  classical
  dsimp [singCount]
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _ hp
  have hle := pointMult_le_card s C p
  omega

/-- Number `k_i` of components of degree `i` in the arrangement. -/
noncomputable def degCount {ι : Type*} (s : Finset ι) (deg : ι → ℕ) (i : ℕ) : ℕ := by
  classical
  exact (s.filter (fun j ↦ deg j = i)).card

theorem degCount_eq_card_filter {ι : Type*} (s : Finset ι) (deg : ι → ℕ) (i : ℕ)
    [DecidablePred (fun j ↦ deg j = i)] :
    degCount s deg i = (s.filter (fun j ↦ deg j = i)).card := by
  classical
  dsimp [degCount]; congr!

/-- Two curve arrangements have the **same weak combinatorics** `W(C₁) = W(C₂)` if they have
the same component degree counts `k_i` for all `i ≥ 1` and the same `r`-fold singularity counts
`n_r` for all `r ≥ 2`. -/
def SameWeakCombinatorics {ι₁ : Type u} {ι₂ : Type v} (s₁ : Finset ι₁) (deg₁ : ι₁ → ℕ)
    (C₁ : ι₁ → PlanePoly) (s₂ : Finset ι₂) (deg₂ : ι₂ → ℕ) (C₂ : ι₂ → PlanePoly) : Prop :=
  (∀ i ≥ 1, degCount s₁ deg₁ i = degCount s₂ deg₂ i) ∧
    (∀ r ≥ 2, singCount s₁ C₁ r = singCount s₂ C₂ r)

theorem sameWeakCombinatorics_def {ι₁ : Type u} {ι₂ : Type v} (s₁ : Finset ι₁) (deg₁ : ι₁ → ℕ)
    (C₁ : ι₁ → PlanePoly) (s₂ : Finset ι₂) (deg₂ : ι₂ → ℕ) (C₂ : ι₂ → PlanePoly) :
    SameWeakCombinatorics s₁ deg₁ C₁ s₂ deg₂ C₂ =
      ((∀ i ≥ 1, degCount s₁ deg₁ i = degCount s₂ deg₂ i) ∧
        (∀ r ≥ 2, singCount s₁ C₁ r = singCount s₂ C₂ r)) := rfl

theorem sameWeakCombinatorics_iff {ι₁ : Type u} {ι₂ : Type v} (s₁ : Finset ι₁) (deg₁ : ι₁ → ℕ)
    (C₁ : ι₁ → PlanePoly) (s₂ : Finset ι₂) (deg₂ : ι₂ → ℕ) (C₂ : ι₂ → PlanePoly) :
    SameWeakCombinatorics s₁ deg₁ C₁ s₂ deg₂ C₂ ↔
      (∀ i ≥ 1, degCount s₁ deg₁ i = degCount s₂ deg₂ i) ∧
        (∀ r ≥ 2, singCount s₁ C₁ r = singCount s₂ C₂ r) := Iff.rfl

/-- Every singular point of `C` is an ordinary `r`-fold singularity for some `r`. -/
def HasOnlyOrdinarySingularities {ι : Type*} (s : Finset ι) (C : ι → PlanePoly) : Prop :=
  ∀ p ∈ projSingLocus (arrangementPoly s C),
    ∃ r : ℕ, IsOrdinarySingularityAt r p (arrangementPoly s C)

theorem hasOnlyOrdinarySingularities_iff {ι : Type*} (s : Finset ι) (C : ι → PlanePoly) :
    HasOnlyOrdinarySingularities s C ↔
      ∀ p ∈ projSingLocus (arrangementPoly s C),
        ∃ r : ℕ, IsOrdinarySingularityAt r p (arrangementPoly s C) := Iff.rfl

/-- Every singular point of `C` is an ordinary quasi-homogeneous `r`-fold singularity. -/
def HasOnlyOrdinaryQuasiHomogeneousSingularities {ι : Type*} (s : Finset ι)
    (C : ι → PlanePoly) : Prop :=
  ∀ p ∈ projSingLocus (arrangementPoly s C),
    (∃ r : ℕ, IsOrdinarySingularityAt r p (arrangementPoly s C)) ∧
      IsQuasiHomogeneousAt p (arrangementPoly s C)

theorem hasOnlyOrdinaryQuasiHomogeneousSingularities_iff {ι : Type*} (s : Finset ι)
    (C : ι → PlanePoly) :
    HasOnlyOrdinaryQuasiHomogeneousSingularities s C ↔
      ∀ p ∈ projSingLocus (arrangementPoly s C),
        (∃ r : ℕ, IsOrdinarySingularityAt r p (arrangementPoly s C)) ∧
          IsQuasiHomogeneousAt p (arrangementPoly s C) := Iff.rfl

/-- Ordinary quasi-homogeneous singularities are in particular ordinary singularities. -/
theorem HasOnlyOrdinaryQuasiHomogeneousSingularities.hasOnlyOrdinarySingularities
    {ι : Type*} {s : Finset ι} {C : ι → PlanePoly}
    (h : HasOnlyOrdinaryQuasiHomogeneousSingularities s C) : HasOnlyOrdinarySingularities s C :=
  fun p hp ↦ (h p hp).1

/-- Local factorization of `localGermAt p (arrangementPoly s C)` into smooth branches passing
through `p` times a unit coming from components missing `p`. -/
theorem IsCurveArrangement.exists_unit_mul_prod_localGermAt {ι : Type*} {s : Finset ι}
    {deg : ι → ℕ} {C : ι → PlanePoly} (hC : IsCurveArrangement s deg C) (p : ProjPlane) :
    ∃ u : analyticGerms ℂ (0 : Fin 2 → ℂ), IsUnit u ∧
      localGermAt p (arrangementPoly s C) =
        u * ∏ i ∈ pointBranchFinset s C p, localGermAt p (C i) := by
  classical
  let s₁ := pointBranchFinset s C p
  let s₂ := s.filter (fun i ↦ p ∉ projZeroLocus (C i))
  have hs_part : s₁ ∪ s₂ = s ∧ Disjoint s₁ s₂ := by
    refine ⟨?_, Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1⟩
    ext i; simp only [s₁, s₂, pointBranchFinset, Finset.mem_union, Finset.mem_filter]
    tauto
  have hunit : IsUnit (∏ i ∈ s₂, localGermAt p (C i)) :=
    Finset.prod_induction _ (p := IsUnit) (fun _ _ ha hb ↦ ha.mul hb) isUnit_one fun i hi ↦ by
      have hi' := Finset.mem_filter.mp hi
      by_contra hnu
      exact hi'.2
        ((mem_projZeroLocus_iff_not_isUnit_localGermAt (hC.1 i hi'.1).isHomogeneous).mpr hnu)
  refine ⟨∏ i ∈ s₂, localGermAt p (C i), hunit, ?_⟩
  calc localGermAt p (arrangementPoly s C)
      = localGermAt p (∏ i ∈ s₁ ∪ s₂, C i) := by rw [arrangementPoly_def, hs_part.1]
    _ = (∏ i ∈ s₂, localGermAt p (C i)) * ∏ i ∈ s₁, localGermAt p (C i) := by
        rw [Finset.prod_union hs_part.2, localGermAt_mul, localGermAt_prod, localGermAt_prod,
          mul_comm]

/-- For a curve arrangement, `localGermAt p (arrangementPoly s C)` has exact vanishing order
`pointMult s C p`. -/
theorem IsCurveArrangement.order_taylor_localGermAt {ι : Type*} {s : Finset ι} {deg : ι → ℕ}
    {C : ι → PlanePoly} (hC : IsCurveArrangement s deg C) (p : ProjPlane) :
    (taylorMvPowerSeries (localGermAt p (arrangementPoly s C))).order = (pointMult s C p : ℕ∞) := by
  obtain ⟨u, hu, heq⟩ := hC.exists_unit_mul_prod_localGermAt p
  rw [heq, map_mul, map_prod, order_unit_mul (IsUnit.map taylorMvPowerSeries hu)]
  have hord := order_finset_prod_eq_sum (r := fun _ ↦ 1)
    (g := fun i ↦ taylorMvPowerSeries (localGermAt p (C i)))
    fun i hi ↦ by
      rw [Nat.cast_one, ← isSmoothBranch_iff, ← isSmoothBranchAt_def]
      exact (hC.1 i (mem_pointBranchFinset_iff.mp hi).1).isSmoothBranchAt
        (mem_pointBranchFinset_iff.mp hi).2
  simpa [pointMult, Finset.sum_const, smul_eq_mul, mul_one] using hord

/-- At any ordinary `r`-fold singularity of a curve arrangement, `r = pointMult s C p`. -/
theorem IsCurveArrangement.eq_pointMult_of_isOrdinarySingularityAt {ι : Type*} {s : Finset ι}
    {deg : ι → ℕ} {C : ι → PlanePoly} (hC : IsCurveArrangement s deg C) {r : ℕ} {p : ProjPlane}
    (hord : IsOrdinarySingularityAt r p (arrangementPoly s C)) : r = pointMult s C p :=
  Nat.cast_injective (R := ℕ∞) (hord.2.1.symm.trans (hC.order_taylor_localGermAt p))

/-- Singular locus characterization: `p ∈ projSingLocus (arrangementPoly s C)` iff at least two
components pass through `p` (`2 ≤ pointMult s C p`). -/
theorem IsCurveArrangement.mem_projSingLocus_iff_two_le_pointMult {ι : Type*} {s : Finset ι}
    {deg : ι → ℕ} {C : ι → PlanePoly} (hC : IsCurveArrangement s deg C) (p : ProjPlane) :
    p ∈ projSingLocus (arrangementPoly s C) ↔ 2 ≤ pointMult s C p := by
  classical
  obtain ⟨u, hu, heq⟩ := hC.exists_unit_mul_prod_localGermAt p
  let s₁ := pointBranchFinset s C p
  have hord_f := hC.order_taylor_localGermAt p
  rcases Nat.lt_trichotomy (pointMult s C p) 1 with h0 | h1 | h2
  · have hcard0 : s₁.card = 0 := by simpa [pointMult, s₁] using h0
    have hs1 : s₁ = ∅ := Finset.card_eq_zero.mp hcard0
    have hunit : IsUnit (localGermAt p (arrangementPoly s C)) := by
      simpa [heq, s₁, hs1] using hu
    refine iff_of_false (fun hsing ↦ ?_) (by omega)
    rcases s.eq_empty_or_nonempty with rfl | hs_ne
    · rw [arrangementPoly_def, Finset.prod_empty, projSingLocus_def, Set.mem_inter_iff,
        mem_projZeroLocus_iff_eval_rep (isHomogeneous_one (Fin 3) ℂ), map_one] at hsing
      exact one_ne_zero hsing.1
    · exact (mem_projZeroLocus_iff_not_isUnit_localGermAt hC.isHomogeneous).mp
        (projSingLocus_subset_projZeroLocus _ hsing) hunit
  · have hcard1 : s₁.card = 1 := h1
    obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hcard1
    have hi₀_mem : i₀ ∈ s ∧ p ∈ projZeroLocus (C i₀) := by
      have hm : i₀ ∈ pointBranchFinset s C p := by
        change i₀ ∈ s₁; rw [hi₀]; exact Finset.mem_singleton_self i₀
      exact mem_pointBranchFinset_iff.mp hm
    have hsm : IsSmoothBranch (taylorMvPowerSeries (localGermAt p (arrangementPoly s C))) := by
      rw [heq, show pointBranchFinset s C p = s₁ from rfl, hi₀, Finset.prod_singleton, map_mul,
        isSmoothBranch_iff, order_unit_mul (IsUnit.map taylorMvPowerSeries hu),
        ← isSmoothBranch_iff, ← isSmoothBranchAt_def]
      exact (hC.1 i₀ hi₀_mem.1).isSmoothBranchAt hi₀_mem.2
    refine iff_of_false (fun hsing ↦ ?_) (by omega)
    let A := frameAt p; let F := linearSubst A.1 (arrangementPoly s C)
    let δ := TauCeti.dehomogenize (R := ℂ) (2 : Fin 3)
    have hF : F.IsHomogeneous (∑ i ∈ s, deg i) :=
      (isHomogeneous_linearSubst_iff A).mpr hC.isHomogeneous
    have hA : IsFrameAt A p := isFrameAt_frameAt p
    have hFk (k : Fin 3) : eval (![0, 0, 1] : Fin 3 → ℂ) (pderiv k F) = 0 := by
      have hp_j (j : Fin 3) :
          eval (Matrix.mulVec A.1 ![0, 0, 1]) (pderiv j (arrangementPoly s C)) = 0 := by
        have h := (mem_projSingLocus_iff_forall_pderiv hC.isHomogeneous
          (hC.one_le_sum_deg ⟨i₀, hi₀_mem.1⟩)).mp hsing j
        rwa [← hA, mem_projZeroLocus_mk hC.isHomogeneous.pderiv] at h
      rw [pderiv_linearSubst, map_sum]
      exact Finset.sum_eq_zero fun j _ ↦ by
        rw [map_mul, eval_C, eval_linearSubst]; exact mul_eq_zero_of_right _ (hp_j j)
    have h001 : (2 : Fin 3).insertNth 1 (0 : Fin 2 → ℂ) = ![0, 0, 1] := by
      ext i; fin_cases i <;> rfl
    have hcp : chartPoly A (arrangementPoly s C) = δ F :=
      chartPoly_eq_dehomogenize_linearSubst A (arrangementPoly s C)
    have hord1 :
        (taylorMvPowerSeries (localGermAt p (arrangementPoly s C))).order = ((1 : ℕ) : ℕ∞) :=
      ((isSmoothBranch_iff _).mp hsm).trans Nat.cast_one.symm
    have hne0 := homogeneousComponentPolynomial_ne_zero_of_order_eq hord1
    have hP_hom : (MvPowerSeries.homogeneousComponentPolynomial 1
        (taylorMvPowerSeries
          (localGermAt p (arrangementPoly s C)))).IsHomogeneous 1 :=
      MvPowerSeries.isHomogeneous_homogeneousComponentPolynomial 1 _
    have heul := hP_hom.sum_X_mul_pderiv
    rw [one_smul, Fin.sum_univ_two] at heul
    have hpd0 (j : Fin 2) : MvPolynomial.pderiv j (MvPowerSeries.homogeneousComponentPolynomial 1
        (taylorMvPowerSeries (localGermAt p (arrangementPoly s C)))) = 0 := by
      rw [← homogeneousComponentPolynomial_pderiv 0 j, homogeneousComponentPolynomial_zero_degree,
        MvPolynomial.C_eq_zero, localGermAt_def, chartGerm_def, hcp,
        taylorMvPowerSeries_pderiv, analyticGermPDeriv_ofMvPolynomial,
        constantCoeff_taylorMvPowerSeries, eval_ofMvPolynomial,
        TauCeti.pderiv_dehomogenize, TauCeti.eval_dehomogenize, h001, hFk]
    exact hne0 (by rw [← heul, hpd0 0, hpd0 1, mul_zero, mul_zero, add_zero])
  · refine iff_of_true ?_ h2
    rcases s.eq_empty_or_nonempty with rfl | hs_ne
    · simp [pointMult, pointBranchFinset] at h2
    · rw [mem_projSingLocus_iff_one_le_localTjurinaNumber hC.isHomogeneous
        (hC.one_le_sum_deg hs_ne)]
      by_contra! hlt
      have ht0 : localTjurinaNumber p (arrangementPoly s C) = 0 := Order.lt_one_iff.mp hlt
      rw [localTjurinaNumber_def, analyticTjurinaNumber_def,
        tjurinaNumber_eq_length_quotient, Module.length_eq_zero_iff,
        Submodule.Quotient.subsingleton_iff] at ht0
      change RingTheory.tjurinaIdeal analyticGermPDeriv
        (localGermAt p (arrangementPoly s C)) = ⊤ at ht0
      have hord2 : ((2 : ℕ) : ℕ∞) ≤
          (taylorMvPowerSeries (localGermAt p (arrangementPoly s C))).order :=
        hord_f ▸ Nat.cast_le.mpr h2
      have hle : RingTheory.tjurinaIdeal analyticGermPDeriv
          (localGermAt p (arrangementPoly s C)) ≤
          IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin 2 → ℂ)) := by
        rw [RingTheory.tjurinaIdeal_le_iff]; refine ⟨?_, fun j ↦ ?_⟩
        · rw [analyticGerms.mem_maximalIdeal_iff, ← constantCoeff_taylorMvPowerSeries]
          have h0 := homogeneousComponentPolynomial_eq_zero_of_lt_order
            (lt_of_lt_of_le (by decide : (0 : ℕ∞) < 2) hord2)
          rwa [homogeneousComponentPolynomial_zero_degree, MvPolynomial.C_eq_zero] at h0
        · rw [analyticGerms.mem_maximalIdeal_iff, ← constantCoeff_taylorMvPowerSeries,
            ← taylorMvPowerSeries_pderiv]
          have hpd : (MvPowerSeries.pderiv j
              (taylorMvPowerSeries (localGermAt p (arrangementPoly s C)))).order =
              ((pointMult s C p - 1 : ℕ) : ℕ∞) ∨
              ((pointMult s C p : ℕ∞) ≤ (MvPowerSeries.pderiv j
                (taylorMvPowerSeries (localGermAt p (arrangementPoly s C)))).order) := by
            by_cases h0 : (MvPowerSeries.pderiv j
                (taylorMvPowerSeries (localGermAt p (arrangementPoly s C)))).order = ⊤
            · exact Or.inr (h0 ▸ le_top)
            · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp h0
              have hle_ord : ((pointMult s C p - 1 : ℕ) : ℕ∞) ≤ (MvPowerSeries.pderiv j
                  (taylorMvPowerSeries (localGermAt p (arrangementPoly s C)))).order := by
                rw [MvPowerSeries.le_order_iff]; intro d hd
                rw [MvPowerSeries.coeff_pderiv]
                have hd' : ((d + Finsupp.single j 1).degree : ℕ∞) <
                    (taylorMvPowerSeries (localGermAt p (arrangementPoly s C))).order := by
                  rw [hord_f, map_add, Finsupp.degree_single]
                  exact Nat.cast_lt.mpr (by rw [Nat.cast_lt] at hd; omega)
                rw [MvPowerSeries.coeff_of_lt_order hd', zero_mul]
              rcases eq_or_lt_of_le hle_ord with hlt_eq | hgt
              · exact Or.inl hlt_eq.symm
              · refine Or.inr ?_
                have hgt_nat : pointMult s C p - 1 < k := by exact_mod_cast (hk ▸ hgt)
                exact hk ▸ Nat.cast_le.mpr (by omega)
          have h1 : (1 : ℕ∞) ≤ (MvPowerSeries.pderiv j
              (taylorMvPowerSeries (localGermAt p (arrangementPoly s C)))).order := by
            rcases hpd with hp | hp
            · rw [hp]; exact Nat.cast_le.mpr (by omega)
            · exact le_trans (by decide : (1 : ℕ∞) ≤ 2) ((Nat.cast_le.mpr h2).trans hp)
          have h0 := homogeneousComponentPolynomial_eq_zero_of_lt_order
            (lt_of_lt_of_le (by decide : (0 : ℕ∞) < 1) h1)
          rwa [homogeneousComponentPolynomial_zero_degree, MvPolynomial.C_eq_zero] at h0
      exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top (top_unique (ht0 ▸ hle))

/-- At an ordinary singularity `p` of a curve arrangement, any two distinct components passing
through `p` intersect transversely (`I_p(C_i, C_j) = 1`). -/
theorem IsCurveArrangement.localInterMult_eq_one_of_isOrdinarySingularityAt {ι : Type*}
    {s : Finset ι} {deg : ι → ℕ} {C : ι → PlanePoly} (hC : IsCurveArrangement s deg C)
    {r : ℕ} {p : ProjPlane} (hord : IsOrdinarySingularityAt r p (arrangementPoly s C))
    {i j : ι} (hi : i ∈ pointBranchFinset s C p) (hj : j ∈ pointBranchFinset s C p) (hij : i ≠ j) :
    localInterMult p (C i) (C j) = 1 := by
  obtain ⟨u, hu, heq⟩ := hC.exists_unit_mul_prod_localGermAt p
  have hr : r = pointMult s C p := hC.eq_pointMult_of_isOrdinarySingularityAt hord
  have hs_card : 2 ≤ (pointBranchFinset s C p).card := by
    rw [← pointMult, ← hr]; exact hord.1
  have hord' : IsOrdinarySingularity (pointBranchFinset s C p).card
      (taylorMvPowerSeries u * ∏ k ∈ pointBranchFinset s C p,
        taylorMvPowerSeries (localGermAt p (C k))) := by
    have h0 := hord
    rw [isOrdinarySingularityAt_def, hr, heq, map_mul, map_prod] at h0
    exact h0
  have hli := (isOrdinarySingularity_prod_isSmoothBranch
    (hu.map taylorMvPowerSeries.toRingHom)
    (fun k hk ↦ (hC.1 k (mem_pointBranchFinset_iff.mp hk).1).isSmoothBranchAt
      (mem_pointBranchFinset_iff.mp hk).2) hs_card).mp hord' hi hj hij
  rw [localInterMult_def, analyticInterMult_eq_mvPowerSeries]
  exact interMult_eq_one_of_transverse
    ((hC.1 i (mem_pointBranchFinset_iff.mp hi).1).isSmoothBranchAt
      (mem_pointBranchFinset_iff.mp hi).2)
    ((hC.1 j (mem_pointBranchFinset_iff.mp hj).1).isSmoothBranchAt
      (mem_pointBranchFinset_iff.mp hj).2) hli

/-- If `p ∉ projZeroLocus f ∩ projZeroLocus g`, then `localInterMult p f g = 0`. -/
theorem localInterMult_eq_zero_of_not_mem_inter {d e : ℕ} {f g : PlanePoly}
    (hf : f.IsHomogeneous d) (hg : g.IsHomogeneous e) {p : ProjPlane}
    (hp : p ∉ projZeroLocus f ∩ projZeroLocus g) : localInterMult p f g = 0 := by
  rw [Set.mem_inter_iff, not_and_or] at hp
  rw [localInterMult_def, analyticInterMult_eq_mvPowerSeries]
  rcases hp with hpf | hpg
  · have hu : IsUnit (localGermAt p f) := by
      by_contra hnu; exact hpf ((mem_projZeroLocus_iff_not_isUnit_localGermAt hf).mpr hnu)
    exact interMult_eq_zero_of_isUnit_left
      (hu.map taylorMvPowerSeries.toRingHom)
  · have hu : IsUnit (localGermAt p g) := by
      by_contra hnu; exact hpg ((mem_projZeroLocus_iff_not_isUnit_localGermAt hg).mpr hnu)
    exact interMult_eq_zero_of_isUnit_right
      (hu.map taylorMvPowerSeries.toRingHom)

private lemma sum_Icc_singCount_eq_sum_projSingFinset {ι : Type*} {s : Finset ι}
    {deg : ι → ℕ} {C : ι → PlanePoly} (hC : IsCurveArrangement s deg C) (hs : s.Nonempty)
    (g : ℕ → ℕ) :
    (∑ r ∈ Finset.Icc 2 s.card, g r * singCount s C r) =
      ∑ p ∈ projSingFinset (arrangementPoly s C), g (pointMult s C p) := by
  classical
  let f := arrangementPoly s C
  calc (∑ r ∈ Finset.Icc 2 s.card, g r * singCount s C r)
      = ∑ r ∈ Finset.Icc 2 s.card,
          ∑ _p ∈ projSingFinset f with pointMult s C _p = r, g r :=
        Finset.sum_congr rfl fun r _ ↦ by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]; rfl
    _ = ∑ r ∈ Finset.Icc 2 s.card,
          ∑ q ∈ projSingFinset f with pointMult s C q = r, g (pointMult s C q) :=
        Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun q hq ↦ by
          rw [(Finset.mem_filter.mp hq).2]
    _ = ∑ p ∈ projSingFinset f, g (pointMult s C p) := by
        refine Finset.sum_fiberwise_of_maps_to (fun p hp ↦ ?_) _
        rw [Finset.mem_Icc]
        have hpsing :=
          (mem_projSingFinset_iff hC.isHomogeneous (hC.one_le_sum_deg hs) hC.squarefree).mp hp
        exact ⟨(hC.mem_projSingLocus_iff_two_le_pointMult p).mp hpsing, pointMult_le_card s C p⟩

/-- **Combinatorial Bézout identity**: for any curve arrangement `C` with only ordinary
singularities, `∑_{i < j} deg(C_i) deg(C_j) = ∑_{r = 2}^{|s|} C(r, 2) n_r`. -/
theorem sum_choose_two_singCount_eq {ι : Type*} {s : Finset ι} {deg : ι → ℕ}
    {C : ι → PlanePoly} (hC : IsCurveArrangement s deg C)
    (hord : HasOnlyOrdinarySingularities s C) :
    (∑ p ∈ s.offDiag, deg p.1 * deg p.2) =
      ∑ r ∈ Finset.Icc 2 s.card, (r * (r - 1)) * singCount s C r := by
  classical
  let f := arrangementPoly s C
  rcases s.eq_empty_or_nonempty with rfl | hs_ne
  · simp [singCount]
  have hf_hom := hC.isHomogeneous
  have hf_deg := hC.one_le_sum_deg hs_ne
  have hf_sq := hC.squarefree
  have hpair_bez (x : ι × ι) (hx : x ∈ s.offDiag) :
      deg x.1 * deg x.2 = ∑ p ∈ projInterFinset (C x.1) (C x.2),
        ENat.toNat (localInterMult p (C x.1) (C x.2)) := by
    obtain ⟨hx1, hx2, hne⟩ := Finset.mem_offDiag.mp hx
    have hcop := (hC.1 x.1 hx1).isRelPrime_of_projZeroLocus_ne (hC.1 x.2 hx2)
      (hC.2 (Finset.mem_coe.mpr hx1) (Finset.mem_coe.mpr hx2) hne)
    exact (sum_localInterMult_eq_mul_deg (hC.1 x.1 hx1).isHomogeneous (hC.1 x.1 hx1).one_le_deg
      (hC.1 x.2 hx2).isHomogeneous (hC.1 x.2 hx2).one_le_deg hcop).symm
  have hpair_ext (x : ι × ι) (hx : x ∈ s.offDiag) :
      ∑ p ∈ projInterFinset (C x.1) (C x.2), ENat.toNat (localInterMult p (C x.1) (C x.2)) =
        ∑ p ∈ projSingFinset f, ENat.toNat (localInterMult p (C x.1) (C x.2)) := by
    obtain ⟨hx1, hx2, hne⟩ := Finset.mem_offDiag.mp hx
    have hcop := (hC.1 x.1 hx1).isRelPrime_of_projZeroLocus_ne (hC.1 x.2 hx2)
      (hC.2 (Finset.mem_coe.mpr hx1) (Finset.mem_coe.mpr hx2) hne)
    refine Finset.sum_subset (fun p hp ↦ ?_) (fun p _ hpnot ↦ ?_)
    · rw [mem_projInterFinset_iff (hC.1 x.1 hx1).isHomogeneous (hC.1 x.1 hx1).one_le_deg
        (hC.1 x.2 hx2).isHomogeneous (hC.1 x.2 hx2).one_le_deg hcop, Set.mem_inter_iff] at hp
      rw [mem_projSingFinset_iff hf_hom hf_deg hf_sq, hC.mem_projSingLocus_iff_two_le_pointMult]
      have hsub : ({x.1, x.2} : Finset ι) ⊆ pointBranchFinset s C p := fun k hk ↦ by
        rcases Finset.mem_insert.mp hk with rfl | hk'
        · exact mem_pointBranchFinset_iff.mpr ⟨hx1, hp.1⟩
        · rw [Finset.mem_singleton.mp hk']; exact mem_pointBranchFinset_iff.mpr ⟨hx2, hp.2⟩
      calc 2 = ({x.1, x.2} : Finset ι).card := (Finset.card_pair hne).symm
        _ ≤ pointMult s C p := Finset.card_le_card hsub
    · rw [mem_projInterFinset_iff (hC.1 x.1 hx1).isHomogeneous (hC.1 x.1 hx1).one_le_deg
        (hC.1 x.2 hx2).isHomogeneous (hC.1 x.2 hx2).one_le_deg hcop] at hpnot
      rw [localInterMult_eq_zero_of_not_mem_inter (hC.1 x.1 hx1).isHomogeneous
        (hC.1 x.2 hx2).isHomogeneous hpnot, ENat.toNat_zero]
  have hswap : (∑ x ∈ s.offDiag, ∑ p ∈ projSingFinset f,
      ENat.toNat (localInterMult p (C x.1) (C x.2))) =
      ∑ p ∈ projSingFinset f, ∑ x ∈ s.offDiag,
        ENat.toNat (localInterMult p (C x.1) (C x.2)) := Finset.sum_comm
  have hpoint (p : ProjPlane) (hp : p ∈ projSingFinset f) :
      (∑ x ∈ s.offDiag, ENat.toNat (localInterMult p (C x.1) (C x.2))) =
        pointMult s C p * (pointMult s C p - 1) := by
    have hpsing : p ∈ projSingLocus f := (mem_projSingFinset_iff hf_hom hf_deg hf_sq).mp hp
    obtain ⟨r, hr⟩ := hord p hpsing
    let s₁ := pointBranchFinset s C p
    have hsub : s₁.offDiag ⊆ s.offDiag :=
      Finset.offDiag_mono (Finset.filter_subset _ s)
    rw [← Finset.sum_subset hsub (fun x hx hxnot ↦ ?_)]
    · have h1 : ∀ x ∈ s₁.offDiag, ENat.toNat (localInterMult p (C x.1) (C x.2)) = 1 :=
        fun x hx ↦ by
          obtain ⟨hx1, hx2, hne⟩ := Finset.mem_offDiag.mp hx
          rw [hC.localInterMult_eq_one_of_isOrdinarySingularityAt hr hx1 hx2 hne]; rfl
      rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one,
        Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]; rfl
    · obtain ⟨hx1, hx2, hne⟩ := Finset.mem_offDiag.mp hx
      have hnot_inter : p ∉ projZeroLocus (C x.1) ∩ projZeroLocus (C x.2) := by
        rintro ⟨hp1, hp2⟩
        exact hxnot (Finset.mem_offDiag.mpr
          ⟨mem_pointBranchFinset_iff.mpr ⟨hx1, hp1⟩, mem_pointBranchFinset_iff.mpr ⟨hx2, hp2⟩, hne⟩)
      rw [localInterMult_eq_zero_of_not_mem_inter (hC.1 x.1 hx1).isHomogeneous
        (hC.1 x.2 hx2).isHomogeneous hnot_inter, ENat.toNat_zero]
  calc (∑ p ∈ s.offDiag, deg p.1 * deg p.2)
      = ∑ x ∈ s.offDiag, ∑ p ∈ projInterFinset (C x.1) (C x.2),
          ENat.toNat (localInterMult p (C x.1) (C x.2)) := Finset.sum_congr rfl hpair_bez
    _ = ∑ x ∈ s.offDiag, ∑ p ∈ projSingFinset f,
          ENat.toNat (localInterMult p (C x.1) (C x.2)) := Finset.sum_congr rfl hpair_ext
    _ = ∑ p ∈ projSingFinset f, ∑ x ∈ s.offDiag,
          ENat.toNat (localInterMult p (C x.1) (C x.2)) := hswap
    _ = ∑ p ∈ projSingFinset f, pointMult s C p * (pointMult s C p - 1) :=
          Finset.sum_congr rfl hpoint
    _ = ∑ r ∈ Finset.Icc 2 s.card, (r * (r - 1)) * singCount s C r :=
          (sum_Icc_singCount_eq_sum_projSingFinset hC hs_ne fun r ↦ r * (r - 1)).symm

private lemma projSingFinset_one_eq_empty : projSingFinset (1 : PlanePoly) = ∅ := by
  have hempty : projSingLocus (1 : PlanePoly) = ∅ := by
    refine Set.eq_empty_of_subset_empty fun p hp ↦ ?_
    have hz := projSingLocus_subset_projZeroLocus 1 hp
    rw [mem_projZeroLocus_iff_eval_rep (isHomogeneous_one (Fin 3) ℂ), map_one] at hz
    exact one_ne_zero hz
  rw [projSingFinset_eq_toFinset (hempty ▸ Set.finite_empty)]
  simp [hempty]

private lemma sum_projSingFinset_eq_sum_ord {ι : Type*} {s : Finset ι} {deg : ι → ℕ}
    {C : ι → PlanePoly} (hC : IsCurveArrangement s deg C) (inv : ProjPlane → ℕ∞)
    (htot : s.Nonempty →
      totalTjurinaNumber (arrangementPoly s C) =
        ∑ p ∈ projSingFinset (arrangementPoly s C), ENat.toNat (inv p))
    (hpt : s.Nonempty → ∀ p ∈ projSingFinset (arrangementPoly s C),
      ENat.toNat (inv p) = (pointMult s C p - 1) ^ 2) :
    totalTjurinaNumber (arrangementPoly s C) =
      ∑ r ∈ Finset.Icc 2 s.card, (r - 1) ^ 2 * singCount s C r := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hs_ne
  · simp [totalTjurinaNumber_def, singCount, arrangementPoly_def, projSingFinset_one_eq_empty]
  rw [htot hs_ne, Finset.sum_congr rfl (hpt hs_ne)]
  exact (sum_Icc_singCount_eq_sum_projSingFinset hC hs_ne fun r ↦ (r - 1) ^ 2).symm

/-- Total Tjurina number formula for an arrangement with only ordinary quasi-homogeneous
singularities: `τ(C) = ∑_{r = 2}^{|s|} (r - 1)^2 n_r`. -/
theorem totalTjurinaNumber_eq_sum_ord {ι : Type*} {s : Finset ι} {deg : ι → ℕ}
    {C : ι → PlanePoly} (hC : IsCurveArrangement s deg C)
    (hqh : HasOnlyOrdinaryQuasiHomogeneousSingularities s C) :
    totalTjurinaNumber (arrangementPoly s C) =
      ∑ r ∈ Finset.Icc 2 s.card, (r - 1) ^ 2 * singCount s C r := by
  refine sum_projSingFinset_eq_sum_ord hC
    (fun p ↦ localMilnorNumber p (arrangementPoly s C))
    (fun hs_ne ↦ by
      rw [totalTjurinaNumber_eq_totalMilnorNumber_of_forall_isQuasiHomogeneousAt
        hC.isHomogeneous (hC.one_le_sum_deg hs_ne) hC.squarefree (fun p hp ↦ (hqh p hp).2),
        totalMilnorNumber_def])
    fun hs_ne p hp ↦ ?_
  have hpsing :=
    (mem_projSingFinset_iff hC.isHomogeneous (hC.one_le_sum_deg hs_ne) hC.squarefree).mp hp
  obtain ⟨r, hr⟩ := (hqh p hpsing).1
  have hreq : r = pointMult s C p := hC.eq_pointMult_of_isOrdinarySingularityAt hr
  rw [localMilnorNumber_def, analyticMilnorNumber_eq_of_isOrdinarySingularity hr,
    ENat.toNat_natCast, hreq]

/-- Total Tjurina number formula when every ordinary singularity has multiplicity `r ≤ 4`
(without assuming quasi-homogeneity, since ordinary singularities with `r ≤ 4` are automatically
quasi-homogeneous). -/
theorem totalTjurinaNumber_eq_sum_ord_of_mult_le_four {ι : Type*} {s : Finset ι} {deg : ι → ℕ}
    {C : ι → PlanePoly} (hC : IsCurveArrangement s deg C)
    (hord : HasOnlyOrdinarySingularities s C)
    (hle : ∀ p ∈ projSingLocus (arrangementPoly s C), pointMult s C p ≤ 4) :
    totalTjurinaNumber (arrangementPoly s C) =
      ∑ r ∈ Finset.Icc 2 s.card, (r - 1) ^ 2 * singCount s C r := by
  refine sum_projSingFinset_eq_sum_ord hC
    (fun p ↦ localTjurinaNumber p (arrangementPoly s C))
    (fun _ ↦ totalTjurinaNumber_def _) fun hs_ne p hp ↦ ?_
  have hpsing :=
    (mem_projSingFinset_iff hC.isHomogeneous (hC.one_le_sum_deg hs_ne) hC.squarefree).mp hp
  obtain ⟨r, hr⟩ := hord p hpsing
  have hreq : r = pointMult s C p := hC.eq_pointMult_of_isOrdinarySingularityAt hr
  rw [localTjurinaNumber_def,
    analyticTjurinaNumber_eq_of_isOrdinarySingularity_of_le_four hr
      (hreq ▸ hle p hpsing), ENat.toNat_natCast, hreq]

end Arrangements

/-! ### 2. Numerical Terao's Conjecture and Poincaré polynomials -/

section PoincarePolynomials

/-- **Numerical Terao's Conjecture (special case)**: for any two reduced plane curve
arrangements $C_1, C_2 \subset \mathbb{P}^2_{\mathbb{C}}$ whose irreducible components are
smooth and which admit only ordinary quasi-homogeneous singularities, if $W(C_1) = W(C_2)$ and
$C_1$ is free, then $C_2$ is free. -/
def NumericalTeraosConjecture : Prop :=
  ∀ {ι₁ : Type u} {ι₂ : Type v} (s₁ : Finset ι₁) (deg₁ : ι₁ → ℕ) (C₁ : ι₁ → PlanePoly)
    (s₂ : Finset ι₂) (deg₂ : ι₂ → ℕ) (C₂ : ι₂ → PlanePoly),
    IsCurveArrangement s₁ deg₁ C₁ →
    IsCurveArrangement s₂ deg₂ C₂ →
    HasOnlyOrdinaryQuasiHomogeneousSingularities s₁ C₁ →
    HasOnlyOrdinaryQuasiHomogeneousSingularities s₂ C₂ →
    SameWeakCombinatorics s₁ deg₁ C₁ s₂ deg₂ C₂ →
    IsFreePlaneCurve (∑ i ∈ s₁, deg₁ i) (arrangementPoly s₁ C₁) →
    IsFreePlaneCurve (∑ i ∈ s₂, deg₂ i) (arrangementPoly s₂ C₂)

/-- Definitional unfolding of `NumericalTeraosConjecture`. -/
theorem numericalTeraosConjecture_def :
    NumericalTeraosConjecture.{u, v} =
      (∀ {ι₁ : Type u} {ι₂ : Type v} (s₁ : Finset ι₁) (deg₁ : ι₁ → ℕ) (C₁ : ι₁ → PlanePoly)
        (s₂ : Finset ι₂) (deg₂ : ι₂ → ℕ) (C₂ : ι₂ → PlanePoly),
        IsCurveArrangement s₁ deg₁ C₁ →
        IsCurveArrangement s₂ deg₂ C₂ →
        HasOnlyOrdinaryQuasiHomogeneousSingularities s₁ C₁ →
        HasOnlyOrdinaryQuasiHomogeneousSingularities s₂ C₂ →
        SameWeakCombinatorics s₁ deg₁ C₁ s₂ deg₂ C₂ →
        IsFreePlaneCurve (∑ i ∈ s₁, deg₁ i) (arrangementPoly s₁ C₁) →
        IsFreePlaneCurve (∑ i ∈ s₂, deg₂ i) (arrangementPoly s₂ C₂)) := rfl

/-- Characterization of `NumericalTeraosConjecture`. -/
theorem numericalTeraosConjecture_iff :
    NumericalTeraosConjecture.{u, v} ↔
      (∀ {ι₁ : Type u} {ι₂ : Type v} (s₁ : Finset ι₁) (deg₁ : ι₁ → ℕ) (C₁ : ι₁ → PlanePoly)
        (s₂ : Finset ι₂) (deg₂ : ι₂ → ℕ) (C₂ : ι₂ → PlanePoly),
        IsCurveArrangement s₁ deg₁ C₁ →
        IsCurveArrangement s₂ deg₂ C₂ →
        HasOnlyOrdinaryQuasiHomogeneousSingularities s₁ C₁ →
        HasOnlyOrdinaryQuasiHomogeneousSingularities s₂ C₂ →
        SameWeakCombinatorics s₁ deg₁ C₁ s₂ deg₂ C₂ →
        IsFreePlaneCurve (∑ i ∈ s₁, deg₁ i) (arrangementPoly s₁ C₁) →
        IsFreePlaneCurve (∑ i ∈ s₂, deg₂ i) (arrangementPoly s₂ C₂)) := Iff.rfl

/-- Reduced Poincaré polynomial $\pi_0(\mathcal{L}; t)$ of an arrangement $\mathcal{L}$ of $d$
lines with $n_r$ points of multiplicity $r \ge 2$:
$$\pi_0(\mathcal{L}; t) = 1 + (d - 1) t + \left(\sum_{r \ge 2} (r - 1) n_r - d + 1\right) t^2.$$ -/
noncomputable def reducedPoincarePoly {ι : Type*} (s : Finset ι) (C : ι → PlanePoly) :
    Polynomial ℚ :=
  let d : ℚ := (s.card : ℚ)
  let c₂ : ℚ := (∑ r ∈ Finset.Icc 2 s.card, ((r : ℚ) - 1) * (singCount s C r : ℚ)) - d + 1
  1 + Polynomial.C (d - 1) * Polynomial.X + Polynomial.C c₂ * Polynomial.X ^ 2

theorem reducedPoincarePoly_def {ι : Type*} (s : Finset ι) (C : ι → PlanePoly) :
    reducedPoincarePoly s C =
      1 + Polynomial.C ((s.card : ℚ) - 1) * Polynomial.X +
        Polynomial.C ((∑ r ∈ Finset.Icc 2 s.card, ((r : ℚ) - 1) * (singCount s C r : ℚ)) -
          (s.card : ℚ) + 1) * Polynomial.X ^ 2 := rfl

/-- Combinatorial Poincaré polynomial $\mathfrak{P}(\mathcal{CL}; t)$ of an arrangement
$\mathcal{CL}$ of $d$ lines and $k$ smooth conics with $n_r$ ordinary $r$-fold intersection
points:
$$\mathfrak{P}(\mathcal{CL}; t) = 1 + (2k + d - 1) t +
  \left(\sum_{r \ge 2} (r - 1) n_r - d + 1\right) t^2.$$ -/
noncomputable def combinatorialPoincarePoly {ι : Type*} (s : Finset ι) (deg : ι → ℕ)
    (C : ι → PlanePoly) : Polynomial ℚ :=
  let d : ℚ := (degCount s deg 1 : ℚ)
  let k : ℚ := (degCount s deg 2 : ℚ)
  let c₂ : ℚ := (∑ r ∈ Finset.Icc 2 s.card, ((r : ℚ) - 1) * (singCount s C r : ℚ)) - d + 1
  1 + Polynomial.C (2 * k + d - 1) * Polynomial.X + Polynomial.C c₂ * Polynomial.X ^ 2

theorem combinatorialPoincarePoly_def {ι : Type*} (s : Finset ι) (deg : ι → ℕ)
    (C : ι → PlanePoly) :
    combinatorialPoincarePoly s deg C =
      1 + Polynomial.C (2 * (degCount s deg 2 : ℚ) + (degCount s deg 1 : ℚ) - 1) * Polynomial.X +
        Polynomial.C ((∑ r ∈ Finset.Icc 2 s.card, ((r : ℚ) - 1) * (singCount s C r : ℚ)) -
          (degCount s deg 1 : ℚ) + 1) * Polynomial.X ^ 2 := rfl

/-- Two curve arrangements with the same weak combinatorics have the same combinatorial Poincaré
polynomial. -/
theorem combinatorialPoincarePoly_eq_of_sameWeakCombinatorics {ι₁ ι₂ : Type*}
    {s₁ : Finset ι₁} {deg₁ : ι₁ → ℕ} {C₁ : ι₁ → PlanePoly}
    {s₂ : Finset ι₂} {deg₂ : ι₂ → ℕ} {C₂ : ι₂ → PlanePoly}
    (hC₁ : IsCurveArrangement s₁ deg₁ C₁) (hC₂ : IsCurveArrangement s₂ deg₂ C₂)
    (hW : SameWeakCombinatorics s₁ deg₁ C₁ s₂ deg₂ C₂) :
    combinatorialPoincarePoly s₁ deg₁ C₁ = combinatorialPoincarePoly s₂ deg₂ C₂ := by
  classical
  let M : ℕ := max (s₁.sup deg₁) (s₂.sup deg₂)
  have hcard₁ : s₁.card = ∑ d ∈ Finset.Icc 1 M, degCount s₁ deg₁ d := by
    rw [Finset.card_eq_sum_card_fiberwise (f := deg₁) (t := Finset.Icc 1 M) fun i hi ↦
      Finset.mem_Icc.mpr ⟨(hC₁.1 i hi).one_le_deg, (Finset.le_sup hi).trans (le_max_left _ _)⟩]
    exact Finset.sum_congr rfl fun d _ ↦ (degCount_eq_card_filter s₁ deg₁ d).symm
  have hcard₂ : s₂.card = ∑ d ∈ Finset.Icc 1 M, degCount s₂ deg₂ d := by
    rw [Finset.card_eq_sum_card_fiberwise (f := deg₂) (t := Finset.Icc 1 M) fun i hi ↦
      Finset.mem_Icc.mpr ⟨(hC₂.1 i hi).one_le_deg, (Finset.le_sup hi).trans (le_max_right _ _)⟩]
    exact Finset.sum_congr rfl fun d _ ↦ (degCount_eq_card_filter s₂ deg₂ d).symm
  have hcard_eq : s₁.card = s₂.card := by
    rw [hcard₁, hcard₂]
    exact Finset.sum_congr rfl fun d hd ↦ hW.1 d (Finset.mem_Icc.mp hd).1
  have hsum_eq :
      (∑ r ∈ Finset.Icc 2 s₁.card, ((r : ℚ) - 1) * (singCount s₁ C₁ r : ℚ)) =
        ∑ r ∈ Finset.Icc 2 s₂.card, ((r : ℚ) - 1) * (singCount s₂ C₂ r : ℚ) := by
    rw [hcard_eq]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [hW.2 r (Finset.mem_Icc.mp hr).1]
  rw [combinatorialPoincarePoly_def, combinatorialPoincarePoly_def,
    hW.1 1 le_rfl, hW.1 2 (by omega), hsum_eq]

/-- General Poincaré polynomial $\mathfrak{P}(C; t)$ of a reduced plane curve $C : f = 0$ of
degree $d$:
$$\mathfrak{P}(C; t) = 1 + (d - 1) t + \left((d - 1)^2 - \tau(C)\right) t^2.$$ -/
noncomputable def curvePoincarePoly (d : ℕ) (f : PlanePoly) : Polynomial ℚ :=
  let dQ : ℚ := (d : ℚ)
  let τQ : ℚ := (totalTjurinaNumber f : ℚ)
  1 + Polynomial.C (dQ - 1) * Polynomial.X + Polynomial.C ((dQ - 1) ^ 2 - τQ) * Polynomial.X ^ 2

theorem curvePoincarePoly_def (d : ℕ) (f : PlanePoly) :
    curvePoincarePoly d f =
      1 + Polynomial.C ((d : ℚ) - 1) * Polynomial.X +
        Polynomial.C (((d : ℚ) - 1) ^ 2 - (totalTjurinaNumber f : ℚ)) * Polynomial.X ^ 2 := rfl

/-- Algebraic factorization identity `(1 + d₁ t)(1 + d₂ t) = 1 + (d₁ + d₂) t + d₁ d₂ t^2`. -/
theorem one_add_mul_one_add (d₁ d₂ : ℚ) :
    (1 + Polynomial.C d₁ * Polynomial.X) * (1 + Polynomial.C d₂ * Polynomial.X) =
      1 + Polynomial.C (d₁ + d₂) * Polynomial.X + Polynomial.C (d₁ * d₂) * Polynomial.X ^ 2 := by
  simp only [map_add, map_mul]
  ring

private lemma natDegree_one_add_C_mul_X_le_one (a : ℚ) :
    (1 + Polynomial.C a * Polynomial.X).natDegree ≤ 1 := by
  calc (1 + Polynomial.C a * Polynomial.X).natDegree
      ≤ max (1 : Polynomial ℚ).natDegree (Polynomial.C a * Polynomial.X).natDegree :=
        Polynomial.natDegree_add_le _ _
    _ ≤ 1 := max_le (by simp)
        ((Polynomial.natDegree_C_mul_le a Polynomial.X).trans (by simp))

/-- Every product `(1 + d₁ t)(1 + d₂ t)` splits over `ℚ`. -/
theorem splits_one_add_mul_one_add (d₁ d₂ : ℚ) :
    ((1 + Polynomial.C d₁ * Polynomial.X) * (1 + Polynomial.C d₂ * Polynomial.X)).Splits :=
  Polynomial.Splits.mul
    (Polynomial.Splits.of_natDegree_le_one (natDegree_one_add_C_mul_X_le_one d₁))
    (Polynomial.Splits.of_natDegree_le_one (natDegree_one_add_C_mul_X_le_one d₂))

/-- A quadratic `1 + b t + c t^2 ∈ ℚ[t]` with `c ≠ 0` and negative discriminant `b^2 - 4c < 0`
does not split over `ℚ`. -/
theorem not_splits_one_add_quadratic_of_disc_neg {b c : ℚ} (hc : c ≠ 0)
    (hdisc : b ^ 2 - 4 * c < 0) :
    ¬ (1 + Polynomial.C b * Polynomial.X + Polynomial.C c * Polynomial.X ^ 2).Splits := by
  intro hsp
  let P : Polynomial ℚ := 1 + Polynomial.C b * Polynomial.X + Polynomial.C c * Polynomial.X ^ 2
  have hdeg : P.natDegree = 2 := by
    have hlt : (1 + Polynomial.C b * Polynomial.X).natDegree <
        (Polynomial.C c * Polynomial.X ^ 2).natDegree := by
      simp only [Polynomial.natDegree_C_mul hc, Polynomial.natDegree_X_pow]
      exact (natDegree_one_add_C_mul_X_le_one b).trans_lt Nat.one_lt_two
    rw [show P = (1 + Polynomial.C b * Polynomial.X) + Polynomial.C c * Polynomial.X ^ 2 from rfl,
      Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt]
    simp [Polynomial.natDegree_C_mul hc]
  obtain ⟨a, ha⟩ :=
    hsp.exists_eval_eq_zero (Polynomial.degree_ne_of_natDegree_ne (by rw [hdeg]; exact two_ne_zero))
  have hev : 1 + b * a + c * a ^ 2 = 0 := by simpa [P] using ha
  have hsq : 0 ≤ (2 * c * a + b) ^ 2 := sq_nonneg _
  nlinarith

/-- If `C : f = 0` is a free plane curve of degree `d` with exponents
`(d₁, d₂) = planeCurveExponents d f`, then `𝔓(C; t) = (1 + d₁ t)(1 + d₂ t)`. -/
theorem curvePoincarePoly_eq_mul_of_isFreePlaneCurve {d : ℕ} {f : PlanePoly}
    (hfree : IsFreePlaneCurve d f) :
    let (d₁, d₂) := planeCurveExponents d f
    curvePoincarePoly d f =
      (1 + Polynomial.C (d₁ : ℚ) * Polynomial.X) * (1 + Polynomial.C (d₂ : ℚ) * Polynomial.X) := by
  rcases hfree with ⟨hf, hd, hsq, hsat⟩
  have hfree' : IsFreePlaneCurve d f := ⟨hf, hd, hsq, hsat⟩
  have hdp := (duPlessisWall_totalTjurinaNumber hf hd hsq).mp hfree'
  have hmdr := two_mul_mdr_le_of_isFreePlaneCurve hfree'
  rw [planeCurveExponents_def]
  dsimp only
  rw [one_add_mul_one_add, curvePoincarePoly]
  have hd_cast : ((d - 1 : ℕ) : ℚ) = (d : ℚ) - 1 := Nat.cast_sub hd
  have hsum : ((mdr f : ℚ) + ((d - 1 - mdr f : ℕ) : ℚ)) = (d : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega), hd_cast]; ring
  have hτ : (totalTjurinaNumber f : ℚ) =
      ((d - 1 : ℕ) : ℚ) ^ 2 - (mdr f : ℚ) * ((d - 1 - mdr f : ℕ) : ℚ) := by
    have hle : mdr f * (d - 1 - mdr f) ≤ (d - 1) ^ 2 := by
      have h1 : mdr f ≤ d - 1 := by omega
      have h2 : d - 1 - mdr f ≤ d - 1 := by omega
      calc mdr f * (d - 1 - mdr f) ≤ (d - 1) * (d - 1) := Nat.mul_le_mul h1 h2
        _ = (d - 1) ^ 2 := (sq (d - 1)).symm
    have hsub := congrArg (Nat.cast (R := ℚ)) hdp
    rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_mul] at hsub
    exact hsub.symm
  rw [hsum, hτ, hd_cast]
  ring_nf

/-- If `C : f = 0` is a free plane curve of degree `d`, then its Poincaré polynomial
`𝔓(C; t)` splits over `ℚ`. -/
theorem curvePoincarePoly_splits_of_isFreePlaneCurve {d : ℕ} {f : PlanePoly}
    (hfree : IsFreePlaneCurve d f) : (curvePoincarePoly d f).Splits := by
  have heq := curvePoincarePoly_eq_mul_of_isFreePlaneCurve hfree
  dsimp only at heq
  rw [heq]
  exact splits_one_add_mul_one_add _ _

end PoincarePolynomials

/-! ### 3. Section 2: du Plessis--Wall freeness criterion -/

section DuPlessisWallSection

/-- **du Plessis--Wall freeness criterion**: for a reduced plane curve $C : f = 0$ of degree
$d \ge 1$ with $d_1 = \mathrm{mdr}(f)$,
$$(d - 1)^2 - d_1(d - d_1 - 1) = \tau(C) \iff C \text{ is free},$$
and when $C$ is free, $2\,\mathrm{mdr}(f) \le d - 1$. -/
theorem duPlessisWall_theorem {d : ℕ} {f : PlanePoly} (hf : f.IsHomogeneous d) (hd : 1 ≤ d)
    (hsq : Squarefree f) :
    ((d - 1) ^ 2 - mdr f * (d - 1 - mdr f) = totalTjurinaNumber f ↔ IsFreePlaneCurve d f) ∧
      (IsFreePlaneCurve d f → 2 * mdr f ≤ d - 1) :=
  ⟨(duPlessisWall_totalTjurinaNumber hf hd hsq).symm, two_mul_mdr_le_of_isFreePlaneCurve⟩

/-- Equivalent formulation of the du Plessis--Wall freeness criterion with an explicit parameter
`d₁ = mdr f`: `(d - 1)^2 - d₁(d - d₁ - 1) = τ(C)` iff `C` is free with `mdr(f) = d₁` and
`2 d₁ ≤ d - 1`. -/
theorem duPlessisWall_mdr_theorem {d d₁ : ℕ} {f : PlanePoly} (hf : f.IsHomogeneous d)
    (hd : 1 ≤ d) (hsq : Squarefree f) (hd₁ : d₁ = mdr f) :
    (d - 1) ^ 2 - d₁ * (d - 1 - d₁) = totalTjurinaNumber f ↔
      IsFreePlaneCurve d f ∧ mdr f = d₁ ∧ 2 * d₁ ≤ d - 1 := by
  subst hd₁
  refine ⟨fun h ↦ ?_, fun h ↦ (duPlessisWall_totalTjurinaNumber hf hd hsq).mp h.1⟩
  have hfree := (duPlessisWall_totalTjurinaNumber hf hd hsq).mpr h
  exact ⟨hfree, rfl, two_mul_mdr_le_of_isFreePlaneCurve hfree⟩

end DuPlessisWallSection

end Papers.arxiv_2412_08436
