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

public import Papers.arxiv_2412_08436.MainTheorems

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Projective Charts, Smoothness Criteria, and Local Singularity Helpers

Reusable projective chart coordinates, smoothness criteria for lines and conics, chart-based
ordinary singularity and $A_{2m - 1}$ singularity criteria, and Hilbert--Burch freeness helpers
for the concrete plane curve arrangements in Section 3 of Piotr Pokora, *"On Poincaré polynomials
for plane curves with quasi-homogeneous singularities"* (`arXiv:2412.08436`, Bull. London Math.
Soc. 2025).

## Main declarations
- `Papers.«arxiv-2412.08436».affPt`, `infYPt`, `infDiagPt`, `frameInfY`, `frameInfDiag`,
  `eq_affPt_or_z_zero`, `eq_infYPt_or_infDiagPt`, `mkProj_injective_of_normalized`
- `Papers.«arxiv-2412.08436».isSmoothPlaneCurve_one_of_isHomogeneous_one`,
  `isSmoothPlaneCurve_two_of_projSingLocus_eq_empty`
- `Papers.«arxiv-2412.08436».isOrdinarySingularityAt_arrangementPoly_of_chartPoly`,
  `isASingularityAt_of_pullback_unit_mul_branches`, `isFreePlaneCurve_and_mdr_of_crossProduct_eq`

## Source correspondence
- Supporting projective chart and local singularity lemmas for Section 2 (`source.tex`,
  lines 188--196) and Section 3 (`source.tex`, lines 247--326).

## Formalization notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2412_08436

open Filter Finset MvPolynomial Topology
open TauCeti (analyticGerms)
open scoped BigOperators MvPowerSeries

/-! ### 1. Projective chart coordinates and normalized points -/

section ProjectiveCharts

/-- The vector `![x, y, 1]` is nonzero in `ℂ³`. -/
theorem affPtVec_ne_zero (x y : ℂ) : (![x, y, 1] : Fin 3 → ℂ) ≠ 0 :=
  fun h ↦ one_ne_zero (congrFun h 2)

/-- Affine chart point `[x : y : 1] ∈ ℙ²(ℂ)`. -/
noncomputable def affPt (x y : ℂ) : ProjPlane :=
  Projectivization.mk ℂ ![x, y, 1] (affPtVec_ne_zero x y)

theorem affPt_def (x y : ℂ) :
    affPt x y = Projectivization.mk ℂ ![x, y, 1] (affPtVec_ne_zero x y) := rfl

/-- Injectivity of the affine chart coordinates `[x : y : 1]`. -/
theorem affPt_eq_iff (x₁ y₁ x₂ y₂ : ℂ) :
    affPt x₁ y₁ = affPt x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  dsimp only [affPt]
  rw [Projectivization.mk_eq_mk_iff]
  refine ⟨fun ⟨a, ha⟩ ↦ ?_, fun ⟨hx, hy⟩ ↦ ⟨1, by simp [hx, hy]⟩⟩
  have ha1 : (a : ℂ) = 1 := by
    have h2 := congrFun ha 2
    simpa [Units.smul_def, smul_eq_mul] using h2
  exact ⟨by have h0 := congrFun ha 0; simpa [Units.smul_def, smul_eq_mul, ha1] using h0.symm,
    by have h1 := congrFun ha 1; simpa [Units.smul_def, smul_eq_mul, ha1] using h1.symm⟩

/-- Membership of `[x : y : 1]` in `projZeroLocus f` is vanishing of `f(x, y, 1)`. -/
theorem mem_projZeroLocus_affPt {d : ℕ} {f : PlanePoly} (hf : f.IsHomogeneous d) (x y : ℂ) :
    affPt x y ∈ projZeroLocus f ↔ eval ![x, y, 1] f = 0 :=
  mem_projZeroLocus_mk hf ![x, y, 1] (affPtVec_ne_zero x y)

/-- `translationFrame ![x, y]` is a coordinate frame centered at `affPt x y`. -/
theorem isFrameAt_affPt (x y : ℂ) : IsFrameAt (translationFrame ![x, y]) (affPt x y) := by
  have h := isFrameAt_translationFrame ![x, y]
  simpa [affPt] using h

/-- Point at infinity `[0 : 1 : 0] ∈ ℙ²(ℂ)`. -/
noncomputable def infYPt : ProjPlane :=
  Projectivization.mk ℂ ![0, 1, 0] (fun h ↦ one_ne_zero (congrFun h 1))

/-- Point at infinity `[1 : m : 0] ∈ ℙ²(ℂ)`. -/
noncomputable def infDiagPt (m : ℂ) : ProjPlane :=
  Projectivization.mk ℂ ![1, m, 0] (fun h ↦ one_ne_zero (congrFun h 0))

/-- Every affine point `[x : y : 1]` differs from `[0 : 1 : 0]`. -/
theorem affPt_ne_infYPt (x y : ℂ) : affPt x y ≠ infYPt := by
  intro h
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mp h
  have h2 := congrFun ha 2
  simp at h2

/-- Every affine point `[x : y : 1]` differs from `[1 : m : 0]`. -/
theorem affPt_ne_infDiagPt (x y m : ℂ) : affPt x y ≠ infDiagPt m := by
  intro h
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mp h
  have h2 := congrFun ha 2
  simp at h2

/-- Every point at infinity `[1 : m : 0]` differs from `[0 : 1 : 0]`. -/
theorem infDiagPt_ne_infYPt (m : ℂ) : infDiagPt m ≠ infYPt := by
  intro h
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mp h
  have h0 := congrFun ha 0
  simp at h0

/-- Injectivity of the slope parametrization `[1 : m : 0]` at infinity. -/
theorem infDiagPt_eq_iff (m₁ m₂ : ℂ) : infDiagPt m₁ = infDiagPt m₂ ↔ m₁ = m₂ := by
  dsimp only [infDiagPt]
  rw [Projectivization.mk_eq_mk_iff]
  refine ⟨fun ⟨a, ha⟩ ↦ ?_, fun hm ↦ ⟨1, by simp [hm]⟩⟩
  have ha1 : (a : ℂ) = 1 := by
    have h0 := congrFun ha 0
    simpa [Units.smul_def, smul_eq_mul] using h0
  have h1 := congrFun ha 1
  simpa [Units.smul_def, smul_eq_mul, ha1] using h1.symm

/-- Coordinate frame centered at `infYPt = [0 : 1 : 0]` sending `(u, w, 1) ↦ (u, 1, w)`. -/
def frameInfY : GL (Fin 3) ℂ :=
  ⟨Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 1 | 1, 2 => 1 | 2, 1 => 1 | _, _ => 0,
    Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 1 | 1, 2 => 1 | 2, 1 => 1 | _, _ => 0,
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]⟩

/-- `frameInfY` is centered at `infYPt`. -/
theorem isFrameAt_frameInfY : IsFrameAt frameInfY infYPt :=
  (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mpr ⟨1, by
    ext i; fin_cases i <;> simp [frameInfY, Matrix.mulVec, dotProduct, Fin.sum_univ_three]⟩

/-- Local chart polynomial in `frameInfY`: `f(X₀, 1, X₁)`. -/
theorem chartPoly_frameInfY (f : PlanePoly) : chartPoly frameInfY f = aeval ![X 0, 1, X 1] f := by
  rw [chartPoly_def]
  exact DFunLike.congr_fun (algHom_ext fun i ↦ by fin_cases i <;> simp [frameInfY]) f

/-- Coordinate frame centered at `infDiagPt m = [1 : m : 0]` sending `(u, w, 1) ↦ (1, u + m, w)`. -/
def frameInfDiag (m : ℂ) : GL (Fin 3) ℂ :=
  ⟨Matrix.of fun i j ↦ match i, j with
      | 0, 2 => 1 | 1, 0 => 1 | 1, 2 => m | 2, 1 => 1 | _, _ => 0,
    Matrix.of fun i j ↦ match i, j with
      | 0, 0 => -m | 0, 1 => 1 | 1, 2 => 1 | 2, 0 => 1 | _, _ => 0,
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]⟩

/-- `frameInfDiag m` is centered at `infDiagPt m`. -/
theorem isFrameAt_frameInfDiag (m : ℂ) : IsFrameAt (frameInfDiag m) (infDiagPt m) :=
  (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mpr ⟨1, by
    ext i; fin_cases i <;> simp [frameInfDiag, Matrix.mulVec, dotProduct, Fin.sum_univ_three]⟩

/-- Local chart polynomial in `frameInfDiag m`: `f(1, X₀ + m, X₁)`. -/
theorem chartPoly_frameInfDiag (m : ℂ) (f : PlanePoly) :
    chartPoly (frameInfDiag m) f = aeval ![1, X 0 + C m, X 1] f := by
  rw [chartPoly_def]
  exact DFunLike.congr_fun (algHom_ext fun i ↦ by fin_cases i <;> simp [frameInfDiag]) f

/-- Every point of `ℙ²(ℂ)` is either an affine point `[x : y : 1]` (`z ≠ 0`) or a point at
infinity `[u : v : 0]` (`z = 0`). -/
theorem eq_affPt_or_z_zero (p : ProjPlane) :
    (∃ x y : ℂ, p = affPt x y) ∨
      ∃ u v : ℂ, ∃ h : (![u, v, 0] : Fin 3 → ℂ) ≠ 0, p = Projectivization.mk ℂ ![u, v, 0] h := by
  by_cases hz : p.rep 2 = 0
  · have hvec : (![p.rep 0, p.rep 1, 0] : Fin 3 → ℂ) = p.rep := by
      ext i; fin_cases i <;> simp [hz]
    have hne : (![p.rep 0, p.rep 1, 0] : Fin 3 → ℂ) ≠ 0 := hvec ▸ p.rep_ne_zero
    refine Or.inr ⟨p.rep 0, p.rep 1, hne, ?_⟩
    exact p.mk_rep.symm.trans ((Projectivization.mk_eq_mk_iff ℂ p.rep _ p.rep_ne_zero hne).mpr
      ⟨1, by simp [hvec]⟩)
  · refine Or.inl ⟨p.rep 0 * (p.rep 2)⁻¹, p.rep 1 * (p.rep 2)⁻¹, ?_⟩
    refine p.mk_rep.symm.trans ((Projectivization.mk_eq_mk_iff ℂ p.rep _ _ _).mpr
      ⟨Units.mk0 (p.rep 2) hz, ?_⟩)
    ext i; fin_cases i
    · change p.rep 2 * (p.rep 0 * (p.rep 2)⁻¹) = p.rep 0
      rw [mul_left_comm, mul_inv_cancel₀ hz, mul_one]
    · change p.rep 2 * (p.rep 1 * (p.rep 2)⁻¹) = p.rep 1
      rw [mul_left_comm, mul_inv_cancel₀ hz, mul_one]
    · change p.rep 2 * 1 = p.rep 2
      rw [mul_one]

/-- Every point at infinity `[u : v : 0]` equals either `infYPt = [0 : 1 : 0]` or
`infDiagPt m = [1 : m : 0]`. -/
theorem eq_infYPt_or_infDiagPt {u v : ℂ} (h : (![u, v, 0] : Fin 3 → ℂ) ≠ 0) :
    Projectivization.mk ℂ ![u, v, 0] h = infYPt ∨
      ∃ m : ℂ, Projectivization.mk ℂ ![u, v, 0] h = infDiagPt m := by
  by_cases hu : u = 0
  · have hv : v ≠ 0 := fun hv0 ↦ h (by ext i; fin_cases i <;> simp [hu, hv0])
    refine Or.inl ((Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mpr
      ⟨Units.mk0 v hv, ?_⟩)
    ext i; fin_cases i <;> simp [Units.smul_def, smul_eq_mul, hu]
  · refine Or.inr ⟨v * u⁻¹, (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mpr
      ⟨Units.mk0 u hu, ?_⟩⟩
    ext i; fin_cases i
    · change u * 1 = u; rw [mul_one]
    · change u * (v * u⁻¹) = v; rw [mul_left_comm, mul_inv_cancel₀ hu, mul_one]
    · change u * 0 = 0; rw [mul_zero]

/-- Injectivity criterion for a `Fin n`-indexed family of normalized projective points. -/
theorem mkProj_injective_of_normalized {n : ℕ} (v : Fin n → Fin 3 → ℂ)
    (hv_ne : ∀ k, v k ≠ 0)
    (hv_norm : ∀ k, v k 2 = 1 ∨ (v k 0 = 1 ∧ v k 2 = 0) ∨ (v k 0 = 0 ∧ v k 1 = 1 ∧ v k 2 = 0))
    (hinj : Function.Injective v) :
    Function.Injective fun k ↦ Projectivization.mk ℂ (v k) (hv_ne k) := by
  intro i j hij
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mp hij
  have hc (c : Fin 3) : (a : ℂ) * v j c = v i c := by
    simpa [Units.smul_def, smul_eq_mul] using congrFun ha c
  have ha1 : (a : ℂ) = 1 := by
    rcases hv_norm i with hi2 | ⟨hi0, hi2⟩ | ⟨hi0, hi1, hi2⟩
    · rcases hv_norm j with hj2 | ⟨_, hj2⟩ | ⟨_, _, hj2⟩
      · have h2 := hc 2; rw [hi2, hj2, mul_one] at h2; exact h2
      · exfalso; have h2 := hc 2; rw [hi2, hj2, mul_zero] at h2; exact zero_ne_one h2
      · exfalso; have h2 := hc 2; rw [hi2, hj2, mul_zero] at h2; exact zero_ne_one h2
    · rcases hv_norm j with hj2 | ⟨hj0, _⟩ | ⟨hj0, _, _⟩
      · exfalso; have h2 := hc 2; rw [hi2, hj2, mul_one] at h2; exact a.ne_zero h2
      · have h0 := hc 0; rw [hi0, hj0, mul_one] at h0; exact h0
      · exfalso; have h0 := hc 0; rw [hi0, hj0, mul_zero] at h0; exact zero_ne_one h0
    · rcases hv_norm j with hj2 | ⟨hj0, _⟩ | ⟨_, hj1, _⟩
      · exfalso; have h2 := hc 2; rw [hi2, hj2, mul_one] at h2; exact a.ne_zero h2
      · exfalso; have h0 := hc 0; rw [hi0, hj0, mul_one] at h0; exact a.ne_zero h0
      · have h1 := hc 1; rw [hi1, hj1, mul_one] at h1; exact h1
  exact hinj (by simpa [Units.smul_def, ha1] using ha.symm)

/-- Cardinality of a filtered injective embedding `Fin n ↪ α` expressed as a finite sum. -/
theorem card_map_filter_eq_sum {α : Type*} {n : ℕ} (f : Fin n → α)
    (hf : Function.Injective f) (P : α → Prop) [DecidablePred P] :
    ((Finset.univ.map ⟨f, hf⟩).filter P).card = ∑ k : Fin n, if P (f k) then 1 else 0 := by
  rw [Finset.filter_map, Finset.card_map, Finset.card_filter]
  rfl

/-- Distinctness of projective zero loci from a separating point. -/
theorem projZeroLocus_ne_of_exists_eval {d e : ℕ} {F G : PlanePoly}
    (hF : F.IsHomogeneous d) (hG : G.IsHomogeneous e)
    (v : Fin 3 → ℂ) (hv : v ≠ 0) (hvF : eval v F = 0) (hvG : eval v G ≠ 0) :
    projZeroLocus F ≠ projZeroLocus G := by
  intro heq
  have hm : Projectivization.mk ℂ v hv ∈ projZeroLocus F := (mem_projZeroLocus_mk hF v hv).mpr hvF
  rw [heq, mem_projZeroLocus_mk hG v hv] at hm
  exact hvG hm

/-- Any nonzero linear form in `ℂ[X₀, X₁, X₂]` defines a smooth plane curve of degree `1`. -/
theorem isSmoothPlaneCurve_one_of_isHomogeneous_one {L : PlanePoly}
    (hL : L.IsHomogeneous 1) (hL0 : L ≠ 0) : IsSmoothPlaneCurve 1 L := by
  obtain ⟨A, hA⟩ := exists_linearSubst_eq_X_two hL hL0
  have hirr : Irreducible L := by
    have hX2 : Irreducible (X 2 : PlanePoly) :=
      (MvPolynomial.prime_X (i := (2 : Fin 3))).irreducible
    have hinv (p : PlanePoly) : linearSubst A.1⁻¹ (linearSubst A.1 p) = p := by
      rw [← linearSubst_mul_apply, ← Matrix.GeneralLinearGroup.coe_inv, ← Units.val_mul,
        mul_inv_cancel, Units.val_one, linearSubst_one, AlgHom.id_apply]
    have hinv' (p : PlanePoly) : linearSubst A.1 (linearSubst A.1⁻¹ p) = p := by
      rw [← linearSubst_mul_apply, ← Matrix.GeneralLinearGroup.coe_inv, ← Units.val_mul,
        inv_mul_cancel, Units.val_one, linearSubst_one, AlgHom.id_apply]
    rw [← hinv L, hA]
    refine ⟨fun hu ↦ hX2.not_isUnit ?_, fun a b hab ↦ ?_⟩
    · have hu' : IsUnit (linearSubst A.1 (linearSubst A.1⁻¹ (X 2))) :=
        hu.map (linearSubst A.1).toRingHom
      rwa [hinv'] at hu'
    · have hab' := congrArg (linearSubst A.1) hab
      rw [hinv', map_mul] at hab'
      exact (hX2.isUnit_or_isUnit hab').imp
        (fun ha ↦ by have ha' := IsUnit.map (linearSubst A.1⁻¹) ha; rwa [hinv] at ha')
        (fun hb ↦ by have hb' := IsUnit.map (linearSubst A.1⁻¹) hb; rwa [hinv] at hb')
  have hsing : projSingLocus L = ∅ := by
    refine Set.eq_empty_of_subset_empty fun p hp ↦ ?_
    have hp' := (mem_projSingLocus_iff_forall_pderiv hL le_rfl).mp hp
    have hL_eq : L = ∑ i : Fin 3, C (L.coeff (Finsupp.single i 1)) * X i := by
      simpa [smul_eq_C_mul] using
        (homogeneousComponent_eq_self hL).symm.trans (homogeneousComponent_one_eq_sum L)
    have hpd_eq (i : Fin 3) : pderiv i L = C (L.coeff (Finsupp.single i 1)) := by
      conv_lhs => rw [hL_eq]
      rw [map_sum, Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        rw [pderiv_mul, pderiv_C, zero_mul, zero_add, pderiv_X_of_ne hji, mul_zero]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    apply hL0
    rw [hL_eq]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hi := (mem_projZeroLocus_iff_eval_rep hL.pderiv p).mp (hp' i)
    rw [hpd_eq i, eval_C] at hi
    simp [hi]
  exact ⟨le_rfl, hL, hirr, hsing⟩

/-- Any homogeneous quadratic ternary form with empty projective singular locus is smooth. -/
theorem isSmoothPlaneCurve_two_of_projSingLocus_eq_empty {Q : PlanePoly}
    (hQ : Q.IsHomogeneous 2) (hsing : projSingLocus Q = ∅) : IsSmoothPlaneCurve 2 Q := by
  have hQ0 : Q ≠ 0 := by
    intro h0
    have hm : affPt 0 0 ∈ projSingLocus Q := by
      rw [h0, mem_projSingLocus_iff]
      refine ⟨(mem_projZeroLocus_affPt (isHomogeneous_zero (Fin 3) ℂ 0) 0 0).mpr (by simp),
        fun i ↦ ?_⟩
      rw [map_zero]
      exact (mem_projZeroLocus_affPt (isHomogeneous_zero (Fin 3) ℂ 0) 0 0).mpr (by simp)
    rw [hsing] at hm
    exact hm
  have hnu : ¬ IsUnit Q := by
    rintro ⟨u, hu⟩
    have hd := (isUnit_iff_totalDegree_of_isReduced.mp (Units.isUnit u)).2
    rw [hu, hQ.totalDegree hQ0] at hd
    omega
  refine ⟨by omega, hQ, ⟨hnu, fun {A B} hAB ↦ ?_⟩, hsing⟩
  have hA0 : A ≠ 0 := fun h0 ↦ hQ0 (by simp [hAB, h0])
  have hB0 : B ≠ 0 := fun h0 ↦ hQ0 (by simp [hAB, h0])
  have hAB_hom : (A * B).IsHomogeneous 2 := hAB ▸ hQ
  have hA_hom : A.IsHomogeneous A.totalDegree := hAB_hom.of_mul_left hB0
  have hB_hom : B.IsHomogeneous B.totalDegree := hAB_hom.of_mul_right hA0
  have hdeg_sum : A.totalDegree + B.totalDegree = 2 := by
    have hd := congrArg totalDegree hAB
    rw [hQ.totalDegree hQ0, totalDegree_mul_of_isDomain hA0 hB0] at hd
    exact hd.symm
  have unit_of_deg0 {P : PlanePoly} (hP0 : P ≠ 0) (hd : P.totalDegree = 0) : IsUnit P := by
    rw [totalDegree_eq_zero_iff_eq_C] at hd
    exact hd ▸ (isUnit_iff_ne_zero.mpr fun hc ↦ hP0 (by rw [hd, hc, map_zero])).map C
  by_cases hdA : A.totalDegree = 0
  · exact Or.inl (unit_of_deg0 hA0 hdA)
  by_cases hdB : B.totalDegree = 0
  · exact Or.inr (unit_of_deg0 hB0 hdB)
  have hdA1 : A.IsHomogeneous 1 := by rwa [show A.totalDegree = 1 by omega] at hA_hom
  have hdB1 : B.IsHomogeneous 1 := by rwa [show B.totalDegree = 1 by omega] at hB_hom
  let a : Fin 3 → ℂ := fun i ↦ A.coeff (Finsupp.single i 1)
  let b : Fin 3 → ℂ := fun i ↦ B.coeff (Finsupp.single i 1)
  have hA_eq : A = C (a 0) * X 0 + C (a 1) * X 1 + C (a 2) * X 2 := by
    have h := (homogeneousComponent_eq_self hdA1).symm.trans (homogeneousComponent_one_eq_sum A)
    simpa [a, Fin.sum_univ_three, smul_eq_C_mul, add_assoc] using h
  have hB_eq : B = C (b 0) * X 0 + C (b 1) * X 1 + C (b 2) * X 2 := by
    have h := (homogeneousComponent_eq_self hdB1).symm.trans (homogeneousComponent_one_eq_sum B)
    simpa [b, Fin.sum_univ_three, smul_eq_C_mul, add_assoc] using h
  exfalso
  have hex_v : ∃ v : Fin 3 → ℂ, v ≠ 0 ∧ eval v A = 0 ∧ eval v B = 0 := by
    let w : Fin 3 → ℂ :=
      ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]
    by_cases hw : w ≠ 0
    · refine ⟨w, hw, ?_, ?_⟩
      · rw [hA_eq]; simp [w]; ring
      · rw [hB_eq]; simp [w]; ring
    · push Not at hw
      have hw0 : a 1 * b 2 = a 2 * b 1 := sub_eq_zero.mp (congrFun hw 0)
      have hw1 : a 2 * b 0 = a 0 * b 2 := sub_eq_zero.mp (congrFun hw 1)
      have hw2 : a 0 * b 1 = a 1 * b 0 := sub_eq_zero.mp (congrFun hw 2)
      have ha_ne : ∃ i₀ : Fin 3, a i₀ ≠ 0 := by
        by_contra! hall; apply hA0; rw [hA_eq]; simp [hall]
      obtain ⟨i₀, hi₀⟩ := ha_ne
      fin_cases i₀
      · change a 0 ≠ 0 at hi₀
        by_cases ha1 : a 1 ≠ 0
        · refine ⟨![-a 1, a 0, 0], fun h0 ↦ hi₀ (by simpa using congrFun h0 1), ?_, ?_⟩
          · rw [hA_eq]; simp; ring
          · have hb_ev : eval ![-a 1, a 0, 0] B = -b 0 * a 1 + b 1 * a 0 := by rw [hB_eq]; simp
            rw [hb_ev]; apply mul_left_cancel₀ hi₀; rw [mul_zero]; linear_combination a 0 * hw2
        · push Not at ha1
          refine ⟨![-a 2, 0, a 0], fun h0 ↦ hi₀ (by simpa using congrFun h0 2), ?_, ?_⟩
          · rw [hA_eq]; simp; ring
          · have hb_ev : eval ![-a 2, 0, a 0] B = -b 0 * a 2 + b 2 * a 0 := by rw [hB_eq]; simp
            rw [hb_ev]; apply mul_left_cancel₀ hi₀; rw [mul_zero]; linear_combination -a 0 * hw1
      · change a 1 ≠ 0 at hi₀
        refine ⟨![-a 1, a 0, 0], fun h0 ↦ hi₀ (by simpa using congrFun h0 0), ?_, ?_⟩
        · rw [hA_eq]; simp; ring
        · have hb_ev : eval ![-a 1, a 0, 0] B = -b 0 * a 1 + b 1 * a 0 := by rw [hB_eq]; simp
          rw [hb_ev]; apply mul_left_cancel₀ hi₀; rw [mul_zero]; linear_combination a 1 * hw2
      · change a 2 ≠ 0 at hi₀
        refine ⟨![-a 2, 0, a 0], fun h0 ↦ hi₀ (by simpa using congrFun h0 0), ?_, ?_⟩
        · rw [hA_eq]; simp; ring
        · have hb_ev : eval ![-a 2, 0, a 0] B = -b 0 * a 2 + b 2 * a 0 := by rw [hB_eq]; simp
          rw [hb_ev]; apply mul_left_cancel₀ hi₀; rw [mul_zero]; linear_combination -a 2 * hw1
  obtain ⟨v, hv, hvA, hvB⟩ := hex_v
  have hmem : Projectivization.mk ℂ v hv ∈ projSingLocus Q := by
    rw [mem_projSingLocus_iff_forall_pderiv hQ (by omega)]
    intro i
    rw [mem_projZeroLocus_mk hQ.pderiv v hv, hAB, pderiv_mul]
    simp [hvA, hvB]
  rw [hsing] at hmem
  exact hmem

/-- Degree-`1` homogeneous component of `a₀ X₀ + a₁ X₁ + Q` when `Q` is homogeneous of degree
`2`. -/
theorem homogeneousComponent_one_of_eq_linear_add_quad {P Q : MvPolynomial (Fin 2) ℂ} {a₀ a₁ : ℂ}
    (hQ : Q.IsHomogeneous 2) (hP : P = C a₀ * X 0 + C a₁ * X 1 + Q) :
    homogeneousComponent 1 P = C a₀ * X 0 + C a₁ * X 1 := by
  have h0 : (C a₀ * X 0 : MvPolynomial (Fin 2) ℂ).IsHomogeneous 1 := by
    simpa using (isHomogeneous_C (Fin 2) a₀).mul (isHomogeneous_X ℂ (0 : Fin 2))
  have h1 : (C a₁ * X 1 : MvPolynomial (Fin 2) ℂ).IsHomogeneous 1 := by
    simpa using (isHomogeneous_C (Fin 2) a₁).mul (isHomogeneous_X ℂ (1 : Fin 2))
  rw [hP, map_add, map_add, homogeneousComponent_eq_self h0, homogeneousComponent_eq_self h1,
    homogeneousComponent_of_mem hQ, ite_eq_right (by omega), add_zero]

private lemma linearIndependent_linear_pair_of_det_ne_zero {a₀ a₁ b₀ b₁ : ℂ}
    (hdet : a₀ * b₁ - a₁ * b₀ ≠ 0) :
    LinearIndependent ℂ
      ![(C a₀ * X 0 + C a₁ * X 1 : MvPolynomial (Fin 2) ℂ), C b₀ * X 0 + C b₁ * X 1] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_two] at hg
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    smul_eq_C_mul] at hg
  have hne01 : (Finsupp.single (1 : Fin 2) 1 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 := by
    intro h; exact Nat.one_ne_zero (by simpa using DFunLike.congr_fun h 1)
  have hc0 : g 0 * a₀ + g 1 * b₀ = 0 := by
    have h := congrArg (fun p : MvPolynomial (Fin 2) ℂ ↦ p.coeff (Finsupp.single 0 1)) hg
    simpa [coeff_C_mul, coeff_X, hne01] using h
  have hc1 : g 0 * a₁ + g 1 * b₁ = 0 := by
    have h := congrArg (fun p : MvPolynomial (Fin 2) ℂ ↦ p.coeff (Finsupp.single 1 1)) hg
    simpa [coeff_C_mul, coeff_X, hne01.symm] using h
  intro i
  fin_cases i
  · change g 0 = 0
    apply mul_left_cancel₀ hdet
    rw [mul_zero]; linear_combination b₁ * hc0 - b₀ * hc1
  · change g 1 = 0
    apply mul_left_cancel₀ hdet
    rw [mul_zero]; linear_combination -a₁ * hc0 + a₀ * hc1

/-- Chart criterion for an ordinary `b.card`-fold singularity of a curve arrangement. -/
theorem isOrdinarySingularityAt_arrangementPoly_of_chartPoly
    {ι : Type*} {s : Finset ι} {deg : ι → ℕ} {C : ι → PlanePoly}
    (hC : IsCurveArrangement s deg C) {p : ProjPlane} {A : GL (Fin 3) ℂ}
    (hA : IsFrameAt A p) {b : Finset ι} (hb : pointBranchFinset s C p = b)
    (hb_card : 2 ≤ b.card)
    {v : ι → Fin 2 → ℂ}
    (hv : ∀ i ∈ b, MvPolynomial.homogeneousComponent 1 (chartPoly A (C i)) =
      MvPolynomial.C (v i 0) * MvPolynomial.X 0 + MvPolynomial.C (v i 1) * MvPolynomial.X 1)
    (hdet : (b : Set ι).Pairwise fun i j ↦ v i 0 * v j 1 - v i 1 * v j 0 ≠ 0) :
    IsOrdinarySingularityAt b.card p (arrangementPoly s C) := by
  classical
  rw [isOrdinarySingularityAt_iff_chartGerm hA hC.isHomogeneous]
  let s₂ := s.filter (fun i ↦ p ∉ projZeroLocus (C i))
  have hs_part : b ∪ s₂ = s ∧ Disjoint b s₂ := by
    rw [← hb]
    refine ⟨?_, Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1⟩
    ext i; simp only [s₂, Finset.mem_union, Finset.mem_filter, mem_pointBranchFinset_iff]; tauto
  have hunit : IsUnit (∏ i ∈ s₂, chartGerm A (C i)) :=
    Finset.prod_induction _ (p := IsUnit) (fun _ _ ha hb' ↦ ha.mul hb') isUnit_one fun i hi ↦ by
      have hi' := Finset.mem_filter.mp hi
      by_contra hnu
      exact hi'.2
        ((mem_projZeroLocus_iff_not_isUnit_chartGerm hA (hC.1 i hi'.1).isHomogeneous).mpr hnu)
  have hgerm_eq : chartGerm A (arrangementPoly s C) =
      (∏ i ∈ s₂, chartGerm A (C i)) * ∏ i ∈ b, chartGerm A (C i) := by
    calc chartGerm A (arrangementPoly s C)
        = chartGerm A (∏ i ∈ b ∪ s₂, C i) := by rw [arrangementPoly_def, hs_part.1]
      _ = chartGerm A ((∏ i ∈ b, C i) * ∏ i ∈ s₂, C i) := by rw [Finset.prod_union hs_part.2]
      _ = (∏ i ∈ s₂, chartGerm A (C i)) * ∏ i ∈ b, chartGerm A (C i) := by
          rw [chartGerm_mul, chartGerm_prod, chartGerm_prod, mul_comm]
  have htaylor_eq : taylorMvPowerSeries (chartGerm A (arrangementPoly s C)) =
      taylorMvPowerSeries (∏ i ∈ s₂, chartGerm A (C i)) *
        ∏ i ∈ b, taylorMvPowerSeries (chartGerm A (C i)) := by
    rw [hgerm_eq, map_mul taylorMvPowerSeries,
      map_prod taylorMvPowerSeries, map_prod taylorMvPowerSeries]
  rw [htaylor_eq]
  refine (isOrdinarySingularity_prod_isSmoothBranch
    (s := b)
    (u := taylorMvPowerSeries (∏ i ∈ s₂, chartGerm A (C i)))
    (g := fun i ↦ taylorMvPowerSeries (chartGerm A (C i)))
    (hunit.map taylorMvPowerSeries.toRingHom)
    (fun i hi ↦ ?_) hb_card).mpr fun i hi j hj hij ↦ ?_
  · have hi' : i ∈ s ∧ p ∈ projZeroLocus (C i) :=
      mem_pointBranchFinset_iff.mp (hb ▸ hi)
    exact (isSmoothBranchAt_iff_chartGerm hA (hC.1 i hi'.1).isHomogeneous).mp
      ((hC.1 i hi'.1).isSmoothBranchAt hi'.2)
  · have hpart (k : ι) (hk : k ∈ b) :
        MvPowerSeries.homogeneousComponentPolynomial 1
            (taylorMvPowerSeries (chartGerm A (C k))) =
          MvPolynomial.C (v k 0) * MvPolynomial.X 0 +
            MvPolynomial.C (v k 1) * MvPolynomial.X 1 := by
      rw [chartGerm_def, taylorMvPowerSeries_ofMvPolynomial,
        homogeneousComponentPolynomial_coe_mvPolynomial, hv k hk]
    dsimp only
    rw [hpart i hi, hpart j hj]
    exact linearIndependent_linear_pair_of_det_ne_zero (hdet hi hj hij)

/-- Characterization of the branch finset `pointBranchFinset s C p` via a subset `b ⊆ s`. -/
theorem pointBranchFinset_eq_of_iff {ι : Type*} (s b : Finset ι)
    (C : ι → PlanePoly) (p : ProjPlane) (hb : b ⊆ s)
    (hiff : ∀ i ∈ s, p ∈ projZeroLocus (C i) ↔ i ∈ b) :
    pointBranchFinset s C p = b := by
  ext i
  rw [mem_pointBranchFinset_iff]
  exact ⟨fun ⟨hi, hp⟩ ↦ (hiff i hi).mp hp, fun hib ↦ ⟨hb hib, (hiff i (hb hib)).mpr hib⟩⟩

/-- Characterization of the finite projective singular locus `projSingFinset` via multiplicity
`≥ 2`. -/
theorem projSingFinset_eq_of_iff {ι : Type*} (s : Finset ι) {deg : ι → ℕ}
    {C : ι → PlanePoly} (hC : IsCurveArrangement s deg C) (hs : s.Nonempty)
    (S : Finset ProjPlane) (hiff : ∀ p : ProjPlane, 2 ≤ pointMult s C p ↔ p ∈ S) :
    projSingFinset (arrangementPoly s C) = S := by
  ext p
  rw [mem_projSingFinset_iff hC.isHomogeneous (hC.one_le_sum_deg hs) hC.squarefree,
    hC.mem_projSingLocus_iff_two_le_pointMult, hiff p]

/-- Hilbert--Burch freeness and `mdr` from a cross-product identity `ρ₁ × ρ₂ = C c • ∇f`. -/
theorem isFreePlaneCurve_and_mdr_of_crossProduct_eq {d d₁ d₂ : ℕ} {f : PlanePoly}
    (hf : f.IsHomogeneous d) (hd : 1 ≤ d) (hsq : Squarefree f)
    {ρ₁ ρ₂ : Fin 3 → PlanePoly}
    (hρ₁_hom : ∀ i : Fin 3, (ρ₁ i).IsHomogeneous d₁)
    (hρ₂_hom : ∀ i : Fin 3, (ρ₂ i).IsHomogeneous d₂)
    (hle : d₁ ≤ d₂) {c : ℂ} (hc : c ≠ 0)
    (hcr : crossProduct ρ₁ ρ₂ =
      (MvPolynomial.C c : PlanePoly) • fun i : Fin 3 ↦ MvPolynomial.pderiv i f) :
    IsFreePlaneCurve d f ∧ mdr f = d₁ := by
  have hcC : (MvPolynomial.C c : PlanePoly) ≠ 0 := fun h ↦
    hc (MvPolynomial.C_injective (Fin 3) ℂ (by simpa using h))
  have hsyz1 : ρ₁ ∈ jacobianSyzygyPiece f d₁ := by
    rw [mem_jacobianSyzygyPiece_iff, mem_jacobianSyzygySubmodule_iff]
    refine ⟨hρ₁_hom, mul_left_cancel₀ hcC ?_⟩
    rw [mul_zero, Finset.mul_sum]
    calc (∑ i : Fin 3, MvPolynomial.C c * (ρ₁ i * MvPolynomial.pderiv i f))
        = ∑ i : Fin 3, ρ₁ i * crossProduct ρ₁ ρ₂ i := Finset.sum_congr rfl fun i _ ↦ by
            have hi := congrFun hcr i
            simp only [Pi.smul_apply, smul_eq_mul] at hi
            rw [hi]; ring
      _ = 0 := dot_self_cross ρ₁ ρ₂
  have hsyz2 : ρ₂ ∈ jacobianSyzygyPiece f d₂ := by
    rw [mem_jacobianSyzygyPiece_iff, mem_jacobianSyzygySubmodule_iff]
    refine ⟨hρ₂_hom, mul_left_cancel₀ hcC ?_⟩
    rw [mul_zero, Finset.mul_sum]
    calc (∑ i : Fin 3, MvPolynomial.C c * (ρ₂ i * MvPolynomial.pderiv i f))
        = ∑ i : Fin 3, ρ₂ i * crossProduct ρ₁ ρ₂ i := Finset.sum_congr rfl fun i _ ↦ by
            have hi := congrFun hcr i
            simp only [Pi.smul_apply, smul_eq_mul] at hi
            rw [hi]; ring
      _ = 0 := dot_cross_self ρ₁ ρ₂
  exact ⟨isFreePlaneCurve_of_crossProduct_eq hf hd hsq hc hcr,
    mdr_eq_of_crossProduct_eq hf hd hsq hsyz1 hsyz2 hle hc hcr⟩

/-- Membership of `infYPt = [0 : 1 : 0]` in `projZeroLocus f` is `f(0, 1, 0) = 0`. -/
theorem mem_projZeroLocus_infYPt {d : ℕ} {f : PlanePoly} (hf : f.IsHomogeneous d) :
    infYPt ∈ projZeroLocus f ↔ eval ![0, 1, 0] f = 0 :=
  mem_projZeroLocus_mk hf ![0, 1, 0] _

/-- Membership of `infDiagPt m = [1 : m : 0]` in `projZeroLocus f` is `f(1, m, 0) = 0`. -/
theorem mem_projZeroLocus_infDiagPt {d : ℕ} {f : PlanePoly} (hf : f.IsHomogeneous d) (m : ℂ) :
    infDiagPt m ∈ projZeroLocus f ↔ eval ![1, m, 0] f = 0 :=
  mem_projZeroLocus_mk hf ![1, m, 0] _

/-- Coordinate monomial `X i` in `ℂ[X₀, X₁, X₂]` is homogeneous of degree `1`. -/
theorem isHomogeneous_X_three (i : Fin 3) : (X i : PlanePoly).IsHomogeneous 1 :=
  isHomogeneous_X ℂ i

/-- Scaled linear monomial `C c * X i` in `ℂ[X₀, X₁, X₂]` is homogeneous of degree `1`. -/
theorem isHomogeneous_C_mul_X_three (c : ℂ) (i : Fin 3) :
    (C c * X i : PlanePoly).IsHomogeneous 1 := by
  simpa using (isHomogeneous_C (Fin 3) c).mul (isHomogeneous_X ℂ i)

/-- Pure quadratic monomial `C c * X i ^ 2` in `ℂ[X₀, X₁, X₂]` is homogeneous of degree `2`. -/
theorem isHomogeneous_C_mul_X_sq (c : ℂ) (i : Fin 3) :
    (C c * X i ^ 2 : PlanePoly).IsHomogeneous 2 := by
  simpa using (isHomogeneous_C (Fin 3) c).mul ((isHomogeneous_X ℂ i).pow 2)

/-- Mixed quadratic monomial `C c * X i * X j` in `ℂ[X₀, X₁, X₂]` is homogeneous of degree `2`. -/
theorem isHomogeneous_C_mul_X_mul_X (c : ℂ) (i j : Fin 3) :
    (C c * X i * X j : PlanePoly).IsHomogeneous 2 := by
  simpa [mul_assoc] using (isHomogeneous_C (Fin 3) c).mul
    ((isHomogeneous_X ℂ i).mul (isHomogeneous_X ℂ j))

/-- Pairwise helper on `{a, b}` for a symmetric relation `R`. -/
theorem pairwise_pair_of_symm {α : Type*} [DecidableEq α] {a b : α} {R : α → α → Prop}
    (hsymm : ∀ x y, R x y → R y x) (hab : R a b) :
    (({a, b} : Finset α) : Set α).Pairwise R := by
  intro x hx y hy hxy
  simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact (hxy rfl).elim
  · exact hab
  · exact hsymm _ _ hab
  · exact (hxy rfl).elim

/-- Pairwise helper on `{a, b, c}` for a symmetric relation `R`. -/
theorem pairwise_triple_of_symm {α : Type*} [DecidableEq α] {a b c : α} {R : α → α → Prop}
    (hsymm : ∀ x y, R x y → R y x) (hab : R a b) (hac : R a c) (hbc : R b c) :
    (({a, b, c} : Finset α) : Set α).Pairwise R := by
  intro x hx y hy hxy
  simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  · exact (hxy rfl).elim
  · exact hab
  · exact hac
  · exact hsymm _ _ hab
  · exact (hxy rfl).elim
  · exact hbc
  · exact hsymm _ _ hac
  · exact hsymm _ _ hbc
  · exact (hxy rfl).elim

/-- Pairwise helper on `{a, b, c, d}` for a symmetric relation `R`. -/
theorem pairwise_quad_of_symm {α : Type*} [DecidableEq α] {a b c d : α} {R : α → α → Prop}
    (hsymm : ∀ x y, R x y → R y x)
    (hab : R a b) (hac : R a c) (had : R a d) (hbc : R b c) (hbd : R b d) (hcd : R c d) :
    (({a, b, c, d} : Finset α) : Set α).Pairwise R := by
  intro x hx y hy hxy
  simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
  · exact (hxy rfl).elim
  · exact hab
  · exact hac
  · exact had
  · exact hsymm _ _ hab
  · exact (hxy rfl).elim
  · exact hbc
  · exact hbd
  · exact hsymm _ _ hac
  · exact hsymm _ _ hbc
  · exact (hxy rfl).elim
  · exact hcd
  · exact hsymm _ _ had
  · exact hsymm _ _ hbd
  · exact hsymm _ _ hcd
  · exact (hxy rfl).elim

/-- Antisymmetry of nonvanishing `2 × 2` determinants for a `Fin 7`-indexed family of tangent
directions. -/
theorem det_two_symm (v : Fin 7 → Fin 2 → ℂ) (x y : Fin 7)
    (h : v x 0 * v y 1 - v x 1 * v y 0 ≠ 0) :
    v y 0 * v x 1 - v y 1 * v x 0 ≠ 0 := by
  intro h0; apply h; linear_combination -h0

/-- Antisymmetry of nonvanishing `2 × 2` determinants for an arbitrary family of tangent
directions. -/
theorem det_two_symm' {ι : Type*} (v : ι → Fin 2 → ℂ) (x y : ι)
    (h : v x 0 * v y 1 - v x 1 * v y 0 ≠ 0) :
    v y 0 * v x 1 - v y 1 * v x 0 ≠ 0 := by
  intro h0; apply h; linear_combination -h0

/-- Pullback criterion for an analytic $A_{2m - 1}$ singularity (`m ≥ 1`): if a local
biholomorphism `g` pulls `chartPoly A f` back near `0` to `u(z) (z₁ + a(z) z₀^m)(z₁ + b(z) z₀^m)`
with `u(0) ≠ 0` and `a(0) ≠ b(0)`, then `f` has an analytic $A_{2m - 1}$ singularity at `p`. -/
theorem isASingularityAt_of_pullback_unit_mul_branches {d m : ℕ} (hm : 1 ≤ m)
    {f : PlanePoly} (hf : f.IsHomogeneous d) {p : ProjPlane} {A : GL (Fin 3) ℂ}
    (hA : IsFrameAt A p) {g : (Fin 2 → ℂ) → (Fin 2 → ℂ)}
    (hg : IsLocalBiholomorphismAtZero g)
    {u a b : (Fin 2 → ℂ) → ℂ}
    (hu : AnalyticAt ℂ u 0) (ha : AnalyticAt ℂ a 0) (hb : AnalyticAt ℂ b 0)
    (hu0 : u 0 ≠ 0) (hab0 : a 0 ≠ b 0)
    (heq : ∀ᶠ z in 𝓝 (0 : Fin 2 → ℂ),
      eval (g z) (chartPoly A f) = u z * (z 1 + a z * z 0 ^ m) * (z 1 + b z * z 0 ^ m)) :
    IsASingularityAt (2 * m - 1) p f := by
  rw [isASingularityAt_iff_chartGerm hA hf,
    ← isAnalyticASingularity_pullbackAlgEquiv_iff hg]
  let pj (j : Fin 2) : (Fin 2 → ℂ) →L[ℂ] ℂ :=
    ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) j
  let s : (Fin 2 → ℂ) → ℂ := fun z ↦ (a z + b z) * (2 : ℂ)⁻¹
  let d_fn : (Fin 2 → ℂ) → ℂ := fun z ↦ (b z - a z) * (2 : ℂ)⁻¹
  have hs : AnalyticAt ℂ s 0 := (ha.add hb).mul analyticAt_const
  have hd_fn : AnalyticAt ℂ d_fn 0 := (hb.sub ha).mul analyticAt_const
  have hd0 : d_fn 0 ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hab0.symm) (inv_ne_zero two_ne_zero)
  let v : (Fin 2 → ℂ) → ℂ := fun z ↦ d_fn z ^ 2
  have hv : AnalyticAt ℂ v 0 := hd_fn.pow 2
  have hv0 : v 0 ≠ 0 := pow_ne_zero 2 hd0
  let n : ℕ := 2 * m
  have hn : 0 < n := by omega
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (v 0) hn
  have hc0 : c ≠ 0 := fun h0 ↦ hv0 (by rw [← hc, h0, zero_pow hn.ne'])
  let q : (Fin 2 → ℂ) → ℂ := fun z ↦ v z * (v 0)⁻¹
  have hq : AnalyticAt ℂ q 0 := hv.mul analyticAt_const
  have hq0 : q 0 = 1 := mul_inv_cancel₀ hv0
  let r : (Fin 2 → ℂ) → ℂ := fun z ↦ c * Complex.exp ((n : ℂ)⁻¹ * Complex.log (q z))
  have hr : AnalyticAt ℂ r 0 := analyticAt_const.mul
    (analyticAt_const.mul (hq.clog (hq0.symm ▸ Complex.one_mem_slitPlane))).cexp
  have hr0_eq : r 0 = c := by simp [r, hq0]
  have hr0 : r 0 ≠ 0 := hr0_eq.symm ▸ hc0
  have hr_pow : ∀ᶠ z in 𝓝 (0 : Fin 2 → ℂ), r z ^ n = d_fn z ^ 2 := by
    filter_upwards [hq.continuousAt.eventually_ne (hq0.symm ▸ one_ne_zero)] with z hqz
    change (c * Complex.exp ((n : ℂ)⁻¹ * Complex.log (q z))) ^ n = v z
    rw [mul_pow, hc, ← Complex.exp_nat_mul, ← mul_assoc,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), one_mul, Complex.exp_log hqz]
    dsimp [q]; rw [mul_comm (v z), mul_inv_cancel_left₀ hv0]
  let h : (Fin 2 → ℂ) → (Fin 2 → ℂ) := fun z ↦ ![r z * z 0, z 1 + s z * z 0 ^ m]
  have hh_an : AnalyticAt ℂ h 0 := by
    refine AnalyticAt.pi fun i ↦ ?_
    fin_cases i
    · exact hr.mul ((pj 0).analyticAt 0)
    · exact ((pj 1).analyticAt 0).add (hs.mul (((pj 0).analyticAt 0).pow m))
  have hh0 : h 0 = 0 := by ext i; fin_cases i <;> simp [h, zero_pow (by omega : m ≠ 0)]
  let s₀ : ℂ := if m = 1 then s 0 else 0
  let L : (Fin 2 → ℂ) ≃L[ℂ] (Fin 2 → ℂ) := ContinuousLinearEquiv.equivOfInverse
    (ContinuousLinearMap.pi ![r 0 • pj 0, pj 1 + s₀ • pj 0])
    (ContinuousLinearMap.pi ![(r 0)⁻¹ • pj 0, pj 1 - (s₀ * (r 0)⁻¹) • pj 0])
    (fun w ↦ by
      ext i; fin_cases i
      · simp [pj, ← mul_assoc, inv_mul_cancel₀ hr0]
      · simp [pj]; field_simp [hr0]; ring)
    (fun w ↦ by
      ext i; fin_cases i
      · simp [pj, ← mul_assoc, mul_inv_cancel₀ hr0]
      · simp [pj]; ring)
  have hpj (j : Fin 2) : HasFDerivAt (fun z : Fin 2 → ℂ ↦ z j) (pj j) 0 := (pj j).hasFDerivAt
  have hpow_fd : HasFDerivAt (fun z : Fin 2 → ℂ ↦ z 0 ^ m)
      ((if m = 1 then (1 : ℂ) else 0) • pj 0) 0 := by
    rcases eq_or_ne m 1 with rfl | hm1
    · simpa using hpj 0
    · have hp := (hpj 0).pow m
      have h0p : (0 : Fin 2 → ℂ) 0 ^ (m - 1) = 0 := zero_pow (by omega)
      rw [h0p, nsmul_zero, zero_smul] at hp
      simpa [hm1] using hp
  have hh_fd : fderiv ℂ h 0 = L := (hasFDerivAt_pi.mpr fun i ↦ by
    fin_cases i
    · have hm0 := hr.differentiableAt.hasFDerivAt.mul (hpj 0)
      have hz0 : (0 : Fin 2 → ℂ) 0 = 0 := rfl
      rw [hz0, zero_smul, add_zero] at hm0
      exact hm0
    · have hm1 := hs.differentiableAt.hasFDerivAt.mul hpow_fd
      have h0m : (0 : Fin 2 → ℂ) 0 ^ m = 0 := zero_pow (by omega)
      rw [h0m, zero_smul, add_zero] at hm1
      have hadd := (hpj 1).add hm1
      have hsm : s 0 • ((if m = 1 then (1 : ℂ) else 0) • pj 0) = s₀ • pj 0 := by
        by_cases hm1' : m = 1 <;> simp [s₀, hm1']
      rwa [hsm] at hadd).fderiv
  have hh : IsLocalBiholomorphismAtZero h := ⟨hh_an, hh0, L, hh_fd⟩
  let φ_rhs := analyticGerms.ofAnalyticAt u hu *
    pullbackAlgEquiv h hh (ofMvPolynomial (aSingularity (2 * m - 1)))
  have heq_germ : pullbackAlgEquiv g hg (chartGerm A f) = φ_rhs := by
    rw [chartGerm_def, pullbackAlgEquiv_apply, analyticGerms.pullbackAlgHom_apply,
      ofMvPolynomial_eq_ofAnalyticAt,
      analyticGerms.pullback_ofAnalyticAt g hg.1 hg.2.1]
    dsimp only [φ_rhs]
    rw [pullbackAlgEquiv_apply, analyticGerms.pullbackAlgHom_apply,
      ofMvPolynomial_eq_ofAnalyticAt,
      analyticGerms.pullback_ofAnalyticAt h hh.1 hh.2.1,
      ← analyticGerms.ofAnalyticAt_mul]
    refine analyticGerms.ofAnalyticAt_congr ?_
    filter_upwards [heq, hr_pow] with z hz hrz
    dsimp only [Function.comp_apply, Pi.mul_apply]
    rw [hz]
    have ha_ev : eval (h z) (aSingularity (2 * m - 1)) =
        (z 1 + s z * z 0 ^ m) ^ 2 - (r z * z 0) ^ (2 * m) := by
      simp [aSingularity_def, h, show 2 * m - 1 + 1 = 2 * m by omega]
    rw [ha_ev, mul_pow]
    change u z * (z 1 + a z * z 0 ^ m) * (z 1 + b z * z 0 ^ m) =
      u z * ((z 1 + s z * z 0 ^ m) ^ 2 - r z ^ n * z 0 ^ (2 * m))
    rw [hrz]
    dsimp only [s, d_fn]
    ring
  rw [heq_germ]
  have hu_unit : IsUnit (analyticGerms.ofAnalyticAt u hu) := by
    rw [analyticGerms.isUnit_iff, analyticGerms.eval_ofAnalyticAt]; exact hu0
  exact ((isAnalyticASingularity_aSingularity (2 * m - 1)).comp_biholomorphism
    hh).unit_mul hu_unit

end ProjectiveCharts

end Papers.arxiv_2412_08436
