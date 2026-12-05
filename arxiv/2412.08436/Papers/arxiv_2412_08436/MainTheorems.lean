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

public import Papers.arxiv_2412_08436.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Main Theorems: Terao-Type Factorizations and Combinatorial Constraints for $d$-Arrangements

Formalization of the main results of Piotr Pokora, *"On Poincaré polynomials for plane curves with
quasi-homogeneous singularities"* (`arXiv:2412.08436`, Bull. London Math. Soc. 2025):
1. Conic-line arrangements (`IsConicLineArrangement`), line arrangements (`IsLineArrangement`),
   and $d$-arrangements (`IsDArrangement`, Definition 1.7);
2. Proposition 3.1 (`conicLine_sum_poincare_coeff`, `\ref{ccc}`) and Main Theorem 1.5
   (`conicLine_combinatorialPoincarePoly_eq`, `conicLine_combinatorialPoincarePoly_splits`,
   `\ref{main}`), plus the $r \le 4$ variant without quasi-homogeneity assumptions;
3. Terao's Factorization Theorem for line arrangements (`lineArrangement_terao_factorization`,
   Theorem 1.3) and Remark 3.5 (`bettiPoly`, `combinatorialPoincarePoly_eq_bettiPoly_add`,
   `combinatorialPoincarePoly_eval_neg_one`, `\ref{euler}`);
4. Conic arrangements with $n_2, n_3, n_4$ ordinary singularities and $A_3, A_5, A_7$ singularities:
   Definition 3.6 (`conicArrangementPoincarePoly`), Proposition 3.7
   (`conicArrangement_aSing_coeff_eq`, `\eqref{con}`), and Theorem 1.6
   (`conicArrangement_aSing_poincare_eq`, `conicArrangement_aSing_poincare_splits`, `\ref{conics}`);
5. Theorem 1.8 (`dArrangement_free_ineq`, `\ref{dd}`) and Remark 3.11 on free $2$-arrangements
   (`twoArrangement_free_ineq`, `not_exists_free_twoArrangement_of_mult_le_four`).

## Main declarations
- `Papers.«arxiv-2412.08436».IsConicLineArrangement`, `IsLineArrangement`, `IsDArrangement`
- `Papers.«arxiv-2412.08436».conicLine_sum_poincare_coeff` (Proposition 3.1 / `\ref{ccc}`)
- `Papers.«arxiv-2412.08436».conicLine_combinatorialPoincarePoly_eq`,
  `conicLine_combinatorialPoincarePoly_splits` (Theorem 1.5 / `\ref{main}`)
- `Papers.«arxiv-2412.08436».lineArrangement_terao_factorization` (Theorem 1.3)
- `Papers.«arxiv-2412.08436».bettiPoly`, `combinatorialPoincarePoly_eq_bettiPoly_add`,
  `combinatorialPoincarePoly_eval_neg_one` (Remark 3.5 / `\ref{euler}`)
- `Papers.«arxiv-2412.08436».conicArrangementPoincarePoly`,
  `conicArrangement_aSing_coeff_eq`, `conicArrangement_aSing_poincare_eq`,
  `conicArrangement_aSing_poincare_splits`
  (Proposition 3.7 / `\eqref{con}` & Theorem 1.6 / `\ref{conics}`)
- `Papers.«arxiv-2412.08436».dArrangement_free_ineq` (Theorem 1.8 / `\ref{dd}`),
  `twoArrangement_free_ineq` (Remark 3.11)

## Source correspondence
- Section 1 (`source.tex`, lines 90--144): Theorem 1.3 (`lineArrangement_terao_factorization`),
  Theorem 1.5 (`\ref{main}`, `conicLine_combinatorialPoincarePoly_eq`, `_splits`), Theorem 1.6
  (`\ref{conics}`, `conicArrangement_aSing_poincare_eq`, `_splits`), Definition 1.7
  (`IsDArrangement`), Theorem 1.8 (`\ref{dd}`, `dArrangement_free_ineq`).
- Section 3 (`source.tex`, lines 197--362): Proposition 3.1 (`\ref{ccc}`,
  `conicLine_sum_poincare_coeff`), Theorem 1.5 proof (`conicLine_combinatorialPoincarePoly_eq`),
  Remark 3.5 (`\ref{euler}`, `bettiPoly`, `combinatorialPoincarePoly_eq_bettiPoly_add`,
  `combinatorialPoincarePoly_eval_neg_one`), Definition 3.6 (`conicArrangementPoincarePoly`),
  Proposition 3.7 (`\eqref{con}`, `conicArrangement_aSing_coeff_eq`), Theorem 1.6 proof
  (`conicArrangement_aSing_poincare_eq`), Theorem 1.8 proof (`dArrangement_free_ineq`), and
  Remark 3.11 (`twoArrangement_free_ineq`).

## Formalization notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2412_08436

open Finset MvPolynomial
open TauCeti (analyticGerms)
open scoped BigOperators MvPowerSeries

/-! ### 1. Conic-line arrangements, line arrangements, and $d$-arrangements -/

section ArrangementClasses

/-- A **conic-line arrangement** is a plane curve arrangement whose irreducible components are
lines (`deg i = 1`) and smooth conics (`deg i = 2`). -/
def IsConicLineArrangement {ι : Type*} (s : Finset ι) (deg : ι → ℕ) (C : ι → PlanePoly) : Prop :=
  IsCurveArrangement s deg C ∧ ∀ i ∈ s, deg i = 1 ∨ deg i = 2

theorem isConicLineArrangement_iff {ι : Type*} (s : Finset ι) (deg : ι → ℕ)
    (C : ι → PlanePoly) :
    IsConicLineArrangement s deg C ↔ IsCurveArrangement s deg C ∧ ∀ i ∈ s, deg i = 1 ∨ deg i = 2 :=
  Iff.rfl

/-- A **line arrangement** is a plane curve arrangement all of whose components have degree `1`. -/
def IsLineArrangement {ι : Type*} (s : Finset ι) (C : ι → PlanePoly) : Prop :=
  IsCurveArrangement s (fun _ ↦ 1) C

theorem isLineArrangement_iff {ι : Type*} (s : Finset ι) (C : ι → PlanePoly) :
    IsLineArrangement s C ↔ IsCurveArrangement s (fun _ ↦ 1) C := Iff.rfl

/-- Every line arrangement is a conic-line arrangement. -/
theorem IsLineArrangement.isConicLineArrangement {ι : Type*} {s : Finset ι} {C : ι → PlanePoly}
    (hL : IsLineArrangement s C) : IsConicLineArrangement s (fun _ ↦ 1) C :=
  ⟨hL, fun _ _ ↦ Or.inl rfl⟩

/-- A **$d$-arrangement** is a curve arrangement $\mathcal{C} = \{C_1, \dots, C_k\} \subset
\mathbb{P}^2_{\mathbb{C}}$ such that all curves $C_i$ are smooth of the same degree $d \ge 1$
and all intersection points of $\mathcal{C}$ are ordinary singularities. -/
def IsDArrangement {ι : Type*} (d : ℕ) (s : Finset ι) (C : ι → PlanePoly) : Prop :=
  1 ≤ d ∧ IsCurveArrangement s (fun _ ↦ d) C ∧ HasOnlyOrdinarySingularities s C

theorem isDArrangement_iff {ι : Type*} (d : ℕ) (s : Finset ι) (C : ι → PlanePoly) :
    IsDArrangement d s C ↔
      1 ≤ d ∧ IsCurveArrangement s (fun _ ↦ d) C ∧ HasOnlyOrdinarySingularities s C := Iff.rfl

private lemma finsupp_sum_three_of_isHomogeneous_one {F : PlanePoly} (hF : F.IsHomogeneous 1)
    {m : Fin 3 →₀ ℕ} (hm : m ∈ F.support) : m 0 + m 1 + m 2 = 1 := by
  have h := hF (mem_support_iff.mp hm)
  rw [Finsupp.weight_apply, Finsupp.sum] at h
  rw [Finset.sum_subset (Finset.subset_univ _)
    (fun i _ hi ↦ by simp [Finsupp.notMem_support_iff.mp hi]), Fin.sum_univ_three] at h
  simpa using h

private lemma dehomogenize_isHomogeneous_one {F : PlanePoly} (hF : F.IsHomogeneous 1)
    (hF0 : eval (![0, 0, 1] : Fin 3 → ℂ) F = 0) :
    (TauCeti.dehomogenize (2 : Fin 3) F).IsHomogeneous 1 := by
  classical
  have hcoeff2 : F.coeff (Finsupp.single 2 1) = 0 := by
    have hev : eval (![0, 0, 1] : Fin 3 → ℂ) F = F.coeff (Finsupp.single 2 1) := by
      rw [F.as_sum, map_sum, Finset.sum_eq_single (Finsupp.single 2 1)]
      · rw [monomial_eq, map_mul, eval_C, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
          Fin.prod_univ_three]
        simp
      · intro m hm hne
        rw [monomial_eq, map_mul, eval_C, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
          Fin.prod_univ_three]
        have hdeg := finsupp_sum_three_of_isHomogeneous_one hF hm
        have hm2 : m 2 = 0 := by
          by_contra h2
          exact hne (Finsupp.ext fun i ↦ by fin_cases i <;> simp <;> omega)
        have h01 : m 0 ≠ 0 ∨ m 1 ≠ 0 := by omega
        rcases h01 with h0 | h1
        · simp [zero_pow h0]
        · simp [zero_pow h1]
      · intro hnot; simp [notMem_support_iff.mp hnot]
    exact hev.symm.trans hF0
  rw [F.as_sum, map_sum]
  refine IsHomogeneous.sum _ _ _ fun m hm ↦ ?_
  have hdeg := finsupp_sum_three_of_isHomogeneous_one hF hm
  have hm2 : m 2 = 0 := by
    by_contra h2
    have heq : m = Finsupp.single 2 1 :=
      Finsupp.ext fun i ↦ by fin_cases i <;> simp <;> omega
    exact mem_support_iff.mp hm (heq ▸ hcoeff2)
  rw [monomial_eq, map_mul, algHom_C, algebraMap_eq,
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
    Fin.prod_univ_three, map_mul, map_mul, map_pow, map_pow, map_pow]
  have hX0 : TauCeti.dehomogenize (R := ℂ) (2 : Fin 3) (X 0) = X 0 := by
    rw [TauCeti.dehomogenize_X]; rfl
  have hX1 : TauCeti.dehomogenize (R := ℂ) (2 : Fin 3) (X 1) = X 1 := by
    rw [TauCeti.dehomogenize_X]; rfl
  have hX2 : TauCeti.dehomogenize (R := ℂ) (2 : Fin 3) (X 2) = 1 := by
    rw [TauCeti.dehomogenize_X]; simp
  rw [hX0, hX1, hX2, hm2, pow_zero, mul_one]
  have h01 : (m 0 = 1 ∧ m 1 = 0) ∨ (m 0 = 0 ∧ m 1 = 1) := by omega
  rcases h01 with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · simp [h0, h1, (isHomogeneous_X ℂ (0 : Fin 2)).C_mul _]
  · simp [h0, h1, (isHomogeneous_X ℂ (1 : Fin 2)).C_mul _]

private lemma not_associated_dehomogenize_of_ne_projZeroLocus {L₁ L₂ : PlanePoly}
    (h₁ : IsSmoothPlaneCurve 1 L₁) (h₂ : IsSmoothPlaneCurve 1 L₂)
    (hne : projZeroLocus L₁ ≠ projZeroLocus L₂)
    {A : GL (Fin 3) ℂ} {p : ProjPlane} (hA : IsFrameAt A p)
    (hp₁ : p ∈ projZeroLocus L₁) (hp₂ : p ∈ projZeroLocus L₂) :
    ¬ Associated (TauCeti.dehomogenize (2 : Fin 3) (linearSubst A.1 L₁))
      (TauCeti.dehomogenize (2 : Fin 3) (linearSubst A.1 L₂)) := by
  let δ := TauCeti.dehomogenize (R := ℂ) (2 : Fin 3)
  rintro ⟨u, hu⟩
  obtain ⟨c, hc0, hc_eq⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp (Units.isUnit u)
  let F₁ := linearSubst A.1 L₁
  let F₂ := linearSubst A.1 L₂
  have hF₁ : F₁.IsHomogeneous 1 := (isHomogeneous_linearSubst_iff A).mpr h₁.isHomogeneous
  have hF₂ : F₂.IsHomogeneous 1 := (isHomogeneous_linearSubst_iff A).mpr h₂.isHomogeneous
  have hev0 (L : PlanePoly) (hL : L.IsHomogeneous 1) (hp : p ∈ projZeroLocus L) :
      eval (![0, 0, 1] : Fin 3 → ℂ) (linearSubst A.1 L) = 0 := by
    rw [eval_linearSubst]; exact (mem_projZeroLocus_mk hL _ _).mp (hA.symm ▸ hp)
  have h_rehom (F : PlanePoly) (hF : F.IsHomogeneous 1)
      (hF0 : eval (![0, 0, 1] : Fin 3 → ℂ) F = 0) :
      rename (2 : Fin 3).succAbove (δ F) = F := by
    have hcoeff2 : F.coeff (Finsupp.single 2 1) = 0 := by
      have hev : eval (![0, 0, 1] : Fin 3 → ℂ) F = F.coeff (Finsupp.single 2 1) := by
        rw [F.as_sum, map_sum, Finset.sum_eq_single (Finsupp.single 2 1)]
        · rw [monomial_eq, map_mul, eval_C, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
            Fin.prod_univ_three]; simp
        · intro m hm hne'
          rw [monomial_eq, map_mul, eval_C, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
            Fin.prod_univ_three]
          have hdeg := finsupp_sum_three_of_isHomogeneous_one hF hm
          have hm2 : m 2 = 0 := by
            by_contra h2'
            exact hne' (Finsupp.ext fun i ↦ by fin_cases i <;> simp <;> omega)
          have h01 : m 0 ≠ 0 ∨ m 1 ≠ 0 := by omega
          rcases h01 with h0 | h1
          · simp [zero_pow h0]
          · simp [zero_pow h1]
        · intro hnot; simp [notMem_support_iff.mp hnot]
      exact hev.symm.trans hF0
    have hX0 : δ (X 0) = X 0 := by dsimp [δ]; rw [TauCeti.dehomogenize_X]; rfl
    have hX1 : δ (X 1) = X 1 := by dsimp [δ]; rw [TauCeti.dehomogenize_X]; rfl
    calc rename (2 : Fin 3).succAbove (δ F)
        = rename (2 : Fin 3).succAbove (δ (∑ m ∈ F.support, monomial m (F.coeff m))) := by
            conv_lhs => rw [F.as_sum]
      _ = ∑ m ∈ F.support, rename (2 : Fin 3).succAbove (δ (monomial m (F.coeff m))) := by
            rw [map_sum, map_sum]
      _ = ∑ m ∈ F.support, monomial m (F.coeff m) := by
            refine Finset.sum_congr rfl fun m hm ↦ ?_
            have hdeg := finsupp_sum_three_of_isHomogeneous_one hF hm
            have hm2 : m 2 = 0 := by
              by_contra h2'
              have heq : m = Finsupp.single 2 1 :=
                Finsupp.ext fun i ↦ by fin_cases i <;> simp <;> omega
              exact mem_support_iff.mp hm (heq ▸ hcoeff2)
            rw [monomial_eq, map_mul, map_mul, algHom_C, algebraMap_eq, rename_C,
              Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three,
              hm2, pow_zero, mul_one, map_mul, map_pow, map_pow, hX0, hX1,
              map_mul, map_pow, map_pow, rename_X, rename_X]
            rfl
      _ = F := F.as_sum.symm
  have hF1_eq := h_rehom F₁ hF₁ (hev0 L₁ h₁.isHomogeneous hp₁)
  have hF2_eq := h_rehom F₂ hF₂ (hev0 L₂ h₂.isHomogeneous hp₂)
  have hrel : C c * L₁ = L₂ := by
    have h1 : linearSubst A.1 (C c * L₁) = linearSubst A.1 L₂ := by
      rw [map_mul, algHom_C, algebraMap_eq]
      change C c * F₁ = F₂
      calc C c * F₁ = C c * rename (2 : Fin 3).succAbove (δ F₁) := by rw [hF1_eq]
        _ = rename (2 : Fin 3).succAbove (C c * δ F₁) := by rw [map_mul, rename_C]
        _ = rename (2 : Fin 3).succAbove (δ F₂) := by rw [mul_comm, ← hc_eq, hu]
        _ = F₂ := hF2_eq
    have h2 := congrArg (linearSubst A.1⁻¹) h1
    rwa [← linearSubst_mul_apply, ← linearSubst_mul_apply, ← Matrix.GeneralLinearGroup.coe_inv,
      ← Units.val_mul, mul_inv_cancel, Units.val_one, linearSubst_one, AlgHom.id_apply,
      AlgHom.id_apply] at h2
  apply hne; rw [← hrel, projZeroLocus_C_mul hc0.ne_zero]

/-- Every line arrangement automatically admits only ordinary quasi-homogeneous singularities. -/
theorem IsLineArrangement.hasOnlyOrdinaryQuasiHomogeneousSingularities {ι : Type*}
    {s : Finset ι} {C : ι → PlanePoly} (hL : IsLineArrangement s C) :
    HasOnlyOrdinaryQuasiHomogeneousSingularities s C := by
  classical
  intro p hp
  obtain ⟨u, hu, heq⟩ := hL.exists_unit_mul_prod_localGermAt p
  let s₁ := pointBranchFinset s C p
  have hs_card : 2 ≤ s₁.card := (hL.mem_projSingLocus_iff_two_le_pointMult p).mp hp
  let A := frameAt p
  have hA : IsFrameAt A p := isFrameAt_frameAt p
  have hF0 (i : ι) (hi : i ∈ s₁) :
      eval (![0, 0, 1] : Fin 3 → ℂ) (linearSubst A.1 (C i)) = 0 := by
    have hi' := mem_pointBranchFinset_iff.mp hi
    rw [eval_linearSubst]
    exact (mem_projZeroLocus_mk (hL.1 i hi'.1).isHomogeneous _ _).mp (hA.symm ▸ hi'.2)
  let Q : ι → MvPolynomial (Fin 2) ℂ := fun i ↦ chartPoly A (C i)
  have hQ_hom (i : ι) (hi : i ∈ s₁) : (Q i).IsHomogeneous 1 := by
    have hi' := mem_pointBranchFinset_iff.mp hi
    rw [show Q i = TauCeti.dehomogenize (2 : Fin 3) (linearSubst A.1 (C i)) from
      chartPoly_eq_dehomogenize_linearSubst A (C i)]
    exact dehomogenize_isHomogeneous_one
      ((isHomogeneous_linearSubst_iff A).mpr (hL.1 i hi'.1).isHomogeneous) (hF0 i hi)
  have hQ_ne (i : ι) (hi : i ∈ s₁) : Q i ≠ 0 := by
    intro h0
    have hsm := (hL.1 i (mem_pointBranchFinset_iff.mp hi).1).isSmoothBranchAt
      (mem_pointBranchFinset_iff.mp hi).2
    rw [isSmoothBranchAt_def, localGermAt_def, chartGerm_def,
      show chartPoly (frameAt p) (C i) = Q i from rfl, h0, map_zero,
      isSmoothBranch_iff] at hsm
    simp at hsm
  let P : MvPolynomial (Fin 2) ℂ := ∏ i ∈ s₁, Q i
  have hP_hom : P.IsHomogeneous s₁.card := by
    simpa [Finset.sum_const, smul_eq_mul, mul_one] using
      IsHomogeneous.prod s₁ Q (fun _ ↦ 1) hQ_hom
  have hgerm_eq : localGermAt p (arrangementPoly s C) = u * ofMvPolynomial P := by
    rw [heq]; congr 1
    rw [map_prod]
    exact Finset.prod_congr rfl fun i _ ↦ rfl
  have hP_sq : Squarefree P := by
    have hprime (i : ι) (hi : i ∈ s₁) : Prime (Q i) :=
      prime_of_isHomogeneous_one (hQ_hom i hi) (hQ_ne i hi)
    have hna : (s₁ : Set ι).Pairwise fun i j ↦ ¬ Associated (Q i) (Q j) := by
      intro i hi j hj hij
      have hi' := mem_pointBranchFinset_iff.mp hi
      have hj' := mem_pointBranchFinset_iff.mp hj
      have hne := hL.2 (Finset.mem_coe.mpr hi'.1) (Finset.mem_coe.mpr hj'.1) hij
      simpa only [Q, chartPoly_eq_dehomogenize_linearSubst] using
        not_associated_dehomogenize_of_ne_projZeroLocus
          (hL.1 i hi'.1) (hL.1 j hj'.1) hne hA hi'.2 hj'.2
    have hsq_prod : ∀ t : Finset ι, (∀ i ∈ t, Prime (Q i)) →
        ((t : Set ι).Pairwise fun i j ↦ ¬ Associated (Q i) (Q j)) → Squarefree (∏ i ∈ t, Q i) := by
      intro t
      induction t using Finset.induction_on with
      | empty => intro _ _; simp
      | @insert a t hat ih =>
        intro hpt hnat
        have hpa := hpt a (Finset.mem_insert_self a t)
        have hpt' : ∀ i ∈ t, Prime (Q i) := fun i hi ↦ hpt i (Finset.mem_insert_of_mem hi)
        have hna_t : (t : Set ι).Pairwise fun i j ↦ ¬ Associated (Q i) (Q j) :=
          hnat.mono (Finset.coe_subset.mpr (Finset.subset_insert a t))
        have hna_a : ∀ j ∈ t, ¬ Associated (Q a) (Q j) := fun j hj ↦
          hnat (Finset.mem_coe.mpr (Finset.mem_insert_self a t))
            (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hj)) (fun h ↦ hat (h ▸ hj))
        rw [Finset.prod_insert hat]; intro x hx
        by_cases hxa : Q a ∣ x
        · exfalso
          have hd : Q a ∣ ∏ i ∈ t, Q i :=
            (mul_dvd_mul_iff_left hpa.ne_zero).mp ((mul_dvd_mul hxa hxa).trans hx)
          obtain ⟨j, hj, haj⟩ := hpa.exists_mem_finset_dvd hd
          exact hna_a j hj (hpa.associated_of_dvd (hpt' j hj) haj)
        · obtain ⟨q, hq⟩ := hx
          obtain ⟨q', rfl⟩ : Q a ∣ q :=
            (hpa.dvd_or_dvd (hq ▸ dvd_mul_right _ _)).resolve_left fun h ↦
              hxa ((hpa.dvd_or_dvd h).elim id id)
          exact ih hpt' hna_t x ⟨q', mul_left_cancel₀ hpa.ne_zero (by rw [hq]; ring)⟩
    exact hsq_prod s₁ hprime hna
  refine ⟨⟨s₁.card, ?_⟩, ?_⟩
  · rw [isOrdinarySingularityAt_def, hgerm_eq, map_mul]
    change IsOrdinarySingularity s₁.card
      (taylorMvPowerSeries.toRingHom u *
        taylorMvPowerSeries (ofMvPolynomial P))
    rw [isOrdinarySingularity_unit_mul
        (hu.map taylorMvPowerSeries.toRingHom),
      isOrdinarySingularity_iff, taylorMvPowerSeries_ofMvPolynomial,
      homogeneousComponentPolynomial_coe_of_isHomogeneous hP_hom]
    refine ⟨hs_card, order_eq_nat_iff_le_order_and_ne_zero.mpr
      ⟨le_order_coe_of_isHomogeneous hP_hom, ?_⟩, hP_sq⟩
    rw [homogeneousComponentPolynomial_coe_of_isHomogeneous hP_hom]
    exact hP_sq.ne_zero
  · rw [isQuasiHomogeneousAt_def, hgerm_eq]
    exact (isQuasiHomogeneous_ofMvPolynomial_isHomogeneous
      (by omega) hP_hom).unit_mul hu

end ArrangementClasses

/-! ### 2. Quadratic identity, Proposition 3.1, Theorem 1.5, Terao's theorem, and Remark 3.5 -/

section ConicLineTheorems

private lemma sum_sq_add_offDiag {ι : Type*} (s : Finset ι) (deg : ι → ℕ) :
    (∑ i ∈ s, deg i) ^ 2 = (∑ i ∈ s, deg i ^ 2) + ∑ p ∈ s.offDiag, deg p.1 * deg p.2 := by
  classical
  have hprod : (∑ i ∈ s, deg i) ^ 2 = ∑ x ∈ s ×ˢ s, deg x.1 * deg x.2 := by
    rw [sq, Finset.sum_mul_sum]
    exact (Finset.sum_product (s := s) (t := s) (f := fun x ↦ deg x.1 * deg x.2)).symm
  rw [hprod, ← Finset.diag_union_offDiag, Finset.sum_union (Finset.disjoint_diag_offDiag (s := s))]
  congr 1
  rw [Finset.diag, Finset.sum_map]
  exact Finset.sum_congr rfl fun i _ ↦ (sq (deg i)).symm

private lemma conicLine_deg_sums {ι : Type*} {s : Finset ι} {deg : ι → ℕ}
    (hdeg : ∀ i ∈ s, deg i = 1 ∨ deg i = 2) :
    (∑ i ∈ s, deg i) = degCount s deg 1 + 2 * degCount s deg 2 ∧
      (∑ i ∈ s, deg i ^ 2) = degCount s deg 1 + 4 * degCount s deg 2 ∧
      s.card = degCount s deg 1 + degCount s deg 2 := by
  classical
  let s₁ := s.filter (fun i ↦ deg i = 1)
  let s₂ := s.filter (fun i ↦ deg i = 2)
  have hunion : s₁ ∪ s₂ = s := by
    ext i; simp only [s₁, s₂, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h ↦ h.elim And.left And.left, fun hi ↦ (hdeg i hi).imp (And.intro hi) (And.intro hi)⟩
  have hdisj : Disjoint s₁ s₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  have h1 : s₁.card = degCount s deg 1 := (degCount_eq_card_filter s deg 1).symm
  have h2 : s₂.card = degCount s deg 2 := (degCount_eq_card_filter s deg 2).symm
  refine ⟨?_, ?_, ?_⟩
  · calc (∑ i ∈ s, deg i) = ∑ i ∈ s₁ ∪ s₂, deg i := by rw [hunion]
      _ = (∑ i ∈ s₁, deg i) + ∑ i ∈ s₂, deg i := Finset.sum_union hdisj
      _ = (∑ _i ∈ s₁, (1 : ℕ)) + ∑ _i ∈ s₂, (2 : ℕ) := by
          rw [Finset.sum_congr rfl (fun i hi ↦ (Finset.mem_filter.mp hi).2),
            Finset.sum_congr rfl (fun i hi ↦ (Finset.mem_filter.mp hi).2)]
      _ = degCount s deg 1 + 2 * degCount s deg 2 := by
          rw [Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul,
            mul_one, mul_comm _ 2, h1, h2]
  · have hs₁_sq : ∑ i ∈ s₁, deg i ^ 2 = ∑ _i ∈ s₁, (1 : ℕ) :=
      Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]; norm_num
    have hs₂_sq : ∑ i ∈ s₂, deg i ^ 2 = ∑ _i ∈ s₂, (4 : ℕ) :=
      Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]; norm_num
    calc (∑ i ∈ s, deg i ^ 2) = ∑ i ∈ s₁ ∪ s₂, deg i ^ 2 := by rw [hunion]
      _ = (∑ i ∈ s₁, deg i ^ 2) + ∑ i ∈ s₂, deg i ^ 2 := Finset.sum_union hdisj
      _ = (∑ _i ∈ s₁, (1 : ℕ)) + ∑ _i ∈ s₂, (4 : ℕ) := by rw [hs₁_sq, hs₂_sq]
      _ = degCount s deg 1 + 4 * degCount s deg 2 := by
          rw [Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul,
            mul_one, mul_comm _ 4, h1, h2]
  · calc s.card = (s₁ ∪ s₂).card := by rw [hunion]
      _ = degCount s deg 1 + degCount s deg 2 := by
          rw [Finset.card_union_of_disjoint hdisj, h1, h2]

private lemma conicLine_linear_sing_sum_int {ι : Type*} {s : Finset ι} {deg : ι → ℕ}
    {C : ι → PlanePoly} (hCL : IsConicLineArrangement s deg C)
    (hord : HasOnlyOrdinarySingularities s C)
    (htau : totalTjurinaNumber (arrangementPoly s C) =
      ∑ r ∈ Finset.Icc 2 s.card, (r - 1) ^ 2 * singCount s C r) :
    (∑ r ∈ Finset.Icc 2 s.card, ((r : ℤ) - 1) * (singCount s C r : ℤ)) =
      (2 * (degCount s deg 2 : ℤ) + (degCount s deg 1 : ℤ) - 1) ^ 2 +
        (degCount s deg 1 : ℤ) - 1 - (totalTjurinaNumber (arrangementPoly s C) : ℤ) := by
  have hbez := congrArg (Nat.cast (R := ℤ)) (sum_choose_two_singCount_eq hCL.1 hord)
  obtain ⟨hd1, hd2, _⟩ := conicLine_deg_sums hCL.2
  have hsq_nat : (degCount s deg 1 + 2 * degCount s deg 2) ^ 2 =
      degCount s deg 1 + 4 * degCount s deg 2 + ∑ p ∈ s.offDiag, deg p.1 * deg p.2 := by
    rw [← hd1, ← hd2]; exact sum_sq_add_offDiag s deg
  have hsq := congrArg (Nat.cast (R := ℤ)) hsq_nat
  rw [Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_add, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat, Nat.cast_ofNat] at hsq
  have hoff_eq : ((∑ p ∈ s.offDiag, deg p.1 * deg p.2 : ℕ) : ℤ) =
      (2 * (degCount s deg 2 : ℤ) + (degCount s deg 1 : ℤ) - 1) ^ 2 +
        (degCount s deg 1 : ℤ) - 1 := by
    linear_combination -hsq
  have hbez_z : (∑ r ∈ Finset.Icc 2 s.card, ((r : ℤ) * ((r : ℤ) - 1)) * (singCount s C r : ℤ)) =
      (2 * (degCount s deg 2 : ℤ) + (degCount s deg 1 : ℤ) - 1) ^ 2 +
        (degCount s deg 1 : ℤ) - 1 := by
    rw [← hoff_eq, hbez]
    push_cast
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr1 : 1 ≤ r := by have := (Finset.mem_Icc.mp hr).1; omega
    rw [Nat.cast_sub hr1]; push_cast; ring
  have htau_z : (totalTjurinaNumber (arrangementPoly s C) : ℤ) =
      ∑ r ∈ Finset.Icc 2 s.card, ((r : ℤ) - 1) ^ 2 * (singCount s C r : ℤ) := by
    have h := congrArg (Nat.cast (R := ℤ)) htau
    push_cast at h; rw [h]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr1 : 1 ≤ r := by have := (Finset.mem_Icc.mp hr).1; omega
    rw [Nat.cast_sub hr1]; push_cast; ring
  have hsplit : (∑ r ∈ Finset.Icc 2 s.card, ((r : ℤ) * ((r : ℤ) - 1)) * (singCount s C r : ℤ)) =
      (∑ r ∈ Finset.Icc 2 s.card, ((r : ℤ) - 1) ^ 2 * (singCount s C r : ℤ)) +
        ∑ r ∈ Finset.Icc 2 s.card, ((r : ℤ) - 1) * (singCount s C r : ℤ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    ring
  linear_combination hbez_z - hsplit + htau_z

/-- Quadratic coefficient identity for a free conic-line arrangement $\mathcal{CL}$ of $d$ lines
and $k$ smooth conics with only ordinary quasi-homogeneous singularities and exponents
$(d_1, d_2)$:
$$\sum_{r \ge 2} (r - 1) n_r - d + 1 = d_1 d_2.$$ -/
theorem conicLine_sum_poincare_coeff {ι : Type*} {s : Finset ι} {deg : ι → ℕ}
    {C : ι → PlanePoly} (hCL : IsConicLineArrangement s deg C)
    (hqh : HasOnlyOrdinaryQuasiHomogeneousSingularities s C)
    (hfree : IsFreePlaneCurve (∑ i ∈ s, deg i) (arrangementPoly s C)) :
    let (d₁, d₂) := planeCurveExponents (∑ i ∈ s, deg i) (arrangementPoly s C)
    (∑ r ∈ Finset.Icc 2 s.card, ((r : ℚ) - 1) * (singCount s C r : ℚ)) -
      (degCount s deg 1 : ℚ) + 1 = (d₁ : ℚ) * (d₂ : ℚ) := by
  have hlin := congrArg (Int.cast (R := ℚ))
    (conicLine_linear_sing_sum_int hCL hqh.hasOnlyOrdinarySingularities
      (totalTjurinaNumber_eq_sum_ord hCL.1 hqh))
  push_cast at hlin
  obtain ⟨hd1, _, _⟩ := conicLine_deg_sums hCL.2
  have hD_cast : ((∑ i ∈ s, deg i : ℕ) : ℚ) =
      2 * (degCount s deg 2 : ℚ) + (degCount s deg 1 : ℚ) := by
    rw [hd1]; push_cast; ring
  rcases hfree with ⟨hf, hD_pos, hsq, hsat⟩
  have hfree' : IsFreePlaneCurve (∑ i ∈ s, deg i) (arrangementPoly s C) := ⟨hf, hD_pos, hsq, hsat⟩
  have hdp := (duPlessisWall_totalTjurinaNumber hf hD_pos hsq).mp hfree'
  have hmdr := two_mul_mdr_le_of_isFreePlaneCurve hfree'
  rw [planeCurveExponents_def]
  dsimp only
  have hle : mdr (arrangementPoly s C) * ((∑ i ∈ s, deg i) - 1 - mdr (arrangementPoly s C)) ≤
      ((∑ i ∈ s, deg i) - 1) ^ 2 := by
    have h1 : mdr (arrangementPoly s C) ≤ (∑ i ∈ s, deg i) - 1 := by omega
    have h2 : (∑ i ∈ s, deg i) - 1 - mdr (arrangementPoly s C) ≤ (∑ i ∈ s, deg i) - 1 := by omega
    calc mdr (arrangementPoly s C) * ((∑ i ∈ s, deg i) - 1 - mdr (arrangementPoly s C))
        ≤ ((∑ i ∈ s, deg i) - 1) * ((∑ i ∈ s, deg i) - 1) := Nat.mul_le_mul h1 h2
      _ = ((∑ i ∈ s, deg i) - 1) ^ 2 := (sq _).symm
  have htau_q : (totalTjurinaNumber (arrangementPoly s C) : ℚ) =
      (2 * (degCount s deg 2 : ℚ) + (degCount s deg 1 : ℚ) - 1) ^ 2 -
        (mdr (arrangementPoly s C) : ℚ) *
          (((∑ i ∈ s, deg i) - 1 - mdr (arrangementPoly s C) : ℕ) : ℚ) := by
    have h := congrArg (Nat.cast (R := ℚ)) hdp
    rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_mul, Nat.cast_sub hD_pos, hD_cast] at h
    exact h.symm
  linear_combination hlin - htau_q

/-- **Terao-type factorization for conic-line arrangements**: if $\mathcal{CL}$ is a free
conic-line arrangement with only ordinary quasi-homogeneous singularities and exponents
$(d_1, d_2)$, then
$$\mathfrak{P}(\mathcal{CL}; t) = (1 + d_1 t)(1 + d_2 t).$$ -/
theorem conicLine_combinatorialPoincarePoly_eq {ι : Type*} {s : Finset ι} {deg : ι → ℕ}
    {C : ι → PlanePoly} (hCL : IsConicLineArrangement s deg C)
    (hqh : HasOnlyOrdinaryQuasiHomogeneousSingularities s C)
    (hfree : IsFreePlaneCurve (∑ i ∈ s, deg i) (arrangementPoly s C)) :
    let (d₁, d₂) := planeCurveExponents (∑ i ∈ s, deg i) (arrangementPoly s C)
    combinatorialPoincarePoly s deg C =
      (1 + Polynomial.C (d₁ : ℚ) * Polynomial.X) * (1 + Polynomial.C (d₂ : ℚ) * Polynomial.X) := by
  have hcoeff := conicLine_sum_poincare_coeff hCL hqh hfree
  rw [planeCurveExponents_def] at hcoeff ⊢
  dsimp only at hcoeff ⊢
  obtain ⟨hd1, _, _⟩ := conicLine_deg_sums hCL.2
  rcases hfree with ⟨hf, hD_pos, hsq, hsat⟩
  have hfree' : IsFreePlaneCurve (∑ i ∈ s, deg i) (arrangementPoly s C) := ⟨hf, hD_pos, hsq, hsat⟩
  have hmdr := two_mul_mdr_le_of_isFreePlaneCurve hfree'
  have hsum : (mdr (arrangementPoly s C) : ℚ) +
      (((∑ i ∈ s, deg i) - 1 - mdr (arrangementPoly s C) : ℕ) : ℚ) =
      2 * (degCount s deg 2 : ℚ) + (degCount s deg 1 : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub hD_pos, hd1]
    push_cast; ring
  rw [combinatorialPoincarePoly_def, one_add_mul_one_add, hcoeff, hsum]

/-- The combinatorial Poincaré polynomial $\mathfrak{P}(\mathcal{CL}; t)$ of any free
conic-line arrangement with ordinary quasi-homogeneous singularities splits over `ℚ`. -/
theorem conicLine_combinatorialPoincarePoly_splits {ι : Type*} {s : Finset ι} {deg : ι → ℕ}
    {C : ι → PlanePoly} (hCL : IsConicLineArrangement s deg C)
    (hqh : HasOnlyOrdinaryQuasiHomogeneousSingularities s C)
    (hfree : IsFreePlaneCurve (∑ i ∈ s, deg i) (arrangementPoly s C)) :
    (combinatorialPoincarePoly s deg C).Splits := by
  have heq := conicLine_combinatorialPoincarePoly_eq hCL hqh hfree
  dsimp only at heq
  rw [heq]
  exact splits_one_add_mul_one_add _ _

/-- When every ordinary singularity of a free conic-line arrangement $\mathcal{CL}$ has
multiplicity $r \le 4$, quasi-homogeneity holds automatically and
$\mathfrak{P}(\mathcal{CL}; t) = (1 + d_1 t)(1 + d_2 t)$ over `ℚ`. -/
theorem conicLine_combinatorialPoincarePoly_eq_of_mult_le_four {ι : Type*} {s : Finset ι}
    {deg : ι → ℕ} {C : ι → PlanePoly} (hCL : IsConicLineArrangement s deg C)
    (hord : HasOnlyOrdinarySingularities s C)
    (hle : ∀ p ∈ projSingLocus (arrangementPoly s C), pointMult s C p ≤ 4)
    (hfree : IsFreePlaneCurve (∑ i ∈ s, deg i) (arrangementPoly s C)) :
    let (d₁, d₂) := planeCurveExponents (∑ i ∈ s, deg i) (arrangementPoly s C)
    combinatorialPoincarePoly s deg C =
      (1 + Polynomial.C (d₁ : ℚ) * Polynomial.X) * (1 + Polynomial.C (d₂ : ℚ) * Polynomial.X) := by
  have hlin := congrArg (Int.cast (R := ℚ))
    (conicLine_linear_sing_sum_int hCL hord
      (totalTjurinaNumber_eq_sum_ord_of_mult_le_four hCL.1 hord hle))
  push_cast at hlin
  obtain ⟨hd1, _, _⟩ := conicLine_deg_sums hCL.2
  have hD_cast : ((∑ i ∈ s, deg i : ℕ) : ℚ) =
      2 * (degCount s deg 2 : ℚ) + (degCount s deg 1 : ℚ) := by
    rw [hd1]; push_cast; ring
  rcases hfree with ⟨hf, hD_pos, hsq, hsat⟩
  have hfree' : IsFreePlaneCurve (∑ i ∈ s, deg i) (arrangementPoly s C) := ⟨hf, hD_pos, hsq, hsat⟩
  have hdp := (duPlessisWall_totalTjurinaNumber hf hD_pos hsq).mp hfree'
  have hmdr := two_mul_mdr_le_of_isFreePlaneCurve hfree'
  rw [planeCurveExponents_def]
  dsimp only
  have hle_prod : mdr (arrangementPoly s C) * ((∑ i ∈ s, deg i) - 1 - mdr (arrangementPoly s C)) ≤
      ((∑ i ∈ s, deg i) - 1) ^ 2 := by
    have h1 : mdr (arrangementPoly s C) ≤ (∑ i ∈ s, deg i) - 1 := by omega
    have h2 : (∑ i ∈ s, deg i) - 1 - mdr (arrangementPoly s C) ≤ (∑ i ∈ s, deg i) - 1 := by omega
    calc mdr (arrangementPoly s C) * ((∑ i ∈ s, deg i) - 1 - mdr (arrangementPoly s C))
        ≤ ((∑ i ∈ s, deg i) - 1) * ((∑ i ∈ s, deg i) - 1) := Nat.mul_le_mul h1 h2
      _ = ((∑ i ∈ s, deg i) - 1) ^ 2 := (sq _).symm
  have htau_q : (totalTjurinaNumber (arrangementPoly s C) : ℚ) =
      (2 * (degCount s deg 2 : ℚ) + (degCount s deg 1 : ℚ) - 1) ^ 2 -
        (mdr (arrangementPoly s C) : ℚ) *
          (((∑ i ∈ s, deg i) - 1 - mdr (arrangementPoly s C) : ℕ) : ℚ) := by
    have h := congrArg (Nat.cast (R := ℚ)) hdp
    rw [Nat.cast_sub hle_prod, Nat.cast_pow, Nat.cast_mul, Nat.cast_sub hD_pos, hD_cast] at h
    exact h.symm
  have hcoeff : (∑ r ∈ Finset.Icc 2 s.card, ((r : ℚ) - 1) * (singCount s C r : ℚ)) -
      (degCount s deg 1 : ℚ) + 1 =
      (mdr (arrangementPoly s C) : ℚ) *
        (((∑ i ∈ s, deg i) - 1 - mdr (arrangementPoly s C) : ℕ) : ℚ) := by
    linear_combination hlin - htau_q
  have hsum : (mdr (arrangementPoly s C) : ℚ) +
      (((∑ i ∈ s, deg i) - 1 - mdr (arrangementPoly s C) : ℕ) : ℚ) =
      2 * (degCount s deg 2 : ℚ) + (degCount s deg 1 : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub hD_pos, hd1]
    push_cast; ring
  rw [combinatorialPoincarePoly_def, one_add_mul_one_add, hcoeff, hsum]

/-- Splitting over `ℚ` of the combinatorial Poincaré polynomial for a free conic-line arrangement
whose ordinary singularities all have multiplicity `r ≤ 4`. -/
theorem conicLine_combinatorialPoincarePoly_splits_of_mult_le_four {ι : Type*} {s : Finset ι}
    {deg : ι → ℕ} {C : ι → PlanePoly} (hCL : IsConicLineArrangement s deg C)
    (hord : HasOnlyOrdinarySingularities s C)
    (hle : ∀ p ∈ projSingLocus (arrangementPoly s C), pointMult s C p ≤ 4)
    (hfree : IsFreePlaneCurve (∑ i ∈ s, deg i) (arrangementPoly s C)) :
    (combinatorialPoincarePoly s deg C).Splits := by
  have heq := conicLine_combinatorialPoincarePoly_eq_of_mult_le_four hCL hord hle hfree
  dsimp only at heq
  rw [heq]
  exact splits_one_add_mul_one_add _ _

/-- For any line arrangement $\mathcal{L}$, $\pi_0(\mathcal{L}; t) = \mathfrak{P}(\mathcal{L}; t)$.
-/
theorem reducedPoincarePoly_eq_combinatorialPoincarePoly {ι : Type*} (s : Finset ι)
    (C : ι → PlanePoly) :
    reducedPoincarePoly s C = combinatorialPoincarePoly s (fun _ ↦ 1) C := by
  classical
  have hd1 : degCount s (fun _ ↦ 1) 1 = s.card := by
    rw [degCount_eq_card_filter]; simp
  have hd2 : degCount s (fun _ ↦ 1) 2 = 0 := by
    rw [degCount_eq_card_filter]; simp
  rw [reducedPoincarePoly_def, combinatorialPoincarePoly_def, hd1, hd2]
  simp

/-- **Terao's Factorization Theorem for line arrangements**:
if $\mathcal{L} \subset \mathbb{P}^2_{\mathbb{C}}$ is a free arrangement of $d$ lines with
exponents $(d_1, d_2) = \mathrm{planeCurveExponents}(d, \mathcal{L})$, then $d_1 \le d_2$,
$d_1 + d_2 = d - 1$, $\pi_0(\mathcal{L}; t)$ splits over `ℚ`, and
$$\pi_0(\mathcal{L}; t) = (1 + d_1 t)(1 + d_2 t).$$ -/
theorem lineArrangement_terao_factorization {ι : Type*} {s : Finset ι} {C : ι → PlanePoly}
    (hL : IsLineArrangement s C)
    (hfree : IsFreePlaneCurve s.card (arrangementPoly s C)) :
    let (d₁, d₂) := planeCurveExponents s.card (arrangementPoly s C)
    d₁ ≤ d₂ ∧ d₁ + d₂ = s.card - 1 ∧ (reducedPoincarePoly s C).Splits ∧
      reducedPoincarePoly s C =
        (1 + Polynomial.C (d₁ : ℚ) * Polynomial.X) *
          (1 + Polynomial.C (d₂ : ℚ) * Polynomial.X) := by
  have hsum_deg : (∑ _i ∈ s, 1) = s.card := by simp
  have hfree' : IsFreePlaneCurve (∑ _i ∈ s, 1) (arrangementPoly s C) := hsum_deg ▸ hfree
  have hmdr := two_mul_mdr_le_of_isFreePlaneCurve hfree
  rcases hfree with ⟨_, hd_pos, _, _⟩
  have heq := conicLine_combinatorialPoincarePoly_eq hL.isConicLineArrangement
    hL.hasOnlyOrdinaryQuasiHomogeneousSingularities hfree'
  rw [planeCurveExponents_def] at heq ⊢
  dsimp only at heq ⊢
  rw [hsum_deg] at heq
  rw [reducedPoincarePoly_eq_combinatorialPoincarePoly, heq]
  exact ⟨by omega, by omega, splits_one_add_mul_one_add _ _, rfl⟩

/-- Betti polynomial $B_M(t)$ of the complement
$M = \mathbb{P}^2_{\mathbb{C}} \setminus \bigcup_{C \in \mathcal{CL}} C$ of a conic-line
arrangement $\mathcal{CL}$ of $d$ lines and $k$ smooth conics:
$$B_M(t) = 1 + (k + d - 1) t + \left(\sum_{r \ge 2} (r - 1) n_r - d - k + 1\right) t^2.$$ -/
noncomputable def bettiPoly {ι : Type*} (s : Finset ι) (deg : ι → ℕ)
    (C : ι → PlanePoly) : Polynomial ℚ :=
  let d : ℚ := (degCount s deg 1 : ℚ)
  let k : ℚ := (degCount s deg 2 : ℚ)
  let b₂ : ℚ := (∑ r ∈ Finset.Icc 2 s.card, ((r : ℚ) - 1) * (singCount s C r : ℚ)) - d - k + 1
  1 + Polynomial.C (k + d - 1) * Polynomial.X + Polynomial.C b₂ * Polynomial.X ^ 2

theorem bettiPoly_def {ι : Type*} (s : Finset ι) (deg : ι → ℕ) (C : ι → PlanePoly) :
    bettiPoly s deg C =
      1 + Polynomial.C ((degCount s deg 2 : ℚ) + (degCount s deg 1 : ℚ) - 1) * Polynomial.X +
        Polynomial.C ((∑ r ∈ Finset.Icc 2 s.card, ((r : ℚ) - 1) * (singCount s C r : ℚ)) -
          (degCount s deg 1 : ℚ) - (degCount s deg 2 : ℚ) + 1) * Polynomial.X ^ 2 := rfl

/-- Comparison between the combinatorial Poincaré polynomial and the complement Betti polynomial:
$\mathfrak{P}(\mathcal{CL}; t) = B_M(t) + k t (t + 1)$. -/
theorem combinatorialPoincarePoly_eq_bettiPoly_add {ι : Type*} (s : Finset ι) (deg : ι → ℕ)
    (C : ι → PlanePoly) :
    combinatorialPoincarePoly s deg C =
      bettiPoly s deg C +
        Polynomial.C (degCount s deg 2 : ℚ) * Polynomial.X * (Polynomial.X + 1) := by
  rw [combinatorialPoincarePoly_def, bettiPoly_def]
  simp only [map_add, map_sub, map_one, map_mul, map_ofNat]
  ring

/-- Euler characteristic specialization at $t = -1$:
$B_M(-1) = \mathfrak{P}(\mathcal{CL}; -1)$. -/
theorem combinatorialPoincarePoly_eval_neg_one {ι : Type*} (s : Finset ι) (deg : ι → ℕ)
    (C : ι → PlanePoly) :
    (bettiPoly s deg C).eval (-1) = (combinatorialPoincarePoly s deg C).eval (-1) := by
  rw [combinatorialPoincarePoly_eq_bettiPoly_add]
  simp

end ConicLineTheorems

/-! ### 3. Conic arrangements with $n_2, n_3, n_4$ and $A_3, A_5, A_7$ singularities -/

section ConicASingularities

/-- A curve arrangement admits only ordinary $2$-, $3$-, $4$-fold points and analytic
$A_3, A_5, A_7$ singularities. -/
def HasOnlyConicASingularities {ι : Type*} (s : Finset ι) (C : ι → PlanePoly) : Prop :=
  ∀ p ∈ projSingLocus (arrangementPoly s C),
    IsOrdinarySingularityAt 2 p (arrangementPoly s C) ∨
    IsOrdinarySingularityAt 3 p (arrangementPoly s C) ∨
    IsOrdinarySingularityAt 4 p (arrangementPoly s C) ∨
    IsASingularityAt 3 p (arrangementPoly s C) ∨
    IsASingularityAt 5 p (arrangementPoly s C) ∨
    IsASingularityAt 7 p (arrangementPoly s C)

theorem hasOnlyConicASingularities_iff {ι : Type*} (s : Finset ι) (C : ι → PlanePoly) :
    HasOnlyConicASingularities s C ↔
      ∀ p ∈ projSingLocus (arrangementPoly s C),
        IsOrdinarySingularityAt 2 p (arrangementPoly s C) ∨
        IsOrdinarySingularityAt 3 p (arrangementPoly s C) ∨
        IsOrdinarySingularityAt 4 p (arrangementPoly s C) ∨
        IsASingularityAt 3 p (arrangementPoly s C) ∨
        IsASingularityAt 5 p (arrangementPoly s C) ∨
        IsASingularityAt 7 p (arrangementPoly s C) := Iff.rfl

/-- Number `n_r` of ordinary `r`-fold singularities of `C`. -/
noncomputable def ordSingCount {ι : Type*} (s : Finset ι) (C : ι → PlanePoly) (r : ℕ) : ℕ := by
  classical
  exact ((projSingFinset (arrangementPoly s C)).filter
    (fun p ↦ IsOrdinarySingularityAt r p (arrangementPoly s C))).card

theorem ordSingCount_eq_card_filter {ι : Type*} (s : Finset ι) (C : ι → PlanePoly) (r : ℕ)
    [DecidablePred (fun p ↦ IsOrdinarySingularityAt r p (arrangementPoly s C))] :
    ordSingCount s C r =
      ((projSingFinset (arrangementPoly s C)).filter
        (fun p ↦ IsOrdinarySingularityAt r p (arrangementPoly s C))).card := by
  classical
  dsimp [ordSingCount]; congr!

/-- Number `t_k` of analytic `A_k` singularities of `C`. -/
noncomputable def aSingCount {ι : Type*} (s : Finset ι) (C : ι → PlanePoly) (k : ℕ) : ℕ := by
  classical
  exact ((projSingFinset (arrangementPoly s C)).filter
    (fun p ↦ IsASingularityAt k p (arrangementPoly s C))).card

theorem aSingCount_eq_card_filter {ι : Type*} (s : Finset ι) (C : ι → PlanePoly) (k : ℕ)
    [DecidablePred (fun p ↦ IsASingularityAt k p (arrangementPoly s C))] :
    aSingCount s C k =
      ((projSingFinset (arrangementPoly s C)).filter
        (fun p ↦ IsASingularityAt k p (arrangementPoly s C))).card := by
  classical
  dsimp [aSingCount]; congr!

/-- Combinatorial Poincaré polynomial $\mathfrak{P}(\mathcal{C}; t)$ of an arrangement
$\mathcal{C}$ of $k$ smooth conics admitting $n_2, n_3, n_4$ ordinary $2$-, $3$-, $4$-fold
points and $t_3, t_5, t_7$ singularities of types $A_3, A_5, A_7$:
$$\mathfrak{P}(\mathcal{C}; t) = 1 + (2k - 1) t +
  \left(n_2 + 2n_3 + 3n_4 + t_3 + t_5 + t_7 + 1\right) t^2.$$ -/
noncomputable def conicArrangementPoincarePoly {ι : Type*} (s : Finset ι)
    (C : ι → PlanePoly) : Polynomial ℚ :=
  let k : ℚ := (s.card : ℚ)
  let c₂ : ℚ := (ordSingCount s C 2 : ℚ) + 2 * (ordSingCount s C 3 : ℚ) +
    3 * (ordSingCount s C 4 : ℚ) + (aSingCount s C 3 : ℚ) + (aSingCount s C 5 : ℚ) +
    (aSingCount s C 7 : ℚ) + 1
  1 + Polynomial.C (2 * k - 1) * Polynomial.X + Polynomial.C c₂ * Polynomial.X ^ 2

theorem conicArrangementPoincarePoly_def {ι : Type*} (s : Finset ι) (C : ι → PlanePoly) :
    conicArrangementPoincarePoly s C =
      1 + Polynomial.C (2 * (s.card : ℚ) - 1) * Polynomial.X +
        Polynomial.C ((ordSingCount s C 2 : ℚ) + 2 * (ordSingCount s C 3 : ℚ) +
          3 * (ordSingCount s C 4 : ℚ) + (aSingCount s C 3 : ℚ) + (aSingCount s C 5 : ℚ) +
          (aSingCount s C 7 : ℚ) + 1) * Polynomial.X ^ 2 := rfl

private lemma interSum_eq_two_mul_m_of_isASingularityAt {ι : Type*} {s : Finset ι}
    {deg : ι → ℕ} {C : ι → PlanePoly} (hC : IsCurveArrangement s deg C)
    {m : ℕ} (hm : 1 ≤ m) {p : ProjPlane}
    (hA : IsASingularityAt (2 * m - 1) p (arrangementPoly s C)) :
    (∑ x ∈ s.offDiag, ENat.toNat (localInterMult p (C x.1) (C x.2))) = 2 * m := by
  classical
  obtain ⟨u, hu, heq⟩ := hC.exists_unit_mul_prod_localGermAt p
  let s₁ := pointBranchFinset s C p
  have hsub : s₁.offDiag ⊆ s.offDiag := Finset.offDiag_mono (Finset.filter_subset _ s)
  rw [← Finset.sum_subset hsub (fun x hx hxnot ↦ ?_)]
  · have hA' : IsAnalyticASingularity (2 * m - 1)
        (∏ i ∈ s₁, localGermAt p (C i)) := by
      rw [isASingularityAt_def, heq, isAnalyticASingularity_unit_mul_iff hu] at hA
      exact hA
    obtain ⟨hcard, a, ha, b, hb, hab, hinter⟩ := hA'.card_and_interMult_of_prod hm
      (fun i hi ↦ (hC.1 i (mem_pointBranchFinset_iff.mp hi).1).isSmoothBranchAt
        (mem_pointBranchFinset_iff.mp hi).2)
    have hs₁_eq : s₁ = {a, b} := (Finset.eq_of_subset_of_card_le (fun x hx ↦
      (Finset.mem_insert.mp hx).elim (· ▸ ha) (fun h ↦ (Finset.mem_singleton.mp h) ▸ hb))
      (by rw [hcard, Finset.card_pair hab])).symm
    have hoff_eq : s₁.offDiag = {(a, b), (b, a)} := by
      ext ⟨x₁, x₂⟩
      simp only [Finset.mem_offDiag, hs₁_eq, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl | rfl, rfl | rfl, hne⟩
        · exact (hne rfl).elim
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · exact (hne rfl).elim
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨Or.inl rfl, Or.inr rfl, hab⟩
        · exact ⟨Or.inr rfl, Or.inl rfl, hab.symm⟩
    have hpair_ne : ((a, b) : ι × ι) ≠ (b, a) := fun h ↦ hab (Prod.mk.inj h).1
    have hinter_ba : localInterMult p (C b) (C a) = m :=
      (localInterMult_comm p (C b) (C a)).trans hinter
    rw [hoff_eq, Finset.sum_pair hpair_ne]
    change ENat.toNat (localInterMult p (C a) (C b)) +
      ENat.toNat (localInterMult p (C b) (C a)) = 2 * m
    rw [localInterMult_def, hinter, hinter_ba, ENat.toNat_natCast]
    omega
  · obtain ⟨hx1, hx2, hne⟩ := Finset.mem_offDiag.mp hx
    have hnot_inter : p ∉ projZeroLocus (C x.1) ∩ projZeroLocus (C x.2) := by
      rintro ⟨hp1, hp2⟩
      exact hxnot (Finset.mem_offDiag.mpr
        ⟨mem_pointBranchFinset_iff.mpr ⟨hx1, hp1⟩, mem_pointBranchFinset_iff.mpr ⟨hx2, hp2⟩, hne⟩)
    rw [localInterMult_eq_zero_of_not_mem_inter (hC.1 x.1 hx1).isHomogeneous
      (hC.1 x.2 hx2).isHomogeneous hnot_inter, ENat.toNat_zero]

private lemma interSum_eq_mul_of_isOrdinarySingularityAt {ι : Type*} {s : Finset ι}
    {deg : ι → ℕ} {C : ι → PlanePoly} (hC : IsCurveArrangement s deg C)
    {r : ℕ} {p : ProjPlane} (hr : IsOrdinarySingularityAt r p (arrangementPoly s C)) :
    (∑ x ∈ s.offDiag, ENat.toNat (localInterMult p (C x.1) (C x.2))) = r * (r - 1) := by
  classical
  let s₁ := pointBranchFinset s C p
  have hsub : s₁.offDiag ⊆ s.offDiag := Finset.offDiag_mono (Finset.filter_subset _ s)
  have hreq : r = pointMult s C p := hC.eq_pointMult_of_isOrdinarySingularityAt hr
  rw [← Finset.sum_subset hsub (fun x hx hxnot ↦ ?_)]
  · have h1 : ∀ x ∈ s₁.offDiag, ENat.toNat (localInterMult p (C x.1) (C x.2)) = 1 :=
      fun x hx ↦ by
        obtain ⟨hx1, hx2, hne⟩ := Finset.mem_offDiag.mp hx
        rw [hC.localInterMult_eq_one_of_isOrdinarySingularityAt hr hx1 hx2 hne]; rfl
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.offDiag_card, ← Nat.mul_sub_one, hreq]; rfl
  · obtain ⟨hx1, hx2, hne⟩ := Finset.mem_offDiag.mp hx
    have hnot_inter : p ∉ projZeroLocus (C x.1) ∩ projZeroLocus (C x.2) := by
      rintro ⟨hp1, hp2⟩
      exact hxnot (Finset.mem_offDiag.mpr
        ⟨mem_pointBranchFinset_iff.mpr ⟨hx1, hp1⟩, mem_pointBranchFinset_iff.mpr ⟨hx2, hp2⟩, hne⟩)
    rw [localInterMult_eq_zero_of_not_mem_inter (hC.1 x.1 hx1).isHomogeneous
      (hC.1 x.2 hx2).isHomogeneous hnot_inter, ENat.toNat_zero]

/-- Quadratic coefficient identity for a free arrangement $\mathcal{C}$ of $k \ge 2$ smooth
conics admitting $n_2$ ordinary double points, $n_3$ ordinary triple points, $n_4$ ordinary
quadruple points, $t_3$ singularities of type $A_3$, $t_5$ singularities of type $A_5$, and
$t_7$ singularities of type $A_7$, with exponents
$(d_1, d_2) = \mathrm{planeCurveExponents}(2k, \mathcal{C})$:
$$n_2 + 2n_3 + 3n_4 + t_3 + t_5 + t_7 + 1 = d_1 d_2.$$ -/
theorem conicArrangement_aSing_coeff_eq {ι : Type*} {s : Finset ι} {C : ι → PlanePoly}
    (hk : 2 ≤ s.card) (hC : IsCurveArrangement s (fun _ ↦ 2) C)
    (hA : HasOnlyConicASingularities s C)
    (hfree : IsFreePlaneCurve (2 * s.card) (arrangementPoly s C)) :
    let (d₁, d₂) := planeCurveExponents (2 * s.card) (arrangementPoly s C)
    (ordSingCount s C 2 : ℚ) + 2 * (ordSingCount s C 3 : ℚ) +
      3 * (ordSingCount s C 4 : ℚ) + (aSingCount s C 3 : ℚ) + (aSingCount s C 5 : ℚ) +
      (aSingCount s C 7 : ℚ) + 1 = (d₁ : ℚ) * (d₂ : ℚ) := by
  classical
  let f := arrangementPoly s C
  have hsum_deg : (∑ _i ∈ s, 2) = 2 * s.card := by simp [mul_comm]
  have hf_hom : f.IsHomogeneous (2 * s.card) := hsum_deg ▸ hC.isHomogeneous
  have hf_deg : 1 ≤ 2 * s.card := by omega
  have hf_sq : Squarefree f := hC.squarefree
  let τ : ProjPlane → ℕ := fun p ↦ ENat.toNat (localTjurinaNumber p f)
  have hτ_ord2 {p : ProjPlane} (hp : IsOrdinarySingularityAt 2 p f) : τ p = 1 := by
    simp only [τ, localTjurinaNumber_def,
      analyticTjurinaNumber_eq_of_isOrdinarySingularity_of_le_four hp (by omega),
      ENat.toNat_natCast]; norm_num
  have hτ_ord3 {p : ProjPlane} (hp : IsOrdinarySingularityAt 3 p f) : τ p = 4 := by
    simp only [τ, localTjurinaNumber_def,
      analyticTjurinaNumber_eq_of_isOrdinarySingularity_of_le_four hp (by omega),
      ENat.toNat_natCast]; norm_num
  have hτ_ord4 {p : ProjPlane} (hp : IsOrdinarySingularityAt 4 p f) : τ p = 9 := by
    simp only [τ, localTjurinaNumber_def,
      analyticTjurinaNumber_eq_of_isOrdinarySingularity_of_le_four hp (by omega),
      ENat.toNat_natCast]; norm_num
  have hτ_a3 {p : ProjPlane} (hp : IsASingularityAt 3 p f) : τ p = 3 := by
    simp [τ, hp.invariants.2.1]
  have hτ_a5 {p : ProjPlane} (hp : IsASingularityAt 5 p f) : τ p = 5 := by
    simp [τ, hp.invariants.2.1]
  have hτ_a7 {p : ProjPlane} (hp : IsASingularityAt 7 p f) : τ p = 7 := by
    simp [τ, hp.invariants.2.1]
  have hiff_ord2 (p : ProjPlane) (hp : p ∈ projSingFinset f) :
      IsOrdinarySingularityAt 2 p f ↔ τ p = 1 := by
    have hps := (mem_projSingFinset_iff hf_hom hf_deg hf_sq).mp hp
    refine ⟨hτ_ord2, fun hτ1 ↦ ?_⟩
    rcases hA p hps with h | h | h | h | h | h
    · exact h
    · exfalso; have := hτ_ord3 h; omega
    · exfalso; have := hτ_ord4 h; omega
    · exfalso; have := hτ_a3 h; omega
    · exfalso; have := hτ_a5 h; omega
    · exfalso; have := hτ_a7 h; omega
  have hiff_ord3 (p : ProjPlane) (hp : p ∈ projSingFinset f) :
      IsOrdinarySingularityAt 3 p f ↔ τ p = 4 := by
    have hps := (mem_projSingFinset_iff hf_hom hf_deg hf_sq).mp hp
    refine ⟨hτ_ord3, fun hτ4 ↦ ?_⟩
    rcases hA p hps with h | h | h | h | h | h
    · exfalso; have := hτ_ord2 h; omega
    · exact h
    · exfalso; have := hτ_ord4 h; omega
    · exfalso; have := hτ_a3 h; omega
    · exfalso; have := hτ_a5 h; omega
    · exfalso; have := hτ_a7 h; omega
  have hiff_ord4 (p : ProjPlane) (hp : p ∈ projSingFinset f) :
      IsOrdinarySingularityAt 4 p f ↔ τ p = 9 := by
    have hps := (mem_projSingFinset_iff hf_hom hf_deg hf_sq).mp hp
    refine ⟨hτ_ord4, fun hτ9 ↦ ?_⟩
    rcases hA p hps with h | h | h | h | h | h
    · exfalso; have := hτ_ord2 h; omega
    · exfalso; have := hτ_ord3 h; omega
    · exact h
    · exfalso; have := hτ_a3 h; omega
    · exfalso; have := hτ_a5 h; omega
    · exfalso; have := hτ_a7 h; omega
  have hiff_a3 (p : ProjPlane) (hp : p ∈ projSingFinset f) :
      IsASingularityAt 3 p f ↔ τ p = 3 := by
    have hps := (mem_projSingFinset_iff hf_hom hf_deg hf_sq).mp hp
    refine ⟨hτ_a3, fun hτ3 ↦ ?_⟩
    rcases hA p hps with h | h | h | h | h | h
    · exfalso; have := hτ_ord2 h; omega
    · exfalso; have := hτ_ord3 h; omega
    · exfalso; have := hτ_ord4 h; omega
    · exact h
    · exfalso; have := hτ_a5 h; omega
    · exfalso; have := hτ_a7 h; omega
  have hiff_a5 (p : ProjPlane) (hp : p ∈ projSingFinset f) :
      IsASingularityAt 5 p f ↔ τ p = 5 := by
    have hps := (mem_projSingFinset_iff hf_hom hf_deg hf_sq).mp hp
    refine ⟨hτ_a5, fun hτ5 ↦ ?_⟩
    rcases hA p hps with h | h | h | h | h | h
    · exfalso; have := hτ_ord2 h; omega
    · exfalso; have := hτ_ord3 h; omega
    · exfalso; have := hτ_ord4 h; omega
    · exfalso; have := hτ_a3 h; omega
    · exact h
    · exfalso; have := hτ_a7 h; omega
  have hiff_a7 (p : ProjPlane) (hp : p ∈ projSingFinset f) :
      IsASingularityAt 7 p f ↔ τ p = 7 := by
    have hps := (mem_projSingFinset_iff hf_hom hf_deg hf_sq).mp hp
    refine ⟨hτ_a7, fun hτ7 ↦ ?_⟩
    rcases hA p hps with h | h | h | h | h | h
    · exfalso; have := hτ_ord2 h; omega
    · exfalso; have := hτ_ord3 h; omega
    · exfalso; have := hτ_ord4 h; omega
    · exfalso; have := hτ_a3 h; omega
    · exfalso; have := hτ_a5 h; omega
    · exact h
  have hcnt (val : ℕ) :
      ((projSingFinset f).filter (fun p ↦ τ p = val)).card =
        ∑ p ∈ projSingFinset f, if τ p = val then 1 else 0 := by
    rw [Finset.card_filter]
  have hτ_pt (p : ProjPlane) (hp : p ∈ projSingFinset f) :
      τ p = (if τ p = 1 then 1 else 0) + 4 * (if τ p = 4 then 1 else 0) +
        9 * (if τ p = 9 then 1 else 0) + 3 * (if τ p = 3 then 1 else 0) +
        5 * (if τ p = 5 then 1 else 0) + 7 * (if τ p = 7 then 1 else 0) := by
    have hps := (mem_projSingFinset_iff hf_hom hf_deg hf_sq).mp hp
    rcases hA p hps with h | h | h | h | h | h
    · rw [hτ_ord2 h]; norm_num
    · rw [hτ_ord3 h]; norm_num
    · rw [hτ_ord4 h]; norm_num
    · rw [hτ_a3 h]; norm_num
    · rw [hτ_a5 h]; norm_num
    · rw [hτ_a7 h]; norm_num
  have hI_pt (p : ProjPlane) (hp : p ∈ projSingFinset f) :
      (∑ x ∈ s.offDiag, ENat.toNat (localInterMult p (C x.1) (C x.2))) =
        2 * (if τ p = 1 then 1 else 0) + 6 * (if τ p = 4 then 1 else 0) +
        12 * (if τ p = 9 then 1 else 0) + 4 * (if τ p = 3 then 1 else 0) +
        6 * (if τ p = 5 then 1 else 0) + 8 * (if τ p = 7 then 1 else 0) := by
    have hps := (mem_projSingFinset_iff hf_hom hf_deg hf_sq).mp hp
    rcases hA p hps with h | h | h | h | h | h
    · rw [interSum_eq_mul_of_isOrdinarySingularityAt hC h, hτ_ord2 h]; norm_num
    · rw [interSum_eq_mul_of_isOrdinarySingularityAt hC h, hτ_ord3 h]; norm_num
    · rw [interSum_eq_mul_of_isOrdinarySingularityAt hC h, hτ_ord4 h]; norm_num
    · rw [interSum_eq_two_mul_m_of_isASingularityAt hC (m := 2) (by omega) h, hτ_a3 h]; norm_num
    · rw [interSum_eq_two_mul_m_of_isASingularityAt hC (m := 3) (by omega) h, hτ_a5 h]; norm_num
    · rw [interSum_eq_two_mul_m_of_isASingularityAt hC (m := 4) (by omega) h, hτ_a7 h]; norm_num
  have hord2_eq : ordSingCount s C 2 = ∑ p ∈ projSingFinset f, if τ p = 1 then 1 else 0 := by
    rw [ordSingCount_eq_card_filter, ← hcnt 1]; congr 1
    exact Finset.filter_congr hiff_ord2
  have hord3_eq : ordSingCount s C 3 = ∑ p ∈ projSingFinset f, if τ p = 4 then 1 else 0 := by
    rw [ordSingCount_eq_card_filter, ← hcnt 4]; congr 1
    exact Finset.filter_congr hiff_ord3
  have hord4_eq : ordSingCount s C 4 = ∑ p ∈ projSingFinset f, if τ p = 9 then 1 else 0 := by
    rw [ordSingCount_eq_card_filter, ← hcnt 9]; congr 1
    exact Finset.filter_congr hiff_ord4
  have ha3_eq : aSingCount s C 3 = ∑ p ∈ projSingFinset f, if τ p = 3 then 1 else 0 := by
    rw [aSingCount_eq_card_filter, ← hcnt 3]; congr 1
    exact Finset.filter_congr hiff_a3
  have ha5_eq : aSingCount s C 5 = ∑ p ∈ projSingFinset f, if τ p = 5 then 1 else 0 := by
    rw [aSingCount_eq_card_filter, ← hcnt 5]; congr 1
    exact Finset.filter_congr hiff_a5
  have ha7_eq : aSingCount s C 7 = ∑ p ∈ projSingFinset f, if τ p = 7 then 1 else 0 := by
    rw [aSingCount_eq_card_filter, ← hcnt 7]; congr 1
    exact Finset.filter_congr hiff_a7
  have htau_tot : totalTjurinaNumber f =
      ordSingCount s C 2 + 4 * ordSingCount s C 3 + 9 * ordSingCount s C 4 +
        3 * aSingCount s C 3 + 5 * aSingCount s C 5 + 7 * aSingCount s C 7 := by
    rw [totalTjurinaNumber_def, Finset.sum_congr rfl hτ_pt,
      hord2_eq, hord3_eq, hord4_eq, ha3_eq, ha5_eq, ha7_eq]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hbez_tot : 4 * (s.card * (s.card - 1)) =
      2 * ordSingCount s C 2 + 6 * ordSingCount s C 3 + 12 * ordSingCount s C 4 +
        4 * aSingCount s C 3 + 6 * aSingCount s C 5 + 8 * aSingCount s C 7 := by
    have hpair_bez (x : ι × ι) (hx : x ∈ s.offDiag) :
        4 = ∑ p ∈ projInterFinset (C x.1) (C x.2),
          ENat.toNat (localInterMult p (C x.1) (C x.2)) := by
      obtain ⟨hx1, hx2, hne⟩ := Finset.mem_offDiag.mp hx
      have hcop := (hC.1 x.1 hx1).isRelPrime_of_projZeroLocus_ne (hC.1 x.2 hx2)
        (hC.2 (Finset.mem_coe.mpr hx1) (Finset.mem_coe.mpr hx2) hne)
      simpa using (sum_localInterMult_eq_mul_deg (hC.1 x.1 hx1).isHomogeneous
        (hC.1 x.1 hx1).one_le_deg (hC.1 x.2 hx2).isHomogeneous
        (hC.1 x.2 hx2).one_le_deg hcop).symm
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
    have h4 : (∑ _x ∈ s.offDiag, 4) = 4 * (s.card * (s.card - 1)) := by
      rw [Finset.sum_const, smul_eq_mul, Finset.offDiag_card, ← Nat.mul_sub_one, mul_comm]
    rw [← h4, Finset.sum_congr rfl hpair_bez, Finset.sum_congr rfl hpair_ext, Finset.sum_comm,
      Finset.sum_congr rfl hI_pt, hord2_eq, hord3_eq, hord4_eq, ha3_eq, ha5_eq, ha7_eq]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hdp := (duPlessisWall_totalTjurinaNumber hf_hom hf_deg hf_sq).mp hfree
  have hmdr : 2 * mdr f ≤ 2 * s.card - 1 := two_mul_mdr_le_of_isFreePlaneCurve hfree
  rw [planeCurveExponents_def]
  dsimp only
  have hle_prod : mdr f * (2 * s.card - 1 - mdr f) ≤ (2 * s.card - 1) ^ 2 := by
    have h1 : mdr f ≤ 2 * s.card - 1 := by omega
    have h2 : 2 * s.card - 1 - mdr f ≤ 2 * s.card - 1 := by omega
    calc mdr f * (2 * s.card - 1 - mdr f) ≤ (2 * s.card - 1) * (2 * s.card - 1) :=
          Nat.mul_le_mul h1 h2
      _ = (2 * s.card - 1) ^ 2 := (sq _).symm
  have hdp_q : ((2 * s.card - 1 : ℕ) : ℚ) ^ 2 -
      (mdr f : ℚ) * ((2 * s.card - 1 - mdr f : ℕ) : ℚ) = (totalTjurinaNumber f : ℚ) := by
    have h := congrArg (Nat.cast (R := ℚ)) hdp
    rwa [Nat.cast_sub hle_prod, Nat.cast_pow, Nat.cast_mul] at h
  have htau_q := congrArg (Nat.cast (R := ℚ)) htau_tot
  have hbez_q := congrArg (Nat.cast (R := ℚ)) hbez_tot
  rw [Nat.cast_sub hf_deg] at hdp_q
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ s.card)] at hbez_q
  push_cast at hdp_q htau_q hbez_q
  linear_combination -hbez_q + htau_q + hdp_q

/-- Factorization formula for a free arrangement $\mathcal{C}$ of $k \ge 2$ smooth conics with
$n_2, n_3, n_4$ ordinary singularities, $t_3, t_5, t_7$ singularities of types $A_3, A_5, A_7$,
and exponents $(d_1, d_2)$:
$$\mathfrak{P}(\mathcal{C}; t) = (1 + d_1 t)(1 + d_2 t).$$ -/
theorem conicArrangement_aSing_poincare_eq {ι : Type*} {s : Finset ι} {C : ι → PlanePoly}
    (hk : 2 ≤ s.card) (hC : IsCurveArrangement s (fun _ ↦ 2) C)
    (hA : HasOnlyConicASingularities s C)
    (hfree : IsFreePlaneCurve (2 * s.card) (arrangementPoly s C)) :
    let (d₁, d₂) := planeCurveExponents (2 * s.card) (arrangementPoly s C)
    conicArrangementPoincarePoly s C =
      (1 + Polynomial.C (d₁ : ℚ) * Polynomial.X) * (1 + Polynomial.C (d₂ : ℚ) * Polynomial.X) := by
  have hcoeff := conicArrangement_aSing_coeff_eq hk hC hA hfree
  have hmdr := two_mul_mdr_le_of_isFreePlaneCurve hfree
  rw [planeCurveExponents_def] at hcoeff ⊢
  dsimp only at hcoeff ⊢
  have hsum : (mdr (arrangementPoly s C) : ℚ) +
      ((2 * s.card - 1 - mdr (arrangementPoly s C) : ℕ) : ℚ) = 2 * (s.card : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast; ring
  rw [conicArrangementPoincarePoly_def, one_add_mul_one_add, hcoeff, hsum]

/-- Splitting over `ℚ` of the combinatorial Poincaré polynomial $\mathfrak{P}(\mathcal{C}; t)$
for a free arrangement $\mathcal{C}$ of $k \ge 2$ smooth conics with ordinary $2$-, $3$-, $4$-fold
points and $A_3, A_5, A_7$ singularities. -/
theorem conicArrangement_aSing_poincare_splits {ι : Type*} {s : Finset ι} {C : ι → PlanePoly}
    (hk : 2 ≤ s.card) (hC : IsCurveArrangement s (fun _ ↦ 2) C)
    (hA : HasOnlyConicASingularities s C)
    (hfree : IsFreePlaneCurve (2 * s.card) (arrangementPoly s C)) :
    (conicArrangementPoincarePoly s C).Splits := by
  have heq := conicArrangement_aSing_poincare_eq hk hC hA hfree
  dsimp only at heq
  rw [heq]
  exact splits_one_add_mul_one_add _ _

end ConicASingularities

/-! ### 4. Theorem 1.8: Combinatorial inequality for free $d$-arrangements -/

section DArrangements

private lemma dArrangement_free_ineq_of_tau_eq {ι : Type*} {d : ℕ} {s : Finset ι}
    {C : ι → PlanePoly} (hk : 2 ≤ s.card) (hd : 2 ≤ d) (hD : IsDArrangement d s C)
    (htau : totalTjurinaNumber (arrangementPoly s C) =
      ∑ r ∈ Finset.Icc 2 s.card, (r - 1) ^ 2 * singCount s C r)
    (hfree : IsFreePlaneCurve (d * s.card) (arrangementPoly s C)) :
    3 + 3 * (d : ℤ) * (s.card : ℤ) * ((d : ℤ) - 2) ≤
      ∑ r ∈ Finset.Icc 2 s.card, ((r : ℤ) ^ 2 - 5 * (r : ℤ) + 4) * (singCount s C r : ℤ) := by
  let f := arrangementPoly s C
  have hsum_deg : (∑ _i ∈ s, d) = d * s.card := by simp [mul_comm]
  have hf_hom : f.IsHomogeneous (d * s.card) := hsum_deg ▸ hD.2.1.isHomogeneous
  have hf_deg : 1 ≤ d * s.card := by nlinarith
  have hf_sq : Squarefree f := hD.2.1.squarefree
  have hbez := sum_choose_two_singCount_eq hD.2.1 hD.2.2
  have hsq_nat : (d * s.card) ^ 2 = d ^ 2 * s.card + ∑ p ∈ s.offDiag, d * d := by
    have h := sum_sq_add_offDiag s (fun _ ↦ d)
    simpa [Finset.sum_const, smul_eq_mul, mul_comm s.card] using h
  have hbez_z : (∑ r ∈ Finset.Icc 2 s.card, ((r : ℤ) * ((r : ℤ) - 1)) * (singCount s C r : ℤ)) =
      (d : ℤ) ^ 2 * ((s.card : ℤ) ^ 2 - (s.card : ℤ)) := by
    have h1 := congrArg (Nat.cast (R := ℤ)) hbez
    have h2 := congrArg (Nat.cast (R := ℤ)) hsq_nat
    rw [Nat.cast_pow, Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_pow] at h2
    have h3 : (∑ r ∈ Finset.Icc 2 s.card, ((r : ℤ) * ((r : ℤ) - 1)) * (singCount s C r : ℤ)) =
        ((∑ p ∈ s.offDiag, d * d : ℕ) : ℤ) := by
      rw [h1]; push_cast
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hr1 : 1 ≤ r := by have := (Finset.mem_Icc.mp hr).1; omega
      rw [Nat.cast_sub hr1]; push_cast; ring
    rw [h3]; linear_combination -h2
  have htau_z : (totalTjurinaNumber f : ℤ) =
      ∑ r ∈ Finset.Icc 2 s.card, ((r : ℤ) - 1) ^ 2 * (singCount s C r : ℤ) := by
    have h := congrArg (Nat.cast (R := ℤ)) htau
    push_cast at h; rw [h]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr1 : 1 ≤ r := by have := (Finset.mem_Icc.mp hr).1; omega
    rw [Nat.cast_sub hr1]; push_cast; ring
  have hdp := (duPlessisWall_totalTjurinaNumber hf_hom hf_deg hf_sq).mp hfree
  have hmdr : 2 * mdr f ≤ d * s.card - 1 := two_mul_mdr_le_of_isFreePlaneCurve hfree
  have hle_prod : mdr f * (d * s.card - 1 - mdr f) ≤ (d * s.card - 1) ^ 2 := by
    have h1 : mdr f ≤ d * s.card - 1 := by omega
    have h2 : d * s.card - 1 - mdr f ≤ d * s.card - 1 := by omega
    calc mdr f * (d * s.card - 1 - mdr f) ≤ (d * s.card - 1) * (d * s.card - 1) :=
          Nat.mul_le_mul h1 h2
      _ = (d * s.card - 1) ^ 2 := (sq _).symm
  have hdp_z : (totalTjurinaNumber f : ℤ) =
      ((d : ℤ) * (s.card : ℤ) - 1) ^ 2 + (mdr f : ℤ) ^ 2 -
        (mdr f : ℤ) * ((d : ℤ) * (s.card : ℤ) - 1) := by
    have h := congrArg (Nat.cast (R := ℤ)) hdp
    rw [Nat.cast_sub hle_prod, Nat.cast_pow, Nat.cast_mul,
      Nat.cast_sub (by omega : mdr f ≤ d * s.card - 1), Nat.cast_sub hf_deg] at h
    push_cast at h
    linear_combination -h
  let f₀ : ℤ := ∑ r ∈ Finset.Icc 2 s.card, (singCount s C r : ℤ)
  let f₁ : ℤ := ∑ r ∈ Finset.Icc 2 s.card, (r : ℤ) * (singCount s C r : ℤ)
  let f₂ : ℤ := ∑ r ∈ Finset.Icc 2 s.card, (r : ℤ) ^ 2 * (singCount s C r : ℤ)
  have hf_bez : f₂ - f₁ = (d : ℤ) ^ 2 * ((s.card : ℤ) ^ 2 - (s.card : ℤ)) := by
    rw [← hbez_z]; dsimp only [f₂, f₁]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    ring
  have hf_tau : (totalTjurinaNumber f : ℤ) = f₂ - 2 * f₁ + f₀ := by
    rw [htau_z]; dsimp only [f₂, f₁, f₀]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    ring
  have hsum_target :
      (∑ r ∈ Finset.Icc 2 s.card, ((r : ℤ) ^ 2 - 5 * (r : ℤ) + 4) * (singCount s C r : ℤ)) =
        f₂ - 5 * f₁ + 4 * f₀ := by
    dsimp only [f₂, f₁, f₀]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    ring
  have hid : (3 + 3 * (d : ℤ) * (s.card : ℤ) * ((d : ℤ) - 2)) - (f₂ - 5 * f₁ + 4 * f₀) =
      -(2 * (mdr f : ℤ) - ((d : ℤ) * (s.card : ℤ) - 1)) ^ 2 := by
    linear_combination -4 * hdp_z + 4 * hf_tau + 3 * hf_bez
  have hsq_nonneg : (0 : ℤ) ≤ (2 * (mdr f : ℤ) - ((d : ℤ) * (s.card : ℤ) - 1)) ^ 2 :=
    sq_nonneg _
  rw [hsum_target]
  set A : ℤ := 3 + 3 * (d : ℤ) * (s.card : ℤ) * ((d : ℤ) - 2)
  set B : ℤ := f₂ - 5 * f₁ + 4 * f₀
  set S : ℤ := (2 * (mdr f : ℤ) - ((d : ℤ) * (s.card : ℤ) - 1)) ^ 2
  omega

/-- Combinatorial inequality for a free $d$-arrangement $\mathcal{C}$ with $k \ge 2$ components
of degree $d \ge 2$ whose singularities are all quasi-homogeneous:
$$\sum_{r \ge 2} (r^2 - 5r + 4) n_r \ge 3 + 3dk(d - 2).$$ -/
theorem dArrangement_free_ineq {ι : Type*} {d : ℕ} {s : Finset ι} {C : ι → PlanePoly}
    (hk : 2 ≤ s.card) (hd : 2 ≤ d) (hD : IsDArrangement d s C)
    (hqh : ∀ p ∈ projSingLocus (arrangementPoly s C), IsQuasiHomogeneousAt p (arrangementPoly s C))
    (hfree : IsFreePlaneCurve (d * s.card) (arrangementPoly s C)) :
    3 + 3 * (d : ℤ) * (s.card : ℤ) * ((d : ℤ) - 2) ≤
      ∑ r ∈ Finset.Icc 2 s.card, ((r : ℤ) ^ 2 - 5 * (r : ℤ) + 4) * (singCount s C r : ℤ) :=
  dArrangement_free_ineq_of_tau_eq hk hd hD
    (totalTjurinaNumber_eq_sum_ord hD.2.1 fun p hp ↦ ⟨hD.2.2 p hp, hqh p hp⟩) hfree

private lemma twoArrangement_free_ineq_of_tau_eq {ι : Type*} {s : Finset ι} {C : ι → PlanePoly}
    (hk : 2 ≤ s.card) (hD : IsDArrangement 2 s C)
    (htau : totalTjurinaNumber (arrangementPoly s C) =
      ∑ r ∈ Finset.Icc 2 s.card, (r - 1) ^ 2 * singCount s C r)
    (hfree : IsFreePlaneCurve (2 * s.card) (arrangementPoly s C)) :
    3 + 2 * (singCount s C 2 : ℤ) + 2 * (singCount s C 3 : ℤ) ≤
      ∑ r ∈ Finset.Icc 5 s.card, ((r : ℤ) ^ 2 - 5 * (r : ℤ) + 4) * (singCount s C r : ℤ) := by
  have hineq := dArrangement_free_ineq_of_tau_eq hk le_rfl hD htau hfree
  let g : ℕ → ℤ := fun r ↦ ((r : ℤ) ^ 2 - 5 * (r : ℤ) + 4) * (singCount s C r : ℤ)
  have hg_zero {r : ℕ} (hr : s.card < r) : g r = 0 := by
    simp [g, singCount_eq_zero_of_card_lt s C hr]
  let M : ℕ := s.card + 4
  have hsum_ext1 : ∑ r ∈ Finset.Icc 2 s.card, g r = ∑ r ∈ Finset.Icc 2 M, g r := by
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega)) fun r hr hrnot ↦ ?_
    rw [Finset.mem_Icc, not_and_or, not_le] at hrnot
    rcases hrnot with hlt | hgt
    · exfalso; have := (Finset.mem_Icc.mp hr).1; omega
    · exact hg_zero (Nat.lt_of_not_ge hgt)
  have hsum_ext2 : ∑ r ∈ Finset.Icc 5 s.card, g r = ∑ r ∈ Finset.Icc 5 M, g r := by
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega)) fun r hr hrnot ↦ ?_
    rw [Finset.mem_Icc, not_and_or, not_le] at hrnot
    rcases hrnot with hlt | hgt
    · exfalso; have := (Finset.mem_Icc.mp hr).1; omega
    · exact hg_zero (Nat.lt_of_not_ge hgt)
  have hdecomp : Finset.Icc 2 M = insert 2 (insert 3 (insert 4 (Finset.Icc 5 M))) := by
    ext r; simp only [Finset.mem_Icc, Finset.mem_insert, M]; omega
  have h2_not : (2 : ℕ) ∉ insert 3 (insert 4 (Finset.Icc 5 M)) := by simp
  have h3_not : (3 : ℕ) ∉ insert 4 (Finset.Icc 5 M) := by simp
  have h4_not : (4 : ℕ) ∉ Finset.Icc 5 M := by simp
  have hsum_peel : ∑ r ∈ Finset.Icc 2 M, g r =
      g 2 + g 3 + g 4 + ∑ r ∈ Finset.Icc 5 M, g r := by
    rw [hdecomp, Finset.sum_insert h2_not, Finset.sum_insert h3_not,
      Finset.sum_insert h4_not, add_assoc, add_assoc]
  have hg2 : g 2 = -2 * (singCount s C 2 : ℤ) := by dsimp [g]
  have hg3 : g 3 = -2 * (singCount s C 3 : ℤ) := by dsimp [g]
  have hg4 : g 4 = 0 := by dsimp [g]; norm_num
  have htot : (∑ r ∈ Finset.Icc 2 s.card, g r) =
      -2 * (singCount s C 2 : ℤ) - 2 * (singCount s C 3 : ℤ) +
        ∑ r ∈ Finset.Icc 5 s.card, g r := by
    rw [hsum_ext1, hsum_peel, hg2, hg3, hg4, ← hsum_ext2]
    ring
  have hineq' : 3 + 3 * (2 : ℤ) * (s.card : ℤ) * ((2 : ℤ) - 2) ≤
      ∑ r ∈ Finset.Icc 2 s.card, g r := hineq
  rw [htot] at hineq'
  ring_nf at hineq'
  change 3 + 2 * (singCount s C 2 : ℤ) + 2 * (singCount s C 3 : ℤ) ≤
    ∑ r ∈ Finset.Icc 5 s.card, g r
  set n₂ : ℤ := (singCount s C 2 : ℤ)
  set n₃ : ℤ := (singCount s C 3 : ℤ)
  set S₅ : ℤ := ∑ r ∈ Finset.Icc 5 s.card, g r
  omega

/-- Combinatorial inequality for a free $2$-arrangement $\mathcal{C}$ of smooth conics with
only ordinary quasi-homogeneous singularities:
$$\sum_{r \ge 5} (r^2 - 5r + 4) n_r \ge 3 + 2 n_2 + 2 n_3.$$ -/
theorem twoArrangement_free_ineq {ι : Type*} {s : Finset ι} {C : ι → PlanePoly}
    (hk : 2 ≤ s.card) (hD : IsDArrangement 2 s C)
    (hqh : ∀ p ∈ projSingLocus (arrangementPoly s C), IsQuasiHomogeneousAt p (arrangementPoly s C))
    (hfree : IsFreePlaneCurve (2 * s.card) (arrangementPoly s C)) :
    3 + 2 * (singCount s C 2 : ℤ) + 2 * (singCount s C 3 : ℤ) ≤
      ∑ r ∈ Finset.Icc 5 s.card, ((r : ℤ) ^ 2 - 5 * (r : ℤ) + 4) * (singCount s C r : ℤ) :=
  twoArrangement_free_ineq_of_tau_eq hk hD
    (totalTjurinaNumber_eq_sum_ord hD.2.1 fun p hp ↦ ⟨hD.2.2 p hp, hqh p hp⟩) hfree

/-- Combinatorial inequality for a free $2$-arrangement of smooth conics whose ordinary
singularities all have multiplicity `r ≤ 4` (where quasi-homogeneity holds automatically):
$\sum_{r \ge 5} (r^2 - 5r + 4) n_r \ge 3 + 2 n_2 + 2 n_3$. -/
theorem twoArrangement_free_ineq_of_mult_le_four {ι : Type*} {s : Finset ι} {C : ι → PlanePoly}
    (hk : 2 ≤ s.card) (hD : IsDArrangement 2 s C)
    (hle : ∀ p ∈ projSingLocus (arrangementPoly s C), pointMult s C p ≤ 4)
    (hfree : IsFreePlaneCurve (2 * s.card) (arrangementPoly s C)) :
    3 + 2 * (singCount s C 2 : ℤ) + 2 * (singCount s C 3 : ℤ) ≤
      ∑ r ∈ Finset.Icc 5 s.card, ((r : ℤ) ^ 2 - 5 * (r : ℤ) + 4) * (singCount s C r : ℤ) :=
  twoArrangement_free_ineq_of_tau_eq hk hD
    (totalTjurinaNumber_eq_sum_ord_of_mult_le_four hD.2.1 hD.2.2 hle) hfree

/-- Nonexistence of a free $2$-arrangement of $k \ge 2$ smooth conics admitting only ordinary
singularities of multiplicity at most `4`. -/
theorem not_exists_free_twoArrangement_of_mult_le_four {ι : Type*} {s : Finset ι}
    {C : ι → PlanePoly} (hk : 2 ≤ s.card) (hD : IsDArrangement 2 s C)
    (hle : ∀ p ∈ projSingLocus (arrangementPoly s C), pointMult s C p ≤ 4) :
    ¬ IsFreePlaneCurve (2 * s.card) (arrangementPoly s C) := by
  classical
  intro hfree
  have hineq := twoArrangement_free_ineq_of_mult_le_four hk hD hle hfree
  have hsum_deg : (∑ _i ∈ s, 2) = 2 * s.card := by simp [mul_comm]
  have hf_hom : (arrangementPoly s C).IsHomogeneous (2 * s.card) :=
    hsum_deg ▸ hD.2.1.isHomogeneous
  have hf_deg : 1 ≤ 2 * s.card := by omega
  have hf_sq : Squarefree (arrangementPoly s C) := hD.2.1.squarefree
  have hzero :
      (∑ r ∈ Finset.Icc 5 s.card, ((r : ℤ) ^ 2 - 5 * (r : ℤ) + 4) * (singCount s C r : ℤ)) =
        0 := by
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    have hr5 : 5 ≤ r := (Finset.mem_Icc.mp hr).1
    have hcnt0 : singCount s C r = 0 := by
      rw [singCount_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p hp hmult
      have hpsing := (mem_projSingFinset_iff hf_hom hf_deg hf_sq).mp hp
      have hp4 := hle p hpsing
      omega
    simp [hcnt0]
  rw [hzero] at hineq
  have hn2 : (0 : ℤ) ≤ (singCount s C 2 : ℤ) := Nat.cast_nonneg _
  have hn3 : (0 : ℤ) ≤ (singCount s C 3 : ℤ) := Nat.cast_nonneg _
  omega

end DArrangements

end Papers.arxiv_2412_08436
