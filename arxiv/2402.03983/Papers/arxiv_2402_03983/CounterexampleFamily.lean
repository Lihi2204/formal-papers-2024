module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evan Randles, "A note on the completeness
   of Fourier-based metrics on measures", arXiv:2402.03983, https://arxiv.org/abs/2402.03983v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_03983.MeasureFourier
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Calculus.ContDiff.FaaDiBruno
import TauCeti.MeasureTheory.VectorMeasure.WithDensity

/-!
# Schwartz Counterexample Family in Prescribed Moment Spaces

Construction and analytic verification under standard Lean axioms of the family of Schwartz
functions $\phi_\delta$ and complex finite Borel measures $\mu_{1/\delta} \in \mathcal{M}_m^M$
used to establish incompleteness of $(\mathcal{M}_m^M, d_m)$ in Evan Randles, *A note on the
completeness of Fourier-based metrics on measures* (`arXiv:2402.03983v1`):

1. **Moment polynomial**: $P(\xi) = \sum_{|\gamma| \le m} \frac{M_\gamma}{\gamma!}
   (-i\xi)^\gamma$ (`momentPoly`), smoothness, temperate growth, and multi-index derivative
   extraction at the origin (`multiIndexDeriv_momentPoly_zero`).
2. **Smooth flat perturbation**: $f_\delta(\xi) = \|\xi\|^{m+2} \sin(1/\|\xi\|^m)
   e^{-\delta/\|\xi\|^2}$ for $\xi \neq 0$ and $f_\delta(0) = 0$ (`oscPerturb`), smoothness
   (`contDiff_oscPerturb`), vanishing of all derivatives at $0$
   (`iteratedFDeriv_oscPerturb_zero`, `coordinateDeriv_oscPerturb_zero`), and temperate growth
   (`hasTemperateGrowth_oscPerturb`).
3. **Schwartz family and inverse-Fourier measures**: $\phi_\delta(\xi) = (P(\xi) +
   f_\delta(\xi)) e^{-\|\xi\|^{2m}}$ (`phi`, `phiSchwartz`), inverse Fourier density
   $\widecheck{\phi_\delta}$ (`phiInv`), complex measure $\mu_{1/\delta}$ (`phiMeasure`), finite
   moments (`hasFiniteMoment_phiMeasure`), Fourier inversion (`fourierTransform_phiMeasure`), and
   membership $\mu_{1/\delta} \in \mathcal{M}_m^M$ (`phiMeasure_mem_momentMeasureSet`).
4. **Lipschitz estimate and counterexample**: repaired bound $d_m(\mu_{1/\delta_1},
   \mu_{1/\delta_2}) \le |\delta_1 - \delta_2|$ (`fourierDist_phiMeasure_le`) and explicit
   counterexamples (`not_fourierDist_phiMeasure_le_self_sub`,
   `not_fourierDist_phiMeasure_le_self_sub_witness`) to the literal printed misprint
   $|\delta_2 - \delta_2|$.

## Main declarations

* `multiIndexBall`, `momentPoly`, `multiIndexDeriv_momentPoly_zero`
* `oscPerturb`, `contDiff_oscPerturb`, `iteratedFDeriv_oscPerturb_zero`,
  `coordinateDeriv_oscPerturb_zero`, `hasTemperateGrowth_oscPerturb`
* `phi`, `phiSchwartz`, `phiInv`, `integrable_phiInv`, `phiMeasure`,
  `hasFiniteMoment_phiMeasure`, `fourierTransform_phiMeasure`, `phiMeasure_mem_momentMeasureSet`
* `fourierDist_phiMeasure_le`, `not_fourierDist_phiMeasure_le_self_sub`,
  `not_fourierDist_phiMeasure_le_self_sub_witness`

## Source correspondence

* `main.tex`:
  * `\label{lem:SchwartzFunctions}`: `momentPoly`, `oscPerturb`, `phi`, `phiSchwartz`,
    `phiInv`, `phiMeasure`, `fourierTransform_phiMeasure`, `phiMeasure_mem_momentMeasureSet`
  * `\label{lem:Lipshitz}`: `fourierDist_phiMeasure_le`,
    `not_fourierDist_phiMeasure_le_self_sub`, `not_fourierDist_phiMeasure_le_self_sub_witness`

## Formalization Notes

* In `\label{lem:Lipshitz}` (`arXiv:2402.03983v1`), the displayed bound is printed as
  $d_m(\mu_{1/\delta_1}, \mu_{1/\delta_2}) \le |\delta_2 - \delta_2|$ instead of
  $|\delta_1 - \delta_2|$. Both the repaired inequality (`fourierDist_phiMeasure_le`) and
  a counterexample to the literal printed formula (`not_fourierDist_phiMeasure_le_self_sub`)
  are formalized here.
-/

public section
noncomputable section

open MeasureTheory Filter Topology
open scoped ContDiff FourierTransform InnerProductSpace RealInnerProductSpace SchwartzMap

namespace Papers.arxiv_2402_03983

private lemma natCast_le_infty (k : ℕ) : (k : WithTop ℕ∞) ≤ ∞ :=
  WithTop.coe_le_coe.mpr le_top

/-! ### 1. Moment polynomial -/

/-- The finite set of multi-indices `γ : MultiIndex d` of total order `multiIndexOrder γ ≤ m`. -/
@[expose] def multiIndexBall (d m : ℕ) : Finset (MultiIndex d) :=
  (Fintype.piFinset fun _ : Fin d ↦ Finset.range (m + 1)).filter
    fun γ ↦ multiIndexOrder γ ≤ m

@[simp]
lemma mem_multiIndexBall_iff {d m : ℕ} {γ : MultiIndex d} :
    γ ∈ multiIndexBall d m ↔ multiIndexOrder γ ≤ m := by
  simp only [multiIndexBall, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro hγ j
  have hj : γ j ≤ multiIndexOrder γ := by
    rw [multiIndexOrder_def]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
  omega

/-- The multivariate moment-matching polynomial
`P(ξ) = ∑_{|γ| ≤ m} (M γ / γ!) * (-i)^|γ| * ξ^γ`. -/
@[expose] def momentPoly (d m : ℕ) (M : MultiIndex d → ℂ)
    (ξ : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∑ γ ∈ multiIndexBall d m,
    (M γ / (multiIndexFactorial γ : ℂ)) * (-Complex.I) ^ multiIndexOrder γ *
      (coordMonomial ξ γ : ℂ)

/-- Unfolding identity for `momentPoly`. -/
lemma momentPoly_def (d m : ℕ) (M : MultiIndex d → ℂ) (ξ : EuclideanSpace ℝ (Fin d)) :
    momentPoly d m M ξ =
      ∑ γ ∈ multiIndexBall d m,
        (M γ / (multiIndexFactorial γ : ℂ)) * (-Complex.I) ^ multiIndexOrder γ *
          (coordMonomial ξ γ : ℂ) :=
  rfl

@[simp]
lemma momentPoly_zero (d m : ℕ) (M : MultiIndex d → ℂ) : momentPoly d m M 0 = M 0 := by
  rw [momentPoly_def]
  have h0 : (0 : MultiIndex d) ∈ multiIndexBall d m := mem_multiIndexBall_iff.mpr (by simp)
  rw [Finset.sum_eq_single 0]
  · simp
  · intro γ _ hγ
    simp [coordMonomial_zero_left hγ]
  · intro habs
    exact absurd h0 habs

private def coordProjC {d : ℕ} (j : Fin d) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (PiLp.proj 2 (fun _ : Fin d ↦ ℝ) j)

private lemma coordProjC_apply {d : ℕ} (j : Fin d) (ξ : EuclideanSpace ℝ (Fin d)) :
    coordProjC j ξ = (ξ j : ℂ) :=
  rfl

private lemma coordProjC_single {d : ℕ} (j i : Fin d) :
    coordProjC j (EuclideanSpace.single i (1 : ℝ)) = if i = j then 1 else 0 := by
  simp only [coordProjC_apply, EuclideanSpace.single, PiLp.single_apply]
  by_cases hij : j = i
  · subst hij
    simp
  · simp [hij, Ne.symm hij]

private def monomialC {d : ℕ} (γ : MultiIndex d) (ξ : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∏ j : Fin d, (ξ j : ℂ) ^ γ j

private lemma monomialC_eq_coordMonomial {d : ℕ} (γ : MultiIndex d)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    monomialC γ ξ = (coordMonomial ξ γ : ℂ) := by
  rw [monomialC, coordMonomial_def]
  push_cast
  rfl

private lemma hasTemperateGrowth_finset_prod_monomial {d : ℕ} (γ : MultiIndex d)
    (s : Finset (Fin d)) :
    Function.HasTemperateGrowth
      fun ξ : EuclideanSpace ℝ (Fin d) ↦ ∏ j ∈ s, (coordProjC j ξ) ^ γ j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    simp_rw [Finset.prod_insert hj]
    exact ((coordProjC j).hasTemperateGrowth.pow (γ j)).mul ih

private lemma hasTemperateGrowth_monomialC {d : ℕ} (γ : MultiIndex d) :
    Function.HasTemperateGrowth (monomialC γ) := by
  have heq : monomialC γ = fun ξ : EuclideanSpace ℝ (Fin d) ↦
      ∏ j ∈ Finset.univ, (coordProjC j ξ) ^ γ j := rfl
  rw [heq]
  exact hasTemperateGrowth_finset_prod_monomial γ Finset.univ

/-- `momentPoly d m M` has temperate growth on `EuclideanSpace ℝ (Fin d)`. -/
lemma hasTemperateGrowth_momentPoly {d m : ℕ} (M : MultiIndex d → ℂ) :
    Function.HasTemperateGrowth (momentPoly d m M) := by
  have heq : momentPoly d m M = fun ξ : EuclideanSpace ℝ (Fin d) ↦
      ∑ γ ∈ multiIndexBall d m,
        ((M γ / (multiIndexFactorial γ : ℂ)) * (-Complex.I) ^ multiIndexOrder γ) *
          monomialC γ ξ := by
    ext ξ
    simp [momentPoly_def, monomialC_eq_coordMonomial]
  rw [heq]
  exact Function.HasTemperateGrowth.sum fun γ _ ↦
    (Function.HasTemperateGrowth.const _).mul (hasTemperateGrowth_monomialC γ)

@[fun_prop]
lemma contDiff_momentPoly {d m : ℕ} (M : MultiIndex d → ℂ) :
    ContDiff ℝ ∞ (momentPoly d m M) :=
  (hasTemperateGrowth_momentPoly M).1

private lemma hasFDerivAt_coordProjC_pow {d : ℕ} (i : Fin d) (k : ℕ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) ↦ (coordProjC i x) ^ k)
      (((k : ℂ) * (coordProjC i ξ) ^ (k - 1)) • coordProjC i) ξ := by
  have hpow : HasDerivAt (fun z : ℂ ↦ z ^ k) ((k : ℂ) * (coordProjC i ξ) ^ (k - 1))
      (coordProjC i ξ) := by
    cases k with
    | zero => simpa using hasDerivAt_const (coordProjC i ξ) (1 : ℂ)
    | succ n => simpa using hasDerivAt_pow (n + 1) (coordProjC i ξ)
  refine ((hpow.hasFDerivAt.restrictScalars ℝ).comp ξ (coordProjC i).hasFDerivAt).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ ?_)
  simp [mul_comm]

private lemma fderiv_finset_prod_single_of_notMem {d : ℕ} (γ : MultiIndex d)
    {s : Finset (Fin d)} {j : Fin d} (hj : j ∉ s) (ξ : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) ↦ ∏ i ∈ s, (coordProjC i x) ^ γ i)
      (fderiv ℝ (fun x : EuclideanSpace ℝ (Fin d) ↦ ∏ i ∈ s, (coordProjC i x) ^ γ i) ξ) ξ ∧
    fderiv ℝ (fun x : EuclideanSpace ℝ (Fin d) ↦ ∏ i ∈ s, (coordProjC i x) ^ γ i) ξ
      (EuclideanSpace.single j (1 : ℝ)) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : HasFDerivAt
        (fun x : EuclideanSpace ℝ (Fin d) ↦ ∏ i ∈ (∅ : Finset (Fin d)), (coordProjC i x) ^ γ i)
        (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℂ) ξ := by
      simpa using hasFDerivAt_const (1 : ℂ) ξ
    exact ⟨h0.fderiv ▸ h0, by rw [h0.fderiv]; simp⟩
  | @insert a s ha ih =>
    have hja : j ≠ a := fun h ↦ hj (h ▸ Finset.mem_insert_self a s)
    obtain ⟨ih1, ih2⟩ := ih (fun h ↦ hj (Finset.mem_insert_of_mem h))
    have hmul : HasFDerivAt
        (fun x : EuclideanSpace ℝ (Fin d) ↦
          (coordProjC a x) ^ γ a * ∏ i ∈ s, (coordProjC i x) ^ γ i)
        ((coordProjC a ξ) ^ γ a •
            fderiv ℝ (fun x : EuclideanSpace ℝ (Fin d) ↦ ∏ i ∈ s, (coordProjC i x) ^ γ i) ξ +
          (∏ i ∈ s, (coordProjC i ξ) ^ γ i) •
            (((γ a : ℂ) * (coordProjC a ξ) ^ (γ a - 1)) • coordProjC a)) ξ :=
      (hasFDerivAt_coordProjC_pow a (γ a) ξ).mul ih1
    simp_rw [Finset.prod_insert ha]
    refine ⟨hmul.fderiv ▸ hmul, ?_⟩
    rw [hmul.fderiv]
    simp [coordProjC_single, hja, ih2]

private lemma fderiv_monomialC_single {d : ℕ} (γ : MultiIndex d) (j : Fin d)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (monomialC γ) ξ (EuclideanSpace.single j (1 : ℝ)) =
      (γ j : ℂ) * monomialC (fun i ↦ if i = j then γ j - 1 else γ i) ξ := by
  have hsplit : monomialC γ = fun x ↦
      (coordProjC j x) ^ γ j * ∏ i ∈ Finset.univ.erase j, (coordProjC i x) ^ γ i := by
    ext x
    change ∏ i : Fin d, (coordProjC i x) ^ γ i = _
    rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ (coordProjC i x) ^ γ i)
      (Finset.mem_univ j)]
  obtain ⟨h2, h2_single⟩ := fderiv_finset_prod_single_of_notMem γ
    (Finset.notMem_erase j Finset.univ) ξ
  have hmul : HasFDerivAt
      (fun x : EuclideanSpace ℝ (Fin d) ↦
        (coordProjC j x) ^ γ j * ∏ i ∈ Finset.univ.erase j, (coordProjC i x) ^ γ i)
      ((coordProjC j ξ) ^ γ j •
          fderiv ℝ (fun x : EuclideanSpace ℝ (Fin d) ↦
            ∏ i ∈ Finset.univ.erase j, (coordProjC i x) ^ γ i) ξ +
        (∏ i ∈ Finset.univ.erase j, (coordProjC i ξ) ^ γ i) •
          (((γ j : ℂ) * (coordProjC j ξ) ^ (γ j - 1)) • coordProjC j)) ξ :=
    (hasFDerivAt_coordProjC_pow j (γ j) ξ).mul h2
  rw [hsplit, hmul.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, coordProjC_single, ite_true, mul_one, h2_single,
    mul_zero]
  rw [monomialC, ← Finset.mul_prod_erase Finset.univ
    (fun i ↦ (ξ i : ℂ) ^ (if i = j then γ j - 1 else γ i)) (Finset.mem_univ j)]
  simp only [ite_true, coordProjC_apply]
  have hprod : ∏ x ∈ Finset.univ.erase j, (ξ x : ℂ) ^ (if x = j then γ j - 1 else γ x) =
      ∏ x ∈ Finset.univ.erase j, (ξ x : ℂ) ^ γ x :=
    Finset.prod_congr rfl fun i hi ↦ by rw [ite_eq_right (Finset.ne_of_mem_erase hi)]
  rw [hprod]
  ring

private lemma coordinateDeriv_monomialC {d : ℕ} (γ : MultiIndex d) (α : List (Fin d))
    (ξ : EuclideanSpace ℝ (Fin d)) :
    TauCeti.coordinateDeriv α (monomialC γ) ξ =
      (∏ j : Fin d, (Nat.descFactorial (γ j) (α.count j) : ℂ)) *
        monomialC (fun j ↦ γ j - α.count j) ξ := by
  induction α generalizing ξ with
  | nil => simp [monomialC]
  | cons j js ih =>
    rw [TauCeti.coordinateDeriv_cons, funext ih]
    set Cjs : ℂ := ∏ i : Fin d, (Nat.descFactorial (γ i) (js.count i) : ℂ)
    set γ' : MultiIndex d := fun i ↦ γ i - js.count i
    have hdiff : DifferentiableAt ℝ (monomialC γ') ξ :=
      ((hasTemperateGrowth_monomialC γ').1.differentiable (by simp)).differentiableAt
    have hsm : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ Cjs * monomialC γ' y)
        (Cjs • fderiv ℝ (monomialC γ') ξ) ξ :=
      hdiff.hasFDerivAt.const_mul Cjs
    rw [hsm.fderiv, smul_apply, smul_eq_mul, fderiv_monomialC_single γ' j ξ]
    have hcoeff :
        Cjs * (γ' j : ℂ) =
          ∏ i : Fin d, (Nat.descFactorial (γ i) ((j :: js).count i) : ℂ) := by
      dsimp only [Cjs, γ']
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
        ← Finset.mul_prod_erase Finset.univ
          (fun i ↦ (Nat.descFactorial (γ i) ((j :: js).count i) : ℂ)) (Finset.mem_univ j)]
      rw [mul_right_comm]
      congr 1
      · rw [List.count_cons_self, ← Nat.cast_mul, mul_comm, ← Nat.descFactorial_succ]
      · refine Finset.prod_congr rfl fun i hi ↦ ?_
        rw [List.count_cons_of_ne (Finset.ne_of_mem_erase hi).symm]
    have hexp : (fun i ↦ if i = j then γ' j - 1 else γ' i) =
        fun i ↦ γ i - (j :: js).count i := by
      ext i
      by_cases hij : i = j
      · subst hij
        rw [List.count_cons_self, Nat.sub_sub]
        simp [γ']
      · rw [List.count_cons_of_ne (Ne.symm hij)]
        simp [γ', hij]
    rw [← mul_assoc, hcoeff, hexp]

private lemma coordinateDeriv_multiIndexWords_monomialC_zero {d : ℕ} (γ β : MultiIndex d) :
    TauCeti.coordinateDeriv (multiIndexWords β) (monomialC γ) 0 =
      if γ = β then (multiIndexFactorial β : ℂ) else 0 := by
  rw [coordinateDeriv_monomialC]
  simp only [count_multiIndexWords]
  split_ifs with h
  · subst h
    simp [Nat.descFactorial_self, multiIndexFactorial_def, monomialC]
  · obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp h
    rcases lt_or_gt_of_ne hj₀ with hlt | hgt
    · have h0 : Nat.descFactorial (γ j₀) (β j₀) = 0 := Nat.descFactorial_of_lt hlt
      have hprod : ∏ j : Fin d, (Nat.descFactorial (γ j) (β j) : ℂ) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [h0])
      rw [hprod, zero_mul]
    · have hne : γ j₀ - β j₀ ≠ 0 := by omega
      have hm0 : monomialC (fun j ↦ γ j - β j) 0 = 0 := by
        rw [monomialC]
        exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hne])
      rw [hm0, mul_zero]

/-- At the origin, the `β`-th multi-index derivative of `momentPoly d m M` equals
`(-i)^|β| * M β` whenever `multiIndexOrder β ≤ m`. -/
theorem multiIndexDeriv_momentPoly_zero {d m : ℕ} (M : MultiIndex d → ℂ)
    {β : MultiIndex d} (hβ : multiIndexOrder β ≤ m) :
    TauCeti.coordinateDeriv (multiIndexWords β) (momentPoly d m M) 0 =
      (-Complex.I) ^ multiIndexOrder β * M β := by
  have hpoly : momentPoly d m M = ∑ γ ∈ multiIndexBall d m, fun ξ ↦
      ((M γ / (multiIndexFactorial γ : ℂ)) * (-Complex.I) ^ multiIndexOrder γ) *
        monomialC γ ξ := by
    ext ξ
    simp [momentPoly_def, monomialC_eq_coordMonomial]
  rw [hpoly, TauCeti.coordinateDeriv_sum _ fun γ _ ↦
    ((contDiff_const.mul (hasTemperateGrowth_monomialC γ).1).of_le
      (natCast_le_infty _))]
  simp only [Finset.sum_apply]
  have hterm : ∀ γ ∈ multiIndexBall d m,
      TauCeti.coordinateDeriv (multiIndexWords β)
        (fun ξ ↦ ((M γ / (multiIndexFactorial γ : ℂ)) * (-Complex.I) ^ multiIndexOrder γ) *
          monomialC γ ξ) 0 =
      if γ = β then (-Complex.I) ^ multiIndexOrder β * M β else 0 := by
    intro γ _
    set c : ℂ := (M γ / (multiIndexFactorial γ : ℂ)) * (-Complex.I) ^ multiIndexOrder γ
    change TauCeti.coordinateDeriv (multiIndexWords β) (c • monomialC γ) 0 = _
    rw [TauCeti.coordinateDeriv_const_smul, Pi.smul_apply, smul_eq_mul,
      coordinateDeriv_multiIndexWords_monomialC_zero]
    split_ifs with h
    · subst h
      have hfac : (multiIndexFactorial γ : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (multiIndexFactorial_ne_zero γ)
      dsimp only [c]
      field_simp [hfac]
    · simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  simp [mem_multiIndexBall_iff.mpr hβ]

/-! ### 2. Smooth flat perturbation -/

private lemma pow_le_nat_pow_mul_exp {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    x ^ n ≤ (n : ℝ) ^ n * Real.exp x := by
  rcases eq_or_ne n 0 with rfl | hn
  · simpa using Real.one_le_exp hx
  · have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have h1 : x / n ≤ Real.exp (x / n) := by linarith [Real.add_one_le_exp (x / n)]
    have h2 : (x / n) ^ n ≤ Real.exp (x / n) ^ n := pow_le_pow_left₀ (by positivity) h1 n
    rw [div_pow, ← Real.exp_nat_mul, mul_div_cancel₀ _ hn0.ne',
      div_le_iff₀ (pow_pos hn0 n)] at h2
    linarith

private lemma exp_neg_div_le {δ s : ℝ} (hδ : 0 < δ) (hs : 0 < s) (N : ℕ) :
    Real.exp (-δ / s) ≤ ((N : ℝ) ^ N / δ ^ N) * s ^ N := by
  have h := pow_le_nat_pow_mul_exp (div_nonneg hδ.le hs.le) N
  calc
    Real.exp (-δ / s) = (Real.exp (δ / s))⁻¹ := by rw [neg_div, Real.exp_neg]
    _ = ((N : ℝ) ^ N * Real.exp (δ / s))⁻¹ * (N : ℝ) ^ N := by
      rcases eq_or_ne N 0 with rfl | hN
      · simp
      · have hNn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
        field_simp
    _ ≤ ((δ / s) ^ N)⁻¹ * (N : ℝ) ^ N := by gcongr
    _ = ((N : ℝ) ^ N / δ ^ N) * s ^ N := by rw [div_pow, inv_div]; ring

/-- The oscillatory flat perturbation
`f_δ(ξ) = ‖ξ‖^(m + 2) * sin(1 / ‖ξ‖^m) * exp(-δ / ‖ξ‖^2)` for `ξ ≠ 0` and `0` at `ξ = 0`. -/
@[expose] def oscPerturb (d m : ℕ) (δ : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if ξ = 0 then 0 else
    ‖ξ‖ ^ (m + 2) * Real.sin (1 / ‖ξ‖ ^ m) * Real.exp (-δ / ‖ξ‖ ^ 2)

/-- Unfolding identity for `oscPerturb`. -/
lemma oscPerturb_def (d m : ℕ) (δ : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    oscPerturb d m δ ξ =
      if ξ = 0 then 0 else
        ‖ξ‖ ^ (m + 2) * Real.sin (1 / ‖ξ‖ ^ m) * Real.exp (-δ / ‖ξ‖ ^ 2) :=
  rfl

@[simp]
lemma oscPerturb_zero (d m : ℕ) (δ : ℝ) : oscPerturb d m δ 0 = 0 := by
  simp [oscPerturb_def]

/-- Evaluation of `oscPerturb` away from the origin. -/
lemma oscPerturb_of_ne_zero {d m : ℕ} (δ : ℝ) {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ξ ≠ 0) :
    oscPerturb d m δ ξ =
      ‖ξ‖ ^ (m + 2) * Real.sin (1 / ‖ξ‖ ^ m) * Real.exp (-δ / ‖ξ‖ ^ 2) := by
  simp [oscPerturb_def, hξ]

private def radC (m : ℕ) (δ a s : ℝ) : ℂ :=
  if s ≤ 0 then 0 else
    ((s ^ a : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((s ^ (-(m : ℝ) / 2) : ℝ) : ℂ) - ((δ / s : ℝ) : ℂ))

private def radCDeriv (m : ℕ) (δ a s : ℝ) : ℂ :=
  (a : ℂ) * radC m δ (a - 1) s +
    (Complex.I * (-(m : ℝ) / 2 : ℂ)) * radC m δ (a + (-(m : ℝ) / 2) - 1) s +
    (δ : ℂ) * radC m δ (a - 2) s

private lemma norm_radC_of_pos (m : ℕ) (δ a : ℝ) {s : ℝ} (hs : 0 < s) :
    ‖radC m δ a s‖ = s ^ a * Real.exp (-δ / s) := by
  rw [radC, ite_eq_right (not_le.mpr hs), norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg hs.le _)]
  have hexp : Complex.I * ((s ^ (-(m : ℝ) / 2) : ℝ) : ℂ) - ((δ / s : ℝ) : ℂ) =
      ((-δ / s : ℝ) : ℂ) + ((s ^ (-(m : ℝ) / 2) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hexp, Complex.norm_exp]
  simp

private lemma norm_radC_le_poly (m : ℕ) {δ : ℝ} (hδ : 0 < δ) (a : ℝ) :
    ∃ (k : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ s : ℝ, ‖radC m δ a s‖ ≤ C * (1 + |s|) ^ k := by
  set N : ℕ := ⌈-a⌉₊
  set k : ℕ := ⌈a + N⌉₊
  set C : ℝ := (N : ℝ) ^ N / δ ^ N
  refine ⟨k, C, by positivity, fun s ↦ ?_⟩
  rcases le_or_gt s 0 with hs | hs
  · rw [radC, ite_eq_left hs, norm_zero]
    positivity
  · rw [norm_radC_of_pos m δ a hs]
    have hexp := exp_neg_div_le hδ hs N
    have haN : 0 ≤ a + N := by linarith [Nat.le_ceil (-a)]
    have haNk : a + N ≤ k := Nat.le_ceil (a + N)
    have hrpow : s ^ a * s ^ N = s ^ (a + N) := by rw [← Real.rpow_natCast, ← Real.rpow_add hs]
    have hpow_le : s ^ (a + N) ≤ (1 + |s|) ^ k := by
      rw [abs_of_pos hs]
      rcases le_or_gt s 1 with hs1 | hs1
      · exact (Real.rpow_le_one hs.le hs1 haN).trans (one_le_pow₀ (by linarith))
      · calc
          s ^ (a + N) ≤ s ^ (k : ℝ) := Real.rpow_le_rpow_of_exponent_le hs1.le haNk
          _ = s ^ k := Real.rpow_natCast s k
          _ ≤ (1 + s) ^ k := pow_le_pow_left₀ hs.le (by linarith) k
    calc
      s ^ a * Real.exp (-δ / s) ≤ s ^ a * (C * s ^ N) := by gcongr
      _ = C * s ^ (a + N) := by rw [← hrpow]; ring
      _ ≤ C * (1 + |s|) ^ k := by gcongr

private lemma hasDerivAt_radC_of_pos (m : ℕ) (δ a : ℝ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (radC m δ a) (radCDeriv m δ a s) s := by
  set b : ℝ := -(m : ℝ) / 2
  let f : ℝ → ℂ := fun x ↦
    ((x ^ a : ℝ) : ℂ) * Complex.exp (Complex.I * ((x ^ b : ℝ) : ℂ) - ((δ / x : ℝ) : ℂ))
  have hev : radC m δ a =ᶠ[𝓝 s] f :=
    eventually_of_mem (Ioi_mem_nhds hs) fun x hx ↦ by rw [radC, ite_eq_right (not_le.mpr hx)]
  have h1 : HasDerivAt (fun x : ℝ ↦ ((x ^ a : ℝ) : ℂ))
      ((a : ℂ) * ((s ^ (a - 1) : ℝ) : ℂ)) s := by
    simpa [Function.comp_def, mul_comm] using Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s
      (Real.hasDerivAt_rpow_const (Or.inl hs.ne'))
  have h2 : HasDerivAt (fun x : ℝ ↦ ((x ^ b : ℝ) : ℂ))
      ((b : ℂ) * ((s ^ (b - 1) : ℝ) : ℂ)) s := by
    simpa [Function.comp_def, mul_comm] using Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s
      (Real.hasDerivAt_rpow_const (Or.inl hs.ne'))
  have h3 : HasDerivAt (fun x : ℝ ↦ ((δ / x : ℝ) : ℂ))
      (((-δ * s ^ (-2 : ℝ) : ℝ) : ℂ)) s := by
    have hd : HasDerivAt (fun x : ℝ ↦ δ / x) (-δ * s ^ (-2 : ℝ)) s := by
      simpa [div_eq_mul_inv, zpow_neg, sq] using (hasDerivAt_inv hs.ne').const_mul δ
    simpa [Function.comp_def] using Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s hd
  have hexp := ((h2.const_mul Complex.I).sub h3).cexp
  refine ((h1.mul hexp).congr_of_eventuallyEq hev).congr_deriv ?_
  simp only [radCDeriv, radC, ite_eq_right (not_le.mpr hs), b, Pi.sub_apply]
  set E : ℂ := Complex.exp (Complex.I * ((s ^ (-(m : ℝ) / 2) : ℝ) : ℂ) - ((δ / s : ℝ) : ℂ))
  have hr1 : ((s ^ a : ℝ) : ℂ) * ((s ^ (-(m : ℝ) / 2 - 1) : ℝ) : ℂ) =
      ((s ^ (a + -(m : ℝ) / 2 - 1) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add hs, add_sub_assoc]
  have hr2 : ((s ^ a : ℝ) : ℂ) * ((s ^ (-2 : ℝ) : ℝ) : ℂ) = ((s ^ (a - 2) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add hs, ← sub_eq_add_neg]
  have hneg : ((-δ * s ^ (-2 : ℝ) : ℝ) : ℂ) = -(δ : ℂ) * ((s ^ (-2 : ℝ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_neg]
  rw [hneg]
  simp only [Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_natCast, Complex.ofReal_ofNat]
  calc
    (a : ℂ) * ((s ^ (a - 1) : ℝ) : ℂ) * E +
        ((s ^ a : ℝ) : ℂ) * (E *
          (Complex.I * ((-(m : ℂ) / 2) * ((s ^ (-(m : ℝ) / 2 - 1) : ℝ) : ℂ)) -
            -(δ : ℂ) * ((s ^ (-2 : ℝ) : ℝ) : ℂ)))
      = (a : ℂ) * (((s ^ (a - 1) : ℝ) : ℂ) * E) +
          (Complex.I * (-(m : ℂ) / 2)) *
            ((((s ^ a : ℝ) : ℂ) * ((s ^ (-(m : ℝ) / 2 - 1) : ℝ) : ℂ)) * E) +
          (δ : ℂ) * ((((s ^ a : ℝ) : ℂ) * ((s ^ (-2 : ℝ) : ℝ) : ℂ)) * E) := by ring
    _ = _ := by rw [hr1, hr2]

private lemma hasDerivAt_radC (m : ℕ) {δ : ℝ} (hδ : 0 < δ) (a s : ℝ) :
    HasDerivAt (radC m δ a) (radCDeriv m δ a s) s := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have hev : radC m δ a =ᶠ[𝓝 s] fun _ ↦ (0 : ℂ) :=
      eventually_of_mem (Iio_mem_nhds hs) fun x hx ↦ by rw [radC, ite_eq_left hx.le]
    have h0 : radCDeriv m δ a s = 0 := by simp [radCDeriv, radC, hs.le]
    rw [h0]
    exact (hasDerivAt_const s (0 : ℂ)).congr_of_eventuallyEq hev
  · have h0 : radCDeriv m δ a 0 = 0 := by simp [radCDeriv, radC]
    rw [h0, hasDerivAt_iff_tendsto_slope_zero]
    set N : ℕ := ⌈2 - a⌉₊
    set C : ℝ := (N : ℝ) ^ N / δ ^ N
    have hbound : ∀ t ∈ Set.Ioo (-1 : ℝ) 1,
        ‖t⁻¹ • (radC m δ a (0 + t) - radC m δ a 0)‖ ≤ C * |t| := by
      intro t ⟨_, ht2⟩
      simp only [zero_add, radC, le_refl, ite_true, sub_zero]
      split_ifs with ht
      · simp only [smul_zero, norm_zero]; positivity
      · have htpos : 0 < t := lt_of_not_ge ht
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos htpos]
        have hnorm : ‖((t ^ a : ℝ) : ℂ) * Complex.exp
            (Complex.I * ((t ^ (-(m : ℝ) / 2) : ℝ) : ℂ) - ((δ / t : ℝ) : ℂ))‖ =
            t ^ a * Real.exp (-δ / t) := by
          simpa [radC, ht] using norm_radC_of_pos m δ a htpos
        rw [hnorm]
        have hexp := exp_neg_div_le hδ htpos N
        have haN : 1 ≤ a - 1 + N := by linarith [Nat.le_ceil (2 - a)]
        have hpow : t ^ (a - 1 + N) ≤ t :=
          (Real.rpow_le_rpow_of_exponent_ge htpos ht2.le haN).trans_eq (Real.rpow_one t)
        calc
          t⁻¹ * (t ^ a * Real.exp (-δ / t)) = t ^ (a - 1) * Real.exp (-δ / t) := by
            rw [← Real.rpow_neg_one, ← mul_assoc, ← Real.rpow_add htpos, neg_add_eq_sub]
          _ ≤ t ^ (a - 1) * (C * t ^ N) := by gcongr
          _ = C * t ^ (a - 1 + N) := by
            rw [mul_left_comm, ← Real.rpow_natCast, ← Real.rpow_add htpos]
          _ ≤ C * t := by gcongr
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have ht0 : Tendsto (fun t : ℝ ↦ C * |t|) (𝓝[≠] 0) (𝓝 0) := by
      have hcont : Continuous fun t : ℝ ↦ C * |t| := continuous_const.mul continuous_abs
      have h0' := (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℝ) ≤ 𝓝 0)
      simpa using h0'
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht0
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [nhdsWithin_le_nhds
      (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1))] with t ht
    exact hbound t ht
  · exact hasDerivAt_radC_of_pos m δ a hs

private lemma radC_iteratedDeriv_props (m : ℕ) {δ : ℝ} (hδ : 0 < δ) (n : ℕ) :
    ∀ a : ℝ, ContDiff ℝ n (radC m δ a) ∧ iteratedDeriv n (radC m δ a) 0 = 0 ∧
      ∃ (k : ℕ) (C : ℝ), 0 ≤ C ∧
        ∀ s : ℝ, ‖iteratedDeriv n (radC m δ a) s‖ ≤ C * (1 + |s|) ^ k := by
  induction n with
  | zero =>
    intro a
    have hdiff : Differentiable ℝ (radC m δ a) :=
      fun s ↦ (hasDerivAt_radC m hδ a s).differentiableAt
    exact ⟨contDiff_zero.mpr hdiff.continuous, by simp [radC],
      by simpa using norm_radC_le_poly m hδ a⟩
  | succ n ih =>
    intro a
    set a₁ : ℝ := a - 1
    set a₂ : ℝ := a + (-(m : ℝ) / 2) - 1
    set a₃ : ℝ := a - 2
    set c₁ : ℂ := (a : ℂ)
    set c₂ : ℂ := Complex.I * (-(m : ℝ) / 2 : ℂ)
    set c₃ : ℂ := (δ : ℂ)
    obtain ⟨hs₁, hz₁, k₁, C₁, _, hb₁⟩ := ih a₁
    obtain ⟨hs₂, hz₂, k₂, C₂, _, hb₂⟩ := ih a₂
    obtain ⟨hs₃, hz₃, k₃, C₃, _, hb₃⟩ := ih a₃
    have hdiff : Differentiable ℝ (radC m δ a) :=
      fun s ↦ (hasDerivAt_radC m hδ a s).differentiableAt
    have hderiv_eq : deriv (radC m δ a) =
        fun s ↦ (c₁ * radC m δ a₁ s + c₂ * radC m δ a₂ s) + c₃ * radC m δ a₃ s := by
      ext s
      rw [(hasDerivAt_radC m hδ a s).deriv, radCDeriv]
    have hm1 : ContDiff ℝ n (fun s ↦ c₁ * radC m δ a₁ s) := (contDiff_const (c := c₁)).mul hs₁
    have hm2 : ContDiff ℝ n (fun s ↦ c₂ * radC m δ a₂ s) := (contDiff_const (c := c₂)).mul hs₂
    have hm3 : ContDiff ℝ n (fun s ↦ c₃ * radC m δ a₃ s) := (contDiff_const (c := c₃)).mul hs₃
    have hadd12 : ContDiff ℝ n (fun s ↦ c₁ * radC m δ a₁ s + c₂ * radC m δ a₂ s) := hm1.add hm2
    have hcd_deriv : ContDiff ℝ n (deriv (radC m δ a)) := by
      rw [hderiv_eq]
      exact hadd12.add hm3
    have hcd : ContDiff ℝ (n + 1) (radC m δ a) :=
      contDiff_succ_iff_deriv.mpr ⟨hdiff, by simp, hcd_deriv⟩
    have hiter_eq : ∀ s, iteratedDeriv (n + 1) (radC m δ a) s =
        (c₁ * iteratedDeriv n (radC m δ a₁) s + c₂ * iteratedDeriv n (radC m δ a₂) s) +
          c₃ * iteratedDeriv n (radC m δ a₃) s := by
      intro s
      rw [iteratedDeriv_succ', hderiv_eq]
      have h123 := iteratedDeriv_add (hadd12.contDiffAt (x := s)) (hm3.contDiffAt (x := s))
      have h12 := iteratedDeriv_add (hm1.contDiffAt (x := s)) (hm2.contDiffAt (x := s))
      change iteratedDeriv n ((fun s ↦ c₁ * radC m δ a₁ s + c₂ * radC m δ a₂ s) +
        fun s ↦ c₃ * radC m δ a₃ s) s = _
      rw [h123]
      change iteratedDeriv n ((fun s ↦ c₁ * radC m δ a₁ s) + fun s ↦ c₂ * radC m δ a₂ s) s +
        iteratedDeriv n (fun s ↦ c₃ * radC m δ a₃ s) s = _
      rw [h12]
      change iteratedDeriv n (c₁ • radC m δ a₁) s + iteratedDeriv n (c₂ • radC m δ a₂) s +
        iteratedDeriv n (c₃ • radC m δ a₃) s = _
      simp [smul_eq_mul]
    refine ⟨hcd, ?_, ?_⟩
    · simp [hiter_eq 0, hz₁, hz₂, hz₃]
    · set K := max k₁ (max k₂ k₃)
      refine ⟨K, ‖c₁‖ * C₁ + ‖c₂‖ * C₂ + ‖c₃‖ * C₃, by positivity, fun s ↦ ?_⟩
      have h1s : 1 ≤ 1 + |s| := le_add_of_nonneg_right (abs_nonneg s)
      have hp1 : (1 + |s|) ^ k₁ ≤ (1 + |s|) ^ K := pow_le_pow_right₀ h1s (le_max_left _ _)
      have hp2 : (1 + |s|) ^ k₂ ≤ (1 + |s|) ^ K :=
        pow_le_pow_right₀ h1s ((le_max_left _ _).trans (le_max_right _ _))
      have hp3 : (1 + |s|) ^ k₃ ≤ (1 + |s|) ^ K :=
        pow_le_pow_right₀ h1s ((le_max_right _ _).trans (le_max_right _ _))
      rw [hiter_eq s]
      calc
        ‖(c₁ * iteratedDeriv n (radC m δ a₁) s + c₂ * iteratedDeriv n (radC m δ a₂) s) +
            c₃ * iteratedDeriv n (radC m δ a₃) s‖
          ≤ (‖c₁‖ * ‖iteratedDeriv n (radC m δ a₁) s‖ +
              ‖c₂‖ * ‖iteratedDeriv n (radC m δ a₂) s‖) +
            ‖c₃‖ * ‖iteratedDeriv n (radC m δ a₃) s‖ :=
            (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
              (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))) (norm_mul_le _ _))
        _ ≤ (‖c₁‖ * (C₁ * (1 + |s|) ^ k₁) + ‖c₂‖ * (C₂ * (1 + |s|) ^ k₂)) +
            ‖c₃‖ * (C₃ * (1 + |s|) ^ k₃) := by gcongr <;> [exact hb₁ s; exact hb₂ s; exact hb₃ s]
        _ ≤ (‖c₁‖ * (C₁ * (1 + |s|) ^ K) + ‖c₂‖ * (C₂ * (1 + |s|) ^ K)) +
            ‖c₃‖ * (C₃ * (1 + |s|) ^ K) := by gcongr
        _ = (‖c₁‖ * C₁ + ‖c₂‖ * C₂ + ‖c₃‖ * C₃) * (1 + |s|) ^ K := by ring

private lemma hasTemperateGrowth_radC (m : ℕ) {δ : ℝ} (hδ : 0 < δ) (a : ℝ) :
    Function.HasTemperateGrowth (radC m δ a) := by
  refine ⟨contDiff_infty.mpr fun n ↦ (radC_iteratedDeriv_props m hδ n a).1, fun n ↦ ?_⟩
  obtain ⟨_, _, k, C, _, hC⟩ := radC_iteratedDeriv_props m hδ n a
  exact ⟨k, C, fun s ↦ by
    simpa [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] using hC s⟩

private def radProfile (m : ℕ) (δ s : ℝ) : ℝ :=
  (radC m δ ((m + 2 : ℝ) / 2) s).im

private lemma oscPerturb_eq_radProfile (d m : ℕ) (δ : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    oscPerturb d m δ ξ = radProfile m δ (‖ξ‖ ^ 2) := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp [radProfile, radC]
  · have hnorm : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    have hsq : 0 < ‖ξ‖ ^ 2 := sq_pos_of_pos hnorm
    rw [oscPerturb_of_ne_zero δ hξ, radProfile, radC, ite_eq_right (not_le.mpr hsq)]
    have hp1 : ((‖ξ‖ ^ 2 : ℝ) ^ (((m : ℝ) + 2) / 2)) = ‖ξ‖ ^ (m + 2) := by
      rw [← Real.rpow_natCast ‖ξ‖ 2, ← Real.rpow_mul hnorm.le]
      have hmul : ((2 : ℕ) : ℝ) * (((m : ℝ) + 2) / 2) = ((m + 2 : ℕ) : ℝ) := by
        push_cast
        ring
      rw [hmul, Real.rpow_natCast]
    have hp2 : ((‖ξ‖ ^ 2 : ℝ) ^ (-(m : ℝ) / 2)) = 1 / ‖ξ‖ ^ m := by
      rw [← Real.rpow_natCast ‖ξ‖ 2, ← Real.rpow_mul hnorm.le]
      have hmul : ((2 : ℕ) : ℝ) * (-(m : ℝ) / 2) = -(m : ℝ) := by ring
      rw [hmul, Real.rpow_neg hnorm.le, Real.rpow_natCast, one_div]
    have hexp : Complex.I * (((‖ξ‖ ^ 2 : ℝ) ^ (-(m : ℝ) / 2) : ℝ) : ℂ) -
        ((δ / ‖ξ‖ ^ 2 : ℝ) : ℂ) =
        ((-δ / ‖ξ‖ ^ 2 : ℝ) : ℂ) + ((1 / ‖ξ‖ ^ m : ℝ) : ℂ) * Complex.I := by
      rw [hp2]
      push_cast
      ring
    rw [hp1, hexp, Complex.exp_add, Complex.exp_ofReal_mul_I, ← Complex.ofReal_exp]
    simp only [Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring

/-- The smooth flat perturbation `oscPerturb d m δ` has temperate growth when `0 < δ`. -/
theorem hasTemperateGrowth_oscPerturb {d m : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    Function.HasTemperateGrowth (oscPerturb d m δ) := by
  have hrad : Function.HasTemperateGrowth (radProfile m δ) :=
    Complex.hasTemperateGrowth_im.comp (hasTemperateGrowth_radC m hδ ((m + 2 : ℝ) / 2))
  have hcomp : Function.HasTemperateGrowth
      (radProfile m δ ∘ fun ξ : EuclideanSpace ℝ (Fin d) ↦ ‖ξ‖ ^ 2) :=
    hrad.comp (Function.hasTemperateGrowth_norm_sq (EuclideanSpace ℝ (Fin d)))
  have heq : oscPerturb d m δ = radProfile m δ ∘ fun ξ : EuclideanSpace ℝ (Fin d) ↦ ‖ξ‖ ^ 2 :=
    funext (oscPerturb_eq_radProfile d m δ)
  rwa [heq]

/-- The smooth flat perturbation `oscPerturb d m δ` is `C^∞` on `ℝ^d` when `0 < δ`. -/
theorem contDiff_oscPerturb {d m : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    ContDiff ℝ ∞ (oscPerturb d m δ) :=
  (hasTemperateGrowth_oscPerturb hδ).1

/-- Every iterated Fréchet derivative of `oscPerturb d m δ` vanishes at the origin. -/
theorem iteratedFDeriv_oscPerturb_zero {d m : ℕ} {δ : ℝ} (hδ : 0 < δ) (k : ℕ) :
    iteratedFDeriv ℝ k (oscPerturb d m δ) 0 = 0 := by
  have hrad : ContDiff ℝ ∞ (radProfile m δ) :=
    Complex.imCLM.contDiff.comp (hasTemperateGrowth_radC m hδ ((m + 2 : ℝ) / 2)).1
  have hq : ContDiff ℝ ∞ (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ‖ξ‖ ^ 2) :=
    (Function.hasTemperateGrowth_norm_sq (EuclideanSpace ℝ (Fin d))).1
  set B : ℝ := ∑ j ∈ Finset.Icc 1 k,
    ‖iteratedFDeriv ℝ j (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ‖ξ‖ ^ 2) 0‖
  have hB : ∀ j, 1 ≤ j → j ≤ k →
      ‖iteratedFDeriv ℝ j (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ‖ξ‖ ^ 2) 0‖ ≤ B :=
    fun j hj1 hjk ↦ Finset.single_le_sum (f := fun i ↦
      ‖iteratedFDeriv ℝ i (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ‖ξ‖ ^ 2) 0‖)
      (fun _ _ ↦ norm_nonneg _) (Finset.mem_Icc.mpr ⟨hj1, hjk⟩)
  have hcomp : oscPerturb d m δ =
      radProfile m δ ∘ (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ‖ξ‖ ^ 2) :=
    funext (oscPerturb_eq_radProfile d m δ)
  have hle := ContDiffAt.norm_iteratedFDeriv_comp_le_sum
    (hrad.contDiffAt.of_le (natCast_le_infty k))
    (hq.contDiffAt.of_le (natCast_le_infty k)) hB
  have hrad0 : ∀ n : ℕ, iteratedFDeriv ℝ n (radProfile m δ) 0 = 0 := by
    intro n
    have hcd : ContDiff ℝ n (radC m δ ((m + 2 : ℝ) / 2)) :=
      (hasTemperateGrowth_radC m hδ ((m + 2 : ℝ) / 2)).1.of_le (natCast_le_infty n)
    have hclm : iteratedFDeriv ℝ n (Complex.imCLM ∘ radC m δ ((m + 2 : ℝ) / 2)) 0 =
        Complex.imCLM.compContinuousMultilinearMap
          (iteratedFDeriv ℝ n (radC m δ ((m + 2 : ℝ) / 2)) 0) :=
      Complex.imCLM.iteratedFDeriv_comp_left hcd.contDiffAt le_rfl
    have hradC0 : iteratedFDeriv ℝ n (radC m δ ((m + 2 : ℝ) / 2)) 0 = 0 := by
      rw [← norm_eq_zero, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
        (radC_iteratedDeriv_props m hδ n _).2.1, norm_zero]
    change iteratedFDeriv ℝ n (Complex.imCLM ∘ radC m δ ((m + 2 : ℝ) / 2)) 0 = 0
    rw [hclm, hradC0]
    ext
    simp
  rw [hcomp]
  refine norm_le_zero_iff.mp (hle.trans_eq ?_)
  simp [hrad0]

/-- Every iterated coordinate derivative of `oscPerturb d m δ` vanishes at the origin. -/
theorem coordinateDeriv_oscPerturb_zero {d m : ℕ} {δ : ℝ} (hδ : 0 < δ) (α : List (Fin d)) :
    TauCeti.coordinateDeriv α (oscPerturb d m δ) 0 = 0 := by
  rw [TauCeti.coordinateDeriv_eq_iteratedFDeriv α
      ((contDiff_oscPerturb hδ).of_le (natCast_le_infty α.length)),
    iteratedFDeriv_oscPerturb_zero hδ α.length]
  simp

/-! ### 3. Schwartz family and inverse-Fourier measures -/

/-- The family of Schwartz functions
`φ_δ(ξ) = (P(ξ) + f_δ(ξ)) * exp(-‖ξ‖^(2m))` for `ξ ≠ 0` and `φ_δ(0) = P(0)`. -/
@[expose] def phi (d m : ℕ) (M : MultiIndex d → ℂ) (δ : ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) : ℂ :=
  if ξ = 0 then momentPoly d m M 0 else
    (momentPoly d m M ξ +
      (‖ξ‖ ^ (m + 2) * Real.sin (1 / ‖ξ‖ ^ m) * Real.exp (-δ / ‖ξ‖ ^ 2) : ℂ)) *
      (Real.exp (-‖ξ‖ ^ (2 * m)) : ℂ)

/-- Unfolding identity for `phi`. -/
lemma phi_def (d m : ℕ) (M : MultiIndex d → ℂ) (δ : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    phi d m M δ ξ =
      if ξ = 0 then momentPoly d m M 0 else
        (momentPoly d m M ξ +
          (‖ξ‖ ^ (m + 2) * Real.sin (1 / ‖ξ‖ ^ m) * Real.exp (-δ / ‖ξ‖ ^ 2) : ℂ)) *
          (Real.exp (-‖ξ‖ ^ (2 * m)) : ℂ) :=
  rfl

@[simp]
lemma phi_zero (d m : ℕ) (M : MultiIndex d → ℂ) (δ : ℝ) : phi d m M δ 0 = M 0 := by
  simp [phi_def]

/-- Evaluation of `phi` away from the origin. -/
lemma phi_of_ne_zero {d m : ℕ} (M : MultiIndex d → ℂ) (δ : ℝ)
    {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ξ ≠ 0) :
    phi d m M δ ξ =
      (momentPoly d m M ξ +
        (‖ξ‖ ^ (m + 2) * Real.sin (1 / ‖ξ‖ ^ m) * Real.exp (-δ / ‖ξ‖ ^ 2) : ℂ)) *
        (Real.exp (-‖ξ‖ ^ (2 * m)) : ℂ) := by
  simp [phi_def, hξ]

/-- Product form `φ_δ(ξ) = (P(ξ) + f_δ(ξ)) * exp(-‖ξ‖^(2m))` valid everywhere for `1 ≤ m`. -/
lemma phi_eq_mul_exp {d m : ℕ} (hm : 1 ≤ m) (M : MultiIndex d → ℂ) (δ : ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    phi d m M δ ξ =
      (momentPoly d m M ξ + (oscPerturb d m δ ξ : ℂ)) * (Real.exp (-‖ξ‖ ^ (2 * m)) : ℂ) := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · have hm2 : 2 * m ≠ 0 := by omega
    simp [hm2]
  · rw [phi_of_ne_zero M δ hξ, oscPerturb_of_ne_zero δ hξ]
    push_cast
    rfl

private lemma exp_neg_norm_pow_decay {d : ℕ} (m : ℕ) (hm : 1 ≤ m) (K : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ : EuclideanSpace ℝ (Fin d),
      (1 + ‖ξ‖) ^ K * Real.exp (-(‖ξ‖ ^ 2) ^ m) ≤ C := by
  refine ⟨2 ^ K * ((K : ℝ) ^ K + 1), by positivity, fun ξ ↦ ?_⟩
  rcases le_or_gt ‖ξ‖ 1 with hξ | hξ
  · have h1 : (1 + ‖ξ‖) ^ K ≤ 2 ^ K := pow_le_pow_left₀ (by positivity) (by linarith) K
    have h2 : Real.exp (-(‖ξ‖ ^ 2) ^ m) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    calc
      (1 + ‖ξ‖) ^ K * Real.exp (-(‖ξ‖ ^ 2) ^ m) ≤ 2 ^ K * 1 :=
        mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
      _ ≤ 2 ^ K * ((K : ℝ) ^ K + 1) := by gcongr; exact le_add_of_nonneg_left (by positivity)
  · have hpow_m : ‖ξ‖ ^ 2 ≤ (‖ξ‖ ^ 2) ^ m := le_self_pow₀ (one_le_pow₀ hξ.le) (by omega)
    have hexp : Real.exp (-(‖ξ‖ ^ 2) ^ m) ≤ Real.exp (-(‖ξ‖ ^ 2)) :=
      Real.exp_le_exp.mpr (neg_le_neg hpow_m)
    have h1ξ : 1 + ‖ξ‖ ≤ 2 * ‖ξ‖ ^ 2 := by
      have : ‖ξ‖ ≤ ‖ξ‖ ^ 2 := le_self_pow₀ hξ.le (by omega)
      linarith
    have hpowK : (1 + ‖ξ‖) ^ K ≤ 2 ^ K * (‖ξ‖ ^ 2) ^ K := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) h1ξ K
    have hK : (‖ξ‖ ^ 2) ^ K * Real.exp (-(‖ξ‖ ^ 2)) ≤ (K : ℝ) ^ K := by
      have h := pow_le_nat_pow_mul_exp (sq_nonneg ‖ξ‖) K
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      linarith
    calc
      (1 + ‖ξ‖) ^ K * Real.exp (-(‖ξ‖ ^ 2) ^ m)
        ≤ (2 ^ K * (‖ξ‖ ^ 2) ^ K) * Real.exp (-(‖ξ‖ ^ 2)) :=
          mul_le_mul hpowK hexp (Real.exp_pos _).le (by positivity)
      _ = 2 ^ K * ((‖ξ‖ ^ 2) ^ K * Real.exp (-(‖ξ‖ ^ 2))) := by ring
      _ ≤ 2 ^ K * (K : ℝ) ^ K := by gcongr
      _ ≤ 2 ^ K * ((K : ℝ) ^ K + 1) := by gcongr; linarith

private lemma hasTemperateGrowth_fderiv {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {F : E → V} (hF : F.HasTemperateGrowth) :
    (fderiv ℝ F).HasTemperateGrowth := by
  refine ⟨hF.1.fderiv_right (by simp), fun n ↦ ?_⟩
  obtain ⟨k, C, hC⟩ := hF.2 (n + 1)
  exact ⟨k, C, fun x ↦ by simpa only [norm_iteratedFDeriv_fderiv] using hC x⟩

private lemma norm_iteratedFDeriv_exp_neg_pow_smul {d m : ℕ} (n : ℕ) :
    ∀ {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
      (F : EuclideanSpace ℝ (Fin d) → V), F.HasTemperateGrowth →
      ∃ (k : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ ξ : EuclideanSpace ℝ (Fin d),
        ‖iteratedFDeriv ℝ n (fun ξ ↦ Real.exp (-(‖ξ‖ ^ 2) ^ m) • F ξ) ξ‖ ≤
          C * (1 + ‖ξ‖) ^ k * Real.exp (-(‖ξ‖ ^ 2) ^ m) := by
  set E := EuclideanSpace ℝ (Fin d)
  set u : E → ℝ := fun ξ ↦ -(‖ξ‖ ^ 2) ^ m
  have hu : u.HasTemperateGrowth := ((Function.hasTemperateGrowth_norm_sq E).pow m).neg
  have hu' : (fderiv ℝ u).HasTemperateGrowth := hasTemperateGrowth_fderiv hu
  induction n with
  | zero =>
    intro V _ _ F hF
    obtain ⟨k, C, hC⟩ := hF.2 0
    refine ⟨k, max C 0, le_max_right _ _, fun ξ ↦ ?_⟩
    rw [norm_iteratedFDeriv_zero, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hF0 : ‖F ξ‖ ≤ C * (1 + ‖ξ‖) ^ k := by simpa using hC ξ
    have hF1 : ‖F ξ‖ ≤ max C 0 * (1 + ‖ξ‖) ^ k :=
      hF0.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    calc
      Real.exp (u ξ) * ‖F ξ‖ ≤ Real.exp (u ξ) * (max C 0 * (1 + ‖ξ‖) ^ k) :=
        mul_le_mul_of_nonneg_left hF1 (Real.exp_pos _).le
      _ = max C 0 * (1 + ‖ξ‖) ^ k * Real.exp (u ξ) := by ring
  | succ n ih =>
    intro V _ _ F hF
    let F₁ : E → (E →L[ℝ] V) := fun ξ ↦ (fderiv ℝ u ξ).smulRight (F ξ) + fderiv ℝ F ξ
    have hF₁ : F₁.HasTemperateGrowth :=
      ((ContinuousLinearMap.smulRightL ℝ E V).bilinear_hasTemperateGrowth hu' hF).add
        (hasTemperateGrowth_fderiv hF)
    have hfderiv : fderiv ℝ (fun ξ ↦ Real.exp (u ξ) • F ξ) =
        fun ξ ↦ Real.exp (u ξ) • F₁ ξ := by
      ext ξ v
      have hdu : HasFDerivAt u (fderiv ℝ u ξ) ξ :=
        (hu.1.differentiable (by simp)).differentiableAt.hasFDerivAt
      have hdF : HasFDerivAt F (fderiv ℝ F ξ) ξ :=
        (hF.1.differentiable (by simp)).differentiableAt.hasFDerivAt
      have hsmul : HasFDerivAt (fun x ↦ Real.exp (u x) • F x)
          (Real.exp (u ξ) • fderiv ℝ F ξ +
            ContinuousLinearMap.smulRight (Real.exp (u ξ) • fderiv ℝ u ξ) (F ξ)) ξ :=
        hdu.exp.smul hdF
      rw [hsmul.fderiv]
      simp [F₁, smul_add, smul_smul, add_comm]
    obtain ⟨k, C, hC, hb⟩ := ih F₁ hF₁
    refine ⟨k, C, hC, fun ξ ↦ ?_⟩
    rw [← norm_iteratedFDeriv_fderiv, hfderiv]
    exact hb ξ

/-- `phi d m M δ` as an element of the Schwartz space `𝓢(EuclideanSpace ℝ (Fin d), ℂ)`
for `1 ≤ m` and `0 < δ`. -/
@[expose] def phiSchwartz (d m : ℕ) (hm : 1 ≤ m) (M : MultiIndex d → ℂ) (δ : ℝ)
    (hδ : 0 < δ) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) where
  toFun := phi d m M δ
  smooth' := by
    have hpoly := contDiff_momentPoly (d := d) (m := m) M
    have hosc := Complex.ofRealCLM.contDiff.comp (contDiff_oscPerturb (d := d) (m := m) hδ)
    have hexp : ContDiff ℝ ∞ fun ξ : EuclideanSpace ℝ (Fin d) ↦
        (Real.exp (-‖ξ‖ ^ (2 * m)) : ℂ) := by
      have hu : ContDiff ℝ ∞ fun ξ : EuclideanSpace ℝ (Fin d) ↦ -(‖ξ‖ ^ 2) ^ m :=
        ((Function.hasTemperateGrowth_norm_sq (EuclideanSpace ℝ (Fin d))).1.pow m).neg
      have heq : (fun ξ : EuclideanSpace ℝ (Fin d) ↦ (Real.exp (-‖ξ‖ ^ (2 * m)) : ℂ)) =
          fun ξ ↦ Complex.ofRealCLM (Real.exp (-(‖ξ‖ ^ 2) ^ m)) := by
        ext ξ
        rw [← pow_mul]
        rfl
      rw [heq]
      exact Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp hu)
    have hphi_eq : phi d m M δ = fun ξ : EuclideanSpace ℝ (Fin d) ↦
        (momentPoly d m M ξ + (oscPerturb d m δ ξ : ℂ)) * (Real.exp (-‖ξ‖ ^ (2 * m)) : ℂ) :=
      funext (phi_eq_mul_exp hm M δ)
    rw [hphi_eq]
    exact (hpoly.add hosc).mul hexp
  decay' k n := by
    let F : EuclideanSpace ℝ (Fin d) → ℂ := fun ξ ↦
      momentPoly d m M ξ + (oscPerturb d m δ ξ : ℂ)
    have hF : F.HasTemperateGrowth :=
      (hasTemperateGrowth_momentPoly M).add
        (Complex.hasTemperateGrowth_ofReal.comp (hasTemperateGrowth_oscPerturb hδ))
    obtain ⟨k₁, C₁, _, hb₁⟩ := norm_iteratedFDeriv_exp_neg_pow_smul (m := m) n F hF
    obtain ⟨C₂, _, hb₂⟩ := exp_neg_norm_pow_decay (d := d) m hm (k + k₁)
    have hphi_eq : phi d m M δ = fun ξ ↦ Real.exp (-(‖ξ‖ ^ 2) ^ m) • F ξ := by
      ext ξ
      rw [phi_eq_mul_exp hm M δ ξ, Complex.real_smul, ← pow_mul, mul_comm]
    refine ⟨C₁ * C₂, fun ξ ↦ ?_⟩
    rw [hphi_eq]
    have hxk : ‖ξ‖ ^ k ≤ (1 + ‖ξ‖) ^ k :=
      pow_le_pow_left₀ (norm_nonneg ξ) (by linarith [norm_nonneg ξ]) k
    calc
      ‖ξ‖ ^ k * ‖iteratedFDeriv ℝ n (fun ξ ↦ Real.exp (-(‖ξ‖ ^ 2) ^ m) • F ξ) ξ‖
        ≤ (1 + ‖ξ‖) ^ k * (C₁ * (1 + ‖ξ‖) ^ k₁ * Real.exp (-(‖ξ‖ ^ 2) ^ m)) :=
          mul_le_mul hxk (hb₁ ξ) (norm_nonneg _) (by positivity)
      _ = C₁ * ((1 + ‖ξ‖) ^ (k + k₁) * Real.exp (-(‖ξ‖ ^ 2) ^ m)) := by rw [pow_add]; ring
      _ ≤ C₁ * C₂ := by gcongr; exact hb₂ ξ

@[simp]
lemma phiSchwartz_apply (d m : ℕ) (hm : 1 ≤ m) (M : MultiIndex d → ℂ) (δ : ℝ) (hδ : 0 < δ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    phiSchwartz d m hm M δ hδ ξ = phi d m M δ ξ :=
  rfl

/-- The inverse Fourier density
`phiInv d m M δ x = (2π)^(-d) * ∫ ξ, phi d m M δ ξ * exp(i ⟪ξ, x⟫)`. -/
@[expose] def phiInv (d m : ℕ) (M : MultiIndex d → ℂ) (δ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ((2 * Real.pi)⁻¹ ^ d : ℂ) *
    ∫ ξ : EuclideanSpace ℝ (Fin d),
      phi d m M δ ξ * Complex.exp ((⟪ξ, x⟫_ℝ : ℂ) * Complex.I)

/-- Unfolding identity for `phiInv`. -/
lemma phiInv_def (d m : ℕ) (M : MultiIndex d → ℂ) (δ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    phiInv d m M δ x =
      ((2 * Real.pi)⁻¹ ^ d : ℂ) *
        ∫ ξ : EuclideanSpace ℝ (Fin d),
          phi d m M δ ξ * Complex.exp ((⟪ξ, x⟫_ℝ : ℂ) * Complex.I) :=
  rfl

private def smulCLE (d : ℕ) (c : ℝ) (hc : c ≠ 0) :
    EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun := fun x ↦ c • x
  invFun := fun x ↦ c⁻¹ • x
  left_inv := fun x ↦ by dsimp only; rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
  right_inv := fun x ↦ by dsimp only; rw [smul_smul, mul_inv_cancel₀ hc, one_smul]
  map_add' := fun x y ↦ smul_add c x y
  map_smul' := fun r x ↦ smul_comm c r x
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

@[simp]
private lemma smulCLE_apply (d : ℕ) (c : ℝ) (hc : c ≠ 0) (x : EuclideanSpace ℝ (Fin d)) :
    smulCLE d c hc x = c • x :=
  rfl

private def phiInvSchwartz (d m : ℕ) (hm : 1 ≤ m) (M : MultiIndex d → ℂ) (δ : ℝ)
    (hδ : 0 < δ) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  let hpi : (2 * Real.pi)⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  ((2 * Real.pi)⁻¹ ^ d : ℂ) •
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (smulCLE d (2 * Real.pi)⁻¹ hpi)
      (𝓕⁻ (phiSchwartz d m hm M δ hδ))

private lemma phiInvSchwartz_apply (d m : ℕ) (hm : 1 ≤ m) (M : MultiIndex d → ℂ) (δ : ℝ)
    (hδ : 0 < δ) (x : EuclideanSpace ℝ (Fin d)) :
    phiInvSchwartz d m hm M δ hδ x = phiInv d m M δ x := by
  have hpi : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  rw [phiInv_def]
  simp only [phiInvSchwartz, smul_apply, smul_eq_mul,
    SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    SchwartzMap.fourierInv_coe, Real.fourierInv_eq', smulCLE_apply]
  congr 1
  refine MeasureTheory.integral_congr_ae (MeasureTheory.ae_of_all _ fun ξ ↦ ?_)
  dsimp only
  rw [real_inner_smul_right, mul_inv_cancel_left₀ hpi, mul_comm, phiSchwartz_apply]

/-- `phiInv d m M δ` is integrable with respect to Lebesgue measure on `ℝ^d` when `1 ≤ m` and
`0 < δ`. -/
lemma integrable_phiInv {d m : ℕ} (hm : 1 ≤ m) (M : MultiIndex d → ℂ)
    {δ : ℝ} (hδ : 0 < δ) :
    MeasureTheory.Integrable (phiInv d m M δ) := by
  have heq : (phiInvSchwartz d m hm M δ hδ : EuclideanSpace ℝ (Fin d) → ℂ) = phiInv d m M δ :=
    funext (phiInvSchwartz_apply d m hm M δ hδ)
  rw [← heq]
  exact (phiInvSchwartz d m hm M δ hδ).integrable

/-- The complex finite Borel measure `μ_{1/δ}` with density `phiInv d m M δ` against Lebesgue
measure on `ℝ^d`. -/
@[expose] def phiMeasure (d m : ℕ) (M : MultiIndex d → ℂ) (δ : ℝ) :
    MeasureTheory.ComplexMeasure (EuclideanSpace ℝ (Fin d)) :=
  MeasureTheory.volume.withDensityᵥ (phiInv d m M δ)

/-- Unfolding identity for `phiMeasure`. -/
lemma phiMeasure_def (d m : ℕ) (M : MultiIndex d → ℂ) (δ : ℝ) :
    phiMeasure d m M δ = MeasureTheory.volume.withDensityᵥ (phiInv d m M δ) :=
  rfl

/-- `phiMeasure d m M δ` has finite absolute moments of every order `k : ℕ` when `1 ≤ m` and
`0 < δ`. -/
theorem hasFiniteMoment_phiMeasure {d m : ℕ} (hm : 1 ≤ m) (M : MultiIndex d → ℂ)
    {δ : ℝ} (hδ : 0 < δ) (k : ℕ) :
    HasFiniteMoment (phiMeasure d m M δ) k := by
  rw [hasFiniteMoment_def, phiMeasure_def]
  have hint := integrable_phiInv hm M hδ
  rw [MeasureTheory.VectorMeasure.Integrable, MeasureTheory.Measure.variation_withDensityᵥ hint,
    MeasureTheory.integrable_withDensity_iff_integrable_smul₀'
      hint.aestronglyMeasurable.eNorm (MeasureTheory.ae_of_all _ fun _ ↦ eNorm_lt_top)]
  simp only [toReal_eNorm, smul_eq_mul]
  have hpow := (phiInvSchwartz d m hm M δ hδ).integrable_pow_mul MeasureTheory.volume k
  refine hpow.congr (MeasureTheory.ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [phiInvSchwartz_apply, mul_comm]

/-- The Fourier transform of `phiMeasure d m M δ` equals `phi d m M δ` everywhere when `1 ≤ m` and
`0 < δ`. -/
theorem fourierTransform_phiMeasure {d m : ℕ} (hm : 1 ≤ m) (M : MultiIndex d → ℂ)
    {δ : ℝ} (hδ : 0 < δ) (ξ : EuclideanSpace ℝ (Fin d)) :
    fourierTransform (phiMeasure d m M δ) ξ = phi d m M δ ξ := by
  have hpi : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hpi_c : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast hpi
  rw [phiMeasure_def, fourierTransform_withDensityᵥ MeasureTheory.volume
    (integrable_phiInv hm M hδ) ξ]
  have hrew :
      ∫ x : EuclideanSpace ℝ (Fin d),
        Complex.exp (-((⟪x, ξ⟫_ℝ : ℂ) * Complex.I)) * phiInv d m M δ x =
      ((2 * Real.pi)⁻¹ ^ d : ℂ) *
        ∫ x : EuclideanSpace ℝ (Fin d),
          Complex.exp (-(↑(2 * Real.pi * ⟪(2 * Real.pi)⁻¹ • x, ξ⟫_ℝ) * Complex.I)) *
            𝓕⁻ (phi d m M δ) ((2 * Real.pi)⁻¹ • x) := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (MeasureTheory.ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [phiInv_def, Real.fourierInv_eq', real_inner_smul_left, mul_inv_cancel_left₀ hpi]
    have hexp :
        ∫ η : EuclideanSpace ℝ (Fin d),
          Complex.exp (↑(2 * Real.pi * ⟪η, (2 * Real.pi)⁻¹ • x⟫_ℝ) * Complex.I) •
            phi d m M δ η =
        ∫ η : EuclideanSpace ℝ (Fin d),
          phi d m M δ η * Complex.exp ((⟪η, x⟫_ℝ : ℂ) * Complex.I) := by
      refine MeasureTheory.integral_congr_ae (MeasureTheory.ae_of_all _ fun η ↦ ?_)
      dsimp only
      rw [real_inner_smul_right, mul_inv_cancel_left₀ hpi, smul_eq_mul, mul_comm]
    rw [hexp]
    ring
  rw [hrew]
  let H : EuclideanSpace ℝ (Fin d) → ℂ := fun y ↦
    Complex.exp (-(↑(2 * Real.pi * ⟪y, ξ⟫_ℝ) * Complex.I)) * 𝓕⁻ (phi d m M δ) y
  have hscale :
      (∫ x : EuclideanSpace ℝ (Fin d), H ((2 * Real.pi)⁻¹ • x)) =
        (2 * Real.pi) ^ d • ∫ y : EuclideanSpace ℝ (Fin d), H y := by
    simpa [finrank_euclideanSpace_fin] using
      MeasureTheory.Measure.integral_comp_inv_smul_of_nonneg MeasureTheory.volume H
        (by positivity : 0 ≤ 2 * Real.pi)
  change ((2 * Real.pi)⁻¹ ^ d : ℂ) *
      (∫ x : EuclideanSpace ℝ (Fin d), H ((2 * Real.pi)⁻¹ • x)) = phi d m M δ ξ
  rw [hscale, Complex.real_smul]
  have hcancel : ((2 * Real.pi)⁻¹ ^ d : ℂ) * (((2 * Real.pi) ^ d : ℝ) : ℂ) = 1 := by
    push_cast
    rw [← mul_pow, inv_mul_cancel₀ hpi_c, one_pow]
  rw [← mul_assoc, hcancel, one_mul]
  have hfourier : ∫ y : EuclideanSpace ℝ (Fin d), H y = 𝓕 (𝓕⁻ (phi d m M δ)) ξ := by
    rw [Real.fourier_eq']
    refine MeasureTheory.integral_congr_ae (MeasureTheory.ae_of_all _ fun y ↦ ?_)
    dsimp only [H]
    rw [smul_eq_mul]
    congr 3
    push_cast
    ring
  rw [hfourier]
  have hcoe : (phiSchwartz d m hm M δ hδ : EuclideanSpace ℝ (Fin d) → ℂ) = phi d m M δ := rfl
  rw [← hcoe, ← SchwartzMap.fourierInv_coe, ← SchwartzMap.fourier_coe,
    FourierTransform.fourier_fourierInv_eq, phiSchwartz_apply]

private lemma coordinateDeriv_normSq_lt_two {d : ℕ} (t : List (Fin d)) (ht : t.length < 2) :
    TauCeti.coordinateDeriv t (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ‖ξ‖ ^ 2) 0 = 0 := by
  rcases t with _ | ⟨j, _ | ⟨k, rest⟩⟩
  · simp
  · rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil, fderiv_norm_sq]
    simp
  · simp at ht

private lemma coordinateDeriv_normSq_pow_zero {d : ℕ} (k : ℕ) (w : List (Fin d))
    (hw : w.length < 2 * k) :
    TauCeti.coordinateDeriv w (fun ξ : EuclideanSpace ℝ (Fin d) ↦ (‖ξ‖ ^ 2) ^ k) 0 = 0 := by
  induction k generalizing w with
  | zero => omega
  | succ k ih =>
    have hfn : (fun ξ : EuclideanSpace ℝ (Fin d) ↦ (‖ξ‖ ^ 2) ^ (k + 1)) =
        fun ξ ↦ ContinuousLinearMap.mul ℝ ℝ (‖ξ‖ ^ 2) ((‖ξ‖ ^ 2) ^ k) := by
      ext ξ
      simp [pow_succ']
    have h1 : ContDiff ℝ w.length (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ‖ξ‖ ^ 2) :=
      (Function.hasTemperateGrowth_norm_sq (EuclideanSpace ℝ (Fin d))).1.of_le
        (natCast_le_infty w.length)
    have h2 : ContDiff ℝ w.length (fun ξ : EuclideanSpace ℝ (Fin d) ↦ (‖ξ‖ ^ 2) ^ k) :=
      ((Function.hasTemperateGrowth_norm_sq (EuclideanSpace ℝ (Fin d))).1.pow k).of_le
        (natCast_le_infty w.length)
    rw [hfn, (ContinuousLinearMap.mul ℝ ℝ).coordinateDeriv_of_bilinear h1 h2 0]
    refine List.sum_eq_zero fun x hx ↦ ?_
    rw [List.mem_map] at hx
    rcases hx with ⟨p, hp, rfl⟩
    have hlen : p.1.length + p.2.length = w.length := by
      simpa [List.length_append] using (List.revzip_sublists' w p.1 p.2 hp).length_eq
    rcases lt_or_ge p.1.length 2 with hp1 | hp1
    · simp only [ContinuousLinearMap.mul_apply', coordinateDeriv_normSq_lt_two p.1 hp1, zero_mul]
    · have hp2 : p.2.length < 2 * k := by omega
      simp only [ContinuousLinearMap.mul_apply', ih p.2 hp2, mul_zero]

private lemma coordinateDeriv_gaussCutoff_zero {d m : ℕ} (t : List (Fin d))
    (ht1 : 1 ≤ t.length) (ht2 : t.length < 2 * m) :
    TauCeti.coordinateDeriv t
      (fun ξ : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-‖ξ‖ ^ (2 * m))) 0 = 0 := by
  induction t using List.reverseRecOn with
  | nil => simp at ht1
  | append_singleton ts l _ =>
    set q : EuclideanSpace ℝ (Fin d) → ℝ := fun ξ ↦ -(‖ξ‖ ^ 2) ^ m
    set E_m : EuclideanSpace ℝ (Fin d) → ℝ := fun ξ ↦ Real.exp (q ξ)
    have hE_eq : (fun ξ : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-‖ξ‖ ^ (2 * m))) = E_m := by
      ext ξ
      simp [E_m, q, ← pow_mul]
    have hq_cd : ContDiff ℝ ∞ q :=
      ((Function.hasTemperateGrowth_norm_sq (EuclideanSpace ℝ (Fin d))).1.pow m).neg
    have hE_cd : ContDiff ℝ ∞ E_m := Real.contDiff_exp.comp hq_cd
    have hsingle : TauCeti.coordinateDeriv [l] E_m =
        fun ξ ↦ ContinuousLinearMap.mul ℝ ℝ (TauCeti.coordinateDeriv [l] q ξ) (E_m ξ) := by
      ext ξ
      have hdq : HasFDerivAt q (fderiv ℝ q ξ) ξ :=
        (hq_cd.differentiable (by simp)).differentiableAt.hasFDerivAt
      rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil, hdq.exp.fderiv]
      simp [TauCeti.coordinateDeriv_cons, E_m, mul_comm]
    rw [hE_eq, TauCeti.coordinateDeriv_append ts [l] E_m, hsingle]
    have h1 : ContDiff ℝ ts.length (TauCeti.coordinateDeriv [l] q) :=
      (hq_cd.coordinateDeriv [l]).of_le (natCast_le_infty ts.length)
    have h2 : ContDiff ℝ ts.length E_m := hE_cd.of_le (natCast_le_infty ts.length)
    rw [(ContinuousLinearMap.mul ℝ ℝ).coordinateDeriv_of_bilinear h1 h2 0]
    refine List.sum_eq_zero fun x hx ↦ ?_
    rw [List.mem_map] at hx
    rcases hx with ⟨p, hp, rfl⟩
    have hlen : p.1.length + p.2.length = ts.length := by
      simpa [List.length_append] using (List.revzip_sublists' ts p.1 p.2 hp).length_eq
    simp only [List.length_append, List.length_singleton] at ht2
    have hp1 : (p.1 ++ [l]).length < 2 * m := by
      simp only [List.length_append, List.length_singleton]
      omega
    have hq0 : TauCeti.coordinateDeriv p.1 (TauCeti.coordinateDeriv [l] q) 0 = 0 := by
      rw [← TauCeti.coordinateDeriv_append p.1 [l] q]
      change TauCeti.coordinateDeriv (p.1 ++ [l]) (-fun ξ ↦ (‖ξ‖ ^ 2) ^ m) 0 = 0
      rw [TauCeti.coordinateDeriv_neg, Pi.neg_apply,
        coordinateDeriv_normSq_pow_zero m (p.1 ++ [l]) hp1, neg_zero]
    simp only [ContinuousLinearMap.mul_apply', hq0, zero_mul]

private lemma coordinateDeriv_singleton_mul {d : ℕ}
    (F G : EuclideanSpace ℝ (Fin d) → ℂ) (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) (j : Fin d) :
    TauCeti.coordinateDeriv [j] (fun ξ ↦ F ξ * G ξ) =
      (fun ξ ↦ TauCeti.coordinateDeriv [j] F ξ * G ξ) +
        (fun ξ ↦ F ξ * TauCeti.coordinateDeriv [j] G ξ) := by
  ext ξ
  have hdF := (hF.differentiable (by simp)).differentiableAt.hasFDerivAt (x := ξ)
  have hdG := (hG.differentiable (by simp)).differentiableAt.hasFDerivAt (x := ξ)
  have hmul : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) ↦ F x * G x)
      (F ξ • fderiv ℝ G ξ + G ξ • fderiv ℝ F ξ) ξ := hdF.mul hdG
  rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil, hmul.fderiv]
  simp [TauCeti.coordinateDeriv_cons, mul_comm, add_comm]

private lemma coordinateDeriv_mul_eq_zero_of_right_zero {d : ℕ}
    (F H : EuclideanSpace ℝ (Fin d) → ℂ) (hF : ContDiff ℝ ∞ F) (hH : ContDiff ℝ ∞ H)
    (α : List (Fin d)) (hH0 : ∀ t : List (Fin d), t.length ≤ α.length →
      TauCeti.coordinateDeriv t H 0 = 0) :
    TauCeti.coordinateDeriv α (fun ξ ↦ F ξ * H ξ) 0 = 0 := by
  induction α using List.reverseRecOn generalizing F H with
  | nil =>
    rw [TauCeti.coordinateDeriv_nil]
    have h0 : H 0 = 0 := by simpa using hH0 [] (by simp)
    rw [h0, mul_zero]
  | append_singleton js j ih =>
    have hc1 : ContDiff ℝ js.length (fun ξ ↦ TauCeti.coordinateDeriv [j] F ξ * H ξ) :=
      ((hF.coordinateDeriv [j]).mul hH).of_le (natCast_le_infty js.length)
    have hc2 : ContDiff ℝ js.length (fun ξ ↦ F ξ * TauCeti.coordinateDeriv [j] H ξ) :=
      (hF.mul (hH.coordinateDeriv [j])).of_le (natCast_le_infty js.length)
    rw [TauCeti.coordinateDeriv_append js [j], coordinateDeriv_singleton_mul F H hF hH j,
      TauCeti.coordinateDeriv_add js hc1 hc2, Pi.add_apply]
    have ih1 := ih (TauCeti.coordinateDeriv [j] F) H (hF.coordinateDeriv [j]) hH
      (fun t ht ↦ hH0 t (by simp; omega))
    have ih2 : TauCeti.coordinateDeriv js
        (fun ξ ↦ F ξ * TauCeti.coordinateDeriv [j] H ξ) 0 = 0 := by
      refine ih F (TauCeti.coordinateDeriv [j] H) hF (hH.coordinateDeriv [j]) (fun t ht ↦ ?_)
      rw [← TauCeti.coordinateDeriv_append t [j] H]
      exact hH0 (t ++ [j]) (by simp; omega)
    rw [ih1, ih2, add_zero]

private lemma coordinateDeriv_mul_eq_left_of_right_flat {d : ℕ}
    (F G : EuclideanSpace ℝ (Fin d) → ℂ) (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G)
    (α : List (Fin d)) (hG0 : G 0 = 1)
    (hGflat : ∀ t : List (Fin d), 1 ≤ t.length → t.length ≤ α.length →
      TauCeti.coordinateDeriv t G 0 = 0) :
    TauCeti.coordinateDeriv α (fun ξ ↦ F ξ * G ξ) 0 = TauCeti.coordinateDeriv α F 0 := by
  induction α using List.reverseRecOn generalizing F with
  | nil =>
    simp [hG0]
  | append_singleton js j ih =>
    have hc1 : ContDiff ℝ js.length (fun ξ ↦ TauCeti.coordinateDeriv [j] F ξ * G ξ) :=
      ((hF.coordinateDeriv [j]).mul hG).of_le (natCast_le_infty js.length)
    have hc2 : ContDiff ℝ js.length (fun ξ ↦ F ξ * TauCeti.coordinateDeriv [j] G ξ) :=
      (hF.mul (hG.coordinateDeriv [j])).of_le (natCast_le_infty js.length)
    rw [TauCeti.coordinateDeriv_append js [j], coordinateDeriv_singleton_mul F G hF hG j,
      TauCeti.coordinateDeriv_add js hc1 hc2, Pi.add_apply]
    have ih1 := ih (TauCeti.coordinateDeriv [j] F) (hF.coordinateDeriv [j])
      (fun t ht1 ht2 ↦ hGflat t ht1 (by simp; omega))
    have ih2 : TauCeti.coordinateDeriv js
        (fun ξ ↦ F ξ * TauCeti.coordinateDeriv [j] G ξ) 0 = 0 := by
      refine coordinateDeriv_mul_eq_zero_of_right_zero F (TauCeti.coordinateDeriv [j] G)
        hF (hG.coordinateDeriv [j]) js (fun t ht ↦ ?_)
      rw [← TauCeti.coordinateDeriv_append t [j] G]
      exact hGflat (t ++ [j]) (by simp) (by simp; omega)
    rw [ih1, ih2, add_zero, ← TauCeti.coordinateDeriv_append js [j] F]

private lemma coordinateDeriv_phi_zero {d m : ℕ} (hm : 1 ≤ m) (M : MultiIndex d → ℂ)
    {δ : ℝ} (hδ : 0 < δ) {β : MultiIndex d} (hβ : multiIndexOrder β ≤ m) :
    TauCeti.coordinateDeriv (multiIndexWords β) (phi d m M δ) 0 =
      (-Complex.I) ^ multiIndexOrder β * M β := by
  set F : EuclideanSpace ℝ (Fin d) → ℂ := fun ξ ↦ momentPoly d m M ξ + (oscPerturb d m δ ξ : ℂ)
  set G : EuclideanSpace ℝ (Fin d) → ℂ := fun ξ ↦ (Real.exp (-‖ξ‖ ^ (2 * m)) : ℂ)
  have hF : ContDiff ℝ ∞ F :=
    (contDiff_momentPoly M).add (Complex.ofRealCLM.contDiff.comp (contDiff_oscPerturb hδ))
  have hE : ContDiff ℝ ∞ (fun ξ : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-‖ξ‖ ^ (2 * m))) := by
    have heq : (fun ξ : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-‖ξ‖ ^ (2 * m))) =
        fun ξ ↦ Real.exp (-(‖ξ‖ ^ 2) ^ m) := by
      ext ξ
      rw [← pow_mul]
    rw [heq]
    exact Real.contDiff_exp.comp
      ((Function.hasTemperateGrowth_norm_sq (EuclideanSpace ℝ (Fin d))).1.pow m).neg
  have hG : ContDiff ℝ ∞ G := Complex.ofRealCLM.contDiff.comp hE
  have hG0 : G 0 = 1 := by
    have hm2 : 2 * m ≠ 0 := by omega
    simp [G, hm2]
  have hGflat : ∀ t : List (Fin d), 1 ≤ t.length →
      t.length ≤ (multiIndexWords β).length → TauCeti.coordinateDeriv t G 0 = 0 := by
    intro t ht1 ht2
    have htm : t.length < 2 * m := by
      rw [length_multiIndexWords] at ht2
      omega
    have hclm := Complex.ofRealCLM.coordinateDeriv_comp_left t (hE.of_le (natCast_le_infty _)) 0
    change TauCeti.coordinateDeriv t (Complex.ofRealCLM ∘
      fun ξ : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-‖ξ‖ ^ (2 * m))) 0 = 0
    rw [hclm, coordinateDeriv_gaussCutoff_zero t ht1 htm]
    simp
  have hphi : phi d m M δ = fun ξ ↦ F ξ * G ξ := funext (phi_eq_mul_exp hm M δ)
  rw [hphi, coordinateDeriv_mul_eq_left_of_right_flat F G hF hG (multiIndexWords β) hG0 hGflat]
  have h1 : ContDiff ℝ (multiIndexWords β).length (momentPoly d m M) :=
    (contDiff_momentPoly M).of_le (natCast_le_infty _)
  have h2 : ContDiff ℝ (multiIndexWords β).length
      (fun ξ : EuclideanSpace ℝ (Fin d) ↦ (oscPerturb d m δ ξ : ℂ)) :=
    (Complex.ofRealCLM.contDiff.comp (contDiff_oscPerturb hδ)).of_le (natCast_le_infty _)
  change TauCeti.coordinateDeriv (multiIndexWords β)
    (momentPoly d m M + fun ξ ↦ (oscPerturb d m δ ξ : ℂ)) 0 = _
  rw [TauCeti.coordinateDeriv_add (multiIndexWords β) h1 h2, Pi.add_apply]
  have hosc0 : TauCeti.coordinateDeriv (multiIndexWords β)
      (fun ξ : EuclideanSpace ℝ (Fin d) ↦ (oscPerturb d m δ ξ : ℂ)) 0 = 0 := by
    change TauCeti.coordinateDeriv (multiIndexWords β)
      (Complex.ofRealCLM ∘ oscPerturb d m δ) 0 = 0
    rw [Complex.ofRealCLM.coordinateDeriv_comp_left _
        ((contDiff_oscPerturb hδ).of_le (natCast_le_infty _)) 0,
      coordinateDeriv_oscPerturb_zero hδ]
    simp
  rw [hosc0, add_zero, multiIndexDeriv_momentPoly_zero M hβ]

/-- For `1 ≤ m` and `0 < δ`, `phiMeasure d m M δ` belongs to the prescribed-moment space
`momentMeasureSet d m M`. -/
theorem phiMeasure_mem_momentMeasureSet {d m : ℕ} (hm : 1 ≤ m) (M : MultiIndex d → ℂ)
    {δ : ℝ} (hδ : 0 < δ) :
    phiMeasure d m M δ ∈ momentMeasureSet d m M := by
  rw [mem_momentMeasureSet_iff]
  have hfm := hasFiniteMoment_phiMeasure hm M hδ m
  refine ⟨hfm, fun β hβ ↦ ?_⟩
  have hft : fourierTransform (phiMeasure d m M δ) = phi d m M δ :=
    funext (fourierTransform_phiMeasure hm M hδ)
  have hderiv := multiIndexDeriv_fourierTransform_zero (phiMeasure d m M δ) hfm β hβ
  rw [hft, coordinateDeriv_phi_zero hm M hδ hβ] at hderiv
  exact mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr Complex.I_ne_zero)) hderiv.symm

/-! ### 4. Repaired Lipschitz estimate and counterexample -/

private lemma abs_exp_sub_exp_le_of_nonpos {x y : ℝ} (hx : x ≤ 0) (hy : y ≤ 0) :
    |Real.exp x - Real.exp y| ≤ |x - y| := by
  wlog hxy : x ≤ y
  · rw [abs_sub_comm (Real.exp x) (Real.exp y), abs_sub_comm x y]
    exact this hy hx (le_of_not_ge hxy)
  have hexp_le : Real.exp x ≤ Real.exp y := Real.exp_le_exp.mpr hxy
  rw [abs_of_nonpos (sub_nonpos.mpr hexp_le), abs_of_nonpos (sub_nonpos.mpr hxy)]
  have h1 := Real.add_one_le_exp (x - y)
  have h3 : 0 ≤ 1 - Real.exp (x - y) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  have hy1 : Real.exp y ≤ 1 := Real.exp_le_one_iff.mpr hy
  calc
    -(Real.exp x - Real.exp y) = Real.exp y * (1 - Real.exp (x - y)) := by
      rw [mul_sub, mul_one, ← Real.exp_add, add_sub_cancel, neg_sub]
    _ ≤ 1 * (1 - Real.exp (x - y)) := mul_le_mul_of_nonneg_right hy1 h3
    _ ≤ -(x - y) := by linarith

private lemma norm_fourierTransform_phiMeasure_sub_div_le {d m : ℕ} (hm : 1 ≤ m)
    (M : MultiIndex d → ℂ) {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂)
    {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ξ ≠ 0) :
    ‖fourierTransform (phiMeasure d m M δ₁) ξ -
        fourierTransform (phiMeasure d m M δ₂) ξ‖ / ‖ξ‖ ^ m ≤
      |δ₁ - δ₂| := by
  rw [fourierTransform_phiMeasure hm M hδ₁ ξ, fourierTransform_phiMeasure hm M hδ₂ ξ,
    phi_of_ne_zero M δ₁ hξ, phi_of_ne_zero M δ₂ hξ]
  have hdiff :
      (momentPoly d m M ξ +
          (‖ξ‖ ^ (m + 2) * Real.sin (1 / ‖ξ‖ ^ m) * Real.exp (-δ₁ / ‖ξ‖ ^ 2) : ℂ)) *
          (Real.exp (-‖ξ‖ ^ (2 * m)) : ℂ) -
        (momentPoly d m M ξ +
          (‖ξ‖ ^ (m + 2) * Real.sin (1 / ‖ξ‖ ^ m) * Real.exp (-δ₂ / ‖ξ‖ ^ 2) : ℂ)) *
          (Real.exp (-‖ξ‖ ^ (2 * m)) : ℂ) =
      ((‖ξ‖ ^ (m + 2) * Real.sin (1 / ‖ξ‖ ^ m) *
          (Real.exp (-δ₁ / ‖ξ‖ ^ 2) - Real.exp (-δ₂ / ‖ξ‖ ^ 2)) *
          Real.exp (-‖ξ‖ ^ (2 * m)) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hdiff, Complex.norm_real, Real.norm_eq_abs]
  have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  have hθ : 0 < ‖ξ‖ ^ 2 := sq_pos_of_pos hξ_pos
  have habs_mul :
      |‖ξ‖ ^ (m + 2) * Real.sin (1 / ‖ξ‖ ^ m) *
          (Real.exp (-δ₁ / ‖ξ‖ ^ 2) - Real.exp (-δ₂ / ‖ξ‖ ^ 2)) *
          Real.exp (-‖ξ‖ ^ (2 * m))| =
      ‖ξ‖ ^ (m + 2) * |Real.sin (1 / ‖ξ‖ ^ m)| *
        |Real.exp (-δ₁ / ‖ξ‖ ^ 2) - Real.exp (-δ₂ / ‖ξ‖ ^ 2)| * Real.exp (-‖ξ‖ ^ (2 * m)) := by
    simp only [abs_mul, abs_of_pos (pow_pos hξ_pos (m + 2)), abs_of_pos (Real.exp_pos _)]
  rw [habs_mul]
  have hsin : |Real.sin (1 / ‖ξ‖ ^ m)| ≤ 1 := Real.abs_sin_le_one _
  have hexp1 : Real.exp (-‖ξ‖ ^ (2 * m)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hexp2 : |Real.exp (-δ₁ / ‖ξ‖ ^ 2) - Real.exp (-δ₂ / ‖ξ‖ ^ 2)| ≤
      |δ₁ - δ₂| / ‖ξ‖ ^ 2 := by
    have h := abs_exp_sub_exp_le_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ₁.le) hθ.le)
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ₂.le) hθ.le)
    have heq : |-δ₁ / ‖ξ‖ ^ 2 - (-δ₂ / ‖ξ‖ ^ 2)| = |δ₁ - δ₂| / ‖ξ‖ ^ 2 := by
      have hsub : -δ₁ / ‖ξ‖ ^ 2 - (-δ₂ / ‖ξ‖ ^ 2) = -(δ₁ - δ₂) / ‖ξ‖ ^ 2 := by ring
      rw [hsub, abs_div, abs_neg, abs_of_pos hθ]
    exact h.trans_eq heq
  have hdiv_pow : ‖ξ‖ ^ (m + 2) / ‖ξ‖ ^ m = ‖ξ‖ ^ 2 := by
    rw [pow_add, mul_div_cancel_left₀ _ (pow_pos hξ_pos m).ne']
  calc
    (‖ξ‖ ^ (m + 2) * |Real.sin (1 / ‖ξ‖ ^ m)| *
        |Real.exp (-δ₁ / ‖ξ‖ ^ 2) - Real.exp (-δ₂ / ‖ξ‖ ^ 2)| *
        Real.exp (-‖ξ‖ ^ (2 * m))) / ‖ξ‖ ^ m
      ≤ (‖ξ‖ ^ (m + 2) * 1 * (|δ₁ - δ₂| / ‖ξ‖ ^ 2) * 1) / ‖ξ‖ ^ m := by gcongr
    _ = (‖ξ‖ ^ (m + 2) / ‖ξ‖ ^ m) * (|δ₁ - δ₂| / ‖ξ‖ ^ 2) := by ring
    _ = ‖ξ‖ ^ 2 * (|δ₁ - δ₂| / ‖ξ‖ ^ 2) := by rw [hdiv_pow]
    _ = |δ₁ - δ₂| := mul_div_cancel₀ _ hθ.ne'

/-- Repaired Lipschitz bound: for `1 ≤ m` and `δ₁, δ₂ > 0`,
`fourierDist m (phiMeasure d m M δ₁) (phiMeasure d m M δ₂) ≤ |δ₁ - δ₂|`. -/
theorem fourierDist_phiMeasure_le {d m : ℕ} (hm : 1 ≤ m) (M : MultiIndex d → ℂ)
    {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) :
    fourierDist m (phiMeasure d m M δ₁) (phiMeasure d m M δ₂) ≤ |δ₁ - δ₂| := by
  rw [fourierDist_def]
  exact Real.sSup_le
    (fun r ⟨ξ, hξ, hr⟩ ↦ hr ▸ norm_fourierTransform_phiMeasure_sub_div_le hm M hδ₁ hδ₂ hξ)
    (abs_nonneg _)

/-- Refutation of the literal printed misprint `d_m(μ_{1/δ₁}, μ_{1/δ₂}) ≤ |δ₂ - δ₂|`
for distinct positive parameters `δ₁ ≠ δ₂` whenever `d ≥ 1` and `1 ≤ m`. -/
theorem not_fourierDist_phiMeasure_le_self_sub {d m : ℕ} [NeZero d] (hm : 1 ≤ m)
    (M : MultiIndex d → ℂ) {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) (hne : δ₁ ≠ δ₂) :
    ¬ (fourierDist m (phiMeasure d m M δ₁) (phiMeasure d m M δ₂) ≤ |δ₂ - δ₂|) := by
  have hbdd : BddAbove {r : ℝ | ∃ ξ : EuclideanSpace ℝ (Fin d), ξ ≠ 0 ∧
      r = ‖fourierTransform (phiMeasure d m M δ₁) ξ -
        fourierTransform (phiMeasure d m M δ₂) ξ‖ / ‖ξ‖ ^ m} :=
    ⟨|δ₁ - δ₂|, fun r ⟨ξ, hξ, hr⟩ ↦
      hr ▸ norm_fourierTransform_phiMeasure_sub_div_le hm M hδ₁ hδ₂ hξ⟩
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single (0 : Fin d) (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₀ : e₀ ≠ 0 := fun h ↦ by simp [h] at he₀_norm
  have hsin1 : 0 < Real.sin 1 := by
    have h := Real.sin_gt_sub_cube zero_lt_one
    linarith
  have hval :
      ‖fourierTransform (phiMeasure d m M δ₁) e₀ -
          fourierTransform (phiMeasure d m M δ₂) e₀‖ / ‖e₀‖ ^ m =
        Real.sin 1 * |Real.exp (-δ₁) - Real.exp (-δ₂)| * Real.exp (-1) := by
    rw [fourierTransform_phiMeasure hm M hδ₁ e₀, fourierTransform_phiMeasure hm M hδ₂ e₀,
      phi_of_ne_zero M δ₁ he₀, phi_of_ne_zero M δ₂ he₀]
    have hdiff :
        (momentPoly d m M e₀ +
            (‖e₀‖ ^ (m + 2) * Real.sin (1 / ‖e₀‖ ^ m) * Real.exp (-δ₁ / ‖e₀‖ ^ 2) : ℂ)) *
            (Real.exp (-‖e₀‖ ^ (2 * m)) : ℂ) -
          (momentPoly d m M e₀ +
            (‖e₀‖ ^ (m + 2) * Real.sin (1 / ‖e₀‖ ^ m) * Real.exp (-δ₂ / ‖e₀‖ ^ 2) : ℂ)) *
            (Real.exp (-‖e₀‖ ^ (2 * m)) : ℂ) =
        ((Real.sin 1 * (Real.exp (-δ₁) - Real.exp (-δ₂)) * Real.exp (-1) : ℝ) : ℂ) := by
      simp only [he₀_norm, one_pow, div_one]
      push_cast
      ring
    rw [hdiff, Complex.norm_real, Real.norm_eq_abs, he₀_norm, one_pow, div_one, abs_mul, abs_mul,
      abs_of_pos hsin1, abs_of_pos (Real.exp_pos (-1))]
  have hpos : 0 < ‖fourierTransform (phiMeasure d m M δ₁) e₀ -
      fourierTransform (phiMeasure d m M δ₂) e₀‖ / ‖e₀‖ ^ m := by
    rw [hval]
    have hexp_pos : 0 < |Real.exp (-δ₁) - Real.exp (-δ₂)| :=
      abs_pos.mpr (sub_ne_zero.mpr (Real.exp_injective.ne (neg_inj.ne.mpr hne)))
    exact mul_pos (mul_pos hsin1 hexp_pos) (Real.exp_pos (-1))
  have hle_sup : ‖fourierTransform (phiMeasure d m M δ₁) e₀ -
      fourierTransform (phiMeasure d m M δ₂) e₀‖ / ‖e₀‖ ^ m ≤
      fourierDist m (phiMeasure d m M δ₁) (phiMeasure d m M δ₂) := by
    rw [fourierDist_def]
    exact le_csSup hbdd ⟨e₀, he₀, rfl⟩
  intro hle
  have hself : |δ₂ - δ₂| = 0 := by simp
  linarith

/-- Concrete witness refuting `d_2(μ_1, μ_{1/2}) ≤ |2 - 2|` on `ℝ^1` with zero moments. -/
theorem not_fourierDist_phiMeasure_le_self_sub_witness :
    ¬ (fourierDist 2 (phiMeasure 1 2 0 1) (phiMeasure 1 2 0 2) ≤ |(2 : ℝ) - 2|) :=
  not_fourierDist_phiMeasure_le_self_sub (d := 1) (m := 2) (by decide) 0
    (by norm_num) (by norm_num) (by norm_num)

end Papers.arxiv_2402_03983
