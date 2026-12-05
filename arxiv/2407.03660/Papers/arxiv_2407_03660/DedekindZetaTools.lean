module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diksha Rani Bansal, Bibekananda Maji, "A
   number field analogue of Ramanujan's identity for ζ(2m + 1)", arXiv:2407.03660,
   https://arxiv.org/abs/2407.03660, DOI: https://doi.org/10.1016/j.jmaa.2025.129538. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.RayClassAnalytic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.NumberTheory.Harmonic.ZetaAsymp

import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.ConvexityBound
import PaperLib.NumberTheory.ClassFieldHecke.HeckeContinuation
import Mathlib.Algebra.Algebra.Shrink
import Mathlib.Algebra.Field.Shrink
import Mathlib.NumberTheory.NumberField.ClassNumber
import Papers.arxiv_2407_03660.SteenSectorial
import TauCeti.Analysis.Calculus.IteratedDeriv.Leibniz
import TauCeti.Analysis.Meromorphic.Identity
import TauCeti.Analysis.Meromorphic.Order
import TauCeti.Analysis.SpecialFunctions.Gamma.Order
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Analytic
import TauCeti.NumberTheory.LFunctions.GammaFactor.Order
import TauCeti.NumberTheory.LSeries.Conjugate
import TauCeti.NumberTheory.NumberField.DedekindZeta
import TauCeti.NumberTheory.NumberField.Units.Regulator.Basic

/-!
# Dedekind Zeta Invariants, Functional Equations, and Strip Decay

Complex-analytic Dedekind zeta tools for Bansal–Maji (`main.tex`,
`arXiv:2407.03660`): residue `H_K`, Euler–Kronecker constant `γ_K`, leading zero coefficient `C_K`,
Lemma 3.1, trivial zero orders, `ℚ` specializations, Lemma 3.2, integer polar orders, and vertical
strip decay of `lambdaProd K k`.

-/

public section

noncomputable section

namespace Papers.arxiv_2407_03660

open Complex Filter Set NumberField NumberField.InfinitePlace PaperLib.LSeries TauCeti.LFunctions
open TauCeti.GlobalNumberFields
open scoped BigOperators ComplexConjugate Topology

section NumberFieldTools
variable (K : Type*) [Field K] [NumberField K]

private lemma nrReal_add_two_nrComplex :
    nrRealPlaces K + 2 * nrComplexPlaces K = Module.finrank ℚ K := by
  simpa [nrRealPlaces, nrComplexPlaces, Nat.card_eq_fintype_card] using
    card_add_two_mul_card_eq_rank K

private lemma one_le_nrReal_add_nrComplex : 1 ≤ nrRealPlaces K + nrComplexPlaces K := by
  have := nrReal_add_two_nrComplex K; have : 0 < Module.finrank ℚ K := Module.finrank_pos; omega

private lemma discr_natAbs_pos : (0 : ℝ) < ((NumberField.discr K).natAbs : ℝ) :=
  Nat.cast_pos.mpr (Int.natAbs_pos.mpr (discr_ne_zero K))

private lemma rayClass_one_lFunction_eq :
    lFunction (rayClassLFunctionData (1 : PrimitiveRayClassCharacter K)) = dedekindZetaC K := by
  rw [rayClassLFunctionData_lFunction_eq_heckeLFunctionC, PrimitiveRayClassCharacter.character_one,
    heckeLFunctionC_def, dedekindZetaC_def, RayClassCharacter.toUnitaryIdealWeight_one_modulus_one,
    TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_one]
  congr 1; funext s; exact (TauCeti.dedekindZeta_eq_LSeries_normCoeff_one K s).symm

private lemma gammaR_ne_zero {s : ℂ} (hΓ : ∀ m : ℕ, s ≠ -(m : ℂ)) : Gammaℝ s ≠ 0 := by
  rw [Ne, Gammaℝ_eq_zero_iff]; rintro ⟨m, hm⟩; exact hΓ (2 * m) (by simpa using hm)

private lemma gammaC_ne_zero {s : ℂ} (hΓ : ∀ m : ℕ, s ≠ -(m : ℂ)) : Gammaℂ s ≠ 0 := by
  rw [Gammaℂ_def]; exact mul_ne_zero (mul_ne_zero two_ne_zero (cpow_ne_zero_iff.mpr (Or.inl
    (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))))
    (Complex.Gamma_ne_zero hΓ)

private lemma ofReal_div_cpow {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (s : ℂ) :
    ((a / b : ℝ) : ℂ) ^ s = (a : ℂ) ^ s * (b : ℂ) ^ (-s) := by
  rw [div_eq_mul_inv, Complex.ofReal_mul, TauCeti.ofReal_mul_cpow ha.le,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (inv_ne_zero hb.ne')),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hb.ne'),
    ← Complex.ofReal_log (inv_pos.mpr hb).le, Real.log_inv, Complex.ofReal_neg,
    Complex.ofReal_log hb.le]; congr 2; ring

private lemma rayClass_one_completed_eq {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1)
    (hΓ : ∀ m : ℕ, s ≠ -(m : ℂ)) :
    (rayClassLFunctionData (1 : PrimitiveRayClassCharacter K)).completed s =
      ((discr K).natAbs : ℂ) ^ (s / 2) * Gammaℝ s ^ nrRealPlaces K * Gammaℂ s ^ nrComplexPlaces K *
        dedekindZetaC K s := by
  have hgf (z : ℂ) : (rayClassLFunctionData (1 : PrimitiveRayClassCharacter K)).gammaFactor z =
      Gammaℝ z ^ nrRealPlaces K * Gammaℂ z ^ nrComplexPlaces K := by
    rw [rayClassLFunctionData_gammaFactor, PrimitiveRayClassCharacter.conductor_one,
      Modulus.one_infinitePart, Finset.card_empty, Nat.sub_zero, pow_zero, mul_one]
  have hcond : ((rayClassLFunctionData (1 : PrimitiveRayClassCharacter K)).conductor : ℕ) =
      (discr K).natAbs := by
    rw [rayClassLFunctionData_conductor, PrimitiveRayClassCharacter.conductor_one,
      Modulus.one_finitePart, Ideal.absNorm_top, mul_one]
  rw [HasMeromorphicContinuation.completed_eq_mul_lFunction
      (rayClassLFunctionData_hasMeromorphicContinuation (1 : PrimitiveRayClassCharacter K))
      (by simp [Ne.symm hs0, Ne.symm hs1])
      (hgf s ▸ mul_ne_zero (pow_ne_zero _ (gammaR_ne_zero hΓ)) (pow_ne_zero _ (gammaC_ne_zero hΓ))),
    hcond, hgf, rayClass_one_lFunction_eq]; ring

private lemma meromorphic_dedekindZetaC : Meromorphic (dedekindZetaC K) :=
  meromorphicOn_univ.mp (meromorphicNFOn_dedekindZetaC (K := K)).meromorphicOn

private lemma dedekindZetaC_tate_bundle :
    ∃ (H : ℂ → ℂ) (C : ℝ), 0 < C ∧ Differentiable ℂ H ∧
      (∀ s : ℂ, s ≠ 1 → dedekindZetaC K s = H s + (dedekindZeta_residue K : ℂ) / (s - 1)) ∧
      (∀ s : ℂ, 1 / 2 ≤ s.re → 1 ≤ |s.im| →
        ‖dedekindZetaC K s‖ ≤ C * (|s.im| + 5) ^ Module.finrank ℚ K) := by
  have hsmall : Small.{0} K := small_of_injective (Module.finBasis ℚ K).equivFun.injective
  let e : Shrink.{0} K ≃ₐ[ℚ] K := Shrink.algEquiv ℚ K
  have : CharZero (Shrink.{0} K) := algebraRat.charZero (Shrink.{0} K)
  have : Module.Finite ℚ (Shrink.{0} K) :=
    Module.Finite.of_injective e.toLinearEquiv.toLinearMap e.toLinearEquiv.injective
  let hNF : NumberField (Shrink.{0} K) := {}
  obtain ⟨C₁, hC₁, hdir⟩ := norm_LSeries_unitary_le_exp_finrank
  let χ₁ : @PrimitiveRayClassCharacter (Shrink.{0} K) _ hNF := 1
  let d₀ := @rayClassLFunctionData (Shrink.{0} K) _ hNF χ₁
  have hconv := @hecke_strip_convexity_of_tate (Shrink.{0} K) _ hNF χ₁ d₀
    ⟨@rayClassLFunctionData_degree (Shrink.{0} K) _ hNF _,
      @rayClassLFunctionData_conductor (Shrink.{0} K) _ hNF _,
      @rayClassLFunctionData_coeff (Shrink.{0} K) _ hNF _,
      fun μ hμ ↦ Or.inl (by
        simp only [d₀, χ₁, @rayClassLFunctionData_gammaR (Shrink.{0} K) _ hNF,
          PrimitiveRayClassCharacter.conductor_one, Modulus.one_infinitePart, Finset.card_empty,
          Nat.sub_zero, Multiset.replicate_zero, add_zero, Multiset.mem_replicate] at hμ
        exact hμ.2),
      fun ν hν ↦ by
        simp only [d₀, @rayClassLFunctionData_gammaC (Shrink.{0} K) _ hNF,
          Multiset.mem_replicate] at hν; exact hν.2,
      fun hne ↦ absurd PrimitiveRayClassCharacter.character_one hne, fun _ ↦ by simp [d₀, χ₁],
      @rayClassLFunctionData_hasDirichletAgreement (Shrink.{0} K) _ hNF _,
      @rayClassLFunctionData_hasMeromorphicContinuation (Shrink.{0} K) _ hNF _,
      @rayClassLFunctionData_hasFunctionalEquation (Shrink.{0} K) _ hNF _,
      @rayClassLFunctionData_isFiniteOrder (Shrink.{0} K) _ hNF _,
      fun hne ↦ absurd PrimitiveRayClassCharacter.character_one hne,
      fun _ _ hs ↦ @analyticAt_rayClassLFunctionData_lFunction_one (Shrink.{0} K) _ hNF _ hs⟩
    C₁ hC₁ (fun w _ hs ↦ @hdir (Shrink.{0} K) _ hNF w _ hs)
  have hζ_eq : @dedekindZetaC (Shrink.{0} K) _ hNF = dedekindZetaC K :=
    TauCeti.eq_of_meromorphicNFOn_of_eqOn_halfPlane
      (@meromorphicNFOn_dedekindZetaC (Shrink.{0} K) _ hNF) (meromorphicNFOn_dedekindZetaC (K := K))
      (σ := 1) fun s hs ↦ by
      rw [@dedekindZetaC_eq_dedekindZeta (Shrink.{0} K) _ hNF s hs,
        dedekindZetaC_eq_dedekindZeta hs,
        @TauCeti.dedekindZeta_eq_LSeries_normCoeff_one (Shrink.{0} K) _ hNF,
        TauCeti.dedekindZeta_eq_LSeries_normCoeff_one]
      congr 1; funext n; simpa [TauCeti.IdealArithmeticFunction.map_one] using
        (@TauCeti.normCoeff_map (Shrink.{0} K) _ hNF K _ _ e.toRingEquiv 1 n).symm
  obtain ⟨H, hHd, hHeq⟩ := hconv.2.1 PrimitiveRayClassCharacter.character_one
  have hres : @NumberField.dedekindZeta_residue (Shrink.{0} K) _ hNF = dedekindZeta_residue K := by
    refine Complex.ofReal_injective (tendsto_nhds_unique
      ((@tendsto_sub_one_mul_dedekindZeta_nhdsGT (Shrink.{0} K) _ hNF).congr' ?_)
      (tendsto_sub_one_mul_dedekindZeta_nhdsGT K))
    filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
    have hre : 1 < (s : ℂ).re := by simpa using hs
    rw [← @dedekindZetaC_eq_dedekindZeta (Shrink.{0} K) _ hNF s hre,
      ← dedekindZetaC_eq_dedekindZeta hre, hζ_eq]
  refine ⟨H, 7 * ((d₀.conductor : ℕ) : ℝ) ^ (1 / 2 : ℝ) *
      (3 * Real.exp C₁) ^ Module.finrank ℚ K, by positivity, hHd, fun s hs ↦ ?_, fun s hs him ↦ ?_⟩
  · have h := hHeq s hs
    rwa [show lFunction d₀ = @dedekindZetaC (Shrink.{0} K) _ hNF from
      @rayClass_one_lFunction_eq (Shrink.{0} K) _ hNF, hζ_eq, hres] at h
  · have := hconv.2.2 s hs (Or.inr him)
    rwa [@rayClass_one_lFunction_eq (Shrink.{0} K) _ hNF, hζ_eq, e.toLinearEquiv.finrank_eq] at this

/-- Simple-pole limit at `s = 1` (`\label{Class number formula}`): `(s - 1) ζ_K(s) → H_K`. -/
theorem tendsto_sub_one_mul_dedekindZetaC :
    Tendsto (fun s : ℂ ↦ (s - 1) * dedekindZetaC K s) (𝓝[≠] 1)
      (𝓝 (NumberField.dedekindZeta_residue K : ℂ)) := by
  obtain ⟨H, _, _, hH, hHeq, _⟩ := dedekindZetaC_tate_bundle K
  have hc : ContinuousAt (fun s : ℂ ↦ (s - 1) * H s + (dedekindZeta_residue K : ℂ)) 1 :=
    ((continuousAt_id.sub continuousAt_const).mul hH.continuous.continuousAt).add continuousAt_const
  exact (by simpa using hc.tendsto.mono_left nhdsWithin_le_nhds :
      Tendsto (fun s : ℂ ↦ (s - 1) * H s + (dedekindZeta_residue K : ℂ)) (𝓝[≠] 1)
        (𝓝 (dedekindZeta_residue K : ℂ))).congr' (Filter.eventuallyEq_of_mem self_mem_nhdsWithin
      fun s hs ↦ by rw [hHeq s hs]; have hs1 := sub_ne_zero.mpr hs; field_simp [hs1])

/-- Simple pole of `dedekindZetaC K` at `s = 1`: `meromorphicOrderAt (dedekindZetaC K) 1 = -1`. -/
theorem meromorphicOrderAt_dedekindZetaC_one :
    meromorphicOrderAt (dedekindZetaC K) 1 = (-1 : ℤ) :=
  (meromorphic_dedekindZetaC K 1).meromorphicOrderAt_eq_neg_one_of_tendsto_sub_smul
    (Complex.ofReal_ne_zero.mpr (dedekindZeta_residue_ne_zero K))
    (tendsto_sub_one_mul_dedekindZetaC K)

/-- Regularized Dedekind zeta `ζ_K(s) - H_K / (s - 1)` in normal form (`\label{Laurent_1}`). -/
def zetaRegularizedOne : ℂ → ℂ := toMeromorphicNFOn
  (fun s ↦ dedekindZetaC K s - (NumberField.dedekindZeta_residue K : ℂ) / (s - 1)) Set.univ

/-- Definitional unfolding of `zetaRegularizedOne`. -/
theorem zetaRegularizedOne_def : zetaRegularizedOne K = toMeromorphicNFOn
    (fun s ↦ dedekindZetaC K s - (NumberField.dedekindZeta_residue K : ℂ) / (s - 1)) Set.univ := by
  rfl

/-- The Euler–Kronecker constant `γ_K` at `s = 1` (`\label{Laurent_1}`). -/
def zetaEulerConst : ℂ := zetaRegularizedOne K 1

/-- Definitional unfolding of `zetaEulerConst`. -/
theorem zetaEulerConst_def : zetaEulerConst K = zetaRegularizedOne K 1 := by rfl

/-- Away from `s = 1`, `zetaRegularizedOne K s = ζ_K(s) - H_K / (s - 1)`. -/
theorem zetaRegularizedOne_eq_of_ne_one {s : ℂ} (hs : s ≠ 1) :
    zetaRegularizedOne K s =
      dedekindZetaC K s - (NumberField.dedekindZeta_residue K : ℂ) / (s - 1) :=
  TauCeti.toMeromorphicNFOn_apply_of_analyticAt
    ((meromorphic_dedekindZetaC K).sub (meromorphicOn_univ.mp (analyticOnNhd_const.meromorphicOn.div
      (analyticOnNhd_id.sub analyticOnNhd_const).meromorphicOn)))
    ((analyticOnNhd_dedekindZetaC_compl_one s hs).sub
      (analyticAt_const.div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr hs)))

/-- The regularized function `zetaRegularizedOne K` is analytic at `s = 1`. -/
theorem analyticAt_zetaRegularizedOne_one : AnalyticAt ℂ (zetaRegularizedOne K) 1 := by
  obtain ⟨H, _, _, hH, hHeq, _⟩ := dedekindZetaC_tate_bundle K
  have hEq : zetaRegularizedOne K = H := TauCeti.eq_of_meromorphicNFOn_of_eqOn_halfPlane
    (zetaRegularizedOne_def K ▸ meromorphicNFOn_toMeromorphicNFOn _ _)
    (fun z _ ↦ (hH.analyticAt z).meromorphicNFAt) (σ := 1) fun s hs ↦ by
      have hs1 : s ≠ 1 := fun h ↦ by simp [h] at hs
      rw [zetaRegularizedOne_eq_of_ne_one K hs1, hHeq s hs1, add_sub_cancel_right]
  exact hEq ▸ hH.analyticAt 1

/-- Laurent constant limit at `s = 1` (`\label{Laurent_1}`): `ζ_K(s) - H_K / (s - 1) → γ_K`. -/
theorem tendsto_dedekindZetaC_sub_div :
    Tendsto (fun s : ℂ ↦ dedekindZetaC K s - (NumberField.dedekindZeta_residue K : ℂ) / (s - 1))
      (𝓝[≠] 1) (𝓝 (zetaEulerConst K)) :=
  ((analyticAt_zetaRegularizedOne_one K).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
    (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun _ hs ↦ zetaRegularizedOne_eq_of_ne_one K hs)

/-- Expansion of `s ↦ s * ζ_K(s + 1)` at `0` (`\label{Laurent_Zeta_1}`). -/
theorem hasDerivAt_mul_dedekindZetaC_add_one :
    let f : ℂ → ℂ := fun s ↦
      if s = 0 then (NumberField.dedekindZeta_residue K : ℂ) else s * dedekindZetaC K (s + 1)
    AnalyticAt ℂ f 0 ∧ f 0 = (NumberField.dedekindZeta_residue K : ℂ) ∧
      HasDerivAt f (zetaEulerConst K) 0 := by
  intro f; let g : ℂ → ℂ := fun s ↦ (dedekindZeta_residue K : ℂ) + s * zetaRegularizedOne K (s + 1)
  have hfg : f = g := funext fun s ↦ by
    by_cases hs : s = 0
    · subst hs; simp [f, g]
    · simp only [f, g, ite_eq_right hs, zetaRegularizedOne_eq_of_ne_one K (s := s + 1)
        (fun h ↦ hs (by linear_combination h))]
      have hs1 : s + 1 - 1 ≠ 0 := by simpa using hs
      field_simp [hs1]; ring
  have hreg : AnalyticAt ℂ (fun s : ℂ ↦ zetaRegularizedOne K (s + 1)) 0 :=
    AnalyticAt.comp (f := fun s : ℂ ↦ s + 1) (g := zetaRegularizedOne K)
      (by simpa using analyticAt_zetaRegularizedOne_one K) (analyticAt_id.add analyticAt_const)
  rw [hfg, zetaEulerConst_def]
  refine ⟨analyticAt_const.add (analyticAt_id.mul hreg), by simp [g], ?_⟩
  have hd : HasDerivAt (fun s : ℂ ↦ (dedekindZeta_residue K : ℂ) +
      s * zetaRegularizedOne K (s + 1)) (0 + (1 * zetaRegularizedOne K (0 + 1) +
        0 * deriv (fun s ↦ zetaRegularizedOne K (s + 1)) 0)) 0 :=
    (hasDerivAt_const (0 : ℂ) (dedekindZeta_residue K : ℂ)).add
      ((hasDerivAt_id (0 : ℂ)).mul hreg.differentiableAt.hasDerivAt)
  simpa only [zero_add, one_mul, zero_mul, add_zero] using hd

/-- Leading Taylor coefficient `C_K = -R_K h_K / w_K` at `s = 0` (`\label{Laurent_0}`). -/
def zetaZeroLeadCoeff : ℝ :=
  -(Units.regulator K * (classNumber K : ℝ) / (Units.torsionOrder K : ℝ))

/-- Definitional unfolding of `zetaZeroLeadCoeff`. -/
theorem zetaZeroLeadCoeff_def : zetaZeroLeadCoeff K =
    -(Units.regulator K * (classNumber K : ℝ) / (Units.torsionOrder K : ℝ)) := by rfl

/-- `C_K < 0` for every number field `K`. -/
theorem zetaZeroLeadCoeff_neg : zetaZeroLeadCoeff K < 0 := by
  rw [zetaZeroLeadCoeff_def, neg_lt_zero]
  exact div_pos (mul_pos (Units.regulator_pos K) (Nat.cast_pos.mpr (classNumber_pos K)))
    (Nat.cast_pos.mpr (Units.torsionOrder_pos K))

/-- `C_K ≠ 0` for every number field `K`. -/
theorem zetaZeroLeadCoeff_ne_zero : zetaZeroLeadCoeff K ≠ 0 := (zetaZeroLeadCoeff_neg K).ne

/-- Class-number residue relation: `√|D_K| * H_K = -2^{r₁} (2π)^{r₂} C_K`. -/
theorem sqrt_discr_mul_dedekindZeta_residue :
    Real.sqrt |(NumberField.discr K : ℝ)| * NumberField.dedekindZeta_residue K =
      -(2 : ℝ) ^ nrRealPlaces K * (2 * Real.pi) ^ nrComplexPlaces K * zetaZeroLeadCoeff K := by
  rw [dedekindZeta_residue_def, zetaZeroLeadCoeff_def]
  have hw : (Units.torsionOrder K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Units.torsionOrder_pos K).ne'
  have hD : Real.sqrt |(discr K : ℝ)| ≠ 0 :=
    (Real.sqrt_pos_of_pos (abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero K)))).ne'
  field_simp [hw, hD]

/-- Completed Dedekind zeta `Ω_K(s)` (`\label{Dedekind_zeta_functional_equation}`). -/
def completedDedekindZeta (s : ℂ) : ℂ :=
  (2 : ℂ) ^ (-(nrComplexPlaces K : ℤ)) *
    (rayClassLFunctionData (1 : PrimitiveRayClassCharacter K)).completed s

/-- Definitional unfolding of `completedDedekindZeta`. -/
theorem completedDedekindZeta_def (s : ℂ) : completedDedekindZeta K s =
    (2 : ℂ) ^ (-(nrComplexPlaces K : ℤ)) *
      (rayClassLFunctionData (1 : PrimitiveRayClassCharacter K)).completed s := by rfl

/-- **Lemma 3.1 (functional equation)** (`\label{Dedekind_zeta_functional_equation}`):
`Ω_K(1 - s) = Ω_K(s)` for all `s : ℂ`. -/
theorem completedDedekindZeta_one_sub (s : ℂ) :
    completedDedekindZeta K (1 - s) = completedDedekindZeta K s := by
  rw [completedDedekindZeta_def, completedDedekindZeta_def, rayClassLFunctionData_completed]
  congr 1; set P := rayClassFEPair (1 : PrimitiveRayClassCharacter K)
  have hΛ (z : ℂ) (hz : 1 < z.re) : P.Λ z = ((discr K).natAbs : ℂ) ^ (z / 2) *
      (Gammaℝ z ^ nrRealPlaces K * Gammaℂ z ^ nrComplexPlaces K) * dedekindZeta K z := by
    have hc := rayClassFEPair_Λ_eq_dirichlet (1 : PrimitiveRayClassCharacter K) hz
    rw [PrimitiveRayClassCharacter.character_one,
      RayClassCharacter.toUnitaryIdealWeight_one_modulus_one,
      TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_one,
      PrimitiveRayClassCharacter.conductor_one, Modulus.one_finitePart, Modulus.one_infinitePart,
      Ideal.absNorm_top, Finset.card_empty, Nat.sub_zero, pow_zero, mul_one, mul_one,
      ← TauCeti.dedekindZeta_eq_LSeries_normCoeff_one] at hc; exact hc
  have hEq : Set.EqOn P.symm.Λ P.Λ {w : ℂ | 1 < w.re} := fun w hw ↦ by
    rw [rayClassFEPair_symm_Λ, hΛ (starRingEnd ℂ w) (by simpa using hw), hΛ w hw]
    have hpow := TauCeti.ofReal_cpow_conj (Nat.cast_nonneg (discr K).natAbs) (starRingEnd ℂ w / 2)
    rw [Complex.ofReal_natCast, map_div₀, Complex.conj_conj, map_ofNat] at hpow
    have hLs := TauCeti.LSeries.LSeries_star (fun n : ℕ ↦ (TauCeti.dedekindZetaCoeff K n : ℂ)) w
    rw [show star (fun n : ℕ ↦ (TauCeti.dedekindZetaCoeff K n : ℂ)) =
      fun n : ℕ ↦ (TauCeti.dedekindZetaCoeff K n : ℂ) from funext fun _ ↦ by simp] at hLs
    have hζ : starRingEnd ℂ (dedekindZeta K (starRingEnd ℂ w)) = dedekindZeta K w := by
      rw [TauCeti.dedekindZeta_eq_LSeries_dedekindZetaCoeff,
        TauCeti.dedekindZeta_eq_LSeries_dedekindZetaCoeff]
      exact (congrArg (starRingEnd ℂ) hLs).trans (Complex.conj_conj _)
    simp only [map_mul, map_pow, ← hpow, ← Gammaℝ_conj, ← Gammaℂ_conj, Complex.conj_conj, hζ]
  have hfgε : P.symm.f₀ = P.f₀ ∧ P.symm.g₀ = P.g₀ ∧ P.symm.ε = P.ε := by
    simp [P, WeakFEPair.symm, rayClassFEPair_f₀, rayClassFEPair_g₀, rayClassFEPair_ε,
      rayClassRootNumber_one, PrimitiveRayClassCharacter.inv_one]
  have hΛ₀ : P.symm.Λ₀ = P.Λ₀ := funext fun z ↦ TauCeti.eq_of_meromorphic_of_eqOn_halfPlane
    (fun w ↦ (P.symm.differentiable_Λ₀.analyticAt w).meromorphicAt)
    (fun w ↦ (P.differentiable_Λ₀.analyticAt w).meromorphicAt) (σ := 1)
    (fun _ hw ↦ by rw [WeakFEPair.Λ₀_eq, WeakFEPair.Λ₀_eq, hEq hw, hfgε.1, hfgε.2.1, hfgε.2.2,
      WeakFEPair.symm_k])
    (P.symm.differentiable_Λ₀.analyticAt z) (P.differentiable_Λ₀.analyticAt z)
  have hfe := P.functional_equation s
  rwa [rayClassFEPair_k, rayClassFEPair_ε, rayClassRootNumber_one, one_smul, Complex.ofReal_one,
    WeakFEPair.Λ, WeakFEPair.Λ, hΛ₀, hfgε.1, hfgε.2.1, hfgε.2.2, WeakFEPair.symm_k] at hfe

/-- **Lemma 3.1 (product formula)** (`\label{Dedekind_zeta_functional_equation}`). -/
theorem completedDedekindZeta_eq_of_ne {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1)
    (hΓ : ∀ m : ℕ, s ≠ -(m : ℂ)) :
    completedDedekindZeta K s =
      (((NumberField.discr K).natAbs : ℂ) /
          ((Real.pi : ℂ) ^ Module.finrank ℚ K * (4 : ℂ) ^ nrComplexPlaces K)) ^ (s / 2) *
        Complex.Gamma (s / 2) ^ nrRealPlaces K *
        Complex.Gamma s ^ nrComplexPlaces K * dedekindZetaC K s := by
  have hbase : (((discr K).natAbs : ℂ) / ((Real.pi : ℂ) ^ Module.finrank ℚ K *
        (4 : ℂ) ^ nrComplexPlaces K)) ^ (s / 2) =
      ((discr K).natAbs : ℂ) ^ (s / 2) * ((Real.pi : ℂ) ^ (-s / 2)) ^ nrRealPlaces K *
        ((2 * Real.pi : ℂ) ^ (-s)) ^ nrComplexPlaces K := by
    rw [show (((discr K).natAbs : ℂ) / ((Real.pi : ℂ) ^ Module.finrank ℚ K *
          (4 : ℂ) ^ nrComplexPlaces K)) = ((((discr K).natAbs : ℝ) /
          (Real.pi ^ Module.finrank ℚ K * (4 : ℝ) ^ nrComplexPlaces K) : ℝ) : ℂ) by push_cast; rfl,
      ofReal_div_cpow (discr_natAbs_pos K) (by positivity),
      show (Real.pi ^ Module.finrank ℚ K * (4 : ℝ) ^ nrComplexPlaces K : ℝ) =
        Real.pi ^ nrRealPlaces K * ((2 * Real.pi) ^ 2) ^ nrComplexPlaces K by
          rw [← nrReal_add_two_nrComplex K, pow_add, mul_assoc, pow_mul, ← mul_pow]; congr 1; ring,
      Complex.ofReal_mul, TauCeti.ofReal_mul_cpow (by positivity), Complex.ofReal_pow,
      Complex.ofReal_pow, TauCeti.ofReal_pow_cpow Real.pi_pos.le,
      TauCeti.ofReal_pow_cpow (by positivity), ← cpow_nat_mul, ← cpow_nat_mul, Complex.ofReal_pow,
      TauCeti.ofReal_pow_cpow (by positivity)]
    push_cast; rw [show -(s / 2) = -s / 2 by ring,
      show 2 * ((nrComplexPlaces K : ℂ) * (-s / 2)) = (nrComplexPlaces K : ℂ) * (-s) by ring]; ring
  rw [completedDedekindZeta_def, rayClass_one_completed_eq K hs0 hs1 hΓ,
    Gammaℝ_def, Gammaℂ_def, mul_pow, mul_pow, mul_pow, hbase]
  have h2 : (2 : ℂ) ^ (-(nrComplexPlaces K : ℤ)) * (2 : ℂ) ^ nrComplexPlaces K = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ two_ne_zero, neg_add_cancel, zpow_zero]
  linear_combination (((discr K).natAbs : ℂ) ^ (s / 2) *
    ((Real.pi : ℂ) ^ (-s / 2)) ^ nrRealPlaces K * Complex.Gamma (s / 2) ^ nrRealPlaces K *
    ((2 * (Real.pi : ℂ)) ^ (-s)) ^ nrComplexPlaces K * Complex.Gamma s ^ nrComplexPlaces K *
    dedekindZetaC K s) * h2

private lemma countP_replicate_zero {p : ℂ → Prop} [DecidablePred p] (n : ℕ) :
    (Multiset.replicate n (0 : ℂ)).countP p = if p 0 then n else 0 := by
  induction n with
  | zero => simp
  | succ k ih => by_cases h : p 0 <;> simp [Multiset.replicate_succ, h, ih]

private lemma analyticOrderAt_dedekindZetaC_zero :
    analyticOrderAt (dedekindZetaC K) 0 = ((nrRealPlaces K + nrComplexPlaces K - 1 : ℕ) : ℕ∞) := by
  classical
  have hord := HasMeromorphicContinuation.meromorphicOrderAt_lFunction_of_polarOrder_ne_zero
    (rayClassLFunctionData_hasMeromorphicContinuation (1 : PrimitiveRayClassCharacter K))
    (s := 0) (by simp)
  rw [rayClass_one_lFunction_eq, (analyticOnNhd_dedekindZetaC_compl_one (K := K) 0
    zero_ne_one).meromorphicOrderAt_eq, analyticOrderNatAt,
    (rayClassLFunctionData _).analyticOrderAt_invGammaFactor_eq_count 0,
    rayClassLFunctionData_gammaR, rayClassLFunctionData_gammaC,
    PrimitiveRayClassCharacter.conductor_one, Modulus.one_infinitePart, Finset.card_empty,
    Nat.sub_zero, Multiset.replicate_zero, add_zero, countP_replicate_zero, countP_replicate_zero,
    ite_eq_left ⟨0, by simp⟩, ite_eq_left ⟨0, by simp⟩, ENat.toNat_natCast] at hord
  have h1le := one_le_nrReal_add_nrComplex K
  have hp0 : (rayClassLFunctionData (1 : PrimitiveRayClassCharacter K)).polarOrder 0 = 1 := by simp
  rw [hp0, show (((nrRealPlaces K + nrComplexPlaces K : ℕ) : ℤ) - (1 : ℕ)) =
    ((nrRealPlaces K + nrComplexPlaces K - 1 : ℕ) : ℤ) by omega] at hord
  exact ENat.map_natCast_injective (by rw [ENat.map_natCast]; exact hord)

/-- Vanishing of the first `r = r₁ + r₂ - 1` derivatives of `ζ_K` at `s = 0` (`\label{Laurent_0}`).
-/
theorem iteratedDeriv_dedekindZetaC_zero_eq_zero {j : ℕ}
    (hj : j < nrRealPlaces K + nrComplexPlaces K - 1) :
    iteratedDeriv j (dedekindZetaC K) 0 = 0 :=
  (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero
    (analyticOnNhd_dedekindZetaC_compl_one 0 zero_ne_one)).mp
    (le_of_eq (analyticOrderAt_dedekindZetaC_zero K).symm) j hj

/-- Limit at `s = 0` (`\label{Laurent series_at s=0_1st coeff}`): `ζ_K(s) / s^r → C_K`. -/
theorem tendsto_dedekindZetaC_div_pow_zero :
    Tendsto (fun s : ℂ ↦ dedekindZetaC K s / s ^ (nrRealPlaces K + nrComplexPlaces K - 1))
      (𝓝[≠] 0) (𝓝 (zetaZeroLeadCoeff K : ℂ)) := by
  set r₁ := nrRealPlaces K; set r₂ := nrComplexPlaces K; set r := r₁ + r₂ - 1
  set P := rayClassFEPair (1 : PrimitiveRayClassCharacter K)
  have hD_ne : ((discr K).natAbs : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (discr_natAbs_pos K).ne'
  have h2_ne : (2 : ℂ) ^ r₁ * (2 : ℂ) ^ r₂ ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ two_ne_zero) (pow_ne_zero _ two_ne_zero)
  have hf₀_C : -P.f₀ / ((2 : ℂ) ^ r₁ * (2 : ℂ) ^ r₂) = (zetaZeroLeadCoeff K : ℂ) := by
    have hcard : Nat.card (RayClassGroup (Modulus.one K)) = classNumber K := by
      rw [Nat.card_congr (oneEquivClassGroup (K := K)).toEquiv, classNumber,
        Nat.card_eq_fintype_card]
    rw [show P.f₀ = 2 * rayClassKernelConst (1 : PrimitiveRayClassCharacter K) from
      rayClassFEPair_f₀ _, rayClassKernelConst_def, ite_eq_left rfl, hcard, zetaZeroLeadCoeff_def]
    push_cast; rw [← show (2 : ℂ) * (2 : ℂ) ^ r = (2 : ℂ) ^ r₁ * (2 : ℂ) ^ r₂ by
      rw [← pow_succ', Nat.sub_add_cancel (one_le_nrReal_add_nrComplex K), pow_add]]
    field_simp [h2_ne, two_ne_zero]; ring
  have hD0 : Tendsto (fun s : ℂ ↦ ((discr K).natAbs : ℂ) ^ (s / 2)) (𝓝[≠] 0) (𝓝 1) := by
    have hc : ContinuousAt (fun s : ℂ ↦ ((discr K).natAbs : ℂ) ^ (s / 2)) 0 :=
      (continuousAt_const_cpow hD_ne).comp (f := fun s : ℂ ↦ s / 2) (continuousAt_id.div_const 2)
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hdenom : Tendsto (fun s : ℂ ↦ ((discr K).natAbs : ℂ) ^ (s / 2) *
      ((s * Gammaℝ s) ^ r₁ * (s * Gammaℂ s) ^ r₂)) (𝓝[≠] 0)
      (𝓝 ((2 : ℂ) ^ r₁ * (2 : ℂ) ^ r₂)) := by
    simpa only [one_mul] using
      hD0.mul ((Gammaℝ_residue_zero.pow r₁).mul (Gammaℂ_residue_zero.pow r₂))
  have hq := P.Λ_residue_zero.div hdenom h2_ne
  rw [hf₀_C] at hq; refine hq.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)),
    self_mem_nhdsWithin] with s hball (hs0 : s ≠ 0)
  rw [Metric.mem_ball, dist_zero_right] at hball
  have hre : |s.re| < 1 / 2 := (Complex.abs_re_le_norm s).trans_lt hball
  have hΓ : ∀ m : ℕ, s ≠ -(m : ℂ) := fun m hm ↦ by
    rcases m with _ | m
    · exact hs0 (by simpa using hm)
    · have h := congrArg Complex.re hm; simp at h; linarith [neg_abs_le s.re]
  have hΛ : P.Λ s = ((discr K).natAbs : ℂ) ^ (s / 2) * Gammaℝ s ^ r₁ * Gammaℂ s ^ r₂ *
      dedekindZetaC K s := by
    simpa [P, ← rayClassLFunctionData_completed] using rayClass_one_completed_eq K hs0
      (fun h ↦ by simp [h] at hre; norm_num at hre) hΓ
  dsimp only [Pi.div_apply]
  rw [smul_eq_mul, hΛ, show (s * Gammaℝ s) ^ r₁ * (s * Gammaℂ s) ^ r₂ =
      s ^ r * s * (Gammaℝ s ^ r₁ * Gammaℂ s ^ r₂) by
    rw [mul_pow, mul_pow, ← pow_succ, Nat.sub_add_cancel (one_le_nrReal_add_nrComplex K),
      pow_add]; ring]
  have hDp : ((discr K).natAbs : ℂ) ^ (s / 2) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hD_ne)
  field_simp [hs0, pow_ne_zero r hs0, hDp,
    pow_ne_zero r₁ (gammaR_ne_zero hΓ), pow_ne_zero r₂ (gammaC_ne_zero hΓ)]

/-- Leading Taylor coefficient at `s = 0` (`\label{Laurent_0}`): `ζ_K^{(r)}(0) / r! = C_K`. -/
theorem iteratedDeriv_dedekindZetaC_zero_div_factorial :
    iteratedDeriv (nrRealPlaces K + nrComplexPlaces K - 1) (dedekindZetaC K) 0 /
        ((nrRealPlaces K + nrComplexPlaces K - 1).factorial : ℂ) =
      (zetaZeroLeadCoeff K : ℂ) := by
  set r := nrRealPlaces K + nrComplexPlaces K - 1
  obtain ⟨g, hg, _, hfg⟩ := (analyticOnNhd_dedekindZetaC_compl_one 0
    zero_ne_one).analyticOrderAt_eq_natCast.mp (analyticOrderAt_dedekindZetaC_zero K)
  have hlim1 : Tendsto (fun s : ℂ ↦ dedekindZetaC K s / s ^ r) (𝓝[≠] 0) (𝓝 (g 0)) :=
    (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' (by
      filter_upwards [nhdsWithin_le_nhds hfg, self_mem_nhdsWithin] with s hs hs0
      simp only [sub_zero, smul_eq_mul] at hs; rw [hs, mul_div_cancel_left₀ _ (pow_ne_zero r hs0)])
  rw [Filter.EventuallyEq.iteratedDeriv_eq (n := r) hfg,
    TauCeti.iteratedDeriv_pow_sub_smul_self (n := r) (a := (0 : ℂ)) hg.contDiffAt, nsmul_eq_mul,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr r.factorial_ne_zero),
    tendsto_nhds_unique hlim1 (tendsto_dedekindZetaC_div_pow_zero K)]

private lemma analyticOrderAt_dedekindZetaC_neg_int {m : ℕ} (hm : 1 ≤ m) :
    analyticOrderAt (dedekindZetaC K) (-(m : ℂ)) =
      (((if Even m then nrRealPlaces K else 0) + nrComplexPlaces K : ℕ) : ℕ∞) := by
  classical
  set s : ℂ := -(m : ℂ)
  have h1s : 1 < (1 - s).re := by
    have : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
    simp only [s, sub_re, one_re, neg_re, natCast_re]; linarith
  have hcomp_ne : (rayClassLFunctionData (1 : PrimitiveRayClassCharacter K)).completed s ≠ 0 := by
    have hΓ1 : ∀ n : ℕ, 1 - s ≠ -(n : ℂ) := fun n hn ↦ by
      have := congrArg Complex.re hn; simp only [neg_re, natCast_re] at this
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hΩ : completedDedekindZeta K (1 - s) ≠ 0 := by
      rw [completedDedekindZeta_def, rayClass_one_completed_eq K
        (fun h ↦ by simp [h] at h1s; linarith) (fun h ↦ by simp [h] at h1s) hΓ1,
        dedekindZetaC_eq_dedekindZeta h1s]
      exact mul_ne_zero (zpow_ne_zero _ two_ne_zero) (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr (discr_natAbs_pos K).ne')))
        (pow_ne_zero _ (gammaR_ne_zero hΓ1))) (pow_ne_zero _ (gammaC_ne_zero hΓ1)))
        (TauCeti.dedekindZeta_ne_zero_of_one_lt_re h1s))
    rw [completedDedekindZeta_one_sub, completedDedekindZeta_def] at hΩ
    exact right_ne_zero_of_mul hΩ
  have hord := HasMeromorphicContinuation.analyticOrderAt_lFunction_of_completed_ne_zero
    (rayClassLFunctionData_hasMeromorphicContinuation (1 : PrimitiveRayClassCharacter K))
    (by simp [s, show m ≠ 0 by omega, show (-(m : ℂ)) ≠ 1 from fun h ↦ by
      have := congrArg Complex.re h; simp at this; linarith]) hcomp_ne
  rw [rayClass_one_lFunction_eq, (rayClassLFunctionData _).analyticOrderAt_invGammaFactor_eq_count,
    rayClassLFunctionData_gammaR, rayClassLFunctionData_gammaC,
    PrimitiveRayClassCharacter.conductor_one, Modulus.one_infinitePart, Finset.card_empty,
    Nat.sub_zero, Multiset.replicate_zero, add_zero, countP_replicate_zero, countP_replicate_zero,
    ite_eq_left (⟨m, by simp [s]⟩ : ∃ n : ℕ, s + 0 = -(n : ℂ))] at hord
  have hR : (∃ n : ℕ, s + 0 = -(2 * (n : ℂ))) ↔ Even m :=
    ⟨fun ⟨n, hn⟩ ↦ ⟨n, by
      have h : (m : ℝ) = 2 * (n : ℝ) := by
        have := congrArg Complex.re hn; simp [s] at this; linarith
      have : m = 2 * n := by exact_mod_cast h
      omega⟩, fun ⟨n, hmn⟩ ↦ ⟨n, by simp [s, hmn]; ring⟩⟩
  by_cases hE : Even m
  · rw [ite_eq_left (hR.mpr hE)] at hord; rwa [ite_eq_left hE]
  · rw [ite_eq_right (mt hR.mp hE)] at hord; rwa [ite_eq_right hE]

/-- At negative odd integers `-(2j - 1)` (`1 ≤ j`), `ζ_K` vanishes to order `r₂`. -/
theorem iteratedDeriv_dedekindZetaC_neg_odd_eq_zero {j : ℕ} (hj : 1 ≤ j) {m : ℕ}
    (hm : m < nrComplexPlaces K) :
    iteratedDeriv m (dedekindZetaC K) (-(2 * (j : ℂ) - 1)) = 0 := by
  rw [show -(2 * (j : ℂ) - 1) = -((2 * j - 1 : ℕ) : ℂ) by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * j)]; push_cast; ring]
  have hord := analyticOrderAt_dedekindZetaC_neg_int K (m := 2 * j - 1) (by omega)
  simp only [ite_eq_right (show ¬ Even (2 * j - 1) by rintro ⟨n, hn⟩; omega), zero_add] at hord
  exact (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero
    (analyticOnNhd_dedekindZetaC_compl_one (K := K) _ fun h ↦ by
      have := congrArg Complex.re h; simp at this; linarith)).mp (le_of_eq hord.symm) m hm

/-- For a totally real number field `K` and `1 ≤ k`, `ζ_K(1 - 2k) ≠ 0`. -/
theorem dedekindZetaC_one_sub_two_mul_ne_zero [NumberField.IsTotallyReal K] {k : ℕ} (hk : 1 ≤ k) :
    dedekindZetaC K (1 - 2 * (k : ℂ)) ≠ 0 := by
  rw [show 1 - 2 * (k : ℂ) = -((2 * k - 1 : ℕ) : ℂ) by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * k)]; push_cast; ring]
  have hord := analyticOrderAt_dedekindZetaC_neg_int K (m := 2 * k - 1) (by omega)
  rw [ite_eq_right (show ¬ Even (2 * k - 1) by rintro ⟨n, hn⟩; omega), zero_add,
    NumberField.IsTotallyReal.nrComplexPlaces_eq_zero K] at hord
  exact (analyticOnNhd_dedekindZetaC_compl_one (K := K) _ fun h ↦ by
    have := congrArg Complex.re h; simp at this; linarith).analyticOrderAt_eq_zero.mp
    (by simpa using hord)

/-- At negative even integers `-2j` (`1 ≤ j`), `ζ_K` vanishes to order `r₁ + r₂`. -/
theorem iteratedDeriv_dedekindZetaC_neg_even_eq_zero {j : ℕ} (hj : 1 ≤ j) {m : ℕ}
    (hm : m < nrRealPlaces K + nrComplexPlaces K) :
    iteratedDeriv m (dedekindZetaC K) (-2 * (j : ℂ)) = 0 := by
  rw [show -2 * (j : ℂ) = -((2 * j : ℕ) : ℂ) by push_cast; ring]
  have hord := analyticOrderAt_dedekindZetaC_neg_int K (m := 2 * j) (by omega)
  have hev : Even (2 * j) := ⟨j, by omega⟩
  rw [ite_eq_left hev] at hord
  exact (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero
    (analyticOnNhd_dedekindZetaC_compl_one (K := K) _ fun h ↦ by
      have := congrArg Complex.re h; simp at this; linarith)).mp (le_of_eq hord.symm) m hm

end NumberFieldTools

/-- Over `ℚ`, `dedekindZetaC ℚ` agrees with `riemannZeta` away from `s = 1`. -/
theorem dedekindZetaC_rat_eq_riemannZeta {s : ℂ} (hs : s ≠ 1) :
    dedekindZetaC ℚ s = riemannZeta s := TauCeti.LFunctions.dedekindZetaC_rat_eq_riemannZeta hs

/-- Over `ℚ`, the class-number residue is `H_ℚ = 1`. -/
theorem dedekindZeta_residue_rat : NumberField.dedekindZeta_residue ℚ = 1 := by
  rw [dedekindZeta_residue_def, nrRealPlaces_eq_one_of_finrank_eq_one (Module.finrank_self ℚ),
    nrComplexPlaces_eq_zero_of_finrank_eq_one (Module.finrank_self ℚ),
    Units.torsionOrder_eq_two_of_odd_finrank (by simp), Rat.classNumber_eq,
    Rat.numberField_discr, Units.regulator_rat_eq_one]; norm_num

/-- Over `ℚ`, the leading Taylor coefficient at `s = 0` is `C_ℚ = -1 / 2`. -/
theorem zetaZeroLeadCoeff_rat : zetaZeroLeadCoeff ℚ = -1 / 2 := by
  rw [zetaZeroLeadCoeff_def, Units.torsionOrder_eq_two_of_odd_finrank (by simp),
    Rat.classNumber_eq, Units.regulator_rat_eq_one]; norm_num

/-- Over `ℚ`, the Euler–Kronecker constant equals the Euler–Mascheroni constant `γ`. -/
theorem zetaEulerConst_rat : zetaEulerConst ℚ = (Real.eulerMascheroniConstant : ℂ) :=
  tendsto_nhds_unique (tendsto_dedekindZetaC_sub_div ℚ) (tendsto_riemannZeta_sub_one_div.congr' (by
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [dedekindZetaC_rat_eq_riemannZeta hs, dedekindZeta_residue_rat, Complex.ofReal_one,
      one_div]))

/-- Over `ℚ`, `ζ_ℚ'(0) = -1 / 2 * log (2π)`. -/
theorem deriv_dedekindZetaC_rat_zero :
    deriv (dedekindZetaC ℚ) 0 = -1 / 2 * Real.log (2 * Real.pi) := by
  rw [(Filter.eventuallyEq_of_mem (isOpen_compl_singleton.mem_nhds zero_ne_one)
      fun _ hs ↦ dedekindZetaC_rat_eq_riemannZeta hs).deriv_eq, deriv_riemannZeta_zero,
    show Complex.log (2 * (Real.pi : ℂ)) = (Real.log (2 * Real.pi) : ℂ) by
      rw [show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_log (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]]; ring

section LambdaProdTools
variable (K : Type*) [Field K] [NumberField K]

/-- Normalized product `Λ_{K, k}(s) = Γ(s)^d ζ_K(s) ζ_K(s + 2k + 1) ((2π)^d / D)^{-s}` in global
meromorphic normal form (`\label{Lamda_F_k}`, Lemma 3.2). -/
def lambdaProd (k : ℤ) : ℂ → ℂ := toMeromorphicNFOn
  (fun s ↦ Complex.Gamma s ^ Module.finrank ℚ K * dedekindZetaC K s *
    dedekindZetaC K (s + 2 * (k : ℂ) + 1) *
    (((2 * Real.pi) ^ Module.finrank ℚ K / ((NumberField.discr K).natAbs : ℝ) : ℝ) : ℂ) ^ (-s))
  Set.univ

/-- Definitional unfolding of `lambdaProd`. -/
theorem lambdaProd_def (k : ℤ) : lambdaProd K k = toMeromorphicNFOn
    (fun s ↦ Complex.Gamma s ^ Module.finrank ℚ K * dedekindZetaC K s *
      dedekindZetaC K (s + 2 * (k : ℂ) + 1) *
      (((2 * Real.pi) ^ Module.finrank ℚ K / ((NumberField.discr K).natAbs : ℝ) : ℝ) : ℂ) ^ (-s))
    Set.univ := by rfl

private lemma analyticAt_lambdaProd_exp (s : ℂ) :
    AnalyticAt ℂ (fun z : ℂ ↦
      (((2 * Real.pi) ^ Module.finrank ℚ K / ((discr K).natAbs : ℝ) : ℝ) : ℂ) ^ (-z)) s :=
  analyticAt_const.cpow analyticAt_id.neg
    (Or.inl (by rw [Complex.ofReal_re]; have := discr_natAbs_pos K; positivity))

private lemma meromorphic_lambdaProd_raw (k : ℤ) :
    Meromorphic (fun s : ℂ ↦ Complex.Gamma s ^ Module.finrank ℚ K * dedekindZetaC K s *
      dedekindZetaC K (s + 2 * (k : ℂ) + 1) *
      (((2 * Real.pi) ^ Module.finrank ℚ K / ((discr K).natAbs : ℝ) : ℝ) : ℂ) ^ (-s)) := fun s ↦
  ((((MeromorphicNFOn.Gamma (Set.mem_univ s)).meromorphicAt.pow _).mul
    (meromorphic_dedekindZetaC K s)).mul
    ((meromorphic_dedekindZetaC K _).comp_analyticAt
      ((analyticAt_id.add analyticAt_const).add analyticAt_const))).mul
    (analyticAt_lambdaProd_exp K s).meromorphicAt

/-- `lambdaProd K k` is in global meromorphic normal form on `ℂ`. -/
theorem meromorphicNFOn_lambdaProd (k : ℤ) :
    MeromorphicNFOn (lambdaProd K k) Set.univ := meromorphicNFOn_toMeromorphicNFOn _ _

/-- Evaluation of `lambdaProd K k s` away from `s = 1`, `s + 2k + 1 = 1`, and `Γ`-poles. -/
theorem lambdaProd_eq_of_ne_poles (k : ℤ) {s : ℂ} (hs1 : s ≠ 1) (hs2 : s + 2 * (k : ℂ) + 1 ≠ 1)
    (hΓ : ∀ m : ℕ, s ≠ -(m : ℂ)) :
    lambdaProd K k s =
      Complex.Gamma s ^ Module.finrank ℚ K * dedekindZetaC K s *
        dedekindZetaC K (s + 2 * (k : ℂ) + 1) *
        (((2 * Real.pi) ^ Module.finrank ℚ K / ((NumberField.discr K).natAbs : ℝ) : ℝ) : ℂ) ^
          (-s) :=
  TauCeti.toMeromorphicNFOn_apply_of_analyticAt (meromorphic_lambdaProd_raw K k)
    (((((Complex.analyticAt_Gamma hΓ).pow _).mul (analyticOnNhd_dedekindZetaC_compl_one s hs1)).mul
      (AnalyticAt.comp (f := fun z : ℂ ↦ z + 2 * (k : ℂ) + 1) (g := dedekindZetaC K)
        (analyticOnNhd_dedekindZetaC_compl_one _ hs2)
        ((analyticAt_id.add analyticAt_const).add analyticAt_const))).mul
      (analyticAt_lambdaProd_exp K s))

private lemma lambdaProd_functional_equation_of_im_ne_zero (k : ℤ) {s : ℂ} (him : s.im ≠ 0) :
    lambdaProd K k s =
      (-1 : ℂ) ^ (k * (nrRealPlaces K : ℤ) + nrComplexPlaces K) *
        lambdaProd K k (-s - 2 * (k : ℂ)) := by
  set r₁ := nrRealPlaces K; set r₂ := nrComplexPlaces K; set d := Module.finrank ℚ K
  set Λ := (rayClassLFunctionData (1 : PrimitiveRayClassCharacter K)).completed
  set w := -s - 2 * (k : ℂ); set u := s + 2 * (k : ℂ) + 1
  have hne (z : ℂ) (hz : z.im ≠ 0) (x : ℝ) : z ≠ (x : ℂ) := fun h ↦ hz (by rw [h, ofReal_im])
  have hΓ (z : ℂ) (hz : z.im ≠ 0) (m : ℕ) : z ≠ -(m : ℂ) := by simpa using hne z hz (-m)
  have hGR_ne (z : ℂ) (hz : z.im ≠ 0) : Gammaℝ z ≠ 0 := gammaR_ne_zero (hΓ z hz)
  have hGC_ne (z : ℂ) (hz : z.im ≠ 0) : Gammaℂ z ≠ 0 := gammaC_ne_zero (hΓ z hz)
  have hD_ne : ((discr K).natAbs : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (discr_natAbs_pos K).ne'
  have h2pi_ne : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hwim : w.im ≠ 0 := by simp [w, him]
  have huim : u.im ≠ 0 := by simp [u, him]
  have h1sim : (1 - s).im ≠ 0 := by simp [him]
  have hΛ_sym (z : ℂ) : Λ (1 - z) = Λ z := mul_left_cancel₀ (zpow_ne_zero _ two_ne_zero)
    (by simpa only [completedDedekindZeta_def] using completedDedekindZeta_one_sub K z)
  have hζ (z : ℂ) (hz : z.im ≠ 0) : dedekindZetaC K z =
      Λ z / (((discr K).natAbs : ℂ) ^ (z / 2) * Gammaℝ z ^ r₁ * Gammaℂ z ^ r₂) :=
    (eq_div_iff (mul_ne_zero (mul_ne_zero (cpow_ne_zero_iff.mpr (Or.inl hD_ne))
      (pow_ne_zero _ (hGR_ne z hz))) (pow_ne_zero _ (hGC_ne z hz)))).mpr
      (by rw [mul_comm]; exact (rayClass_one_completed_eq K (hne z hz 0) (hne z hz 1)
        (hΓ z hz)).symm)
  have hlam (z : ℂ) (hz : z.im ≠ 0) : lambdaProd K k z =
      (2 : ℂ) ^ (-(d : ℤ)) * Gammaℂ z ^ d * dedekindZetaC K z *
        dedekindZetaC K (z + 2 * (k : ℂ) + 1) * ((discr K).natAbs : ℂ) ^ z := by
    have h2 : (2 : ℂ) ^ (-(d : ℤ)) * (2 : ℂ) ^ d = 1 := by
      rw [← zpow_natCast, ← zpow_add₀ two_ne_zero, neg_add_cancel, zpow_zero]
    have hpow : (((2 * Real.pi) ^ d / ((discr K).natAbs : ℝ) : ℝ) : ℂ) ^ (-z) =
        ((2 * (Real.pi : ℂ)) ^ (-z)) ^ d * ((discr K).natAbs : ℂ) ^ z := by
      rw [ofReal_div_cpow (by positivity) (discr_natAbs_pos K), neg_neg, Complex.ofReal_pow,
        TauCeti.ofReal_pow_cpow (by positivity), ← cpow_nat_mul]; push_cast; rfl
    rw [lambdaProd_eq_of_ne_poles K k (hne z hz 1) (hne _ (by simp [hz]) 1) (hΓ z hz),
      show Module.finrank ℚ K = d from rfl, hpow, Gammaℂ_def, mul_pow, mul_pow]
    linear_combination -(((2 * (Real.pi : ℂ)) ^ (-z)) ^ d * Complex.Gamma z ^ d *
      dedekindZetaC K z * dedekindZetaC K (z + 2 * (k : ℂ) + 1) * ((discr K).natAbs : ℂ) ^ z) * h2
  have hGR : Gammaℂ s / (Gammaℝ s * Gammaℝ u) =
      (-1 : ℂ) ^ k * (Gammaℂ w / (Gammaℝ w * Gammaℝ (1 - s))) := by
    have h1 := Gammaℝ_div_Gammaℝ_one_sub (s := s) fun n ↦ by simpa using hne s him (-(2 * n + 1))
    have h2 := Gammaℝ_div_Gammaℝ_one_sub (s := w) fun n ↦ by simpa using hne w hwim (-(2 * n + 1))
    have hcos_k : Complex.cos (Real.pi * s / 2 + (k : ℂ) * Real.pi) =
        (-1 : ℂ) ^ k * Complex.cos (Real.pi * s / 2) := by
      have hc := Complex.cos_antiperiodic.add_int_mul_eq k (x := Real.pi * s / 2)
      rwa [show ((k.negOnePow : ℤ) : ℂ) = (-1 : ℂ) ^ k by
        rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · rw [Int.negOnePow_even _ ⟨m, rfl⟩, ← two_mul, zpow_mul]; norm_num
        · rw [Int.negOnePow_odd _ ⟨m, rfl⟩, zpow_add₀ (by norm_num), zpow_mul]; norm_num] at hc
    have hcos_ne : Complex.cos (Real.pi * s / 2) ≠ 0 := by
      rw [Ne, Complex.cos_eq_zero_iff]; rintro ⟨n, hn⟩
      have h := congrArg Complex.im hn; simp [div_ofNat_im] at h
      exact him (by nlinarith [Real.pi_pos])
    rw [show 1 - w = u by simp [w, u]; ring,
      show Real.pi * w / 2 = -(Real.pi * s / 2 + (k : ℂ) * Real.pi) by simp [w]; ring,
      Complex.cos_neg, hcos_k, div_eq_iff (hGR_ne u huim)] at h2
    rw [div_eq_iff (hGR_ne _ h1sim)] at h1
    rw [(eq_div_iff (mul_ne_zero (hGR_ne _ h1sim) hcos_ne)).mpr (by linear_combination -h1 :
          Gammaℂ s * (Gammaℝ (1 - s) * Complex.cos (Real.pi * s / 2)) = Gammaℝ s),
      (eq_div_iff (mul_ne_zero (hGR_ne u huim) (mul_ne_zero (zpow_ne_zero _ (by norm_num))
          hcos_ne))).mpr (by linear_combination -h2 :
          Gammaℂ w * (Gammaℝ u * ((-1 : ℂ) ^ k * Complex.cos (Real.pi * s / 2))) = Gammaℝ w)]
    field_simp [hGR_ne s him, hGR_ne u huim, hGR_ne w hwim, hGR_ne _ h1sim, hcos_ne,
      zpow_ne_zero k (by norm_num : (-1 : ℂ) ≠ 0)]
  have hGC : Gammaℂ s / Gammaℂ u = (-1 : ℂ) * (Gammaℂ w / Gammaℂ (1 - s)) := by
    have h1 := Complex.Gamma_mul_Gamma_one_sub u
    rw [show 1 - u = w by simp [u, w]; ring,
      show Real.pi * u = (Real.pi * s + (k : ℂ) * (2 * Real.pi)) + Real.pi by simp [u]; ring,
      Complex.sin_add_pi, Complex.sin_add_int_mul_two_pi, div_neg,
      ← Complex.Gamma_mul_Gamma_one_sub s] at h1
    have hp : (2 * (Real.pi : ℂ)) ^ (-u) * (2 * (Real.pi : ℂ)) ^ (-w) =
        (2 * (Real.pi : ℂ)) ^ (-(1 - s)) * (2 * (Real.pi : ℂ)) ^ (-s) := by
      simp_rw [← cpow_add _ _ h2pi_ne]; congr 1; simp [u, w]; ring
    have hprod : Gammaℂ u * Gammaℂ w = -Gammaℂ (1 - s) * Gammaℂ s := by
      rw [Gammaℂ_def, Gammaℂ_def, Gammaℂ_def, Gammaℂ_def]
      linear_combination 4 * (2 * (Real.pi : ℂ)) ^ (-(1 - s)) * (2 * (Real.pi : ℂ)) ^ (-s) * h1 +
        4 * Complex.Gamma u * Complex.Gamma w * hp
    rw [div_eq_iff (hGC_ne u huim), neg_one_mul, neg_mul, div_mul_eq_mul_div, ← neg_div,
      eq_div_iff (hGC_ne _ h1sim)]; linear_combination hprod
  have hD_id : ((discr K).natAbs : ℂ) ^ s / (((discr K).natAbs : ℂ) ^ (s / 2) *
        ((discr K).natAbs : ℂ) ^ (u / 2)) = ((discr K).natAbs : ℂ) ^ w /
        (((discr K).natAbs : ℂ) ^ (w / 2) * ((discr K).natAbs : ℂ) ^ ((1 - s) / 2)) := by
    simp_rw [← cpow_add _ _ hD_ne, ← cpow_sub _ _ hD_ne]; congr 1; simp [u, w]; ring
  have hGd (z : ℂ) : Gammaℂ z ^ d = Gammaℂ z ^ r₁ * Gammaℂ z ^ r₂ * Gammaℂ z ^ r₂ := by
    rw [show d = r₁ + 2 * r₂ from (nrReal_add_two_nrComplex K).symm, pow_add, two_mul, pow_add]
    ring
  have hsign : ((-1 : ℂ) ^ k) ^ r₁ * (-1 : ℂ) ^ r₂ = (-1 : ℂ) ^ (k * (r₁ : ℤ) + r₂) := by
    rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_mul, zpow_natCast, zpow_natCast]
  rw [hlam s him, hlam w hwim, show w + 2 * (k : ℂ) + 1 = 1 - s by simp [w]; ring,
    show s + 2 * (k : ℂ) + 1 = u from rfl, hζ s him, hζ u huim, hζ w hwim, hζ (1 - s) h1sim,
    hΛ_sym s, show Λ w = Λ u by rw [← hΛ_sym u]; congr 1; simp [u, w]; ring, hGd s, hGd w]
  have hcomb (c₁ c₂ g₁ d₁ d₂ r₁' r₂' c₂' l₁ l₂ p : ℂ) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
      (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0) (hr₁ : r₁' ≠ 0) (hr₂ : r₂' ≠ 0) :
      p * (g₁ * c₁ * c₁) * (l₁ / (d₁ * r₁' * c₁)) * (l₂ / (d₂ * r₂' * c₂)) * c₂' =
        p * (l₁ * l₂) * (g₁ / (r₁' * r₂')) * (c₁ / c₂) * (c₂' / (d₁ * d₂)) := by
    field_simp [hc₁, hc₂, hd₁, hd₂, hr₁, hr₂]
  have hGRp : Gammaℂ s ^ r₁ / (Gammaℝ s ^ r₁ * Gammaℝ u ^ r₁) =
      ((-1 : ℂ) ^ k) ^ r₁ * (Gammaℂ w ^ r₁ / (Gammaℝ w ^ r₁ * Gammaℝ (1 - s) ^ r₁)) := by
    simpa only [div_pow, mul_pow] using congrArg (· ^ r₁) hGR
  have hGCp : Gammaℂ s ^ r₂ / Gammaℂ u ^ r₂ =
      (-1 : ℂ) ^ r₂ * (Gammaℂ w ^ r₂ / Gammaℂ (1 - s) ^ r₂) := by
    simpa only [div_pow, mul_pow] using congrArg (· ^ r₂) hGC
  rw [hcomb (Gammaℂ s ^ r₂) _ _ _ _ _ _ _ _ _ _ (pow_ne_zero _ (hGC_ne s him))
      (pow_ne_zero _ (hGC_ne u huim)) (cpow_ne_zero_iff.mpr (Or.inl hD_ne))
      (cpow_ne_zero_iff.mpr (Or.inl hD_ne)) (pow_ne_zero _ (hGR_ne s him))
      (pow_ne_zero _ (hGR_ne u huim)),
    hcomb (Gammaℂ w ^ r₂) _ _ _ _ _ _ _ _ _ _ (pow_ne_zero _ (hGC_ne w hwim))
      (pow_ne_zero _ (hGC_ne _ h1sim)) (cpow_ne_zero_iff.mpr (Or.inl hD_ne))
      (cpow_ne_zero_iff.mpr (Or.inl hD_ne)) (pow_ne_zero _ (hGR_ne w hwim))
      (pow_ne_zero _ (hGR_ne _ h1sim)),
    hGRp, hGCp, hD_id, ← hsign]; ring

/-- **Lemma 3.2 (Functional equation)**: `Λ_{K, k}(s) = (-1)^{k r₁ + r₂} Λ_{K, k}(-s - 2k)`. -/
theorem lambdaProd_functional_equation (k : ℤ) (s : ℂ) :
    lambdaProd K k s =
      (-1 : ℂ) ^ (k * (nrRealPlaces K : ℤ) + nrComplexPlaces K) *
        lambdaProd K k (-s - 2 * (k : ℂ)) := by
  let g : ℂ → ℂ := fun z ↦ (-1 : ℂ) ^ (k * (nrRealPlaces K : ℤ) + nrComplexPlaces K) *
    lambdaProd K k (-z - 2 * (k : ℂ))
  have hnf1 := meromorphicNFOn_lambdaProd K k
  have hnf2 : MeromorphicNFOn g Set.univ := fun z _ ↦ by
    have haff : AnalyticAt ℂ (fun w : ℂ ↦ -w - 2 * (k : ℂ)) z :=
      analyticAt_id.neg.sub analyticAt_const
    have hderiv : deriv (fun w : ℂ ↦ -w - 2 * (k : ℂ)) z ≠ 0 := by
      rw [(by simpa using (hasDerivAt_id z).neg.sub_const (2 * (k : ℂ)) :
        HasDerivAt (fun w : ℂ ↦ -w - 2 * (k : ℂ)) (-1) z).deriv]; norm_num
    refine (meromorphicNFAt_const_smul_iff_meromorphicNFAt (zpow_ne_zero _ (by norm_num))).mpr ?_
    rcases (meromorphicNFAt_iff_analyticAt_or).mp (hnf1 (Set.mem_univ _)) with ha | ⟨hm, hlt, hval⟩
    · exact (meromorphicNFAt_iff_analyticAt_or).mpr (Or.inl (ha.comp haff))
    · refine (meromorphicNFAt_iff_analyticAt_or).mpr
        (Or.inr ⟨hm.comp_analyticAt (g := fun w : ℂ ↦ -w - 2 * (k : ℂ)) haff, ?_, hval⟩)
      change meromorphicOrderAt (lambdaProd K k ∘ fun w : ℂ ↦ -w - 2 * (k : ℂ)) z < 0
      rwa [meromorphicOrderAt_comp_of_deriv_ne_zero haff hderiv]
  exact hnf1.eqOn_of_isPreconnected hnf2 isPreconnected_univ (Set.mem_univ Complex.I)
    (Filter.EventuallyEq.filter_mono (Filter.eventuallyEq_of_mem
      ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds
        (by simp : (0 : ℝ) < Complex.I.im))
      fun _ hw ↦ lambdaProd_functional_equation_of_im_ne_zero K k hw.ne') nhdsWithin_le_nhds)
    (Set.mem_univ s)

/-- `lambdaProd K k` is analytic at every non-integer `s : ℂ`. -/
theorem analyticAt_lambdaProd_of_not_int (k : ℤ) {s : ℂ} (hs : ∀ n : ℤ, s ≠ (n : ℂ)) :
    AnalyticAt ℂ (lambdaProd K k) s := by
  have ha : AnalyticAt ℂ (fun z : ℂ ↦ Complex.Gamma z ^ Module.finrank ℚ K * dedekindZetaC K z *
      dedekindZetaC K (z + 2 * (k : ℂ) + 1) *
      (((2 * Real.pi) ^ Module.finrank ℚ K / ((discr K).natAbs : ℝ) : ℝ) : ℂ) ^ (-z)) s :=
    ((((Complex.analyticAt_Gamma fun m ↦ by simpa using hs (-m)).pow _).mul
      (analyticOnNhd_dedekindZetaC_compl_one (K := K) s (by simpa using hs 1))).mul
      (AnalyticAt.comp (f := fun z : ℂ ↦ z + 2 * (k : ℂ) + 1) (g := dedekindZetaC K)
        (analyticOnNhd_dedekindZetaC_compl_one (K := K) _ fun (h : s + 2 * (k : ℂ) + 1 = 1) ↦
          hs (-2 * k) (by push_cast; linear_combination h))
        ((analyticAt_id.add analyticAt_const).add analyticAt_const))).mul
      (analyticAt_lambdaProd_exp K s)
  exact ha.congr (((meromorphicNFOn_lambdaProd K k
    (Set.mem_univ s)).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds ha.meromorphicNFAt).mp
    ((meromorphic_lambdaProd_raw K k).meromorphicOn.toMeromorphicNFOn_eq_self_on_nhdsNE
      (Set.mem_univ s))).symm

private lemma nsmul_coe_withTop (a : ℕ) (b : ℤ) :
    a • (b : WithTop ℤ) = (((a : ℤ) * b : ℤ) : WithTop ℤ) := by
  induction a with
  | zero => simp
  | succ a ih => rw [succ_nsmul, ih, ← WithTop.coe_add]; congr 1; push_cast; ring

/-- Exact meromorphic order formula for `lambdaProd K k` at any `s : ℂ`. -/
theorem meromorphicOrderAt_lambdaProd (k : ℤ) (s : ℂ) :
    meromorphicOrderAt (lambdaProd K k) s =
      (Module.finrank ℚ K : ℕ) • meromorphicOrderAt Complex.Gamma s +
        meromorphicOrderAt (dedekindZetaC K) s +
        meromorphicOrderAt (dedekindZetaC K) (s + 2 * (k : ℂ) + 1) := by
  have hD := discr_natAbs_pos K
  have hG : MeromorphicAt (Complex.Gamma ^ Module.finrank ℚ K) s :=
    (MeromorphicNFOn.Gamma (Set.mem_univ s)).meromorphicAt.pow _
  have hζ1 : MeromorphicAt (dedekindZetaC K) s := meromorphic_dedekindZetaC K s
  have hζ2 : MeromorphicAt (dedekindZetaC K ∘ (· + (2 * (k : ℂ) + 1))) s :=
    (meromorphic_dedekindZetaC K _).comp_analyticAt (analyticAt_id.add analyticAt_const)
  rw [lambdaProd_def,
    meromorphicOrderAt_toMeromorphicNFOn (meromorphic_lambdaProd_raw K k).meromorphicOn
      (Set.mem_univ s),
    show (fun z : ℂ ↦ Complex.Gamma z ^ Module.finrank ℚ K * dedekindZetaC K z *
        dedekindZetaC K (z + 2 * (k : ℂ) + 1) *
        (((2 * Real.pi) ^ Module.finrank ℚ K / ((discr K).natAbs : ℝ) : ℝ) : ℂ) ^ (-z)) =
      (fun z : ℂ ↦ (((2 * Real.pi) ^ Module.finrank ℚ K / ((discr K).natAbs : ℝ) : ℝ) : ℂ) ^ (-z)) *
        ((Complex.Gamma ^ Module.finrank ℚ K * dedekindZetaC K) *
          (dedekindZetaC K ∘ (· + (2 * (k : ℂ) + 1)))) by
      ext z; simp only [Pi.mul_apply, Pi.pow_apply, Function.comp_apply, add_assoc]; ring,
    meromorphicOrderAt_mul_of_ne_zero (analyticAt_lambdaProd_exp K s)
      (cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr (by positivity)))),
    meromorphicOrderAt_mul (hG.mul hζ1) hζ2, meromorphicOrderAt_mul hG hζ1,
    meromorphicOrderAt_pow (MeromorphicNFOn.Gamma (Set.mem_univ s)).meromorphicAt,
    meromorphicOrderAt_comp_add_const_eq_meromorphicOrderAt, ← add_assoc]
  congr 2
  by_cases hneg : ∃ m : ℕ, s = -(m : ℂ)
  · rcases hneg with ⟨m, rfl⟩
    rw [Complex.meromorphicOrderAt_Gamma_neg_nat m,
      show (-1 : WithTop ℤ) = ((-1 : ℤ) : WithTop ℤ) from rfl, nsmul_coe_withTop,
      ← WithTop.coe_natCast, ← WithTop.coe_mul]
  · push Not at hneg
    rw [Complex.meromorphicOrderAt_Gamma_of_ne_neg_nat hneg,
      show (0 : WithTop ℤ) = ((0 : ℤ) : WithTop ℤ) from rfl, nsmul_coe_withTop,
      ← WithTop.coe_natCast, ← WithTop.coe_mul]

/-- **Integer polar-order classification for `lambdaProd K k`** (Section 4, Cases I–III). -/
theorem meromorphicOrderAt_lambdaProd_int (k n : ℤ) :
    meromorphicOrderAt (lambdaProd K k) (n : ℂ) =
      ((-(if n ≤ 0 then (Module.finrank ℚ K : ℤ) else 0) +
        (if n = 1 then (-1 : ℤ)
          else if n = 0 then (nrRealPlaces K + nrComplexPlaces K - 1 : ℕ)
          else if n < 0 then
            (((if Even (-n).toNat then nrRealPlaces K else 0) + nrComplexPlaces K : ℕ) : ℤ)
          else 0) +
        (if n + 2 * k + 1 = 1 then (-1 : ℤ)
          else if n + 2 * k + 1 = 0 then (nrRealPlaces K + nrComplexPlaces K - 1 : ℕ)
          else if n + 2 * k + 1 < 0 then
            (((if Even (-(n + 2 * k + 1)).toNat then nrRealPlaces K else 0) +
              nrComplexPlaces K : ℕ) : ℤ)
          else 0) : ℤ) : WithTop ℤ) := by
  have hζ (m : ℤ) : meromorphicOrderAt (dedekindZetaC K) (m : ℂ) =
      ((if m = 1 then (-1 : ℤ)
        else if m = 0 then (nrRealPlaces K + nrComplexPlaces K - 1 : ℕ)
        else if m < 0 then
          (((if Even (-m).toNat then nrRealPlaces K else 0) + nrComplexPlaces K : ℕ) : ℤ)
        else 0 : ℤ) : WithTop ℤ) := by
    by_cases h1 : m = 1
    · subst h1; simpa using meromorphicOrderAt_dedekindZetaC_one K
    · have ha : AnalyticAt ℂ (dedekindZetaC K) (m : ℂ) :=
        analyticOnNhd_dedekindZetaC_compl_one (K := K) (m : ℂ)
          (Set.mem_compl_singleton_iff.mpr (by exact_mod_cast h1))
      by_cases h0 : m = 0
      · subst h0; rw [ha.meromorphicOrderAt_eq, Int.cast_zero, analyticOrderAt_dedekindZetaC_zero K,
          ENat.map_natCast]; simp
      · by_cases hlt : m < 0
        · set q : ℕ := (-m).toNat
          rw [ha.meromorphicOrderAt_eq, show (m : ℂ) = -(q : ℂ) by
              rw [show m = -(q : ℤ) by omega]; push_cast; rfl,
            analyticOrderAt_dedekindZetaC_neg_int K (by omega), ENat.map_natCast]
          simp [h1, h0, hlt, q]
        · have h2 : 1 < ((m : ℂ)).re := by
            have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show (2 : ℤ) ≤ m by omega)
            simp; linarith
          simp [h1, h0, hlt, ha.meromorphicOrderAt_eq, ha.analyticOrderAt_eq_zero.mpr
            (by rw [dedekindZetaC_eq_dedekindZeta h2]
                exact TauCeti.dedekindZeta_ne_zero_of_one_lt_re h2)]
  have hG : meromorphicOrderAt Complex.Gamma (n : ℂ) =
      ((if n ≤ 0 then (-1 : ℤ) else 0 : ℤ) : WithTop ℤ) := by
    by_cases hle : n ≤ 0
    · set m : ℕ := (-n).toNat
      rw [ite_eq_left hle, show (n : ℂ) = -(m : ℂ) by
          rw [show n = -(m : ℤ) by omega]; push_cast; rfl,
        Complex.meromorphicOrderAt_Gamma_neg_nat]; rfl
    · rw [ite_eq_right hle, Complex.meromorphicOrderAt_Gamma_of_ne_neg_nat]
      · rfl
      · intro m hm; have := congrArg Complex.re hm; simp at this
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ n by omega)
        linarith [Nat.cast_nonneg (α := ℝ) m]
  rw [meromorphicOrderAt_lambdaProd, hG,
    show (n : ℂ) + 2 * (k : ℂ) + 1 = ((n + 2 * k + 1 : ℤ) : ℂ) by push_cast; ring,
    hζ n, hζ (n + 2 * k + 1), nsmul_coe_withTop, ← WithTop.coe_add, ← WithTop.coe_add,
    WithTop.coe_inj]
  split_ifs <;> ring

/-- **Contour-strip polar order bounds for `lambdaProd K k`** matching Section 4. -/
theorem meromorphicOrderAt_lambdaProd_ge_neg (k n : ℤ) :
    ((-(if n = 0 then (if 0 < k then nrComplexPlaces K + 1
          else if k = 0 then nrComplexPlaces K + 2 else 1)
        else if n = -2 * k then (if 0 < k then nrComplexPlaces K + 1 else 1)
        else if n = 1 ∨ n = -2 * k - 1 then 1
        else if -2 * k < n ∧ n < 0 then
          (if Even (-n).toNat then nrComplexPlaces K else nrRealPlaces K + nrComplexPlaces K)
        else if n < -2 * k - 1 then (2 * Module.finrank ℚ K : ℕ)
        else 0 : ℕ) : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (lambdaProd K k) (n : ℂ) := by
  rw [meromorphicOrderAt_lambdaProd_int K k n, WithTop.coe_le_coe]
  have hd := nrReal_add_two_nrComplex K; have h1 := one_le_nrReal_add_nrComplex K
  by_cases hn0 : n = 0
  · subst hn0; simp only [↓reduceIte, le_refl, zero_ne_one, zero_add]
    by_cases hk0 : 0 < k
    · simp only [hk0, ↓reduceIte]; split_ifs <;> omega
    · by_cases hkz : k = 0
      · subst hkz; simp only [lt_self_iff_false, ↓reduceIte, mul_zero, zero_add]; omega
      · have hodd : ¬ Even (-(2 * k + 1)).toNat := fun ⟨t, ht⟩ ↦ by omega
        simp only [hk0, hkz, ↓reduceIte, hodd]; split_ifs <;> omega
  · by_cases hn2k : n = -2 * k
    · subst hn2k
      have hev : 0 < k → Even (-(-2 * k)).toNat := fun hk ↦ ⟨k.toNat, by omega⟩
      simp only [hn0, ↓reduceIte, show -2 * k + 2 * k + 1 = 1 by omega]
      split_ifs <;> first | omega | exact absurd (hev (by omega)) (by assumption)
    · by_cases h1or : n = 1 ∨ n = -2 * k - 1
      · rcases h1or with rfl | rfl
        · simp only [one_ne_zero, hn2k, true_or, ↓reduceIte]; split_ifs <;> omega
        · simp only [hn0, hn2k, or_true, ↓reduceIte, show -2 * k - 1 + 2 * k + 1 = 0 by omega]
          split_ifs <;> omega
      · push Not at h1or
        simp only [hn0, hn2k, h1or.1, h1or.2, or_self, ↓reduceIte,
          show n + 2 * k + 1 ≠ 1 by omega, show n + 2 * k + 1 ≠ 0 by omega]
        split_ifs <;> omega

private lemma norm_cpow_ofReal_strip_le {B : ℝ} (hB : 0 < B) {a b : ℝ} {z : ℂ}
    (hz : z.re ∈ Set.Icc a b) : ‖(B : ℂ) ^ z‖ ≤ max (B ^ a) (B ^ b) := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hB]
  rcases le_or_gt 1 B with hB1 | hB1
  · exact (Real.rpow_le_rpow_of_exponent_le hB1 hz.2).trans (le_max_right _ _)
  · exact (Real.rpow_le_rpow_of_exponent_ge hB hB1.le hz.1).trans (le_max_left _ _)

private lemma exists_norm_dedekindZetaC_le_exp_strip {σ₁ σ₂ ε : ℝ} (hε : 0 < ε) :
    ∃ M > (0 : ℝ), ∀ σ ∈ Set.Icc σ₁ σ₂, ∀ t : ℝ, 1 ≤ |t| →
      ‖dedekindZetaC K ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ M * Real.exp (ε * |t|) := by
  set r₁ := nrRealPlaces K; set r₂ := nrComplexPlaces K; set d := Module.finrank ℚ K
  have hd_pos : 1 ≤ d := Module.finrank_pos
  obtain ⟨_, C, hC, _, _, hbdC_poly⟩ := dedekindZetaC_tate_bundle K
  set M₁ : ℝ := C * ((d.factorial : ℝ) / (ε / 2) ^ d) * Real.exp (5 * (ε / 2))
  have hM₁ : 0 < M₁ := by positivity
  have hbd1 (s : ℂ) (hs : 1 / 2 ≤ s.re) (him : 1 ≤ |s.im|) :
      ‖dedekindZetaC K s‖ ≤ M₁ * Real.exp (ε / 2 * |s.im|) := by
    have hpow := Real.pow_div_factorial_le_exp ((ε / 2) * (|s.im| + 5)) (by positivity) d
    rw [div_le_iff₀ (Nat.cast_pos.mpr d.factorial_pos), mul_pow] at hpow
    have h2 : (|s.im| + 5) ^ d ≤ ((d.factorial : ℝ) / (ε / 2) ^ d) * Real.exp (5 * (ε / 2)) *
        Real.exp ((ε / 2) * |s.im|) := by
      rw [mul_assoc, ← Real.exp_add, show 5 * (ε / 2) + (ε / 2) * |s.im| = (ε / 2) * (|s.im| + 5)
        by ring, div_mul_eq_mul_div, le_div_iff₀ (pow_pos (by positivity) d),
        mul_comm _ ((ε / 2) ^ d), mul_comm (d.factorial : ℝ)]; exact hpow
    exact (hbdC_poly s hs him).trans ((mul_le_mul_of_nonneg_left h2 hC.le).trans_eq (by
      dsimp only [M₁]; ring))
  set δ : ℝ := min (Real.pi / 2) (ε / (d : ℝ))
  have hθ : Real.pi - δ < (2 : ℕ) * Real.pi / 2 := by
    have : 0 < δ := lt_min (by positivity) (by positivity); push_cast; linarith
  obtain ⟨MR, hMR, hbdR⟩ := exists_norm_prod_Gamma_le_exp_strip (n := 2) (by norm_num)
    (σ₁ := 1 / 4) (σ₂ := max (1 - σ₁) (1 / 2) / 2) (by linarith [le_max_right (1 - σ₁) (1 / 2)])
    (fun j : Fin 2 ↦ if j.1 = 0 then (0 : ℂ) else (1 / 2 : ℂ))
    (fun j ↦ by fin_cases j <;> norm_num) hθ
  obtain ⟨MC, hMC, hbdC⟩ := exists_norm_prod_Gamma_le_exp_strip (n := 2) (by norm_num)
    (σ₁ := 1 / 2) (σ₂ := max (1 - σ₁) (1 / 2)) (le_max_right _ _) (fun _ : Fin 2 ↦ (0 : ℂ))
    (fun _ ↦ by norm_num) hθ
  have hD := discr_natAbs_pos K
  set B : ℝ := ((discr K).natAbs : ℝ) / (Real.pi ^ d * (4 : ℝ) ^ r₂)
  have hB_pos : 0 < B := by positivity
  set MB : ℝ := max (B ^ (1 / 2 - σ₂)) (B ^ (1 / 2 - σ₁))
  set M₂ : ℝ := MB * (MR / Real.pi) ^ r₁ * (MC / Real.pi) ^ r₂ * M₁
  have hsin_pair (M y : ℝ) (w₁ w₂ z : ℂ) (hy : 0 ≤ y)
      (hG : ‖Complex.Gamma w₁ * Complex.Gamma w₂‖ ≤ M * Real.exp (-(Real.pi - δ) * y))
      (hz : |z.im| = Real.pi * y) :
      ‖Complex.Gamma w₁ * Complex.Gamma w₂ * (Complex.sin z / Real.pi)‖ ≤
        (M / Real.pi) * Real.exp (ε / (d : ℝ) * y) := by
    have hM : 0 ≤ M := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hG) (Real.exp_pos _)
    have hsin : ‖Complex.sin z‖ ≤ Real.exp |z.im| := by
      rw [Complex.sin, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat]
      have h1 : ‖Complex.exp (-z * Complex.I)‖ = Real.exp z.im := by rw [Complex.norm_exp]; simp
      have h2 : ‖Complex.exp (z * Complex.I)‖ = Real.exp (-z.im) := by rw [Complex.norm_exp]; simp
      calc ‖Complex.exp (-z * Complex.I) - Complex.exp (z * Complex.I)‖ / 2
          ≤ (Real.exp z.im + Real.exp (-z.im)) / 2 := by grw [norm_sub_le, h1, h2]
        _ ≤ (Real.exp |z.im| + Real.exp |z.im|) / 2 := by
            gcongr
            · exact le_abs_self _
            · exact neg_le_abs _
        _ = Real.exp |z.im| := by ring
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    calc _ ≤ (M * Real.exp (-(Real.pi - δ) * y)) * (Real.exp (Real.pi * y) / Real.pi) := by
          gcongr; rw [← hz]; exact hsin
      _ = (M / Real.pi) * Real.exp (δ * y) := by
          rw [show (M * Real.exp (-(Real.pi - δ) * y)) * (Real.exp (Real.pi * y) / Real.pi) =
              (M / Real.pi) * (Real.exp (-(Real.pi - δ) * y) * Real.exp (Real.pi * y)) by ring,
            ← Real.exp_add]; congr 2; ring
      _ ≤ (M / Real.pi) * Real.exp (ε / (d : ℝ) * y) := by gcongr; exact min_le_right _ _
  refine ⟨max M₁ M₂, lt_max_of_lt_left hM₁, fun σ hσ_mem t ht ↦ ?_⟩
  set s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  by_cases hge : 1 / 2 ≤ σ
  · have h1 := hbd1 s (by simpa [s] using hge) (by simpa [s] using ht)
    rw [show |s.im| = |t| by simp [s]] at h1
    exact h1.trans (mul_le_mul (le_max_left _ _)
      (Real.exp_le_exp.mpr (by nlinarith [abs_nonneg t])) (Real.exp_pos _).le
      (le_max_of_le_left hM₁.le))
  · push Not at hge
    have hne (z : ℂ) (hz : z.im ≠ 0) (x : ℝ) : z ≠ (x : ℂ) := fun h ↦ hz (by rw [h, ofReal_im])
    have hΓ (z : ℂ) (hz : z.im ≠ 0) (m : ℕ) : z ≠ -(m : ℂ) := by simpa using hne z hz (-m)
    have ht0 : t ≠ 0 := by rintro rfl; norm_num at ht
    have hsim : s.im ≠ 0 := by simpa [s] using ht0
    have hfe := completedDedekindZeta_one_sub K s
    rw [completedDedekindZeta_eq_of_ne K (hne _ (by simp [hsim]) 0) (hne _ (by simp [hsim]) 1)
        (hΓ _ (by simp [hsim])),
      completedDedekindZeta_eq_of_ne K (hne s hsim 0) (hne s hsim 1) (hΓ s hsim),
      show (((discr K).natAbs : ℂ) / ((Real.pi : ℂ) ^ d * (4 : ℂ) ^ r₂)) = (B : ℂ) by
        simp only [B]; push_cast; rfl] at hfe
    have hB_ne : (B : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hB_pos.ne'
    have hrefl (w : ℂ) (hw : w.im ≠ 0) :
        Complex.Gamma w * Complex.Gamma (1 - w) * (Complex.sin (Real.pi * w) / Real.pi) = 1 := by
      have hsin : Complex.sin (Real.pi * w) ≠ 0 := by
        rw [Ne, Complex.sin_eq_zero_iff]; rintro ⟨n, hn⟩
        have h0 : Real.pi * w.im = 0 := by
          simpa only [mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, intCast_im, mul_zero] using
            congrArg Complex.im hn
        exact hw ((mul_eq_zero.mp h0).resolve_left Real.pi_ne_zero)
      rw [Complex.Gamma_mul_Gamma_one_sub w, div_mul_div_comm, mul_comm (Real.pi : ℂ),
        div_self (mul_ne_zero hsin (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))]
    have hζ_eq : dedekindZetaC K s = (B : ℂ) ^ ((1 - 2 * s) / 2) *
        (Complex.Gamma ((1 - s) / 2) * Complex.Gamma (1 - s / 2) *
          (Complex.sin (Real.pi * (s / 2)) / Real.pi)) ^ r₁ *
        (Complex.Gamma (1 - s) * Complex.Gamma (1 - s) *
          (Complex.sin (Real.pi * s) / Real.pi)) ^ r₂ * dedekindZetaC K (1 - s) := by
      have hR := congrArg (· ^ r₁) (show Complex.Gamma (s / 2) * (Complex.Gamma ((1 - s) / 2) *
          Complex.Gamma (1 - s / 2) * (Complex.sin (Real.pi * (s / 2)) / Real.pi)) =
          Complex.Gamma ((1 - s) / 2) by
        linear_combination Complex.Gamma ((1 - s) / 2) * hrefl (s / 2) (by simp [hsim]))
      have hC := congrArg (· ^ r₂) (show Complex.Gamma s * (Complex.Gamma (1 - s) *
          Complex.Gamma (1 - s) * (Complex.sin (Real.pi * s) / Real.pi)) = Complex.Gamma (1 - s) by
        linear_combination Complex.Gamma (1 - s) * hrefl s hsim)
      have hBp : (B : ℂ) ^ (s / 2) * (B : ℂ) ^ ((1 - 2 * s) / 2) = (B : ℂ) ^ ((1 - s) / 2) := by
        rw [← cpow_add _ _ hB_ne]; congr 1; ring
      rw [mul_pow] at hR hC
      apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (cpow_ne_zero_iff.mpr (Or.inl hB_ne))
        (pow_ne_zero r₁ (Complex.Gamma_ne_zero (hΓ (s / 2) (by simp [hsim])))))
        (pow_ne_zero r₂ (Complex.Gamma_ne_zero (hΓ s hsim))))
      rw [← hfe, ← hBp, ← hR, ← hC]; ring
    have hB_le : ‖(B : ℂ) ^ ((1 - 2 * s) / 2)‖ ≤ MB :=
      norm_cpow_ofReal_strip_le hB_pos ⟨by simp [s]; linarith [hσ_mem.2],
        by simp [s]; linarith [hσ_mem.1]⟩
    have hR_le : ‖Complex.Gamma ((1 - s) / 2) * Complex.Gamma (1 - s / 2) *
        (Complex.sin (Real.pi * (s / 2)) / Real.pi)‖ ≤
        (MR / Real.pi) * Real.exp (ε / (d : ℝ) * (|t| / 2)) := by
      have hG := hbdR ((1 - σ) / 2)
        ⟨by linarith, by linarith [le_max_left (1 - σ₁) (1 / 2), hσ_mem.1]⟩ (-t / 2)
      rw [Fin.prod_univ_two] at hG
      simp only [Fin.isValue, Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero,
        show |-t / 2| = |t| / 2 by rw [abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)],
        show (((1 - σ) / 2 : ℝ) : ℂ) + ((-t / 2 : ℝ) : ℂ) * Complex.I + 0 = (1 - s) / 2 by
          simp only [s]; push_cast; ring,
        show (((1 - σ) / 2 : ℝ) : ℂ) + ((-t / 2 : ℝ) : ℂ) * Complex.I + 1 / 2 = 1 - s / 2 by
          simp only [s]; push_cast; ring] at hG
      exact hsin_pair MR (|t| / 2) _ _ _ (by positivity) hG (by
        rw [show (Real.pi * (s / 2)).im = Real.pi * (t / 2) by simp [s],
          abs_mul, abs_of_pos Real.pi_pos, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)])
    have hC_le : ‖Complex.Gamma (1 - s) * Complex.Gamma (1 - s) *
        (Complex.sin (Real.pi * s) / Real.pi)‖ ≤ (MC / Real.pi) * Real.exp (ε / (d : ℝ) * |t|) := by
      have hG := hbdC (1 - σ)
        ⟨by linarith, by linarith [le_max_left (1 - σ₁) (1 / 2), hσ_mem.1]⟩ (-t)
      rw [Fin.prod_univ_two, show ((1 - σ : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I + 0 = 1 - s by
        simp only [s]; push_cast; ring, abs_neg] at hG
      exact hsin_pair MC |t| _ _ _ (abs_nonneg t) hG
        (by rw [show (Real.pi * s).im = Real.pi * t by simp [s], abs_mul, abs_of_pos Real.pi_pos])
    have hζ1_le : ‖dedekindZetaC K (1 - s)‖ ≤ M₁ * Real.exp (ε / 2 * |t|) := by
      simpa [s] using hbd1 (1 - s) (by simp [s]; linarith) (by simpa [s] using ht)
    have hd_real : (r₁ : ℝ) + 2 * (r₂ : ℝ) = (d : ℝ) := by exact_mod_cast nrReal_add_two_nrComplex K
    rw [hζ_eq, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow]
    calc _ ≤ MB * ((MR / Real.pi) * Real.exp (ε / (d : ℝ) * (|t| / 2))) ^ r₁ *
            ((MC / Real.pi) * Real.exp (ε / (d : ℝ) * |t|)) ^ r₂ *
            (M₁ * Real.exp (ε / 2 * |t|)) := by gcongr
      _ = M₂ * Real.exp (ε * |t|) := by
          rw [mul_pow, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
          have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hsum : (r₁ : ℝ) * (ε / (d : ℝ) * (|t| / 2)) + (r₂ : ℝ) * (ε / (d : ℝ) * |t|) +
              ε / 2 * |t| = ε * |t| := by
            have : (r₁ : ℝ) * (ε / (d : ℝ)) / 2 + (r₂ : ℝ) * (ε / (d : ℝ)) + ε / 2 = ε := by
              field_simp [hd0]; linarith [hd_real]
            linear_combination |t| * this
          rw [show MB * ((MR / Real.pi) ^ r₁ * Real.exp ((r₁ : ℝ) * (ε / (d : ℝ) * (|t| / 2)))) *
                ((MC / Real.pi) ^ r₂ * Real.exp ((r₂ : ℝ) * (ε / (d : ℝ) * |t|))) *
                (M₁ * Real.exp (ε / 2 * |t|)) =
              M₂ * (Real.exp ((r₁ : ℝ) * (ε / (d : ℝ) * (|t| / 2))) *
                Real.exp ((r₂ : ℝ) * (ε / (d : ℝ) * |t|)) * Real.exp (ε / 2 * |t|)) by
            dsimp only [M₂]; ring, ← Real.exp_add, ← Real.exp_add, hsum]
      _ ≤ max M₁ M₂ * Real.exp (ε * |t|) := by gcongr; exact le_max_right _ _

/-- Uniform strip exponential vertical decay of `lambdaProd K k` for every `θ₀ < d π / 2`. -/
theorem exists_norm_lambdaProd_le_exp_strip (k : ℤ) {σ₁ σ₂ : ℝ} (hσ : σ₁ ≤ σ₂) {θ₀ : ℝ}
    (hθ : θ₀ < (Module.finrank ℚ K : ℝ) * Real.pi / 2) :
    ∃ M > (0 : ℝ), ∀ σ ∈ Set.Icc σ₁ σ₂, ∀ t : ℝ, 1 ≤ |t| →
      ‖lambdaProd K k ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ M * Real.exp (-θ₀ * |t|) := by
  set d := Module.finrank ℚ K; have hd_pos : 1 ≤ d := Module.finrank_pos
  set ε : ℝ := ((d : ℝ) * Real.pi / 2 - θ₀) / 4; have hε : 0 < ε := by dsimp [ε]; linarith
  set m : ℕ := ⌈1 - σ₁⌉₊ + 1
  obtain ⟨MΓ, hMΓ, hbdΓ⟩ := exists_norm_prod_Gamma_le_exp_strip (n := d) hd_pos hσ
    (fun _ : Fin d ↦ (m : ℂ)) (fun _ ↦ by have := Nat.le_ceil (1 - σ₁); simp [m]; linarith)
    (θ₀ := θ₀ + 2 * ε) (by dsimp [ε]; linarith)
  obtain ⟨M₁, hM₁, hζ1⟩ := exists_norm_dedekindZetaC_le_exp_strip K (σ₁ := σ₁) (σ₂ := σ₂) hε
  obtain ⟨M₂, hM₂, hζ2⟩ := exists_norm_dedekindZetaC_le_exp_strip K
    (σ₁ := σ₁ + 2 * (k : ℝ) + 1) (σ₂ := σ₂ + 2 * (k : ℝ) + 1) hε
  have hD := discr_natAbs_pos K; set B : ℝ := (2 * Real.pi) ^ d / ((discr K).natAbs : ℝ)
  have hB_pos : 0 < B := by positivity
  set MB : ℝ := max (B ^ (-σ₂)) (B ^ (-σ₁))
  have hMB_pos : 0 < MB := lt_max_of_lt_left (Real.rpow_pos_of_pos hB_pos _)
  refine ⟨MΓ * M₁ * M₂ * MB, by positivity, fun σ hσ_mem t ht ↦ ?_⟩
  set s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  have ht0 : t ≠ 0 := by rintro rfl; norm_num at ht
  have hne (x : ℝ) : s ≠ (x : ℂ) := fun h ↦ ht0 (by simpa [s] using congrArg Complex.im h)
  rw [lambdaProd_eq_of_ne_poles K k (by simpa using hne 1)
    (fun h ↦ ht0 (by simpa [s] using congrArg Complex.im h)) (fun j ↦ by simpa using hne (-j)),
    norm_mul, norm_mul, norm_mul, norm_pow]
  have hG_le : ‖Complex.Gamma s‖ ≤ ‖Complex.Gamma (s + (m : ℂ))‖ := by
    suffices ∀ n : ℕ, ‖Complex.Gamma s‖ ≤ ‖Complex.Gamma (s + (n : ℂ))‖ from this m
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      have hsn : 1 ≤ ‖s + (n : ℂ)‖ := ht.trans (by
        simpa [s] using Complex.abs_im_le_norm (s + (n : ℂ)))
      rw [Nat.cast_add, Nat.cast_one, ← add_assoc,
        Complex.Gamma_add_one _ (norm_pos_iff.mp (by linarith)), norm_mul]
      exact ih.trans (le_mul_of_one_le_left (norm_nonneg _) hsn)
  have hG_pow : ‖Complex.Gamma s‖ ^ d ≤ MΓ * Real.exp (-(θ₀ + 2 * ε) * |t|) :=
    (pow_le_pow_left₀ (norm_nonneg _) hG_le d).trans (by
      simpa [Finset.prod_const, norm_pow] using hbdΓ σ hσ_mem t)
  have hζ2_le : ‖dedekindZetaC K (s + 2 * (k : ℂ) + 1)‖ ≤ M₂ * Real.exp (ε * |t|) := by
    rw [show s + 2 * (k : ℂ) + 1 = (((σ + 2 * (k : ℝ) + 1 : ℝ) : ℂ) + (t : ℂ) * Complex.I) by
      simp only [s]; push_cast; ring]
    exact hζ2 _ ⟨by linarith [hσ_mem.1], by linarith [hσ_mem.2]⟩ t ht
  have hB_le : ‖(B : ℂ) ^ (-s)‖ ≤ MB :=
    norm_cpow_ofReal_strip_le hB_pos ⟨by simp [s]; linarith [hσ_mem.2],
      by simp [s]; linarith [hσ_mem.1]⟩
  calc _ ≤ (MΓ * Real.exp (-(θ₀ + 2 * ε) * |t|)) * (M₁ * Real.exp (ε * |t|)) *
          (M₂ * Real.exp (ε * |t|)) * MB := by gcongr; exact hζ1 σ hσ_mem t ht
    _ = MΓ * M₁ * M₂ * MB * Real.exp (-θ₀ * |t|) := by
        rw [show (MΓ * Real.exp (-(θ₀ + 2 * ε) * |t|)) * (M₁ * Real.exp (ε * |t|)) *
              (M₂ * Real.exp (ε * |t|)) * MB =
            MΓ * M₁ * M₂ * MB * (Real.exp (-(θ₀ + 2 * ε) * |t|) * Real.exp (ε * |t|) *
              Real.exp (ε * |t|)) by ring, ← Real.exp_add, ← Real.exp_add]; congr 2; ring

end LambdaProdTools

end Papers.arxiv_2407_03660
