module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minh-Thang Do, Hoang-Long Ngo, Dai Taguchi,
   "Strong solution and approximation of time-dependent radial Dunkl processes with
   multiplicative noise", arXiv:2410.10457, https://arxiv.org/abs/2410.10457. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.RootSystem.EuclideanHarmonic
public import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.MultiChannelIto
public import Papers.arxiv_2410_10457.Defs

import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.Approx
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Section 2.2 Examples, Confirmed Errata Counterexamples, and Non-Vacuity Witness

This module formalizes all four examples of non-colliding particle systems from Section 2.2 of
Do, Ngo, and Taguchi, *Strong solution and approximation of time-dependent radial Dunkl processes
with multiplicative noise* (`arXiv:2410.10457`, lines 249–488):

- **Example 2.1 (`Example_0`)**: Standard radial Dunkl processes (`example0_radialDunkl_assump1`),
  together with the counterexample showing that multiplicity functions need not be constant on
  irreducible non-simply-laced root systems (`erratum_example0_nonconstant_on_irreducible_B2`).
- **Example 2.2 (`Example_1`)**: Time-dependent Bessel processes and Cox--Ingersoll--Ross SDEs
  (`example1_bessel_assump1`, `example1_cir_ito_sde`), together with the counterexample showing
  that $L^1([0, T])$ integrability of $\lambda$ does not suffice for uniform spatial Lipschitz
  continuity in Assumption 1(i) (`erratum_example1_unbounded_lambda_not_assump1`).
- **Example 2.3 (`Example_2`)**: Type $A_{d-1}$ non-colliding particle systems
  (`example2_typeA_assump1`, `example2_typeA_drift_coord`).
- **Example 2.4 (`Example_3`)**: Type $B_d$ non-colliding particle systems and squared Wishart
  processes (`example3_typeB_assump1`, `example3_typeB_drift_coord`, `example3_wishart_algebra`,
  `example3_wishart_ito_sde`, `erratum_example3_unbounded_lambda_not_assump1`).
- **Joint non-vacuity witness**: `nonvacuity_typeB2_high_pStar`, exhibiting concrete $B_2$
  coefficients satisfying `Assump1`, `HolderHalf`, and `8 < pStar` simultaneously.
-/

open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace BigOperators
open MeasureTheory ProbabilityTheory EuclideanRootSystem TauCeti TauCeti.Probability

namespace Papers.arxiv_2410_10457

public section

/-! ### Private Helpers -/

private lemma sigmaBar_one_le (d : ℕ) (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) :
    sigmaBar (fun _ _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) t x ≤ 1 := by
  rw [sigmaBar_of_isDiagSquare rfl (fun i j hij ↦ Matrix.one_apply_ne hij)]
  have hsup : (Finset.univ.sup fun i : Fin d ↦ ‖(1 : Matrix (Fin d) (Fin d) ℝ) i i‖₊) ≤ 1 :=
    Finset.sup_le fun i _ ↦ by simp
  exact_mod_cast hsup

private lemma sigmaBar_one_eq_of_pos {d : ℕ} (hd : 0 < d) (t : ℝ≥0)
    (x : EuclideanSpace ℝ (Fin d)) :
    sigmaBar (fun _ _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) t x = 1 := by
  refine le_antisymm (sigmaBar_one_le d t x) ?_
  rw [sigmaBar_of_isDiagSquare rfl (fun i j hij ↦ Matrix.one_apply_ne hij)]
  have hi : (1 : ℝ≥0) ≤ Finset.univ.sup fun i : Fin d ↦ ‖(1 : Matrix (Fin d) (Fin d) ℝ) i i‖₊ := by
    have hle := Finset.le_sup (f := fun i : Fin d ↦ ‖(1 : Matrix (Fin d) (Fin d) ℝ) i i‖₊)
      (Finset.mem_univ (⟨0, hd⟩ : Fin d))
    simpa using hle
  exact_mod_cast hi

private lemma integrableOn_const_Iic_nnvolume (T : ℝ≥0) (c : ℝ) :
    IntegrableOn (fun _ : ℝ≥0 ↦ c) (Set.Iic T) nnvolume :=
  integrableOn_const (by rw [nnvolume_Iic]; exact ENNReal.coe_lt_top.ne)

private lemma measurable_invSqrt :
    Measurable (fun t : ℝ≥0 ↦ if t = 0 then (0 : ℝ) else (t : ℝ) ^ (-1 / 2 : ℝ)) :=
  measurable_const.ite (measurableSet_singleton 0)
    (NNReal.continuous_coe.measurable.pow_const _)

private lemma integrableOn_abs_invSqrt :
    IntegrableOn (fun t : ℝ≥0 ↦ |if t = 0 then (0 : ℝ) else (t : ℝ) ^ (-1 / 2 : ℝ)|)
      (Set.Iic (1 : ℝ≥0)) nnvolume := by
  let g : ℝ → ℝ := fun x ↦ |if x = 0 then (0 : ℝ) else x ^ (-1 / 2 : ℝ)|
  have hg_meas : Measurable g :=
    continuous_abs.measurable.comp
      (measurable_const.ite (measurableSet_singleton 0) (measurable_id.pow_const _))
  have hg_int : Integrable g (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
    have hIoc : IntegrableOn (fun x : ℝ ↦ x ^ (-1 / 2 : ℝ)) (Set.Ioc 0 1) volume :=
      (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (by norm_num)).1
    have hIcc : IntegrableOn (fun x : ℝ ↦ x ^ (-1 / 2 : ℝ)) (Set.Icc 0 1) volume :=
      (integrableOn_Icc_iff_integrableOn_Ioc).mpr hIoc
    refine hIcc.mono' hg_meas.aestronglyMeasurable ?_
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [ae_iff.mpr (show volume {x : ℝ | ¬ x ≠ 0} = 0 by simp)] with x hx0 hxIcc
    have hxpos : 0 < x := lt_of_le_of_ne hxIcc.1 (Ne.symm hx0)
    have hnn : 0 ≤ x ^ (-1 / 2 : ℝ) := Real.rpow_nonneg hxpos.le _
    simp [g, hx0, Real.norm_eq_abs, abs_of_nonneg hnn]
  have hmap : (nnvolume.restrict (Set.Iic (1 : ℝ≥0))).map ((↑) : ℝ≥0 → ℝ) =
      volume.restrict (Set.Icc (0 : ℝ) 1) := by
    ext s hs
    rw [Measure.map_apply NNReal.continuous_coe.measurable hs,
      Measure.restrict_apply (NNReal.continuous_coe.measurable hs),
      Measure.restrict_apply hs, nnvolume_apply]
    congr 1
    ext x
    constructor
    · rintro ⟨t, ⟨hts, ht1⟩, rfl⟩
      exact ⟨hts, ⟨t.coe_nonneg, ht1⟩⟩
    · rintro ⟨hxs, hx0, hx1⟩
      exact ⟨⟨x, hx0⟩, ⟨hxs, hx1⟩, rfl⟩
  have hcomp : Integrable (g ∘ ((↑) : ℝ≥0 → ℝ)) (nnvolume.restrict (Set.Iic (1 : ℝ≥0))) := by
    refine (integrable_map_measure ?_ NNReal.continuous_coe.measurable.aemeasurable).mp ?_
    · exact hg_meas.aestronglyMeasurable
    · rwa [hmap]
  refine hcomp.congr (.of_forall fun t ↦ ?_)
  simp [g, Function.comp_apply]

private lemma not_b_lip_invSqrt {d : ℕ} (hd : 0 < d) :
    ¬ ∃ Lb ≥ 0, ∀ t ≤ (1 : ℝ≥0), ∀ x y : EuclideanSpace ℝ (Fin d),
      ‖(if t = 0 then (0 : ℝ) else (t : ℝ) ^ (-1 / 2 : ℝ)) • x -
        (if t = 0 then (0 : ℝ) else (t : ℝ) ^ (-1 / 2 : ℝ)) • y‖ ≤ Lb * ‖x - y‖ := by
  rintro ⟨Lb, hLb_nn, hLb⟩
  let u : ℝ := (Lb + 1)⁻¹
  have hu_pos : 0 < u := inv_pos.mpr (by linarith)
  have hu_le : u ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  let t₀ : ℝ≥0 := ⟨u ^ 2, sq_nonneg u⟩
  have ht₀_le : t₀ ≤ 1 := by
    change u ^ 2 ≤ 1
    nlinarith
  have ht₀_ne : t₀ ≠ 0 := by
    intro h0
    have : u ^ 2 = 0 := congrArg NNReal.toReal h0
    nlinarith
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
  have hspec := hLb t₀ ht₀_le e 0
  have he_norm : ‖e‖ = 1 := by simp [e]
  have hval : (t₀ : ℝ) ^ (-1 / 2 : ℝ) = Lb + 1 := by
    change (u ^ 2) ^ (-1 / 2 : ℝ) = Lb + 1
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg (sq_nonneg u),
      ← Real.sqrt_eq_rpow, Real.sqrt_sq hu_pos.le]
    simp [u]
  simp only [ht₀_ne, ↓reduceIte, smul_zero, sub_zero, norm_smul, Real.norm_eq_abs,
    he_norm, mul_one, hval] at hspec
  rw [abs_of_pos (by linarith : 0 < Lb + 1)] at hspec
  linarith

private lemma fK_A1_coord (k₀ : ℝ≥0 → ℝ) (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin 1)) :
    (fK rootSystemA1Pos (fun t _ ↦ k₀ t) t x).ofLp 0 = k₀ t / x.ofLp 0 := by
  have hne : rootSystemA1Pos.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hmem : (-EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) ∈ openWeylChamber rootSystemA1Pos := by
      simp [mem_openWeylChamber_iff, hemp]
    have hpos := (mem_openWeylChamber_A1_iff _).mp hmem
    simp at hpos
    linarith
  rcases hne with ⟨α₀, hα₀⟩
  have hα₀_pos : 0 < α₀.ofLp 0 := by
    have hx1 : EuclideanSpace.single (0 : Fin 1) (1 : ℝ) ∈ openWeylChamber rootSystemA1Pos := by
      rw [mem_openWeylChamber_A1_iff]; simp
    have h := (mem_openWeylChamber_iff.mp hx1) α₀ hα₀
    simpa [EuclideanSpace.inner_single_right] using h
  have huniq : rootSystemA1Pos = {α₀} := by
    ext β
    simp only [Finset.mem_singleton]
    refine ⟨fun hβ ↦ ?_, fun h ↦ h ▸ hα₀⟩
    have hβ_pos : 0 < β.ofLp 0 := by
      have hx1 : EuclideanSpace.single (0 : Fin 1) (1 : ℝ) ∈ openWeylChamber rootSystemA1Pos := by
        rw [mem_openWeylChamber_A1_iff]; simp
      have h := (mem_openWeylChamber_iff.mp hx1) β hβ
      simpa [EuclideanSpace.inner_single_right] using h
    have hsmul : (β.ofLp 0 / α₀.ofLp 0) • α₀ = β := by
      ext i; fin_cases i
      simp [PiLp.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hα₀_pos.ne']
    have hc := isEuclideanRootSystem_A1.smul_eq_one_or_neg_one (isPositiveSystem_A1.subset hα₀)
      (hsmul.symm ▸ isPositiveSystem_A1.subset hβ)
    rcases hc with h1 | hm1
    · simpa [h1] using hsmul.symm
    · have : 0 < β.ofLp 0 / α₀.ofLp 0 := div_pos hβ_pos hα₀_pos
      linarith
  rw [fK_def, huniq, Finset.sum_singleton, PiLp.smul_apply, smul_eq_mul]
  have hinner : ⟪α₀, x⟫_ℝ = α₀.ofLp 0 * x.ofLp 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_one]
    simp [mul_comm]
  rw [hinner]
  by_cases hx0 : x.ofLp 0 = 0
  · simp [hx0]
  · field_simp [hα₀_pos.ne', hx0]

private lemma multiLocalItoIntegral_sq_sqrt_congr
    {d r : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {P : Measure Ω}
    {B : Fin r → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j : Fin r, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    {T : ℝ≥0} {σ₀ : ℝ≥0 → Matrix (Fin d) (Fin r) ℝ}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (i : Fin d)
    (hX_pred : IsStronglyPredictable ℱ X)
    (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hX_pos : ∀ᵐ ω ∂P, ∀ s ≤ T, 0 < (X s ω).ofLp i)
    (hσ_loc : ∀ j : Fin r,
      LocallyBrownianIntegrable ℱ P (fun s ω ↦ clipTime T (fun u _ ↦ σ₀ u) s (X s ω) i j)) :
    multiLocalItoIntegral hB
      (fun j s ω' ↦ deriv (fun u : ℝ ↦ u ^ 2) ((X s ω').ofLp i) *
        clipTime T (fun u _ ↦ σ₀ u) s (X s ω') i j) ≡ᵐ[P]
    multiLocalItoIntegral hB
      (fun j s ω' ↦ 2 * Real.sqrt ((X s ω').ofLp i ^ 2) *
        if s ≤ T then σ₀ s i j else 0) := by
  have hXi_pred : IsStronglyPredictable ℱ (fun s ω ↦ (X s ω).ofLp i) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact (EuclideanSpace.proj i).continuous.comp_stronglyMeasurable hX_pred
  have hXi_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ (X t ω).ofLp i) :=
    hX_cont.mono fun _ hcX ↦ (EuclideanSpace.proj i).continuous.comp hcX
  have hderiv_eq : ∀ u : ℝ, deriv (fun z : ℝ ↦ z ^ 2) u = 2 * u := fun u ↦ by
    have h : HasDerivAt (fun z : ℝ ↦ z ^ 2) (2 * u) u := by
      simpa using hasDerivAt_pow 2 u
    exact h.deriv
  have hcoord (j : Fin r) :
      (hB.coord_isFilteredPreBrownianReal j).localItoIntegral
        (fun s ω' ↦ deriv (fun u : ℝ ↦ u ^ 2) ((X s ω').ofLp i) *
          clipTime T (fun u _ ↦ σ₀ u) s (X s ω') i j) ≡ᵐ[P]
      (hB.coord_isFilteredPreBrownianReal j).localItoIntegral
        (fun s ω' ↦ 2 * Real.sqrt ((X s ω').ofLp i ^ 2) *
          if s ≤ T then σ₀ s i j else 0) := by
    have hH_loc : LocallyBrownianIntegrable ℱ P
        (fun s ω' ↦ deriv (fun u : ℝ ↦ u ^ 2) ((X s ω').ofLp i) *
          clipTime T (fun u _ ↦ σ₀ u) s (X s ω') i j) := by
      have h2X_pred : IsStronglyPredictable ℱ
          (fun s ω ↦ deriv (fun u : ℝ ↦ u ^ 2) ((X s ω).ofLp i)) := by
        let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
        simp_rw [hderiv_eq]
        exact stronglyMeasurable_const.mul hXi_pred
      have h2X_cont : ∀ᵐ ω ∂P,
          Continuous (fun s ↦ deriv (fun u : ℝ ↦ u ^ 2) ((X s ω).ofLp i)) :=
        hXi_cont.mono fun _ h ↦ by
          simp_rw [hderiv_eq]; exact continuous_const.mul h
      exact (hσ_loc j).mul_continuous_predictable h2X_pred h2X_cont
    have hG_pred : IsStronglyPredictable ℱ
        (fun s ω' ↦ 2 * Real.sqrt ((X s ω').ofLp i ^ 2) *
          if s ≤ T then σ₀ s i j else 0) := by
      let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
      have hclip_eq : (fun p : ℝ≥0 × Ω ↦ if p.1 ≤ T then σ₀ p.1 i j else 0) =
          Function.uncurry (fun s ω ↦ clipTime T (fun u _ ↦ σ₀ u) s (X s ω) i j) := by
        ext ⟨s, ω⟩
        dsimp only [Function.uncurry]
        by_cases hs : s ≤ T
        · rw [ite_eq_left hs, clipTime_of_le hs]
        · rw [ite_eq_right hs, clipTime_of_gt (not_le.mp hs), Matrix.zero_apply]
      have hclip_sm : StronglyMeasurable[ℱ.predictable]
          (fun p : ℝ≥0 × Ω ↦ if p.1 ≤ T then σ₀ p.1 i j else 0) := by
        rw [hclip_eq]
        exact (hσ_loc j).isStronglyPredictable
      have hsqrt_sm : StronglyMeasurable[ℱ.predictable]
          (fun p : ℝ≥0 × Ω ↦ 2 * Real.sqrt ((X p.1 p.2).ofLp i ^ 2)) :=
        stronglyMeasurable_const.mul
          ((Real.continuous_sqrt.comp (continuous_pow 2)).comp_stronglyMeasurable hXi_pred)
      exact hsqrt_sm.mul hclip_sm
    refine (hB.coord_isFilteredPreBrownianReal j).localItoIntegral_congr_indist
      (hc j) hH_loc hG_pred fun S ↦ ?_
    filter_upwards [hX_pos] with ω hpos
    refine .of_forall fun s ↦ ?_
    rw [hderiv_eq]
    by_cases hs : s ≤ T
    · rw [clipTime_of_le hs, ite_eq_left hs, Real.sqrt_sq (hpos s hs).le]
    · have hgt : T < s := not_le.mp hs
      rw [clipTime_of_gt hgt, ite_eq_right hs, Matrix.zero_apply, mul_zero, mul_zero]
  filter_upwards [ae_all_iff.mpr hcoord] with ω hω t
  simp only [multiLocalItoIntegral_apply]
  exact Finset.sum_congr rfl fun j _ ↦ hω j t

/-! ### Example 2.1 (`Example_0`): Standard Radial Dunkl Process -/

/-- **Example 2.1 (`Example_0`, L251–276)**: For any finite reduced Euclidean root system `R`,
positive system `Rpos`, and Weyl-invariant multiplicity function `k` satisfying `1 / 2 ≤ k α` on
`Rpos`, the standard radial Dunkl coefficients `b = 0`, `σ = I_d`, `k(t, α) = k α` satisfy
Assumption 1 (`Assump1`). -/
theorem example0_radialDunkl_assump1 {d : ℕ}
    {R Rpos : Finset (EuclideanSpace ℝ (Fin d))} {k : EuclideanSpace ℝ (Fin d) → ℝ}
    (hR : IsEuclideanRootSystem R) (hpos : IsPositiveSystem R Rpos)
    (hk : IsMultiplicityFun R k) (hk_ge : ∀ α ∈ Rpos, (1 / 2 : ℝ) ≤ k α) (T : ℝ≥0) :
    Assump1 Rpos T (fun _ _ ↦ 0) (fun _ _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ))
      (fun _ α ↦ k α) where
  b_meas := measurable_const
  sigma_meas _ _ := measurable_const
  k_meas _ _ := measurable_const
  k_pos _ _ α hα := by linarith [hk_ge α hα]
  b_lip := ⟨0, le_rfl, fun _ _ _ _ ↦ by simp⟩
  b_zero_bdd := ⟨0, le_rfl, fun _ _ ↦ by simp⟩
  sigma_lip := ⟨0, le_rfl, fun _ _ _ _ ↦ by simp⟩
  sigmaBar_sq_le t _ α hα x := by
    have hle := sigmaBar_one_le d t x
    have hnn := sigmaBar_nonneg (fun _ _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) t x
    nlinarith [hk_ge α hα]
  k_bdd α hα := ⟨k α, by linarith [hk_ge α hα], fun _ _ ↦ le_rfl⟩
  drift_chamber := ⟨fun _ ↦ 0, fun _ _ ↦ le_rfl, integrableOn_zero, fun _ _ _ _ _ _ ↦ by simp⟩
  weighted_harmonic _ _ _ hx := sum_multiplicity_norm_sq_div_inner_sq_eq hR hpos hk hx

/-- **Erratum #2 Counterexample (`Example_0`, L255)**: On the irreducible root system $B_2$,
`typeBMultiplicity 2 1 2` is a valid Weyl-invariant multiplicity function taking two distinct
positive values (`1` on the long root $e_0 - e_1$ and `2` on the short root $e_0$), refuting the
paper's prose assertion that every multiplicity function is constant on each irreducible component
of a root system. -/
theorem erratum_example0_nonconstant_on_irreducible_B2 :
    IsEuclideanRootSystem (rootSystemTypeB 2) ∧
    IsPositiveSystem (rootSystemTypeB 2) (rootSystemTypeBPos 2) ∧
    IsMultiplicityFun (rootSystemTypeB 2) (typeBMultiplicity 2 1 2) ∧
    (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) - EuclideanSpace.single 1 1) ∈
      rootSystemTypeBPos 2 ∧
    EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ rootSystemTypeBPos 2 ∧
    typeBMultiplicity 2 1 2
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) - EuclideanSpace.single 1 1) = 1 ∧
    typeBMultiplicity 2 1 2 (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) = 2 ∧
    (∀ R₁ R₂ : Finset (EuclideanSpace ℝ (Fin 2)),
      R₁ ∪ R₂ = rootSystemTypeB 2 →
      (∀ α ∈ R₁, ∀ β ∈ R₂, ⟪α, β⟫_ℝ = 0) → R₁ = ∅ ∨ R₂ = ∅) := by
  rcases typeB2_twoParam_witness with ⟨hR, hpos, hk, hlong, hshort, hval1, hval2⟩
  refine ⟨hR, hpos, hk, hlong, hshort, hval1, hval2, fun R₁ R₂ hunion horth ↦ ?_⟩
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  have he₀_mem : e₀ ∈ rootSystemTypeB 2 := hpos.subset hshort
  have hdiff_mem : e₀ - e₁ ∈ rootSystemTypeB 2 := hpos.subset hlong
  have hin_e₀_diff : ⟪e₀, e₀ - e₁⟫_ℝ = 1 := by
    simp [e₀, e₁, inner_sub_right, EuclideanSpace.inner_single_left]
  have hin_diff_e₁ : ⟪e₀ - e₁, e₁⟫_ℝ = -1 := by
    simp [e₀, e₁, inner_sub_left, EuclideanSpace.inner_single_left]
  have hrefl_e₀ : euclideanReflection (e₀ - e₁) e₀ = e₁ := by
    rw [euclideanReflection_def]
    have hnorm : ‖e₀ - e₁‖ ^ 2 = 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right]
      simp [e₀, e₁, EuclideanSpace.inner_single_left]
      norm_num
    have hinner : ⟪e₀ - e₁, e₀⟫_ℝ = 1 := by
      rw [real_inner_comm]; exact hin_e₀_diff
    rw [hnorm, hinner]
    ext i
    fin_cases i <;> simp [e₀, e₁]
  have he₁_mem : e₁ ∈ rootSystemTypeB 2 := hrefl_e₀ ▸ hR.reflection_mem hdiff_mem he₀_mem
  have hzero_of_orth : ∀ v ∈ rootSystemTypeB 2, ⟪e₀, v⟫_ℝ = 0 → ⟪e₁, v⟫_ℝ = 0 → False := by
    intro v hv h0 h1
    apply hR.ne_zero hv
    ext i
    fin_cases i
    · simpa [e₀, EuclideanSpace.inner_single_left] using h0
    · simpa [e₁, EuclideanSpace.inner_single_left] using h1
  have hmem_e₀ : e₀ ∈ R₁ ∨ e₀ ∈ R₂ := Finset.mem_union.mp (hunion ▸ he₀_mem)
  rcases hmem_e₀ with he₀1 | he₀2
  · right
    have hdiff1 : e₀ - e₁ ∈ R₁ := (Finset.mem_union.mp (hunion ▸ hdiff_mem)).resolve_right
      fun h2 ↦ by linarith [horth e₀ he₀1 (e₀ - e₁) h2]
    have he₁1 : e₁ ∈ R₁ := (Finset.mem_union.mp (hunion ▸ he₁_mem)).resolve_right
      fun h2 ↦ by linarith [horth (e₀ - e₁) hdiff1 e₁ h2]
    exact Finset.eq_empty_iff_forall_notMem.mpr fun v hv2 ↦
      hzero_of_orth v (hunion ▸ Finset.mem_union_right _ hv2)
        (horth e₀ he₀1 v hv2) (horth e₁ he₁1 v hv2)
  · left
    have hdiff2 : e₀ - e₁ ∈ R₂ := (Finset.mem_union.mp (hunion ▸ hdiff_mem)).resolve_left
      fun h1 ↦ by linarith [horth (e₀ - e₁) h1 e₀ he₀2, real_inner_comm (e₀ - e₁) e₀]
    have he₁2 : e₁ ∈ R₂ := (Finset.mem_union.mp (hunion ▸ he₁_mem)).resolve_left
      fun h1 ↦ by linarith [horth e₁ h1 (e₀ - e₁) hdiff2, real_inner_comm e₁ (e₀ - e₁)]
    exact Finset.eq_empty_iff_forall_notMem.mpr fun v hv1 ↦
      hzero_of_orth v (hunion ▸ Finset.mem_union_left _ hv1)
        (by rw [real_inner_comm]; exact horth v hv1 e₀ he₀2)
        (by rw [real_inner_comm]; exact horth v hv1 e₁ he₁2)

/-! ### Example 2.2 (`Example_1`): Time-Dependent Bessel Process and CIR Model -/

/-- **Example 2.2 (`Example_1`, L278–292, repaired)**: With $d = 1$, $R_+ = \{e_0\}$,
$\sigma(t, x) = \sigma_0(t)$, $b(t, x) = \lambda(t) x$, $k(t, \alpha) = k_0(t)$, and uniformly
bounded $|\lambda(t)| \le M_{\mathrm{lam}}$ on $[0, T]$ (repairing the paper's $L^1([0, T])$
assumption), Assumption 1 holds and the Dunkl drift simplifies to $f_k(t, x)_0 = k_0(t) / x_0$. -/
theorem example1_bessel_assump1 {r : ℕ} {T : ℝ≥0}
    {σ₀ : ℝ≥0 → Matrix (Fin 1) (Fin r) ℝ} {lam k₀ : ℝ≥0 → ℝ}
    (hσ_meas : ∀ j : Fin r, Measurable (fun t ↦ σ₀ t 0 j))
    (hlam_meas : Measurable lam) (hk_meas : Measurable k₀)
    (hk_pos : ∀ t ≤ T, 0 < k₀ t)
    (hσ_le : ∀ t ≤ T, sigmaBar (fun t _ ↦ σ₀ t) t 0 ^ 2 ≤ 2 * k₀ t)
    (hk_bdd : ∃ Mk ≥ 0, ∀ t ≤ T, k₀ t ≤ Mk)
    (hlam_bdd : ∃ Mlam ≥ 0, ∀ t ≤ T, |lam t| ≤ Mlam) :
    Assump1 rootSystemA1Pos T (fun t x ↦ lam t • x) (fun t _ ↦ σ₀ t) (fun t _ ↦ k₀ t) ∧
    ∀ t x, (fK rootSystemA1Pos (fun t _ ↦ k₀ t) t x).ofLp 0 = k₀ t / x.ofLp 0 := by
  rcases hlam_bdd with ⟨Mlam, hMlam_nn, hMlam⟩
  refine ⟨?_, fK_A1_coord k₀⟩
  refine
    { b_meas := (hlam_meas.comp measurable_fst).smul measurable_snd
      sigma_meas := fun i j ↦ by fin_cases i; exact (hσ_meas j).comp measurable_fst
      k_meas := fun _ _ ↦ hk_meas
      k_pos := fun t ht _ _ ↦ hk_pos t ht
      b_lip := ⟨Mlam, hMlam_nn, fun t ht x y ↦ by
        rw [← smul_sub, norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hMlam t ht) (norm_nonneg _)⟩
      b_zero_bdd := ⟨0, le_rfl, fun _ _ ↦ by simp⟩
      sigma_lip := ⟨0, le_rfl, fun _ _ _ _ ↦ by simp⟩
      sigmaBar_sq_le := fun t ht _ _ x ↦ by
        have hbar : sigmaBar (fun t _ ↦ σ₀ t) t x = sigmaBar (fun t _ ↦ σ₀ t) t 0 :=
          sigmaBar_congr_matrix rfl
        rw [hbar]
        exact hσ_le t ht
      k_bdd := fun _ _ ↦ hk_bdd
      drift_chamber := ⟨fun _ ↦ Mlam, fun _ _ ↦ hMlam_nn, integrableOn_const_Iic_nnvolume T Mlam,
        fun t ht α hα x hx ↦ by
          have hpos := (mem_openWeylChamber_iff.mp hx) α hα
          rw [inner_neg_right, real_inner_smul_right, neg_div,
            mul_div_cancel_right₀ _ hpos.ne']
          exact (neg_le_abs (lam t)).trans (hMlam t ht)⟩
      weighted_harmonic := fun _ _ _ hx ↦
        sum_multiplicity_norm_sq_div_inner_sq_eq isEuclideanRootSystem_A1 isPositiveSystem_A1
          ((isMultiplicityFun_iff _ _).mpr fun _ _ _ _ ↦ rfl) hx }

/-- **Example 2.2 (`Example_1`)**: Applying Itô's formula to $Y(t) = X(t)^2$ for a
time-dependent Bessel solution `X` yields the time-dependent Cox--Ingersoll--Ross SDE
$dY(t) = 2\sqrt{Y(t)}\,\sigma_0(t)\,dB(t) + (2 k_0(t) + |\sigma_0(t)|^2 + 2\lambda(t) Y(t))\,dt$. -/
theorem example1_cir_ito_sde {r : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {P : Measure Ω}
    {B : Fin r → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j : Fin r, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    {T : ℝ≥0} {σ₀ : ℝ≥0 → Matrix (Fin 1) (Fin r) ℝ} {lam k₀ : ℝ≥0 → ℝ}
    {ξ : EuclideanSpace ℝ (Fin 1)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)}
    (hX : IsRadialDunklSolution hB rootSystemA1Pos T
      (fun t x ↦ lam t • x) (fun t _ ↦ σ₀ t) (fun t _ ↦ k₀ t) ξ X) :
    let Y : ℝ≥0 → Ω → ℝ := fun t ω ↦ (X t ω).ofLp 0 ^ 2
    ∀ᵐ ω ∂P, ∀ t ≤ T,
      Y t ω = (ξ.ofLp 0) ^ 2 +
        multiLocalItoIntegral hB
          (fun j s ω' ↦ 2 * Real.sqrt (Y s ω') * if s ≤ T then σ₀ s 0 j else 0) t ω +
        ∫ s in Set.Iic t, (2 * k₀ s + frobNorm (σ₀ s) ^ 2 + 2 * lam s * Y s ω) ∂nnvolume := by
  intro Y
  rcases (isRadialDunklSolution_iff hB rootSystemA1Pos T
    (fun t x ↦ lam t • x) (fun t _ ↦ σ₀ t) (fun t _ ↦ k₀ t) ξ X).mp hX with ⟨hX_ch, hX_sde⟩
  have hX_pos : ∀ᵐ ω ∂P, ∀ s ≤ T, 0 < (X s ω).ofLp 0 :=
    hX_ch.mono fun _ hω s hs ↦ (mem_openWeylChamber_A1_iff _).mp (hω s hs)
  have hX₀_pred : IsStronglyPredictable ℱ (fun s ω ↦ (X s ω).ofLp 0) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact (EuclideanSpace.proj (0 : Fin 1)).continuous.comp_stronglyMeasurable
      hX_sde.isStronglyPredictable
  have hX₀_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ (X t ω).ofLp 0) :=
    hX_sde.ae_continuous.mono fun _ h ↦ (EuclideanSpace.proj (0 : Fin 1)).continuous.comp h
  have hX0_eq : ∀ᵐ ω ∂P, (X 0 ω).ofLp 0 = ξ.ofLp 0 :=
    (hX_sde.zero_ae_eq hc).mono fun _ h ↦
      congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) h
  have hX₀_sde : ∀ᵐ ω ∂P, ∀ t ≤ T,
      (X t ω).ofLp 0 = (X 0 ω).ofLp 0 +
        multiLocalItoIntegral hB
          (fun j s ω' ↦ clipTime T (fun u _ ↦ σ₀ u) s (X s ω') 0 j) t ω +
        ∫ s in Set.Iic t,
          (lam s • X s ω + fK rootSystemA1Pos (fun u _ ↦ k₀ u) s (X s ω)).ofLp 0 ∂nnvolume := by
    filter_upwards [hX_sde.ae_eq_coord 0, hX0_eq] with ω hω h0 t ht
    have h1 := hω t ht
    rw [h0]
    linarith
  have hito := hB.ito_formula_contDiff_multi_predictable hc
    (f := fun u : ℝ ↦ u ^ 2) (contDiff_id.pow 2) (T := T) hX₀_pred hX₀_cont
    (fun j ↦ hX_sde.locallyBrownianIntegrable_diff 0 j) (hX_sde.ae_integrableOn_drift 0) hX₀_sde
  have hstoch := multiLocalItoIntegral_sq_sqrt_congr hB hc (0 : Fin 1)
    hX_sde.isStronglyPredictable hX_sde.ae_continuous hX_pos
    (fun j ↦ hX_sde.locallyBrownianIntegrable_diff 0 j)
  have hderiv1 : ∀ u : ℝ, deriv (fun z : ℝ ↦ z ^ 2) u = 2 * u := fun u ↦
    (by simpa using hasDerivAt_pow 2 u : HasDerivAt (fun z : ℝ ↦ z ^ 2) (2 * u) u).deriv
  have hderiv2 : ∀ u : ℝ, deriv (deriv (fun z : ℝ ↦ z ^ 2)) u = 2 := fun u ↦ by
    have hfun : deriv (fun z : ℝ ↦ z ^ 2) = fun z : ℝ ↦ 2 * z := funext hderiv1
    rw [hfun]
    simp
  filter_upwards [hito, hstoch, hX0_eq, hX_pos] with ω hitoω hstochω h0 hpos t ht
  have h1 := hitoω t ht
  rw [h0, hstochω t] at h1
  have hint :
      ∫ s in Set.Iic t,
        (deriv (fun u : ℝ ↦ u ^ 2) ((X s ω).ofLp 0) *
            (lam s • X s ω + fK rootSystemA1Pos (fun u _ ↦ k₀ u) s (X s ω)).ofLp 0 +
          1 / 2 * deriv (deriv (fun u : ℝ ↦ u ^ 2)) ((X s ω).ofLp 0) *
            ∑ j : Fin r, clipTime T (fun u _ ↦ σ₀ u) s (X s ω) 0 j ^ 2) ∂nnvolume =
      ∫ s in Set.Iic t, (2 * k₀ s + frobNorm (σ₀ s) ^ 2 + 2 * lam s * Y s ω) ∂nnvolume := by
    refine setIntegral_congr_fun measurableSet_Iic fun s hs ↦ ?_
    have hsT : s ≤ T := hs.trans ht
    have hxs_ne : (X s ω).ofLp 0 ≠ 0 := (hpos s hsT).ne'
    have hfK0 := fK_A1_coord k₀ s (X s ω)
    have hfrob : ∑ j : Fin r, (σ₀ s 0 j) ^ 2 = frobNorm (σ₀ s) ^ 2 := by
      rw [frobNorm_sq, Fin.sum_univ_one]
    simp only [hderiv1, hderiv2, clipTime_of_le hsT, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, hfK0, hfrob, Y]
    field_simp [hxs_ne]
    ring
  rw [hint] at h1
  dsimp only [Y]
  linarith

/-- **Erratum #1 Counterexample for `Example_1` (L291)**: Taking $T = 1$, $d = r = 1$,
$\sigma_0 \equiv 1$, $k_0 \equiv 1$, and $\lambda(t) = t^{-1/2}$ for $t > 0$ ($\lambda(0) = 0$),
all hypotheses stated in `Example_1` hold — including $\int_0^1 |\lambda(t)|\,dt < \infty$ —
yet Assumption 1(i) (`b_lip`) fails as $t \to 0^+$. -/
theorem erratum_example1_unbounded_lambda_not_assump1 :
    let lam : ℝ≥0 → ℝ := fun t ↦ if t = 0 then 0 else (t : ℝ) ^ (-1 / 2 : ℝ)
    Measurable lam ∧
    IntegrableOn (fun t ↦ |lam t|) (Set.Iic (1 : ℝ≥0)) nnvolume ∧
    (∀ t ≤ (1 : ℝ≥0), sigmaBar
      (fun (_ : ℝ≥0) (_ : EuclideanSpace ℝ (Fin 1)) ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) t 0 ^ 2 ≤
      2 * (1 : ℝ)) ∧
    (∃ Mk ≥ 0, ∀ t ≤ (1 : ℝ≥0), (1 : ℝ) ≤ Mk) ∧
    ¬ Assump1 rootSystemA1Pos 1 (fun t x ↦ lam t • x)
      (fun _ _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ _ ↦ 1) := by
  refine ⟨measurable_invSqrt, integrableOn_abs_invSqrt, fun t _ ↦ ?_,
    ⟨1, zero_le_one, fun _ _ ↦ le_rfl⟩, fun hA ↦ not_b_lip_invSqrt (d := 1) one_pos hA.b_lip⟩
  rw [sigmaBar_one_eq_of_pos one_pos]
  norm_num

/-! ### Example 2.3 (`Example_2`): Type $A_{d-1}$ Non-Colliding Particle System -/

/-- **Example 2.3 (`Example_2`, L304–323)**: For $R_+ = \{e_i - e_j \mid i < j\}$ of type
$A_{d-1}$ and uniform-in-root multiplicity $k(t, \alpha) = k_0(t)$, Lipschitz coefficients `(b, σ)`
with $b(\cdot, 0)$ and $k_0$ bounded, $\overline{\sigma}(t, x)^2 \le 2 k_0(t)$, and monotone
drift $b_j(t, x) \le b_i(t, x)$ for $i < j$ satisfy Assumption 1 (with boundary drift bound
$K \equiv 0$). -/
theorem example2_typeA_assump1 {d r : ℕ} {T : ℝ≥0}
    {b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {k₀ : ℝ≥0 → ℝ}
    (hb_meas : Measurable (Function.uncurry b))
    (hσ_meas : ∀ i j, Measurable (fun p : ℝ≥0 × EuclideanSpace ℝ (Fin d) ↦ σ p.1 p.2 i j))
    (hk_meas : Measurable k₀)
    (hk_pos : ∀ t ≤ T, 0 < k₀ t)
    (hb_lip : ∃ Lb ≥ 0, ∀ t ≤ T, ∀ x y, ‖b t x - b t y‖ ≤ Lb * ‖x - y‖)
    (hb_zero : ∃ M ≥ 0, ∀ t ≤ T, ‖b t 0‖ ≤ M)
    (hσ_lip : ∃ Lσ ≥ 0, ∀ t ≤ T, ∀ x y, frobNorm (σ t x - σ t y) ≤ Lσ * ‖x - y‖)
    (hσ_le : ∀ t ≤ T, ∀ x, sigmaBar σ t x ^ 2 ≤ 2 * k₀ t)
    (hk_bdd : ∃ Mk ≥ 0, ∀ t ≤ T, k₀ t ≤ Mk)
    (hb_mono : ∀ t ≤ T, ∀ x ∈ openWeylChamber (rootSystemTypeAPos d),
      ∀ i j : Fin d, i < j → (b t x).ofLp j ≤ (b t x).ofLp i) :
    Assump1 (rootSystemTypeAPos d) T b σ (fun t _ ↦ k₀ t) where
  b_meas := hb_meas
  sigma_meas := hσ_meas
  k_meas _ _ := hk_meas
  k_pos t ht _ _ := hk_pos t ht
  b_lip := hb_lip
  b_zero_bdd := hb_zero
  sigma_lip := hσ_lip
  sigmaBar_sq_le t ht _ _ x := hσ_le t ht x
  k_bdd _ _ := hk_bdd
  drift_chamber := ⟨fun _ ↦ 0, fun _ _ ↦ le_rfl, integrableOn_zero, fun t ht α hα x hx ↦ by
    have hpos := (mem_openWeylChamber_iff.mp hx) α hα
    rcases mem_rootSystemTypeAPos_iff.mp hα with ⟨i, j, hij, rfl⟩
    have hnum : ⟪EuclideanSpace.single i (1 : ℝ) - EuclideanSpace.single j 1, -b t x⟫_ℝ ≤ 0 := by
      simp only [inner_neg_right, inner_sub_left, EuclideanSpace.inner_single_left,
        RCLike.conj_to_real, one_mul]
      linarith [hb_mono t ht x hx i j hij]
    exact div_nonpos_of_nonpos_of_nonneg hnum hpos.le⟩
  weighted_harmonic _ _ _ hx :=
    sum_multiplicity_norm_sq_div_inner_sq_eq (isEuclideanRootSystem_typeA d)
      (isPositiveSystem_typeA d) ((isMultiplicityFun_iff _ _).mpr fun _ _ _ _ ↦ rfl) hx

/-- Coordinate formula \eqref{Type_A} for the type $A_{d-1}$ Dunkl repulsion drift:
$f_k(t, x)_i = \sum_{j \ne i} \frac{k_0(t)}{x_i - x_j}$. -/
theorem example2_typeA_drift_coord {d : ℕ} (k₀ : ℝ≥0 → ℝ) (t : ℝ≥0)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (fK (rootSystemTypeAPos d) (fun t _ ↦ k₀ t) t x).ofLp i =
      ∑ j ∈ Finset.univ.erase i, k₀ t / (x.ofLp i - x.ofLp j) := by
  let S : Finset (Fin d × Fin d) :=
    (Finset.univ ×ˢ Finset.univ).filter fun p : Fin d × Fin d ↦ p.1 < p.2
  have hA_eq : rootSystemTypeAPos d =
      S.image fun p ↦ EuclideanSpace.single p.1 (1 : ℝ) - EuclideanSpace.single p.2 1 := by
    ext α
    simp [mem_rootSystemTypeAPos_iff, S, eq_comm]
  have hinj : Set.InjOn (fun p : Fin d × Fin d ↦
      EuclideanSpace.single p.1 (1 : ℝ) - EuclideanSpace.single p.2 1)
      (S : Set (Fin d × Fin d)) := by
    intro p hp q hq heq
    have hp_lt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    have hq_lt : q.1 < q.2 := (Finset.mem_filter.mp hq).2
    have h1 : p.1 = q.1 := by
      have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp p.1) heq
      simp only [PiLp.sub_apply, PiLp.single_apply, ↓reduceIte,
        ite_eq_right hp_lt.ne, sub_zero] at hcoord
      by_cases h : q.1 = p.1
      · exact h.symm
      · by_cases h' : q.2 = p.1 <;> simp [Ne.symm h, h', Ne.symm] at hcoord
        linarith
    have h2 : p.2 = q.2 := by
      have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp p.2) heq
      simp only [PiLp.sub_apply, PiLp.single_apply, ↓reduceIte,
        ite_eq_right hp_lt.ne', zero_sub] at hcoord
      by_cases h : q.2 = p.2
      · exact h.symm
      · by_cases h' : q.1 = p.2 <;> simp [Ne.symm h, h', Ne.symm] at hcoord
        linarith
    exact Prod.ext h1 h2
  have hsum : (fK (rootSystemTypeAPos d) (fun t _ ↦ k₀ t) t x).ofLp i =
      ∑ p ∈ S, (k₀ t / (x.ofLp p.1 - x.ofLp p.2)) *
        ((if i = p.1 then (1 : ℝ) else 0) - if i = p.2 then 1 else 0) := by
    rw [fK_def, hA_eq, Finset.sum_image hinj]
    change (EuclideanSpace.proj i) (∑ p ∈ S, _) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    change ((k₀ t / ⟪EuclideanSpace.single p.1 (1 : ℝ) - EuclideanSpace.single p.2 1, x⟫_ℝ) •
      (EuclideanSpace.single p.1 (1 : ℝ) - EuclideanSpace.single p.2 1)).ofLp i = _
    simp [smul_eq_mul, inner_sub_left, EuclideanSpace.inner_single_left, PiLp.sub_apply,
      PiLp.single_apply]
  rw [hsum]
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  have hfirst : ∑ p ∈ S, (k₀ t / (x.ofLp p.1 - x.ofLp p.2)) * (if i = p.1 then (1 : ℝ) else 0) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ i < j), k₀ t / (x.ofLp i - x.ofLp j) := by
    have hite : ∑ p ∈ S, (k₀ t / (x.ofLp p.1 - x.ofLp p.2)) * (if i = p.1 then (1 : ℝ) else 0) =
        ∑ p ∈ S.filter (fun p ↦ i = p.1), k₀ t / (x.ofLp p.1 - x.ofLp p.2) := by
      rw [Finset.sum_filter (s := S) (p := fun p ↦ i = p.1)]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      split_ifs <;> ring
    rw [hite]
    refine Finset.sum_bij (fun p _ ↦ p.2) ?_ ?_ ?_ ?_
    · intro p hp
      have h1 := Finset.mem_filter.mp hp
      have h2 := Finset.mem_filter.mp h1.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.2 ▸ h2.2⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      exact Prod.ext ((Finset.mem_filter.mp hp₁).2.symm.trans (Finset.mem_filter.mp hp₂).2) heq
    · intro j hj
      have hij : i < j := (Finset.mem_filter.mp hj).2
      exact ⟨(i, j), Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hij⟩,
          rfl⟩, rfl⟩
    · intro p hp
      rw [← (Finset.mem_filter.mp hp).2]
  have hsecond : ∑ p ∈ S, (k₀ t / (x.ofLp p.1 - x.ofLp p.2)) * (if i = p.2 then (1 : ℝ) else 0) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ j < i), -(k₀ t / (x.ofLp i - x.ofLp j)) := by
    have hite : ∑ p ∈ S, (k₀ t / (x.ofLp p.1 - x.ofLp p.2)) * (if i = p.2 then (1 : ℝ) else 0) =
        ∑ p ∈ S.filter (fun p ↦ i = p.2), k₀ t / (x.ofLp p.1 - x.ofLp p.2) := by
      rw [Finset.sum_filter (s := S) (p := fun p ↦ i = p.2)]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      split_ifs <;> ring
    rw [hite]
    refine Finset.sum_bij (fun p _ ↦ p.1) ?_ ?_ ?_ ?_
    · intro p hp
      have h1 := Finset.mem_filter.mp hp
      have h2 := Finset.mem_filter.mp h1.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.2 ▸ h2.2⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      exact Prod.ext heq ((Finset.mem_filter.mp hp₁).2.symm.trans (Finset.mem_filter.mp hp₂).2)
    · intro j hj
      have hji : j < i := (Finset.mem_filter.mp hj).2
      exact ⟨(j, i), Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hji⟩,
          rfl⟩, rfl⟩
    · intro p hp
      rw [← (Finset.mem_filter.mp hp).2, ← div_neg, neg_sub]
  rw [hfirst, hsecond, Finset.sum_neg_distrib, sub_neg_eq_add]
  have hdisj : Disjoint (Finset.univ.filter fun j : Fin d ↦ i < j)
      (Finset.univ.filter fun j : Fin d ↦ j < i) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2
  have hunion : (Finset.univ.filter fun j : Fin d ↦ i < j) ∪
      (Finset.univ.filter fun j : Fin d ↦ j < i) = Finset.univ.erase i := by
    ext j
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
      and_true]
    exact ⟨fun h ↦ h.elim ne_of_gt ne_of_lt, fun h ↦ (lt_or_gt_of_ne h).symm⟩
  rw [← Finset.sum_union hdisj, hunion]

/-! ### Example 2.4 (`Example_3`): Type $B_d$ Particle System and Wishart Processes -/

private lemma typeBPos_mem_long_or_short {d : ℕ} {α : EuclideanSpace ℝ (Fin d)}
    (hα : α ∈ rootSystemTypeBPos d) :
    α ∈ rootSystemTypeBLong d ∨ α ∈ rootSystemTypeBShort d :=
  Finset.mem_union.mp (rootSystemTypeB_eq_union d ▸ (isPositiveSystem_typeB d).subset hα)

/-- **Example 2.4 (`Example_3`, repaired)**: For the type $B_d$ positive root system,
two-parameter multiplicity $k(t, \alpha) = k_1(t)\mathbf{1}_{R_+^1}(\alpha) +
k_2(t)\mathbf{1}_{R_+^2}(\alpha)$, time-only diffusion $\sigma(t, x) = \sigma_0(t)$, and linear
drift $b(t, x) = \lambda(t) x$ with uniformly bounded $|\lambda(t)| \le M_{\mathrm{lam}}$ on
$[0, T]$ (repairing the paper's $L^1([0, T])$ assumption), Assumption 1 (`Assump1`) holds. -/
theorem example3_typeB_assump1 {d r : ℕ} {T : ℝ≥0}
    {σ₀ : ℝ≥0 → Matrix (Fin d) (Fin r) ℝ} {lam k₁ k₂ : ℝ≥0 → ℝ}
    (hσ_meas : ∀ i j, Measurable (fun t ↦ σ₀ t i j))
    (hlam_meas : Measurable lam) (hk₁_meas : Measurable k₁) (hk₂_meas : Measurable k₂)
    (hk₁_pos : ∀ t ≤ T, 0 < k₁ t) (hk₂_pos : ∀ t ≤ T, 0 < k₂ t)
    (hσ_le : ∀ t ≤ T, sigmaBar (fun t _ ↦ σ₀ t) t 0 ^ 2 ≤ 2 * min (k₁ t) (k₂ t))
    (hk₁_bdd : ∃ M₁ ≥ 0, ∀ t ≤ T, k₁ t ≤ M₁)
    (hk₂_bdd : ∃ M₂ ≥ 0, ∀ t ≤ T, k₂ t ≤ M₂)
    (hlam_bdd : ∃ Mlam ≥ 0, ∀ t ≤ T, |lam t| ≤ Mlam) :
    Assump1 (rootSystemTypeBPos d) T (fun t x ↦ lam t • x) (fun t _ ↦ σ₀ t)
      (fun t α ↦ typeBMultiplicity d (k₁ t) (k₂ t) α) := by
  rcases hlam_bdd with ⟨Mlam, hMlam_nn, hMlam⟩
  refine
    { b_meas := (hlam_meas.comp measurable_fst).smul measurable_snd
      sigma_meas := fun i j ↦ (hσ_meas i j).comp measurable_fst
      k_meas := fun α hα ↦ by
        rcases typeBPos_mem_long_or_short hα with hL | hS
        · simpa only [typeBMultiplicity_of_mem_long _ _ hL] using hk₁_meas
        · simpa only [typeBMultiplicity_of_mem_short _ _ hS] using hk₂_meas
      k_pos := fun t ht α hα ↦ by
        rcases typeBPos_mem_long_or_short hα with hL | hS
        · rw [typeBMultiplicity_of_mem_long _ _ hL]; exact hk₁_pos t ht
        · rw [typeBMultiplicity_of_mem_short _ _ hS]; exact hk₂_pos t ht
      b_lip := ⟨Mlam, hMlam_nn, fun t ht x y ↦ by
        rw [← smul_sub, norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hMlam t ht) (norm_nonneg _)⟩
      b_zero_bdd := ⟨0, le_rfl, fun _ _ ↦ by simp⟩
      sigma_lip := ⟨0, le_rfl, fun _ _ _ _ ↦ by simp⟩
      sigmaBar_sq_le := fun t ht α hα x ↦ by
        have hbar : sigmaBar (fun t _ ↦ σ₀ t) t x = sigmaBar (fun t _ ↦ σ₀ t) t 0 :=
          sigmaBar_congr_matrix rfl
        rw [hbar]
        rcases typeBPos_mem_long_or_short hα with hL | hS
        · rw [typeBMultiplicity_of_mem_long _ _ hL]
          linarith [hσ_le t ht, min_le_left (k₁ t) (k₂ t)]
        · rw [typeBMultiplicity_of_mem_short _ _ hS]
          linarith [hσ_le t ht, min_le_right (k₁ t) (k₂ t)]
      k_bdd := fun α hα ↦ by
        rcases typeBPos_mem_long_or_short hα with hL | hS
        · simpa only [typeBMultiplicity_of_mem_long _ _ hL] using hk₁_bdd
        · simpa only [typeBMultiplicity_of_mem_short _ _ hS] using hk₂_bdd
      drift_chamber := ⟨fun _ ↦ Mlam, fun _ _ ↦ hMlam_nn, integrableOn_const_Iic_nnvolume T Mlam,
        fun t ht α hα x hx ↦ by
          have hpos := (mem_openWeylChamber_iff.mp hx) α hα
          rw [inner_neg_right, real_inner_smul_right, neg_div,
            mul_div_cancel_right₀ _ hpos.ne']
          exact (neg_le_abs (lam t)).trans (hMlam t ht)⟩
      weighted_harmonic := fun t _ _ hx ↦
        sum_multiplicity_norm_sq_div_inner_sq_eq (isEuclideanRootSystem_typeB d)
          (isPositiveSystem_typeB d) (isMultiplicityFun_typeB_twoParam d (k₁ t) (k₂ t)) hx }

/-- Coordinate formula \eqref{Type_B} for the type $B_d$ Dunkl repulsion drift:
$f_k(t, x)_i = \sum_{j \ne i} \left(\frac{k_1(t)}{x_i - x_j} + \frac{k_1(t)}{x_i + x_j}\right) +
\frac{k_2(t)}{x_i}$. -/
theorem example3_typeB_drift_coord {d : ℕ} (k₁ k₂ : ℝ≥0 → ℝ) (t : ℝ≥0)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (fK (rootSystemTypeBPos d) (fun t α ↦ typeBMultiplicity d (k₁ t) (k₂ t) α) t x).ofLp i =
      (∑ j ∈ Finset.univ.erase i,
        (k₁ t / (x.ofLp i - x.ofLp j) + k₁ t / (x.ofLp i + x.ofLp j))) +
      k₂ t / x.ofLp i := by
  let S : Finset (Fin d × Fin d) :=
    (Finset.univ ×ˢ Finset.univ).filter fun p : Fin d × Fin d ↦ p.1 < p.2
  let Rminus : Finset (EuclideanSpace ℝ (Fin d)) := rootSystemTypeAPos d
  let Rplus : Finset (EuclideanSpace ℝ (Fin d)) :=
    S.image fun p ↦ EuclideanSpace.single p.1 (1 : ℝ) + EuclideanSpace.single p.2 1
  let Rshort : Finset (EuclideanSpace ℝ (Fin d)) :=
    Finset.univ.image fun a : Fin d ↦ EuclideanSpace.single a (1 : ℝ)
  have hunion_B : rootSystemTypeBPos d = (Rminus ∪ Rplus) ∪ Rshort := by
    ext α
    simp only [mem_rootSystemTypeBPos_iff, Finset.mem_union, Rminus, mem_rootSystemTypeAPos_iff,
      Rplus, Rshort, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      true_and, Prod.exists, S, eq_comm]
    exact or_assoc.symm
  have hsum_single (a : Fin d) :
      ∑ m : Fin d, (EuclideanSpace.single a (1 : ℝ)).ofLp m = 1 := by
    simp [PiLp.single_apply]
  have hsum_Rminus : ∀ α ∈ Rminus, ∑ m : Fin d, α.ofLp m = 0 := by
    intro α hα
    rcases mem_rootSystemTypeAPos_iff.mp hα with ⟨a, b, _, rfl⟩
    simp only [PiLp.sub_apply, Finset.sum_sub_distrib, hsum_single, sub_self]
  have hsum_Rplus : ∀ α ∈ Rplus, ∑ m : Fin d, α.ofLp m = 2 := by
    intro α hα
    rcases Finset.mem_image.mp hα with ⟨p, _, rfl⟩
    simp only [PiLp.add_apply, Finset.sum_add_distrib, hsum_single]
    norm_num
  have hsum_Rshort : ∀ α ∈ Rshort, ∑ m : Fin d, α.ofLp m = 1 := by
    intro α hα
    rcases Finset.mem_image.mp hα with ⟨a, _, rfl⟩
    exact hsum_single a
  have hdisj_mp : Disjoint Rminus Rplus :=
    Finset.disjoint_left.mpr fun α h1 h2 ↦ by linarith [hsum_Rminus α h1, hsum_Rplus α h2]
  have hdisj_ls : Disjoint (Rminus ∪ Rplus) Rshort :=
    Finset.disjoint_left.mpr fun α h1 h2 ↦ by
      rcases Finset.mem_union.mp h1 with hm | hp
      · linarith [hsum_Rminus α hm, hsum_Rshort α h2]
      · linarith [hsum_Rplus α hp, hsum_Rshort α h2]
  have hterm_minus :
      (∑ α ∈ Rminus,
        (typeBMultiplicity d (k₁ t) (k₂ t) α / ⟪α, x⟫_ℝ) • α).ofLp i =
      ∑ j ∈ Finset.univ.erase i, k₁ t / (x.ofLp i - x.ofLp j) := by
    have hcongr : ∑ α ∈ Rminus, (typeBMultiplicity d (k₁ t) (k₂ t) α / ⟪α, x⟫_ℝ) • α =
        fK (rootSystemTypeAPos d) (fun t _ ↦ k₁ t) t x := by
      rw [fK_def]
      refine Finset.sum_congr rfl fun α hα ↦ ?_
      rcases mem_rootSystemTypeAPos_iff.mp hα with ⟨a, b, hab, rfl⟩
      have hL : EuclideanSpace.single a (1 : ℝ) - EuclideanSpace.single b 1 ∈
          rootSystemTypeBLong d :=
        mem_rootSystemTypeBLong_iff.mpr
          ⟨a, b, 1, -1, hab.ne, Or.inl rfl, Or.inr rfl, by simp [sub_eq_add_neg]⟩
      rw [typeBMultiplicity_of_mem_long _ _ hL]
    rw [hcongr]
    exact example2_typeA_drift_coord k₁ t x i
  have hterm_plus :
      (∑ α ∈ Rplus,
        (typeBMultiplicity d (k₁ t) (k₂ t) α / ⟪α, x⟫_ℝ) • α).ofLp i =
      ∑ j ∈ Finset.univ.erase i, k₁ t / (x.ofLp i + x.ofLp j) := by
    have hinj : Set.InjOn (fun p : Fin d × Fin d ↦
        EuclideanSpace.single p.1 (1 : ℝ) + EuclideanSpace.single p.2 1)
        (S : Set (Fin d × Fin d)) := by
      intro p hp q hq heq
      have hp_lt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      have hq_lt : q.1 < q.2 := (Finset.mem_filter.mp hq).2
      have hmem1 : p.1 = q.1 ∨ p.1 = q.2 := by
        have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp p.1) heq
        simp only [PiLp.add_apply, PiLp.single_apply, ↓reduceIte,
          ite_eq_right hp_lt.ne, add_zero] at hcoord
        by_cases h1 : p.1 = q.1
        · exact Or.inl h1
        · by_cases h2 : p.1 = q.2
          · exact Or.inr h2
          · simp [h1, h2] at hcoord
      have hmem2 : p.2 = q.1 ∨ p.2 = q.2 := by
        have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp p.2) heq
        simp only [PiLp.add_apply, PiLp.single_apply, ↓reduceIte,
          ite_eq_right hp_lt.ne', zero_add] at hcoord
        by_cases h1 : p.2 = q.1
        · exact Or.inl h1
        · by_cases h2 : p.2 = q.2
          · exact Or.inr h2
          · simp [h1, h2] at hcoord
      rcases hmem1 with h1 | h1 <;> rcases hmem2 with h2 | h2
      · exact absurd (h1.trans h2.symm) hp_lt.ne
      · exact Prod.ext h1 h2
      · exact absurd (lt_trans hp_lt (h2 ▸ hq_lt)) (by rw [h1]; exact lt_irrefl _)
      · exact absurd (h1.trans h2.symm) hp_lt.ne
    have hsum_p : (∑ α ∈ Rplus,
        (typeBMultiplicity d (k₁ t) (k₂ t) α / ⟪α, x⟫_ℝ) • α).ofLp i =
        ∑ p ∈ S, (k₁ t / (x.ofLp p.1 + x.ofLp p.2)) *
          ((if i = p.1 then (1 : ℝ) else 0) + if i = p.2 then 1 else 0) := by
      rw [Finset.sum_image hinj]
      change (EuclideanSpace.proj i) (∑ p ∈ S, _) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hp_lt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      have hL : EuclideanSpace.single p.1 (1 : ℝ) + EuclideanSpace.single p.2 1 ∈
          rootSystemTypeBLong d :=
        mem_rootSystemTypeBLong_iff.mpr
          ⟨p.1, p.2, 1, 1, hp_lt.ne, Or.inl rfl, Or.inl rfl, by simp⟩
      change ((typeBMultiplicity d (k₁ t) (k₂ t)
          (EuclideanSpace.single p.1 (1 : ℝ) + EuclideanSpace.single p.2 1) /
        ⟪EuclideanSpace.single p.1 (1 : ℝ) + EuclideanSpace.single p.2 1, x⟫_ℝ) •
        (EuclideanSpace.single p.1 (1 : ℝ) + EuclideanSpace.single p.2 1)).ofLp i = _
      rw [typeBMultiplicity_of_mem_long _ _ hL]
      simp only [PiLp.smul_apply, smul_eq_mul, inner_add_left, EuclideanSpace.inner_single_left,
        RCLike.conj_to_real, one_mul, PiLp.add_apply, PiLp.single_apply]
    rw [hsum_p]
    simp_rw [mul_add, Finset.sum_add_distrib]
    have hfirst : ∑ p ∈ S, (k₁ t / (x.ofLp p.1 + x.ofLp p.2)) * (if i = p.1 then (1 : ℝ) else 0) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ i < j), k₁ t / (x.ofLp i + x.ofLp j) := by
      have hite : ∑ p ∈ S, (k₁ t / (x.ofLp p.1 + x.ofLp p.2)) *
            (if i = p.1 then (1 : ℝ) else 0) =
          ∑ p ∈ S.filter (fun p ↦ i = p.1), k₁ t / (x.ofLp p.1 + x.ofLp p.2) := by
        rw [Finset.sum_filter (s := S) (p := fun p ↦ i = p.1)]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        split_ifs <;> ring
      rw [hite]
      refine Finset.sum_bij (fun p _ ↦ p.2) ?_ ?_ ?_ ?_
      · intro p hp
        have h1 := Finset.mem_filter.mp hp
        have h2 := Finset.mem_filter.mp h1.1
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.2 ▸ h2.2⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        exact Prod.ext ((Finset.mem_filter.mp hp₁).2.symm.trans (Finset.mem_filter.mp hp₂).2) heq
      · intro j hj
        have hij : i < j := (Finset.mem_filter.mp hj).2
        exact ⟨(i, j), Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hij⟩,
            rfl⟩, rfl⟩
      · intro p hp
        rw [← (Finset.mem_filter.mp hp).2]
    have hsecond : ∑ p ∈ S, (k₁ t / (x.ofLp p.1 + x.ofLp p.2)) * (if i = p.2 then (1 : ℝ) else 0) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ j < i), k₁ t / (x.ofLp i + x.ofLp j) := by
      have hite : ∑ p ∈ S, (k₁ t / (x.ofLp p.1 + x.ofLp p.2)) *
            (if i = p.2 then (1 : ℝ) else 0) =
          ∑ p ∈ S.filter (fun p ↦ i = p.2), k₁ t / (x.ofLp p.1 + x.ofLp p.2) := by
        rw [Finset.sum_filter (s := S) (p := fun p ↦ i = p.2)]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        split_ifs <;> ring
      rw [hite]
      refine Finset.sum_bij (fun p _ ↦ p.1) ?_ ?_ ?_ ?_
      · intro p hp
        have h1 := Finset.mem_filter.mp hp
        have h2 := Finset.mem_filter.mp h1.1
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.2 ▸ h2.2⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        exact Prod.ext heq ((Finset.mem_filter.mp hp₁).2.symm.trans (Finset.mem_filter.mp hp₂).2)
      · intro j hj
        have hji : j < i := (Finset.mem_filter.mp hj).2
        exact ⟨(j, i), Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hji⟩,
            rfl⟩, rfl⟩
      · intro p hp
        rw [← (Finset.mem_filter.mp hp).2, add_comm]
    rw [hfirst, hsecond]
    have hdisj : Disjoint (Finset.univ.filter fun j : Fin d ↦ i < j)
        (Finset.univ.filter fun j : Fin d ↦ j < i) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2
    have hunion : (Finset.univ.filter fun j : Fin d ↦ i < j) ∪
        (Finset.univ.filter fun j : Fin d ↦ j < i) = Finset.univ.erase i := by
      ext j
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
        and_true]
      exact ⟨fun h ↦ h.elim ne_of_gt ne_of_lt, fun h ↦ (lt_or_gt_of_ne h).symm⟩
    rw [← Finset.sum_union hdisj, hunion]
  have hterm_short :
      (∑ α ∈ Rshort,
        (typeBMultiplicity d (k₁ t) (k₂ t) α / ⟪α, x⟫_ℝ) • α).ofLp i =
      k₂ t / x.ofLp i := by
    have hinj : Set.InjOn (fun a : Fin d ↦ EuclideanSpace.single a (1 : ℝ))
        ((Finset.univ : Finset (Fin d)) : Set (Fin d)) := by
      intro a _ b _ heq
      have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp a) heq
      simp only [PiLp.single_apply, ↓reduceIte] at hcoord
      by_contra hab
      simp [hab] at hcoord
    rw [Finset.sum_image hinj]
    change (EuclideanSpace.proj i) (∑ a : Fin d, _) = _
    rw [map_sum]
    refine (Finset.sum_eq_single i (fun a _ hai ↦ ?_) (by simp)).trans ?_
    · change ((typeBMultiplicity d (k₁ t) (k₂ t) (EuclideanSpace.single a (1 : ℝ)) /
          ⟪EuclideanSpace.single a (1 : ℝ), x⟫_ℝ) •
        EuclideanSpace.single a (1 : ℝ)).ofLp i = 0
      simp [Ne.symm hai]
    · have hS : EuclideanSpace.single i (1 : ℝ) ∈ rootSystemTypeBShort d :=
        mem_rootSystemTypeBShort_iff.mpr ⟨i, 1, Or.inl rfl, by simp⟩
      change ((typeBMultiplicity d (k₁ t) (k₂ t) (EuclideanSpace.single i (1 : ℝ)) /
          ⟪EuclideanSpace.single i (1 : ℝ), x⟫_ℝ) •
        EuclideanSpace.single i (1 : ℝ)).ofLp i = _
      rw [typeBMultiplicity_of_mem_short _ _ hS]
      simp [EuclideanSpace.inner_single_left]
  rw [fK_def, hunion_B, Finset.sum_union hdisj_ls, Finset.sum_union hdisj_mp,
    PiLp.add_apply, PiLp.add_apply, hterm_minus, hterm_plus, hterm_short, Finset.sum_add_distrib]

/-- Algebraic identity relating the type $B_d$ drift to the Wishart repulsion sum on
the open Weyl chamber $\mathbb{W}(B_d)$. -/
theorem example3_wishart_algebra {d : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ openWeylChamber (rootSystemTypeBPos d)) (i : Fin d) :
    ∑ j ∈ Finset.univ.erase i, (1 / (x.ofLp i - x.ofLp j) + 1 / (x.ofLp i + x.ofLp j)) =
      (1 / x.ofLp i) *
        ∑ j ∈ Finset.univ.erase i,
          (x.ofLp i ^ 2 + x.ofLp j ^ 2) / (x.ofLp i ^ 2 - x.ofLp j ^ 2) +
      ((d : ℝ) - 1) / x.ofLp i := by
  have hB := (mem_openWeylChamber_typeB_iff x).mp hx
  have hxi_pos : 0 < x.ofLp i := hB.2 i
  have hcard : ((Finset.univ.erase i).card : ℝ) = (d : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    have hd : 1 ≤ d := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Fin.pos i).ne')
    rw [Nat.cast_sub hd, Nat.cast_one]
  have hconst : ((d : ℝ) - 1) / x.ofLp i = ∑ _j ∈ Finset.univ.erase i, (1 / x.ofLp i) := by
    rw [Finset.sum_const, nsmul_eq_mul, hcard, mul_one_div]
  rw [Finset.mul_sum, hconst, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hji : j ≠ i := (Finset.mem_erase.mp hj).1
  have hxj_pos : 0 < x.ofLp j := hB.2 j
  have hsub_ne : x.ofLp i - x.ofLp j ≠ 0 := by
    rcases lt_or_gt_of_ne hji with hlt | hgt
    · linarith [hB.1 j i hlt]
    · linarith [hB.1 i j hgt]
  have hadd_ne : x.ofLp i + x.ofLp j ≠ 0 := by linarith
  have hsq_ne : x.ofLp i ^ 2 - x.ofLp j ^ 2 ≠ 0 := by
    have hfac : x.ofLp i ^ 2 - x.ofLp j ^ 2 = (x.ofLp i - x.ofLp j) * (x.ofLp i + x.ofLp j) := by
      ring
    rw [hfac]
    exact mul_ne_zero hsub_ne hadd_ne
  field_simp [hxi_pos.ne', hsub_ne, hadd_ne, hsq_ne]
  ring

/-- **Example 2.4 (`Example_3`)**: Applying Itô's formula to $Y_i(t) = X_i(t)^2$ for a type
$B_d$ radial Dunkl solution `X` yields the squared Wishart SDE for every coordinate `i : Fin d`. -/
theorem example3_wishart_ito_sde {d r : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {P : Measure Ω}
    {B : Fin r → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j : Fin r, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    {T : ℝ≥0} {σ₀ : ℝ≥0 → Matrix (Fin d) (Fin r) ℝ} {lam k₁ k₂ : ℝ≥0 → ℝ}
    {ξ : EuclideanSpace ℝ (Fin d)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : IsRadialDunklSolution hB (rootSystemTypeBPos d) T
      (fun t x ↦ lam t • x) (fun t _ ↦ σ₀ t)
      (fun t α ↦ typeBMultiplicity d (k₁ t) (k₂ t) α) ξ X)
    (i : Fin d) :
    let Y : Fin d → ℝ≥0 → Ω → ℝ := fun a t ω ↦ (X t ω).ofLp a ^ 2
    ∀ᵐ ω ∂P, ∀ t ≤ T,
      Y i t ω = (ξ.ofLp i) ^ 2 +
        multiLocalItoIntegral hB
          (fun j s ω' ↦ 2 * Real.sqrt (Y i s ω') * if s ≤ T then σ₀ s i j else 0) t ω +
        ∫ s in Set.Iic t,
          (2 * lam s * Y i s ω +
            (2 * k₁ s * ((d : ℝ) - 1) + 2 * k₂ s + ∑ j : Fin r, (σ₀ s i j) ^ 2) +
            2 * k₁ s * ∑ j ∈ Finset.univ.erase i,
              (Y i s ω + Y j s ω) / (Y i s ω - Y j s ω)) ∂nnvolume := by
  intro Y
  rcases (isRadialDunklSolution_iff hB (rootSystemTypeBPos d) T
    (fun t x ↦ lam t • x) (fun t _ ↦ σ₀ t)
    (fun t α ↦ typeBMultiplicity d (k₁ t) (k₂ t) α) ξ X).mp hX with ⟨hX_ch, hX_sde⟩
  have hX_pos : ∀ᵐ ω ∂P, ∀ s ≤ T, 0 < (X s ω).ofLp i :=
    hX_ch.mono fun _ hω s hs ↦ ((mem_openWeylChamber_typeB_iff _).mp (hω s hs)).2 i
  have hXi_pred : IsStronglyPredictable ℱ (fun s ω ↦ (X s ω).ofLp i) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact (EuclideanSpace.proj i).continuous.comp_stronglyMeasurable hX_sde.isStronglyPredictable
  have hXi_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ (X t ω).ofLp i) :=
    hX_sde.ae_continuous.mono fun _ h ↦ (EuclideanSpace.proj i).continuous.comp h
  have hX0_eq : ∀ᵐ ω ∂P, (X 0 ω).ofLp i = ξ.ofLp i :=
    (hX_sde.zero_ae_eq hc).mono fun _ h ↦
      congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp i) h
  have hXi_sde : ∀ᵐ ω ∂P, ∀ t ≤ T,
      (X t ω).ofLp i = (X 0 ω).ofLp i +
        multiLocalItoIntegral hB
          (fun j s ω' ↦ clipTime T (fun u _ ↦ σ₀ u) s (X s ω') i j) t ω +
        ∫ s in Set.Iic t,
          (lam s • X s ω +
            fK (rootSystemTypeBPos d)
              (fun u α ↦ typeBMultiplicity d (k₁ u) (k₂ u) α) s (X s ω)).ofLp i ∂nnvolume := by
    filter_upwards [hX_sde.ae_eq_coord i, hX0_eq] with ω hω h0 t ht
    have h1 := hω t ht
    rw [h0]
    linarith
  have hito := hB.ito_formula_contDiff_multi_predictable hc
    (f := fun u : ℝ ↦ u ^ 2) (contDiff_id.pow 2) (T := T) hXi_pred hXi_cont
    (fun j ↦ hX_sde.locallyBrownianIntegrable_diff i j) (hX_sde.ae_integrableOn_drift i) hXi_sde
  have hstoch := multiLocalItoIntegral_sq_sqrt_congr hB hc i
    hX_sde.isStronglyPredictable hX_sde.ae_continuous hX_pos
    (fun j ↦ hX_sde.locallyBrownianIntegrable_diff i j)
  have hderiv1 : ∀ u : ℝ, deriv (fun z : ℝ ↦ z ^ 2) u = 2 * u := fun u ↦
    (by simpa using hasDerivAt_pow 2 u : HasDerivAt (fun z : ℝ ↦ z ^ 2) (2 * u) u).deriv
  have hderiv2 : ∀ u : ℝ, deriv (deriv (fun z : ℝ ↦ z ^ 2)) u = 2 := fun u ↦ by
    have hfun : deriv (fun z : ℝ ↦ z ^ 2) = fun z : ℝ ↦ 2 * z := funext hderiv1
    rw [hfun]
    simp
  filter_upwards [hito, hstoch, hX0_eq, hX_ch] with ω hitoω hstochω h0 hch t ht
  have h1 := hitoω t ht
  rw [h0, hstochω t] at h1
  have hint :
      ∫ s in Set.Iic t,
        (deriv (fun u : ℝ ↦ u ^ 2) ((X s ω).ofLp i) *
            (lam s • X s ω +
              fK (rootSystemTypeBPos d)
                (fun u α ↦ typeBMultiplicity d (k₁ u) (k₂ u) α) s (X s ω)).ofLp i +
          1 / 2 * deriv (deriv (fun u : ℝ ↦ u ^ 2)) ((X s ω).ofLp i) *
            ∑ j : Fin r, clipTime T (fun u _ ↦ σ₀ u) s (X s ω) i j ^ 2) ∂nnvolume =
      ∫ s in Set.Iic t,
        (2 * lam s * Y i s ω +
          (2 * k₁ s * ((d : ℝ) - 1) + 2 * k₂ s + ∑ j : Fin r, (σ₀ s i j) ^ 2) +
          2 * k₁ s * ∑ j ∈ Finset.univ.erase i,
            (Y i s ω + Y j s ω) / (Y i s ω - Y j s ω)) ∂nnvolume := by
    refine setIntegral_congr_fun measurableSet_Iic fun s hs ↦ ?_
    have hsT : s ≤ T := hs.trans ht
    have hch_s : X s ω ∈ openWeylChamber (rootSystemTypeBPos d) := hch s hsT
    have hxi_pos : 0 < (X s ω).ofLp i := ((mem_openWeylChamber_typeB_iff _).mp hch_s).2 i
    have hfKi := example3_typeB_drift_coord k₁ k₂ s (X s ω) i
    have halg := example3_wishart_algebra hch_s i
    have hpull : ∑ j ∈ Finset.univ.erase i,
          (k₁ s / ((X s ω).ofLp i - (X s ω).ofLp j) +
            k₁ s / ((X s ω).ofLp i + (X s ω).ofLp j)) =
        k₁ s * ∑ j ∈ Finset.univ.erase i,
          (1 / ((X s ω).ofLp i - (X s ω).ofLp j) +
            1 / ((X s ω).ofLp i + (X s ω).ofLp j)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    simp only [hderiv1, hderiv2, clipTime_of_le hsT, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, hfKi, hpull, halg, Y]
    field_simp [hxi_pos.ne']
    ring
  rw [hint] at h1
  dsimp only [Y]
  linarith

/-- **Erratum #1 Counterexample for `Example_3`**: On type $B_2$ ($d = r = 2$, $T = 1$,
$\sigma_0 = I_2$, $k_1 = k_2 \equiv 1$), the $L^1([0, 1])$ coefficient
$\lambda(t) = t^{-1/2}$ for $t > 0$ ($\lambda(0) = 0$) satisfies all hypotheses stated in
`Example_3`, yet Assumption 1(i) (`b_lip`) fails as $t \to 0^+$. -/
theorem erratum_example3_unbounded_lambda_not_assump1 :
    let lam : ℝ≥0 → ℝ := fun t ↦ if t = 0 then 0 else (t : ℝ) ^ (-1 / 2 : ℝ)
    Measurable lam ∧
    IntegrableOn (fun t ↦ |lam t|) (Set.Iic (1 : ℝ≥0)) nnvolume ∧
    (∀ t ≤ (1 : ℝ≥0), sigmaBar
      (fun (_ : ℝ≥0) (_ : EuclideanSpace ℝ (Fin 2)) ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) t 0 ^ 2 ≤
      2 * min (1 : ℝ) 1) ∧
    (∃ M ≥ 0, ∀ t ≤ (1 : ℝ≥0), (1 : ℝ) ≤ M) ∧
    ¬ Assump1 (rootSystemTypeBPos 2) 1 (fun t x ↦ lam t • x)
      (fun _ _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (fun _ α ↦ typeBMultiplicity 2 1 1 α) := by
  refine ⟨measurable_invSqrt, integrableOn_abs_invSqrt, fun t _ ↦ ?_,
    ⟨1, zero_le_one, fun _ _ ↦ le_rfl⟩, fun hA ↦ not_b_lip_invSqrt (d := 2) two_pos hA.b_lip⟩
  rw [sigmaBar_one_eq_of_pos two_pos]
  norm_num

/-! ### Joint Non-Vacuity Witness -/

/-- **Joint Non-Vacuity Witness**: On the irreducible root system $B_2$ ($d = r = 2$, $T = 1$),
the concrete coefficients $b(t, x) = x$, $\sigma(t, x) = I_2$, and
$k(t, \alpha) = \mathrm{typeBMultiplicity}\,2\,5\,6\,\alpha$ simultaneously satisfy Assumption 1
(`Assump1`), the $1/2$-Hölder time-regularity condition (`HolderHalf`), the high-exponent regime
$p_* > 8$, and admit an explicit initial point in the open Weyl chamber $\mathbb{W}(B_2)$. -/
theorem nonvacuity_typeB2_high_pStar :
    let b : ℝ≥0 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ x ↦ x
    let σ : ℝ≥0 → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ ↦ 1
    let k : ℝ≥0 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ α ↦ typeBMultiplicity 2 5 6 α
    let ξ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 1]
    ξ ∈ openWeylChamber (rootSystemTypeBPos 2) ∧
    Assump1 (rootSystemTypeBPos 2) 1 b σ k ∧
    HolderHalf (rootSystemTypeBPos 2) 1 b σ k ∧
    ENNReal.ofReal 8 < pStar (rootSystemTypeBPos 2) 1 σ k := by
  intro b σ k ξ
  have hξ : ξ ∈ openWeylChamber (rootSystemTypeBPos 2) := by
    rw [mem_openWeylChamber_typeB_iff]
    refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp_all [ξ]
    · fin_cases i <;> simp [ξ]
  have hA : Assump1 (rootSystemTypeBPos 2) 1 b σ k := by
    have hb_eq : b = fun _ x ↦ (1 : ℝ) • x := by ext _ x i; simp [b]
    rw [hb_eq]
    refine example3_typeB_assump1 (d := 2) (r := 2) (T := 1)
      (σ₀ := fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) (lam := fun _ ↦ 1)
      (k₁ := fun _ ↦ 5) (k₂ := fun _ ↦ 6)
      (fun _ _ ↦ measurable_const) measurable_const measurable_const measurable_const
      (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num)
      (fun t _ ↦ by rw [sigmaBar_one_eq_of_pos two_pos]; norm_num)
      ⟨5, by norm_num, fun _ _ ↦ le_rfl⟩
      ⟨6, by norm_num, fun _ _ ↦ le_rfl⟩
      ⟨1, zero_le_one, fun _ _ ↦ by norm_num⟩
  have hH : HolderHalf (rootSystemTypeBPos 2) 1 b σ k :=
    { b_holder := ⟨0, le_rfl, fun _ _ _ _ _ ↦ by simp [b]⟩
      sigma_holder := ⟨0, le_rfl, fun _ _ _ _ _ ↦ by
        simp only [σ, sub_self, zero_mul]
        have hz : frobNorm (0 : Matrix (Fin 2) (Fin 2) ℝ) ^ 2 = 0 := by
          rw [frobNorm_sq]; simp
        exact le_of_eq (sq_eq_zero_iff.mp hz)⟩
      k_holder := ⟨0, le_rfl, fun _ _ _ _ _ _ ↦ by simp [k]⟩ }
  have hp : ENNReal.ofReal 8 < pStar (rootSystemTypeBPos 2) 1 σ k := by
    have h9_le : ENNReal.ofReal 9 ≤ pStar (rootSystemTypeBPos 2) 1 σ k := by
      refine le_pStar_of_forall fun t _ α hα ↦ ?_
      have hsup_eq : sigmaBarSup σ t = 1 := by
        refine le_antisymm
          (sigmaBarSup_le_of_forall fun x ↦ (sigmaBar_one_eq_of_pos two_pos t x).le) ?_
        have hbdd : BddAbove (Set.range (sigmaBar σ t)) :=
          ⟨1, by rintro _ ⟨x, rfl⟩; exact (sigmaBar_one_eq_of_pos two_pos t x).le⟩
        have h0 := sigmaBar_le_sigmaBarSup hbdd 0
        rw [show sigmaBar σ t 0 = 1 from sigmaBar_one_eq_of_pos two_pos t 0] at h0
        exact h0
      have hk_ge : (5 : ℝ) ≤ k t α := by
        rcases typeBPos_mem_long_or_short hα with hL | hS
        · simp [k, typeBMultiplicity_of_mem_long _ _ hL]
        · simp [k, typeBMultiplicity_of_mem_short _ _ hS]
          norm_num
      rw [hsup_eq, one_pow, ENNReal.ofReal_one, div_one]
      have h10 : ENNReal.ofReal 10 ≤ ENNReal.ofReal (2 * k t α) :=
        ENNReal.ofReal_le_ofReal (by linarith)
      calc ENNReal.ofReal 9 = ENNReal.ofReal (10 - 1) := by norm_num
        _ = ENNReal.ofReal 10 - ENNReal.ofReal 1 := ENNReal.ofReal_sub 10 zero_le_one
        _ = ENNReal.ofReal 10 - 1 := by rw [ENNReal.ofReal_one]
        _ ≤ ENNReal.ofReal (2 * k t α) - 1 := tsub_le_tsub_right h10 1
    exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)) h9_le
  exact ⟨hξ, hA, hH, hp⟩

end

end Papers.arxiv_2410_10457
