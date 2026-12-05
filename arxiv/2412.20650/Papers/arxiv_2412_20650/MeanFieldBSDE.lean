module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wencan Wang and Huanjun Zhang,
   "Indefinite linear quadratic control of mean-field backward stochastic differential equation",
   arXiv:2412.20650 (v1), https://arxiv.org/abs/2412.20650. Dedicated to the public domain (2024)
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_20650.MeanFieldSDE

import PaperLib.Probability.StochasticCalculus.MartingaleRepresentation
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Linear Mean-Field BSDE and Controlled State BSDE Well-Posedness

Existence, uniqueness, linearity, and $\mathcal{S}^2$/$L^2$ energy estimates for general linear
mean-field backward stochastic differential equations and the controlled state BSDE
`\label{station 1}` (`lines 213–218`) under standard Lean axioms, for Wencan Wang and Huanjun
Zhang, *Indefinite linear quadratic control of mean-field backward stochastic differential
equation* (`arXiv:2412.20650v1`).

## Main declarations

- **General linear mean-field BSDE**: `meanFieldBSDEDrift`, `IsLinearMeanFieldBSDESol`,
  `exists_isLinearMeanFieldBSDESol`, `exists_energy_bound_isLinearMeanFieldBSDESol`,
  `IsLinearMeanFieldBSDESol.{ae_eq_on_Icc, ae_eq_prod, ae_eq_at, add, smul, sub, zero}`.
- **Controlled state BSDE (`\label{station 1}`, `lines 213–218`)**: `stateBSDEInhomog`,
  `IsStateBSDESol`, `stateBSDEY`, `stateBSDEZ`, `isStateBSDESol_stateBSDE`,
  `exists_energy_bound_isStateBSDESol`, `IsStateBSDESol.{zero, add, smul, sub, ae_eq_on_Icc,
  ae_eq_prod, ae_eq_at}`, `stateBSDEY_add_smul_ae_eq_on_Icc`, `stateBSDEZ_add_smul_ae_eq_prod`,
  `stateBSDEY_add_smul_ae_eq_at`.

## Source correspondence

- `main.tex` (`arXiv:2412.20650v1`): Section 2
  (`\label{station 1}`, `lines 213–227, 296–302`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2412_20650

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Matrix Matrix.Norms.Frobenius InnerProductSpace Topology

section MeanFieldBSDE

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {d n m : ℕ}
  {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-! ### 1. General Linear Mean-Field BSDE Well-Posedness, Energy Bounds & Linearity -/

/-- Drift `A(t) Y(t) + \widehat{A}(t) \mathbb{E}[Y(t)] + C(t) Z(t) + \widehat{C}(t)
\mathbb{E}[Z(t)] + g(t)` of a linear mean-field BSDE (`\label{station 1}`, `lines 213–217`). -/
def meanFieldBSDEDrift (P : Measure Ω) (A AHat C CHat : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (g Y Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) (ω : Ω) :
    EuclideanSpace ℝ (Fin d) :=
  matVecMul (A (t : ℝ)) (Y t ω) + matVecMul (AHat (t : ℝ)) (expectedProcess P Y t) +
    matVecMul (C (t : ℝ)) (Z t ω) + matVecMul (CHat (t : ℝ)) (expectedProcess P Z t) + g t ω

/-- Definitional expansion of `meanFieldBSDEDrift`. -/
theorem meanFieldBSDEDrift_def (P : Measure Ω) (A AHat C CHat : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (g Y Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) :
    meanFieldBSDEDrift P A AHat C CHat g Y Z = fun (t : ℝ≥0) (ω : Ω) ↦
      matVecMul (A (t : ℝ)) (Y t ω) + matVecMul (AHat (t : ℝ)) (expectedProcess P Y t) +
        matVecMul (C (t : ℝ)) (Z t ω) + matVecMul (CHat (t : ℝ)) (expectedProcess P Z t) + g t ω :=
  by rfl

/-- Pointwise evaluation of `meanFieldBSDEDrift`. -/
@[simp, grind =] theorem meanFieldBSDEDrift_apply (P : Measure Ω)
    (A AHat C CHat : ℝ → Matrix (Fin d) (Fin d) ℝ) (g Y Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (t : ℝ≥0) (ω : Ω) : meanFieldBSDEDrift P A AHat C CHat g Y Z t ω =
      matVecMul (A (t : ℝ)) (Y t ω) + matVecMul (AHat (t : ℝ)) (expectedProcess P Y t) +
        matVecMul (C (t : ℝ)) (Z t ω) + matVecMul (CHat (t : ℝ)) (expectedProcess P Z t) + g t ω :=
  by rfl

/-- Progressive $L^2$ membership of `meanFieldBSDEDrift` under bounded matrix coefficients and
$L^2$ arguments. -/
theorem memProgressiveL2_meanFieldBSDEDrift [IsProbabilityMeasure P] {T : ℝ≥0}
    {A AHat C CHat : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hA : MemDetLinfty T A) (hAHat : MemDetLinfty T AHat)
    (hC : MemDetLinfty T C) (hCHat : MemDetLinfty T CHat)
    {g Y Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hg : MemProgressiveL2 ℱ P T g)
    (hY : MemProgressiveL2 ℱ P T Y) (hZ : MemProgressiveL2 ℱ P T Z) :
    MemProgressiveL2 ℱ P T (meanFieldBSDEDrift P A AHat C CHat g Y Z) :=
  ((((hY.matVecMul hA).add (hY.expectedProcess.matVecMul hAHat)).add (hZ.matVecMul hC)).add
    (hZ.expectedProcess.matVecMul hCHat)).add hg

/-- Solution predicate on `[0, T]` for the general linear mean-field BSDE
`dY = (A Y + \widehat{A} \mathbb{E}[Y] + C Z + \widehat{C} \mathbb{E}[Z] + g) dt + Z dW`,
`Y(T) = \zeta`. -/
@[expose] def IsLinearMeanFieldBSDESol (hW : IsFilteredPreBrownianReal ℱ W P) (T : ℝ≥0)
    (A AHat C CHat : ℝ → Matrix (Fin d) (Fin d) ℝ) (g : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (ζ : Ω → EuclideanSpace ℝ (Fin d)) (Y Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) : Prop :=
  MemContinuousL2 ℱ P T Y ∧ MemProgressiveL2 ℱ P T Z ∧ Y T =ᵐ[P] ζ ∧
    ∃ Y₀, IsVecItoProcessOn hW T Y₀ (meanFieldBSDEDrift P A AHat C CHat g Y Z) Z Y

/-- Definitional expansion of `IsLinearMeanFieldBSDESol`. -/
theorem isLinearMeanFieldBSDESol_def (hW : IsFilteredPreBrownianReal ℱ W P) (T : ℝ≥0)
    (A AHat C CHat : ℝ → Matrix (Fin d) (Fin d) ℝ) (g : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (ζ : Ω → EuclideanSpace ℝ (Fin d)) (Y Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) :
    IsLinearMeanFieldBSDESol hW T A AHat C CHat g ζ Y Z =
      (MemContinuousL2 ℱ P T Y ∧ MemProgressiveL2 ℱ P T Z ∧ Y T =ᵐ[P] ζ ∧
        ∃ Y₀, IsVecItoProcessOn hW T Y₀ (meanFieldBSDEDrift P A AHat C CHat g Y Z) Z Y) := by rfl

/-- Characterization of `IsLinearMeanFieldBSDESol`. -/
@[simp, grind =] theorem isLinearMeanFieldBSDESol_iff (hW : IsFilteredPreBrownianReal ℱ W P)
    (T : ℝ≥0) (A AHat C CHat : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (g : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (ζ : Ω → EuclideanSpace ℝ (Fin d))
    (Y Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) :
    IsLinearMeanFieldBSDESol hW T A AHat C CHat g ζ Y Z ↔
      MemContinuousL2 ℱ P T Y ∧ MemProgressiveL2 ℱ P T Z ∧ Y T =ᵐ[P] ζ ∧
        ∃ Y₀, IsVecItoProcessOn hW T Y₀ (meanFieldBSDEDrift P A AHat C CHat g Y Z) Z Y := by rfl

private lemma exists_baseBSDE_sol (hSW : IsStandardWienerFiltration ℱ W P) {T : ℝ≥0}
    {g : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {ζ : Ω → EuclideanSpace ℝ (Fin d)}
    (hg : MemProgressiveL2 ℱ P T g) (hζ : MemAtTimeL2 ℱ P T ζ) :
    ∃ Y Z Y₀, MemContinuousL2 ℱ P T Y ∧ MemProgressiveL2 ℱ P T Z ∧ Y T =ᵐ[P] ζ ∧
      IsVecItoProcessOn hSW.isFilteredPreBrownian T Y₀ g Z Y := by
  have := hSW.isProbabilityMeasure; let hW := hSW.isFilteredPreBrownian
  let G := vecItoProcessOn hW T 0 g 0
  have hG_ito : IsVecItoProcessOn hW T 0 g 0 G :=
    isVecItoProcessOn_vecItoProcessOn hW hSW.ae_continuous (memAtTimeL2_zero ℱ P 0) hg
      (memProgressiveL2_zero ℱ P T)
  have hG_cont := hG_ito.memContinuousL2 hSW.ae_continuous
  let ξ := ζ - G T; have hξ : MemAtTimeL2 ℱ P T ξ := hζ.sub (hG_cont.memAtTimeL2 le_rfl)
  let Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) := fun t ω ↦ WithLp.toLp 2 fun i : Fin d ↦
    hW.martingaleReprIntegrand T (fun ω' ↦ (ξ ω').ofLp i) t ω
  have hZ_prog : MemProgressiveL2 ℱ P T Z := memProgressiveL2_iff_forall_coord.mpr fun i ↦ by
    have hbi := hW.brownianIntegrable_martingaleReprIntegrand T (fun ω' ↦ (ξ ω').ofLp i)
    exact ⟨isProgMeasurableOn_of_isStronglyPredictable hbi.isStronglyPredictable,
      by simpa only [timeMeasure_def, NNReal.comap_volume_restrict_Ioc] using hbi.memLp T⟩
  let Y₀ : Ω → EuclideanSpace ℝ (Fin d) := fun _ ↦ WithLp.toLp 2 fun i : Fin d ↦
    ∫ ω', (ξ ω').ofLp i ∂P
  let M := vecItoProcessOn hW T Y₀ 0 Z
  have hM_ito : IsVecItoProcessOn hW T Y₀ 0 Z M :=
    isVecItoProcessOn_vecItoProcessOn hW hSW.ae_continuous (memAtTimeL2_const ℱ P 0 _)
      (memProgressiveL2_zero ℱ P T) hZ_prog
  have hMT : M T =ᵐ[P] ξ := by
    have hcoord (i : Fin d) : (fun ω ↦ (M T ω).ofLp i) =ᵐ[P] fun ω ↦ (ξ ω).ofLp i := by
      obtain ⟨bi, σi, hbi, hσi, hi⟩ := hM_ito.2.2.2.2.2 i
      let Z_i := hW.martingaleReprIntegrand T (fun ω' ↦ (ξ ω').ofLp i)
      have hZi_bi := hW.brownianIntegrable_martingaleReprIntegrand T (fun ω' ↦ (ξ ω').ofLp i)
      have hsub_bi : BrownianIntegrable ℱ P (σi - Z_i) :=
        ⟨hi.brownianIntegrable_diffusion.isStronglyPredictable.sub hZi_bi.isStronglyPredictable,
          fun S ↦ (hi.brownianIntegrable_diffusion.memLp S).sub (hZi_bi.memLp S)⟩
      have h_int_sub : hW.itoIntegral (σi - Z_i) T =ᵐ[P] 0 := by
        refine (eLpNorm_eq_zero_iff two_ne_zero).mp ?_
        rw [hW.eLpNorm_itoIntegral_eq hSW.ae_continuous hsub_bi T,
          eLpNorm_congr_ae (hσi.mono fun p hp ↦ by
            change σi p.1 p.2 - Z_i p.1 p.2 = 0; exact sub_eq_zero.mpr hp),
          show (fun _ : ℝ≥0 × Ω ↦ (0 : ℝ)) = 0 from rfl, eLpNorm_zero]
      have h_int_eq : hW.itoIntegral σi T =ᵐ[P] hW.itoIntegral Z_i T := by
        filter_upwards [(hW.itoIntegral_sub_indist hSW.ae_continuous
          hi.brownianIntegrable_diffusion hZi_bi).ae_eq_eval T, h_int_sub] with ω hsub h0
        exact sub_eq_zero.mp (hsub.symm.trans h0)
      have hbi0 : Function.uncurry bi =ᵐ[(timeMeasure T).prod P] (0 : ℝ≥0 × Ω → ℝ) :=
        hbi.mono fun p hp ↦ by simpa [Function.uncurry] using hp
      have hbi_int : Integrable (fun p : ℝ≥0 × Ω ↦ |bi p.1 p.2|) ((timeMeasure T).prod P) :=
        (integrable_zero _ _ _).congr (hbi0.mono fun p hp ↦ by
          change (0 : ℝ) = |bi p.1 p.2|; simp [show bi p.1 p.2 = 0 from hp])
      have hb_int0 : ∫ ω, (∫ s, |bi s ω| ∂(timeMeasure T)) ∂P = 0 := by
        have hae : (fun p : ℝ≥0 × Ω ↦ |bi p.1 p.2|) =ᵐ[(timeMeasure T).prod P] fun _ ↦ 0 :=
          hbi0.mono fun p hp ↦ abs_eq_zero.mpr hp
        rw [← integral_prod_symm (fun p : ℝ≥0 × Ω ↦ |bi p.1 p.2|) hbi_int,
          integral_congr_ae hae, integral_zero]
      have hbi_ae0 : ∀ᵐ ω ∂P, ∫ s, bi s ω ∂(timeMeasure T) = 0 :=
        ((integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ integral_nonneg fun _ ↦
          abs_nonneg _) hbi_int.integral_prod_right).mp hb_int0).mono fun ω hω ↦
            norm_eq_zero.mp (le_antisymm ((norm_integral_le_integral_norm _).trans_eq
              (by simpa [Real.norm_eq_abs] using hω)) (norm_nonneg _))
      have hrepr := hW.martingaleReprIntegrand_ae_eq hSW.ae_continuous hSW.stronglyMeasurable_W
        (hSW.le_nullAugment_natural T) (hξ.coord i).1 (hξ.coord i).2
      filter_upwards [hi.ae_eq_decomp T, hbi_ae0, h_int_eq, hrepr] with ω hdec hb0 hI hrep
      have hdec' : (M T ω).ofLp i = (Y₀ ω).ofLp i + ∫ s, bi s ω ∂(timeMeasure T) +
          hW.itoIntegral σi T ω := by simpa only [min_self] using hdec
      change (M T ω).ofLp i = (ξ ω).ofLp i; rw [hdec', hb0, add_zero, hI]; exact hrep.symm
    exact (eventually_all.mpr hcoord).mono fun _ hω ↦ by ext i; exact hω i
  let Y := M + G
  have hY_ito : IsVecItoProcessOn hW T Y₀ g Z Y := by
    simpa only [add_zero, zero_add] using hM_ito.add hSW.ae_continuous hG_ito
  exact ⟨Y, Z, Y₀, hY_ito.memContinuousL2 hSW.ae_continuous, hZ_prog,
    hMT.mono fun ω hω ↦ by change M T ω + G T ω = ζ ω; rw [hω]; simp [ξ], hY_ito⟩

private noncomputable def baseBSDESol (hSW : IsStandardWienerFiltration ℱ W P) (T : ℝ≥0)
    (g : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (ζ : Ω → EuclideanSpace ℝ (Fin d)) :
    (ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) × (ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) := by
  classical
  exact if h : MemProgressiveL2 ℱ P T g ∧ MemAtTimeL2 ℱ P T ζ then
    ⟨(exists_baseBSDE_sol hSW h.1 h.2).choose,
      (exists_baseBSDE_sol hSW h.1 h.2).choose_spec.choose⟩ else (0, 0)

private lemma baseBSDESol_spec (hSW : IsStandardWienerFiltration ℱ W P) {T : ℝ≥0}
    {g : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {ζ : Ω → EuclideanSpace ℝ (Fin d)}
    (hg : MemProgressiveL2 ℱ P T g) (hζ : MemAtTimeL2 ℱ P T ζ) :
    MemContinuousL2 ℱ P T (baseBSDESol hSW T g ζ).1 ∧
      MemProgressiveL2 ℱ P T (baseBSDESol hSW T g ζ).2 ∧ (baseBSDESol hSW T g ζ).1 T =ᵐ[P] ζ ∧
      ∃ Y₀, IsVecItoProcessOn hSW.isFilteredPreBrownian T Y₀ g
        (baseBSDESol hSW T g ζ).2 (baseBSDESol hSW T g ζ).1 := by
  classical
  obtain ⟨Y₀, hspec⟩ := (exists_baseBSDE_sol hSW hg hζ).choose_spec.choose_spec
  rw [show baseBSDESol hSW T g ζ = ((exists_baseBSDE_sol hSW hg hζ).choose,
      (exists_baseBSDE_sol hSW hg hζ).choose_spec.choose) from by
    dsimp only [baseBSDESol]; exact dite_eq_left ⟨hg, hζ⟩]
  exact ⟨hspec.1, hspec.2.1, hspec.2.2.1, Y₀, hspec.2.2.2⟩

/-- Existence of a solution to the general linear mean-field BSDE on `[0, T]`. -/
theorem exists_isLinearMeanFieldBSDESol (hSW : IsStandardWienerFiltration ℱ W P) {T : ℝ≥0}
    {A AHat C CHat : ℝ → Matrix (Fin d) (Fin d) ℝ} (hA : MemDetLinfty T A)
    (hAHat : MemDetLinfty T AHat) (hC : MemDetLinfty T C) (hCHat : MemDetLinfty T CHat)
    {g : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {ζ : Ω → EuclideanSpace ℝ (Fin d)}
    (hg : MemProgressiveL2 ℱ P T g) (hζ : MemAtTimeL2 ℱ P T ζ) :
    ∃ Y Z, IsLinearMeanFieldBSDESol hSW.isFilteredPreBrownian T A AHat C CHat g ζ Y Z := by
  have := hSW.isProbabilityMeasure
  obtain ⟨L, _, hAL, hAHatL, hCL, hCHatL⟩ := exists_common_det_bound_four hA hAHat hC hCHat
  let β : ℝ := 128 * L ^ 2 + 64; have hβ : 0 < β := by positivity
  let step (YZ : (ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) × (ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))) :=
    baseBSDESol hSW T (meanFieldBSDEDrift P A AHat C CHat g YZ.1 YZ.2) ζ
  let YZseq : ℕ → (ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) ×
      (ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) := Nat.rec (0, 0) fun _ p ↦ step p
  have hYZ_prog :
      ∀ k, MemProgressiveL2 ℱ P T (YZseq k).1 ∧ MemProgressiveL2 ℱ P T (YZseq k).2 := by
    intro k; induction k with
    | zero => exact ⟨memProgressiveL2_zero ℱ P T, memProgressiveL2_zero ℱ P T⟩
    | succ k ih =>
      have hsp := baseBSDESol_spec hSW
        (memProgressiveL2_meanFieldBSDEDrift hA hAHat hC hCHat hg ih.1 ih.2) hζ
      exact ⟨hsp.1.memProgressiveL2, hsp.2.1⟩
  let Eβ (U : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) : ℝ :=
    ∫ p, Real.exp (β * (p.1 : ℝ)) * ‖U p.1 p.2‖ ^ 2 ∂((timeMeasure T).prod P)
  let Nβ (YZ : (ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) ×
      (ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))) : ℝ := (β / 2) * Eβ YZ.1 + Eβ YZ.2
  have hE_nn (U : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) : 0 ≤ Eβ U :=
    integral_nonneg fun _ ↦ mul_nonneg (Real.exp_nonneg _) (sq_nonneg _)
  have hstep_contr {Y₁ Z₁ Y₂ Z₂ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
      (hY₁ : MemProgressiveL2 ℱ P T Y₁) (hZ₁ : MemProgressiveL2 ℱ P T Z₁)
      (hY₂ : MemProgressiveL2 ℱ P T Y₂) (hZ₂ : MemProgressiveL2 ℱ P T Z₂) :
      Nβ (step (Y₁, Z₁) - step (Y₂, Z₂)) ≤ (1 / 4 : ℝ) * Nβ (Y₁ - Y₂, Z₁ - Z₂) := by
    obtain ⟨_, _, h1T, Y₁₀, h1_ito⟩ := baseBSDESol_spec hSW
      (memProgressiveL2_meanFieldBSDEDrift hA hAHat hC hCHat hg hY₁ hZ₁) hζ
    obtain ⟨_, _, h2T, Y₂₀, h2_ito⟩ := baseBSDESol_spec hSW
      (memProgressiveL2_meanFieldBSDEDrift hA hAHat hC hCHat hg hY₂ hZ₂) hζ
    have hbd :=
      (integral_exp_ito_bounds hSW.ae_continuous (h1_ito.sub hSW.ae_continuous h2_ito) hβ).2
    have hT0 : ∫ ω, ‖((step (Y₁, Z₁)).1 - (step (Y₂, Z₂)).1) T ω‖ ^ 2 ∂P = 0 := by
      rw [integral_congr_ae ((h1T.sub h2T).mono fun ω hω ↦ by
        change ‖(step (Y₁, Z₁)).1 T ω - (step (Y₂, Z₂)).1 T ω‖ ^ 2 = 0
        have hω' : (step (Y₁, Z₁)).1 T ω - (step (Y₂, Z₂)).1 T ω = ζ ω - ζ ω := hω
        simp [hω']), integral_zero]
    have hY₀0 : 0 ≤ ∫ ω, ‖(Y₁₀ - Y₂₀) ω‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    have hdrift_bd : ∫ p, Real.exp (β * (p.1 : ℝ)) *
        ‖(meanFieldBSDEDrift P A AHat C CHat g Y₁ Z₁ -
          meanFieldBSDEDrift P A AHat C CHat g Y₂ Z₂) p.1 p.2‖ ^ 2 ∂((timeMeasure T).prod P) ≤
        8 * L ^ 2 * Eβ (Y₁ - Y₂) + 8 * L ^ 2 * Eβ (Z₁ - Z₂) := by
      have hexpY := Measure.quasiMeasurePreserving_fst (μ := timeMeasure T) (ν := P) |>.ae
        (expectedProcess_sub_ae_time hY₁ hY₂)
      have hexpZ := Measure.quasiMeasurePreserving_fst (μ := timeMeasure T) (ν := P) |>.ae
        (expectedProcess_sub_ae_time hZ₁ hZ₂)
      have hadd := integral_exp_add_norm_sq_le β
        (((hY₁.sub hY₂).matVecMul hA).add ((hY₁.sub hY₂).expectedProcess.matVecMul hAHat))
        (((hZ₁.sub hZ₂).matVecMul hC).add ((hZ₁.sub hZ₂).expectedProcess.matVecMul hCHat))
      have hmY := integral_exp_matVecMul_mean_sq_le β hA hAHat hAL hAHatL (hY₁.sub hY₂)
      have hmZ := integral_exp_matVecMul_mean_sq_le β hC hCHat hCL hCHatL (hZ₁.sub hZ₂)
      have hae : ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure T).prod P),
          Real.exp (β * (p.1 : ℝ)) * ‖(meanFieldBSDEDrift P A AHat C CHat g Y₁ Z₁ -
            meanFieldBSDEDrift P A AHat C CHat g Y₂ Z₂) p.1 p.2‖ ^ 2 =
          Real.exp (β * (p.1 : ℝ)) *
            ‖(matVecMul (A (p.1 : ℝ)) ((Y₁ - Y₂) p.1 p.2) +
                matVecMul (AHat (p.1 : ℝ)) (expectedProcess P (Y₁ - Y₂) p.1)) +
              (matVecMul (C (p.1 : ℝ)) ((Z₁ - Z₂) p.1 p.2) +
                matVecMul (CHat (p.1 : ℝ)) (expectedProcess P (Z₁ - Z₂) p.1))‖ ^ 2 := by
        filter_upwards [hexpY, hexpZ] with p hpY hpZ
        refine congrArg (fun x ↦ Real.exp (β * (p.1 : ℝ)) * ‖x‖ ^ 2) ?_
        ext j; simp only [Pi.sub_apply, PiLp.sub_apply, PiLp.add_apply,
          meanFieldBSDEDrift_apply, ← hpY, ← hpZ, matVecMul_sub, matVecMul_apply]; ring
      rw [integral_congr_ae hae]; dsimp only [Pi.add_apply] at hadd; dsimp only [Eβ]; linarith
    have := hE_nn (Y₁ - Y₂); have := hE_nn (Z₁ - Z₂)
    have hmul := mul_le_mul_of_nonneg_left hdrift_bd (show 0 ≤ 2 / β by positivity)
    have hc1 : (2 / β) * (8 * L ^ 2) ≤ (1 / 4 : ℝ) * (β / 2) := by
      rw [mul_comm, mul_div_assoc', div_le_iff₀ hβ]; nlinarith
    have hc2 : (2 / β) * (8 * L ^ 2) ≤ (1 / 4 : ℝ) := by
      rw [mul_comm, mul_div_assoc', div_le_iff₀ hβ]; nlinarith
    have hbd' : Nβ (step (Y₁, Z₁) - step (Y₂, Z₂)) ≤ (2 / β) * ∫ p, Real.exp (β * (p.1 : ℝ)) *
        ‖(meanFieldBSDEDrift P A AHat C CHat g Y₁ Z₁ -
          meanFieldBSDEDrift P A AHat C CHat g Y₂ Z₂) p.1 p.2‖ ^ 2
        ∂((timeMeasure T).prod P) := by
      dsimp only [Nβ, Eβ, Prod.fst_sub, Prod.snd_sub]
      change ∫ ω, ‖(Y₁₀ - Y₂₀) ω‖ ^ 2 ∂P + (β / 2) * ∫ p, Real.exp (β * (p.1 : ℝ)) *
          ‖((step (Y₁, Z₁)).1 - (step (Y₂, Z₂)).1) p.1 p.2‖ ^ 2 ∂((timeMeasure T).prod P) +
        ∫ p, Real.exp (β * (p.1 : ℝ)) *
          ‖((step (Y₁, Z₁)).2 - (step (Y₂, Z₂)).2) p.1 p.2‖ ^ 2 ∂((timeMeasure T).prod P) ≤
        Real.exp (β * T) * ∫ ω, ‖((step (Y₁, Z₁)).1 - (step (Y₂, Z₂)).1) T ω‖ ^ 2 ∂P + _ at hbd
      rw [hT0, mul_zero, zero_add] at hbd; linarith
    dsimp only [Nβ] at hbd' ⊢; nlinarith
  have hNβ_iter :
      ∀ k, Nβ (YZseq (k + 1) - YZseq k) ≤ Nβ (YZseq 1 - YZseq 0) * (1 / 4 : ℝ) ^ k := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      exact (hstep_contr (hYZ_prog (k + 1)).1 (hYZ_prog (k + 1)).2 (hYZ_prog k).1
        (hYZ_prog k).2).trans ((mul_le_mul_of_nonneg_left ih (by norm_num)).trans_eq (by ring))
  have hNβ_nn {U V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} : 0 ≤ Nβ (U, V) :=
    add_nonneg (mul_nonneg (by positivity) (hE_nn U)) (hE_nn V)
  have hY_step (k : ℕ) : expectedTimeEnergy P T ((YZseq (k + 1)).1 - (YZseq k).1) ≤
      ((2 / β) * Nβ (YZseq 1 - YZseq 0)) * (1 / 4 : ℝ) ^ k := by
    have hE := (exp_energy_sandwich hβ.le ((hYZ_prog (k + 1)).1.sub (hYZ_prog k).1)).2.2.1
    have := hE_nn ((YZseq (k + 1)).2 - (YZseq k).2)
    have hN : (β / 2) * Eβ ((YZseq (k + 1)).1 - (YZseq k).1) ≤
        Nβ (YZseq 1 - YZseq 0) * (1 / 4 : ℝ) ^ k := by
      have := hNβ_iter k; dsimp only [Nβ, Prod.fst_sub, Prod.snd_sub] at this ⊢; linarith
    have h1 : (2 / β) * ((β / 2) * Eβ ((YZseq (k + 1)).1 - (YZseq k).1)) =
        Eβ ((YZseq (k + 1)).1 - (YZseq k).1) := by field_simp [hβ.ne']
    have := mul_le_mul_of_nonneg_left hN (show 0 ≤ 2 / β by positivity)
    exact hE.trans (by linarith)
  have hZ_step (k : ℕ) : expectedTimeEnergy P T ((YZseq (k + 1)).2 - (YZseq k).2) ≤
      Nβ (YZseq 1 - YZseq 0) * (1 / 4 : ℝ) ^ k := by
    have hE := (exp_energy_sandwich hβ.le ((hYZ_prog (k + 1)).2.sub (hYZ_prog k).2)).2.2.1
    have : 0 ≤ (β / 2) * Eβ ((YZseq (k + 1)).1 - (YZseq k).1) :=
      mul_nonneg (by positivity) (hE_nn _)
    have := hNβ_iter k; dsimp only [Nβ, Prod.fst_sub, Prod.snd_sub] at this ⊢; linarith
  obtain ⟨YLim, hYLim_prog, hYLim_tend⟩ := exists_memProgressiveL2_of_geometric
    (fun k ↦ (hYZ_prog k).1) (mul_nonneg (by positivity) hNβ_nn) hY_step
  obtain ⟨ZLim, hZLim_prog, hZLim_tend⟩ := exists_memProgressiveL2_of_geometric
    (fun k ↦ (hYZ_prog k).2) hNβ_nn hZ_step
  let Y := (step (YLim, ZLim)).1; let Z := (step (YLim, ZLim)).2
  obtain ⟨hY_cont, hZ_prog, hYT, Y₀, hY_ito⟩ := baseBSDESol_spec hSW
    (memProgressiveL2_meanFieldBSDEDrift hA hAHat hC hCHat hg hYLim_prog hZLim_prog) hζ
  have hYZ_diff_tend : Tendsto (fun k ↦
      expectedTimeEnergy P T ((YZseq (k + 1)).1 - Y) +
        expectedTimeEnergy P T ((YZseq (k + 1)).2 - Z)) atTop (𝓝 0) := by
    let mL := max (2 / β) 1; let mR := max (β / 2) 1
    let M : ℝ := 2 * mL * (1 / 4 : ℝ) * mR * Real.exp (β * T)
    refine squeeze_zero (fun _ ↦ add_nonneg (expectedTimeEnergy_nonneg _ _ _)
      (expectedTimeEnergy_nonneg _ _ _)) (fun k ↦ ?_)
      (by simpa only [add_zero, mul_zero] using (hYLim_tend.add hZLim_tend).const_mul M)
    have hY0 := (exp_energy_sandwich hβ.le
      ((hYZ_prog (k + 1)).1.sub hY_cont.memProgressiveL2)).2.2.1
    have hZ0 := (exp_energy_sandwich hβ.le ((hYZ_prog (k + 1)).2.sub hZ_prog)).2.2.1
    have hY_nn := hE_nn ((YZseq (k + 1)).1 - Y); have hZ_nn := hE_nn ((YZseq (k + 1)).2 - Z)
    have hN1' : Eβ ((YZseq (k + 1)).1 - Y) ≤
        (2 / β) * Nβ (step (YZseq k) - step (YLim, ZLim)) := by
      have h1 : (2 / β) * ((β / 2) * Eβ ((YZseq (k + 1)).1 - Y)) =
          Eβ ((YZseq (k + 1)).1 - Y) := by field_simp [hβ.ne']
      have hN1 : (β / 2) * Eβ ((YZseq (k + 1)).1 - Y) ≤
          Nβ (step (YZseq k) - step (YLim, ZLim)) := by
        dsimp only [Nβ, YZseq, Prod.fst_sub, Prod.snd_sub]; linarith
      have := mul_le_mul_of_nonneg_left hN1 (show 0 ≤ 2 / β by positivity); linarith
    have hN2 : Eβ ((YZseq (k + 1)).2 - Z) ≤ Nβ (step (YZseq k) - step (YLim, ZLim)) := by
      have : 0 ≤ (β / 2) * Eβ ((YZseq (k + 1)).1 - Y) := mul_nonneg (by positivity) hY_nn
      dsimp only [Nβ, YZseq, Prod.fst_sub, Prod.snd_sub]; linarith
    have hNk : Nβ ((YZseq k).1 - YLim, (YZseq k).2 - ZLim) ≤ mR * Real.exp (β * T) *
        (expectedTimeEnergy P T ((YZseq k).1 - YLim) +
          expectedTimeEnergy P T ((YZseq k).2 - ZLim)) := by
      have h1 := (exp_energy_sandwich hβ.le ((hYZ_prog k).1.sub hYLim_prog)).2.2.2
      have h2 := (exp_energy_sandwich hβ.le ((hYZ_prog k).2.sub hZLim_prog)).2.2.2
      have := hE_nn ((YZseq k).1 - YLim); have := hE_nn ((YZseq k).2 - ZLim)
      have := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity : 0 ≤ mR)
      dsimp only [Nβ]; nlinarith [le_max_left (β / 2) 1, le_max_right (β / 2) 1]
    have : 0 ≤ Nβ (step (YZseq k) - step (YLim, ZLim)) := hNβ_nn
    have hM2 := mul_le_mul_of_nonneg_left
      ((hstep_contr (hYZ_prog k).1 (hYZ_prog k).2 hYLim_prog hZLim_prog).trans
        (mul_le_mul_of_nonneg_left hNk (by norm_num))) (show 0 ≤ 2 * mL by positivity)
    have hM : expectedTimeEnergy P T ((YZseq (k + 1)).1 - Y) +
        expectedTimeEnergy P T ((YZseq (k + 1)).2 - Z) ≤
        (2 * mL) * Nβ (step (YZseq k) - step (YLim, ZLim)) := by
      nlinarith [le_max_left (2 / β) 1, le_max_right (2 / β) 1]
    exact hM.trans (hM2.trans_eq (by dsimp only [M]; ring))
  have htri {A B C : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
      (hA_p : MemProgressiveL2 ℱ P T A) (hB_p : MemProgressiveL2 ℱ P T B)
      (hC_p : MemProgressiveL2 ℱ P T C) :
      expectedTimeEnergy P T (B - C) ≤
        2 * expectedTimeEnergy P T (A - B) + 2 * expectedTimeEnergy P T (A - C) := by
    have hadd := integral_exp_add_norm_sq_le 0 ((hA_p.sub hB_p).neg) (hA_p.sub hC_p)
    simp only [zero_mul, Real.exp_zero, one_mul, Pi.neg_apply, Pi.sub_apply, norm_neg] at hadd
    have hsub : ∀ p : ℝ≥0 × Ω, -(A p.1 p.2 - B p.1 p.2) + (A p.1 p.2 - C p.1 p.2) =
        B p.1 p.2 - C p.1 p.2 := fun _ ↦ by abel
    simpa only [expectedTimeEnergy_apply, Pi.sub_apply, hsub] using hadd
  have hY_eq_Lim : Function.uncurry Y =ᵐ[(timeMeasure T).prod P] Function.uncurry YLim := by
    have hlim := (hYZ_diff_tend.const_mul 2).add
      ((hYLim_tend.comp (tendsto_add_atTop_nat 1)).const_mul 2)
    simp only [mul_zero, add_zero, Function.comp_apply] at hlim
    refine ae_eq_of_expectedTimeEnergy_sub_le_zero hY_cont.memProgressiveL2 hYLim_prog
      (le_of_tendsto_of_tendsto tendsto_const_nhds hlim (.of_forall fun k ↦ ?_))
    have := expectedTimeEnergy_nonneg P T ((YZseq (k + 1)).2 - Z)
    linarith [htri (hYZ_prog (k + 1)).1 hY_cont.memProgressiveL2 hYLim_prog]
  have hZ_eq_Lim : Function.uncurry Z =ᵐ[(timeMeasure T).prod P] Function.uncurry ZLim := by
    have hlim := (hYZ_diff_tend.const_mul 2).add
      ((hZLim_tend.comp (tendsto_add_atTop_nat 1)).const_mul 2)
    simp only [mul_zero, add_zero, Function.comp_apply] at hlim
    refine ae_eq_of_expectedTimeEnergy_sub_le_zero hZ_prog hZLim_prog
      (le_of_tendsto_of_tendsto tendsto_const_nhds hlim (.of_forall fun k ↦ ?_))
    have := expectedTimeEnergy_nonneg P T ((YZseq (k + 1)).1 - Y)
    linarith [htri (hYZ_prog (k + 1)).2 hZ_prog hZLim_prog]
  have hexpY := Measure.quasiMeasurePreserving_fst (μ := timeMeasure T) (ν := P) |>.ae
    (expectedProcess_congr_ae_prod hY_eq_Lim)
  have hexpZ := Measure.quasiMeasurePreserving_fst (μ := timeMeasure T) (ν := P) |>.ae
    (expectedProcess_congr_ae_prod hZ_eq_Lim)
  refine ⟨Y, Z, hY_cont, hZ_prog, hYT, Y₀, hY_ito.congr hY_ito.memAtTimeL2_init .rfl
    (memProgressiveL2_meanFieldBSDEDrift hA hAHat hC hCHat hg hY_cont.memProgressiveL2 hZ_prog) ?_
    hZ_prog .rfl hY_cont.1 hY_cont.2.1 fun _ _ ↦ .rfl⟩
  filter_upwards [hY_eq_Lim, hZ_eq_Lim, hexpY, hexpZ] with p hpY hpZ hpeY hpeZ
  simp only [Function.uncurry, meanFieldBSDEDrift_apply] at hpY hpZ hpeY hpeZ ⊢
  rw [hpY, hpZ, hpeY, hpeZ]

private lemma memProgressiveL2_inhomog_of_isLinearMeanFieldBSDESol
    {hW : IsFilteredPreBrownianReal ℱ W P} {T : ℝ≥0}
    {A AHat C CHat : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hA : MemDetLinfty T A) (hAHat : MemDetLinfty T AHat)
    (hC : MemDetLinfty T C) (hCHat : MemDetLinfty T CHat)
    {g : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {ζ : Ω → EuclideanSpace ℝ (Fin d)}
    {Y Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hsol : IsLinearMeanFieldBSDESol hW T A AHat C CHat g ζ Y Z) :
    MemProgressiveL2 ℱ P T g := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure; obtain ⟨_, hito⟩ := hsol.2.2.2
  have hlin : MemProgressiveL2 ℱ P T (fun (t : ℝ≥0) (ω : Ω) ↦
      matVecMul (A (t : ℝ)) (Y t ω) + matVecMul (AHat (t : ℝ)) (expectedProcess P Y t) +
        matVecMul (C (t : ℝ)) (Z t ω) + matVecMul (CHat (t : ℝ)) (expectedProcess P Z t)) :=
    (((hsol.1.memProgressiveL2.matVecMul hA).add
      (hsol.1.memProgressiveL2.expectedProcess.matVecMul hAHat)).add
      (hsol.2.1.matVecMul hC)).add (hsol.2.1.expectedProcess.matVecMul hCHat)
  have heq : g = meanFieldBSDEDrift P A AHat C CHat g Y Z - fun (t : ℝ≥0) (ω : Ω) ↦
      matVecMul (A (t : ℝ)) (Y t ω) + matVecMul (AHat (t : ℝ)) (expectedProcess P Y t) +
        matVecMul (C (t : ℝ)) (Z t ω) + matVecMul (CHat (t : ℝ)) (expectedProcess P Z t) := by
    ext t ω i; simp [meanFieldBSDEDrift_apply]
  rw [heq]; exact hito.memProgressiveL2_drift.sub hlin

private lemma integral_exp_meanFieldBSDEDrift_sq_le [IsProbabilityMeasure P] {T : ℝ≥0}
    (γ : ℝ) {A AHat C CHat : ℝ → Matrix (Fin d) (Fin d) ℝ} {L : ℝ}
    (hA : MemDetLinfty T A) (hAHat : MemDetLinfty T AHat)
    (hC : MemDetLinfty T C) (hCHat : MemDetLinfty T CHat)
    (hAL : ∀ᵐ t : ℝ≥0 ∂(timeMeasure T), ‖A (t : ℝ)‖ ≤ L)
    (hAHatL : ∀ᵐ t : ℝ≥0 ∂(timeMeasure T), ‖AHat (t : ℝ)‖ ≤ L)
    (hCL : ∀ᵐ t : ℝ≥0 ∂(timeMeasure T), ‖C (t : ℝ)‖ ≤ L)
    (hCHatL : ∀ᵐ t : ℝ≥0 ∂(timeMeasure T), ‖CHat (t : ℝ)‖ ≤ L)
    {g Y Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hg : MemProgressiveL2 ℱ P T g) (hY : MemProgressiveL2 ℱ P T Y)
    (hZ : MemProgressiveL2 ℱ P T Z) :
    ∫ p, Real.exp (γ * (p.1 : ℝ)) *
        ‖meanFieldBSDEDrift P A AHat C CHat g Y Z p.1 p.2‖ ^ 2 ∂((timeMeasure T).prod P) ≤
      16 * L ^ 2 * (∫ p, Real.exp (γ * (p.1 : ℝ)) * ‖Y p.1 p.2‖ ^ 2 ∂((timeMeasure T).prod P)) +
        16 * L ^ 2 * (∫ p, Real.exp (γ * (p.1 : ℝ)) * ‖Z p.1 p.2‖ ^ 2 ∂((timeMeasure T).prod P)) +
        2 * ∫ p, Real.exp (γ * (p.1 : ℝ)) * ‖g p.1 p.2‖ ^ 2 ∂((timeMeasure T).prod P) := by
  let dY : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) := fun t ω ↦
    matVecMul (A (t : ℝ)) (Y t ω) + matVecMul (AHat (t : ℝ)) (expectedProcess P Y t)
  let dZ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) := fun t ω ↦
    matVecMul (C (t : ℝ)) (Z t ω) + matVecMul (CHat (t : ℝ)) (expectedProcess P Z t)
  have h1 := integral_exp_add_norm_sq_le γ
    (((hY.matVecMul hA).add (hY.expectedProcess.matVecMul hAHat)).add
      ((hZ.matVecMul hC).add (hZ.expectedProcess.matVecMul hCHat))) hg
  have h2 := integral_exp_add_norm_sq_le γ
    ((hY.matVecMul hA).add (hY.expectedProcess.matVecMul hAHat))
    ((hZ.matVecMul hC).add (hZ.expectedProcess.matVecMul hCHat))
  have hmY := integral_exp_matVecMul_mean_sq_le γ hA hAHat hAL hAHatL hY
  have hmZ := integral_exp_matVecMul_mean_sq_le γ hC hCHat hCL hCHatL hZ
  simp only [Pi.add_apply] at h1 h2
  have heq : ∀ p : ℝ≥0 × Ω,
      meanFieldBSDEDrift P A AHat C CHat g Y Z p.1 p.2 = (dY p.1 p.2 + dZ p.1 p.2) + g p.1 p.2 :=
    fun p ↦ by simp only [meanFieldBSDEDrift_apply, dY, dZ, add_assoc]
  simp only [heq]; linarith

/-- A priori $\mathcal{S}^2$ and $L^2$ energy estimates for any solution `(Y, Z)` to the linear
mean-field BSDE on `[0, T]`, matching the standing linear BSDE estimate of `\cite{LSX2019}`. -/
theorem exists_energy_bound_isLinearMeanFieldBSDESol {T : ℝ≥0}
    {A AHat C CHat : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hA : MemDetLinfty T A) (hAHat : MemDetLinfty T AHat)
    (hC : MemDetLinfty T C) (hCHat : MemDetLinfty T CHat) :
    ∃ K > 0, ∀ {hW : IsFilteredPreBrownianReal ℱ W P},
      (∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) →
      ∀ {g : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {ζ : Ω → EuclideanSpace ℝ (Fin d)}
        {Y Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)},
        IsLinearMeanFieldBSDESol hW T A AHat C CHat g ζ Y Z →
        (∫ ω, (sSup ((fun t ↦ ‖Y t ω‖) '' Icc 0 T)) ^ 2 ∂P +
            expectedTimeEnergy P T Y + expectedTimeEnergy P T Z ≤
          K * (∫ ω, ‖ζ ω‖ ^ 2 ∂P + expectedTimeEnergy P T g)) ∧
        ∫ ω, ‖Y 0 ω‖ ^ 2 ∂P ≤ K * (∫ ω, ‖ζ ω‖ ^ 2 ∂P + expectedTimeEnergy P T g) := by
  obtain ⟨L, _, hAL, hAHatL, hCL, hCHatL⟩ := exists_common_det_bound_four hA hAHat hC hCHat
  let β : ℝ := 128 * L ^ 2 + 64; have hβ : 0 < β := by positivity
  let C₀ : ℝ := Real.exp (β * T) * max 1 (4 / β)
  let C_Y : ℝ := (4 / β) * C₀; let C_Z : ℝ := 2 * C₀; let C_b : ℝ := 16 * L ^ 2 * (C_Y + C_Z) + 2
  let K : ℝ := 3 * C₀ + 3 * (T : ℝ) * C_b + 12 * C_Z + C_Y + C_Z
  have hC₀ : 0 < C₀ := mul_pos (Real.exp_pos _) (lt_of_lt_of_le one_pos (le_max_left _ _))
  refine ⟨K, by positivity, fun {hW} hc {g ζ Y Z} hsol ↦ ?_⟩
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hg := memProgressiveL2_inhomog_of_isLinearMeanFieldBSDESol hA hAHat hC hCHat hsol
  obtain ⟨Y₀, hito⟩ := hsol.2.2.2; have hY := hsol.1.memProgressiveL2; have hZ := hsol.2.1
  let Eβ (U : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) : ℝ :=
    ∫ p, Real.exp (β * (p.1 : ℝ)) * ‖U p.1 p.2‖ ^ 2 ∂((timeMeasure T).prod P)
  have hEY_nn : 0 ≤ Eβ Y := integral_nonneg fun _ ↦ mul_nonneg (Real.exp_nonneg _) (sq_nonneg _)
  have hEZ_nn : 0 ≤ Eβ Z := integral_nonneg fun _ ↦ mul_nonneg (Real.exp_nonneg _) (sq_nonneg _)
  have hY₀_nn : 0 ≤ ∫ ω, ‖Y₀ ω‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have hbd := (integral_exp_ito_bounds hc hito hβ).2
  have hdrift_bd := integral_exp_meanFieldBSDEDrift_sq_le β hA hAHat hC hCHat hAL hAHatL hCL hCHatL
    hg hY hZ
  have hYT : ∫ ω, ‖Y T ω‖ ^ 2 ∂P = ∫ ω, ‖ζ ω‖ ^ 2 ∂P :=
    integral_congr_ae (hsol.2.2.1.mono fun ω hω ↦ by dsimp only; rw [hω])
  have hcoef_le : (2 / β) * (16 * L ^ 2) ≤ 1 / 4 := by
    rw [mul_comm, mul_div_assoc', div_le_iff₀ hβ]; nlinarith
  have hcoefY : (2 / β) * (16 * L ^ 2) ≤ β / 4 :=
    hcoef_le.trans (by dsimp only [β]; linarith [sq_nonneg L])
  have hcoefZ : (2 / β) * (16 * L ^ 2) ≤ 1 / 2 := hcoef_le.trans (by norm_num)
  have hmul := mul_le_mul_of_nonneg_left hdrift_bd (show 0 ≤ 2 / β by positivity)
  have hg_sand := (exp_energy_sandwich hβ.le hg).2.2.2
  have hmax1 : Real.exp (β * T) ≤ C₀ := le_mul_of_one_le_right (Real.exp_nonneg _) (le_max_left _ _)
  have hmax2 : (4 / β) * Real.exp (β * T) ≤ C₀ := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left (le_max_right _ _) (Real.exp_nonneg _)
  have hζ_nn : 0 ≤ ∫ ω, ‖ζ ω‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have hg_nn := expectedTimeEnergy_nonneg P T g
  have hcomb : ∫ ω, ‖Y₀ ω‖ ^ 2 ∂P + (β / 4) * Eβ Y + (1 / 2) * Eβ Z ≤
      C₀ * (∫ ω, ‖ζ ω‖ ^ 2 ∂P + expectedTimeEnergy P T g) := by
    have h4β : (2 / β) * (2 * Eβ g) ≤ C₀ * expectedTimeEnergy P T g := by
      calc (2 / β) * (2 * Eβ g) = (4 / β) * Eβ g := by ring
        _ ≤ (4 / β) * (Real.exp (β * T) * expectedTimeEnergy P T g) :=
          mul_le_mul_of_nonneg_left hg_sand (by positivity)
        _ ≤ C₀ * expectedTimeEnergy P T g := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hmax2 hg_nn
    nlinarith
  have hY₀_bd : ∫ ω, ‖Y₀ ω‖ ^ 2 ∂P ≤ C₀ * (∫ ω, ‖ζ ω‖ ^ 2 ∂P + expectedTimeEnergy P T g) := by
    have : 0 ≤ (β / 4) * Eβ Y := mul_nonneg (by positivity) hEY_nn
    have : 0 ≤ (1 / 2 : ℝ) * Eβ Z := mul_nonneg (by norm_num) hEZ_nn; linarith
  have hY_en_bd : expectedTimeEnergy P T Y ≤
      C_Y * (∫ ω, ‖ζ ω‖ ^ 2 ∂P + expectedTimeEnergy P T g) := by
    have : 0 ≤ (1 / 2 : ℝ) * Eβ Z := mul_nonneg (by norm_num) hEZ_nn
    have h1 := mul_le_mul_of_nonneg_left (show (β / 4) * Eβ Y ≤
        C₀ * (∫ ω, ‖ζ ω‖ ^ 2 ∂P + expectedTimeEnergy P T g) by linarith)
      (show 0 ≤ 4 / β by positivity)
    have h2 : (4 / β) * ((β / 4) * Eβ Y) = Eβ Y := by field_simp [hβ.ne']
    exact (exp_energy_sandwich hβ.le hY).2.2.1.trans (by dsimp only [C_Y]; nlinarith)
  have hZ_en_bd : expectedTimeEnergy P T Z ≤
      C_Z * (∫ ω, ‖ζ ω‖ ^ 2 ∂P + expectedTimeEnergy P T g) := by
    have : 0 ≤ (β / 4) * Eβ Y := mul_nonneg (by positivity) hEY_nn
    exact (exp_energy_sandwich hβ.le hZ).2.2.1.trans (by dsimp only [C_Z]; linarith)
  have hdrift0 : expectedTimeEnergy P T (meanFieldBSDEDrift P A AHat C CHat g Y Z) ≤
      C_b * (∫ ω, ‖ζ ω‖ ^ 2 ∂P + expectedTimeEnergy P T g) := by
    have h0 := integral_exp_meanFieldBSDEDrift_sq_le 0 hA hAHat hC hCHat hAL hAHatL hCL hCHatL
      hg hY hZ
    simp only [zero_mul, Real.exp_zero, one_mul, ← expectedTimeEnergy_apply] at h0
    dsimp only [C_b]; nlinarith
  have hdoob := hito.integral_sq_sSup_norm_Icc_le hc; have hT0 : (0 : ℝ) ≤ T := T.coe_nonneg
  have hY0_eq : ∫ ω, ‖Y 0 ω‖ ^ 2 ∂P = ∫ ω, ‖Y₀ ω‖ ^ 2 ∂P :=
    integral_congr_ae ((hito.zero_ae_eq hc).mono fun ω hω ↦ by dsimp only; rw [hω])
  have hC₀_le_K : C₀ ≤ K := by
    dsimp only [K]; nlinarith [show 0 ≤ C_Y by positivity, show 0 ≤ C_Z by positivity,
      show 0 ≤ (T : ℝ) * C_b by positivity]
  refine ⟨by dsimp only [K]; nlinarith, ?_⟩
  rw [hY0_eq]; exact hY₀_bd.trans (mul_le_mul_of_nonneg_right hC₀_le_K (add_nonneg hζ_nn hg_nn))

namespace IsLinearMeanFieldBSDESol

/-- Zero solves the homogeneous linear mean-field BSDE. -/
theorem zero (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (T : ℝ≥0)
    (A AHat C CHat : ℝ → Matrix (Fin d) (Fin d) ℝ) :
    IsLinearMeanFieldBSDESol hW T A AHat C CHat 0 0 0 0 := by
  have h0g : meanFieldBSDEDrift P A AHat C CHat
      (0 : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) 0 0 = 0 := by
    ext t ω i; simp [meanFieldBSDEDrift_apply, expectedProcess_apply]
  exact ⟨memContinuousL2_zero ℱ P T, memProgressiveL2_zero ℱ P T, .rfl, 0,
    by rw [h0g]; exact isVecItoProcessOn_zero hW hc T⟩

/-- Congruence of `IsLinearMeanFieldBSDESol` under a.e.-equal `g` and terminal condition `ζ`. -/
theorem congr_data {hW : IsFilteredPreBrownianReal ℱ W P} {T : ℝ≥0}
    {A AHat C CHat : ℝ → Matrix (Fin d) (Fin d) ℝ} (hA : MemDetLinfty T A)
    (hAHat : MemDetLinfty T AHat) (hC : MemDetLinfty T C) (hCHat : MemDetLinfty T CHat)
    {g₁ g₂ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {ζ₁ ζ₂ : Ω → EuclideanSpace ℝ (Fin d)}
    {Y Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hg₂ : MemProgressiveL2 ℱ P T g₂)
    (hg_ae : Function.uncurry g₁ =ᵐ[(timeMeasure T).prod P] Function.uncurry g₂)
    (hζ_ae : ζ₁ =ᵐ[P] ζ₂) (h : IsLinearMeanFieldBSDESol hW T A AHat C CHat g₁ ζ₁ Y Z) :
    IsLinearMeanFieldBSDESol hW T A AHat C CHat g₂ ζ₂ Y Z := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure; obtain ⟨Y₀, hito⟩ := h.2.2.2
  refine ⟨h.1, h.2.1, h.2.2.1.trans hζ_ae, Y₀, hito.congr hito.memAtTimeL2_init .rfl
    (memProgressiveL2_meanFieldBSDEDrift hA hAHat hC hCHat hg₂ h.1.memProgressiveL2 h.2.1) ?_
    h.2.1 .rfl h.1.1 h.1.2.1 fun _ _ ↦ .rfl⟩
  filter_upwards [hg_ae] with p hp
  simp only [Function.uncurry, meanFieldBSDEDrift_apply] at hp ⊢; rw [hp]

/-- Addition of solutions to the linear mean-field BSDE. -/
theorem add {hW : IsFilteredPreBrownianReal ℱ W P} (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {T : ℝ≥0} {A AHat C CHat : ℝ → Matrix (Fin d) (Fin d) ℝ} (hA : MemDetLinfty T A)
    (hAHat : MemDetLinfty T AHat) (hC : MemDetLinfty T C) (hCHat : MemDetLinfty T CHat)
    {g₁ g₂ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {ζ₁ ζ₂ : Ω → EuclideanSpace ℝ (Fin d)}
    {Y₁ Z₁ Y₂ Z₂ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (h₁ : IsLinearMeanFieldBSDESol hW T A AHat C CHat g₁ ζ₁ Y₁ Z₁)
    (h₂ : IsLinearMeanFieldBSDESol hW T A AHat C CHat g₂ ζ₂ Y₂ Z₂) :
    IsLinearMeanFieldBSDESol hW T A AHat C CHat (g₁ + g₂) (ζ₁ + ζ₂) (Y₁ + Y₂) (Z₁ + Z₂) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hg₁ := memProgressiveL2_inhomog_of_isLinearMeanFieldBSDESol hA hAHat hC hCHat h₁
  have hg₂ := memProgressiveL2_inhomog_of_isLinearMeanFieldBSDESol hA hAHat hC hCHat h₂
  obtain ⟨Y₁₀, hito₁⟩ := h₁.2.2.2; obtain ⟨Y₂₀, hito₂⟩ := h₂.2.2.2
  have hYsum := h₁.1.add h₂.1; have hZsum := h₁.2.1.add h₂.2.1
  have hexpY := Measure.quasiMeasurePreserving_fst (μ := timeMeasure T) (ν := P) |>.ae
    (expectedProcess_add_ae_time h₁.1.memProgressiveL2 h₂.1.memProgressiveL2)
  have hexpZ := Measure.quasiMeasurePreserving_fst (μ := timeMeasure T) (ν := P) |>.ae
    (expectedProcess_add_ae_time h₁.2.1 h₂.2.1)
  refine ⟨hYsum, hZsum, h₁.2.2.1.add h₂.2.2.1, Y₁₀ + Y₂₀,
    (hito₁.add hc hito₂).congr (hito₁.memAtTimeL2_init.add hito₂.memAtTimeL2_init) .rfl
      (memProgressiveL2_meanFieldBSDEDrift hA hAHat hC hCHat (hg₁.add hg₂)
        hYsum.memProgressiveL2 hZsum) ?_ hZsum .rfl hYsum.1 hYsum.2.1 fun _ _ ↦ .rfl⟩
  filter_upwards [hexpY, hexpZ] with p hpY hpZ
  ext j; simp only [Function.uncurry, Pi.add_apply, PiLp.add_apply, meanFieldBSDEDrift_apply,
    hpY, hpZ, matVecMul_add, matVecMul_apply]; ring

/-- Scalar multiplication of solutions to the linear mean-field BSDE. -/
theorem smul {hW : IsFilteredPreBrownianReal ℱ W P} (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {T : ℝ≥0} {A AHat C CHat : ℝ → Matrix (Fin d) (Fin d) ℝ} (hA : MemDetLinfty T A)
    (hAHat : MemDetLinfty T AHat) (hC : MemDetLinfty T C) (hCHat : MemDetLinfty T CHat) (r : ℝ)
    {g : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {ζ : Ω → EuclideanSpace ℝ (Fin d)}
    {Y Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (h : IsLinearMeanFieldBSDESol hW T A AHat C CHat g ζ Y Z) :
    IsLinearMeanFieldBSDESol hW T A AHat C CHat
      (fun t ω ↦ r • g t ω) (fun ω ↦ r • ζ ω) (fun t ω ↦ r • Y t ω) (fun t ω ↦ r • Z t ω) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hg := memProgressiveL2_inhomog_of_isLinearMeanFieldBSDESol hA hAHat hC hCHat h
  obtain ⟨Y₀, hito⟩ := h.2.2.2; have hYsc := h.1.smul r; have hZsc := h.2.1.smul r
  refine ⟨hYsc, hZsc, h.2.2.1.mono fun ω hω ↦ by dsimp only; rw [hω], fun ω ↦ r • Y₀ ω,
    (hito.smul hc r).congr (hito.memAtTimeL2_init.smul r) .rfl
      (memProgressiveL2_meanFieldBSDEDrift hA hAHat hC hCHat (hg.smul r)
        hYsc.memProgressiveL2 hZsc)
      (.of_forall fun p ↦ by simp only [Function.uncurry, meanFieldBSDEDrift_apply,
        expectedProcess_apply, integral_smul, matVecMul_smul, smul_add])
      hZsc .rfl hYsc.1 hYsc.2.1 fun _ _ ↦ .rfl⟩

/-- Subtraction of solutions to the linear mean-field BSDE. -/
theorem sub {hW : IsFilteredPreBrownianReal ℱ W P} (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {T : ℝ≥0} {A AHat C CHat : ℝ → Matrix (Fin d) (Fin d) ℝ} (hA : MemDetLinfty T A)
    (hAHat : MemDetLinfty T AHat) (hC : MemDetLinfty T C) (hCHat : MemDetLinfty T CHat)
    {g₁ g₂ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {ζ₁ ζ₂ : Ω → EuclideanSpace ℝ (Fin d)}
    {Y₁ Z₁ Y₂ Z₂ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (h₁ : IsLinearMeanFieldBSDESol hW T A AHat C CHat g₁ ζ₁ Y₁ Z₁)
    (h₂ : IsLinearMeanFieldBSDESol hW T A AHat C CHat g₂ ζ₂ Y₂ Z₂) :
    IsLinearMeanFieldBSDESol hW T A AHat C CHat (g₁ - g₂) (ζ₁ - ζ₂) (Y₁ - Y₂) (Z₁ - Z₂) := by
  simpa only [sub_eq_add_neg] using h₁.add hc hA hAHat hC hCHat
    (by convert h₂.smul hc hA hAHat hC hCHat (-1) using 1 <;> ext <;> simp)

private lemma sub_energy_le_zero {hW : IsFilteredPreBrownianReal ℱ W P}
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {T : ℝ≥0}
    {A AHat C CHat : ℝ → Matrix (Fin d) (Fin d) ℝ} (hA : MemDetLinfty T A)
    (hAHat : MemDetLinfty T AHat) (hC : MemDetLinfty T C) (hCHat : MemDetLinfty T CHat)
    {g : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {ζ : Ω → EuclideanSpace ℝ (Fin d)}
    {Y₁ Z₁ Y₂ Z₂ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (h₁ : IsLinearMeanFieldBSDESol hW T A AHat C CHat g ζ Y₁ Z₁)
    (h₂ : IsLinearMeanFieldBSDESol hW T A AHat C CHat g ζ Y₂ Z₂) :
    (∫ ω, (sSup ((fun t ↦ ‖(Y₁ - Y₂) t ω‖) '' Icc 0 T)) ^ 2 ∂P +
        expectedTimeEnergy P T (Y₁ - Y₂) + expectedTimeEnergy P T (Z₁ - Z₂)) ≤ 0 := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨K, _, hK⟩ :=
    exists_energy_bound_isLinearMeanFieldBSDESol (ℱ := ℱ) (P := P) hA hAHat hC hCHat
  have hsub := h₁.sub hc hA hAHat hC hCHat h₂; rw [sub_self, sub_self] at hsub
  have hrhs0 : K * (∫ ω, ‖(0 : Ω → EuclideanSpace ℝ (Fin d)) ω‖ ^ 2 ∂P +
      expectedTimeEnergy P T (0 : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))) = 0 := by
    simp [expectedTimeEnergy_apply]
  linarith [(hK hc hsub).1]

/-- Uniqueness up to indistinguishability on `[0, T]` for `Y` in `IsLinearMeanFieldBSDESol`. -/
theorem ae_eq_on_Icc {hW : IsFilteredPreBrownianReal ℱ W P}
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {T : ℝ≥0}
    {A AHat C CHat : ℝ → Matrix (Fin d) (Fin d) ℝ} (hA : MemDetLinfty T A)
    (hAHat : MemDetLinfty T AHat) (hC : MemDetLinfty T C) (hCHat : MemDetLinfty T CHat)
    {g : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {ζ : Ω → EuclideanSpace ℝ (Fin d)}
    {Y₁ Z₁ Y₂ Z₂ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (h₁ : IsLinearMeanFieldBSDESol hW T A AHat C CHat g ζ Y₁ Z₁)
    (h₂ : IsLinearMeanFieldBSDESol hW T A AHat C CHat g ζ Y₂ Z₂) :
    ∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T, Y₁ t ω = Y₂ t ω := by
  have hdiff := h₁.1.sub h₂.1; have := expectedTimeEnergy_nonneg P T (Y₁ - Y₂)
  have := expectedTimeEnergy_nonneg P T (Z₁ - Z₂)
  have hsq : ∫ ω, (sSup ((fun t ↦ ‖(Y₁ - Y₂) t ω‖) '' Icc 0 T)) ^ 2 ∂P ≤ 0 := by
    linarith [sub_energy_le_zero hc hA hAHat hC hCHat h₁ h₂]
  have h0_ae : (fun ω ↦ (sSup ((fun t ↦ ‖(Y₁ - Y₂) t ω‖) '' Icc 0 T)) ^ 2) =ᵐ[P] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _) hdiff.2.2.integrable_sq).mp
      (le_antisymm hsq (integral_nonneg fun _ ↦ sq_nonneg _))
  filter_upwards [h0_ae, hdiff.2.1] with ω h0 hcY t ht
  exact sub_eq_zero.mp (norm_le_zero_iff.mp
    ((le_csSup (isCompact_Icc.image_of_continuousOn hcY.norm).bddAbove ⟨t, ht, rfl⟩).trans_eq
      (sq_eq_zero_iff.mp h0)))

/-- Uniqueness up to `(timeMeasure T).prod P`-a.e. equality for `Z` in
`IsLinearMeanFieldBSDESol`. -/
theorem ae_eq_prod {hW : IsFilteredPreBrownianReal ℱ W P}
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {T : ℝ≥0}
    {A AHat C CHat : ℝ → Matrix (Fin d) (Fin d) ℝ} (hA : MemDetLinfty T A)
    (hAHat : MemDetLinfty T AHat) (hC : MemDetLinfty T C) (hCHat : MemDetLinfty T CHat)
    {g : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {ζ : Ω → EuclideanSpace ℝ (Fin d)}
    {Y₁ Z₁ Y₂ Z₂ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (h₁ : IsLinearMeanFieldBSDESol hW T A AHat C CHat g ζ Y₁ Z₁)
    (h₂ : IsLinearMeanFieldBSDESol hW T A AHat C CHat g ζ Y₂ Z₂) :
    Function.uncurry Z₁ =ᵐ[(timeMeasure T).prod P] Function.uncurry Z₂ := by
  have := expectedTimeEnergy_nonneg P T (Y₁ - Y₂)
  exact ae_eq_of_expectedTimeEnergy_sub_le_zero h₁.2.1 h₂.2.1
    (by linarith [sub_energy_le_zero hc hA hAHat hC hCHat h₁ h₂,
      integral_nonneg (μ := P) fun ω ↦ sq_nonneg (sSup ((fun t ↦ ‖(Y₁ - Y₂) t ω‖) '' Icc 0 T))])

/-- Fixed-time `P`-a.e. uniqueness at any `t ≤ T` for `Y` in `IsLinearMeanFieldBSDESol`. -/
theorem ae_eq_at {hW : IsFilteredPreBrownianReal ℱ W P}
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {T : ℝ≥0}
    {A AHat C CHat : ℝ → Matrix (Fin d) (Fin d) ℝ} (hA : MemDetLinfty T A)
    (hAHat : MemDetLinfty T AHat) (hC : MemDetLinfty T C) (hCHat : MemDetLinfty T CHat)
    {g : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {ζ : Ω → EuclideanSpace ℝ (Fin d)}
    {Y₁ Z₁ Y₂ Z₂ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (h₁ : IsLinearMeanFieldBSDESol hW T A AHat C CHat g ζ Y₁ Z₁)
    (h₂ : IsLinearMeanFieldBSDESol hW T A AHat C CHat g ζ Y₂ Z₂)
    {t : ℝ≥0} (ht : t ≤ T) : Y₁ t =ᵐ[P] Y₂ t :=
  (ae_eq_on_Icc hc hA hAHat hC hCHat h₁ h₂).mono fun _ hω ↦ hω t ⟨zero_le, ht⟩

end IsLinearMeanFieldBSDESol

/-! ### 2. Controlled Mean-Field State BSDE -/

/-- Control and nonhomogeneous drift contribution
`B(t) u(t) + \widehat{B}(t) \mathbb{E}[u(t)] + f(t)` in `\label{station 1}` (`lines 213–218`). -/
def stateBSDEInhomog (P : Measure Ω) (c : MeanFieldCoeffs n m)
    (f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) (u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m))
    (t : ℝ≥0) (ω : Ω) : EuclideanSpace ℝ (Fin n) :=
  matVecMul (c.B (t : ℝ)) (u t ω) + matVecMul (c.BHat (t : ℝ)) (expectedProcess P u t) + f t ω

/-- Definitional expansion of `stateBSDEInhomog`. -/
theorem stateBSDEInhomog_def (P : Measure Ω) (c : MeanFieldCoeffs n m)
    (f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) (u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) :
    stateBSDEInhomog P c f u = fun (t : ℝ≥0) (ω : Ω) ↦ matVecMul (c.B (t : ℝ)) (u t ω) +
      matVecMul (c.BHat (t : ℝ)) (expectedProcess P u t) + f t ω := by rfl

/-- Pointwise evaluation of `stateBSDEInhomog`. -/
@[simp, grind =] theorem stateBSDEInhomog_apply (P : Measure Ω) (c : MeanFieldCoeffs n m)
    (f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) (u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m))
    (t : ℝ≥0) (ω : Ω) : stateBSDEInhomog P c f u t ω = matVecMul (c.B (t : ℝ)) (u t ω) +
      matVecMul (c.BHat (t : ℝ)) (expectedProcess P u t) + f t ω := by rfl

/-- `stateBSDEInhomog` belongs to `MemProgressiveL2` under Assumption `A1` and admissible `u`. -/
theorem memProgressiveL2_stateBSDEInhomog [IsProbabilityMeasure P] {T : ℝ≥0}
    {c : MeanFieldCoeffs n m} {f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    {u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} (hc : IsAssumptionA1 ℱ P T c f)
    (hu : MemProgressiveL2 ℱ P T u) : MemProgressiveL2 ℱ P T (stateBSDEInhomog P c f u) :=
  ((hu.matVecMul hc.1.2.2.1).add (hu.expectedProcess.matVecMul hc.1.2.2.2.1)).add hc.2

/-- Solution predicate on `[0, T]` for the controlled mean-field linear state BSDE
`\label{station 1}` (`lines 213–218` of `main.tex`). -/
@[expose] def IsStateBSDESol (hW : IsFilteredPreBrownianReal ℱ W P) (T : ℝ≥0)
    (c : MeanFieldCoeffs n m) (f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n))
    (ζ : Ω → EuclideanSpace ℝ (Fin n)) (u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m))
    (Y Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) : Prop :=
  IsLinearMeanFieldBSDESol hW T c.A c.AHat c.C c.CHat (stateBSDEInhomog P c f u) ζ Y Z

/-- Definitional expansion of `IsStateBSDESol`. -/
theorem isStateBSDESol_def (hW : IsFilteredPreBrownianReal ℱ W P) (T : ℝ≥0)
    (c : MeanFieldCoeffs n m) (f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n))
    (ζ : Ω → EuclideanSpace ℝ (Fin n)) (u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m))
    (Y Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) : IsStateBSDESol hW T c f ζ u Y Z =
      IsLinearMeanFieldBSDESol hW T c.A c.AHat c.C c.CHat (stateBSDEInhomog P c f u) ζ Y Z := by rfl

/-- Characterization of `IsStateBSDESol`. -/
@[simp, grind =] theorem isStateBSDESol_iff (hW : IsFilteredPreBrownianReal ℱ W P) (T : ℝ≥0)
    (c : MeanFieldCoeffs n m) (f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n))
    (ζ : Ω → EuclideanSpace ℝ (Fin n)) (u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m))
    (Y Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) : IsStateBSDESol hW T c f ζ u Y Z ↔
      IsLinearMeanFieldBSDESol hW T c.A c.AHat c.C c.CHat (stateBSDEInhomog P c f u) ζ Y Z := by rfl

/-- Existence of a solution to the controlled state BSDE `\label{station 1}` under Assumption
`A1`. -/
theorem exists_isStateBSDESol (hSW : IsStandardWienerFiltration ℱ W P) {T : ℝ≥0}
    {c : MeanFieldCoeffs n m} {f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    {ζ : Ω → EuclideanSpace ℝ (Fin n)} {u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    (hc : IsAssumptionA1 ℱ P T c f) (hζ : MemAtTimeL2 ℱ P T ζ)
    (hu : MemProgressiveL2 ℱ P T u) :
    ∃ Y Z, IsStateBSDESol hSW.isFilteredPreBrownian T c f ζ u Y Z :=
  have := hSW.isProbabilityMeasure
  exists_isLinearMeanFieldBSDESol hSW hc.1.1 hc.1.2.1 hc.1.2.2.2.2.1 hc.1.2.2.2.2.2
    (memProgressiveL2_stateBSDEInhomog hc hu) hζ

/-- Canonical chosen state process `Y` solving `\label{station 1}` for `(c, f, ζ, u)`. -/
def stateBSDEY (hSW : IsStandardWienerFiltration ℱ W P) (T : ℝ≥0) (c : MeanFieldCoeffs n m)
    (f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) (ζ : Ω → EuclideanSpace ℝ (Fin n))
    (u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n) := by
  classical
  exact if h : IsAssumptionA1 ℱ P T c f ∧ MemAtTimeL2 ℱ P T ζ ∧ MemProgressiveL2 ℱ P T u then
    (exists_isStateBSDESol hSW h.1 h.2.1 h.2.2).choose else 0

/-- Definitional expansion of `stateBSDEY`. -/
theorem stateBSDEY_def (hSW : IsStandardWienerFiltration ℱ W P) (T : ℝ≥0)
    (c : MeanFieldCoeffs n m) (f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n))
    (ζ : Ω → EuclideanSpace ℝ (Fin n)) (u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) :
    stateBSDEY hSW T c f ζ u = by
      classical
      exact if h : IsAssumptionA1 ℱ P T c f ∧ MemAtTimeL2 ℱ P T ζ ∧ MemProgressiveL2 ℱ P T u then
        (exists_isStateBSDESol hSW h.1 h.2.1 h.2.2).choose else 0 := by rfl

/-- Canonical chosen diffusion process `Z` solving `\label{station 1}` for `(c, f, ζ, u)`. -/
def stateBSDEZ (hSW : IsStandardWienerFiltration ℱ W P) (T : ℝ≥0) (c : MeanFieldCoeffs n m)
    (f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) (ζ : Ω → EuclideanSpace ℝ (Fin n))
    (u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n) := by
  classical
  exact if h : IsAssumptionA1 ℱ P T c f ∧ MemAtTimeL2 ℱ P T ζ ∧ MemProgressiveL2 ℱ P T u then
    (exists_isStateBSDESol hSW h.1 h.2.1 h.2.2).choose_spec.choose else 0

/-- Definitional expansion of `stateBSDEZ`. -/
theorem stateBSDEZ_def (hSW : IsStandardWienerFiltration ℱ W P) (T : ℝ≥0)
    (c : MeanFieldCoeffs n m) (f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n))
    (ζ : Ω → EuclideanSpace ℝ (Fin n)) (u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) :
    stateBSDEZ hSW T c f ζ u = by
      classical
      exact if h : IsAssumptionA1 ℱ P T c f ∧ MemAtTimeL2 ℱ P T ζ ∧ MemProgressiveL2 ℱ P T u then
        (exists_isStateBSDESol hSW h.1 h.2.1 h.2.2).choose_spec.choose else 0 := by rfl

/-- Specification theorem for `(stateBSDEY, stateBSDEZ)`. -/
theorem isStateBSDESol_stateBSDE (hSW : IsStandardWienerFiltration ℱ W P) {T : ℝ≥0}
    {c : MeanFieldCoeffs n m} {f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    {ζ : Ω → EuclideanSpace ℝ (Fin n)} {u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    (hc : IsAssumptionA1 ℱ P T c f) (hζ : MemAtTimeL2 ℱ P T ζ)
    (hu : MemProgressiveL2 ℱ P T u) : IsStateBSDESol hSW.isFilteredPreBrownian T c f ζ u
      (stateBSDEY hSW T c f ζ u) (stateBSDEZ hSW T c f ζ u) := by
  classical
  rw [stateBSDEY_def, stateBSDEZ_def, dite_eq_left ⟨hc, hζ, hu⟩, dite_eq_left ⟨hc, hζ, hu⟩]
  exact (exists_isStateBSDESol hSW hc hζ hu).choose_spec.choose_spec

/-- `stateBSDEY` belongs to `MemContinuousL2 ℱ P T`. -/
theorem memContinuousL2_stateBSDEY (hSW : IsStandardWienerFiltration ℱ W P) {T : ℝ≥0}
    {c : MeanFieldCoeffs n m} {f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    {ζ : Ω → EuclideanSpace ℝ (Fin n)} {u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    (hc : IsAssumptionA1 ℱ P T c f) (hζ : MemAtTimeL2 ℱ P T ζ)
    (hu : MemProgressiveL2 ℱ P T u) : MemContinuousL2 ℱ P T (stateBSDEY hSW T c f ζ u) :=
  (isStateBSDESol_stateBSDE hSW hc hζ hu).1

/-- `stateBSDEZ` belongs to `MemProgressiveL2 ℱ P T`. -/
theorem memProgressiveL2_stateBSDEZ (hSW : IsStandardWienerFiltration ℱ W P) {T : ℝ≥0}
    {c : MeanFieldCoeffs n m} {f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    {ζ : Ω → EuclideanSpace ℝ (Fin n)} {u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    (hc : IsAssumptionA1 ℱ P T c f) (hζ : MemAtTimeL2 ℱ P T ζ)
    (hu : MemProgressiveL2 ℱ P T u) : MemProgressiveL2 ℱ P T (stateBSDEZ hSW T c f ζ u) :=
  (isStateBSDESol_stateBSDE hSW hc hζ hu).2.1

/-- `stateBSDEY` agrees `P`-a.e. with `ζ` at terminal time `T`. -/
theorem stateBSDEY_T_ae_eq (hSW : IsStandardWienerFiltration ℱ W P) {T : ℝ≥0}
    {c : MeanFieldCoeffs n m} {f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    {ζ : Ω → EuclideanSpace ℝ (Fin n)} {u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    (hc : IsAssumptionA1 ℱ P T c f) (hζ : MemAtTimeL2 ℱ P T ζ)
    (hu : MemProgressiveL2 ℱ P T u) : stateBSDEY hSW T c f ζ u T =ᵐ[P] ζ :=
  (isStateBSDESol_stateBSDE hSW hc hζ hu).2.2.1

/-- `stateBSDEY ... 0` belongs to `MemAtTimeL2 ℱ P 0`. -/
theorem memAtTimeL2_stateBSDEY_zero (hSW : IsStandardWienerFiltration ℱ W P) {T : ℝ≥0}
    {c : MeanFieldCoeffs n m} {f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    {ζ : Ω → EuclideanSpace ℝ (Fin n)} {u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    (hc : IsAssumptionA1 ℱ P T c f) (hζ : MemAtTimeL2 ℱ P T ζ)
    (hu : MemProgressiveL2 ℱ P T u) : MemAtTimeL2 ℱ P 0 (stateBSDEY hSW T c f ζ u 0) :=
  (memContinuousL2_stateBSDEY hSW hc hζ hu).memAtTimeL2 zero_le

/-- A priori $\mathcal{S}^2$ and $L^2$ energy estimates for any solution `(Y, Z)` to the
controlled state BSDE `\label{station 1}`. -/
theorem exists_energy_bound_isStateBSDESol {T : ℝ≥0} {c : MeanFieldCoeffs n m}
    (hc : IsBoundedCoeffs T c) :
    ∃ K > 0, ∀ {hW : IsFilteredPreBrownianReal ℱ W P},
      (∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) →
      ∀ {f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {ζ : Ω → EuclideanSpace ℝ (Fin n)}
        {u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {Y Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)},
        MemProgressiveL2 ℱ P T f → MemProgressiveL2 ℱ P T u →
        IsStateBSDESol hW T c f ζ u Y Z →
        (∫ ω, (sSup ((fun t ↦ ‖Y t ω‖) '' Icc 0 T)) ^ 2 ∂P +
            expectedTimeEnergy P T Y + expectedTimeEnergy P T Z ≤
          K * (∫ ω, ‖ζ ω‖ ^ 2 ∂P + expectedTimeEnergy P T f + expectedTimeEnergy P T u)) ∧
        ∫ ω, ‖Y 0 ω‖ ^ 2 ∂P ≤
          K * (∫ ω, ‖ζ ω‖ ^ 2 ∂P + expectedTimeEnergy P T f + expectedTimeEnergy P T u) := by
  obtain ⟨K₀, hK₀, hK⟩ := exists_energy_bound_isLinearMeanFieldBSDESol (ℱ := ℱ) (P := P)
    hc.1 hc.2.1 hc.2.2.2.2.1 hc.2.2.2.2.2
  obtain ⟨c₁, _, hc₁⟩ := hc.2.2.1.exists_ae_norm_le
  obtain ⟨c₂, _, hc₂⟩ := hc.2.2.2.1.exists_ae_norm_le; let L_B : ℝ := max c₁ c₂
  let K : ℝ := K₀ * max 2 (8 * L_B ^ 2)
  refine ⟨K, by positivity, fun {hW} hcont {f ζ u Y Z} hf hu hsol ↦ ?_⟩
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hinh_bd : expectedTimeEnergy P T (stateBSDEInhomog P c f u) ≤
      8 * L_B ^ 2 * expectedTimeEnergy P T u + 2 * expectedTimeEnergy P T f := by
    have hadd := integral_exp_add_norm_sq_le 0
      ((hu.matVecMul hc.2.2.1).add (hu.expectedProcess.matVecMul hc.2.2.2.1)) hf
    have hmat := integral_exp_matVecMul_mean_sq_le 0 hc.2.2.1 hc.2.2.2.1
      ((ae_timeMeasure_norm_le_of_memDetLinfty hc₁).mono fun _ h ↦ h.trans (le_max_left _ _))
      ((ae_timeMeasure_norm_le_of_memDetLinfty hc₂).mono fun _ h ↦ h.trans (le_max_right _ _)) hu
    simp only [zero_mul, Real.exp_zero, one_mul, Pi.add_apply] at hadd hmat
    simp only [expectedTimeEnergy_apply, stateBSDEInhomog_apply]; linarith
  have hbd := hK hcont hsol; have : 0 ≤ ∫ ω, ‖ζ ω‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have := expectedTimeEnergy_nonneg P T f; have := expectedTimeEnergy_nonneg P T u
  have hmul : K₀ * (∫ ω, ‖ζ ω‖ ^ 2 ∂P + expectedTimeEnergy P T (stateBSDEInhomog P c f u)) ≤
      K * (∫ ω, ‖ζ ω‖ ^ 2 ∂P + expectedTimeEnergy P T f + expectedTimeEnergy P T u) := by
    dsimp only [K]; rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (by nlinarith [le_max_left (2 : ℝ) (8 * L_B ^ 2), le_max_right (2 : ℝ) (8 * L_B ^ 2)]) hK₀.le
  exact ⟨hbd.1.trans hmul, hbd.2.trans hmul⟩

namespace IsStateBSDESol

/-- Zero solves the homogeneous controlled state BSDE. -/
theorem zero (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (T : ℝ≥0) (c : MeanFieldCoeffs n m) :
    IsStateBSDESol hW T c 0 0 0 0 0 := by
  have h0 : stateBSDEInhomog P c (0 : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) 0 = 0 := by
    ext t ω i; simp [stateBSDEInhomog_apply, expectedProcess_apply]
  rw [isStateBSDESol_iff, h0]; exact IsLinearMeanFieldBSDESol.zero hW hc T c.A c.AHat c.C c.CHat

/-- Addition of solutions to the controlled state BSDE. -/
theorem add {hW : IsFilteredPreBrownianReal ℱ W P}
    (hcont : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {T : ℝ≥0} {c : MeanFieldCoeffs n m}
    (hc : IsBoundedCoeffs T c) {f₁ f₂ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    {ζ₁ ζ₂ : Ω → EuclideanSpace ℝ (Fin n)} {u₁ u₂ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    {Y₁ Z₁ Y₂ Z₂ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hu₁ : MemProgressiveL2 ℱ P T u₁) (hu₂ : MemProgressiveL2 ℱ P T u₂)
    (h₁ : IsStateBSDESol hW T c f₁ ζ₁ u₁ Y₁ Z₁) (h₂ : IsStateBSDESol hW T c f₂ ζ₂ u₂ Y₂ Z₂) :
    IsStateBSDESol hW T c (f₁ + f₂) (ζ₁ + ζ₂) (u₁ + u₂) (Y₁ + Y₂) (Z₁ + Z₂) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hinh₁ := memProgressiveL2_inhomog_of_isLinearMeanFieldBSDESol
    hc.1 hc.2.1 hc.2.2.2.2.1 hc.2.2.2.2.2 h₁
  have hinh₂ := memProgressiveL2_inhomog_of_isLinearMeanFieldBSDESol
    hc.1 hc.2.1 hc.2.2.2.2.1 hc.2.2.2.2.2 h₂
  have hexpU := Measure.quasiMeasurePreserving_fst (μ := timeMeasure T) (ν := P) |>.ae
    (expectedProcess_add_ae_time hu₁ hu₂)
  have hinh_eq :
      Function.uncurry (stateBSDEInhomog P c f₁ u₁ + stateBSDEInhomog P c f₂ u₂) =ᵐ[(timeMeasure
        T).prod P] Function.uncurry (stateBSDEInhomog P c (f₁ + f₂) (u₁ + u₂)) := by
    filter_upwards [hexpU] with p hp; ext j
    simp only [Function.uncurry, Pi.add_apply, PiLp.add_apply, stateBSDEInhomog_apply, hp,
      matVecMul_add, matVecMul_apply]; ring
  let bM (u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) (t : ℝ≥0) (ω : Ω) :=
    matVecMul (c.B (t : ℝ)) (u t ω) + matVecMul (c.BHat (t : ℝ)) (expectedProcess P u t)
  have hbM {u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} (hu : MemProgressiveL2 ℱ P T u) :=
    (hu.matVecMul hc.2.2.1).add (hu.expectedProcess.matVecMul hc.2.2.2.1)
  have hf₁₂ : MemProgressiveL2 ℱ P T (f₁ + f₂) := by
    have heq : f₁ + f₂ = (stateBSDEInhomog P c f₁ u₁ - bM u₁) +
        (stateBSDEInhomog P c f₂ u₂ - bM u₂) := by ext t ω i; simp [stateBSDEInhomog_apply, bM]
    rw [heq]; exact (hinh₁.sub (hbM hu₁)).add (hinh₂.sub (hbM hu₂))
  exact (IsLinearMeanFieldBSDESol.add hcont hc.1 hc.2.1 hc.2.2.2.2.1 hc.2.2.2.2.2 h₁ h₂).congr_data
    hc.1 hc.2.1 hc.2.2.2.2.1 hc.2.2.2.2.2
    (memProgressiveL2_stateBSDEInhomog ⟨hc, hf₁₂⟩ (hu₁.add hu₂)) hinh_eq .rfl

/-- Scalar multiplication of solutions to the controlled state BSDE. -/
theorem smul {hW : IsFilteredPreBrownianReal ℱ W P}
    (hcont : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {T : ℝ≥0} {c : MeanFieldCoeffs n m}
    (hc : IsBoundedCoeffs T c) (r : ℝ) {f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    {ζ : Ω → EuclideanSpace ℝ (Fin n)} {u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    {Y Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} (h : IsStateBSDESol hW T c f ζ u Y Z) :
    IsStateBSDESol hW T c (fun t ω ↦ r • f t ω) (fun ω ↦ r • ζ ω) (fun t ω ↦ r • u t ω)
      (fun t ω ↦ r • Y t ω) (fun t ω ↦ r • Z t ω) := by
  have heq : (fun t ω ↦ r • stateBSDEInhomog P c f u t ω) =
      stateBSDEInhomog P c (fun t ω ↦ r • f t ω) (fun t ω ↦ r • u t ω) := by
    funext t ω; simp only [stateBSDEInhomog_apply, expectedProcess_apply, integral_smul,
      matVecMul_smul, smul_add]
  rw [isStateBSDESol_iff, ← heq]
  exact IsLinearMeanFieldBSDESol.smul hcont hc.1 hc.2.1 hc.2.2.2.2.1 hc.2.2.2.2.2 r h

/-- Subtraction of solutions to the controlled state BSDE. -/
theorem sub {hW : IsFilteredPreBrownianReal ℱ W P}
    (hcont : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {T : ℝ≥0} {c : MeanFieldCoeffs n m}
    (hc : IsBoundedCoeffs T c) {f₁ f₂ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    {ζ₁ ζ₂ : Ω → EuclideanSpace ℝ (Fin n)} {u₁ u₂ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    {Y₁ Z₁ Y₂ Z₂ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hu₁ : MemProgressiveL2 ℱ P T u₁) (hu₂ : MemProgressiveL2 ℱ P T u₂)
    (h₁ : IsStateBSDESol hW T c f₁ ζ₁ u₁ Y₁ Z₁) (h₂ : IsStateBSDESol hW T c f₂ ζ₂ u₂ Y₂ Z₂) :
    IsStateBSDESol hW T c (f₁ - f₂) (ζ₁ - ζ₂) (u₁ - u₂) (Y₁ - Y₂) (Z₁ - Z₂) := by
  simpa only [sub_eq_add_neg] using h₁.add hcont hc hu₁ hu₂.neg
    (by convert h₂.smul hcont hc (-1) using 1 <;> ext <;> simp)

/-- Uniqueness up to indistinguishability on `[0, T]` for `Y` in `IsStateBSDESol`. -/
theorem ae_eq_on_Icc {hW : IsFilteredPreBrownianReal ℱ W P}
    (hcont : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {T : ℝ≥0} {c : MeanFieldCoeffs n m}
    (hc : IsBoundedCoeffs T c) {f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    {ζ : Ω → EuclideanSpace ℝ (Fin n)} {u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    {Y₁ Z₁ Y₂ Z₂ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} (h₁ : IsStateBSDESol hW T c f ζ u Y₁ Z₁)
    (h₂ : IsStateBSDESol hW T c f ζ u Y₂ Z₂) : ∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T, Y₁ t ω = Y₂ t ω :=
  IsLinearMeanFieldBSDESol.ae_eq_on_Icc hcont hc.1 hc.2.1 hc.2.2.2.2.1 hc.2.2.2.2.2 h₁ h₂

/-- Uniqueness up to `(timeMeasure T).prod P`-a.e. equality for `Z` in `IsStateBSDESol`. -/
theorem ae_eq_prod {hW : IsFilteredPreBrownianReal ℱ W P}
    (hcont : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {T : ℝ≥0} {c : MeanFieldCoeffs n m}
    (hc : IsBoundedCoeffs T c) {f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    {ζ : Ω → EuclideanSpace ℝ (Fin n)} {u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    {Y₁ Z₁ Y₂ Z₂ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} (h₁ : IsStateBSDESol hW T c f ζ u Y₁ Z₁)
    (h₂ : IsStateBSDESol hW T c f ζ u Y₂ Z₂) :
    Function.uncurry Z₁ =ᵐ[(timeMeasure T).prod P] Function.uncurry Z₂ :=
  IsLinearMeanFieldBSDESol.ae_eq_prod hcont hc.1 hc.2.1 hc.2.2.2.2.1 hc.2.2.2.2.2 h₁ h₂

/-- Fixed-time `P`-a.e. uniqueness at `t ≤ T` for `Y` in `IsStateBSDESol`. -/
theorem ae_eq_at {hW : IsFilteredPreBrownianReal ℱ W P}
    (hcont : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {T : ℝ≥0} {c : MeanFieldCoeffs n m}
    (hc : IsBoundedCoeffs T c) {f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    {ζ : Ω → EuclideanSpace ℝ (Fin n)} {u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    {Y₁ Z₁ Y₂ Z₂ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} (h₁ : IsStateBSDESol hW T c f ζ u Y₁ Z₁)
    (h₂ : IsStateBSDESol hW T c f ζ u Y₂ Z₂) {t : ℝ≥0} (ht : t ≤ T) : Y₁ t =ᵐ[P] Y₂ t :=
  IsLinearMeanFieldBSDESol.ae_eq_at hcont hc.1 hc.2.1 hc.2.2.2.2.1 hc.2.2.2.2.2 h₁ h₂ ht

end IsStateBSDESol

private lemma stateBSDE_add_smul_sol (hSW : IsStandardWienerFiltration ℱ W P) {T : ℝ≥0}
    {c : MeanFieldCoeffs n m} {f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    {ζ : Ω → EuclideanSpace ℝ (Fin n)} {uStar u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    (hc : IsAssumptionA1 ℱ P T c f) (hζ : MemAtTimeL2 ℱ P T ζ)
    (huStar : MemProgressiveL2 ℱ P T uStar) (hu : MemProgressiveL2 ℱ P T u) (ε : ℝ) :
    IsStateBSDESol hSW.isFilteredPreBrownian T c f ζ (uStar + fun t ω ↦ ε • u t ω)
      (stateBSDEY hSW T c f ζ uStar + fun t ω ↦ ε • stateBSDEY hSW T c 0 0 u t ω)
      (stateBSDEZ hSW T c f ζ uStar + fun t ω ↦ ε • stateBSDEZ hSW T c 0 0 u t ω) := by
  have h1 := isStateBSDESol_stateBSDE hSW hc hζ huStar
  have h2 := (isStateBSDESol_stateBSDE hSW ⟨hc.1, memProgressiveL2_zero ℱ P T⟩
    (memAtTimeL2_zero ℱ P T) hu).smul hSW.ae_continuous hc.1 ε
  rw [show (fun t ω ↦ ε • (0 : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) t ω) = 0 from by funext; simp,
    show (fun ω ↦ ε • (0 : Ω → EuclideanSpace ℝ (Fin n)) ω) = 0 from by funext; simp] at h2
  simpa only [add_zero] using h1.add hSW.ae_continuous hc.1 huStar (hu.smul ε) h2

/-- Affine-shift decomposition `Y^ε = Y^* + ε δY` on `[0, T]` for `stateBSDEY`. -/
theorem stateBSDEY_add_smul_ae_eq_on_Icc (hSW : IsStandardWienerFiltration ℱ W P) {T : ℝ≥0}
    {c : MeanFieldCoeffs n m} {f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    {ζ : Ω → EuclideanSpace ℝ (Fin n)} {uStar u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    (hc : IsAssumptionA1 ℱ P T c f) (hζ : MemAtTimeL2 ℱ P T ζ)
    (huStar : MemProgressiveL2 ℱ P T uStar) (hu : MemProgressiveL2 ℱ P T u) (ε : ℝ) :
    ∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T, stateBSDEY hSW T c f ζ (uStar + fun s ω' ↦ ε • u s ω') t ω =
      stateBSDEY hSW T c f ζ uStar t ω + ε • stateBSDEY hSW T c 0 0 u t ω :=
  (isStateBSDESol_stateBSDE hSW hc hζ (huStar.add (hu.smul ε))).ae_eq_on_Icc hSW.ae_continuous
    hc.1 (stateBSDE_add_smul_sol hSW hc hζ huStar hu ε)

/-- Affine-shift decomposition `Z^ε = Z^* + ε δZ` on `(timeMeasure T).prod P` for
`stateBSDEZ`. -/
theorem stateBSDEZ_add_smul_ae_eq_prod (hSW : IsStandardWienerFiltration ℱ W P) {T : ℝ≥0}
    {c : MeanFieldCoeffs n m} {f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    {ζ : Ω → EuclideanSpace ℝ (Fin n)} {uStar u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    (hc : IsAssumptionA1 ℱ P T c f) (hζ : MemAtTimeL2 ℱ P T ζ)
    (huStar : MemProgressiveL2 ℱ P T uStar) (hu : MemProgressiveL2 ℱ P T u) (ε : ℝ) :
    Function.uncurry (stateBSDEZ hSW T c f ζ (uStar + fun s ω' ↦ ε • u s ω')) =ᵐ[(timeMeasure
        T).prod P] Function.uncurry
        (stateBSDEZ hSW T c f ζ uStar + fun s ω' ↦ ε • stateBSDEZ hSW T c 0 0 u s ω') :=
  (isStateBSDESol_stateBSDE hSW hc hζ (huStar.add (hu.smul ε))).ae_eq_prod hSW.ae_continuous
    hc.1 (stateBSDE_add_smul_sol hSW hc hζ huStar hu ε)

/-- Fixed-time affine-shift decomposition `Y^ε(t) = Y^*(t) + ε δY(t)` at any `t ≤ T`. -/
theorem stateBSDEY_add_smul_ae_eq_at (hSW : IsStandardWienerFiltration ℱ W P) {T : ℝ≥0}
    {c : MeanFieldCoeffs n m} {f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    {ζ : Ω → EuclideanSpace ℝ (Fin n)} {uStar u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    (hc : IsAssumptionA1 ℱ P T c f) (hζ : MemAtTimeL2 ℱ P T ζ)
    (huStar : MemProgressiveL2 ℱ P T uStar) (hu : MemProgressiveL2 ℱ P T u) (ε : ℝ)
    {t : ℝ≥0} (ht : t ≤ T) : stateBSDEY hSW T c f ζ (uStar + fun s ω' ↦ ε • u s ω') t =ᵐ[P]
      fun ω ↦ stateBSDEY hSW T c f ζ uStar t ω + ε • stateBSDEY hSW T c 0 0 u t ω :=
  (stateBSDEY_add_smul_ae_eq_on_Icc hSW hc hζ huStar hu ε).mono fun _ hω ↦ hω t ⟨zero_le, ht⟩

end MeanFieldBSDE

end Papers.arxiv_2412_20650

end
