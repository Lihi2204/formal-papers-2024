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

public import Papers.arxiv_2412_20650.BackwardRiccati
public import Papers.arxiv_2412_20650.UniformConvexity

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticIntegration.Elementary
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.Probability.BrownianMotion.Martingale
import TauCeti.Probability.Process.TimeAverage

/-!
# Sufficiency of Backward Riccati Equations for Assumption A3 (`Theorem 4.1`)

This module formalizes Theorem 4.1 and the Erratum 2 counterexample from Section 4
(`lines 1188–1399`) of Wencan Wang and Huanjun Zhang, *Indefinite linear quadratic control of
mean-field backward stochastic differential equation* (`arXiv:2412.20650v1`), under standard Lean
axioms:

- **Erratum 2 counterexample to Lemma 4.2 mean inequality when `\widetilde{C} \neq 0`
  (`line 1217`)**: `erratum2_lemma4_2_mean_counterexample`.
- **Theorem 4.1 (`\label{th: sufficient}`, `lines 1188–1194, 1266–1399`)**:
  `theorem_backwardRiccati_sufficiency`, deriving `IsAssumptionA3` from regular positive
  semidefinite backward Riccati solutions `(Υ, ΥTilde)` with positive semidefinite resolvent
  products and `R_{22}, \widetilde{R}_{22} \gg 0`.

## Main declarations

- `Papers.arxiv_2412_20650.erratum2_lemma4_2_mean_counterexample`,
- `Papers.arxiv_2412_20650.theorem_backwardRiccati_sufficiency`.

## Source correspondence & errata

- `main.tex` (`arXiv:2412.20650v1`):
  - Section 4 (`\label{th: sufficient}`, `\eqref{eq: uniform
    convex}`, `lines 1188–1399`).
- In `main.tex` (`lines 1217, 1243–1263`), Lemma 4.2 claims that
  $\int_0^T |\mathbb{E}[u] - \widetilde{\Theta}\mathbb{E}[y]|^2 dt \ge \gamma \int_0^T
  |\mathbb{E}[u]|^2 dt$ holds for all bounded `c`, `u \in \mathcal{U}[0, T]`, and
  `\widetilde{\Theta} \in \mathcal{L}^\infty`, asserting that `d\widehat{y}` eliminates
  `\widetilde{\Theta}\mathbb{E}[y]` via `u + \widetilde{\Theta}\mathbb{E}[\widehat{y}]`.
  When `\widetilde{C} = C + \widehat{C} \neq 0`, `erratum2_lemma4_2_mean_counterexample` constructs
  a concrete control on `[0, 2]` with `\int |\mathbb{E}[u] - \widetilde{\Theta}\mathbb{E}[y]|^2
  = 0` and `\int |\mathbb{E}[u]|^2 > 0`. Theorem 4.1 (`lines 1387–1398`) remains valid without
  modification because the completed-square equivalent cost `J_{0, h}(0; u)` retains the strictly
  positive `\widetilde{N}_{1, h}` quadratic term in `\mathbb{E}[z] + \widetilde{N}_{1, h}^{-1}
  \widetilde{S}_{1, h}^\top \mathbb{E}[y]`, which yields `lemma_uniform_convex_mean_with_z`.
-/

public section

noncomputable section

namespace Papers.arxiv_2412_20650

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability TauCeti.Finance
open scoped NNReal ENNReal Matrix Matrix.Norms.Frobenius InnerProductSpace Topology

section Sufficiency

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m : ℕ}
  {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-! ### 1. Erratum 2 Counterexample when `\widetilde{C} \neq 0` (`line 1217`) -/

/-- **Erratum 2 counterexample to Lemma 4.2 part 2 (`line 1217` of `main.tex`)**:
for general bounded coefficients with `\widetilde{C} \neq 0`, the second inequality in Lemma 4.2
(`\int_0^T |\mathbb{E}[u] - \widetilde{\Theta}\mathbb{E}[y]|^2 dt \ge \gamma \int_0^T
|\mathbb{E}[u]|^2 dt`) fails: choosing `T = 2`, `c = (0, 0, 1, 0, 1, 0)` (so `dy = (u + z) dt
+ z dW`, `y(2) = 0`), and `\widetilde{\Theta} = 1`, there exists an explicit admissible control `u`
with `\int_0^2 |\mathbb{E}[u] - \widetilde{\Theta}\mathbb{E}[y]|^2 dt = 0` and
`\int_0^2 |\mathbb{E}[u]|^2 dt > 0`. -/
theorem erratum2_lemma4_2_mean_counterexample :
    ∃ (T : ℝ≥0) (c : MeanFieldCoeffs 1 1) (ΘTilde : ℝ → Matrix (Fin 1) (Fin 1) ℝ),
      IsBoundedCoeffs T c ∧ MemDetLinfty T ΘTilde ∧
      ∃ u : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → EuclideanSpace ℝ (Fin 1),
        ∃ y z : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → EuclideanSpace ℝ (Fin 1),
          MemProgressiveL2
            (Filtration.natural gluedWienerProcess
              (fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable))
            stdWienerInfinitePi T u ∧
          IsStateBSDESol isStandardWienerFiltration_gluedWiener_natural.isFilteredPreBrownian
            T c 0 0 u y z ∧
          ∫ t, ‖expectedProcess stdWienerInfinitePi u t -
            matVecMul (ΘTilde (t : ℝ)) (expectedProcess stdWienerInfinitePi y t)‖ ^ 2
            ∂(timeMeasure T) = 0 ∧
          0 < ∫ t, ‖expectedProcess stdWienerInfinitePi u t‖ ^ 2 ∂(timeMeasure T) := by
  let hSW := isStandardWienerFiltration_gluedWiener_natural
  let hW := hSW.isFilteredPreBrownian
  let W := gluedWienerProcess
  let P := stdWienerInfinitePi
  let ℱ := Filtration.natural gluedWienerProcess
    (fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable)
  have := hSW.isProbabilityMeasure
  let T : ℝ≥0 := 2
  let c : MeanFieldCoeffs 1 1 := ⟨0, 0, fun _ ↦ 1, 0, fun _ ↦ 1, 0⟩
  let ΘTilde : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  have hc : IsBoundedCoeffs T c :=
    ⟨memDetLinfty_zero T, memDetLinfty_zero T, memDetLinfty_const T 1, memDetLinfty_zero T,
      memDetLinfty_const T 1, memDetLinfty_zero T⟩
  have hΘ : MemDetLinfty T ΘTilde := memDetLinfty_const T 1
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let τ : ℕ → ℝ≥0 := fun j ↦ (j : ℝ≥0)
  have hτ : MonotoneOn τ (Set.Iic 1) := fun _ _ _ _ hab ↦ Nat.cast_le.mpr hab
  let a : ℕ → (ℕ → C(unitInterval, ℝ)) → ℝ := fun _ _ ↦ 1
  have ha : ∀ j < 1, StronglyMeasurable[ℱ (τ j)] (a j) := fun _ _ ↦ stronglyMeasurable_const
  have ha₂ : ∀ j < 1, MemLp (a j) 2 P := fun _ _ ↦ memLp_const 1
  let z₀ : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → ℝ := simpleHolding τ 1 a
  let z : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → EuclideanSpace ℝ (Fin 1) := fun t ω ↦ z₀ t ω • e₀
  have hz₀_sp : IsStronglyPredictable ℱ z₀ := isStronglyPredictable_simpleHolding ha
  have hz₀_bi : BrownianIntegrable ℱ P z₀ := brownianIntegrable_simpleHolding ha ha₂
  have hz_prog : MemProgressiveL2 ℱ P T z := by
    have hsm : IsProgMeasurableOn ℱ T z := fun t ht ↦
      ((isProgMeasurableOn_of_isStronglyPredictable hz₀_sp t ht).smul_const e₀)
    have hz₀_lp : MemLp (Function.uncurry z₀) 2 ((timeMeasure T).prod P) :=
      hz₀_bi.memLp_timeMeasure T
    refine ⟨hsm, hz₀_lp.of_le hsm.aestronglyMeasurable_prod (.of_forall fun p ↦ ?_)⟩
    change ‖z₀ p.1 p.2 • e₀‖ ≤ ‖Function.uncurry z₀ p‖
    rw [norm_smul, show ‖e₀‖ = 1 by simp [e₀], mul_one]; rfl
  let b₀ : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → ℝ :=
    fun t ω ↦ if t ≤ 1 then Real.exp ((t : ℝ) - 1) else -W 1 ω
  let b : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → EuclideanSpace ℝ (Fin 1) := fun t ω ↦ b₀ t ω • e₀
  have hb_prog : MemProgressiveL2 ℱ P T b := by
    have hprog0 : IsProgMeasurableOn ℱ T b₀ := fun t _ ↦ by
      let f₁ : Iic t × (ℕ → C(unitInterval, ℝ)) → ℝ :=
        fun p ↦ Real.exp ((p.1.1 : ℝ) - 1)
      have hf₁_real : Continuous (fun s : Iic t ↦ Real.exp ((s.1 : ℝ) - 1)) :=
        Real.continuous_exp.comp ((NNReal.continuous_coe.comp continuous_subtype_val).sub
          continuous_const)
      have hf₁ : StronglyMeasurable[Subtype.instMeasurableSpace.prod (ℱ t)] f₁ :=
        hf₁_real.measurable.stronglyMeasurable.comp_measurable measurable_fst
      by_cases ht1 : t ≤ 1
      · rw [show (fun p : Iic t × (ℕ → C(unitInterval, ℝ)) ↦ b₀ p.1.1 p.2) = f₁ from
          funext fun p ↦ by
            dsimp only [f₁, b₀]
            exact ite_eq_left_iff.mpr fun h ↦ absurd (p.1.2.trans ht1) h]
        exact hf₁
      · have h1t : (1 : ℝ≥0) ≤ t := (lt_of_not_ge ht1).le
        have hs : MeasurableSet[Subtype.instMeasurableSpace.prod (ℱ t)]
            {p : Iic t × (ℕ → C(unitInterval, ℝ)) | p.1.1 ≤ 1} :=
          (measurable_subtype_coe.comp measurable_fst) measurableSet_Iic
        have hf₂ : StronglyMeasurable[Subtype.instMeasurableSpace.prod (ℱ t)]
            (fun p : Iic t × (ℕ → C(unitInterval, ℝ)) ↦ -W 1 p.2) :=
          ((hW.adapted 1).stronglyMeasurable.mono (ℱ.mono h1t)).neg.comp_measurable measurable_snd
        exact StronglyMeasurable.ite hs hf₁ hf₂
    have hb₀_mem : MemLp (Function.uncurry b₀) 2 ((timeMeasure T).prod P) := by
      have hdom : MemLp (fun p : ℝ≥0 × (ℕ → C(unitInterval, ℝ)) ↦ 1 + ‖W 1 p.2‖) 2
          ((timeMeasure T).prod P) :=
        (memLp_const (1 : ℝ)).add
          ((hW.toIsPreBrownianReal.memLp_eval 1 ENNReal.ofNat_ne_top).norm.comp_snd
            (timeMeasure T))
      refine hdom.of_le hprog0.aestronglyMeasurable_prod (.of_forall fun p ↦ ?_)
      rw [Real.norm_of_nonneg (show (0 : ℝ) ≤ 1 + ‖W 1 p.2‖ by positivity)]
      change ‖b₀ p.1 p.2‖ ≤ 1 + ‖W 1 p.2‖
      dsimp only [b₀]
      split_ifs with hp1
      · have hexp : Real.exp ((p.1 : ℝ) - 1) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by linarith [show (p.1 : ℝ) ≤ 1 from hp1])
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        linarith [norm_nonneg (W 1 p.2)]
      · rw [norm_neg]; linarith
    have hb_pm : IsProgMeasurableOn ℱ T b := fun t ht ↦ (hprog0 t ht).smul_const e₀
    refine ⟨hb_pm, hb₀_mem.of_le hb_pm.aestronglyMeasurable_prod (.of_forall fun p ↦ ?_)⟩
    change ‖b₀ p.1 p.2 • e₀‖ ≤ ‖Function.uncurry b₀ p‖
    rw [norm_smul, show ‖e₀‖ = 1 by simp [e₀], mul_one]; rfl
  let u : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → EuclideanSpace ℝ (Fin 1) := b - z
  have hu_prog : MemProgressiveL2 ℱ P T u := hb_prog.sub hz_prog
  let y₀ : (ℕ → C(unitInterval, ℝ)) → EuclideanSpace ℝ (Fin 1) :=
    fun _ ↦ (Real.exp (-1) - 1) • e₀
  let y := vecItoProcessOn hW T y₀ b z
  have hy_ito : IsVecItoProcessOn hW T y₀ b z y :=
    isVecItoProcessOn_vecItoProcessOn hW hSW.ae_continuous (memAtTimeL2_const ℱ P 0 _)
      hb_prog hz_prog
  have hy_coord : ∀ t ≤ T, (fun ω ↦ (y t ω).ofLp 0) =ᵐ[P] fun ω ↦
      if t ≤ 1 then Real.exp ((t : ℝ) - 1) - 1 + W t ω else (2 - (t : ℝ)) * W 1 ω := by
    intro t ht
    obtain ⟨bi, σi, hbi, hσi, hi⟩ := hy_ito.2.2.2.2.2 0
    have hbi_t : Function.uncurry bi =ᵐ[(timeMeasure t).prod P] Function.uncurry b₀ := by
      refine hbi.filter_mono (ae_mono (prod_timeMeasure_mono P ht)) |>.mono fun p hp ↦ ?_
      dsimp only [Function.uncurry] at hp ⊢
      simpa [b, e₀] using hp
    have hσi_t : Function.uncurry σi =ᵐ[(timeMeasure t).prod P] Function.uncurry z₀ := by
      refine hσi.filter_mono (ae_mono (prod_timeMeasure_mono P ht)) |>.mono fun p hp ↦ ?_
      dsimp only [Function.uncurry] at hp ⊢
      simpa [z, e₀] using hp
    have hbi_int : Integrable (fun p : ℝ≥0 × (ℕ → C(unitInterval, ℝ)) ↦ |bi p.1 p.2 - b₀ p.1 p.2|)
        ((timeMeasure t).prod P) :=
      (integrable_zero _ _ _).congr (hbi_t.mono fun p hp ↦ by
        dsimp only [Function.uncurry] at hp
        change (0 : ℝ) = |bi p.1 p.2 - b₀ p.1 p.2|
        rw [hp, sub_self, abs_zero])
    have hb_int0 : ∫ ω, (∫ s, |bi s ω - b₀ s ω| ∂(timeMeasure t)) ∂P = 0 := by
      have hae : (fun p : ℝ≥0 × (ℕ → C(unitInterval, ℝ)) ↦ |bi p.1 p.2 - b₀ p.1 p.2|) =ᵐ[
          (timeMeasure t).prod P] fun _ ↦ 0 :=
        hbi_t.mono fun p hp ↦ by
          dsimp only [Function.uncurry] at hp
          change |bi p.1 p.2 - b₀ p.1 p.2| = 0
          rw [hp, sub_self, abs_zero]
      rw [← integral_prod_symm _ hbi_int, integral_congr_ae hae, integral_zero]
    have hbi_ae_eq : ∀ᵐ ω ∂P, ∫ s, bi s ω ∂(timeMeasure t) = ∫ s, b₀ s ω ∂(timeMeasure t) := by
      have hbi_lp : MemLp (Function.uncurry bi) 2 ((timeMeasure t).prod P) :=
        hi.brownianIntegrable_drift.memLp_timeMeasure t
      have hbi_prod : ∀ᵐ ω ∂P, Integrable (fun s ↦ bi s ω) (timeMeasure t) :=
        (memLp_one_iff_integrable.mp (hbi_lp.mono_exponent one_le_two)).prod_left_ae
      have hb₀_prod : ∀ᵐ ω ∂P, Integrable (fun s ↦ b₀ s ω) (timeMeasure t) :=
        (memLp_one_iff_integrable.mp
          ((hb_prog.2.mono_measure (prod_timeMeasure_mono P ht)).mono_exponent
          one_le_two)).prod_left_ae |>.mono fun ω hω ↦ by
            simpa [b, e₀] using (EuclideanSpace.proj (0 : Fin 1) :
              EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).integrable_comp hω
      have hdiff0 : ∀ᵐ ω ∂P, ∫ s, |bi s ω - b₀ s ω| ∂(timeMeasure t) = 0 :=
        (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)
          hbi_int.integral_prod_right).mp hb_int0
      filter_upwards [hdiff0, hbi_prod, hb₀_prod] with ω h0 h1 h2
      have hnorm : ∫ s, (bi s ω - b₀ s ω) ∂(timeMeasure t) = 0 := norm_eq_zero.mp
        (le_antisymm ((norm_integral_le_integral_norm _).trans_eq
          (by simpa [Real.norm_eq_abs] using h0)) (norm_nonneg _))
      exact sub_eq_zero.mp ((integral_sub h1 h2).symm.trans hnorm)
    have hσ_sub0 : hW.itoIntegral (σi - z₀) t =ᵐ[P] 0 := by
      have hsub_bi : BrownianIntegrable ℱ P (σi - z₀) :=
        ⟨hi.brownianIntegrable_diffusion.isStronglyPredictable.sub hz₀_bi.isStronglyPredictable,
          fun S ↦ (hi.brownianIntegrable_diffusion.memLp S).sub (hz₀_bi.memLp S)⟩
      refine (eLpNorm_eq_zero_iff two_ne_zero).mp ?_
      rw [hW.eLpNorm_itoIntegral_eq hSW.ae_continuous hsub_bi t,
        eLpNorm_congr_ae (hσi_t.mono fun p hp ↦ by
          change σi p.1 p.2 - z₀ p.1 p.2 = 0; exact sub_eq_zero.mpr hp),
        show (fun _ : ℝ≥0 × (ℕ → C(unitInterval, ℝ)) ↦ (0 : ℝ)) = 0 from rfl, eLpNorm_zero]
    have hI_eq : hW.itoIntegral σi t =ᵐ[P] simpleGains τ 1 a W t := by
      filter_upwards [(hW.itoIntegral_sub_indist hSW.ae_continuous hi.brownianIntegrable_diffusion
        hz₀_bi).ae_eq_eval t, hσ_sub0,
        (hW.itoIntegral_simpleHolding_indist hSW.ae_continuous hτ ha ha₂).ae_eq_eval t]
        with ω hsub h0 hsg
      exact (sub_eq_zero.mp (hsub.symm.trans h0)).trans hsg
    have hsg_val (ω : ℕ → C(unitInterval, ℝ)) :
        simpleGains τ 1 a W t ω = if t ≤ 1 then W t ω else W 1 ω := by
      rw [simpleGains_def, Finset.range_one, Finset.sum_singleton]
      simp only [a, τ, Nat.cast_zero, one_mul, zero_add, Nat.cast_one]
      change W (min 1 t) ω - W (min 0 t) ω = _
      rw [min_eq_left zero_le]
      dsimp only [W]
      rw [gluedWienerProcess_zero, sub_zero]
      split_ifs with ht1
      · rw [min_eq_right ht1]
      · rw [min_eq_left (not_le.mp ht1).le]
    have hdrift_val (ω : ℕ → C(unitInterval, ℝ)) :
        ∫ s, b₀ s ω ∂(timeMeasure t) =
          if t ≤ 1 then Real.exp ((t : ℝ) - 1) - Real.exp (-1)
          else (1 - Real.exp (-1)) - ((t : ℝ) - 1) * W 1 ω := by
      rw [integral_timeMeasure_eq_setIntegral]
      have hexp_d : ∀ r ∈ uIcc (0 : ℝ) (min (t : ℝ) 1),
          HasDerivAt (fun r ↦ Real.exp (r - 1)) (Real.exp (r - 1)) r :=
        fun r _ ↦ (Real.hasDerivAt_exp _).comp r ((hasDerivAt_id r).sub_const 1) |>.congr_deriv
          (by simp)
      by_cases ht1 : t ≤ 1
      · simp only [ht1, ↓reduceIte]
        have heq_Ioc : Set.EqOn (fun s : ℝ ↦ b₀ s.toNNReal ω) (fun s : ℝ ↦ Real.exp (s - 1))
            (Ioc (0 : ℝ) t) := fun s hs ↦ by
          have hs1 : s.toNNReal ≤ 1 := Real.toNNReal_le_one.mpr (hs.2.trans (by exact_mod_cast ht1))
          dsimp only [b₀]; simp only [hs1, ↓reduceIte, Real.coe_toNNReal s hs.1.le]
        rw [setIntegral_congr_fun measurableSet_Ioc heq_Ioc,
          ← intervalIntegral.integral_of_le t.coe_nonneg,
          intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r hr ↦
            hexp_d r (by rwa [min_eq_left (by exact_mod_cast ht1)]))]
        · simp [sub_eq_add_neg]
        · exact ((Real.continuous_exp.comp
            (continuous_id.sub continuous_const)).continuousOn).intervalIntegrable
      · simp only [ht1, ↓reduceIte]
        have h1t : (1 : ℝ) ≤ t := by exact_mod_cast (not_le.mp ht1).le
        have hI1 : IntegrableOn (fun s : ℝ ↦ b₀ s.toNNReal ω) (Ioc (0 : ℝ) 1) := by
          have hexp_int : IntegrableOn (fun s : ℝ ↦ Real.exp (s - 1)) (Ioc (0 : ℝ) 1) :=
            (Real.continuous_exp.comp
              (continuous_id.sub continuous_const)).continuousOn.integrableOn_Icc.mono_set
              Ioc_subset_Icc_self
          refine hexp_int.congr_fun (fun s hs ↦ ?_) measurableSet_Ioc
          have hs1 : s.toNNReal ≤ 1 := Real.toNNReal_le_one.mpr hs.2
          dsimp only [b₀]; simp only [hs1, ↓reduceIte, Real.coe_toNNReal s hs.1.le]
        have hI2 : IntegrableOn (fun s : ℝ ↦ b₀ s.toNNReal ω) (Ioc (1 : ℝ) t) := by
          have hc_int : IntegrableOn (fun _ : ℝ ↦ -W 1 ω) (Ioc (1 : ℝ) t) :=
            integrableOn_const (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
          refine hc_int.congr_fun (fun s hs ↦ ?_) measurableSet_Ioc
          have hs_not : ¬ s.toNNReal ≤ 1 := fun hle ↦ by
            linarith [hs.1, Real.toNNReal_le_one.mp hle]
          dsimp only [b₀]; simp only [hs_not, ↓reduceIte]
        rw [← Ioc_union_Ioc_eq_Ioc zero_le_one h1t, setIntegral_union
          (disjoint_left.mpr fun _ (h1 : _ ∈ Ioc 0 1) (h2 : _ ∈ Ioc 1 (t : ℝ)) ↦
            not_lt_of_ge h1.2 h2.1) measurableSet_Ioc hI1 hI2]
        have h1_eq : ∫ s in Ioc (0 : ℝ) 1, b₀ s.toNNReal ω = 1 - Real.exp (-1) := by
          have heq : Set.EqOn (fun s : ℝ ↦ b₀ s.toNNReal ω) (fun s : ℝ ↦ Real.exp (s - 1))
              (Ioc (0 : ℝ) 1) := fun s hs ↦ by
            have hs1 : s.toNNReal ≤ 1 := Real.toNNReal_le_one.mpr hs.2
            dsimp only [b₀]; simp only [hs1, ↓reduceIte, Real.coe_toNNReal s hs.1.le]
          rw [setIntegral_congr_fun measurableSet_Ioc heq,
            ← intervalIntegral.integral_of_le zero_le_one,
            intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r hr ↦
              hexp_d r (by rwa [min_eq_right h1t]))
              ((Real.continuous_exp.comp
                (continuous_id.sub continuous_const)).continuousOn.intervalIntegrable)]
          simp
        have h2_eq : ∫ s in Ioc (1 : ℝ) t, b₀ s.toNNReal ω = -(((t : ℝ) - 1) * W 1 ω) := by
          have heq : Set.EqOn (fun s : ℝ ↦ b₀ s.toNNReal ω) (fun _ ↦ -W 1 ω)
              (Ioc (1 : ℝ) t) := fun s hs ↦ by
            have hs_not : ¬ s.toNNReal ≤ 1 := fun hle ↦ by
              linarith [hs.1, Real.toNNReal_le_one.mp hle]
            dsimp only [b₀]; simp only [hs_not, ↓reduceIte]
          rw [setIntegral_congr_fun measurableSet_Ioc heq, setIntegral_const, smul_eq_mul,
            Real.volume_real_Ioc_of_le h1t]
          ring
        rw [h1_eq, h2_eq]; ring
    filter_upwards [hi.ae_eq_decomp t, hbi_ae_eq, hI_eq] with ω hdec hb_eq hI
    rw [min_eq_left ht] at hdec
    have hy0_val : (y₀ ω).ofLp 0 = Real.exp (-1) - 1 := by simp [y₀, e₀]
    rw [hdec, hy0_val, hb_eq, hI, hsg_val, hdrift_val]
    split_ifs <;> ring
  have hyT0 : y T =ᵐ[P] 0 := by
    filter_upwards [hy_coord T le_rfl] with ω hω
    have hnot : ¬ T ≤ 1 := by simp only [T]; exact not_le.mpr (by norm_num)
    simp only [hnot, ↓reduceIte, show (T : ℝ) = 2 from rfl, sub_self, zero_mul] at hω
    ext i; fin_cases i; exact hω
  have hstate : IsStateBSDESol hW T c 0 0 u y z := by
    refine ⟨hy_ito.memContinuousL2 hSW.ae_continuous, hz_prog, hyT0, y₀, ?_⟩
    have hdrift_eq : Function.uncurry b =ᵐ[(timeMeasure T).prod P]
        Function.uncurry (meanFieldBSDEDrift P c.A c.AHat c.C c.CHat (stateBSDEInhomog P c 0 u)
          y z) := .of_forall fun p ↦ by
      simp only [Function.uncurry, meanFieldBSDEDrift_apply, stateBSDEInhomog_apply, c,
        zero_matVecMul, one_matVecMul, zero_add, add_zero, Pi.zero_apply, u, Pi.sub_apply]
      abel
    have hdrift_p := memProgressiveL2_meanFieldBSDEDrift hc.1 hc.2.1 hc.2.2.2.2.1 hc.2.2.2.2.2
      (memProgressiveL2_stateBSDEInhomog ⟨hc, memProgressiveL2_zero ℱ P T⟩ hu_prog)
      (hy_ito.memContinuousL2 hSW.ae_continuous).memProgressiveL2 hz_prog
    exact hy_ito.congr hy_ito.memAtTimeL2_init .rfl hdrift_p hdrift_eq hz_prog .rfl
      hy_ito.isProgMeasurableOn hy_ito.ae_continuousOn fun _ _ ↦ .rfl
  have hEu_val : ∀ t, (expectedProcess P u t).ofLp 0 =
      if t ≤ 1 then Real.exp ((t : ℝ) - 1) - (if 0 < t ∧ t ≤ 1 then 1 else 0) else 0 := by
    intro t
    have hz_val : ∀ ω, z₀ t ω = if 0 < t ∧ t ≤ 1 then 1 else 0 := fun ω ↦ by
      dsimp only [z₀]
      rw [simpleHolding_def, Finset.range_one, Finset.sum_singleton]
      simp only [τ, Nat.cast_zero, zero_add, Nat.cast_one, Set.indicator_apply, Set.mem_Ioc, a]
    have hEW : ∫ ω, W 1 ω ∂P = 0 := hW.toIsPreBrownianReal.integral_eval 1
    have i_u : Integrable (u t) P := by
      have i1 : Integrable (fun ω ↦ b₀ t ω) P := by
        dsimp only [b₀]; split_ifs
        · exact integrable_const _
        · exact (hW.toIsPreBrownianReal.memLp_eval 1 ENNReal.ofNat_ne_top).integrable
            one_le_two |>.neg
      have i_b : Integrable (b t) P := i1.smul_const e₀
      have i_z : Integrable (z t) P := by
        rw [show z t = fun _ ↦ (if 0 < t ∧ t ≤ 1 then (1 : ℝ) else 0) • e₀ from
          funext fun ω ↦ by simp [z, hz_val ω]]
        exact integrable_const _
      exact i_b.sub i_z
    have hproj' := (EuclideanSpace.proj (0 : Fin 1)).integral_comp_comm i_u
    change ∫ ω, (u t ω).ofLp 0 ∂P = (∫ ω, u t ω ∂P).ofLp 0 at hproj'
    rw [expectedProcess_apply, ← hproj']
    have heq : (fun ω ↦ (u t ω).ofLp 0) = fun ω ↦ b₀ t ω - (if 0 < t ∧ t ≤ 1 then 1 else 0) := by
      funext ω; simp [u, b, z, e₀, hz_val ω]; split_ifs <;> simp
    rw [heq]
    dsimp only [b₀]
    by_cases ht1 : t ≤ 1
    · simp only [ht1, ↓reduceIte, integral_const, probReal_univ, smul_eq_mul, one_mul]
    · simp only [ht1, and_false, ↓reduceIte, sub_zero, integral_neg, hEW, neg_zero]
  have hEy_val : ∀ t ≤ T, (expectedProcess P y t).ofLp 0 =
      if t ≤ 1 then Real.exp ((t : ℝ) - 1) - 1 else 0 := by
    intro t ht
    have hy_mem : MemLp (y t) 2 P := ((hy_ito.memContinuousL2 hSW.ae_continuous).memAtTimeL2 ht).2
    have hproj :=
      (EuclideanSpace.proj (0 : Fin 1)).integral_comp_comm (hy_mem.integrable one_le_two)
    change ∫ ω, (y t ω).ofLp 0 ∂P = (∫ ω, y t ω ∂P).ofLp 0 at hproj
    rw [expectedProcess_apply, ← hproj, integral_congr_ae (hy_coord t ht)]
    split_ifs with ht1
    · have iW : Integrable (W t) P :=
        (hW.toIsPreBrownianReal.memLp_eval t ENNReal.ofNat_ne_top).integrable one_le_two
      rw [integral_add (integrable_const _) iW, integral_const, probReal_univ, smul_eq_mul,
        one_mul, hW.toIsPreBrownianReal.integral_eval t, add_zero]
    · have iW : Integrable (W 1) P :=
        (hW.toIsPreBrownianReal.memLp_eval 1 ENNReal.ofNat_ne_top).integrable one_le_two
      rw [integral_const_mul, hW.toIsPreBrownianReal.integral_eval 1, mul_zero]
  have hmean_zero : ∫ t, ‖expectedProcess P u t -
      matVecMul (ΘTilde (t : ℝ)) (expectedProcess P y t)‖ ^ 2 ∂(timeMeasure T) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_timeMeasure_mem_Ioc T] with t ht
    have hEq0 : (expectedProcess P u t -
        matVecMul (ΘTilde (t : ℝ)) (expectedProcess P y t)).ofLp 0 = 0 := by
      by_cases ht1 : t ≤ 1
      · have h01 : 0 < t ∧ t ≤ 1 := ⟨ht.1, ht1⟩
        simp only [PiLp.sub_apply, ΘTilde, one_matVecMul, hEu_val t, hEy_val t ht.2, ht1, h01,
          and_self, ↓reduceIte, sub_self]
      · simp only [PiLp.sub_apply, ΘTilde, one_matVecMul, hEu_val t, hEy_val t ht.2, ht1,
          ↓reduceIte, sub_zero]
    have hv0 : expectedProcess P u t - matVecMul (ΘTilde (t : ℝ)) (expectedProcess P y t) = 0 := by
      ext i; fin_cases i; exact hEq0
    simp only [Pi.zero_apply, hv0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow]
  have hmean_pos : 0 < ∫ t, ‖expectedProcess P u t‖ ^ 2 ∂(timeMeasure T) := by
    let c₀ : ℝ := (1 - Real.exp (-(1 / 2 : ℝ))) ^ 2
    have hc₀_pos : 0 < c₀ := by
      have hexp : Real.exp (-(1 / 2 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      exact sq_pos_of_pos (sub_pos.mpr hexp)
    have h_int : Integrable (fun t ↦ ‖expectedProcess P u t‖ ^ 2) (timeMeasure T) := by
      simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using
        (integrable_norm_sq_prod hu_prog.expectedProcess).integral_prod_left
    let s : Set ℝ≥0 := Ioc (0 : ℝ≥0) (1 / 2 : ℝ≥0)
    have hs_meas : MeasurableSet s := measurableSet_Ioc
    have hhalf_le_two : (1 / 2 : ℝ≥0) ≤ 2 := by rw [← NNReal.coe_le_coe]; norm_num
    have hm_s : (timeMeasure T) s = ENNReal.ofReal (1 / 2 : ℝ) := by
      rw [show s = Ioc (0 : ℝ≥0) (1 / 2 : ℝ≥0) from rfl, timeMeasure_Ioc,
        min_eq_left hhalf_le_two]
      simp
    have hset_ge : (1 / 2 : ℝ) * c₀ ≤ ∫ t in s, ‖expectedProcess P u t‖ ^ 2 ∂(timeMeasure T) := by
      have h_lb : ∀ t ∈ s, c₀ ≤ ‖expectedProcess P u t‖ ^ 2 := fun t ht ↦ by
        have ht0 : 0 < t := ht.1
        have ht12 : (t : ℝ) ≤ 1 / 2 := ht.2
        have ht1 : t ≤ 1 := le_trans ht.2 (by norm_num)
        have hval : (expectedProcess P u t).ofLp 0 = Real.exp ((t : ℝ) - 1) - 1 := by
          rw [hEu_val t]
          simp only [ht1, ht0, and_self, ↓reduceIte]
        have hneg : Real.exp ((t : ℝ) - 1) ≤ Real.exp (-(1 / 2 : ℝ)) :=
          Real.exp_le_exp.mpr (by linarith)
        have hpos_sub : 1 - Real.exp (-(1 / 2 : ℝ)) ≤ -(Real.exp ((t : ℝ) - 1) - 1) := by linarith
        have hnorm_ge : 1 - Real.exp (-(1 / 2 : ℝ)) ≤ ‖expectedProcess P u t‖ := by
          have hc1 : |(expectedProcess P u t).ofLp 0| ≤ ‖expectedProcess P u t‖ := by
            simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (expectedProcess P u t) 0
          rw [hval] at hc1
          exact (hpos_sub.trans (neg_le_abs _)).trans hc1
        exact pow_le_pow_left₀ (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num))) hnorm_ge 2
      have hconst := setIntegral_const c₀ (μ := timeMeasure T) (s := s)
      rw [Measure.real_def, hm_s, ENNReal.toReal_ofReal (by norm_num), smul_eq_mul] at hconst
      rw [← hconst]
      exact setIntegral_mono_on
        (integrableOn_const (hs := by rw [hm_s]; exact ENNReal.ofReal_ne_top))
        h_int.integrableOn hs_meas h_lb
    have hfull_ge : ∫ t in s, ‖expectedProcess P u t‖ ^ 2 ∂(timeMeasure T) ≤
        ∫ t, ‖expectedProcess P u t‖ ^ 2 ∂(timeMeasure T) :=
      setIntegral_le_integral h_int (.of_forall fun _ ↦ sq_nonneg _)
    linarith
  exact ⟨T, c, ΘTilde, hc, hΘ, u, y, z, hu_prog, hstate, hmean_zero, hmean_pos⟩

/-! ### 2. Sufficiency of Backward Riccati Equations (`Theorem 4.1`) -/

private lemma quad_complete_square {k l : ℕ}
    {S : Matrix (Fin k) (Fin l) ℝ} {R : Matrix (Fin l) (Fin l) ℝ}
    (hR_symm : R.IsSymm) (hR_unit : IsUnit R)
    (y : EuclideanSpace ℝ (Fin k)) (v : EuclideanSpace ℝ (Fin l)) :
    ⟪matVecMul R (v + matVecMul (R⁻¹ * Sᵀ) y), v + matVecMul (R⁻¹ * Sᵀ) y⟫_ℝ =
      ⟪matVecMul (S * R⁻¹ * Sᵀ) y, y⟫_ℝ + 2 * ⟪matVecMul S v, y⟫_ℝ + ⟪matVecMul R v, v⟫_ℝ := by
  have hd : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR_unit
  have hRRi : R * (R⁻¹ * Sᵀ) = Sᵀ := by
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv R hd, Matrix.one_mul]
  have h1 : ⟪matVecMul R v, matVecMul (R⁻¹ * Sᵀ) y⟫_ℝ = ⟪matVecMul S v, y⟫_ℝ := by
    rw [inner_matVecMul_symm hR_symm, matVecMul_matVecMul, hRRi, ← inner_matVecMul_left]
  have h2 : ⟪matVecMul R (matVecMul (R⁻¹ * Sᵀ) y), v⟫_ℝ = ⟪matVecMul S v, y⟫_ℝ := by
    rw [matVecMul_matVecMul, hRRi, inner_matVecMul_left, Matrix.transpose_transpose,
      real_inner_comm]
  have h3 : ⟪matVecMul R (matVecMul (R⁻¹ * Sᵀ) y), matVecMul (R⁻¹ * Sᵀ) y⟫_ℝ =
      ⟪matVecMul (S * R⁻¹ * Sᵀ) y, y⟫_ℝ := by
    rw [matVecMul_matVecMul, hRRi, inner_matVecMul_left, Matrix.transpose_transpose,
      matVecMul_matVecMul, ← Matrix.mul_assoc, real_inner_comm]
  rw [matVecMul_add, inner_add_left, inner_add_right, inner_add_right, h1, h2, h3]
  ring

private lemma runningQuadForm_diag_square {k l : ℕ}
    {S₁ : Matrix (Fin k) (Fin k) ℝ} {S₂ : Matrix (Fin k) (Fin l) ℝ}
    {R₁₁ : Matrix (Fin k) (Fin k) ℝ} {R₂₂ : Matrix (Fin l) (Fin l) ℝ}
    (hR11_symm : R₁₁.IsSymm) (hR11_unit : IsUnit R₁₁)
    (hR22_symm : R₂₂.IsSymm) (hR22_unit : IsUnit R₂₂)
    (y z : EuclideanSpace ℝ (Fin k)) (u : EuclideanSpace ℝ (Fin l)) :
    runningQuadForm (S₁ * R₁₁⁻¹ * S₁ᵀ + S₂ * R₂₂⁻¹ * S₂ᵀ) S₁ S₂ R₁₁ 0 R₂₂ y z u =
      ⟪matVecMul R₁₁ (z + matVecMul (R₁₁⁻¹ * S₁ᵀ) y),
          z + matVecMul (R₁₁⁻¹ * S₁ᵀ) y⟫_ℝ +
        ⟪matVecMul R₂₂ (u + matVecMul (R₂₂⁻¹ * S₂ᵀ) y),
          u + matVecMul (R₂₂⁻¹ * S₂ᵀ) y⟫_ℝ := by
  rw [quad_complete_square hR11_symm hR11_unit, quad_complete_square hR22_symm hR22_unit]
  simp only [runningQuadForm_def, add_matVecMul, inner_add_left, zero_matVecMul,
    inner_zero_left, mul_zero, add_zero]
  ring

/-- **Theorem 4.1 (`\label{th: sufficient}`, `lines 1188–1194, 1266–1399` of `main.tex`)**:
Under Assumptions `A1`–`A2` and `\eqref{eq: simcoeff}`, if `R_{22} \gg 0`,
`\widetilde{R}_{22} \gg 0`,
and the backward Riccati equations `\eqref{eq.RE1}` and `\eqref{eq.RE2}` admit solutions
`\Upsilon \ge 0`, `\widetilde{\Upsilon} \ge 0` on `[0, T]` whose resolvent products
`(I + \Upsilon R_{11})^{-1} \Upsilon` and `(I + \Upsilon \widetilde{R}_{11})^{-1} \Upsilon` are
positive semidefinite a.e. on `[0, T]`, then Assumption `A3` holds (`J_0(0; u) \ge \alpha
\mathbb{E}[\int_0^T |u|^2 dt]` for some `\alpha > 0`). -/
theorem theorem_backwardRiccati_sufficiency (hSW : IsStandardWienerFiltration ℱ W P) {T : ℝ≥0}
    {c : MeanFieldCoeffs n m} {w : MeanFieldWeights n m}
    {Υ ΥTilde : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hc : IsBoundedCoeffs T c) (hw : IsBoundedSymmWeights T w) (hsimp : IsSimplifiedWeights T w)
    (hR22 : IsUniformlyPosDefOn T w.R22) (hR22T : IsUniformlyPosDefOn T w.R22Tilde)
    (hsol1 : IsBackwardRiccati1Sol T c w Υ) (hsol2 : IsBackwardRiccati2Sol T c w Υ ΥTilde)
    (hpsd : ∀ t ∈ Icc (0 : ℝ) T, (Υ t).PosSemidef ∧ (ΥTilde t).PosSemidef)
    (hres : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
      ((1 + Υ t * w.R11 t)⁻¹ * Υ t).PosSemidef ∧
        ((1 + Υ t * w.R11Tilde t)⁻¹ * Υ t).PosSemidef) :
    IsAssumptionA3 hSW T c w := by
  have := hSW.isProbabilityMeasure
  obtain ⟨lam₂, _, hfwd⟩ := exists_forwardRiccatiSol_of_isBackwardRiccatiSol
    hc hw hsimp hR22 hR22T hsol1 hsol2 hpsd hres
  obtain ⟨PiMat, PiTilde, hPi_pd, hR11_upd, hR11T_upd, hPi_sol, hPT_sol⟩ := hfwd lam₂ le_rfl
  have hPi_mem : MemDetLinfty T PiMat := hPi_sol.memDetLinfty
  have hPT_mem : MemDetLinfty T PiTilde := hPT_sol.memDetLinfty
  let H' : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ forwardRiccati1RHS c w t (PiMat t)
  let HT' : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ forwardRiccati2RHS c w t (PiMat t) (PiTilde t)
  have hH'_mem : MemDetLinfty T H' := by
    have hL1 := memDetLinfty_forwardRiccatiColL1 hc hw hPi_mem
    have hR1 := hPi_sol.2.2.2.1.memDetLinfty_inv (memDetLinfty_forwardRiccatiBlockR1 hw hPi_mem)
    have hsum := (((hPi_mem.mul hc.1).add (hc.1.transpose.mul hPi_mem)).add hw.memDetLinfty_Q).sub
      ((hL1.transpose.mul hR1).mul hL1)
    have hH'_eq : H' = -((((fun t ↦ PiMat t * c.A t) + fun t ↦ (c.A t)ᵀ * PiMat t) + w.Q) -
        fun t ↦ (forwardRiccatiColL1 c w t (PiMat t))ᵀ *
          (forwardRiccatiBlockR1 w t (PiMat t))⁻¹ * forwardRiccatiColL1 c w t (PiMat t)) := by
      ext t i j; simp [H', forwardRiccati1RHS_def]
    rw [hH'_eq]; exact hsum.neg
  have hHT'_mem : MemDetLinfty T HT' := by
    have hL2 := memDetLinfty_forwardRiccatiColL2 hc hw hPT_mem
    have hR2 := hPT_sol.2.2.2.1.memDetLinfty_inv (memDetLinfty_forwardRiccatiBlockR2 hw hPi_mem)
    have hsum := (((hPT_mem.mul hc.memDetLinfty_ATilde).add
      (hc.memDetLinfty_ATilde.transpose.mul hPT_mem)).add hw.memDetLinfty_QTilde).sub
      ((hL2.transpose.mul hR2).mul hL2)
    have hHT'_eq : HT' = -((((fun t ↦ PiTilde t * c.ATilde t) +
        fun t ↦ (c.ATilde t)ᵀ * PiTilde t) + w.QTilde) -
        fun t ↦ (forwardRiccatiColL2 c w t (PiTilde t))ᵀ *
          (forwardRiccatiBlockR2 w t (PiMat t))⁻¹ * forwardRiccatiColL2 c w t (PiTilde t)) := by
      ext t i j; simp [HT', forwardRiccati2RHS_def]
    rw [hHT'_eq]; exact hsum.neg
  let wh := equivWeights c w PiMat H' PiTilde HT'
  have hwh : IsBoundedSymmWeights T wh := isBoundedSymmWeights_equivWeights hc hw
    hPi_sol.1 hPi_sol.2.1 hH'_mem hPi_sol.2.2.2.2
    hPT_sol.1 hPT_sol.2.1 hHT'_mem hPT_sol.2.2.2.2
  have hwh_R11T_eq : wh.R11Tilde = fun t ↦ w.R11Tilde t + PiMat t :=
    funext fun t ↦ equivWeights_R11Tilde c w PiMat H' PiTilde HT' t
  have hR11T_wh : IsUniformlyPosDefOn T wh.R11Tilde := hwh_R11T_eq ▸ hR11T_upd
  let M2 : ℝ → Matrix (Fin m) (Fin n) ℝ := fun t ↦ (w.R22 t)⁻¹ * (wh.S2 t)ᵀ
  let M1T : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ (wh.R11Tilde t)⁻¹ * (wh.S1Tilde t)ᵀ
  let M2T : ℝ → Matrix (Fin m) (Fin n) ℝ := fun t ↦ (w.R22Tilde t)⁻¹ * (wh.S2Tilde t)ᵀ
  have hM2_mem : MemDetLinfty T M2 :=
    (hR22.memDetLinfty_inv hw.memDetLinfty_R22).mul hwh.memDetLinfty_S2.transpose
  have hM1T_mem : MemDetLinfty T M1T :=
    (hR11T_wh.memDetLinfty_inv hwh.memDetLinfty_R11Tilde).mul hwh.memDetLinfty_S1Tilde.transpose
  have hM2T_mem : MemDetLinfty T M2T :=
    (hR22T.memDetLinfty_inv hw.memDetLinfty_R22Tilde).mul hwh.memDetLinfty_S2Tilde.transpose
  have ⟨_, δ₀, hδ₀, hq_R11⟩ := hR11_upd
  have ⟨_, δ₁, hδ₁, hq_R22⟩ := hR22
  have ⟨_, δ₂, hδ₂, hq_R11T⟩ := hR11T_upd
  have ⟨_, δ₃, hδ₃, hq_R22T⟩ := hR22T
  obtain ⟨γ₁, hγ₁, hfluct_uc⟩ := lemma_uniform_convex_fluct hSW hc hM2_mem.neg
  obtain ⟨γ₂, hγ₂, hmean_uc⟩ :=
    lemma_uniform_convex_mean_with_z hSW hc hM1T_mem.neg hM2T_mem.neg
  let δ : ℝ := min δ₁ (min δ₂ δ₃ * γ₂)
  have hδ : 0 < δ := lt_min hδ₁ (mul_pos (lt_min hδ₂ hδ₃) hγ₂)
  refine ⟨δ * γ₁ / 4, by positivity, fun u hu ↦ ?_⟩
  let y := stateBSDEY hSW T c 0 0 u
  let z := stateBSDEZ hSW T c 0 0 u
  have hsol := isStateBSDESol_stateBSDE hSW ⟨hc, memProgressiveL2_zero ℱ P T⟩
    (memAtTimeL2_zero ℱ P T) hu
  have hY_p := hsol.1.memProgressiveL2; have hZ_p := hsol.2.1
  have hequiv := homogCostFunctional_zero_eq_equiv hSW hc hw hu
    hPi_sol.1 hPi_sol.2.1 hH'_mem hPi_sol.2.2.2.2
    hPT_sol.1 hPT_sol.2.1 hHT'_mem hPT_sol.2.2.2.2
  rw [hequiv, homogCostFunctional_def, costFunctional_def]
  have hsplit := quadraticCostOfTriple_eq_fluct_add_mean hwh (nh := (0 : NonhomogTerms Ω n m))
    (hsol.1.memAtTimeL2 zero_le) hY_p hZ_p hu
  have hG_nn : 0 ≤ ∫ ω, ⟪matVecMul wh.G (y 0 ω - expectedProcess P y 0),
      y 0 ω - expectedProcess P y 0⟫_ℝ ∂P := by
    refine integral_nonneg fun ω ↦ ?_
    have hG_eq : wh.G = PiMat 0 := by simp [wh, hsimp.1]
    rw [hG_eq]
    exact posSemidef_inner_matVecMul_nonneg (hPi_pd 0 ⟨le_rfl, T.coe_nonneg⟩).1.posSemidef _
  have hGT_nn : 0 ≤ ⟪matVecMul wh.GTilde (expectedProcess P y 0), expectedProcess P y 0⟫_ℝ := by
    have hGT_eq : wh.GTilde = PiTilde 0 := by simp [wh, hsimp.2.1]
    rw [hGT_eq]
    exact posSemidef_inner_matVecMul_nonneg (hPi_pd 0 ⟨le_rfl, T.coe_nonneg⟩).2.posSemidef _
  have hQ_fl_ae : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
      wh.Q t = wh.S1 t * (wh.R11 t)⁻¹ * (wh.S1 t)ᵀ + wh.S2 t * (w.R22 t)⁻¹ * (wh.S2 t)ᵀ ∧
      wh.R12 t = 0 ∧ (wh.R11 t).IsSymm ∧ IsUnit (wh.R11 t) ∧
      (w.R22 t).IsSymm ∧ IsUnit (w.R22 t) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hsimp.2.2, hw.ae_isSymm_R11,
      hw.ae_isSymm_R22, hR11_upd.ae_isUnit_and_inv_norm_le.1,
      hR22.ae_isUnit_and_inv_norm_le.1] with t ht ⟨hQt, _, hR12t, _⟩ hs11 hs22 hu11 hu22
    have hPi_s := hPi_sol.2.1 t ht
    have h11_s : (wh.R11 t).IsSymm := by simpa [wh] using hs11.add hPi_s
    have hH'_eq := forwardRiccati1RHS_eq_of_simplified c w t (PiMat t) hQt hR12t hu11 hu22
    have hS1_eq : ((c.C t)ᵀ * PiMat t + (w.S1 t)ᵀ)ᵀ = wh.S1 t := by
      rw [equivWeights_S1, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.transpose_transpose, hPi_s.eq, add_comm]
    have hS2_eq : ((c.B t)ᵀ * PiMat t + (w.S2 t)ᵀ)ᵀ = wh.S2 t := by
      rw [equivWeights_S2, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.transpose_transpose, hPi_s.eq, add_comm]
    have hQ_eq : wh.Q t =
        wh.S1 t * (wh.R11 t)⁻¹ * (wh.S1 t)ᵀ + wh.S2 t * (w.R22 t)⁻¹ * (wh.S2 t)ᵀ := by
      rw [equivWeights_Q, hQt, zero_add]
      dsimp only [H']
      rw [hH'_eq, ← hS1_eq, ← hS2_eq, Matrix.transpose_transpose, Matrix.transpose_transpose,
        equivWeights_R11]
      abel
    exact ⟨hQ_eq, by simpa [wh] using hR12t, h11_s, by rwa [equivWeights_R11], hs22, hu22⟩
  have hQ_mean_ae : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
      wh.QTilde t = wh.S1Tilde t * (wh.R11Tilde t)⁻¹ * (wh.S1Tilde t)ᵀ +
        wh.S2Tilde t * (w.R22Tilde t)⁻¹ * (wh.S2Tilde t)ᵀ ∧
      wh.R12Tilde t = 0 ∧ (wh.R11Tilde t).IsSymm ∧ IsUnit (wh.R11Tilde t) ∧
      (w.R22Tilde t).IsSymm ∧ IsUnit (w.R22Tilde t) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hsimp.2.2, hw.ae_isSymm_R11Tilde,
      hw.ae_isSymm_R22Tilde, hR11T_upd.ae_isUnit_and_inv_norm_le.1,
      hR22T.ae_isUnit_and_inv_norm_le.1] with t ht ⟨_, hQTt, _, hR12Tt⟩ hs11T hs22T hu11T hu22T
    have hPi_s := hPi_sol.2.1 t ht
    have hPT_s := hPT_sol.2.1 t ht
    have h11T_s : (wh.R11Tilde t).IsSymm := by
      rw [equivWeights_R11Tilde]; exact hs11T.add hPi_s
    have hHT'_eq := forwardRiccati2RHS_eq_of_simplified c w t (PiMat t) (PiTilde t) hQTt hR12Tt
      hu11T hu22T
    have hS1T_eq : ((c.CTilde t)ᵀ * PiTilde t + (w.S1Tilde t)ᵀ)ᵀ = wh.S1Tilde t := by
      rw [equivWeights_S1Tilde, Matrix.transpose_add, Matrix.transpose_mul,
        Matrix.transpose_transpose, Matrix.transpose_transpose, hPT_s.eq, add_comm]
    have hS2T_eq : ((c.BTilde t)ᵀ * PiTilde t + (w.S2Tilde t)ᵀ)ᵀ = wh.S2Tilde t := by
      rw [equivWeights_S2Tilde, Matrix.transpose_add, Matrix.transpose_mul,
        Matrix.transpose_transpose, Matrix.transpose_transpose, hPT_s.eq, add_comm]
    have hQT_eq : wh.QTilde t = wh.S1Tilde t * (wh.R11Tilde t)⁻¹ * (wh.S1Tilde t)ᵀ +
        wh.S2Tilde t * (w.R22Tilde t)⁻¹ * (wh.S2Tilde t)ᵀ := by
      rw [equivWeights_QTilde, hQTt, zero_add]
      dsimp only [HT']
      rw [hHT'_eq, ← hS1T_eq, ← hS2T_eq, Matrix.transpose_transpose, Matrix.transpose_transpose,
        equivWeights_R11Tilde]
      abel
    exact ⟨hQT_eq, by rw [equivWeights_R12Tilde]; exact hR12Tt, h11T_s,
      by rwa [equivWeights_R11Tilde], hs22T, hu22T⟩
  let yf := fun t ω ↦ y t ω - expectedProcess P y t
  let zf := fun t ω ↦ z t ω - expectedProcess P z t
  let uf := fun t ω ↦ u t ω - expectedProcess P u t
  let Vfl := fun t ω ↦ uf t ω + matVecMul (M2 (t : ℝ)) (yf t ω)
  have hYf_p := hY_p.sub hY_p.expectedProcess
  have hZf_p := hZ_p.sub hZ_p.expectedProcess
  have hUf_p := hu.sub hu.expectedProcess
  have hVfl_p : MemProgressiveL2 ℱ P T Vfl := hUf_p.add (hYf_p.matVecMul hM2_mem)
  have hfl_lb : δ₁ * expectedTimeEnergy P T Vfl ≤
      ∫ p, runningQuadForm (wh.Q (p.1 : ℝ)) (wh.S1 (p.1 : ℝ)) (wh.S2 (p.1 : ℝ)) (wh.R11 (p.1 : ℝ))
        (wh.R12 (p.1 : ℝ)) (wh.R22 (p.1 : ℝ)) (yf p.1 p.2) (zf p.1 p.2) (uf p.1 p.2)
        ∂((timeMeasure T).prod P) := by
    have h_ae : ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure T).prod P),
        δ₁ * ‖Vfl p.1 p.2‖ ^ 2 ≤
          runningQuadForm (wh.Q (p.1 : ℝ)) (wh.S1 (p.1 : ℝ)) (wh.S2 (p.1 : ℝ)) (wh.R11 (p.1 : ℝ))
            (wh.R12 (p.1 : ℝ)) (wh.R22 (p.1 : ℝ)) (yf p.1 p.2) (zf p.1 p.2) (uf p.1 p.2) := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_timeMeasure_of_ae_Icc hQ_fl_ae),
        Measure.quasiMeasurePreserving_fst.ae (ae_timeMeasure_of_ae_Icc hq_R11),
        Measure.quasiMeasurePreserving_fst.ae (ae_timeMeasure_of_ae_Icc hq_R22)]
        with p hQp h11p h22p
      obtain ⟨hQeq, hR12eq, h11s, hu11, h22s, hu22⟩ := hQp
      have hR22_eq : wh.R22 (p.1 : ℝ) = w.R22 (p.1 : ℝ) := by rw [equivWeights_R22]
      rw [hQeq, hR12eq, hR22_eq, runningQuadForm_diag_square h11s hu11 h22s hu22]
      have h1nn : 0 ≤ ⟪matVecMul (wh.R11 (p.1 : ℝ))
          (zf p.1 p.2 + matVecMul ((wh.R11 (p.1 : ℝ))⁻¹ * (wh.S1 (p.1 : ℝ))ᵀ) (yf p.1 p.2)),
          zf p.1 p.2 + matVecMul ((wh.R11 (p.1 : ℝ))⁻¹ * (wh.S1 (p.1 : ℝ))ᵀ) (yf p.1 p.2)⟫_ℝ := by
        rw [equivWeights_R11]
        exact le_trans (mul_nonneg hδ₀.le (sq_nonneg _)) (h11p _)
      have h2ge := h22p (Vfl p.1 p.2)
      dsimp only [Vfl, M2] at h2ge ⊢
      linarith
    have i_lhs : Integrable (fun p : ℝ≥0 × Ω ↦ δ₁ * ‖Vfl p.1 p.2‖ ^ 2) ((timeMeasure T).prod P) :=
      (integrable_norm_sq_prod hVfl_p).const_mul δ₁
    have i_rhs : Integrable (fun p : ℝ≥0 × Ω ↦
        runningQuadForm (wh.Q (p.1 : ℝ)) (wh.S1 (p.1 : ℝ)) (wh.S2 (p.1 : ℝ)) (wh.R11 (p.1 : ℝ))
          (wh.R12 (p.1 : ℝ)) (wh.R22 (p.1 : ℝ)) (yf p.1 p.2) (zf p.1 p.2) (uf p.1 p.2))
        ((timeMeasure T).prod P) := by
      have h_b := integrable_runningBilinForm_prod hwh.memDetLinfty_Q hwh.memDetLinfty_S1
        hwh.memDetLinfty_S2 hwh.memDetLinfty_R11 hwh.memDetLinfty_R12 hwh.memDetLinfty_R22
        hYf_p hZf_p hUf_p hYf_p hZf_p hUf_p
      exact h_b.congr (.of_forall fun _ ↦
        (runningQuadForm_eq_runningBilinForm _ _ _ _ _ _ _ _ _).symm)
    rw [expectedTimeEnergy_apply, ← integral_const_mul]
    exact integral_mono_ae i_lhs i_rhs h_ae
  let W1m := fun t ↦ expectedProcess P z t - matVecMul (-M1T (t : ℝ)) (expectedProcess P y t)
  let W2m := fun t ↦ expectedProcess P u t - matVecMul (-M2T (t : ℝ)) (expectedProcess P y t)
  have hW1m_p : MemProgressiveL2 ℱ P T (fun t _ ↦ W1m t) :=
    hZ_p.expectedProcess.sub (hY_p.expectedProcess.matVecMul hM1T_mem.neg)
  have hW2m_p : MemProgressiveL2 ℱ P T (fun t _ ↦ W2m t) :=
    hu.expectedProcess.sub (hY_p.expectedProcess.matVecMul hM2T_mem.neg)
  have hm_lb : min δ₂ δ₃ * (∫ t, ‖W1m t‖ ^ 2 ∂(timeMeasure T) +
        ∫ t, ‖W2m t‖ ^ 2 ∂(timeMeasure T)) ≤
      ∫ t, runningQuadForm (wh.QTilde (t : ℝ)) (wh.S1Tilde (t : ℝ)) (wh.S2Tilde (t : ℝ))
        (wh.R11Tilde (t : ℝ)) (wh.R12Tilde (t : ℝ)) (wh.R22Tilde (t : ℝ))
        (expectedProcess P y t) (expectedProcess P z t) (expectedProcess P u t)
        ∂(timeMeasure T) := by
    have h_ae : ∀ᵐ t : ℝ≥0 ∂(timeMeasure T),
        min δ₂ δ₃ * (‖W1m t‖ ^ 2 + ‖W2m t‖ ^ 2) ≤
          runningQuadForm (wh.QTilde (t : ℝ)) (wh.S1Tilde (t : ℝ)) (wh.S2Tilde (t : ℝ))
            (wh.R11Tilde (t : ℝ)) (wh.R12Tilde (t : ℝ)) (wh.R22Tilde (t : ℝ))
            (expectedProcess P y t) (expectedProcess P z t) (expectedProcess P u t) := by
      filter_upwards [ae_timeMeasure_of_ae_Icc hQ_mean_ae, ae_timeMeasure_of_ae_Icc hq_R11T,
        ae_timeMeasure_of_ae_Icc hq_R22T] with t hQt h11t h22t
      obtain ⟨hQTeq, hR12Teq, h11Ts, hu11T, h22Ts, hu22T⟩ := hQt
      have hR22T_eq : wh.R22Tilde (t : ℝ) = w.R22Tilde (t : ℝ) := by rw [equivWeights_R22Tilde]
      have hR11T_eq : wh.R11Tilde (t : ℝ) = w.R11Tilde (t : ℝ) + PiMat (t : ℝ) := by
        rw [equivWeights_R11Tilde]
      rw [hQTeq, hR12Teq, hR22T_eq, runningQuadForm_diag_square h11Ts hu11T h22Ts hu22T]
      have h1eq : expectedProcess P z t +
          matVecMul ((wh.R11Tilde (t : ℝ))⁻¹ * (wh.S1Tilde (t : ℝ))ᵀ) (expectedProcess P y t) =
          W1m t := by
        simp only [W1m, M1T, neg_matVecMul, sub_neg_eq_add]
      have h2eq : expectedProcess P u t + matVecMul ((w.R22Tilde (t : ℝ))⁻¹ * (wh.S2Tilde (t : ℝ))ᵀ)
          (expectedProcess P y t) = W2m t := by
        simp only [W2m, M2T, neg_matVecMul, sub_neg_eq_add]
      rw [h1eq, h2eq]
      have h1ge := h11t (W1m t)
      rw [← hR11T_eq] at h1ge
      have h2ge := h22t (W2m t)
      have hm1 : min δ₂ δ₃ * ‖W1m t‖ ^ 2 ≤ δ₂ * ‖W1m t‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
      have hm2 : min δ₂ δ₃ * ‖W2m t‖ ^ 2 ≤ δ₃ * ‖W2m t‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
      linarith
    have i1 : Integrable (fun t ↦ ‖W1m t‖ ^ 2) (timeMeasure T) := by
      simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using
        (integrable_norm_sq_prod hW1m_p).integral_prod_left
    have i2 : Integrable (fun t ↦ ‖W2m t‖ ^ 2) (timeMeasure T) := by
      simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using
        (integrable_norm_sq_prod hW2m_p).integral_prod_left
    have i12 : Integrable (fun t ↦ ‖W1m t‖ ^ 2 + ‖W2m t‖ ^ 2) (timeMeasure T) := i1.add i2
    have i_lhs : Integrable (fun t ↦ min δ₂ δ₃ * (‖W1m t‖ ^ 2 + ‖W2m t‖ ^ 2)) (timeMeasure T) :=
      i12.const_mul (min δ₂ δ₃)
    have i_rhs : Integrable (fun t : ℝ≥0 ↦
        runningQuadForm (wh.QTilde (t : ℝ)) (wh.S1Tilde (t : ℝ)) (wh.S2Tilde (t : ℝ))
          (wh.R11Tilde (t : ℝ)) (wh.R12Tilde (t : ℝ)) (wh.R22Tilde (t : ℝ))
          (expectedProcess P y t) (expectedProcess P z t) (expectedProcess P u t))
        (timeMeasure T) := by
      have h_b := integrable_runningBilinForm_prod hwh.memDetLinfty_QTilde hwh.memDetLinfty_S1Tilde
        hwh.memDetLinfty_S2Tilde hwh.memDetLinfty_R11Tilde hwh.memDetLinfty_R12Tilde
        hwh.memDetLinfty_R22Tilde hY_p.expectedProcess hZ_p.expectedProcess hu.expectedProcess
        hY_p.expectedProcess hZ_p.expectedProcess hu.expectedProcess
      simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using
        (h_b.congr (.of_forall fun _ ↦
          (runningQuadForm_eq_runningBilinForm _ _ _ _ _ _ _ _ _).symm)).integral_prod_left
    calc min δ₂ δ₃ * (∫ t, ‖W1m t‖ ^ 2 ∂(timeMeasure T) + ∫ t, ‖W2m t‖ ^ 2 ∂(timeMeasure T))
        = ∫ t, min δ₂ δ₃ * (‖W1m t‖ ^ 2 + ‖W2m t‖ ^ 2) ∂(timeMeasure T) := by
          rw [← integral_add i1 i2, integral_const_mul]
      _ ≤ ∫ t, runningQuadForm (wh.QTilde (t : ℝ)) (wh.S1Tilde (t : ℝ)) (wh.S2Tilde (t : ℝ))
            (wh.R11Tilde (t : ℝ)) (wh.R12Tilde (t : ℝ)) (wh.R22Tilde (t : ℝ))
            (expectedProcess P y t) (expectedProcess P z t) (expectedProcess P u t)
            ∂(timeMeasure T) := integral_mono_ae i_lhs i_rhs h_ae
  have hmean_ge : min δ₂ δ₃ * γ₂ * ∫ t, ‖expectedProcess P u t‖ ^ 2 ∂(timeMeasure T) ≤
      ∫ t, runningQuadForm (wh.QTilde (t : ℝ)) (wh.S1Tilde (t : ℝ)) (wh.S2Tilde (t : ℝ))
        (wh.R11Tilde (t : ℝ)) (wh.R12Tilde (t : ℝ)) (wh.R22Tilde (t : ℝ))
        (expectedProcess P y t) (expectedProcess P z t) (expectedProcess P u t)
        ∂(timeMeasure T) := by
    have huc := hmean_uc hu hsol
    have hm_nn : 0 ≤ min δ₂ δ₃ := (lt_min hδ₂ hδ₃).le
    calc min δ₂ δ₃ * γ₂ * ∫ t, ‖expectedProcess P u t‖ ^ 2 ∂(timeMeasure T)
        = min δ₂ δ₃ * (γ₂ * ∫ t, ‖expectedProcess P u t‖ ^ 2 ∂(timeMeasure T)) := by ring
      _ ≤ min δ₂ δ₃ * (∫ t, ‖W1m t‖ ^ 2 ∂(timeMeasure T) +
            ∫ t, ‖W2m t‖ ^ 2 ∂(timeMeasure T)) := mul_le_mul_of_nonneg_left huc hm_nn
      _ ≤ _ := hm_lb
  have hcomb_en : (1 / 2 : ℝ) * expectedTimeEnergy P T
        (fun t ω ↦ u t ω - matVecMul ((-M2) (t : ℝ)) (yf t ω)) ≤
      expectedTimeEnergy P T Vfl + ∫ t, ‖expectedProcess P u t‖ ^ 2 ∂(timeMeasure T) := by
    have hEu_en : ∫ t, ‖expectedProcess P u t‖ ^ 2 ∂(timeMeasure T) =
        expectedTimeEnergy P T (fun t _ ↦ expectedProcess P u t) := by
      rw [expectedTimeEnergy_apply, integral_prod _ (integrable_norm_sq_prod hu.expectedProcess)]
      simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    rw [hEu_en]
    let Wfull := fun t ω ↦ u t ω - matVecMul ((-M2) (t : ℝ)) (yf t ω)
    have hWf_p : MemProgressiveL2 ℱ P T Wfull := hu.sub (hYf_p.matVecMul hM2_mem.neg)
    have i1 := (integrable_norm_sq_prod hWf_p).const_mul (1 / 2 : ℝ)
    have i2 := (integrable_norm_sq_prod hVfl_p).add (integrable_norm_sq_prod hu.expectedProcess)
    have h_ae : ∀ p : ℝ≥0 × Ω, (1 / 2 : ℝ) * ‖Wfull p.1 p.2‖ ^ 2 ≤
        ‖Vfl p.1 p.2‖ ^ 2 + ‖expectedProcess P u p.1‖ ^ 2 := fun p ↦ by
      have heq : Wfull p.1 p.2 = Vfl p.1 p.2 + expectedProcess P u p.1 := by
        simp only [Wfull, Vfl, uf, Pi.neg_apply, neg_matVecMul, sub_neg_eq_add]; abel
      rw [heq]
      have htr := pow_le_pow_left₀ (norm_nonneg _)
        (norm_add_le (Vfl p.1 p.2) (expectedProcess P u p.1)) 2
      nlinarith [sq_nonneg (‖Vfl p.1 p.2‖ - ‖expectedProcess P u p.1‖)]
    rw [expectedTimeEnergy_apply, expectedTimeEnergy_apply, expectedTimeEnergy_apply,
      ← integral_const_mul, ← integral_add (integrable_norm_sq_prod hVfl_p)
      (integrable_norm_sq_prod hu.expectedProcess)]
    exact integral_mono_ae i1 i2 (.of_forall h_ae)
  have h_fl_sum : (δ * γ₁ / 2) * expectedTimeEnergy P T u ≤
      ∫ p, runningQuadForm (wh.Q (p.1 : ℝ)) (wh.S1 (p.1 : ℝ)) (wh.S2 (p.1 : ℝ)) (wh.R11 (p.1 : ℝ))
        (wh.R12 (p.1 : ℝ)) (wh.R22 (p.1 : ℝ)) (yf p.1 p.2) (zf p.1 p.2) (uf p.1 p.2)
        ∂((timeMeasure T).prod P) +
      ∫ t, runningQuadForm (wh.QTilde (t : ℝ)) (wh.S1Tilde (t : ℝ)) (wh.S2Tilde (t : ℝ))
        (wh.R11Tilde (t : ℝ)) (wh.R12Tilde (t : ℝ)) (wh.R22Tilde (t : ℝ))
        (expectedProcess P y t) (expectedProcess P z t) (expectedProcess P u t)
        ∂(timeMeasure T) := by
    have hV_nn : 0 ≤ expectedTimeEnergy P T Vfl := expectedTimeEnergy_nonneg _ _ _
    have hE_nn : 0 ≤ ∫ t, ‖expectedProcess P u t‖ ^ 2 ∂(timeMeasure T) :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have huc_fl := hfluct_uc hu hsol
    have hδ1 : δ ≤ δ₁ := min_le_left _ _
    have hδ23 : δ ≤ min δ₂ δ₃ * γ₂ := min_le_right _ _
    have hsub1 : δ * expectedTimeEnergy P T Vfl ≤ δ₁ * expectedTimeEnergy P T Vfl :=
      mul_le_mul_of_nonneg_right hδ1 hV_nn
    have hsub2 : δ * ∫ t, ‖expectedProcess P u t‖ ^ 2 ∂(timeMeasure T) ≤
        min δ₂ δ₃ * γ₂ * ∫ t, ‖expectedProcess P u t‖ ^ 2 ∂(timeMeasure T) :=
      mul_le_mul_of_nonneg_right hδ23 hE_nn
    calc (δ * γ₁ / 2) * expectedTimeEnergy P T u
        = δ * ((1 / 2 : ℝ) * (γ₁ * expectedTimeEnergy P T u)) := by ring
      _ ≤ δ * ((1 / 2 : ℝ) * expectedTimeEnergy P T
            (fun t ω ↦ u t ω - matVecMul ((-M2) (t : ℝ)) (yf t ω))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left huc_fl (by positivity)) hδ.le
      _ ≤ δ * (expectedTimeEnergy P T Vfl + ∫ t, ‖expectedProcess P u t‖ ^ 2 ∂(timeMeasure T)) :=
          mul_le_mul_of_nonneg_left hcomb_en hδ.le
      _ = δ * expectedTimeEnergy P T Vfl + δ * ∫ t, ‖expectedProcess P u t‖ ^ 2 ∂(timeMeasure T) :=
          by ring
      _ ≤ _ := add_le_add (hsub1.trans hfl_lb) (hsub2.trans hmean_ge)
  simp only [NonhomogTerms.zero_g, NonhomogTerms.zero_q, NonhomogTerms.zero_rho1,
    NonhomogTerms.zero_rho2, Pi.zero_apply, inner_zero_left, integral_zero, mul_zero,
    add_zero] at hsplit
  change _ = (1 / 2 : ℝ) * _ at hsplit
  rw [hsplit]
  linarith

end Sufficiency

end Papers.arxiv_2412_20650

end
