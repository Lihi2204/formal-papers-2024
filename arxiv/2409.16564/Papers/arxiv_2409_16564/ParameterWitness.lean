module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chao Wang, Alexandre H Thiery, "Normalizing
   flow regularization for photoacoustic tomography", arXiv:2409.16564,
   https://arxiv.org/abs/2409.16564, DOI: https://doi.org/10.1088/1361-6420/ad7d30. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_16564.GlowWitnesses
public import Papers.arxiv_2409_16564.WellPosedness
public import Papers.arxiv_2409_16564.SelectionAndMetricDefs
import Papers.arxiv_2409_16564.ParameterExistence

/-!
# Concrete Glow Flow Witness for Regularizer-Consistent Parameter Selection

Constructs a joint intended-domain witness on the concrete 1-step ReLU `GlowFlow` model
`posScaledGlowFlow` (`R(x) = (1 / 8) * ‖x‖ ^ 2 + 2 * Real.log 2`) for the parameter-selection
theory of Section 3.3 (`sec:3.3`) of Chao Wang and Alexandre H. Thiery's *Normalizing flow
regularization for photoacoustic tomography* (`arXiv:2409.16564`, compiled source
`glow_3rd_clean.tex`), proved under standard Lean axioms:

* Closed-form characterization of unique global minimizers under the non-injective forward
  projection `projFstCLM` (`posScaledGlowFlow_projFstCLM_isMinOn_iff`).
* Joint intended-domain witness inhabiting `IsDeepPriorSol`, `NoiseAssumptions`, `cor_exist_rx`,
  `the_2_selected_convergence`, `the_2_accumulation_deepPriorSol`,
  `thm_continuous_lambda_of_unique`, `thm_exist_rx_lambda`, and
  `thm_exist_rx_lambda_of_strict_noiseAssumptions` (`posScaledGlowFlow_joint_witness`).
* Intended-domain witness of `the_2_admissible` (`IsAdmissibleStrategy`) for the identity forward
  operator on perturbations `‖η‖ < 1 / 2` (`posScaledGlowFlow_the_2_admissible`).

## Main declarations

* `Papers.arxiv_2409_16564.posScaledGlowFlow_projFstCLM_isMinOn_iff`,
  `Papers.arxiv_2409_16564.posScaledGlowFlow_joint_witness`,
  `Papers.arxiv_2409_16564.posScaledGlowFlow_the_2_admissible`.

## Source correspondence

* `sec:3.3`, `def:admissible`, `the:2`, `as:noise-assumption`, `cor:exist-rx`,
  `the:continuous-lambda`, `the:exist-rx-lambda`: joint intended-domain instantiation on
  `posScaledGlowFlow` with both non-injective `projFstCLM` and the identity forward operator.

## Formalization notes

Verifies joint satisfiability of the repaired hypotheses for `the:2`, `cor:exist-rx`,
`the:continuous-lambda`, and `the:exist-rx-lambda` documented in
`Papers/arxiv_2409_16564/README.md` (`## Formalization Notes`) on a concrete ReLU `GlowFlow` model
with strictly positive coercive regularizer `(1 / 8) * ‖x‖ ^ 2 + 2 * Real.log 2`.
-/

public section

namespace Papers.arxiv_2409_16564

open Bornology Filter InnerProductSpace Metric Set
open scoped InnerProductSpace Real Topology

/-! ### Joint Intended-Domain Witness on a Concrete 1-Step `GlowFlow` -/

section ConcreteGlowParamWitness

private lemma posScaledGlowFlow_regularizer_coords (z : EuclideanSpace ℝ (Fin 2)) :
    posScaledGlowFlow.regularizer NeuralNetwork.continuous_relu z =
      (1 / 8 : ℝ) * ((z 0) ^ 2 + (z 1) ^ 2) + 2 * Real.log 2 := by
  rw [posScaledGlowFlow_regularizer, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

/-- Characterization of the unique global minimizer of
`tikhonovMapObj projFstCLM (posScaledGlowFlow.regularizer ...) lam y` for `0 < lam`. -/
theorem posScaledGlowFlow_projFstCLM_isMinOn_iff (y : EuclideanSpace ℝ (Fin 1)) {lam : ℝ}
    (hlam : 0 < lam) (x : EuclideanSpace ℝ (Fin 2)) :
    IsMinOn (tikhonovMapObj projFstCLM
        (posScaledGlowFlow.regularizer NeuralNetwork.continuous_relu) lam y) Set.univ x ↔
      x = WithLp.toLp 2 ![4 * y 0 / (4 + lam), 0] := by
  let R := posScaledGlowFlow.regularizer NeuralNetwork.continuous_relu
  let xMin : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![4 * y 0 / (4 + lam), 0]
  have hval : ∀ w : EuclideanSpace ℝ (Fin 2),
      tikhonovMapObj projFstCLM R lam y w = (1 / 2 : ℝ) * (y 0 - w 0) ^ 2 +
        lam * ((1 / 8 : ℝ) * ((w 0) ^ 2 + (w 1) ^ 2) + 2 * Real.log 2) := fun w ↦ by
    rw [tikhonovMapObj_apply, projFstCLM_apply]
    change (1 / 2 : ℝ) * ‖y - WithLp.toLp 2 ![w 0]‖ ^ 2 +
        lam * posScaledGlowFlow.regularizer NeuralNetwork.continuous_relu w = _
    rw [posScaledGlowFlow_regularizer_coords, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
    simp [Real.norm_eq_abs, sq_abs]
  have hdiff : ∀ z : EuclideanSpace ℝ (Fin 2),
      tikhonovMapObj projFstCLM R lam y z - tikhonovMapObj projFstCLM R lam y xMin =
        ((4 + lam) / 8) * (z 0 - 4 * y 0 / (4 + lam)) ^ 2 + (lam / 8) * (z 1) ^ 2 := fun z ↦ by
    rw [hval z, hval xMin, show xMin 0 = 4 * y 0 / (4 + lam) from rfl, show xMin 1 = 0 from rfl]
    have h4lam : (4 + lam : ℝ) ≠ 0 := by linarith
    field_simp; ring
  constructor
  · intro hx
    have hle : tikhonovMapObj projFstCLM R lam y x ≤ tikhonovMapObj projFstCLM R lam y xMin :=
      hx (mem_univ xMin)
    have hnonpos : ((4 + lam) / 8) * (x 0 - 4 * y 0 / (4 + lam)) ^ 2 +
        (lam / 8) * (x 1) ^ 2 ≤ 0 := by linarith [hdiff x]
    have h0 : 0 ≤ ((4 + lam) / 8) * (x 0 - 4 * y 0 / (4 + lam)) ^ 2 := by positivity
    have h1 : 0 ≤ (lam / 8) * (x 1) ^ 2 := by positivity
    have hz0 : ((4 + lam) / 8) * (x 0 - 4 * y 0 / (4 + lam)) ^ 2 = 0 := by linarith
    have hz1 : (lam / 8) * (x 1) ^ 2 = 0 := by linarith
    ext i; fin_cases i
    · exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hz0).resolve_left (by linarith)))
    · exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hz1).resolve_left (by linarith))
  · rintro rfl z _
    change tikhonovMapObj projFstCLM R lam y xMin ≤ tikhonovMapObj projFstCLM R lam y z
    linarith [hdiff z, show 0 ≤ ((4 + lam) / 8) * (z 0 - 4 * y 0 / (4 + lam)) ^ 2 +
      (lam / 8) * (z 1) ^ 2 by positivity]

private lemma posScaledGlowFlow_projFstCLM_isMinOn_closedBall {lam : ℝ} (hlam : 0 < lam)
    (x : EuclideanSpace ℝ (Fin 2)) :
    IsMinOn (tikhonovMapObj projFstCLM
        (posScaledGlowFlow.regularizer NeuralNetwork.continuous_relu) lam (WithLp.toLp 2 ![2]))
      (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 3) x ↔
      x = WithLp.toLp 2 ![8 / (4 + lam), 0] := by
  let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![2]
  let xMin : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![8 / (4 + lam), 0]
  have hxMinVal : xMin = WithLp.toLp 2 ![4 * y 0 / (4 + lam), 0] := by
    ext i
    fin_cases i
    · simp [xMin, y]
      norm_num
    · simp [xMin, y]
  have hxMinΩ : xMin ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 3 := by
    rw [mem_closedBall_zero_iff]
    have hsq : ‖xMin‖ ^ 2 ≤ 3 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]
      rw [show xMin 0 = 8 / (4 + lam) from rfl, show xMin 1 = 0 from rfl]
      have hpos : 0 ≤ 8 / (4 + lam) := by positivity
      have hle2 : 8 / (4 + lam) ≤ 2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
      nlinarith
    nlinarith [norm_nonneg xMin]
  have hGlob := (posScaledGlowFlow_projFstCLM_isMinOn_iff y hlam xMin).mpr hxMinVal
  exact ⟨fun hx ↦ ((posScaledGlowFlow_projFstCLM_isMinOn_iff y hlam x).mp
      fun z hz ↦ (hx hxMinΩ).trans (hGlob hz)).trans hxMinVal.symm,
    fun hxEq z _ ↦ hxEq ▸ hGlob (mem_univ z)⟩

private lemma posScaledGlowFlow_reg_first (a : ℝ) :
    posScaledGlowFlow.regularizer NeuralNetwork.continuous_relu (WithLp.toLp 2 ![a, 0]) =
      (1 / 8 : ℝ) * a ^ 2 + 2 * Real.log 2 := by
  rw [posScaledGlowFlow_regularizer_coords]
  rw [show (WithLp.toLp 2 ![a, 0] : EuclideanSpace ℝ (Fin 2)) 0 = a from rfl,
    show (WithLp.toLp 2 ![a, 0] : EuclideanSpace ℝ (Fin 2)) 1 = 0 from rfl]; ring

private lemma posScaledGlowFlow_xStar_norm :
    ‖(WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  have hsq : ‖(WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp
  nlinarith [norm_nonneg (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))]

private lemma posScaledGlowFlow_hyEta :
    projFstCLM (WithLp.toLp 2 ![1, 0]) + WithLp.toLp 2 ![1] = WithLp.toLp 2 ![2] := by
  ext i
  fin_cases i
  simp
  norm_num

private lemma posScaledGlowFlow_xStar_mem_ball :
    (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)) ∈
      closedBall (0 : EuclideanSpace ℝ (Fin 2)) 3 := by
  rw [mem_closedBall_zero_iff, posScaledGlowFlow_xStar_norm]; norm_num

private lemma posScaledGlowFlow_witness_setup :
    let R := posScaledGlowFlow.regularizer NeuralNetwork.continuous_relu
    let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let η : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    IsDeepPriorSol projFstCLM R (projFstCLM xStar) xStar ∧
      NoiseAssumptions projFstCLM R xStar η ∧
      (∃ x₀ : EuclideanSpace ℝ (Fin 2), R x₀ < R xStar) ∧
      (∀ xEta : EuclideanSpace ℝ (Fin 2),
        IsMinOn (fun x ↦ ‖projFstCLM x - (projFstCLM xStar + η)‖ ^ 2) Set.univ xEta →
          R xStar < R xEta) := by
  intro R xStar η
  have hRx : posScaledGlowFlow.regularizer NeuralNetwork.continuous_relu xStar =
      1 / 8 + 2 * Real.log 2 := by rw [posScaledGlowFlow_reg_first]; ring
  have hDeep : IsDeepPriorSol projFstCLM R (projFstCLM xStar) xStar := by
    rw [isDeepPriorSol_iff]; refine ⟨rfl, fun z hz ↦ ?_⟩
    have hz0 : z 0 = 1 := by
      simpa [xStar] using congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hz
    change posScaledGlowFlow.regularizer NeuralNetwork.continuous_relu xStar ≤
      posScaledGlowFlow.regularizer NeuralNetwork.continuous_relu z
    rw [hRx, posScaledGlowFlow_regularizer_coords, hz0]; nlinarith [sq_nonneg (z 1)]
  have hx₀ : ∃ x₀ : EuclideanSpace ℝ (Fin 2), R x₀ < R xStar := ⟨0, by
    change posScaledGlowFlow.regularizer NeuralNetwork.continuous_relu 0 <
      posScaledGlowFlow.regularizer NeuralNetwork.continuous_relu xStar
    rw [posScaledGlowFlow_regularizer_coords, hRx]
    simp only [PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero, mul_zero]; linarith⟩
  have hLS : ∀ xEta : EuclideanSpace ℝ (Fin 2),
      IsMinOn (fun x ↦ ‖projFstCLM x - (projFstCLM xStar + η)‖ ^ 2) Set.univ xEta →
        R xStar < R xEta := fun xEta hxEta ↦ by
    have hle : ‖projFstCLM xEta - (projFstCLM xStar + η)‖ ^ 2 ≤
        ‖projFstCLM (WithLp.toLp 2 ![2, 0]) - (projFstCLM xStar + η)‖ ^ 2 := hxEta (mem_univ _)
    have hc0 : projFstCLM (WithLp.toLp 2 ![2, 0]) - (projFstCLM xStar + η) = 0 := by
      ext i
      fin_cases i
      simp [xStar, η]
      norm_num
    rw [hc0, norm_zero, zero_pow two_ne_zero] at hle
    have heq :=
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))))
    rw [posScaledGlowFlow_hyEta] at heq
    have hxEta0 : xEta 0 = 2 := by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) heq
    change posScaledGlowFlow.regularizer NeuralNetwork.continuous_relu xStar <
      posScaledGlowFlow.regularizer NeuralNetwork.continuous_relu xEta
    rw [hRx, posScaledGlowFlow_regularizer_coords, hxEta0]; nlinarith [sq_nonneg (xEta 1)]
  have hNoise : NoiseAssumptions projFstCLM R xStar η := by
    rw [noiseAssumptions_def]
    refine ⟨fun hη0 hmem ↦ ?_, ⟨2 * Real.log 2, by positivity, posScaledGlowFlow_regularizer_ge⟩,
      fun xEta hxEta ↦ (hLS xEta hxEta).le⟩
    have hFw : projFstCLM (WithLp.toLp 2 ![1, 0]) = η := by ext i; fin_cases i; simp [η]
    have hinner := (Submodule.mem_orthogonal' _ η).mp hmem
      (projFstCLM (WithLp.toLp 2 ![1, 0])) ⟨WithLp.toLp 2 ![1, 0], rfl⟩
    rw [hFw, real_inner_self_eq_norm_sq] at hinner
    exact hη0 (norm_eq_zero.mp (sq_eq_zero_iff.mp hinner))
  exact ⟨hDeep, hNoise, hx₀, hLS⟩

private lemma posScaledGlowFlow_witness_selection :
    let R := posScaledGlowFlow.regularizer NeuralNetwork.continuous_relu
    let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let lamChoice : EuclideanSpace ℝ (Fin 1) → ℝ := fun e ↦ if 0 ≤ e 0 then 4 * e 0 else 0
    let xChoice : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) := fun e ↦
      if 0 ≤ e 0 then xStar else WithLp.toLp 2 ![1 + e 0, Real.sqrt (1 - (1 + e 0) ^ 2)]
    ∀ e : EuclideanSpace ℝ (Fin 1), ‖e‖ < 1 →
      IsMinOn (tikhonovMapObj projFstCLM R (lamChoice e) (projFstCLM xStar + e)) Set.univ
        (xChoice e) ∧ R (xChoice e) = R xStar := by
  intro R xStar lamChoice xChoice e he
  have he0abs : |e 0| < 1 := by
    have hnorm : ‖e‖ ^ 2 = (e 0) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]; simp [Real.norm_eq_abs, sq_abs]
    exact abs_lt.mpr ⟨by nlinarith [norm_nonneg e], by nlinarith [norm_nonneg e]⟩
  by_cases hsign : 0 ≤ e 0
  · refine ⟨?_, by simp only [xChoice, hsign, ↓reduceIte]⟩
    simp only [lamChoice, xChoice, hsign, ↓reduceIte]
    rcases eq_or_lt_of_le hsign with he0 | he0pos
    · rw [show e = 0 by ext i; fin_cases i; exact he0.symm,
        show 4 * (0 : EuclideanSpace ℝ (Fin 1)) 0 = 0 by simp, add_zero]
      exact (isMinOn_tikhonovMapObj_zero_iff_eq projFstCLM R ⟨xStar, rfl⟩ xStar).mpr rfl
    · refine (posScaledGlowFlow_projFstCLM_isMinOn_iff (projFstCLM xStar + e) (by linarith)
        xStar).mpr ?_
      ext i; fin_cases i
      · rw [show (projFstCLM xStar + e) 0 = 1 + e 0 by simp [xStar]]
        have hne : (4 + 4 * e 0 : ℝ) ≠ 0 := by linarith
        change (1 : ℝ) = 4 * (1 + e 0) / (4 + 4 * e 0); field_simp
      · rfl
  · simp only [lamChoice, xChoice, hsign, ↓reduceIte]
    have h1e : 0 ≤ 1 - (1 + e 0) ^ 2 := by nlinarith [abs_lt.mp he0abs]
    refine ⟨(isMinOn_tikhonovMapObj_zero_iff_eq projFstCLM R
      ⟨WithLp.toLp 2 ![1 + e 0, 0], by ext i; fin_cases i; simp [xStar]⟩ _).mpr
      (by ext i; fin_cases i; simp [xStar]), ?_⟩
    change posScaledGlowFlow.regularizer NeuralNetwork.continuous_relu
        (WithLp.toLp 2 ![1 + e 0, Real.sqrt (1 - (1 + e 0) ^ 2)]) =
      posScaledGlowFlow.regularizer NeuralNetwork.continuous_relu xStar
    rw [posScaledGlowFlow_regularizer_coords, posScaledGlowFlow_reg_first,
      show (WithLp.toLp 2 ![1 + e 0, Real.sqrt (1 - (1 + e 0) ^ 2)] :
        EuclideanSpace ℝ (Fin 2)) 0 = 1 + e 0 from rfl,
      show (WithLp.toLp 2 ![1 + e 0, Real.sqrt (1 - (1 + e 0) ^ 2)] :
        EuclideanSpace ℝ (Fin 2)) 1 = Real.sqrt (1 - (1 + e 0) ^ 2) from rfl,
      Real.sq_sqrt h1e]; ring

private lemma posScaledGlowFlow_witness_cor_and_cont :
    let R := posScaledGlowFlow.regularizer NeuralNetwork.continuous_relu
    let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let η : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := closedBall 0 3
    (∃ lamUnder lamOver : ℝ, 0 < lamOver ∧ lamOver ≤ lamUnder ∧
      0 < R (WithLp.toLp 2 ![8 / (4 + lamUnder), 0]) ∧
      R (WithLp.toLp 2 ![8 / (4 + lamUnder), 0]) < R xStar ∧
      R xStar < R (WithLp.toLp 2 ![8 / (4 + lamOver), 0])) ∧
      (∀ ε > 0, ∃ δ > 0, ∀ lamBar : ℝ, |lamBar - 4| < δ → ∀ xBar ∈ Ω,
        IsMinOn (tikhonovMapObj projFstCLM R lamBar (projFstCLM xStar + η)) Ω xBar →
          ‖xBar - xStar‖ < ε) := by
  intro R xStar η Ω
  refine ⟨?_, ?_⟩
  · obtain ⟨lamUnder, lamOver, hOverPos, hle, ⟨xU, hxUMin, hxUPos, hxULt⟩, _,
        ⟨xO, hxOMin, hxOGt⟩, _⟩ :=
      cor_exist_rx continuous_posScaledGlowFlow_regularizer
        isCoercive_posScaledGlowFlow_regularizer xStar η posScaledGlowFlow_witness_setup.2.1
        posScaledGlowFlow_witness_setup.2.2.1 posScaledGlowFlow_witness_setup.2.2.2
    have hxUeq : xU = WithLp.toLp 2 ![8 / (4 + lamUnder), 0] :=
      ((posScaledGlowFlow_projFstCLM_isMinOn_iff _ (hOverPos.trans_le hle) xU).mp hxUMin).trans
        (by
          rw [posScaledGlowFlow_hyEta]
          ext i
          fin_cases i
          · simp
            norm_num
          · simp)
    have hxOeq : xO = WithLp.toLp 2 ![8 / (4 + lamOver), 0] :=
      ((posScaledGlowFlow_projFstCLM_isMinOn_iff _ hOverPos xO).mp hxOMin).trans
        (by
          rw [posScaledGlowFlow_hyEta]
          ext i
          fin_cases i
          · simp
            norm_num
          · simp)
    exact ⟨lamUnder, lamOver, hOverPos, hle, hxUeq ▸ hxUPos, hxUeq ▸ hxULt, hxOeq ▸ hxOGt⟩
  · have hx4eq : xStar = WithLp.toLp 2 ![8 / (4 + (4 : ℝ)), 0] := by
      ext i
      fin_cases i
      · simp [xStar]
        norm_num
      · simp [xStar]
    have hx4Min : IsMinOn (tikhonovMapObj projFstCLM R 4 (projFstCLM xStar + η)) Ω xStar := by
      rw [posScaledGlowFlow_hyEta]
      exact (posScaledGlowFlow_projFstCLM_isMinOn_closedBall (by norm_num) xStar).mpr hx4eq
    exact thm_continuous_lambda_of_unique continuous_posScaledGlowFlow_regularizer
      (isCompact_closedBall 0 3) 4 (projFstCLM xStar + η) posScaledGlowFlow_xStar_mem_ball hx4Min
      fun x' _ hx'Min ↦ by
        rw [posScaledGlowFlow_hyEta] at hx'Min
        exact ((posScaledGlowFlow_projFstCLM_isMinOn_closedBall (by norm_num) x').mp hx'Min).trans
          hx4eq.symm

private lemma posScaledGlowFlow_witness_exist_rx :
    let R := posScaledGlowFlow.regularizer NeuralNetwork.continuous_relu
    let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let η : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := closedBall 0 3
    (∃ lam > 0, (∃ xLam ∈ Ω,
      IsMinOn (tikhonovMapObj projFstCLM R lam (projFstCLM xStar + η)) Ω xLam ∧
        R xLam = R xStar ∧ 0 < R xLam) ∧
      ∀ xLam ∈ Ω, IsMinOn (tikhonovMapObj projFstCLM R lam (projFstCLM xStar + η)) Ω xLam →
        R xLam = R xStar) ∧
    (∃ M > 0, let ΩM := closedBall (0 : EuclideanSpace ℝ (Fin 2)) M;
      xStar ∈ ΩM ∧ 0 < sSup {lam : ℝ | 0 < lam ∧ ∀ x ∈ ΩM,
        IsMinOn (tikhonovMapObj projFstCLM R lam (projFstCLM xStar + η)) ΩM x →
          R xStar < R x}) := by
  intro R xStar η Ω
  have hR := continuous_posScaledGlowFlow_regularizer
  have hxBarMem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Ω :=
    mem_closedBall_zero_iff.mpr (by norm_num)
  have hxBarMin : IsMinOn R Set.univ 0 := fun z _ ↦ by
    change posScaledGlowFlow.regularizer NeuralNetwork.continuous_relu 0 ≤
      posScaledGlowFlow.regularizer NeuralNetwork.continuous_relu z
    rw [posScaledGlowFlow_regularizer, posScaledGlowFlow_regularizer, norm_zero,
      zero_pow two_ne_zero, mul_zero, zero_add]
    linarith [sq_nonneg ‖z‖]
  let xUnder : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
  have hxUnderMem : xUnder ∈ Ω := by
    rw [mem_closedBall_zero_iff]
    have hsq : ‖xUnder‖ ^ 2 ≤ 3 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num [xUnder]
    nlinarith [norm_nonneg xUnder]
  have hxUnderMin :
      IsMinOn (fun z ↦ ‖projFstCLM z - (projFstCLM xStar + η)‖ ^ 2) Set.univ xUnder :=
    fun z _ ↦ by
      change ‖projFstCLM xUnder - (projFstCLM xStar + η)‖ ^ 2 ≤
        ‖projFstCLM z - (projFstCLM xStar + η)‖ ^ 2
      rw [posScaledGlowFlow_hyEta]
      have h0 : projFstCLM xUnder - WithLp.toLp 2 ![2] = 0 := by
        ext i; fin_cases i; simp [xUnder]
      rw [h0, norm_zero, zero_pow two_ne_zero]; positivity
  have hlPos' : 0 < sSup {lam : ℝ | 0 < lam ∧ ∀ x ∈ Ω,
      IsMinOn (tikhonovMapObj projFstCLM R lam (WithLp.toLp 2 ![2])) Ω x → R xStar < R x} := by
    rw [← posScaledGlowFlow_hyEta]
    exact (thm_exist_rx_lambda hR (isCompact_closedBall 0 3) xStar η
      posScaledGlowFlow_witness_setup.2.1 hxBarMem hxBarMin hxUnderMem hxUnderMin
      posScaledGlowFlow_witness_setup.2.2.1 posScaledGlowFlow_witness_setup.2.2.2).1
  refine ⟨thm_exist_rx_lambda_of_unique hR (isCompact_closedBall 0 3) xStar η
    posScaledGlowFlow_witness_setup.2.1 hxBarMem hxBarMin hxUnderMem hxUnderMin
    posScaledGlowFlow_witness_setup.2.2.1 posScaledGlowFlow_witness_setup.2.2.2 ?_, ?_⟩
  · intro x₁ _ x₂ _ hx₁Min hx₂Min
    dsimp only [R, xStar, η, Ω] at hx₁Min hx₂Min; rw [posScaledGlowFlow_hyEta] at hx₁Min hx₂Min
    rw [(posScaledGlowFlow_projFstCLM_isMinOn_closedBall hlPos' x₁).mp hx₁Min,
      (posScaledGlowFlow_projFstCLM_isMinOn_closedBall hlPos' x₂).mp hx₂Min]
  · obtain ⟨M, hMpos, _, _, hxS, _, _, hlM, _, _⟩ :=
      thm_exist_rx_lambda_of_strict_noiseAssumptions hR isCoercive_posScaledGlowFlow_regularizer
        xStar η posScaledGlowFlow_witness_setup.2.1 posScaledGlowFlow_witness_setup.2.2.1
        posScaledGlowFlow_witness_setup.2.2.2
    exact ⟨M, hMpos, hxS, hlM⟩

private lemma posScaledGlowFlow_witness_accum :
    let R := posScaledGlowFlow.regularizer NeuralNetwork.continuous_relu
    let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let xSeq : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ xStar
    (∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ xLim : EuclideanSpace ℝ (Fin 2),
      Tendsto (xSeq ∘ φ) atTop (𝓝 xLim)) ∧
      ∀ (ψ : ℕ → ℕ) (xLim : EuclideanSpace ℝ (Fin 2)),
        StrictMono ψ → Tendsto (xSeq ∘ ψ) atTop (𝓝 xLim) →
          IsDeepPriorSol projFstCLM R (projFstCLM xStar) xLim := by
  intro R xStar xSeq
  let ηSeq : ℕ → EuclideanSpace ℝ (Fin 1) := fun k ↦ WithLp.toLp 2 ![1 / ((k : ℝ) + 1)]
  have hηTend : Tendsto ηSeq atTop (𝓝 0) :=
    (show WithLp.toLp 2 ![0] = (0 : EuclideanSpace ℝ (Fin 1)) by ext i; simp) ▸
      (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).continuousAt.tendsto.comp
        (tendsto_pi_nhds.mpr fun i ↦ by
          fin_cases i; exact tendsto_one_div_add_atTop_nhds_zero_nat)
  refine the_2_accumulation_deepPriorSol continuous_posScaledGlowFlow_regularizer
    isCoercive_posScaledGlowFlow_regularizer posScaledGlowFlow_witness_setup.1 hηTend
    (lamSeq := fun k ↦ 4 / ((k : ℝ) + 1))
    (fun k ↦ (posScaledGlowFlow_projFstCLM_isMinOn_iff _ (by positivity) xStar).mpr (by
      ext i; fin_cases i
      · rw [show (projFstCLM xStar + ηSeq k) 0 = 1 + 1 / ((k : ℝ) + 1) by simp [xStar, ηSeq]]
        have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
        change (1 : ℝ) = 4 * (1 + 1 / ((k : ℝ) + 1)) / (4 + 4 / ((k : ℝ) + 1)); field_simp
      · rfl)) (fun _ ↦ rfl)

/-- Joint intended-domain witness on `posScaledGlowFlow` and non-injective `projFstCLM`
(`xStar = (1, 0)`, `η = (1,)`): strict `NoiseAssumptions`, `cor_exist_rx`,
`the_2_selected_convergence`, `the_2_accumulation_deepPriorSol`,
`thm_continuous_lambda_of_unique`, `thm_exist_rx_lambda` (`l = u = 4` on `Ω = closedBall 0 3`),
and `thm_exist_rx_lambda_of_strict_noiseAssumptions` hold jointly. -/
theorem posScaledGlowFlow_joint_witness :
    let R := posScaledGlowFlow.regularizer NeuralNetwork.continuous_relu
    let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let η : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := closedBall 0 3
    IsDeepPriorSol projFstCLM R (projFstCLM xStar) xStar ∧
      NoiseAssumptions projFstCLM R xStar η ∧
      (∃ x₀ : EuclideanSpace ℝ (Fin 2), R x₀ < R xStar) ∧
      (∀ xEta : EuclideanSpace ℝ (Fin 2),
        IsMinOn (fun x ↦ ‖projFstCLM x - (projFstCLM xStar + η)‖ ^ 2) Set.univ xEta →
          R xStar < R xEta) ∧
      (∃ lamUnder lamOver : ℝ, 0 < lamOver ∧ lamOver ≤ lamUnder ∧
        0 < R (WithLp.toLp 2 ![8 / (4 + lamUnder), 0]) ∧
        R (WithLp.toLp 2 ![8 / (4 + lamUnder), 0]) < R xStar ∧
        R xStar < R (WithLp.toLp 2 ![8 / (4 + lamOver), 0])) ∧
      (∀ ε > 0, ∃ δ > 0, ∀ lamBar : ℝ, |lamBar - 4| < δ → ∀ xBar ∈ Ω,
        IsMinOn (tikhonovMapObj projFstCLM R lamBar (projFstCLM xStar + η)) Ω xBar →
          ‖xBar - xStar‖ < ε) ∧
      ((∃ lam > 0, (∃ xLam ∈ Ω,
        IsMinOn (tikhonovMapObj projFstCLM R lam (projFstCLM xStar + η)) Ω xLam ∧
          R xLam = R xStar ∧ 0 < R xLam) ∧
        ∀ xLam ∈ Ω, IsMinOn (tikhonovMapObj projFstCLM R lam (projFstCLM xStar + η)) Ω xLam →
          R xLam = R xStar) ∧
        (∃ M > 0, let ΩM := closedBall (0 : EuclideanSpace ℝ (Fin 2)) M;
          xStar ∈ ΩM ∧ 0 < sSup {lam : ℝ | 0 < lam ∧ ∀ x ∈ ΩM,
            IsMinOn (tikhonovMapObj projFstCLM R lam (projFstCLM xStar + η)) ΩM x →
              R xStar < R x})) ∧
      (let lamChoice : EuclideanSpace ℝ (Fin 1) → ℝ := fun e ↦ if 0 ≤ e 0 then 4 * e 0 else 0
       let xChoice : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) := fun e ↦
         if 0 ≤ e 0 then xStar else WithLp.toLp 2 ![1 + e 0, Real.sqrt (1 - (1 + e 0) ^ 2)]
       (∀ e : EuclideanSpace ℝ (Fin 1), ‖e‖ < 1 →
         IsMinOn (tikhonovMapObj projFstCLM R (lamChoice e) (projFstCLM xStar + e)) Set.univ
           (xChoice e) ∧ R (xChoice e) = R xStar) ∧
         Tendsto (fun e ↦ ‖orthProjKerOrth projFstCLM (xChoice e - xStar)‖) (𝓝 0) (𝓝 0)) ∧
      (let xSeq : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ xStar
       (∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ xLim : EuclideanSpace ℝ (Fin 2),
         Tendsto (xSeq ∘ φ) atTop (𝓝 xLim)) ∧
         ∀ (ψ : ℕ → ℕ) (xLim : EuclideanSpace ℝ (Fin 2)),
           StrictMono ψ → Tendsto (xSeq ∘ ψ) atTop (𝓝 xLim) →
             IsDeepPriorSol projFstCLM R (projFstCLM xStar) xLim) :=
  ⟨posScaledGlowFlow_witness_setup.1, posScaledGlowFlow_witness_setup.2.1,
    posScaledGlowFlow_witness_setup.2.2.1, posScaledGlowFlow_witness_setup.2.2.2,
    posScaledGlowFlow_witness_cor_and_cont.1, posScaledGlowFlow_witness_cor_and_cont.2,
    posScaledGlowFlow_witness_exist_rx, ⟨posScaledGlowFlow_witness_selection,
      the_2_selected_convergence one_pos posScaledGlowFlow_witness_selection⟩,
    posScaledGlowFlow_witness_accum⟩

private lemma posScaledGlowFlow_id_isMinOn_iff {η : EuclideanSpace ℝ (Fin 2)}
    (hη : ‖η‖ < 1 / 2) (x : EuclideanSpace ℝ (Fin 2)) :
    let R := posScaledGlowFlow.regularizer NeuralNetwork.continuous_relu
    let F := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
    let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let lam := 4 * (‖xStar + η‖ - 1)
    IsMinOn (tikhonovMapObj F R lam (F xStar + η)) Set.univ x ↔
      x = (1 / ‖xStar + η‖) • (xStar + η) := by
  intro R F xStar lam
  have hnormPos : 1 / 2 < ‖xStar + η‖ := by
    have htri := norm_sub_le (xStar + η) η
    rw [add_sub_cancel_right, posScaledGlowFlow_xStar_norm] at htri; linarith
  let c : ℝ := 4 + lam; let y : EuclideanSpace ℝ (Fin 2) := xStar + η
  have h4lam : 0 < c := by dsimp only [c, lam]; linarith
  have h4eq : (4 / c) • y = (1 / ‖y‖) • y := by
    have hc_eq : c = 4 * ‖y‖ := by
      dsimp only [c, lam, y]
      ring
    rw [hc_eq]
    congr 1
    field_simp [hnormPos.ne']
  have hdiff : ∀ z : EuclideanSpace ℝ (Fin 2),
      tikhonovMapObj F R lam (F xStar + η) z -
        tikhonovMapObj F R lam (F xStar + η) ((4 / c) • y) = (c / 8) * ‖z - (4 / c) • y‖ ^ 2 :=
    fun z ↦ by
      rw [tikhonovMapObj_apply, tikhonovMapObj_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.id_apply]
      change (1 / 2 : ℝ) * ‖y - z‖ ^ 2 +
          lam * posScaledGlowFlow.regularizer NeuralNetwork.continuous_relu z -
          ((1 / 2 : ℝ) * ‖y - (4 / c) • y‖ ^ 2 +
            lam * posScaledGlowFlow.regularizer NeuralNetwork.continuous_relu ((4 / c) • y)) =
        (c / 8) * ‖z - (4 / c) • y‖ ^ 2
      rw [posScaledGlowFlow_regularizer, posScaledGlowFlow_regularizer,
        show ‖y - (4 / c) • y‖ ^ 2 = (1 - 4 / c) ^ 2 * ‖y‖ ^ 2 by
          rw [show y - (4 / c) • y = (1 - 4 / c) • y by rw [sub_smul, one_smul],
            norm_smul, mul_pow, Real.norm_eq_abs, sq_abs],
        show ‖(4 / c) • y‖ ^ 2 = (4 / c) ^ 2 * ‖y‖ ^ 2 by
          rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs],
        show ‖z - (4 / c) • y‖ ^ 2 = ‖z‖ ^ 2 - 2 * (4 / c) * ⟪y, z⟫_ℝ + (4 / c) ^ 2 * ‖y‖ ^ 2 by
          rw [norm_sub_sq_real, inner_smul_right, real_inner_comm z y, norm_smul, mul_pow,
            Real.norm_eq_abs, sq_abs]; ring,
        norm_sub_sq_real y z, show lam = c - 4 by dsimp only [c]; ring]
      have hcne : c ≠ 0 := h4lam.ne'; field_simp; ring
  refine ⟨fun hxMin ↦ (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp
      (show (c / 8) * ‖x - (4 / c) • y‖ ^ 2 = 0 from le_antisymm
        (by linarith [hdiff x, show tikhonovMapObj F R lam (F xStar + η) x ≤
          tikhonovMapObj F R lam (F xStar + η) ((4 / c) • y) from hxMin (mem_univ _)])
        (by positivity))).resolve_left (by linarith))))).trans h4eq, fun hxEq z _ ↦ ?_⟩
  rw [hxEq]; change tikhonovMapObj F R lam (F xStar + η) ((1 / ‖y‖) • y) ≤
    tikhonovMapObj F R lam (F xStar + η) z
  rw [← h4eq]; linarith [hdiff z, show 0 ≤ (c / 8) * ‖z - (4 / c) • y‖ ^ 2 by positivity]

/-- Non-vacuous intended-domain witness of `the_2_admissible` on `posScaledGlowFlow` and the
identity operator `ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))`, where for every
perturbation `‖η‖ < 1 / 2` the unique global minimizer exists and satisfies `R xLam = R xStar`. -/
theorem posScaledGlowFlow_the_2_admissible :
    let R := posScaledGlowFlow.regularizer NeuralNetwork.continuous_relu
    let F := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
    let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let lamChoice : EuclideanSpace ℝ (Fin 2) → ℝ := fun η ↦ 4 * (‖xStar + η‖ - 1)
    (∀ η : EuclideanSpace ℝ (Fin 2), ‖η‖ < 1 / 2 →
      ∃ xLam : EuclideanSpace ℝ (Fin 2),
        IsMinOn (tikhonovMapObj F R (lamChoice η) (F xStar + η)) Set.univ xLam ∧
          R xLam = R xStar) ∧
      IsAdmissibleStrategy F R xStar lamChoice := by
  intro R F xStar lamChoice
  have hExists : ∀ η : EuclideanSpace ℝ (Fin 2), ‖η‖ < 1 / 2 →
      ∃ xLam : EuclideanSpace ℝ (Fin 2),
        IsMinOn (tikhonovMapObj F R (lamChoice η) (F xStar + η)) Set.univ xLam ∧
          R xLam = R xStar := fun η hη ↦ by
    have hnormPos : 0 < ‖xStar + η‖ := by
      have htri := norm_sub_le (xStar + η) η
      rw [add_sub_cancel_right, posScaledGlowFlow_xStar_norm] at htri; linarith
    refine ⟨(1 / ‖xStar + η‖) • (xStar + η), (posScaledGlowFlow_id_isMinOn_iff hη _).mpr rfl, ?_⟩
    change posScaledGlowFlow.regularizer NeuralNetwork.continuous_relu
        ((1 / ‖xStar + η‖) • (xStar + η)) =
      posScaledGlowFlow.regularizer NeuralNetwork.continuous_relu xStar
    rw [posScaledGlowFlow_regularizer, posScaledGlowFlow_regularizer, norm_smul,
      Real.norm_of_nonneg (by positivity), one_div_mul_cancel hnormPos.ne', one_pow,
      posScaledGlowFlow_xStar_norm, one_pow]
  exact ⟨hExists, the_2_admissible_of_unique (by norm_num) hExists fun η hη x₁ x₂ h1 h2 ↦
    ((posScaledGlowFlow_id_isMinOn_iff hη x₁).mp h1).trans
      ((posScaledGlowFlow_id_isMinOn_iff hη x₂).mp h2).symm⟩

end ConcreteGlowParamWitness

end Papers.arxiv_2409_16564
