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
public import Papers.arxiv_2409_16564.SelectionAndMetricDefs
public import Papers.arxiv_2409_16564.WellPosedness
import Papers.arxiv_2409_16564.AdaptiveAlgorithm
import Papers.arxiv_2409_16564.ParameterAdmissibility
import Papers.arxiv_2409_16564.ParameterWitness
import TauCeti.Topology.Algebra.Module.Determinant

/-!
# Counterexamples for Parameter Selection and Adaptive Interval Statement Discrepancies

Self-contained counterexamples on genuine `GlowFlow` (`posScaledGlowFlow`) and `NormalizingFlow`
(`shearJumpFlow`) regularizers and `ClosedIntervalState` illustrating statement discrepancies in
regularizer-value matching, parameter-to-minimizer continuity, and step-0 interval contraction from
Sections 3.3 and 4.1 of Chao Wang and Alexandre H. Thiery's *Normalizing flow regularization for
photoacoustic tomography* (`arXiv:2409.16564`, compiled source `glow_3rd_clean.tex`), proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2409_16564.counterexample_cor_exist_rx_lower_boundary`,
  `Papers.arxiv_2409_16564.counterexample_cor_exist_rx_upper_boundary`: strict inequality
  `R xStar < R xLam` (when `xStar` minimizes `R`) and `R xLam < R xStar` (when `xStar + η` ties
  `R xStar`) for every `lam > 0` under `NoiseAssumptions` for the 1-step ReLU `GlowFlow`
  regularizer `posScaledGlowFlow.regularizer NeuralNetwork.continuous_relu`.
* `Papers.arxiv_2409_16564.shearJumpFlow`,
  `Papers.arxiv_2409_16564.shearJumpFlow_regularizer`,
  `Papers.arxiv_2409_16564.counterexample_the_continuous_lambda_jump`,
  `Papers.arxiv_2409_16564.counterexample_the_exist_rx_lambda_jump`: discontinuous jump of global
  minimizers across `λ = 4` on the compact box `Ω = [0, 8]²` under `NoiseAssumptions` for the
  polynomial shear flow `shearJumpFlow : NormalizingFlow 2`, where `R xLam ≠ R xStar` for every
  `lam > 0` and every minimizer `xLam ∈ Ω`.
* `Papers.arxiv_2409_16564.counterexample_alg_1_step_zero_width`: preservation of the initial
  bracket width `7` after step `0` of `closedIntervalRun` under lower-endpoint initialization
  `st₀.lam = st₀.lower` when evaluating `posScaledGlowFlow.regularizer` along exact MAP minimizers
  satisfying the bracket assumption `R (xLam st₀.upper) ≤ C ≤ R (xLam st₀.lower)`.

## Source correspondence

* `sec:3.3`, `as:noise-assumption`, `cor:exist-rx` (lines 663–680), `the:continuous-lambda`
  (lines 685–763), and `the:exist-rx-lambda` (lines 766–809) of `glow_3rd_clean.tex`
  (`arXiv:2409.16564`).
* `sec:4.1`, `alg:1` Remark and `eq:l0-u0` (lines 853–858) of `glow_3rd_clean.tex`
  (`arXiv:2409.16564`).

## Formalization notes

Each theorem formalizes a compiled-source statement discrepancy documented in
`Papers/arxiv_2409_16564/README.md` (`## Formalization Notes`) on genuine `GlowFlow` and
`NormalizingFlow` regularizers under the standing assumptions of the paper: boundary equality cases
in `NoiseAssumptions` prevent an intermediate parameter `λ > 0` with `R x_λ = R xStar`,
non-uniqueness of minimizers produces discontinuous argmin jumps skipping `R xStar` on compact
hypercubes `Ω = [0, M]^{D_x}`, and lower-endpoint initialization in `closedIntervalRun` begins
geometric width contraction at step `1` rather than step `0`.
-/

public section

namespace Papers.arxiv_2409_16564

open Filter InnerProductSpace Metric Set
open scoped ContDiff Real Topology

/-! ### Private Helpers -/

private lemma noiseAssumptions_id {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {R : E → ℝ} {xStar η : E} {m : ℝ} (hm : 0 < m) (hR_lb : ∀ x : E, m ≤ R x)
    (hR_le : R xStar ≤ R (xStar + η)) :
    NoiseAssumptions (ContinuousLinearMap.id ℝ E) R xStar η := by
  rw [noiseAssumptions_def]
  refine ⟨fun hη hmem ↦ ?_, ⟨m, hm, hR_lb⟩, fun xEta hxEta ↦ ?_⟩
  · rw [ContinuousLinearMap.coe_id, LinearMap.range_id] at hmem
    simp only [Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at hmem
    exact hη hmem
  · have hle : ‖xEta - (xStar + η)‖ ^ 2 ≤ ‖(xStar + η) - (xStar + η)‖ ^ 2 :=
      hxEta (mem_univ (xStar + η))
    rw [sub_self, norm_zero, zero_pow two_ne_zero] at hle
    have hsq : ‖xEta - (xStar + η)‖ ^ 2 = 0 := le_antisymm hle (sq_nonneg _)
    have hxEq : xEta = xStar + η := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
    rwa [hxEq]

private noncomputable def coordCLM (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).toContinuousLinearMap

private lemma coordCLM_apply (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    coordCLM i x = x i := rfl

private lemma contDiff_coord {n : ℕ∞ω} (i : Fin 2) :
    ContDiff ℝ n (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) :=
  (coordCLM i).contDiff

private lemma hasFDerivAt_coord (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y i) (coordCLM i) x :=
  (coordCLM i).hasFDerivAt

private lemma contDiff_fin2_of_coords {n : ℕ∞ω} {g₀ g₁ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg₀ : ContDiff ℝ n g₀) (hg₁ : ContDiff ℝ n g₁) :
    ContDiff ℝ n (fun x : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 ![g₀ x, g₁ x]) := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)
  have hpi : ContDiff ℝ n (fun x : EuclideanSpace ℝ (Fin 2) ↦ (![g₀ x, g₁ x] : Fin 2 → ℝ)) := by
    refine contDiff_pi.mpr fun i ↦ ?_
    fin_cases i
    · simpa using hg₀
    · simpa using hg₁
  exact e.symm.contDiff.comp hpi

private lemma det_fderiv_fin2 {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {g₀ g₁ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {L₀ L₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hf : ∀ y, f y = WithLp.toLp 2 ![g₀ y, g₁ y])
    (hg₀ : HasFDerivAt g₀ L₀ x) (hg₁ : HasFDerivAt g₁ L₁ x) :
    (fderiv ℝ f x).det =
      L₀ (EuclideanSpace.single 0 1) * L₁ (EuclideanSpace.single 1 1) -
        L₀ (EuclideanSpace.single 1 1) * L₁ (EuclideanSpace.single 0 1) := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hfeq : f = fun y ↦ g₀ y • e₀ + g₁ y • e₁ := funext fun y ↦ by
    rw [hf y]
    ext i
    fin_cases i <;> simp [e₀, e₁, EuclideanSpace.single]
  have hfd : HasFDerivAt f (L₀.smulRight e₀ + L₁.smulRight e₁) x := by
    rw [hfeq]; exact (hg₀.smul_const e₀).add (hg₁.smul_const e₁)
  rw [hfd.fderiv, ContinuousLinearMap.det, ← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  have hb0 : b 0 = e₀ := by
    simp [b, e₀, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  have hb1 : b 1 = e₁ := by
    simp [b, e₁, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  have hrepr : ∀ (v : EuclideanSpace ℝ (Fin 2)) (i : Fin 2), (b.repr v) i = v i := fun v i ↦ by
    simp [b, OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
  simp only [LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe, hrepr, hb0, hb1,
    add_apply, ContinuousLinearMap.smulRight_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  simp [e₀, e₁, EuclideanSpace.single]

/-! ### 1. Boundary Counterexamples for Regularizer Value Matching (`posScaledGlowFlow`) -/

/-- Even under `NoiseAssumptions` on the genuine 1-step ReLU `GlowFlow` regularizer
`R = posScaledGlowFlow.regularizer NeuralNetwork.continuous_relu`, `R xStar < R xLam` holds for
every `lam > 0` and every minimizer `xLam` when `xStar = 0` already attains the global minimum of
`R`. -/
theorem counterexample_cor_exist_rx_lower_boundary :
    let F := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
    let R : EuclideanSpace ℝ (Fin 2) → ℝ :=
      posScaledGlowFlow.regularizer NeuralNetwork.continuous_relu
    let xStar : EuclideanSpace ℝ (Fin 2) := 0
    let η : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    Continuous R ∧ IsCoercive R ∧ 0 < 2 * Real.log 2 ∧ (∀ x, 2 * Real.log 2 ≤ R x) ∧
      NoiseAssumptions F R xStar η ∧
      ∀ lam : ℝ, 0 < lam → ∀ xLam : EuclideanSpace ℝ (Fin 2),
        IsMinOn (tikhonovMapObj F R lam (F xStar + η)) Set.univ xLam → R xStar < R xLam := by
  intro F R xStar η
  have hlog2 : 0 < 2 * Real.log 2 := mul_pos two_pos (Real.log_pos one_lt_two)
  have hRxStar : R xStar = 2 * Real.log 2 := by
    change posScaledGlowFlow.regularizer NeuralNetwork.continuous_relu 0 = 2 * Real.log 2
    rw [posScaledGlowFlow_regularizer, norm_zero, zero_pow two_ne_zero, mul_zero, zero_add]
  have hnoise : NoiseAssumptions F R xStar η :=
    noiseAssumptions_id hlog2 posScaledGlowFlow_regularizer_ge
      (by rw [hRxStar]; exact posScaledGlowFlow_regularizer_ge (xStar + η))
  refine ⟨continuous_posScaledGlowFlow_regularizer, isCoercive_posScaledGlowFlow_regularizer,
    hlog2, posScaledGlowFlow_regularizer_ge, hnoise, fun lam hlam xLam hxLam ↦ ?_⟩
  by_contra hle
  have hle' : R xLam ≤ 2 * Real.log 2 := by linarith [not_lt.mp hle]
  have hnorm_sq : ‖xLam‖ ^ 2 ≤ 0 := by
    change posScaledGlowFlow.regularizer NeuralNetwork.continuous_relu xLam ≤ 2 * Real.log 2 at hle'
    rw [posScaledGlowFlow_regularizer] at hle'
    linarith
  have hx0 : xLam = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hnorm_sq (sq_nonneg _)))
  let z : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![4 / (4 + lam), 0]
  have hz_min : tikhonovMapObj F R lam (F xStar + η) xLam ≤
      tikhonovMapObj F R lam (F xStar + η) z := hxLam (mem_univ z)
  rw [tikhonovMapObj_apply, tikhonovMapObj_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.id_apply] at hz_min
  change (1 / 2 : ℝ) * ‖F xStar + η - xLam‖ ^ 2 +
      lam * posScaledGlowFlow.regularizer NeuralNetwork.continuous_relu xLam ≤
    (1 / 2 : ℝ) * ‖F xStar + η - z‖ ^ 2 +
      lam * posScaledGlowFlow.regularizer NeuralNetwork.continuous_relu z at hz_min
  rw [posScaledGlowFlow_regularizer, posScaledGlowFlow_regularizer, map_zero, zero_add, hx0,
    sub_zero, norm_zero] at hz_min
  have hη_sq : ‖η‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [η]
  have hz_sub_sq : ‖η - z‖ ^ 2 = (1 - 4 / (4 + lam)) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [η, z]
  have hz_sq : ‖z‖ ^ 2 = (4 / (4 + lam)) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [z]
  rw [hη_sq, hz_sub_sq, hz_sq] at hz_min
  have hpos : (0 : ℝ) < 4 + lam := by linarith
  have hdiff : ((1 / 2 : ℝ) * 1 + lam * ((1 / 8 : ℝ) * 0 ^ 2 + 2 * Real.log 2)) -
      ((1 / 2 : ℝ) * (1 - 4 / (4 + lam)) ^ 2 +
        lam * ((1 / 8 : ℝ) * (4 / (4 + lam)) ^ 2 + 2 * Real.log 2)) =
      2 / (4 + lam) := by
    field_simp [hpos.ne']
    ring
  have hstrict : 0 < 2 / (4 + lam) := by positivity
  linarith

/-- Even under `NoiseAssumptions` on the genuine 1-step ReLU `GlowFlow` regularizer
`R = posScaledGlowFlow.regularizer NeuralNetwork.continuous_relu`, `R xLam < R xStar` holds for
every `lam > 0` and every minimizer `xLam` when the unregularized minimizer `xStar + η = ![-1, 0]`
attains the exact value `R xStar`. -/
theorem counterexample_cor_exist_rx_upper_boundary :
    let F := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
    let R : EuclideanSpace ℝ (Fin 2) → ℝ :=
      posScaledGlowFlow.regularizer NeuralNetwork.continuous_relu
    let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let η : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-2, 0]
    Continuous R ∧ IsCoercive R ∧ 0 < 2 * Real.log 2 ∧ (∀ x, 2 * Real.log 2 ≤ R x) ∧
      NoiseAssumptions F R xStar η ∧
      ∀ lam : ℝ, 0 < lam → ∀ xLam : EuclideanSpace ℝ (Fin 2),
        IsMinOn (tikhonovMapObj F R lam (F xStar + η)) Set.univ xLam → R xLam < R xStar := by
  intro F R xStar η
  have hlog2 : 0 < 2 * Real.log 2 := mul_pos two_pos (Real.log_pos one_lt_two)
  have hRxStar : R xStar = 1 / 8 + 2 * Real.log 2 := by
    change posScaledGlowFlow.regularizer NeuralNetwork.continuous_relu xStar =
      1 / 8 + 2 * Real.log 2
    rw [posScaledGlowFlow_regularizer, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    norm_num [xStar]
  have hy_eq : xStar + η = WithLp.toLp 2 ![-1, 0] := by
    ext i; fin_cases i <;> norm_num [xStar, η]
  have hReta : R (xStar + η) = 1 / 8 + 2 * Real.log 2 := by
    change posScaledGlowFlow.regularizer NeuralNetwork.continuous_relu (xStar + η) =
      1 / 8 + 2 * Real.log 2
    rw [hy_eq, posScaledGlowFlow_regularizer, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    norm_num
  have hnoise : NoiseAssumptions F R xStar η :=
    noiseAssumptions_id hlog2 posScaledGlowFlow_regularizer_ge (by rw [hRxStar, hReta])
  refine ⟨continuous_posScaledGlowFlow_regularizer, isCoercive_posScaledGlowFlow_regularizer,
    hlog2, posScaledGlowFlow_regularizer_ge, hnoise, fun lam hlam xLam hxLam ↦ ?_⟩
  by_contra hle
  have hle' : 1 / 8 + 2 * Real.log 2 ≤ R xLam := by linarith [not_lt.mp hle]
  let z : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-4 / (4 + lam), 0]
  have hz_min : tikhonovMapObj F R lam (F xStar + η) xLam ≤
      tikhonovMapObj F R lam (F xStar + η) z := hxLam (mem_univ z)
  rw [tikhonovMapObj_apply, tikhonovMapObj_apply] at hz_min
  have hobj_ge : lam * (1 / 8 + 2 * Real.log 2) ≤
      (1 / 2 : ℝ) * ‖F xStar + η - F xLam‖ ^ 2 + lam * R xLam := by
    have hmis : 0 ≤ (1 / 2 : ℝ) * ‖F xStar + η - F xLam‖ ^ 2 := by positivity
    nlinarith
  have hFx : F xStar + η = WithLp.toLp 2 ![-1, 0] := hy_eq
  have hz_sub_sq : ‖F xStar + η - F z‖ ^ 2 = (-1 - (-4 / (4 + lam))) ^ 2 := by
    rw [hFx, ContinuousLinearMap.id_apply, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [z]
  have hRz : R z = (1 / 8 : ℝ) * (-4 / (4 + lam)) ^ 2 + 2 * Real.log 2 := by
    change posScaledGlowFlow.regularizer NeuralNetwork.continuous_relu z = _
    rw [posScaledGlowFlow_regularizer, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [z]
  rw [hz_sub_sq, hRz] at hz_min
  have hpos : (0 : ℝ) < 4 + lam := by linarith
  have hdiff : lam * (1 / 8 + 2 * Real.log 2) -
      ((1 / 2 : ℝ) * (-1 - (-4 / (4 + lam))) ^ 2 +
        lam * ((1 / 8 : ℝ) * (-4 / (4 + lam)) ^ 2 + 2 * Real.log 2)) =
      lam ^ 2 / (8 * (4 + lam)) := by
    field_simp [hpos.ne']
    ring
  have hstrict : 0 < lam ^ 2 / (8 * (4 + lam)) := by positivity
  linarith

/-! ### 2. Discontinuous Argmin Jump on a Compact Hypercube (`shearJumpFlow`) -/

private lemma contDiff_shearJump_toFun :
    ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦
      WithLp.toLp 2 ![(1 / 2 : ℝ) * (x 0 - 3),
        (1 / 2 : ℝ) * (x 1 - 4 - (2 * (x 0 - 2) ^ 2 - 3))]) :=
  contDiff_fin2_of_coords
    (contDiff_const.mul ((contDiff_coord 0).sub contDiff_const))
    (contDiff_const.mul (((contDiff_coord 1).sub contDiff_const).sub
      ((contDiff_const.mul (((contDiff_coord 0).sub contDiff_const).pow 2)).sub
        contDiff_const)))

private lemma contDiff_shearJump_invFun :
    ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin 2) ↦
      WithLp.toLp 2 ![2 * z 0 + 3, 2 * z 1 + 4 + (2 * (2 * z 0 + 1) ^ 2 - 3)]) :=
  contDiff_fin2_of_coords
    ((contDiff_const.mul (contDiff_coord 0)).add contDiff_const)
    (((contDiff_const.mul (contDiff_coord 1)).add contDiff_const).add
      ((contDiff_const.mul
        (((contDiff_const.mul (contDiff_coord 0)).add contDiff_const).pow 2)).sub
        contDiff_const))

/-- Polynomial shear normalizing flow on `ℝ²`:
`(x₀, x₁) ↦ ((1 / 2)(x₀ - 3), (1 / 2)(x₁ - 4 - (2(x₀ - 2)² - 3)))`, whose Jacobian determinant
equals `1 / 4` everywhere and whose regularizer exhibits a tie-breaking argmin jump at `λ = 4`
inside the nonnegative hypercube `Ω = [0, 8]²`. -/
noncomputable def shearJumpFlow : NormalizingFlow 2 where
  normMap :=
    { toFun := fun x ↦
        WithLp.toLp 2 ![(1 / 2 : ℝ) * (x 0 - 3),
          (1 / 2 : ℝ) * (x 1 - 4 - (2 * (x 0 - 2) ^ 2 - 3))]
      invFun := fun z ↦
        WithLp.toLp 2 ![2 * z 0 + 3, 2 * z 1 + 4 + (2 * (2 * z 0 + 1) ^ 2 - 3)]
      left_inv := by
        intro x
        ext i
        fin_cases i
        · dsimp
          ring
        · dsimp
          ring
      right_inv := by
        intro z
        ext i
        fin_cases i
        · dsimp
          ring
        · dsimp
          ring
      continuous_toFun := by exact contDiff_shearJump_toFun.continuous
      continuous_invFun := by exact contDiff_shearJump_invFun.continuous
      contDiff_toFun := by exact contDiff_shearJump_toFun
      contDiff_invFun := by exact contDiff_shearJump_invFun }

private lemma shearJumpFlow_apply (x : EuclideanSpace ℝ (Fin 2)) :
    shearJumpFlow.normMap x =
      WithLp.toLp 2 ![(1 / 2 : ℝ) * (x 0 - 3),
        (1 / 2 : ℝ) * (x 1 - 4 - (2 * (x 0 - 2) ^ 2 - 3))] := rfl

/-- Exact closed-form regularizer of `shearJumpFlow`:
`(1 / 8) * ((x 0 - 3) ^ 2 + (x 1 - 4 - (2 * (x 0 - 2) ^ 2 - 3)) ^ 2) + 2 * Real.log 2`. -/
theorem shearJumpFlow_regularizer (x : EuclideanSpace ℝ (Fin 2)) :
    shearJumpFlow.regularizer x =
      (1 / 8 : ℝ) * ((x 0 - 3) ^ 2 + (x 1 - 4 - (2 * (x 0 - 2) ^ 2 - 3)) ^ 2) +
        2 * Real.log 2 := by
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := coordCLM 0
  have hg₀ : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * (y 0 - 3))
      ((1 / 2 : ℝ) • p₀) x :=
    ((hasFDerivAt_coord 0 x).sub_const 3).const_mul (1 / 2 : ℝ)
  have hpoly : HasDerivAt (fun t : ℝ ↦ 2 * (t - 2) ^ 2 - 3) (4 * (x 0 - 2)) (x 0) := by
    have h : HasDerivAt (fun t : ℝ ↦ 2 * (t - 2) ^ 2 - 3)
        (2 * (2 * (x 0 - 2) ^ (2 - 1) * 1)) (x 0) :=
      ((((hasDerivAt_id (x 0)).sub_const 2).pow 2).const_mul 2).sub_const 3
    convert h using 1; ring
  have hsub := HasDerivAt.comp_hasFDerivAt x hpoly (hasFDerivAt_coord 0 x)
  have hg₁ : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * (y 1 - 4 - (2 * (y 0 - 2) ^ 2 - 3))) _ x :=
    (((hasFDerivAt_coord 1 x).sub_const 4).sub hsub).const_mul (1 / 2 : ℝ)
  have hdet : (fderiv ℝ shearJumpFlow.normMap x).det = 1 / 4 := by
    rw [det_fderiv_fin2 shearJumpFlow_apply hg₀ hg₁]
    trans (2⁻¹ * 2⁻¹ : ℝ)
    · simp [p₀, coordCLM_apply, EuclideanSpace.single]
    · norm_num
  have hlog : shearJumpFlow.logDet x = -2 * Real.log 2 := by
    rw [NormalizingFlow.logDet_def, hdet, abs_of_pos (by norm_num),
      show (1 / 4 : ℝ) = (2 ^ 2)⁻¹ by norm_num, Real.log_inv, Real.log_pow]
    ring
  rw [NormalizingFlow.regularizer_def, hlog]
  have hnorm : ‖shearJumpFlow.normMap x‖ ^ 2 =
      ((1 / 2 : ℝ) * (x 0 - 3)) ^ 2 +
        ((1 / 2 : ℝ) * (x 1 - 4 - (2 * (x 0 - 2) ^ 2 - 3))) ^ 2 := by
    rw [shearJumpFlow_apply, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp
  rw [hnorm]
  ring

private lemma continuous_shearJumpFlow_regularizer : Continuous shearJumpFlow.regularizer := by
  rw [funext shearJumpFlow_regularizer]
  have h0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 := PiLp.continuous_apply 2 _ 0
  have h1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 := PiLp.continuous_apply 2 _ 1
  exact (continuous_const.mul
    (((h0.sub continuous_const).pow 2).add
      (((h1.sub continuous_const).sub
        ((continuous_const.mul ((h0.sub continuous_const).pow 2)).sub
          continuous_const)).pow 2))).add continuous_const

private lemma isCoercive_shearJumpFlow_regularizer : IsCoercive shearJumpFlow.regularizer := by
  rw [isCoercive_iff_tendsto_norm]
  intro M
  let B : ℝ := max M 0 + 1
  have hB : 1 ≤ B := by dsimp [B]; linarith [le_max_right M 0]
  let C₀ : ℝ := 3 + 8 * B
  let C₁ : ℝ := 4 + 2 * (C₀ + 2) ^ 2 + 3 + 8 * B
  refine ⟨C₀ + C₁ + 1, fun x hx ↦ ?_⟩
  by_contra hlt
  have hRx : shearJumpFlow.regularizer x < B := by
    have hMB : M < B := by dsimp [B]; linarith [le_max_left M 0]
    linarith
  rw [shearJumpFlow_regularizer] at hRx
  have hlog_nn : 0 ≤ 2 * Real.log 2 := by positivity
  have hsq0 : (x 0 - 3) ^ 2 ≤ (8 * B) ^ 2 := by
    have h1 : (x 0 - 3) ^ 2 ≤ 8 * B := by
      nlinarith [sq_nonneg (x 1 - 4 - (2 * (x 0 - 2) ^ 2 - 3))]
    nlinarith
  have habs0 : |x 0 - 3| ≤ 8 * B :=
    (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp (by rwa [sq_abs])
  have hx0_le : |x 0| ≤ C₀ := by
    dsimp [C₀]
    linarith [abs_sub_abs_le_abs_sub (x 0) 3, show |(3 : ℝ)| = 3 by norm_num]
  have hsq1 : (x 1 - 4 - (2 * (x 0 - 2) ^ 2 - 3)) ^ 2 ≤ (8 * B) ^ 2 := by
    have h1 : (x 1 - 4 - (2 * (x 0 - 2) ^ 2 - 3)) ^ 2 ≤ 8 * B := by
      nlinarith [sq_nonneg (x 0 - 3)]
    nlinarith
  have habs1 : |x 1 - 4 - (2 * (x 0 - 2) ^ 2 - 3)| ≤ 8 * B :=
    (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp (by rwa [sq_abs])
  have hx0_sub2 : (x 0 - 2) ^ 2 ≤ (C₀ + 2) ^ 2 := by
    obtain ⟨hl, hu⟩ := abs_le.mp hx0_le
    nlinarith
  have hx1_le : |x 1| ≤ C₁ := by
    obtain ⟨hl, hu⟩ := abs_le.mp habs1
    exact abs_le.mpr ⟨by dsimp [C₁]; nlinarith [sq_nonneg (x 0 - 2)],
      by dsimp [C₁]; nlinarith⟩
  have hC0_nn : 0 ≤ C₀ := (abs_nonneg _).trans hx0_le
  have hC1_nn : 0 ≤ C₁ := (abs_nonneg _).trans hx1_le
  have hnorm_sq : ‖x‖ ^ 2 ≤ (C₀ + C₁) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, ← sq_abs (x 0), ← sq_abs (x 1)]
    have h0_sq : |x 0| ^ 2 ≤ C₀ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hx0_le 2
    have h1_sq : |x 1| ^ 2 ≤ C₁ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hx1_le 2
    nlinarith
  have hC_nn : 0 ≤ C₀ + C₁ := add_nonneg hC0_nn hC1_nn
  have hnorm_le : ‖x‖ ≤ C₀ + C₁ := (sq_le_sq₀ (norm_nonneg x) hC_nn).mp hnorm_sq
  linarith

private lemma shearJumpFlow_regularizer_ge (x : EuclideanSpace ℝ (Fin 2)) :
    2 * Real.log 2 ≤ shearJumpFlow.regularizer x := by
  rw [shearJumpFlow_regularizer]
  nlinarith [sq_nonneg (x 0 - 3), sq_nonneg (x 1 - 4 - (2 * (x 0 - 2) ^ 2 - 3))]

private lemma isCompact_box_eight :
    IsCompact {x : EuclideanSpace ℝ (Fin 2) | ∀ i, x i ∈ Set.Icc (0 : ℝ) 8} := by
  let e := PiLp.homeomorph 2 (fun _ : Fin 2 ↦ ℝ)
  have heq : {x : EuclideanSpace ℝ (Fin 2) | ∀ i, x i ∈ Set.Icc (0 : ℝ) 8} =
      e.symm '' (Set.univ.pi fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 8) := by
    ext x
    constructor
    · intro hx
      exact ⟨e x, fun i _ ↦ hx i, e.symm_apply_apply x⟩
    · rintro ⟨y, hy, rfl⟩ i
      exact hy i trivial
  rw [heq]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image e.symm.continuous

private lemma shearJumpObj_four_eq (x : EuclideanSpace ℝ (Fin 2)) :
    tikhonovMapObj (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
        shearJumpFlow.regularizer 4 (WithLp.toLp 2 ![1, 4]) x =
      ((x 0 - 2) ^ 2 - 1) ^ 2 + (x 1 - 4 - ((x 0 - 2) ^ 2 - 3 / 2)) ^ 2 +
        9 / 4 + 8 * Real.log 2 := by
  rw [tikhonovMapObj_apply, ContinuousLinearMap.id_apply, shearJumpFlow_regularizer,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  ring

private lemma shearJump_setup :
    let F := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := {x | ∀ i, x i ∈ Set.Icc 0 8}
    let R := shearJumpFlow.regularizer
    let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 1]
    let η : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 3]
    let xBar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 3]
    let xMinus : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 7 / 2]
    let xPlus : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 7 / 2]
    F xStar + η = WithLp.toLp 2 ![1, 4] ∧
      xStar ∈ Ω ∧ xBar ∈ Ω ∧ F xStar + η ∈ Ω ∧ xMinus ∈ Ω ∧ xPlus ∈ Ω ∧
      IsMinOn R Set.univ xBar ∧
      R xBar = 2 * Real.log 2 ∧
      R xPlus = 1 / 32 + 2 * Real.log 2 ∧
      R xStar = 4 / 32 + 2 * Real.log 2 ∧
      R xMinus = 17 / 32 + 2 * Real.log 2 ∧
      R (F xStar + η) = 20 / 32 + 2 * Real.log 2 ∧
      NoiseAssumptions F R xStar η := by
  intro F Ω R xStar η xBar xMinus xPlus
  have hy : F xStar + η = WithLp.toLp 2 ![1, 4] := by
    ext i
    fin_cases i
    · dsimp [F, xStar, η]
      norm_num
    · dsimp [F, xStar, η]
      norm_num
  have hmem_xStar : xStar ∈ Ω := fun i ↦ by fin_cases i <;> · dsimp [xStar]; norm_num
  have hmem_xBar : xBar ∈ Ω := fun i ↦ by fin_cases i <;> · dsimp [xBar]; norm_num
  have hmem_y : F xStar + η ∈ Ω := by
    rw [hy]
    intro i
    fin_cases i
    · dsimp
      norm_num
    · dsimp
      norm_num
  have hmem_xMinus : xMinus ∈ Ω := fun i ↦ by fin_cases i <;> · dsimp [xMinus]; norm_num
  have hmem_xPlus : xPlus ∈ Ω := fun i ↦ by fin_cases i <;> · dsimp [xPlus]; norm_num
  have hRxBar : R xBar = 2 * Real.log 2 := by
    dsimp [R]; rw [shearJumpFlow_regularizer]; norm_num [xBar]
  have hRxPlus : R xPlus = 1 / 32 + 2 * Real.log 2 := by
    dsimp [R]; rw [shearJumpFlow_regularizer]; norm_num [xPlus]
  have hRxStar : R xStar = 4 / 32 + 2 * Real.log 2 := by
    dsimp [R]; rw [shearJumpFlow_regularizer]; norm_num [xStar]
  have hRxMinus : R xMinus = 17 / 32 + 2 * Real.log 2 := by
    dsimp [R]; rw [shearJumpFlow_regularizer]; norm_num [xMinus]
  have hRy : R (F xStar + η) = 20 / 32 + 2 * Real.log 2 := by
    rw [hy]
    dsimp [R]
    rw [shearJumpFlow_regularizer]
    norm_num
  have hmin_xBar : IsMinOn R Set.univ xBar := fun z _ ↦ by
    change R xBar ≤ R z
    rw [hRxBar]
    exact shearJumpFlow_regularizer_ge z
  have hlog2 : 0 < 2 * Real.log 2 := mul_pos two_pos (Real.log_pos one_lt_two)
  have hnoise : NoiseAssumptions F R xStar η :=
    noiseAssumptions_id hlog2 shearJumpFlow_regularizer_ge
      (by
        change R xStar ≤ R (F xStar + η)
        linarith [hRxStar, hRy])
  exact ⟨hy, hmem_xStar, hmem_xBar, hmem_y, hmem_xMinus, hmem_xPlus, hmin_xBar,
    hRxBar, hRxPlus, hRxStar, hRxMinus, hRy, hnoise⟩

/-- On the compact hypercube `Ω = [0, 8]²` for the polynomial shear normalizing flow
`R = shearJumpFlow.regularizer`, at `λ = 4` both `xMinus = ![1, 7 / 2]` and
`xPlus = ![3, 7 / 2]` minimize `tikhonovMapObj id R 4 (F xStar + η)` on `Ω`, whereas for every
`lamBar > 4` every minimizer `xBarLam ∈ Ω` satisfies `5 / 2 ≤ xBarLam 0` and
`3 / 2 ≤ ‖xBarLam - xMinus‖`. -/
theorem counterexample_the_continuous_lambda_jump :
    let F := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := {x | ∀ i, x i ∈ Set.Icc 0 8}
    let R : EuclideanSpace ℝ (Fin 2) → ℝ := shearJumpFlow.regularizer
    let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 1]
    let η : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 3]
    let xBar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 3]
    let xMinus : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 7 / 2]
    let xPlus : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 7 / 2]
    Continuous R ∧ IsCoercive R ∧ IsCompact Ω ∧ 0 < 2 * Real.log 2 ∧
      (∀ x, 2 * Real.log 2 ≤ R x) ∧ NoiseAssumptions F R xStar η ∧
      xStar ∈ Ω ∧ xBar ∈ Ω ∧ IsMinOn R Set.univ xBar ∧ F xStar + η ∈ Ω ∧
      xMinus ∈ Ω ∧ xPlus ∈ Ω ∧
      R xBar < R xStar ∧ R xStar < R (F xStar + η) ∧
      IsMinOn (tikhonovMapObj F R 4 (F xStar + η)) Ω xMinus ∧
      IsMinOn (tikhonovMapObj F R 4 (F xStar + η)) Ω xPlus ∧
      ∀ lamBar : ℝ, 4 < lamBar → ∀ xBarLam ∈ Ω,
        IsMinOn (tikhonovMapObj F R lamBar (F xStar + η)) Ω xBarLam →
          5 / 2 ≤ xBarLam 0 ∧ 3 / 2 ≤ ‖xBarLam - xMinus‖ := by
  intro F Ω R xStar η xBar xMinus xPlus
  obtain ⟨hy, hxStarΩ, hxBarΩ, hyΩ, hxMinusΩ, hxPlusΩ, hminBar,
    hRxBar, hRxPlus, hRxStar, hRxMinus, hRy, hnoise⟩ := shearJump_setup
  have hlog2 : 0 < 2 * Real.log 2 := mul_pos two_pos (Real.log_pos one_lt_two)
  have hminMinus : IsMinOn (tikhonovMapObj F R 4 (F xStar + η)) Ω xMinus := fun z _ ↦ by
    change tikhonovMapObj F R 4 (F xStar + η) xMinus ≤ tikhonovMapObj F R 4 (F xStar + η) z
    rw [hy, shearJumpObj_four_eq, shearJumpObj_four_eq]
    have hm0 : xMinus 0 = 1 := rfl
    have hm1 : xMinus 1 = 7 / 2 := rfl
    rw [hm0, hm1]
    nlinarith [sq_nonneg ((z 0 - 2) ^ 2 - 1), sq_nonneg (z 1 - 4 - ((z 0 - 2) ^ 2 - 3 / 2))]
  have hminPlus : IsMinOn (tikhonovMapObj F R 4 (F xStar + η)) Ω xPlus := fun z _ ↦ by
    change tikhonovMapObj F R 4 (F xStar + η) xPlus ≤ tikhonovMapObj F R 4 (F xStar + η) z
    rw [hy, shearJumpObj_four_eq, shearJumpObj_four_eq]
    have hp0 : xPlus 0 = 3 := rfl
    have hp1 : xPlus 1 = 7 / 2 := rfl
    rw [hp0, hp1]
    nlinarith [sq_nonneg ((z 0 - 2) ^ 2 - 1), sq_nonneg (z 1 - 4 - ((z 0 - 2) ^ 2 - 3 / 2))]
  have hjump : ∀ lamBar : ℝ, 4 < lamBar → ∀ xBarLam ∈ Ω,
      IsMinOn (tikhonovMapObj F R lamBar (F xStar + η)) Ω xBarLam →
        5 / 2 ≤ xBarLam 0 ∧ 3 / 2 ≤ ‖xBarLam - xMinus‖ := by
    intro lamBar hlam xBarLam hxBarLamΩ hminLam
    have hRle : R xBarLam ≤ R xPlus :=
      (thm_monotonicity_of_R_step_on (by norm_num : (0 : ℝ) < 4) hlam hxPlusΩ hxBarLamΩ
        hminPlus hminLam).1
    have hsq0 : (xBarLam 0 - 3) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      have hRx : R xBarLam =
          (1 / 8 : ℝ) * ((xBarLam 0 - 3) ^ 2 +
            (xBarLam 1 - 4 - (2 * (xBarLam 0 - 2) ^ 2 - 3)) ^ 2) + 2 * Real.log 2 :=
        shearJumpFlow_regularizer xBarLam
      rw [hRx] at hRle
      dsimp only [R, xPlus] at hRle
      rw [hRxPlus] at hRle
      nlinarith [sq_nonneg (xBarLam 1 - 4 - (2 * (xBarLam 0 - 2) ^ 2 - 3))]
    have habs0 : |xBarLam 0 - 3| ≤ 1 / 2 :=
      (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp (by rwa [sq_abs])
    have hx0_ge : 5 / 2 ≤ xBarLam 0 := by linarith [(abs_le.mp habs0).1]
    refine ⟨hx0_ge, ?_⟩
    have hnorm_sq : (3 / 2 : ℝ) ^ 2 ≤ ‖xBarLam - xMinus‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      have hm0 : xMinus 0 = 1 := rfl
      simp only [PiLp.sub_apply, hm0]
      nlinarith [sq_nonneg (xBarLam 1 - xMinus 1)]
    exact (sq_le_sq₀ (by norm_num) (norm_nonneg _)).mp hnorm_sq
  exact ⟨continuous_shearJumpFlow_regularizer, isCoercive_shearJumpFlow_regularizer,
    isCompact_box_eight, hlog2, shearJumpFlow_regularizer_ge, hnoise, hxStarΩ, hxBarΩ, hminBar,
    hyΩ, hxMinusΩ, hxPlusΩ, by linarith [hRxBar, hRxStar], by linarith [hRxStar, hRy],
    hminMinus, hminPlus, hjump⟩

/-- With the compact hypercube `Ω = [0, 8]²` and genuine normalizing-flow regularizer
`R = shearJumpFlow.regularizer` satisfying `NoiseAssumptions`, for every `lam > 0` and every
minimizer `xLam ∈ Ω` of `tikhonovMapObj F R lam (F xStar + η)` on `Ω`, `R xLam ≠ R xStar`. -/
theorem counterexample_the_exist_rx_lambda_jump :
    let F := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := {x | ∀ i, x i ∈ Set.Icc 0 8}
    let R : EuclideanSpace ℝ (Fin 2) → ℝ := shearJumpFlow.regularizer
    let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 1]
    let η : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 3]
    let xBar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 3]
    Continuous R ∧ IsCoercive R ∧ IsCompact Ω ∧ 0 < 2 * Real.log 2 ∧
      (∀ x, 2 * Real.log 2 ≤ R x) ∧ NoiseAssumptions F R xStar η ∧
      xStar ∈ Ω ∧ xBar ∈ Ω ∧ IsMinOn R Set.univ xBar ∧ F xStar + η ∈ Ω ∧
      ∀ lam : ℝ, 0 < lam → ∀ xLam ∈ Ω,
        IsMinOn (tikhonovMapObj F R lam (F xStar + η)) Ω xLam → R xLam ≠ R xStar := by
  intro F Ω R xStar η xBar
  obtain ⟨hy, hxStarΩ, hxBarΩ, hyΩ, hxMinusΩ, hxPlusΩ, hminBar,
    _, hRxPlus, hRxStar, hRxMinus, _, hnoise⟩ := shearJump_setup
  have hcont := counterexample_the_continuous_lambda_jump
  have hminMinus := hcont.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hminPlus := hcont.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlog2 : 0 < 2 * Real.log 2 := mul_pos two_pos (Real.log_pos one_lt_two)
  refine ⟨continuous_shearJumpFlow_regularizer, isCoercive_shearJumpFlow_regularizer,
    isCompact_box_eight, hlog2, shearJumpFlow_regularizer_ge, hnoise, hxStarΩ, hxBarΩ, hminBar,
    hyΩ, fun lam hlam xLam hxLamΩ hmin ↦ ?_⟩
  rcases lt_trichotomy lam 4 with hlt | rfl | hgt
  · have hge :=
      (thm_monotonicity_of_R_step_on hlam hlt hxLamΩ hxMinusΩ hmin hminMinus).1
    linarith [hRxMinus, hRxStar]
  · have hcmp : tikhonovMapObj F R 4 (F xStar + η) xLam ≤
        tikhonovMapObj F R 4 (F xStar + η) (WithLp.toLp 2 ![1, 7 / 2]) := hmin hxMinusΩ
    rw [hy, shearJumpObj_four_eq, shearJumpObj_four_eq] at hcmp
    have hm0 : (WithLp.toLp 2 ![1, 7 / 2] : EuclideanSpace ℝ (Fin 2)) 0 = 1 := rfl
    have hm1 : (WithLp.toLp 2 ![1, 7 / 2] : EuclideanSpace ℝ (Fin 2)) 1 = 7 / 2 := rfl
    rw [hm0, hm1] at hcmp
    have hsq1 : ((xLam 0 - 2) ^ 2 - 1) ^ 2 = 0 := by
      nlinarith [sq_nonneg ((xLam 0 - 2) ^ 2 - 1),
        sq_nonneg (xLam 1 - 4 - ((xLam 0 - 2) ^ 2 - 3 / 2))]
    have hsq2 : (xLam 1 - 4 - ((xLam 0 - 2) ^ 2 - 3 / 2)) ^ 2 = 0 := by
      nlinarith [sq_nonneg ((xLam 0 - 2) ^ 2 - 1),
        sq_nonneg (xLam 1 - 4 - ((xLam 0 - 2) ^ 2 - 3 / 2))]
    have hu_sq : (xLam 0 - 2) ^ 2 = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq1)
    have hv_eq : xLam 1 - 4 = -1 / 2 := by
      have h := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq2)
      linarith
    have hRxLam : R xLam = (1 / 8 : ℝ) * ((xLam 0 - 3) ^ 2 + 1 / 4) + 2 * Real.log 2 := by
      change shearJumpFlow.regularizer xLam = _
      rw [shearJumpFlow_regularizer, hu_sq]
      congr 1
      nlinarith
    have hcases : xLam 0 - 2 = 1 ∨ xLam 0 - 2 = -1 :=
      sq_eq_one_iff.mp hu_sq
    rcases hcases with hx0 | hx0
    · have hval : R xLam = 1 / 32 + 2 * Real.log 2 := by rw [hRxLam]; nlinarith
      linarith [hval, hRxStar]
    · have hval : R xLam = 17 / 32 + 2 * Real.log 2 := by rw [hRxLam]; nlinarith
      linarith [hval, hRxStar]
  · have hle :=
      (thm_monotonicity_of_R_step_on (by norm_num : (0 : ℝ) < 4) hgt hxPlusΩ hxLamΩ
        hminPlus hmin).1
    linarith [hRxPlus, hRxStar]

/-! ### 3. Adaptive Closed-Interval Step-Zero Width (`posScaledGlowFlow`) -/

/-- Starting from lower-endpoint initialization `st₀ = ⟨1, 8, 1⟩` (`st₀.lam = st₀.lower`) on the
1-step ReLU `GlowFlow` regularizer `R = posScaledGlowFlow.regularizer NeuralNetwork.continuous_relu`
with forward operator `projFstCLM`, exact MAP minimizers `xLam lam = ![8 / (4 + lam), 0]`, target
reference `C = R xStar` satisfying the initial bracket condition
`R (xLam st₀.upper) ≤ C ≤ R (xLam st₀.lower)`, and `beta = 1 / 2`, iterate `1` of
`closedIntervalRun` preserves the initial bracket width `7`, strictly exceeding
`max beta (1 - beta) * (st₀.upper - st₀.lower) = 7 / 2`. -/
theorem counterexample_alg_1_step_zero_width :
    let F := projFstCLM
    let R : EuclideanSpace ℝ (Fin 2) → ℝ :=
      posScaledGlowFlow.regularizer NeuralNetwork.continuous_relu
    let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let η : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let xLam : ℝ → EuclideanSpace ℝ (Fin 2) := fun lam ↦ WithLp.toLp 2 ![8 / (4 + lam), 0]
    let C : ℝ := R xStar
    let st₀ : ClosedIntervalState := ⟨1, 8, 1⟩
    let beta : ℝ := 1 / 2
    let rSeq : ℕ → ℝ := fun _ ↦ R (xLam st₀.lam)
    st₀.lower ≤ st₀.upper ∧ st₀.lam = st₀.lower ∧ 0 < beta ∧ beta < 1 ∧
      (∀ lam : ℝ, 0 < lam → IsMinOn (tikhonovMapObj F R lam (F xStar + η)) Set.univ (xLam lam)) ∧
      R (xLam st₀.upper) ≤ C ∧ C ≤ R (xLam st₀.lower) ∧
      rSeq 0 = R (xLam (closedIntervalRun st₀ rSeq C beta 0).lam) ∧ C < rSeq 0 ∧
      (closedIntervalRun st₀ rSeq C beta 1).upper -
        (closedIntervalRun st₀ rSeq C beta 1).lower = st₀.upper - st₀.lower ∧
      max beta (1 - beta) * (st₀.upper - st₀.lower) = 7 / 2 ∧
      max beta (1 - beta) * (st₀.upper - st₀.lower) <
        (closedIntervalRun st₀ rSeq C beta 1).upper -
          (closedIntervalRun st₀ rSeq C beta 1).lower := by
  intro F R xStar η xLam C st₀ beta rSeq
  have hy : F xStar + η = WithLp.toLp 2 ![2] := by
    ext i
    fin_cases i
    simp [F, xStar, η]
    norm_num
  have hmin : ∀ lam : ℝ, 0 < lam →
      IsMinOn (tikhonovMapObj F R lam (F xStar + η)) Set.univ (xLam lam) := fun lam hlam ↦ by
    rw [hy]
    refine (posScaledGlowFlow_projFstCLM_isMinOn_iff (WithLp.toLp 2 ![2]) hlam (xLam lam)).mpr ?_
    ext i
    fin_cases i
    · simp [xLam]
      norm_num
    · simp [xLam]
  have hC : C = 1 / 8 + 2 * Real.log 2 := by
    change posScaledGlowFlow.regularizer NeuralNetwork.continuous_relu xStar = _
    rw [posScaledGlowFlow_regularizer, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    norm_num [xStar]
  have hR_xLam : ∀ lam : ℝ, R (xLam lam) = (1 / 8 : ℝ) * (8 / (4 + lam)) ^ 2 + 2 * Real.log 2 :=
    fun lam ↦ by
      change posScaledGlowFlow.regularizer NeuralNetwork.continuous_relu (xLam lam) = _
      rw [posScaledGlowFlow_regularizer, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [xLam]
  have hUpper : R (xLam st₀.upper) ≤ C := by
    rw [hR_xLam, hC]
    norm_num [st₀]
  have hLower_gt : C < R (xLam st₀.lam) := by
    rw [hR_xLam, hC]
    norm_num [st₀]
  have hw :=
    (closedIntervalRun_one_of_gt (st₀ := st₀) rSeq (C := C) beta hLower_gt (by norm_num [st₀])
      rfl).1
  have hmax : max beta (1 - beta) * (st₀.upper - st₀.lower) = 7 / 2 := by
    norm_num [beta, st₀]
  refine ⟨by norm_num [st₀], rfl, by norm_num [beta], by norm_num [beta], hmin, hUpper,
    hLower_gt.le, by rw [closedIntervalRun_zero], hLower_gt, hw, hmax, ?_⟩
  rw [hw, hmax]
  norm_num [st₀]

end Papers.arxiv_2409_16564
