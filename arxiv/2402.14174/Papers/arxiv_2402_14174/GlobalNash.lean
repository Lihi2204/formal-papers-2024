module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Lidard, Haimin Hu, Asher Hancock,
   Zixu Zhang, Albert Gimó Contreras, Vikash Modi, Jonathan DeCastro, Deepak Gopinath, Guy
   Rosman, Naomi Ehrich Leonard, María Santos, Jaime Fernández Fisac, "Blending Data-Driven
   Priors in Dynamic Games", arXiv:2402.14174 (v1), https://arxiv.org/abs/2402.14174. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_14174.Riccati
public import Papers.arxiv_2402_14174.Variational

/-!
# Global Feedback Nash Equilibrium for Closed-Loop and Open-Loop KL-LQG Games

Complete dynamic-programming existence, uniqueness, equilibrium value, Riccati characterization, and
static game-theoretic Nash equilibrium proofs for Theorem 1 (`thm:global_nash`) and Proposition 1
(`prop:cl_guide`) in Lidard et al., *Blending Data-Driven Priors in Dynamic Games*
(`arXiv:2402.14174v1`). For the coupled witness game and errata counterexamples, see
`Papers.arxiv_2402_14174.GlobalNashExamples`.

## Main declarations

* `Papers.arxiv_2402_14174.stagePolicyStep_riccatiPolicy`,
  `Papers.arxiv_2402_14174.policyValue_riccatiPolicy`,
  `Papers.arxiv_2402_14174.totalCost_riccatiPolicy`: exact quadratic equilibrium cost-to-go and
  initial expected total cost along `riccatiPolicy`.
* `Papers.arxiv_2402_14174.stage_fbne_firstOrder_of_eq_next`,
  `Papers.arxiv_2402_14174.stage_fbne_eq_riccatiPolicy_of_eq_next`: stagewise first-order FBNE
  necessary condition and stage-policy identification lemma.
* `Papers.arxiv_2402_14174.closedLoop_riccatiPolicy_isFeedbackNashEquilibrium`,
  `Papers.arxiv_2402_14174.closedLoop_existsUnique_feedbackNashEquilibrium`,
  `Papers.arxiv_2402_14174.closedLoop_isNashEquilibriumOn_totalCost`,
  `Papers.arxiv_2402_14174.closedLoop_riccatiEquations`: Proposition 1 (`prop:cl_guide`),
  proving existence and uniqueness of the global Feedback Nash Equilibrium over all second-moment
  admissible LQG feedback policies `admissibleLQGPolicies`.
* `Papers.arxiv_2402_14174.openLoop_riccatiPolicy_isFeedbackNashEquilibrium`,
  `Papers.arxiv_2402_14174.openLoop_existsUnique_feedbackNashEquilibrium`,
  `Papers.arxiv_2402_14174.openLoop_isNashEquilibriumOn_totalCost`,
  `Papers.arxiv_2402_14174.openLoop_riccatiEquations`: Theorem 1 (`thm:global_nash`) via
  specialization to `G₀.toClosedLoop`.

## Source correspondence

* `subtex/formulation.tex`:
  * Lines 442–497:
    `openLoop_riccatiPolicy_isFeedbackNashEquilibrium`,
    `openLoop_existsUnique_feedbackNashEquilibrium`, `openLoop_isNashEquilibriumOn_totalCost`,
    `openLoop_riccatiEquations`.
  * Lines 556–588:
    `closedLoop_riccatiPolicy_isFeedbackNashEquilibrium`,
    `closedLoop_existsUnique_feedbackNashEquilibrium`, `closedLoop_isNashEquilibriumOn_totalCost`,
    `closedLoop_riccatiEquations`.
* `subtex/appendix.tex`: lines 94–258 and 325–351.

## Formalization notes

1. Theorem 1 (`\label{thm:global_nash}`, `subtex/formulation.tex` lines 442–497) omits the
   unique-solvability assumption on the stagewise coupled Riccati equations (`subtex/appendix.tex`
   line 257), made explicit via `HasUniqueRiccatiSolution`.
2. Eq. `(11)` (`\label{eq:update}`, `subtex/formulation.tex` line 492) writes
   $(\kappa_t^i - \tilde{\mu}_t^i)$ instead of $(\kappa_t^i + \tilde{\mu}_t^i)$.
3. Eq. `(14)` (`\label{eq:cl_update}`, `subtex/formulation.tex` lines 580–583) writes
   $(K_t^i + \tilde{K}_t^i)$ and $(\kappa_t^i + \tilde{\kappa}_t^i)$ instead of
   $(K_t^i - \tilde{K}_t^i)$ and $(\kappa_t^i - \tilde{\kappa}_t^i)$.
4. Eqs. `(10)` and `(13)` (`subtex/formulation.tex` lines 482–483, 571–572) print
   $B_t^{i\top} Z_{t+1}^i B_t^{i\top}$ in place of $B_t^{i\top} Z_{t+1}^i B_t^i$.
   See `Papers.arxiv_2402_14174.GlobalNashExamples` and `Papers/arxiv_2402_14174/README.md`.
-/

public section

open GameTheory InformationTheory MeasureTheory Matrix ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2402_14174

local postfix:1024 "ᴸ" => Matrix.toEuclideanLin
local prefix:max "𝔼 " => EuclideanSpace ℝ

/-! ### 1. Stage Variational Optimality, Equilibrium Value, and Proposition 1 (`prop:cl_guide`) -/

section GlobalNashClosedLoop

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ℕ} {nx : Type*} [Fintype nx] [DecidableEq nx]
  {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]

private lemma toEuclideanLin_injective_of_posDef {d : Type*} [Fintype d] [DecidableEq d]
    {M : Matrix d d ℝ} (hM : M.PosDef) : Function.Injective Mᴸ := by
  intro u v huv
  have hmul : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hM.det_pos.ne')
  have h1 : (M⁻¹ * M)ᴸ u = (M⁻¹ * M)ᴸ v := by
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same] using congrArg (M⁻¹)ᴸ huv
  have hone : (1 : Matrix d d ℝ)ᴸ = LinearMap.id := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
  simpa [hmul, hone] using h1

private lemma coupledRiccatiLin_neg_of_solution {G : ClosedLoopKLLQGGame ι T nx m}
    {t : Fin (T + 1)} {Znext : ι → Matrix nx nx ℝ} {znext : ι → 𝔼 nx}
    {K : ∀ j, Matrix (m j) nx ℝ} {κ : ∀ j, 𝔼 (m j)}
    (hsol : IsStageRiccatiSolution G t Znext znext K κ) (x : 𝔼 nx) :
    coupledRiccatiLin G t Znext (fun j ↦ -(K j)ᴸ x - κ j) =
      fun i ↦ -(((G.B i t)ᵀ * Znext i)ᴸ ((G.A t)ᴸ x) + (G.B i t)ᵀᴸ (znext i)) +
        G.regWeight i • (G.refCov i t)⁻¹ᴸ (-(G.refGain i t)ᴸ x - G.refOffset i t) := by
  obtain ⟨hK, hκ⟩ := (isStageRiccatiSolution_iff_coupledRiccatiLin G t Znext znext K κ).mp hsol
  rw [show (fun j ↦ -(K j)ᴸ x - κ j) = -(fun j ↦ (K j)ᴸ x) - κ from rfl, map_sub, map_neg, hK x,
    hκ]
  funext i
  simp only [Pi.sub_apply, Pi.neg_apply, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, map_sub, map_neg]
  module

private lemma integrable_quad_of_memLp_two {d : Type*} [Fintype d] [DecidableEq d]
    {μ : Measure (𝔼 d)} [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ) (H : Matrix d d ℝ)
    (g : 𝔼 d) (c : ℝ) :
    Integrable (fun u : 𝔼 d ↦ 2⁻¹ * ⟪u, Hᴸ u⟫ + ⟪g, u⟫ + c) μ := by
  have hq : Integrable (fun u : 𝔼 d ↦ ⟪u, Hᴸ u⟫) μ := by
    simpa using integrable_inner_toEuclideanLin_sub_of_memLp_two hμ H 0
  have hl : Integrable (fun u : 𝔼 d ↦ ⟪g, u⟫) μ :=
    Integrable.const_inner (𝕜 := ℝ) g (hμ.integrable one_le_two)
  exact ((hq.const_mul (2⁻¹ : ℝ)).add hl).add (integrable_const c)

private lemma aemeasurable_quad {d : Type*} [Fintype d] [DecidableEq d]
    (γ : Measure (𝔼 d)) (H : Matrix d d ℝ) (g : 𝔼 d) (c : ℝ) :
    AEMeasurable (fun u : 𝔼 d ↦ 2⁻¹ * ⟪u, Hᴸ u⟫ + ⟪g, u⟫ + c) γ := by
  have hc : Continuous (fun u : 𝔼 d ↦ 2⁻¹ * ⟪u, Hᴸ u⟫ + ⟪g, u⟫ + c) := by
    have hL : Continuous (fun u : 𝔼 d ↦ Hᴸ u) := Hᴸ.toContinuousLinearMap.continuous
    exact ((continuous_const.mul (continuous_id.inner hL)).add
      (continuous_const.inner continuous_id)).add continuous_const
  exact hc.aemeasurable

omit [DecidableEq ι] in
private lemma stage_gibbs_posterior_gaussian {G : ClosedLoopKLLQGGame ι T nx m} (hG : G.WellPosed)
    (i : ι) (t : Fin (T + 1)) {Znext : Matrix nx nx ℝ} (hZ : Znext.PosSemidef)
    (g : 𝔼 (m i)) (c : ℝ) (x : 𝔼 nx) :
    scaledGibbsPosterior (G.toKLGame.refPolicy i t x) (G.regWeight i)
        (fun u ↦ 2⁻¹ * ⟪u, (playerControlHessian G i t Znext)ᴸ u⟫ + ⟪g, u⟫ + c) =
      multivariateGaussian
        (gaussianTiltMean (G.regWeight i) (-(G.refGain i t)ᴸ x - G.refOffset i t)
          (G.refCov i t) (playerControlHessian G i t Znext) g)
        (eqCov G i t Znext) := by
  have hH : (playerControlHessian G i t Znext).PosSemidef :=
    (posDef_playerControlHessian (hG.R_diag_pd i t) hZ).posSemidef
  rw [ClosedLoopKLLQGGame.toKLGame_refPolicy, affineGaussianKernel_apply,
    scaledGibbsPosterior_multivariateGaussian_quad (hG.reg_pos i)
      (-(G.refGain i t)ᴸ x - G.refOffset i t) (hG.refCov_pd i t) hH g c,
    eqCov_def, gaussianTiltCov_def]

private lemma stage_riccati_gaussianTiltMean_eq {G : ClosedLoopKLLQGGame ι T nx m}
    (hG : G.WellPosed) (i : ι) (t : Fin (T + 1)) {Znext : ι → Matrix nx nx ℝ}
    (hZ : ∀ j, (Znext j).PosSemidef) (znext : ι → 𝔼 nx) {K : ∀ j, Matrix (m j) nx ℝ}
    {κ : ∀ j, 𝔼 (m j)} (hsol : IsStageRiccatiSolution G t Znext znext K κ) (x : 𝔼 nx) :
    gaussianTiltMean (G.regWeight i) (-(G.refGain i t)ᴸ x - G.refOffset i t) (G.refCov i t)
        (playerControlHessian G i t (Znext i))
        (playerLinearGrad G i t (Znext i) (znext i) x (fun j ↦ -(K j)ᴸ x - κ j)) =
      -(K i)ᴸ x - κ i := by
  set H := playerControlHessian G i t (Znext i)
  set μref := -(G.refGain i t)ᴸ x - G.refOffset i t
  set g := playerLinearGrad G i t (Znext i) (znext i) x (fun j ↦ -(K j)ᴸ x - κ j)
  set mstar := -(K i)ᴸ x - κ i
  have hH_pd : H.PosDef := posDef_playerControlHessian (hG.R_diag_pd i t) (hZ i)
  have hP_pd : (G.regWeight i • (G.refCov i t)⁻¹ + H).PosDef :=
    ((hG.refCov_pd i t).inv.smul (hG.reg_pos i)).add_posSemidef hH_pd.posSemidef
  have h1 := gaussianTiltMean_firstOrder (hG.reg_pos i) μref (hG.refCov_pd i t) hH_pd.posSemidef g
  have h2 := hsol.first_order_optimality i x
  have hsub : (G.refCov i t)⁻¹ᴸ (mstar - μref) = (G.refCov i t)⁻¹ᴸ mstar - (G.refCov i t)⁻¹ᴸ μref :=
    (G.refCov i t)⁻¹ᴸ.map_sub mstar μref
  have h2' : Hᴸ mstar + g + (G.regWeight i • (G.refCov i t)⁻¹ᴸ mstar -
      G.regWeight i • (G.refCov i t)⁻¹ᴸ μref) = 0 := by
    rw [← smul_sub, ← hsub]
    exact h2
  have h3 : (G.regWeight i • (G.refCov i t)⁻¹ + H)ᴸ mstar =
      -g + G.regWeight i • (G.refCov i t)⁻¹ᴸ μref := by
    rw [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply]
    exact eq_of_sub_eq_zero (by rw [← h2']; abel)
  exact toEuclideanLin_injective_of_posDef hP_pd (h1.trans h3.symm)

/-- Single-stage value identity: evaluating `stagePolicyStep` at the quadratic continuation value
`t.succ` along `riccatiPolicy G` produces the quadratic value at stage `t.castSucc`. -/
theorem stagePolicyStep_riccatiPolicy {G : ClosedLoopKLLQGGame ι T nx m} (hG : G.WellPosed)
    (i : ι) (t : Fin (T + 1)) (x : 𝔼 nx) :
    stagePolicyStep G.toKLGame i (riccatiPolicy G) t
        (fun y ↦ (quadraticValue (riccatiZ G t.succ i) (riccatiz G t.succ i)
          (riccatiEta G t.succ i) y : EReal)) x =
      (quadraticValue (riccatiZ G t.castSucc i) (riccatiz G t.castSucc i)
        (riccatiEta G t.castSucc i) x : EReal) := by
  have hadm : ∀ j, IsAdmissibleLQGPolicy (riccatiPolicy G j) :=
    fun j ↦ isAdmissibleLQGPolicy_riccatiPolicy hG j
  have hmarkov : ∀ j, IsMarkovKernel (riccatiPolicy G j t) :=
    fun j ↦ (isAdmissibleLQGPolicy_iff.mp (hadm j)).1 t
  have hint : Integrable (fun p : (∀ j, 𝔼 (m j)) × 𝔼 nx ↦
      G.toKLGame.stageCost i t x p.1 +
        quadraticValue (riccatiZ G t.succ i) (riccatiz G t.succ i) (riccatiEta G t.succ i)
          (G.toKLGame.dyn t x p.1 p.2))
      ((jointActionMeasure (fun j ↦ riccatiPolicy G j t) x).prod (G.toKLGame.distLaw t)) := by
    rw [jointActionMeasure_def]
    exact integrable_stageCost_add_quadraticValue G i t (riccatiZ G t.succ i)
      (riccatiz G t.succ i) (riccatiEta G t.succ i) x (fun j ↦ riccatiPolicy G j t x)
      fun j ↦ (isAdmissibleLQGPolicy_iff.mp (hadm j)).2.1 t x
  have hkl_ne : klDiv (riccatiPolicy G i t x) (G.toKLGame.refPolicy i t x) ≠ ∞ := by
    rw [riccatiPolicy_apply, ClosedLoopKLLQGGame.toKLGame_refPolicy, affineGaussianKernel_apply]
    exact klDiv_multivariateGaussian_ne_top (posDef_riccatiCov hG t i) (hG.refCov_pd i t)
  rw [stagePolicyStep_coe_of_integrable _ _ _ _ _ _ hint,
    ClosedLoopKLLQGGame.toKLGame_regWeight, klPenalty_of_ne_top (G.regWeight i) hkl_ne,
    ← EReal.coe_add, EReal.coe_eq_coe_iff]
  simp only [riccatiPolicy_def, jointActionMeasure_def]
  rw [stage_expectation_add_klDiv_affineGaussianKernel hG i t
      (posSemidef_riccatiZ hG t.succ i).isHermitian (riccatiz G t.succ i) (riccatiEta G t.succ i)
      (riccatiGain G t) (riccatiOffset G t) (posDef_riccatiCov hG t) x,
    riccatiZ_castSucc, riccatiz_castSucc, riccatiEta_castSucc]

/-- Exact quadratic formula for the cost-to-go `policyValue G.toKLGame i (riccatiPolicy G) s x` at
every stage `s : Fin (T + 2)` and state `x`. -/
theorem policyValue_riccatiPolicy {G : ClosedLoopKLLQGGame ι T nx m} (hG : G.WellPosed)
    (i : ι) (s : Fin (T + 2)) (x : 𝔼 nx) :
    policyValue G.toKLGame i (riccatiPolicy G) s x =
      (quadraticValue (riccatiZ G s i) (riccatiz G s i) (riccatiEta G s i) x : EReal) := by
  induction s using Fin.reverseInduction generalizing x with
  | last => simp
  | cast t ih =>
    rw [policyValue_castSucc]
    have hfun : policyValue G.toKLGame i (riccatiPolicy G) t.succ =
        fun y ↦ (quadraticValue (riccatiZ G t.succ i) (riccatiz G t.succ i)
          (riccatiEta G t.succ i) y : EReal) := funext fun y ↦ ih y
    rw [hfun]
    exact stagePolicyStep_riccatiPolicy hG i t x

/-- Exact expected total cost `totalCost G.toKLGame i (riccatiPolicy G)` under the Gaussian initial
state distribution `multivariateGaussian G.initMean G.initCov`. -/
theorem totalCost_riccatiPolicy {G : ClosedLoopKLLQGGame ι T nx m} (hG : G.WellPosed) (i : ι) :
    totalCost G.toKLGame i (riccatiPolicy G) =
      ((quadraticValue (riccatiZ G 0 i) (riccatiz G 0 i)
          (riccatiEta G 0 i + 2⁻¹ * (riccatiZ G 0 i * G.initCov).trace)
          G.initMean : ℝ) : EReal) := by
  rw [totalCost_coe_of_integrable _ _ _ (policyValue_riccatiPolicy hG i 0)
    (by
      rw [ClosedLoopKLLQGGame.toKLGame_initLaw]
      exact integrable_quadraticValue_multivariateGaussian _ _ _ _ _)]
  rw [ClosedLoopKLLQGGame.toKLGame_initLaw,
    integral_quadraticValue_multivariateGaussian (posSemidef_riccatiZ hG 0 i).isHermitian _ _
      G.initMean hG.initCov_psd]

private lemma stagePolicyStep_quadratic_eq_and_le {G : ClosedLoopKLLQGGame ι T nx m}
    (hG : G.WellPosed) (i : ι) (t : Fin (T + 1)) {Znext : Matrix nx nx ℝ} (hZ : Znext.PosSemidef)
    (znext : 𝔼 nx) (ηnext : ℝ) (x : 𝔼 nx) (pol : ∀ j, Fin (T + 1) → Kernel (𝔼 nx) (𝔼 (m j)))
    (hpol : ∀ j, IsAdmissibleLQGPolicy (pol j)) :
    let μ : ∀ j, Measure (𝔼 (m j)) := fun j ↦ pol j t x
    let H := playerControlHessian G i t Znext
    let g := playerLinearGrad G i t Znext znext x (fun j ↦ ∫ v, v ∂(μ j))
    let c := playerConstTerm G i t Znext znext ηnext x μ
    let q := fun u ↦ 2⁻¹ * ⟪u, Hᴸ u⟫ + ⟪g, u⟫ + c
    stagePolicyStep G.toKLGame i pol t (fun y ↦ (quadraticValue Znext znext ηnext y : EReal)) x =
      ((∫ u, q u ∂(μ i) : ℝ) : EReal) +
        klPenalty (G.regWeight i) (μ i) (G.toKLGame.refPolicy i t x) ∧
    ((scaledGibbsFreeEnergy (G.toKLGame.refPolicy i t x) (G.regWeight i) q : ℝ) : EReal) ≤
      stagePolicyStep G.toKLGame i pol t
        (fun y ↦ (quadraticValue Znext znext ηnext y : EReal)) x ∧
    (stagePolicyStep G.toKLGame i pol t
        (fun y ↦ (quadraticValue Znext znext ηnext y : EReal)) x =
      ((scaledGibbsFreeEnergy (G.toKLGame.refPolicy i t x) (G.regWeight i) q : ℝ) : EReal) ↔
      μ i = scaledGibbsPosterior (G.toKLGame.refPolicy i t x) (G.regWeight i) q) := by
  intro μ H g c q
  have hpol' := fun j ↦ isAdmissibleLQGPolicy_iff.mp (hpol j)
  have hprob : ∀ j, IsProbabilityMeasure (μ j) :=
    fun j ↦ ((hpol' j).1 t).isProbabilityMeasure x
  have hmem : ∀ j, MemLp id 2 (μ j) := fun j ↦ (hpol' j).2.1 t x
  have hprob_ref : IsProbabilityMeasure (G.toKLGame.refPolicy i t x) := by
    rw [ClosedLoopKLLQGGame.toKLGame_refPolicy]
    infer_instance
  have hint : Integrable (fun p : (∀ j, 𝔼 (m j)) × 𝔼 nx ↦
      G.toKLGame.stageCost i t x p.1 +
        quadraticValue Znext znext ηnext (G.toKLGame.dyn t x p.1 p.2))
      ((jointActionMeasure (fun j ↦ pol j t) x).prod (G.toKLGame.distLaw t)) := by
    rw [jointActionMeasure_def]
    exact integrable_stageCost_add_quadraticValue G i t Znext znext ηnext x μ hmem
  have heq : stagePolicyStep G.toKLGame i pol t
      (fun y ↦ (quadraticValue Znext znext ηnext y : EReal)) x =
      ((∫ u, q u ∂(μ i) : ℝ) : EReal) +
        klPenalty (G.regWeight i) (μ i) (G.toKLGame.refPolicy i t x) := by
    rw [stagePolicyStep_coe_of_integrable _ _ _ _ _ _ hint, ClosedLoopKLLQGGame.toKLGame_regWeight]
    congr 1
    rw [EReal.coe_eq_coe_iff, jointActionMeasure_def]
    exact stage_expectation_quadraticValue hG i t hZ.isHermitian znext ηnext x μ hmem
  have hH_pd : H.PosDef := posDef_playerControlHessian (hG.R_diag_pd i t) hZ
  have hq_meas : AEMeasurable q (G.toKLGame.refPolicy i t x) :=
    aemeasurable_quad (G.toKLGame.refPolicy i t x) H g c
  have hq_bdd : ∃ M : ℝ, ∀ᵐ u ∂(G.toKLGame.refPolicy i t x), M ≤ q u :=
    let ⟨M, hM⟩ := bddBelow_quad_of_posDef hH_pd g c
    ⟨M, ae_of_all _ hM⟩
  have hq_int : Integrable q (μ i) := integrable_quad_of_memLp_two (hmem i) H g c
  refine ⟨heq, ?_, ?_⟩
  · rw [heq]
    exact coe_scaledGibbsFreeEnergy_le_integral_add_klPenalty (hG.reg_pos i) hq_meas hq_bdd hq_int
  · rw [heq]
    exact integral_add_klPenalty_eq_coe_scaledGibbsFreeEnergy_iff (hG.reg_pos i) hq_meas hq_bdd
      hq_int

/-- **Proposition 1 (`prop:cl_guide`, existence & optimality)**: under `G.WellPosed` and
`G.HasUniqueRiccatiSolution`, `riccatiPolicy G` is a global Feedback Nash Equilibrium of
`G.toKLGame` over all admissible second-moment LQG feedback policies `admissibleLQGPolicies`. -/
theorem closedLoop_riccatiPolicy_isFeedbackNashEquilibrium {G : ClosedLoopKLLQGGame ι T nx m}
    (hG : G.WellPosed) (hsol : G.HasUniqueRiccatiSolution) :
    IsFeedbackNashEquilibrium G.toKLGame (fun i ↦ admissibleLQGPolicies T nx (m i))
      (riccatiPolicy G) := by
  rw [isFeedbackNashEquilibrium_iff]
  refine ⟨fun i ↦ mem_admissibleLQGPolicies_iff.mpr (isAdmissibleLQGPolicy_riccatiPolicy hG i),
    fun i s x ↦ ?_, fun i poli hpoli t x ↦ ?_⟩
  · rw [policyValue_riccatiPolicy hG i s x]
    exact ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩
  · suffices hle : ∀ (s : Fin (T + 2)) (y : 𝔼 nx),
        policyValue G.toKLGame i (riccatiPolicy G) s y ≤
          policyValue G.toKLGame i (Function.update (riccatiPolicy G) i poli) s y from
      hle t.castSucc x
    intro s
    induction s using Fin.reverseInduction with
    | last => intro y; simp
    | cast r ih =>
      intro y
      rw [policyValue_castSucc, policyValue_castSucc]
      set Znext := riccatiZ G r.succ i
      set znext := riccatiz G r.succ i
      set ηnext := riccatiEta G r.succ i
      let vNext : 𝔼 nx → ℝ := quadraticValue Znext znext ηnext
      have hv_ric : policyValue G.toKLGame i (riccatiPolicy G) r.succ = fun z ↦ (vNext z : EReal) :=
        funext fun z ↦ policyValue_riccatiPolicy hG i r.succ z
      have hupd_adm : ∀ j, IsAdmissibleLQGPolicy (Function.update (riccatiPolicy G) i poli j) :=
        fun j ↦ by
          by_cases hj : j = i
          · subst hj; simpa using mem_admissibleLQGPolicies_iff.mp hpoli
          · simpa [hj] using isAdmissibleLQGPolicy_riccatiPolicy hG j
      have : ∀ j, IsProbabilityMeasure (Function.update (riccatiPolicy G) i poli j r y) :=
        fun j ↦ ((isAdmissibleLQGPolicy_iff.mp (hupd_adm j)).1 r).isProbabilityMeasure y
      have hint_upd : Integrable (fun p : (∀ j, 𝔼 (m j)) × 𝔼 nx ↦
          G.toKLGame.stageCost i r y p.1 + vNext (G.toKLGame.dyn r y p.1 p.2))
          ((jointActionMeasure (fun j ↦ Function.update (riccatiPolicy G) i poli j r) y).prod
            (G.toKLGame.distLaw r)) := by
        rw [jointActionMeasure_def]
        exact integrable_stageCost_add_quadraticValue G i r Znext znext ηnext y
          (fun j ↦ Function.update (riccatiPolicy G) i poli j r y)
          fun j ↦ (isAdmissibleLQGPolicy_iff.mp (hupd_adm j)).2.1 r y
      have hmono : stagePolicyStep G.toKLGame i (Function.update (riccatiPolicy G) i poli) r
            (fun z ↦ (vNext z : EReal)) y ≤
          stagePolicyStep G.toKLGame i (Function.update (riccatiPolicy G) i poli) r
            (policyValue G.toKLGame i (Function.update (riccatiPolicy G) i poli) r.succ) y := by
        refine stagePolicyStep_mono_of_coe_le G.toKLGame i _ r (fun z ↦ ?_) y hint_upd
        rw [← policyValue_riccatiPolicy hG i r.succ z]
        exact ih z
      refine le_trans ?_ hmono
      rw [hv_ric]
      have hric_adm : ∀ j, IsAdmissibleLQGPolicy (riccatiPolicy G j) :=
        fun j ↦ isAdmissibleLQGPolicy_riccatiPolicy hG j
      have hZ_psd : Znext.PosSemidef := posSemidef_riccatiZ hG r.succ i
      have hvar_ric := stagePolicyStep_quadratic_eq_and_le hG i r hZ_psd
        znext ηnext y (riccatiPolicy G) hric_adm
      have hvar_upd := stagePolicyStep_quadratic_eq_and_le hG i r hZ_psd
        znext ηnext y (Function.update (riccatiPolicy G) i poli) hupd_adm
      dsimp only at hvar_ric hvar_upd
      have hne_eq : ∀ j, j ≠ i →
          Function.update (riccatiPolicy G) i poli j r y = riccatiPolicy G j r y := fun j hj ↦ by
        simp [hj]
      have hg_eq : playerLinearGrad G i r Znext znext y
            (fun j ↦ ∫ v, v ∂(Function.update (riccatiPolicy G) i poli j r y)) =
          playerLinearGrad G i r Znext znext y (fun j ↦ ∫ v, v ∂(riccatiPolicy G j r y)) :=
        playerLinearGrad_congr G i r Znext znext y fun j hj ↦ by rw [hne_eq j hj]
      have hc_eq : playerConstTerm G i r Znext znext ηnext y
            (fun j ↦ Function.update (riccatiPolicy G) i poli j r y) =
          playerConstTerm G i r Znext znext ηnext y (fun j ↦ riccatiPolicy G j r y) :=
        playerConstTerm_congr G i r Znext znext ηnext y hne_eq
      have hgibbs_eq : riccatiPolicy G i r y =
          scaledGibbsPosterior (G.toKLGame.refPolicy i r y) (G.regWeight i)
            (fun u ↦ 2⁻¹ * ⟪u, (playerControlHessian G i r Znext)ᴸ u⟫ +
              ⟪playerLinearGrad G i r Znext znext y (fun j ↦ ∫ v, v ∂(riccatiPolicy G j r y)),
                u⟫ +
              playerConstTerm G i r Znext znext ηnext y (fun j ↦ riccatiPolicy G j r y)) := by
        have hm_ric : (fun j ↦ ∫ v, v ∂(riccatiPolicy G j r y)) =
            fun j ↦ -(riccatiGain G r j)ᴸ y - riccatiOffset G r j := funext fun j ↦ by
          rw [riccatiPolicy_apply, integral_id_multivariateGaussian]
        rw [hm_ric, stage_gibbs_posterior_gaussian hG i r hZ_psd,
          stage_riccati_gaussianTiltMean_eq hG i r (posSemidef_riccatiZ hG r.succ)
            (riccatiz G r.succ) (hsol.isStageRiccatiSolution r) y,
          riccatiPolicy_apply, riccatiCov_def]
      rw [hvar_ric.2.2.mpr hgibbs_eq]
      rw [hg_eq, hc_eq] at hvar_upd
      exact hvar_upd.2.1

/-- First-order equilibrium equation forced at stage `t` and state `x` for any FBNE whose
continuation value at `t.succ` equals `(riccatiZ G t.succ, riccatiz G t.succ, ricatiEta G t.succ)`.
Factored without assuming bijectivity at `t` so it also yields non-existence counterexamples. -/
theorem stage_fbne_firstOrder_of_eq_next {G : ClosedLoopKLLQGGame ι T nx m}
    (hG : G.WellPosed) {polStar : ∀ j, Fin (T + 1) → Kernel (𝔼 nx) (𝔼 (m j))}
    (hfbne : IsFeedbackNashEquilibrium G.toKLGame (fun i ↦ admissibleLQGPolicies T nx (m i))
      polStar)
    (t : Fin (T + 1))
    (hnext : ∀ j (y : 𝔼 nx), policyValue G.toKLGame j polStar t.succ y =
      (quadraticValue (riccatiZ G t.succ j) (riccatiz G t.succ j)
        (riccatiEta G t.succ j) y : EReal))
    (x : 𝔼 nx) :
    (∀ i, polStar i t x =
      scaledGibbsPosterior (G.toKLGame.refPolicy i t x) (G.regWeight i)
        (fun u ↦ 2⁻¹ * ⟪u, (playerControlHessian G i t (riccatiZ G t.succ i))ᴸ u⟫ +
          ⟪playerLinearGrad G i t (riccatiZ G t.succ i) (riccatiz G t.succ i) x
            (fun j ↦ ∫ v, v ∂(polStar j t x)), u⟫ +
          playerConstTerm G i t (riccatiZ G t.succ i) (riccatiz G t.succ i)
            (riccatiEta G t.succ i) x (fun j ↦ polStar j t x))) ∧
    coupledRiccatiLin G t (riccatiZ G t.succ) (fun j ↦ ∫ v, v ∂(polStar j t x)) =
      fun i ↦ -(((G.B i t)ᵀ * riccatiZ G t.succ i)ᴸ ((G.A t)ᴸ x) +
        (G.B i t)ᵀᴸ (riccatiz G t.succ i)) +
        G.regWeight i • (G.refCov i t)⁻¹ᴸ (-(G.refGain i t)ᴸ x - G.refOffset i t) := by
  have hfbne' := (isFeedbackNashEquilibrium_iff).mp hfbne
  have hpol_adm : ∀ j, IsAdmissibleLQGPolicy (polStar j) :=
    fun j ↦ (mem_admissibleLQGPolicies_iff).mp (hfbne'.1 j)
  have hpol_eq : ∀ i, polStar i t x =
      scaledGibbsPosterior (G.toKLGame.refPolicy i t x) (G.regWeight i)
        (fun u ↦ 2⁻¹ * ⟪u, (playerControlHessian G i t (riccatiZ G t.succ i))ᴸ u⟫ +
          ⟪playerLinearGrad G i t (riccatiZ G t.succ i) (riccatiz G t.succ i) x
            (fun j ↦ ∫ v, v ∂(polStar j t x)), u⟫ +
          playerConstTerm G i t (riccatiZ G t.succ i) (riccatiz G t.succ i)
            (riccatiEta G t.succ i) x (fun j ↦ polStar j t x)) := by
    intro i
    set Znext := riccatiZ G t.succ i
    set znext := riccatiz G t.succ i
    set ηnext := riccatiEta G t.succ i
    set μ := fun j ↦ polStar j t x
    set mVec := fun j ↦ ∫ v, v ∂(μ j)
    set H := playerControlHessian G i t Znext
    set g := playerLinearGrad G i t Znext znext x mVec
    set c := playerConstTerm G i t Znext znext ηnext x μ
    set q := fun u ↦ 2⁻¹ * ⟪u, Hᴸ u⟫ + ⟪g, u⟫ + c
    have hZ_psd : Znext.PosSemidef := posSemidef_riccatiZ hG t.succ i
    have hH_pd : H.PosDef := posDef_playerControlHessian (hG.R_diag_pd i t) hZ_psd
    set mCand := gaussianTiltMean (G.regWeight i) (-(G.refGain i t)ᴸ x - G.refOffset i t)
      (G.refCov i t) H g
    set covCand := eqCov G i t Znext
    have hcovCand_pd : covCand.PosDef :=
      posDef_eqCov (hG.reg_pos i) (hG.R_diag_pd i t) (hG.refCov_pd i t) hZ_psd
    let kCand : Kernel (𝔼 nx) (𝔼 (m i)) := constGaussianKernel mCand covCand
    let devPol : Fin (T + 1) → Kernel (𝔼 nx) (𝔼 (m i)) := Function.update (polStar i) t kCand
    have hconst_adm : IsAdmissibleLQGPolicy (fun _ : Fin (T + 1) ↦ kCand) :=
      isAdmissibleLQGPolicy_constGaussianKernel (fun _ ↦ mCand) (fun _ ↦ covCand)
        (fun _ ↦ hcovCand_pd.posSemidef)
    have hdev_adm : devPol ∈ admissibleLQGPolicies T nx (m i) := by
      rw [mem_admissibleLQGPolicies_iff]
      exact (hpol_adm i).update hconst_adm t
    have hfbne_i := hfbne'.2.2 i devPol hdev_adm t x
    have hv_star : policyValue G.toKLGame i polStar t.succ =
        fun y ↦ (quadraticValue Znext znext ηnext y : EReal) := funext fun y ↦ hnext i y
    have hv_dev : policyValue G.toKLGame i (Function.update polStar i devPol) t.succ =
        fun y ↦ (quadraticValue Znext znext ηnext y : EReal) := by
      rw [← hv_star]
      refine policyValue_congr_of_le G.toKLGame i t.succ fun j r hr ↦ ?_
      by_cases hj : j = i
      · subst hj
        have hne : r ≠ t := ne_of_gt (Fin.lt_def.mpr (Nat.lt_of_succ_le (Fin.le_def.mp hr)))
        simp [devPol, hne]
      · simp [hj]
    have hdev_all_adm : ∀ j, IsAdmissibleLQGPolicy (Function.update polStar i devPol j) := by
      intro j
      by_cases hj : j = i
      · subst hj; simpa using (mem_admissibleLQGPolicies_iff).mp hdev_adm
      · simpa [hj] using hpol_adm j
    have hvar_star := stagePolicyStep_quadratic_eq_and_le hG i t hZ_psd znext ηnext x polStar
      hpol_adm
    have hvar_dev := stagePolicyStep_quadratic_eq_and_le hG i t hZ_psd znext ηnext x
      (Function.update polStar i devPol) hdev_all_adm
    dsimp only at hvar_star hvar_dev
    have hne_eq : ∀ j, j ≠ i → Function.update polStar i devPol j t x = polStar j t x :=
      fun j hj ↦ by simp [hj]
    have hg_eq : playerLinearGrad G i t Znext znext x
          (fun j ↦ ∫ v, v ∂(Function.update polStar i devPol j t x)) = g :=
      playerLinearGrad_congr G i t Znext znext x fun j hj ↦ by rw [hne_eq j hj]
    have hc_eq : playerConstTerm G i t Znext znext ηnext x
          (fun j ↦ Function.update polStar i devPol j t x) = c :=
      playerConstTerm_congr G i t Znext znext ηnext x hne_eq
    have hgibbs_dev : Function.update polStar i devPol i t x =
        scaledGibbsPosterior (G.toKLGame.refPolicy i t x) (G.regWeight i) q := by
      rw [Function.update_self]
      dsimp only [devPol]
      rw [Function.update_self]
      change constGaussianKernel mCand covCand x = _
      rw [constGaussianKernel_apply, stage_gibbs_posterior_gaussian hG i t hZ_psd g c x]
    rw [policyValue_castSucc, policyValue_castSucc, hv_star, hv_dev] at hfbne_i
    rw [hg_eq, hc_eq] at hvar_dev
    have hdev_eq_free : stagePolicyStep G.toKLGame i (Function.update polStar i devPol) t
          (fun y ↦ (quadraticValue Znext znext ηnext y : EReal)) x =
        ((scaledGibbsFreeEnergy (G.toKLGame.refPolicy i t x) (G.regWeight i) q : ℝ) : EReal) :=
      hvar_dev.2.2.mpr hgibbs_dev
    rw [hdev_eq_free] at hfbne_i
    exact hvar_star.2.2.mp (le_antisymm hfbne_i hvar_star.2.1)
  refine ⟨hpol_eq, funext fun i ↦ ?_⟩
  set Znext := riccatiZ G t.succ i
  set znext := riccatiz G t.succ i
  set ηnext := riccatiEta G t.succ i
  set mVec := fun j ↦ ∫ v, v ∂(polStar j t x)
  set H := playerControlHessian G i t Znext
  set g := playerLinearGrad G i t Znext znext x mVec
  set c := playerConstTerm G i t Znext znext ηnext x (fun j ↦ polStar j t x)
  set μref := -(G.refGain i t)ᴸ x - G.refOffset i t
  have hZ_psd : Znext.PosSemidef := posSemidef_riccatiZ hG t.succ i
  have hH_pd : H.PosDef := posDef_playerControlHessian (hG.R_diag_pd i t) hZ_psd
  have hm_eq : mVec i = gaussianTiltMean (G.regWeight i) μref (G.refCov i t) H g := by
    dsimp only [mVec]
    rw [hpol_eq i, stage_gibbs_posterior_gaussian hG i t hZ_psd g c x,
      integral_id_multivariateGaussian]
  have hfo := gaussianTiltMean_firstOrder (hG.reg_pos i) μref (hG.refCov_pd i t) hH_pd.posSemidef g
  rw [← hm_eq] at hfo
  have hbridge := coupledRiccatiLin_add_playerLinearGrad G t (riccatiZ G t.succ)
    (riccatiz G t.succ) x mVec i
  have hfo_add : (G.regWeight i • (G.refCov i t)⁻¹ + H)ᴸ (mVec i) + g =
      G.regWeight i • (G.refCov i t)⁻¹ᴸ μref := by
    rw [hfo]; abel
  rw [hfo_add] at hbridge
  have hsum : coupledRiccatiLin G t (riccatiZ G t.succ) mVec i +
      (((G.B i t)ᵀ * Znext)ᴸ ((G.A t)ᴸ x) + (G.B i t)ᵀᴸ znext) =
      G.regWeight i • (G.refCov i t)⁻¹ᴸ μref := by
    rw [← add_assoc]; exact hbridge.symm
  exact (eq_sub_of_add_eq hsum).trans (neg_add_eq_sub _ _).symm

/-- Stagewise FBNE policy identification: if `polStar` is an admissible FBNE whose continuation
value at `t.succ` matches the Riccati quadratic value and `coupledRiccatiLin G t (riccatiZ G
t.succ)` is bijective, then `polStar j t = riccatiPolicy G j t` for every player `j`. -/
theorem stage_fbne_eq_riccatiPolicy_of_eq_next {G : ClosedLoopKLLQGGame ι T nx m}
    (hG : G.WellPosed) {polStar : ∀ j, Fin (T + 1) → Kernel (𝔼 nx) (𝔼 (m j))}
    (hfbne : IsFeedbackNashEquilibrium G.toKLGame (fun i ↦ admissibleLQGPolicies T nx (m i))
      polStar)
    (t : Fin (T + 1)) (hbij : Function.Bijective (coupledRiccatiLin G t (riccatiZ G t.succ)))
    (hnext : ∀ j (y : 𝔼 nx), policyValue G.toKLGame j polStar t.succ y =
      (quadraticValue (riccatiZ G t.succ j) (riccatiz G t.succ j)
        (riccatiEta G t.succ j) y : EReal)) :
    ∀ j, polStar j t = riccatiPolicy G j t := by
  have hsol_t : IsStageRiccatiSolution G t (riccatiZ G t.succ) (riccatiz G t.succ)
      (riccatiGain G t) (riccatiOffset G t) := by
    rw [riccatiGain_def, riccatiOffset_def]
    exact isStageRiccatiSolution_stageGain_stageOffset (riccatiz G t.succ) hbij
  have hpt : ∀ x j, polStar j t x = riccatiPolicy G j t x := by
    intro x
    obtain ⟨hpol_eq, hlin⟩ := stage_fbne_firstOrder_of_eq_next hG hfbne t hnext x
    have hric_lin := coupledRiccatiLin_neg_of_solution hsol_t x
    have hmVec : (fun j ↦ ∫ v, v ∂(polStar j t x)) =
        fun j ↦ -(riccatiGain G t j)ᴸ x - riccatiOffset G t j :=
      hbij.injective (hlin.trans hric_lin.symm)
    intro j
    rw [hpol_eq j, hmVec, stage_gibbs_posterior_gaussian hG j t (posSemidef_riccatiZ hG t.succ j),
      stage_riccati_gaussianTiltMean_eq hG j t (posSemidef_riccatiZ hG t.succ)
        (riccatiz G t.succ) hsol_t x,
      riccatiPolicy_apply, riccatiCov_def]
  exact fun j ↦ Kernel.ext fun x ↦ hpt x j

/-- **Proposition 1 (`prop:cl_guide`, uniqueness)**: under `G.WellPosed` and
`G.HasUniqueRiccatiSolution`, `riccatiPolicy G` is the unique global Feedback Nash Equilibrium of
`G.toKLGame` over `admissibleLQGPolicies`. -/
theorem closedLoop_existsUnique_feedbackNashEquilibrium {G : ClosedLoopKLLQGGame ι T nx m}
    (hG : G.WellPosed) (hsol : G.HasUniqueRiccatiSolution) :
    ∃! polStar : ∀ i, Fin (T + 1) → Kernel (𝔼 nx) (𝔼 (m i)),
      IsFeedbackNashEquilibrium G.toKLGame (fun i ↦ admissibleLQGPolicies T nx (m i)) polStar := by
  refine ⟨riccatiPolicy G, closedLoop_riccatiPolicy_isFeedbackNashEquilibrium hG hsol,
    fun polStar hfbne ↦ ?_⟩
  suffices hrec : ∀ (s : Fin (T + 2)) (i : ι) (t : Fin (T + 1)),
      s ≤ t.castSucc → polStar i t = riccatiPolicy G i t by
    funext i t
    exact hrec 0 i t (Fin.zero_le _)
  intro s
  induction s using Fin.reverseInduction with
  | last =>
    intro i t ht
    exact absurd ht (not_le_of_gt t.castSucc_lt_last)
  | cast r ih =>
    have hnext : ∀ j (y : 𝔼 nx), policyValue G.toKLGame j polStar r.succ y =
        (quadraticValue (riccatiZ G r.succ j) (riccatiz G r.succ j)
          (riccatiEta G r.succ j) y : EReal) := fun j y ↦ by
      rw [← policyValue_riccatiPolicy hG j r.succ y]
      have hcongr := policyValue_congr_of_le G.toKLGame j (pol₁ := polStar)
        (pol₂ := riccatiPolicy G) r.succ (fun k t' ht' ↦ ih k t' ht')
      rw [hcongr]
    have hstage_eq : ∀ j, polStar j r = riccatiPolicy G j r :=
      stage_fbne_eq_riccatiPolicy_of_eq_next hG hfbne r
        (ClosedLoopKLLQGGame.hasUniqueRiccatiSolution_iff.mp hsol r) hnext
    intro i t ht
    rcases eq_or_lt_of_le ht with heq | hlt
    · have htr : r = t := Fin.castSucc_injective _ heq
      subst htr
      exact hstage_eq i
    · have hle : r.succ ≤ t.castSucc :=
        Fin.le_def.mpr (Nat.succ_le_of_lt (Fin.lt_def.mp hlt))
      exact ih i t hle

/-- Static game-theoretic Nash equilibrium on `totalCost` (`GameTheory.IsNashEquilibriumOn`) for
a closed-loop KL-LQG game. -/
theorem closedLoop_isNashEquilibriumOn_totalCost {G : ClosedLoopKLLQGGame ι T nx m}
    (hG : G.WellPosed) (hsol : G.HasUniqueRiccatiSolution) :
    IsNashEquilibriumOn (fun i ↦ admissibleLQGPolicies T nx (m i))
      (fun i pol ↦ OrderDual.toDual (totalCost G.toKLGame i pol)) (riccatiPolicy G) := by
  refine (closedLoop_riccatiPolicy_isFeedbackNashEquilibrium hG hsol).isNashEquilibriumOn_totalCost
    G.toKLGame fun i ↦ ?_
  have hint : Integrable (fun x₀ ↦ quadraticValue (riccatiZ G 0 i) (riccatiz G 0 i)
      (riccatiEta G 0 i) x₀) G.toKLGame.initLaw := by
    rw [ClosedLoopKLLQGGame.toKLGame_initLaw]
    exact integrable_quadraticValue_multivariateGaussian _ _ _ _ _
  refine hint.congr (ae_of_all _ fun x₀ ↦ ?_)
  change quadraticValue (riccatiZ G 0 i) (riccatiz G 0 i) (riccatiEta G 0 i) x₀ =
    (policyValue G.toKLGame i (riccatiPolicy G) 0 x₀).toReal
  rw [policyValue_riccatiPolicy hG i 0 x₀, EReal.toReal_coe]

/-- **Proposition 1 (`prop:cl_guide`) coupled Riccati and backward value equations**: summarizes
the equilibrium covariance formula, stagewise coupled Riccati equations, backward recursions
for `Z`, `z` (with the corrected signs `(K_t^i - K̃_t^i)` and `(κ_t^i - κ̃_t^i)`), and positive
definiteness of `riccatiCov`. -/
theorem closedLoop_riccatiEquations {G : ClosedLoopKLLQGGame ι T nx m} (hG : G.WellPosed)
    (hsol : G.HasUniqueRiccatiSolution) (t : Fin (T + 1)) (i : ι) :
    riccatiCov G t i =
      ((G.regWeight i)⁻¹ •
        (G.R i i t + (G.B i t)ᵀ * riccatiZ G t.succ i * G.B i t) + (G.refCov i t)⁻¹)⁻¹ ∧
    IsStageRiccatiSolution G t (riccatiZ G t.succ) (riccatiz G t.succ)
      (riccatiGain G t) (riccatiOffset G t) ∧
    riccatiZ G t.castSucc i =
      G.Q i t + ∑ j, (riccatiGain G t j)ᵀ * G.R i j t * riccatiGain G t j +
        (closedLoopA G t (riccatiGain G t))ᵀ * riccatiZ G t.succ i *
          closedLoopA G t (riccatiGain G t) +
        G.regWeight i • ((riccatiGain G t i - G.refGain i t)ᵀ * (G.refCov i t)⁻¹ *
          (riccatiGain G t i - G.refGain i t)) ∧
    riccatiz G t.castSucc i =
      ∑ j, ((riccatiGain G t j)ᵀ * G.R i j t)ᴸ (riccatiOffset G t j) +
        (closedLoopA G t (riccatiGain G t))ᵀᴸ
          (riccatiz G t.succ i +
            (riccatiZ G t.succ i)ᴸ (closedLoopDrift G t (riccatiOffset G t))) +
        G.regWeight i • (((riccatiGain G t i - G.refGain i t)ᵀ * (G.refCov i t)⁻¹)ᴸ
          (riccatiOffset G t i - G.refOffset i t)) ∧
    (riccatiCov G t i).PosDef := by
  refine ⟨by simp only [riccatiCov_def, eqCov_def, playerControlHessian_def],
    hsol.isStageRiccatiSolution t, ?_, ?_, posDef_riccatiCov hG t i⟩
  · rw [riccatiZ_castSucc, stepZ_def]
  · rw [riccatiz_castSucc, stepz_def]

end GlobalNashClosedLoop

/-! ### 2. Theorem 1 (`thm:global_nash`): Open-Loop Reference KL-LQG Games -/

section GlobalNashOpenLoop

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ℕ} {nx : Type*} [Fintype nx] [DecidableEq nx]
  {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]

/-- **Theorem 1 (`thm:global_nash`, existence & optimality)**: for an open-loop reference
`G₀ : KLLQGGame ι T nx m` satisfying `G₀.WellPosed` and `G₀.HasUniqueRiccatiSolution`,
`riccatiPolicy G₀.toClosedLoop` is a global Feedback Nash Equilibrium of `G₀.toKLGame`. -/
theorem openLoop_riccatiPolicy_isFeedbackNashEquilibrium {G₀ : KLLQGGame ι T nx m}
    (hG₀ : G₀.WellPosed) (hsol : G₀.HasUniqueRiccatiSolution) :
    IsFeedbackNashEquilibrium G₀.toKLGame (fun i ↦ admissibleLQGPolicies T nx (m i))
      (riccatiPolicy G₀.toClosedLoop) := by
  have hsol' : G₀.toClosedLoop.HasUniqueRiccatiSolution :=
    (ClosedLoopKLLQGGame.hasUniqueRiccatiSolution_iff).mpr
      ((KLLQGGame.hasUniqueRiccatiSolution_iff).mp hsol)
  simpa only [KLLQGGame.toKLGame_def] using
    closedLoop_riccatiPolicy_isFeedbackNashEquilibrium hG₀.toClosedLoop hsol'

/-- **Theorem 1 (`thm:global_nash`, uniqueness)**: `riccatiPolicy G₀.toClosedLoop` is the unique
global Feedback Nash Equilibrium of `G₀.toKLGame` over `admissibleLQGPolicies`. -/
theorem openLoop_existsUnique_feedbackNashEquilibrium {G₀ : KLLQGGame ι T nx m}
    (hG₀ : G₀.WellPosed) (hsol : G₀.HasUniqueRiccatiSolution) :
    ∃! polStar : ∀ i, Fin (T + 1) → Kernel (𝔼 nx) (𝔼 (m i)),
      IsFeedbackNashEquilibrium G₀.toKLGame (fun i ↦ admissibleLQGPolicies T nx (m i)) polStar := by
  have hsol' : G₀.toClosedLoop.HasUniqueRiccatiSolution :=
    (ClosedLoopKLLQGGame.hasUniqueRiccatiSolution_iff).mpr
      ((KLLQGGame.hasUniqueRiccatiSolution_iff).mp hsol)
  simpa only [KLLQGGame.toKLGame_def] using
    closedLoop_existsUnique_feedbackNashEquilibrium hG₀.toClosedLoop hsol'

/-- Static game-theoretic Nash equilibrium on `totalCost` (`GameTheory.IsNashEquilibriumOn`) for
an open-loop reference KL-LQG game. -/
theorem openLoop_isNashEquilibriumOn_totalCost {G₀ : KLLQGGame ι T nx m}
    (hG₀ : G₀.WellPosed) (hsol : G₀.HasUniqueRiccatiSolution) :
    IsNashEquilibriumOn (fun i ↦ admissibleLQGPolicies T nx (m i))
      (fun i pol ↦ OrderDual.toDual (totalCost G₀.toKLGame i pol))
      (riccatiPolicy G₀.toClosedLoop) := by
  have hsol' : G₀.toClosedLoop.HasUniqueRiccatiSolution :=
    (ClosedLoopKLLQGGame.hasUniqueRiccatiSolution_iff).mpr
      ((KLLQGGame.hasUniqueRiccatiSolution_iff).mp hsol)
  simpa only [KLLQGGame.toKLGame_def] using
    closedLoop_isNashEquilibriumOn_totalCost hG₀.toClosedLoop hsol'

/-- **Theorem 1 (`thm:global_nash`) coupled Riccati and backward value equations**: summarizes the
equilibrium covariance formula, stagewise coupled Riccati equations, backward recursions for
`Z`, `z` (with the corrected sign `+ λ^i K_t^{i⊤} (Σ̃_t^i)⁻¹ (κ_t^i + μ̃_t^i)`), and positive
definiteness of `riccatiCov`. -/
theorem openLoop_riccatiEquations {G₀ : KLLQGGame ι T nx m} (hG₀ : G₀.WellPosed)
    (hsol : G₀.HasUniqueRiccatiSolution) (t : Fin (T + 1)) (i : ι) :
    riccatiCov G₀.toClosedLoop t i =
      ((G₀.regWeight i)⁻¹ •
        (G₀.R i i t + (G₀.B i t)ᵀ * riccatiZ G₀.toClosedLoop t.succ i * G₀.B i t) +
        (G₀.refCov i t)⁻¹)⁻¹ ∧
    IsStageRiccatiSolution G₀.toClosedLoop t
      (riccatiZ G₀.toClosedLoop t.succ) (riccatiz G₀.toClosedLoop t.succ)
      (riccatiGain G₀.toClosedLoop t) (riccatiOffset G₀.toClosedLoop t) ∧
    riccatiZ G₀.toClosedLoop t.castSucc i =
      G₀.Q i t + ∑ j, (riccatiGain G₀.toClosedLoop t j)ᵀ * G₀.R i j t *
        riccatiGain G₀.toClosedLoop t j +
      (closedLoopA G₀.toClosedLoop t (riccatiGain G₀.toClosedLoop t))ᵀ *
        riccatiZ G₀.toClosedLoop t.succ i *
        closedLoopA G₀.toClosedLoop t (riccatiGain G₀.toClosedLoop t) +
      G₀.regWeight i • ((riccatiGain G₀.toClosedLoop t i)ᵀ * (G₀.refCov i t)⁻¹ *
        riccatiGain G₀.toClosedLoop t i) ∧
    riccatiz G₀.toClosedLoop t.castSucc i =
      ∑ j, ((riccatiGain G₀.toClosedLoop t j)ᵀ * G₀.R i j t)ᴸ
          (riccatiOffset G₀.toClosedLoop t j) +
        (closedLoopA G₀.toClosedLoop t (riccatiGain G₀.toClosedLoop t))ᵀᴸ
          (riccatiz G₀.toClosedLoop t.succ i +
            (riccatiZ G₀.toClosedLoop t.succ i)ᴸ
              (closedLoopDrift G₀.toClosedLoop t (riccatiOffset G₀.toClosedLoop t))) +
        G₀.regWeight i • (((riccatiGain G₀.toClosedLoop t i)ᵀ * (G₀.refCov i t)⁻¹)ᴸ
          (riccatiOffset G₀.toClosedLoop t i + G₀.refMean i t)) ∧
    (riccatiCov G₀.toClosedLoop t i).PosDef := by
  have hsol' : G₀.toClosedLoop.HasUniqueRiccatiSolution :=
    (ClosedLoopKLLQGGame.hasUniqueRiccatiSolution_iff).mpr
      ((KLLQGGame.hasUniqueRiccatiSolution_iff).mp hsol)
  refine ⟨by
      simp only [riccatiCov_def, eqCov_def, playerControlHessian_def,
        KLLQGGame.toClosedLoop_regWeight, KLLQGGame.toClosedLoop_R, KLLQGGame.toClosedLoop_B,
        KLLQGGame.toClosedLoop_refCov],
    hsol'.isStageRiccatiSolution t, ?_, ?_, posDef_riccatiCov hG₀.toClosedLoop t i⟩
  · rw [riccatiZ_castSucc, stepZ_toClosedLoop]
  · rw [riccatiz_castSucc, stepz_toClosedLoop]

end GlobalNashOpenLoop

end Papers.arxiv_2402_14174
