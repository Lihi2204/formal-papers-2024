module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Riccardo Grazzi, Massimiliano Pontil, and Saverio Salzo, "Nonsmooth Implicit Differentiation:
Deterministic and Stochastic Convergence Rates", arXiv:2403.11687 (v1),
https://arxiv.org/abs/2403.11687v1. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2403_11687.StochasticRates

/-!
# Nonsmooth Stochastic Implicit Differentiation Algorithm and Sample Complexity

Formalizes the Nonsmooth Stochastic Implicit Differentiation algorithm `nsidOutput` (`alg:nsid`),
its uniform single-iterate MSE bound, and its convergence rate and sample complexity
(`cor:nsidrate`) for `arXiv:2403.11687v1` (Section 5 and Appendix D).

## Main declarations

- `Papers.arxiv_2403_11687.nsidOutput`: NSID algorithm output
  $\hat{\jmath} := \partial_2 \bar{\Phi}(w, \lambda)^\top v_k$ (`alg:nsid`).
- `Papers.arxiv_2403_11687.nsidOutput_mse_uniform`: uniform MSE bound for `nsidOutput` across
  bounded inner errors and random target vectors $y$.
- `Papers.arxiv_2403_11687.nsid_alg_rate`: NSID convergence rate and sample complexity
  (Theorem `cor:nsidrate`).

## Source correspondence

- `main.tex` (`arXiv:2403.11687v1`):
  - Algorithm `alg:nsid` (lines 607–619): `Papers.arxiv_2403_11687.nsidOutput`.
  - Theorem `cor:nsidrate` (lines 634–644, proof lines 1483–1485):
    `Papers.arxiv_2403_11687.nsidOutput_mse_uniform` and
    `Papers.arxiv_2403_11687.nsid_alg_rate`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_11687

open Set Filter Metric MeasureTheory ProbabilityTheory TopologicalSpace Topology
open scoped RealInnerProductSpace ENNReal

/-! ### NSID Algorithm (`alg:nsid`) -/

/-- Output $\hat{\jmath} := \partial_2 \bar{\Phi}(w, \lambda)^\top v_k$ of the nonsmooth
stochastic implicit differentiation algorithm (`alg:nsid`) given inner iterate $w$, target $y$,
step sizes $\eta$, mini-batch $\bm{\xi}^{(1)}$, and linear-system sample sequence
$\bm{\xi}^{(2)}$. -/
noncomputable def nsidOutput {D : Real.OMinimalStructure} {d m rT rG J : ℕ}
    (C : AssContlip D d m rT rG) {Ξ : Type*}
    (tHat : Ξ → EucSum d m → Euc d)
    (tHatDeriv : Ξ → EucSum d m → (EucSum d m →L[ℝ] Euc d))
    (l : Euc m) (wVal yVal : Euc d) (η : ℕ → ℝ) (xBatch₁ : Fin J → Ξ)
    (xSeq₂ : ℕ → Ξ) (k : ℕ) : Euc m :=
  let uBar := tBar tHat xBatch₁ (pair2 wVal l)
  let vk := lsSolverIterate C tHatDeriv l wVal uBar yVal η xSeq₂ k
  (dPhi₂Bar C tHat tHatDeriv xBatch₁ wVal l).adjoint vk

lemma nsidOutput_def {D : Real.OMinimalStructure} {d m rT rG J : ℕ}
    (C : AssContlip D d m rT rG) {Ξ : Type*}
    (tHat : Ξ → EucSum d m → Euc d)
    (tHatDeriv : Ξ → EucSum d m → (EucSum d m →L[ℝ] Euc d))
    (l : Euc m) (wVal yVal : Euc d) (η : ℕ → ℝ) (xBatch₁ : Fin J → Ξ)
    (xSeq₂ : ℕ → Ξ) :
    nsidOutput C tHat tHatDeriv l wVal yVal η xBatch₁ xSeq₂ = fun k ↦
      (dPhi₂Bar C tHat tHatDeriv xBatch₁ wVal l).adjoint
        (lsSolverIterate C tHatDeriv l wVal (tBar tHat xBatch₁ (pair2 wVal l))
          yVal η xSeq₂ k) := by rfl

@[simp] lemma nsidOutput_apply {D : Real.OMinimalStructure} {d m rT rG J : ℕ}
    (C : AssContlip D d m rT rG) {Ξ : Type*}
    (tHat : Ξ → EucSum d m → Euc d)
    (tHatDeriv : Ξ → EucSum d m → (EucSum d m →L[ℝ] Euc d))
    (l : Euc m) (wVal yVal : Euc d) (η : ℕ → ℝ) (xBatch₁ : Fin J → Ξ)
    (xSeq₂ : ℕ → Ξ) (k : ℕ) :
    nsidOutput C tHat tHatDeriv l wVal yVal η xBatch₁ xSeq₂ k =
      (dPhi₂Bar C tHat tHatDeriv xBatch₁ wVal l).adjoint
        (lsSolverIterate C tHatDeriv l wVal (tBar tHat xBatch₁ (pair2 wVal l))
          yVal η xSeq₂ k) := by rfl

/-! ### Measurability and $L^2$ Integrability of the Linear-System Solver -/

private noncomputable def lsStepOp {D : Real.OMinimalStructure} {d m rT rG : ℕ}
    (C : AssContlip D d m rT rG) {Ξ : Type*}
    (tHatDeriv : Ξ → EucSum d m → (EucSum d m →L[ℝ] Euc d))
    (l : Euc m) (u₁ u₂ : Euc d) (x : Ξ) : Euc d →L[ℝ] Euc d :=
  (block₁ (tHatDeriv x (pair2 u₁ l))).adjoint.comp (block₁ (C.gDerivSel (pair2 u₂ l))).adjoint

private lemma measurable_lsSolverIterate {D : Real.OMinimalStructure} {d m rT rG : ℕ}
    (C : AssContlip D d m rT rG) {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ξ : Ω → Ξ} (V : AssVariance C μ ξ) (l : Euc m) (η : ℕ → ℝ) (k : ℕ) :
    Measurable (fun p : Euc d × Euc d × Euc d × (ℕ → Ξ) ↦
      lsSolverIterate C V.tHatDeriv l p.1 p.2.1 p.2.2.1 η p.2.2.2 k) := by
  induction k with
  | zero =>
    rw [show (fun p : Euc d × Euc d × Euc d × (ℕ → Ξ) ↦
        lsSolverIterate C V.tHatDeriv l p.1 p.2.1 p.2.2.1 η p.2.2.2 0) = fun _ ↦ 0 by
      ext p; simp [lsSolverIterate_def]]
    exact @measurable_const (Euc d) (Euc d × Euc d × Euc d × (ℕ → Ξ)) _ _ 0
  | succ k ih =>
    rw [show (fun p : Euc d × Euc d × Euc d × (ℕ → Ξ) ↦
        lsSolverIterate C V.tHatDeriv l p.1 p.2.1 p.2.2.1 η p.2.2.2 (k + 1)) =
        fun p ↦ (1 - η k) • lsSolverIterate C V.tHatDeriv l p.1 p.2.1 p.2.2.1 η p.2.2.2 k +
          η k • (lsStepOp C V.tHatDeriv l p.1 p.2.1 (p.2.2.2 k)
            (lsSolverIterate C V.tHatDeriv l p.1 p.2.1 p.2.2.1 η p.2.2.2 k) + p.2.2.1) by
      ext p; simp only [lsSolverIterate_def, stochFixedPointIterate_succ, lsStepOp]]
    have hp1 : Measurable (fun p : Euc d × Euc d × Euc d × (ℕ → Ξ) ↦ p.1) := measurable_fst
    have hp2 : Measurable (fun p : Euc d × Euc d × Euc d × (ℕ → Ξ) ↦ p.2.1) :=
      measurable_fst.comp measurable_snd
    have hp3 : Measurable (fun p : Euc d × Euc d × Euc d × (ℕ → Ξ) ↦ p.2.2.1) :=
      measurable_fst.comp (measurable_snd.comp measurable_snd)
    have hp4 : Measurable (fun p : Euc d × Euc d × Euc d × (ℕ → Ξ) ↦ p.2.2.2 k) :=
      (measurable_pi_apply k).comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
    have htHat := ContinuousLinearMap.adjoint.continuous.measurable.comp
      (continuous_block₁.measurable.comp
        (V.measurable_tHatDeriv.comp (hp4.prodMk (hp1.prodMk (measurable_const (a := l))))))
    have hgSel := ContinuousLinearMap.adjoint.continuous.measurable.comp
      (continuous_block₁.measurable.comp
        (C.measurable_gDerivSel.comp (hp2.prodMk (measurable_const (a := l)))))
    have hop := (ContinuousLinearMap.compL ℝ (Euc d) (Euc d) (Euc d)).continuous₂.measurable.comp
      (htHat.prodMk hgSel)
    have happly := (ContinuousLinearMap.id ℝ (Euc d →L[ℝ] Euc d)).continuous₂.measurable.comp
      (hop.prodMk ih)
    exact (ih.const_smul (1 - η k)).add ((happly.add hp3).const_smul (η k))

private lemma memLp_lsSolverIterate {D : Real.OMinimalStructure} {d m rT rG : ℕ}
    (C : AssContlip D d m rT rG) {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : Ω → Ξ} (V : AssVariance C μ ξ)
    (l : Euc m) (η : ℕ → ℝ) {ξ₂ : ℕ → Ω → Ξ} (hξ₂_meas : ∀ i : ℕ, Measurable (ξ₂ i))
    (hξ₂_indep : iIndepFun ξ₂ μ) (hξ₂_law : ∀ i : ℕ, μ.map (ξ₂ i) = μ.map ξ)
    (u₁ u₂ yVal : Euc d) (k : ℕ) :
    MemLp (fun ω ↦ lsSolverIterate C V.tHatDeriv l u₁ u₂ yVal η (fun i ↦ ξ₂ i ω) k) 2 μ := by
  let F : ℕ → MeasurableSpace Ω := fun i ↦ TauCeti.Probability.blockSigma ξ₂ {j : ℕ | j < i}
  set B₁adj : Euc d →L[ℝ] Euc d := (block₁ (C.gDerivSel (pair2 u₂ l))).adjoint
  let v : ℕ → Ω → Euc d := fun i ω ↦
    lsSolverIterate C V.tHatDeriv l u₁ u₂ yVal η (fun j ↦ ξ₂ j ω) i
  have hlin : Continuous (fun A : EucSum d m →L[ℝ] Euc d ↦ (block₁ A).adjoint.comp B₁adj) :=
    ((ContinuousLinearMap.compL ℝ (Euc d) (Euc d) (Euc d)).flip B₁adj).continuous.comp
      (ContinuousLinearMap.adjoint.continuous.comp continuous_block₁)
  have hOp_meas : Measurable (lsStepOp C V.tHatDeriv l u₁ u₂) := hlin.measurable.comp
    (V.measurable_tHatDeriv.comp (measurable_id.prodMk (measurable_const (a := (u₁, l)))))
  have hv_meas_F : ∀ i : ℕ, Measurable[F i] (v i) := by
    intro i; induction i with
    | zero =>
      rw [show v 0 = fun _ ↦ (0 : Euc d) by ext ω; simp [v, lsSolverIterate_def]]
      exact measurable_const (a := (0 : Euc d))
    | succ i ih =>
      have hv_prev : Measurable[F (i + 1)] (v i) :=
        ih.mono (TauCeti.Probability.blockSigma_mono fun _ hj ↦ Nat.lt_succ_of_lt hj) le_rfl
      have hξ_curr : Measurable[F (i + 1)] (ξ₂ i) :=
        TauCeti.Probability.measurable_blockSigma_of_mem (Nat.lt_succ_self i)
      have happ : Measurable[F (i + 1)] (fun ω ↦ lsStepOp C V.tHatDeriv l u₁ u₂ (ξ₂ i ω) (v i ω)) :=
        (ContinuousLinearMap.id ℝ (Euc d →L[ℝ] Euc d)).continuous₂.measurable.comp
          ((hOp_meas.comp hξ_curr).prodMk hv_prev)
      rw [show v (i + 1) = fun ω ↦
          (1 - η i) • v i ω + η i • (lsStepOp C V.tHatDeriv l u₁ u₂ (ξ₂ i ω) (v i ω) + yVal) by
        ext ω; simp only [v, lsSolverIterate_def, stochFixedPointIterate_succ, lsStepOp]]
      exact (hv_prev.const_smul (1 - η i)).add
        ((happ.add (measurable_const (a := yVal))).const_smul (η i))
  have hv_meas : ∀ i : ℕ, Measurable (v i) := fun i ↦
    (hv_meas_F i).mono (TauCeti.Probability.blockSigma_le _ fun j _ ↦ hξ₂_meas j) le_rfl
  induction k with
  | zero =>
    change MemLp (v 0) 2 μ
    rw [show v 0 = fun _ ↦ (0 : Euc d) by ext ω; simp [v, lsSolverIterate_def]]
    exact memLp_const 0
  | succ k ih =>
    have hdisj : Disjoint ({k} : Set ℕ) {j : ℕ | j < k} :=
      Set.disjoint_singleton_left.mpr (lt_irrefl k)
    have hind_σ := TauCeti.Probability.indep_blockSigma_of_disjoint hξ₂_indep hξ₂_meas hdisj
    have hsing : TauCeti.Probability.blockSigma ξ₂ {k} =
        MeasurableSpace.comap (ξ₂ k) inferInstance := by simp [TauCeti.Probability.blockSigma_def]
    rw [hsing] at hind_σ
    have hind_v_ξ : IndepFun (v k) (ξ₂ k) μ :=
      indep_of_indep_of_le hind_σ.symm (hv_meas_F k).comap_le le_rfl
    have hprod_eq : μ.map (fun ω ↦ (v k ω, ξ₂ k ω)) = (μ.map (v k)).prod (μ.map ξ) := by
      rw [hind_v_ξ.map_prod_eq_prod_map_map (hv_meas k).aemeasurable (hξ₂_meas k).aemeasurable,
        hξ₂_law k]
    let step : Ω → Euc d := fun ω ↦ lsStepOp C V.tHatDeriv l u₁ u₂ (ξ₂ k ω) (v k ω)
    have hstep_meas : Measurable step :=
      (ContinuousLinearMap.id ℝ (Euc d →L[ℝ] Euc d)).continuous₂.measurable.comp
        ((hOp_meas.comp (hξ₂_meas k)).prodMk (hv_meas k))
    have hstep_lp : MemLp step 2 μ := by
      rw [memLp_two_iff_integrable_sq_norm hstep_meas.aestronglyMeasurable]
      refine ⟨(hstep_meas.norm.pow_const 2).aestronglyMeasurable, ?_⟩
      let f₁ : Euc d → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (‖z‖ ^ 2)
      let f₂ : Ξ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (‖B₁adj‖ ^ 2 * ‖V.tHatDeriv x (pair2 u₁ l)‖ ^ 2)
      have hf₁_meas : Measurable f₁ :=
        ENNReal.continuous_ofReal.measurable.comp (measurable_id.norm.pow_const 2)
      have hf₂_meas : Measurable f₂ := ENNReal.continuous_ofReal.measurable.comp
        (measurable_const.mul ((V.measurable_tHatDeriv.comp
          (measurable_id.prodMk (measurable_const (a := (u₁, l))))).norm.pow_const 2))
      have hpt : ∀ ω, ‖‖step ω‖ ^ 2‖ₑ ≤ f₁ (v k ω) * f₂ (ξ₂ k ω) := by
        intro ω; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _),
          ← ENNReal.ofReal_mul (sq_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hstep_le : ‖step ω‖ ≤ ‖V.tHatDeriv (ξ₂ k ω) (pair2 u₁ l)‖ * ‖B₁adj‖ * ‖v k ω‖ :=
          (ContinuousLinearMap.le_opNorm _ _).trans ((mul_le_mul_of_nonneg_right
            (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)).trans
            (by rw [norm_adjoint]; gcongr; exact norm_block₁_le _))
        exact (sq_le_sq' (by linarith [norm_nonneg (step ω)]) hstep_le).trans_eq (by ring)
      have hv_lt : ∫⁻ z, f₁ z ∂(μ.map (v k)) < ⊤ := by
        rw [lintegral_map hf₁_meas (hv_meas k)]
        have hint_v := (memLp_two_iff_integrable_sq_norm ih.aestronglyMeasurable).1 ih
        change ∫⁻ ω, ENNReal.ofReal (‖v k ω‖ ^ 2) ∂μ < ⊤
        rw [← ofReal_integral_eq_lintegral_ofReal hint_v (ae_of_all μ fun _ ↦ sq_nonneg _)]
        exact ENNReal.ofReal_lt_top
      have ht_lt : ∫⁻ x, f₂ x ∂(μ.map ξ) < ⊤ := by
        rw [lintegral_map hf₂_meas V.measurable_ξ]
        have hint_c := ((memLp_two_iff_integrable_sq_norm
          (V.memLp_tHatDeriv u₁ l).aestronglyMeasurable).1 (V.memLp_tHatDeriv u₁ l)).const_mul
          (‖B₁adj‖ ^ 2)
        change ∫⁻ ω, ENNReal.ofReal (‖B₁adj‖ ^ 2 * ‖V.tHatDeriv (ξ ω) (pair2 u₁ l)‖ ^ 2) ∂μ < ⊤
        rw [← ofReal_integral_eq_lintegral_ofReal hint_c
          (ae_of_all μ fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))]
        exact ENNReal.ofReal_lt_top
      have hmap := lintegral_map (μ := μ) ((hf₁_meas.comp measurable_fst).mul
        (hf₂_meas.comp measurable_snd)) ((hv_meas k).prodMk (hξ₂_meas k))
      simp only [Function.comp_apply, Pi.mul_apply] at hmap
      refine (lintegral_mono hpt).trans_lt ?_
      rw [← hmap, hprod_eq, lintegral_prod_mul hf₁_meas.aemeasurable hf₂_meas.aemeasurable]
      exact ENNReal.mul_lt_top hv_lt ht_lt
    change MemLp (v (k + 1)) 2 μ
    rw [show v (k + 1) = fun ω ↦ (1 - η k) • v k ω + η k • (step ω + yVal) by
      ext ω; simp only [v, lsSolverIterate_def, stochFixedPointIterate_succ, step, lsStepOp]]
    exact (ih.const_smul (1 - η k)).add ((hstep_lp.add (memLp_const yVal)).const_smul (η k))

private lemma condExp_sq_comap_const_le {Ω α : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace α] {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}
    (c : α) {w : Ω → Euc d} (hw : Measurable w) {y : Ω → Euc d} {b : ℝ}
    (hcond : μ[fun ω ↦ ‖y ω‖ ^ 2 | MeasurableSpace.comap w inferInstance] ≤ᵐ[μ] fun _ ↦ b ^ 2) :
    μ[fun ω ↦ ‖y ω‖ ^ 2 | MeasurableSpace.comap (fun _ : Ω ↦ c) inferInstance] ≤ᵐ[μ]
      fun _ ↦ b ^ 2 := by
  have hbot : MeasurableSpace.comap (fun _ : Ω ↦ c) inferInstance = (⊥ : MeasurableSpace Ω) := by
    refine le_antisymm (fun s hs ↦ ?_) bot_le
    rcases hs with ⟨u, _, rfl⟩
    by_cases hc : c ∈ u
    · convert @MeasurableSet.univ Ω ⊥; ext ω; simp [hc]
    · convert @MeasurableSet.empty Ω ⊥; ext ω; simp [hc]
  have hint_le : ∫ ω, ‖y ω‖ ^ 2 ∂μ ≤ b ^ 2 := by
    rw [← integral_condExp hw.comap_le]
    exact (integral_mono_ae integrable_condExp (integrable_const (b ^ 2)) hcond).trans_eq
      (by rw [integral_const, probReal_univ, one_smul])
  rw [hbot, condExp_bot]
  exact ae_of_all μ fun _ ↦ by simpa [probReal_univ] using hint_le

/-! ### Uniform Single-Iterate Bound and Convergence Rate (`cor:nsidrate`) -/

/-- Uniform MSE bound for `nsidOutput` (`alg:nsid`) across any inner iterate $w$ with
$\mathbb{E}\lVert w - w(\lambda)\rVert^2 \le \rho \le R_\rho$ and any random target vector $y$
with $\mathbb{E}[\lVert y \rVert^2 \mid w] \le b^2$. -/
theorem nsidOutput_mse_uniform {D : Real.OMinimalStructure} {d m rT rG : ℕ}
    {C : AssContlip D d m rT rG} {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : Ω → Ξ} (V : AssVariance C μ ξ)
    {l : Euc m} (hl : l ∈ C.Λ) {R_rho : ℝ} (hR_rho : 0 ≤ R_rho) :
    let κ : ℝ := (1 - C.q)⁻¹
    let β : ℝ := 2 / (1 - C.q ^ 2)
    let γ : ℝ := 2 * (1 + 2 * V.sigmaDeriv1 / (1 - C.q) ^ 2) / (1 - C.q ^ 2)
    let η : ℕ → ℝ := fun j ↦ β / (γ + j)
    ∃ M ≥ 0, ∀ {ρ : ℝ}, 0 ≤ ρ → ρ ≤ R_rho →
      ∀ (w : Ω → Euc d), Measurable w → MemLp w 2 μ →
        ∫ ω, ‖w ω - C.fixedPointSol l‖ ^ 2 ∂μ ≤ ρ →
      ∀ (y : Ω → Euc d), Measurable y → MemLp y 2 μ →
      ∀ {b : ℝ}, 0 ≤ b →
        (μ[fun ω ↦ ‖y ω‖ ^ 2 | MeasurableSpace.comap w inferInstance] ≤ᵐ[μ] fun _ ↦ b ^ 2) →
      ∀ {k J : ℕ}, 1 ≤ k → 1 ≤ J →
      ∀ (ξ₁ : Fin J → Ω → Ξ) (ξ₂ : ℕ → Ω → Ξ),
        (∀ j : Fin J, Measurable (ξ₁ j)) → iIndepFun ξ₁ μ →
        (∀ j : Fin J, μ.map (ξ₁ j) = μ.map ξ) →
        (∀ i : ℕ, Measurable (ξ₂ i)) → iIndepFun ξ₂ μ →
        (∀ i : ℕ, μ.map (ξ₂ i) = μ.map ξ) →
        IndepFun (fun ω ↦ (w ω, y ω)) (fun ω j ↦ ξ₁ j ω) μ →
        IndepFun (fun ω ↦ (w ω, y ω, fun j ↦ ξ₁ j ω)) (fun ω i ↦ ξ₂ i ω) μ →
        let est := fun ω ↦
          nsidOutput C V.tHat V.tHatDeriv l (w ω) (y ω) η
            (fun j ↦ ξ₁ j ω) (fun i ↦ ξ₂ i ω) k
        Integrable (fun ω ↦ excess ({est ω} : Set (Euc m))
          ((fun X : Euc m →L[ℝ] Euc d ↦ X.adjoint (y ω)) '' C.impConservativeDeriv l) ^ 2) μ ∧
        ∫ ω, excess ({est ω} : Set (Euc m))
          ((fun X : Euc m →L[ℝ] Euc d ↦ X.adjoint (y ω)) '' C.impConservativeDeriv l) ^ 2 ∂μ ≤
          M * b ^ 2 * (κ ^ 5 / k + κ ^ 4 * ((J : ℝ)⁻¹ + ρ)) := by
  dsimp only
  have hlO : l ∈ C.openLambda := C.subset_O hl
  set κ : ℝ := (1 - C.q)⁻¹
  set β : ℝ := 2 / (1 - C.q ^ 2)
  set γ : ℝ := 2 * (1 + 2 * V.sigmaDeriv1 / (1 - C.q) ^ 2) / (1 - C.q ^ 2)
  set η : ℕ → ℝ := fun j ↦ β / (γ + j)
  have h1q_pos : 0 < 1 - C.q := sub_pos.mpr C.q_lt_one
  let sigma : ℕ → ℝ := fun i ↦
    if i = 0 then κ ^ 2 else (1 / (i : ℝ)) * (2 * (1 + 4 * V.sigmaDeriv1) / (1 - C.q) ^ 5)
  have hsigma_nonneg : ∀ i : ℕ, 0 ≤ sigma i := fun i ↦ by
    have := V.sigmaDeriv1_nonneg; dsimp only [sigma]; split_ifs <;> positivity
  have hsigma_tendsto : Tendsto sigma atTop (𝓝 0) := by
    let c : ℝ := 2 * (1 + 4 * V.sigmaDeriv1) / (1 - C.q) ^ 5
    have hlim : Tendsto (fun i : ℕ ↦ (i : ℝ)⁻¹ * c) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const c
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with i hi
    simp [sigma, Nat.pos_iff_ne_zero.mp hi, c, one_div]
  obtain ⟨M₀, hM₀_nonneg, hrate_uni⟩ := nsid_rate_uniform (Γ := ℕ → Ξ) V hl hR_rho
  let cσ : ℝ := max (2 * (1 + 4 * V.sigmaDeriv1)) 1
  have hcσ0 : 0 ≤ cσ := zero_le_one.trans (le_max_right _ 1)
  refine ⟨M₀ * cσ, mul_nonneg hM₀_nonneg hcσ0,
    fun {ρ} hρ0 hρR w hw_meas hw_lp hw_mse y hy_meas hy_lp {b} hb hy_cond {k J} hk hJ ξ₁ ξ₂
      hξ₁_meas hξ₁_indep hξ₁_law hξ₂_meas hξ₂_indep hξ₂_law hind₁ hind₂ ↦ ?_⟩
  let rhoSeq : ℕ → ℝ := fun s ↦ if s = 0 then ρ else 0
  have hrho_tendsto : Tendsto rhoSeq atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with s hs
    simp [rhoSeq, Nat.pos_iff_ne_zero.mp hs]
  let wSeq : ℕ → Ω → Euc d := fun s ↦ if s = 0 then w else fun _ ↦ C.fixedPointSol l
  let N : AssNew (Γ := ℕ → Ξ) C l μ :=
    { rho := rhoSeq, sigma := sigma, b := b,
      rho_nonneg := fun s ↦ by dsimp only [rhoSeq]; split_ifs <;> positivity,
      sigma_nonneg := hsigma_nonneg, b_nonneg := hb,
      tendsto_rho := hrho_tendsto, tendsto_sigma := hsigma_tendsto,
      wSeq := wSeq,
      measurable_wSeq := fun s ↦ by
        dsimp only [wSeq]; split_ifs
        · exact hw_meas
        · exact measurable_const,
      memLp_wSeq := fun s ↦ by
        dsimp only [wSeq]; split_ifs
        · exact hw_lp
        · exact memLp_const _,
      mse_wSeq := fun s ↦ by
        dsimp only [wSeq, rhoSeq]; split_ifs
        · exact hw_mse
        · simp,
      y := y, measurable_y := hy_meas, memLp_y := hy_lp,
      condExp_y_sq_le := fun s ↦ by
        dsimp only [wSeq]; split_ifs
        · exact hy_cond
        · exact condExp_sq_comap_const_le (C.fixedPointSol l) hw_meas hy_cond,
      solverSeed := fun ω i ↦ ξ₂ i ω, measurable_solverSeed := measurable_pi_iff.mpr hξ₂_meas,
      vAlg := fun i u₁ u₂ yVal xSeq ↦ lsSolverIterate C V.tHatDeriv l u₁ u₂ yVal η xSeq i,
      measurable_vAlg := fun i ↦ measurable_lsSolverIterate C V l η i,
      memLp_vAlg := fun i u₁ u₂ yVal ↦
        memLp_lsSolverIterate C V l η hξ₂_meas hξ₂_indep hξ₂_law u₁ u₂ yVal i,
      mse_vAlg := fun i u₁ u₂ yVal ↦ by
        by_cases hi0 : i = 0
        · subst hi0
          simp_rw [lsSolverIterate_def, stochFixedPointIterate_zero, zero_sub, norm_neg]
          rw [integral_const, probReal_univ, one_smul]
          have hsq := (sq_le_sq₀ (norm_nonneg _) (div_nonneg (norm_nonneg _) h1q_pos.le)).mpr
            (norm_linearSystemSol_le C hlO u₁ u₂ yVal)
          exact hsq.trans_eq (by simp [sigma, κ, div_eq_mul_inv, sq]; ring)
        · exact ((linearSystem_rate V hl u₁ u₂ yVal hξ₂_meas hξ₂_indep hξ₂_law).2 i
            (Nat.pos_of_ne_zero hi0)).trans_eq (by simp [sigma, hi0]; ring) }
  have hN_rho : ∀ s : ℕ, N.rho s ≤ R_rho := fun s ↦ by
    dsimp only [N, rhoSeq]; split_ifs <;> linarith
  obtain ⟨hint, hbound⟩ := hrate_uni N hN_rho 0 k hJ ξ₁ hξ₁_meas hξ₁_indep hξ₁_law hind₁ hind₂
  simp only [nsidEst_apply, N, wSeq, rhoSeq, ↓reduceIte] at hint hbound
  simp only [nsidOutput_apply]
  refine ⟨hint, hbound.trans ?_⟩
  have hsigma_k : sigma k = 2 * (1 + 4 * V.sigmaDeriv1) * (κ ^ 5 / k) := by
    dsimp only [sigma, κ]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.pos_iff_ne_zero.mp hk))]
    field_simp [h1q_pos.ne']
  have h1 : sigma k + κ ^ 4 * ((J : ℝ)⁻¹ + ρ) ≤
      cσ * (κ ^ 5 / k + κ ^ 4 * ((J : ℝ)⁻¹ + ρ)) := by
    rw [hsigma_k]
    have hκ0 : 0 ≤ κ := inv_nonneg.mpr h1q_pos.le
    calc 2 * (1 + 4 * V.sigmaDeriv1) * (κ ^ 5 / k) + κ ^ 4 * ((J : ℝ)⁻¹ + ρ)
        = 2 * (1 + 4 * V.sigmaDeriv1) * (κ ^ 5 / k) + 1 * (κ ^ 4 * ((J : ℝ)⁻¹ + ρ)) := by ring
      _ ≤ cσ * (κ ^ 5 / k) + cσ * (κ ^ 4 * ((J : ℝ)⁻¹ + ρ)) :=
          add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ 1) (by positivity))
            (mul_le_mul_of_nonneg_right (le_max_right _ 1) (by positivity))
      _ = cσ * (κ ^ 5 / k + κ ^ 4 * ((J : ℝ)⁻¹ + ρ)) := by ring
  exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by ring)

/-- **Theorem `cor:nsidrate` (NSID Convergence Rate and Sample Complexity)**:
Under `AssContlip`, `AssVariance`, and `AssNew` (i) and (iii) with $\rho_\lambda(t) =
O(\kappa^\alpha t^{-1})$ ($\alpha > 0$), using `nsidOutput` (`alg:nsid`) with
$\beta = 2/(1 - q^2)$, $\gamma = 2(1 + 2\sigma'_1 / (1 - q)^2)/(1 - q^2)$, and
$\eta_i = \beta / (\gamma + i)$:
1. There exists $M \ge 0$ independent of $k, J, t, \bm{\xi}^{(1)}, \bm{\xi}^{(2)}$ such that for
   all $k, J, t \ge 1$,
   $$\mathbb{E}\big[\gap(\hat{\jmath}, \D{w}^{\imp}(\lambda)^\top y)^2\big]
     \le M \left(\frac{\kappa^5}{k} + \frac{\kappa^4}{J} + \frac{\kappa^{4+\alpha}}{t}\right).$$
2. If $c_1 t \le J \le C_1 t$ and $c_2 t \le k \le C_2 t$ ($c_1, c_2 > 0$), then the MSE is at
   most $\varepsilon$ once $t \ge K \kappa^{5+\alpha} \varepsilon^{-1}$, using $J + k \le
   (C_1 + C_2) t$ samples. -/
theorem nsid_alg_rate {D : Real.OMinimalStructure} {d m rT rG : ℕ}
    {C : AssContlip D d m rT rG} {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : Ω → Ξ} (V : AssVariance C μ ξ)
    {l : Euc m} (hl : l ∈ C.Λ)
    {rho : ℕ → ℝ} (hrho_nonneg : ∀ t : ℕ, 0 ≤ rho t) (hrho_tendsto : Tendsto rho atTop (𝓝 0))
    {α K_ρ : ℝ} (hα : 0 < α) (hK_ρ : 0 ≤ K_ρ)
    (hrho_rate : ∀ t : ℕ, 1 ≤ t → rho t ≤ K_ρ * (1 - C.q)⁻¹ ^ α / t)
    (wSeq : ℕ → Ω → Euc d) (hw_meas : ∀ t : ℕ, Measurable (wSeq t))
    (hw_memLp : ∀ t : ℕ, MemLp (wSeq t) 2 μ)
    (hw_mse : ∀ t : ℕ, ∫ ω, ‖wSeq t ω - C.fixedPointSol l‖ ^ 2 ∂μ ≤ rho t)
    (y : Ω → Euc d) (hy_meas : Measurable y) (hy_memLp : MemLp y 2 μ)
    {b : ℝ} (hb : 0 ≤ b)
    (hy_condExp : ∀ t : ℕ,
      μ[fun ω ↦ ‖y ω‖ ^ 2 | MeasurableSpace.comap (wSeq t) inferInstance] ≤ᵐ[μ]
        fun _ ↦ b ^ 2) :
    let κ : ℝ := (1 - C.q)⁻¹
    let β : ℝ := 2 / (1 - C.q ^ 2)
    let γ : ℝ := 2 * (1 + 2 * V.sigmaDeriv1 / (1 - C.q) ^ 2) / (1 - C.q ^ 2)
    let η : ℕ → ℝ := fun j ↦ β / (γ + j)
    (∃ M ≥ 0, ∀ {k J t : ℕ}, 1 ≤ k → 1 ≤ J → 1 ≤ t →
      ∀ (ξ₁ : Fin J → Ω → Ξ) (ξ₂ : ℕ → Ω → Ξ),
        (∀ j : Fin J, Measurable (ξ₁ j)) → iIndepFun ξ₁ μ →
        (∀ j : Fin J, μ.map (ξ₁ j) = μ.map ξ) →
        (∀ i : ℕ, Measurable (ξ₂ i)) → iIndepFun ξ₂ μ →
        (∀ i : ℕ, μ.map (ξ₂ i) = μ.map ξ) →
        IndepFun (fun ω ↦ (wSeq t ω, y ω)) (fun ω j ↦ ξ₁ j ω) μ →
        IndepFun (fun ω ↦ (wSeq t ω, y ω, fun j ↦ ξ₁ j ω)) (fun ω i ↦ ξ₂ i ω) μ →
        let est := fun ω ↦
          nsidOutput C V.tHat V.tHatDeriv l (wSeq t ω) (y ω) η
            (fun j ↦ ξ₁ j ω) (fun i ↦ ξ₂ i ω) k
        Integrable (fun ω ↦ excess ({est ω} : Set (Euc m))
          ((fun X : Euc m →L[ℝ] Euc d ↦ X.adjoint (y ω)) '' C.impConservativeDeriv l) ^ 2) μ ∧
        ∫ ω, excess ({est ω} : Set (Euc m))
          ((fun X : Euc m →L[ℝ] Euc d ↦ X.adjoint (y ω)) '' C.impConservativeDeriv l) ^ 2 ∂μ ≤
          M * (κ ^ 5 / k + κ ^ 4 / J + κ ^ (4 + α) / t)) ∧
    (∀ {c₁ c₂ C₁ C₂ : ℝ}, 0 < c₁ → 0 < c₂ →
      ∃ K ≥ 0, ∀ {ε : ℝ}, 0 < ε → ∀ {k J t : ℕ}, 1 ≤ k → 1 ≤ J → 1 ≤ t →
        c₁ * t ≤ J → (J : ℝ) ≤ C₁ * t → c₂ * t ≤ k → (k : ℝ) ≤ C₂ * t →
        K * κ ^ (5 + α) / ε ≤ t →
        ∀ (ξ₁ : Fin J → Ω → Ξ) (ξ₂ : ℕ → Ω → Ξ),
          (∀ j : Fin J, Measurable (ξ₁ j)) → iIndepFun ξ₁ μ →
          (∀ j : Fin J, μ.map (ξ₁ j) = μ.map ξ) →
          (∀ i : ℕ, Measurable (ξ₂ i)) → iIndepFun ξ₂ μ →
          (∀ i : ℕ, μ.map (ξ₂ i) = μ.map ξ) →
          IndepFun (fun ω ↦ (wSeq t ω, y ω)) (fun ω j ↦ ξ₁ j ω) μ →
          IndepFun (fun ω ↦ (wSeq t ω, y ω, fun j ↦ ξ₁ j ω)) (fun ω i ↦ ξ₂ i ω) μ →
          let est := fun ω ↦
            nsidOutput C V.tHat V.tHatDeriv l (wSeq t ω) (y ω) η
              (fun j ↦ ξ₁ j ω) (fun i ↦ ξ₂ i ω) k
          Integrable (fun ω ↦ excess ({est ω} : Set (Euc m))
            ((fun X : Euc m →L[ℝ] Euc d ↦ X.adjoint (y ω)) '' C.impConservativeDeriv l) ^ 2) μ ∧
          ∫ ω, excess ({est ω} : Set (Euc m))
            ((fun X : Euc m →L[ℝ] Euc d ↦ X.adjoint (y ω)) '' C.impConservativeDeriv l) ^ 2 ∂μ ≤
            ε ∧
          (J : ℝ) + k ≤ (C₁ + C₂) * t) := by
  dsimp only
  set κ : ℝ := (1 - C.q)⁻¹
  set β : ℝ := 2 / (1 - C.q ^ 2)
  set γ : ℝ := 2 * (1 + 2 * V.sigmaDeriv1 / (1 - C.q) ^ 2) / (1 - C.q ^ 2)
  set η : ℕ → ℝ := fun j ↦ β / (γ + j)
  have h1q_pos : 0 < 1 - C.q := sub_pos.mpr C.q_lt_one
  have hκ_ge1 : 1 ≤ κ := (one_le_inv₀ h1q_pos).mpr (by linarith [C.q_nonneg])
  have hκ_pos : 0 < κ := zero_lt_one.trans_le hκ_ge1
  have hκ0 : 0 ≤ κ := hκ_pos.le
  obtain ⟨R₀, hR₀⟩ := hrho_tendsto.bddAbove_range
  obtain ⟨M₁, hM₁0, huni⟩ := nsidOutput_mse_uniform V hl (le_max_right R₀ 0)
  let cRate : ℝ := max 1 K_ρ
  have hcRate0 : 0 ≤ cRate := hK_ρ.trans (le_max_right 1 K_ρ)
  let M : ℝ := M₁ * b ^ 2 * cRate
  have hM0 : 0 ≤ M := by dsimp only [M]; positivity
  have hrate1 : ∀ {k J t : ℕ}, 1 ≤ k → 1 ≤ J → 1 ≤ t →
      ∀ (ξ₁ : Fin J → Ω → Ξ) (ξ₂ : ℕ → Ω → Ξ),
        (∀ j : Fin J, Measurable (ξ₁ j)) → iIndepFun ξ₁ μ →
        (∀ j : Fin J, μ.map (ξ₁ j) = μ.map ξ) →
        (∀ i : ℕ, Measurable (ξ₂ i)) → iIndepFun ξ₂ μ →
        (∀ i : ℕ, μ.map (ξ₂ i) = μ.map ξ) →
        IndepFun (fun ω ↦ (wSeq t ω, y ω)) (fun ω j ↦ ξ₁ j ω) μ →
        IndepFun (fun ω ↦ (wSeq t ω, y ω, fun j ↦ ξ₁ j ω)) (fun ω i ↦ ξ₂ i ω) μ →
        let est := fun ω ↦
          nsidOutput C V.tHat V.tHatDeriv l (wSeq t ω) (y ω) η
            (fun j ↦ ξ₁ j ω) (fun i ↦ ξ₂ i ω) k
        Integrable (fun ω ↦ excess ({est ω} : Set (Euc m))
          ((fun X : Euc m →L[ℝ] Euc d ↦ X.adjoint (y ω)) '' C.impConservativeDeriv l) ^ 2) μ ∧
        ∫ ω, excess ({est ω} : Set (Euc m))
          ((fun X : Euc m →L[ℝ] Euc d ↦ X.adjoint (y ω)) '' C.impConservativeDeriv l) ^ 2 ∂μ ≤
          M * (κ ^ 5 / k + κ ^ 4 / J + κ ^ (4 + α) / t) := by
    intro k J t hk hJ ht ξ₁ ξ₂ h1 h2 h3 h4 h5 h6 h7 h8
    obtain ⟨hint, hbound⟩ := huni (hrho_nonneg t)
      ((hR₀ (Set.mem_range_self t)).trans (le_max_left R₀ 0))
      (wSeq t) (hw_meas t) (hw_memLp t) (hw_mse t) y hy_meas hy_memLp hb (hy_condExp t)
      hk hJ ξ₁ ξ₂ h1 h2 h3 h4 h5 h6 h7 h8
    refine ⟨hint, hbound.trans ?_⟩
    have hrho_t : κ ^ 4 * rho t ≤ K_ρ * (κ ^ (4 + α) / t) := by
      have hpow : κ ^ (4 : ℕ) * κ ^ α = κ ^ (4 + α) := by
        rw [← Real.rpow_natCast κ 4, ← Real.rpow_add hκ_pos]; norm_num
      exact (mul_le_mul_of_nonneg_left (hrho_rate t ht) (pow_nonneg hκ0 4)).trans_eq
        (by calc κ ^ 4 * (K_ρ * κ ^ α / t) = K_ρ * ((κ ^ 4 * κ ^ α) / t) := by ring
            _ = K_ρ * (κ ^ (4 + α) / t) := by rw [hpow])
    calc M₁ * b ^ 2 * (κ ^ 5 / k + κ ^ 4 * ((J : ℝ)⁻¹ + rho t))
        = M₁ * b ^ 2 * (1 * (κ ^ 5 / k) + 1 * (κ ^ 4 / J) + κ ^ 4 * rho t) := by ring
      _ ≤ M₁ * b ^ 2 * (cRate * (κ ^ 5 / k) + cRate * (κ ^ 4 / J) + cRate * (κ ^ (4 + α) / t)) :=
          mul_le_mul_of_nonneg_left (add_le_add (add_le_add
            (mul_le_mul_of_nonneg_right (le_max_left 1 K_ρ) (by positivity))
            (mul_le_mul_of_nonneg_right (le_max_left 1 K_ρ) (by positivity)))
            (hrho_t.trans (mul_le_mul_of_nonneg_right (le_max_right 1 K_ρ) (by positivity))))
            (by positivity)
      _ = M * (κ ^ 5 / k + κ ^ 4 / J + κ ^ (4 + α) / t) := by dsimp only [M]; ring
  refine ⟨⟨M, hM0, @hrate1⟩, fun {c₁ c₂ C₁ C₂} hc₁ hc₂ ↦ ⟨M * (c₂⁻¹ + c₁⁻¹ + 1), by positivity,
    fun {ε} hε {k J t} hk hJ ht hc₁J hJC₁ hc₂k hkC₂ ht_thresh ξ₁ ξ₂ h1 h2 h3 h4 h5 h6 h7 h8 ↦ ?_⟩⟩
  obtain ⟨hint, hbound⟩ := @hrate1 k J t hk hJ ht ξ₁ ξ₂ h1 h2 h3 h4 h5 h6 h7 h8
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have hpow_nat : ∀ n : ℕ, (n : ℝ) ≤ 5 + α → κ ^ n ≤ κ ^ (5 + α) := fun n hn ↦ by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hκ_ge1 hn
  have hpow5 := hpow_nat 5 (by norm_num; linarith)
  have hpow4 := hpow_nat 4 (by norm_num; linarith)
  have hpow4a : κ ^ (4 + α) ≤ κ ^ (5 + α) := Real.rpow_le_rpow_of_exponent_le hκ_ge1 (by linarith)
  have hinv_k : (k : ℝ)⁻¹ ≤ c₂⁻¹ * (t : ℝ)⁻¹ :=
    (inv_anti₀ (mul_pos hc₂ ht_pos) hc₂k).trans_eq (mul_inv _ _)
  have hinv_J : (J : ℝ)⁻¹ ≤ c₁⁻¹ * (t : ℝ)⁻¹ :=
    (inv_anti₀ (mul_pos hc₁ ht_pos) hc₁J).trans_eq (mul_inv _ _)
  have hrate_eps : M * (κ ^ 5 / k + κ ^ 4 / J + κ ^ (4 + α) / t) ≤ ε := by
    have hpow0 : 0 ≤ κ ^ (5 + α) := Real.rpow_nonneg hκ0 _
    calc M * (κ ^ 5 / k + κ ^ 4 / J + κ ^ (4 + α) / t)
        ≤ M * (κ ^ (5 + α) * (c₂⁻¹ / t) + κ ^ (5 + α) * (c₁⁻¹ / t) + κ ^ (5 + α) / t) := by
            simp only [div_eq_mul_inv]; gcongr
      _ = (M * (c₂⁻¹ + c₁⁻¹ + 1) * κ ^ (5 + α)) / t := by ring
      _ ≤ ε := by rw [div_le_iff₀ ht_pos]; exact ((div_le_iff₀ hε).mp ht_thresh).trans_eq (by ring)
  exact ⟨hint, hbound.trans hrate_eps, by linarith⟩

end Papers.arxiv_2403_11687
