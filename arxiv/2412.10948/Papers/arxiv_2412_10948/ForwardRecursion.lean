module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Le,
   "Generative Modeling with Diffusion", arXiv:2412.10948 (v1),
   https://arxiv.org/abs/2412.10948. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2412.10948/README.md.
-/

public import «Papers».arxiv_2412_10948.OrnsteinUhlenbeck

import PaperLib.Probability.Distributions.GaussianSum
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Discrete-Time Forward Diffusion Recursion and Joint Innovation Independence

This module formalizes Section 2.2 (`\label{sec:discretize}`, Corollary 1 `\label{cor_recursive}`,
`\eqref{eq:Forward_Solution_Recursive}`, and Appendix A line 462) of Justin Le,
*"Generative Modeling with Diffusion"*, `arXiv:2412.10948v1`.

## Main declarations

* **Continuous-time Ornstein--Uhlenbeck step decompositions on `TimeGrid`**:
  * `indepFun_forwardOU1D_step_residual`, `hasLaw_forwardOU1D_step_residual`,
    `forwardOU1D_grid_step_decomposition`.
  * `indepFun_forwardOUMulti_step_residual`, `hasLaw_forwardOUMulti_step_residual`,
    `forwardOUMulti_grid_step_decomposition`.
* **Joint i.i.d.\ innovations of discretized Ornstein--Uhlenbeck (`\label{cor_recursive}`)**:
  * `Papers.«arxiv-2412.10948».forwardOU1DStepNoise`, `forwardOU1DStepNoise_def`,
    `forwardOU1DStepNoise_apply`, `hasLaw_forwardOU1DStepNoise`, `iIndepFun_forwardOU1DStepNoise`.
  * `Papers.«arxiv-2412.10948».forwardOUMultiStepNoise`, `forwardOUMultiStepNoise_def`,
    `forwardOUMultiStepNoise_apply`, `hasLaw_forwardOUMultiStepNoise`,
    `iIndepFun_forwardOUMultiStepNoise`.
* **Discrete forward Markov chain and continuous-discrete pathwise bridge**:
  * `Papers.«arxiv-2412.10948».forwardStep1D`, `forwardStep1D_def`, `forwardStep1D_apply`,
    `Papers.«arxiv-2412.10948».forwardChain1D`, `forwardChain1D_def`, `forwardChain1D_zero`,
    `forwardChain1D_succ`, `hasLaw_forwardChain1D`, `forwardOU1D_eq_forwardChain1D`.
  * `Papers.«arxiv-2412.10948».forwardStepMulti`, `forwardStepMulti_def`,
    `forwardStepMulti_apply`, `Papers.«arxiv-2412.10948».forwardChainMulti`,
    `forwardChainMulti_def`, `forwardChainMulti_zero`, `forwardChainMulti_succ`,
    `indepFun_forwardChainMulti_step`, `hasLaw_forwardChainMulti`,
    `forwardOUMulti_eq_forwardChainMulti`, `exists_forwardOUMulti_and_chain_witness`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2412.10948v1`):
* Section 2.2 Corollary 1 (`\label{cor_recursive}`, `\eqref{eq:Forward_Solution_Recursive}`) and
  Appendix A (`main.tex:462`): `forwardOU1D_grid_step_decomposition`,
  `forwardOUMulti_grid_step_decomposition`, `forwardOU1DStepNoise`, `forwardOUMultiStepNoise`,
  `hasLaw_forwardOU1DStepNoise`, `iIndepFun_forwardOU1DStepNoise`,
  `hasLaw_forwardOUMultiStepNoise`, `iIndepFun_forwardOUMultiStepNoise`, `forwardStep1D`,
  `forwardStepMulti`, `forwardChain1D`, `forwardChainMulti`, `indepFun_forwardChainMulti_step`,
  `hasLaw_forwardChain1D`, `hasLaw_forwardChainMulti`, `forwardOU1D_eq_forwardChain1D`, and
  `forwardOUMulti_eq_forwardChainMulti`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2412_10948

/-! ### Section 2.2: Discrete-Time Forward Markov Recursion (`\label{cor_recursive}`) -/

section DiscreteRecursion

private lemma timePoint_toNNReal_le (G : TimeGrid) {m n : ℕ} (hmn : m ≤ n) :
    (G.timePoint m).toNNReal ≤ (G.timePoint n).toNNReal := by
  rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (G.timePoint_nonneg m),
    Real.coe_toNNReal _ (G.timePoint_nonneg n)]
  linarith [G.timePoint_sub_nonneg hmn]

private lemma timePoint_toNNReal_sub_succ (G : TimeGrid) {n : ℕ} (hn : n < G.numSteps) :
    (((G.timePoint (n + 1)).toNNReal : ℝ≥0) : ℝ) -
      (((G.timePoint n).toNNReal : ℝ≥0) : ℝ) = G.stepSize ⟨n, hn⟩ := by
  rw [Real.coe_toNNReal _ (G.timePoint_nonneg (n + 1)),
    Real.coe_toNNReal _ (G.timePoint_nonneg n), G.timePoint_succ hn]
  ring

/-- 1D Markov transition residual independence on a `TimeGrid`: for $n < N$,
$X_{t_{n+1}} - \gamma(\Delta t_{n+1}) X_{t_n}$ is independent of $(X_{t_0}, \ldots, X_{t_n})$. -/
theorem indepFun_forwardOU1D_step_residual {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (G : TimeGrid) (x₀ : ℝ) {n : ℕ}
    (hn : n < G.numSteps) :
    IndepFun
      (fun ω ↦ forwardOU1D x₀ B (G.timePoint (n + 1)).toNNReal ω -
        G.stepGamma n hn * forwardOU1D x₀ B (G.timePoint n).toNNReal ω)
      (fun ω (k : Fin (n + 1)) ↦ forwardOU1D x₀ B (G.timePoint k).toNNReal ω) P := by
  let s : ℝ≥0 := (G.timePoint n).toNNReal
  let t : ℝ≥0 := (G.timePoint (n + 1)).toNNReal
  have hst : s ≤ t := timePoint_toNNReal_le G (Nat.le_succ n)
  have hind := hB.indepFun_sub_mean_ornsteinUhlenbeckPathwise 1 0 (Real.sqrt 2) x₀ hst
  let idx (k : Fin (n + 1)) : Set.Iic s :=
    ⟨(G.timePoint k).toNNReal, timePoint_toNNReal_le G (Fin.is_le k)⟩
  have hproj : Measurable (fun (f : Set.Iic s → ℝ) (k : Fin (n + 1)) ↦ f (idx k)) :=
    measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (idx k)
  have hind' := hind.comp measurable_id hproj
  have hts : (t : ℝ) - s = G.stepSize ⟨n, hn⟩ := timePoint_toNNReal_sub_succ G hn
  have hres_eq : (fun ω ↦ forwardOU1D x₀ B t ω - G.stepGamma n hn * forwardOU1D x₀ B s ω) =
      (fun ω ↦ ornsteinUhlenbeckPathwise 1 0 (Real.sqrt 2) x₀ B t ω -
        ornsteinUhlenbeckMean 1 0 ((t : ℝ) - s)
          (ornsteinUhlenbeckPathwise 1 0 (Real.sqrt 2) x₀ B s ω)) := by
    ext ω
    rw [forwardOU1D_apply, forwardOU1D_apply, ornsteinUhlenbeckMean_apply, hts,
      TimeGrid.stepGamma_apply, gammaSchedule_apply, neg_one_mul]
    ring
  rw [hres_eq]
  exact hind'

/-- 1D Gaussian law of the discrete step residual on a `TimeGrid`: for $n < N$,
$X_{t_{n+1}} - \gamma(\Delta t_{n+1}) X_{t_n} \sim \mathcal{N}(0, \beta(\Delta t_{n+1})^2)$. -/
theorem hasLaw_forwardOU1D_step_residual {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (G : TimeGrid) (x₀ : ℝ) {n : ℕ}
    (hn : n < G.numSteps) :
    HasLaw
      (fun ω ↦ forwardOU1D x₀ B (G.timePoint (n + 1)).toNNReal ω -
        G.stepGamma n hn * forwardOU1D x₀ B (G.timePoint n).toNNReal ω)
      (gaussianReal 0 ⟨G.stepBeta n hn ^ 2, sq_nonneg _⟩) P := by
  let s : ℝ≥0 := (G.timePoint n).toNNReal
  let t : ℝ≥0 := (G.timePoint (n + 1)).toNNReal
  have hst : s ≤ t := timePoint_toNNReal_le G (Nat.le_succ n)
  have hlaw := hB.hasLaw_sub_mean_ornsteinUhlenbeckPathwise one_pos 0 (Real.sqrt 2) x₀ hst
  have hts : (t : ℝ) - s = G.stepSize ⟨n, hn⟩ := timePoint_toNNReal_sub_succ G hn
  have hres_eq : (fun ω ↦ forwardOU1D x₀ B t ω - G.stepGamma n hn * forwardOU1D x₀ B s ω) =
      (fun ω ↦ ornsteinUhlenbeckPathwise 1 0 (Real.sqrt 2) x₀ B t ω -
        ornsteinUhlenbeckMean 1 0 ((t : ℝ) - s)
          (ornsteinUhlenbeckPathwise 1 0 (Real.sqrt 2) x₀ B s ω)) := by
    ext ω
    rw [forwardOU1D_apply, forwardOU1D_apply, ornsteinUhlenbeckMean_apply, hts,
      TimeGrid.stepGamma_apply, gammaSchedule_apply, neg_one_mul]
    ring
  have hvar : ornsteinUhlenbeckVar 1 (Real.sqrt 2) ((t : ℝ) - s) =
      ⟨G.stepBeta n hn ^ 2, sq_nonneg _⟩ := Subtype.ext <| by
    change (ornsteinUhlenbeckVar 1 (Real.sqrt 2) ((t : ℝ) - s) : ℝ) = G.stepBeta n hn ^ 2
    rw [hts, coe_ornsteinUhlenbeckVar one_pos (G.stepSize_pos ⟨n, hn⟩).le (Real.sqrt 2),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), TimeGrid.stepBeta_apply,
      betaSchedule_sq (G.stepSize_pos ⟨n, hn⟩).le, mul_one]
    ring
  rw [hres_eq, ← hvar]
  exact hlaw

/-- Standardized 1D step decomposition (`\label{cor_recursive}`): for $n < N$, defining
$Z_{n+1} = \beta(\Delta t_{n+1})^{-1}(X_{t_{n+1}} - \gamma(\Delta t_{n+1}) X_{t_n})$ yields
$X_{t_{n+1}} = \gamma(\Delta t_{n+1}) X_{t_n} + \beta(\Delta t_{n+1}) Z_{n+1}$ with
$Z_{n+1} \sim \mathcal{N}(0, 1)$ independent of $(X_{t_0}, \ldots, X_{t_n})$. -/
theorem forwardOU1D_grid_step_decomposition {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (G : TimeGrid) (x₀ : ℝ) {n : ℕ}
    (hn : n < G.numSteps) :
    let Z : Ω → ℝ := fun ω ↦ (G.stepBeta n hn)⁻¹ *
      (forwardOU1D x₀ B (G.timePoint (n + 1)).toNNReal ω -
        G.stepGamma n hn * forwardOU1D x₀ B (G.timePoint n).toNNReal ω)
    (∀ ω, forwardOU1D x₀ B (G.timePoint (n + 1)).toNNReal ω =
      G.stepGamma n hn * forwardOU1D x₀ B (G.timePoint n).toNNReal ω + G.stepBeta n hn * Z ω) ∧
    HasLaw Z (gaussianReal 0 1) P ∧
    IndepFun Z (fun ω (k : Fin (n + 1)) ↦ forwardOU1D x₀ B (G.timePoint k).toNNReal ω) P := by
  intro Z
  have hβ_pos : 0 < G.stepBeta n hn := G.stepBeta_pos n hn
  have hβ_ne : G.stepBeta n hn ≠ 0 := hβ_pos.ne'
  refine ⟨fun ω ↦ ?_, ?_, ?_⟩
  · dsimp only [Z]
    rw [← mul_assoc, mul_inv_cancel₀ hβ_ne, one_mul]
    ring
  · have hmul := gaussianReal_const_mul (hasLaw_forwardOU1D_step_residual hB G x₀ hn)
      (G.stepBeta n hn)⁻¹
    have hvar : NNReal.mk (((G.stepBeta n hn)⁻¹) ^ 2) (sq_nonneg _) *
        ⟨G.stepBeta n hn ^ 2, sq_nonneg _⟩ = 1 := Subtype.ext <| by
      change ((G.stepBeta n hn)⁻¹) ^ 2 * G.stepBeta n hn ^ 2 = 1
      field_simp
    rw [mul_zero, hvar] at hmul
    exact hmul
  · exact (indepFun_forwardOU1D_step_residual hB G x₀ hn).comp
      (measurable_const_mul _) measurable_id

private lemma iIndepFun_bool_same {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f g : Ω → α} (hfg : IndepFun f g μ) :
    iIndepFun (fun b : Bool ↦ if b then g else f) μ := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S E hE
  by_cases ht : true ∈ S <;> by_cases hf' : false ∈ S
  · have hS : S = {false, true} := by ext b; cases b <;> simp [ht, hf']
    subst hS
    simp only [Finset.prod_pair (by decide : false ≠ true), Finset.mem_insert,
      Finset.mem_singleton, iInter_iInter_eq_or_left, iInter_iInter_eq_left,
      Bool.false_eq_true, ↓reduceIte]
    exact hfg.measure_inter_preimage_eq_mul (E false) (E true)
      (by simpa using hE false (by simp)) (by simpa using hE true (by simp))
  · have hS : S = {true} := by ext b; cases b <;> simp [ht, hf']
    subst hS; simp
  · have hS : S = {false} := by ext b; cases b <;> simp [ht, hf']
    subst hS; simp
  · have hS : S = ∅ := by ext b; cases b <;> simp [ht, hf']
    subst hS; simp

/-- $d$-dimensional Markov transition residual independence on a `TimeGrid`: for $n < N$ and
independent coordinate Brownian motions,
$\mathbf{X}_{t_{n+1}} - \gamma(\Delta t_{n+1})\mathbf{X}_{t_n}$ is independent of
$(\mathbf{X}_{t_0}, \ldots, \mathbf{X}_{t_n})$. -/
theorem indepFun_forwardOUMulti_step_residual {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : Fin d → ℝ≥0 → Ω → ℝ}
    (hB : ∀ i, IsBrownianReal (B i) P) (hindB : iIndepFun (fun i ω t ↦ B i t ω) P)
    (G : TimeGrid) (x₀ : EuclideanSpace ℝ (Fin d)) {n : ℕ} (hn : n < G.numSteps) :
    IndepFun
      (fun ω ↦ forwardOUMulti x₀ B (G.timePoint (n + 1)).toNNReal ω -
        G.stepGamma n hn • forwardOUMulti x₀ B (G.timePoint n).toNNReal ω)
      (fun ω (k : Fin (n + 1)) ↦ forwardOUMulti x₀ B (G.timePoint k).toNNReal ω) P := by
  have := hindB.isProbabilityMeasure
  let U : Type := Fin (n + 1) → ℝ
  let fR (i : Fin d) (w : ℝ≥0 → ℝ) : U := fun _ ↦
    riemannLimsupPathFunctional (x₀ i) (G.timePoint (n + 1)).toNNReal w -
      G.stepGamma n hn * riemannLimsupPathFunctional (x₀ i) (G.timePoint n).toNNReal w
  let fH (i : Fin d) (w : ℝ≥0 → ℝ) : U := fun k ↦
    riemannLimsupPathFunctional (x₀ i) (G.timePoint k).toNNReal w
  have hfR_meas (i : Fin d) : Measurable (fR i) :=
    measurable_pi_iff.mpr fun _ ↦
      (measurable_riemannLimsupPathFunctional (x₀ i) _).sub
        (measurable_const.mul (measurable_riemannLimsupPathFunctional (x₀ i) _))
  have hfH_meas (i : Fin d) : Measurable (fH i) :=
    measurable_pi_iff.mpr fun k ↦ measurable_riemannLimsupPathFunctional (x₀ i) _
  let hPair (i : Fin d) : (ℝ≥0 → ℝ) → (Bool → U) := fun w b ↦ if b then fH i w else fR i w
  have hhPair_meas (i : Fin d) : Measurable (hPair i) :=
    measurable_pi_iff.mpr fun b ↦ by cases b <;> [exact hfR_meas i; exact hfH_meas i]
  have hind_pair : iIndepFun (fun i : Fin d ↦ hPair i ∘ (fun ω s ↦ B i s ω)) P :=
    hindB.comp hPair hhPair_meas
  let R₀ (i : Fin d) : Ω → ℝ := fun ω ↦
    forwardOU1D (x₀ i) (B i) (G.timePoint (n + 1)).toNNReal ω -
      G.stepGamma n hn * forwardOU1D (x₀ i) (B i) (G.timePoint n).toNNReal ω
  let H₀ (i : Fin d) : Ω → U := fun ω k ↦
    forwardOU1D (x₀ i) (B i) (G.timePoint k).toNNReal ω
  have hR₀_aem (i : Fin d) : AEMeasurable (R₀ i) P :=
    (hasLaw_forwardOU1D_step_residual (hB i) G (x₀ i) hn).aemeasurable
  have hH₀_aem (i : Fin d) : AEMeasurable (H₀ i) P :=
    AEMeasurable.of_eval fun k ↦ (hasLaw_forwardOU1D (hB i) (x₀ i) _).aemeasurable
  let Rm (i : Fin d) : Ω → U := fun ω _ ↦ (hR₀_aem i).mk (R₀ i) ω
  let Hm (i : Fin d) : Ω → U := (hH₀_aem i).mk (H₀ i)
  let X (i : Fin d) (b : Bool) : Ω → U := if b then Hm i else Rm i
  have hX_meas (i : Fin d) (b : Bool) : Measurable (X i b) := by
    cases b
    · exact measurable_pi_iff.mpr fun _ ↦ (hR₀_aem i).measurable_mk
    · exact (hH₀_aem i).measurable_mk
  have hpair_ae (i : Fin d) : (hPair i ∘ fun ω s ↦ B i s ω) =ᵐ[P] fun ω b ↦ X i b ω := by
    filter_upwards [(hB i).cont, (hR₀_aem i).ae_eq_mk, (hH₀_aem i).ae_eq_mk] with ω hBc hRmk hHmk
    ext b k
    cases b
    · simp only [Function.comp_apply, hPair, Bool.false_eq_true, ↓reduceIte, X, fR, Rm]
      rw [riemannLimsupPathFunctional_eq_forwardOU1D _ _ _ hBc,
        riemannLimsupPathFunctional_eq_forwardOU1D _ _ _ hBc, ← hRmk]
    · simp only [Function.comp_apply, hPair, ↓reduceIte, X, fH, Hm]
      rw [riemannLimsupPathFunctional_eq_forwardOU1D _ _ _ hBc]
      exact congrFun hHmk k
  have h1 : iIndepFun (fun i ω b ↦ X i b ω) P := hind_pair.congr hpair_ae
  have h2 (i : Fin d) : iIndepFun (X i) P := by
    have hind_i := indepFun_forwardOU1D_step_residual (hB i) G (x₀ i) hn
    have hind_const : IndepFun (fun ω (_ : Fin (n + 1)) ↦ R₀ i ω) (H₀ i) P :=
      hind_i.comp (measurable_pi_iff.mpr fun _ ↦ measurable_id) measurable_id
    have hind_mk : IndepFun (Rm i) (Hm i) P := hind_const.congr
      ((hR₀_aem i).ae_eq_mk.mono fun ω hω ↦ funext fun _ ↦ hω) (hH₀_aem i).ae_eq_mk
    exact iIndepFun_bool_same hind_mk
  have h_uncurry : iIndepFun (fun (p : Fin d × Bool) ω ↦ X p.1 p.2 ω) P :=
    iIndepFun_uncurry' hX_meas h1 h2
  let Sfalse : Finset (Fin d × Bool) := Finset.univ.map ⟨fun i ↦ (i, false), fun _ _ h ↦ by
    injection h⟩
  let Strue : Finset (Fin d × Bool) := Finset.univ.map ⟨fun i ↦ (i, true), fun _ _ h ↦ by
    injection h⟩
  have hdisj : Disjoint Sfalse Strue := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rcases Finset.mem_map.mp hp1 with ⟨_, _, rfl⟩
    rcases Finset.mem_map.mp hp2 with ⟨_, _, h2⟩
    cases h2
  have hind_blocks := h_uncurry.indepFun_finset Sfalse Strue hdisj
    (fun p ↦ hX_meas p.1 p.2)
  let idxF (i : Fin d) : Sfalse := ⟨(i, false), Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
  let idxT (i : Fin d) : Strue := ⟨(i, true), Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
  let φ₁ : (Sfalse → U) → EuclideanSpace ℝ (Fin d) := fun g ↦
    WithLp.toLp 2 fun i : Fin d ↦ g (idxF i) 0
  let φ₂ : (Strue → U) → (Fin (n + 1) → EuclideanSpace ℝ (Fin d)) := fun g k ↦
    WithLp.toLp 2 fun i : Fin d ↦ g (idxT i) k
  have hφ₁ : Measurable φ₁ :=
    (WithLp.measurable_toLp 2 _).comp <| measurable_pi_iff.mpr fun i ↦
      (measurable_pi_apply (0 : Fin (n + 1))).comp (measurable_pi_apply (idxF i))
  have hφ₂ : Measurable φ₂ :=
    measurable_pi_iff.mpr fun k ↦ (WithLp.measurable_toLp 2 _).comp <|
      measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply k).comp (measurable_pi_apply (idxT i))
  have hind_comp := hind_blocks.comp hφ₁ hφ₂
  refine hind_comp.congr ?_ ?_
  · filter_upwards [ae_all_iff.mpr fun i : Fin d ↦ (hR₀_aem i).ae_eq_mk] with ω hω
    ext i
    simp only [Function.comp_apply, φ₁, idxF, X, Bool.false_eq_true, ↓reduceIte, Rm,
      PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, forwardOUMulti_coord]
    exact (hω i).symm
  · filter_upwards [ae_all_iff.mpr fun i : Fin d ↦ (hH₀_aem i).ae_eq_mk] with ω hω
    ext k i
    simp only [Function.comp_apply, φ₂, idxT, X, ↓reduceIte, Hm, forwardOUMulti_coord]
    exact (congrFun (hω i) k).symm

/-- $d$-dimensional Gaussian law of the discrete step residual on a `TimeGrid`: for $n < N$ and
independent coordinate Brownian motions,
$\mathbf{X}_{t_{n+1}} - \gamma(\Delta t_{n+1})\mathbf{X}_{t_n} \sim
\mathcal{N}(\mathbf{0}, \beta(\Delta t_{n+1})^2 \mathbf{I})$. -/
theorem hasLaw_forwardOUMulti_step_residual {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : Fin d → ℝ≥0 → Ω → ℝ}
    (hB : ∀ i, IsBrownianReal (B i) P) (hindB : iIndepFun (fun i ω t ↦ B i t ω) P)
    (G : TimeGrid) (x₀ : EuclideanSpace ℝ (Fin d)) {n : ℕ} (hn : n < G.numSteps) :
    HasLaw
      (fun ω ↦ forwardOUMulti x₀ B (G.timePoint (n + 1)).toNNReal ω -
        G.stepGamma n hn • forwardOUMulti x₀ B (G.timePoint n).toNNReal ω)
      (multivariateGaussian 0 (G.stepBeta n hn ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ))) P := by
  let R₀ (i : Fin d) : Ω → ℝ := fun ω ↦
    forwardOU1D (x₀ i) (B i) (G.timePoint (n + 1)).toNNReal ω -
      G.stepGamma n hn * forwardOU1D (x₀ i) (B i) (G.timePoint n).toNNReal ω
  have hcoord (i : Fin d) : HasLaw (R₀ i)
      (gaussianReal ((0 : EuclideanSpace ℝ (Fin d)) i) ⟨G.stepBeta n hn ^ 2, sq_nonneg _⟩) P := by
    have h0 : ((0 : EuclideanSpace ℝ (Fin d)) i) = 0 := rfl
    rw [h0]
    exact hasLaw_forwardOU1D_step_residual (hB i) G (x₀ i) hn
  let fR (i : Fin d) (w : ℝ≥0 → ℝ) : ℝ :=
    riemannLimsupPathFunctional (x₀ i) (G.timePoint (n + 1)).toNNReal w -
      G.stepGamma n hn * riemannLimsupPathFunctional (x₀ i) (G.timePoint n).toNNReal w
  have hfR_meas (i : Fin d) : Measurable (fR i) :=
    (measurable_riemannLimsupPathFunctional (x₀ i) _).sub
      (measurable_const.mul (measurable_riemannLimsupPathFunctional (x₀ i) _))
  have hindR : iIndepFun R₀ P := by
    refine (hindB.comp fR hfR_meas).congr fun i ↦ ?_
    filter_upwards [(hB i).cont] with ω hBc
    simp only [Function.comp_apply, fR, R₀,
      riemannLimsupPathFunctional_eq_forwardOU1D _ _ _ hBc]
  have haemeas_pi : AEMeasurable (fun ω (i : Fin d) ↦ R₀ i ω) P :=
    AEMeasurable.of_eval fun i ↦ (hcoord i).aemeasurable
  have hpi_map : P.map (fun ω (i : Fin d) ↦ R₀ i ω) =
      Measure.pi fun i : Fin d ↦
        gaussianReal ((0 : EuclideanSpace ℝ (Fin d)) i) ⟨G.stepBeta n hn ^ 2, sq_nonneg _⟩ := by
    rw [hindR.map_fun_eq_pi_map fun i ↦ (hcoord i).aemeasurable]
    congr 1; ext i : 1; exact (hcoord i).map_eq
  have heq : (fun ω ↦ forwardOUMulti x₀ B (G.timePoint (n + 1)).toNNReal ω -
      G.stepGamma n hn • forwardOUMulti x₀ B (G.timePoint n).toNNReal ω) =
      (WithLp.toLp 2) ∘ fun ω (i : Fin d) ↦ R₀ i ω := by
    ext ω i
    simp [R₀, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  rw [heq]
  refine ⟨(WithLp.measurable_toLp 2 _).aemeasurable.comp_aemeasurable haemeas_pi, ?_⟩
  rw [← AEMeasurable.map_map_of_aemeasurable (WithLp.measurable_toLp 2 _).aemeasurable haemeas_pi,
    hpi_map, pi_gaussianReal_map_toLp_eq_multivariateGaussian]

/-- Standardized $d$-dimensional step decomposition (`\label{cor_recursive}`): for $n < N$,
defining $\mathbf{Z}_{n+1} = \beta(\Delta t_{n+1})^{-1}(\mathbf{X}_{t_{n+1}} -
\gamma(\Delta t_{n+1})\mathbf{X}_{t_n})$ yields
$\mathbf{X}_{t_{n+1}} = \gamma(\Delta t_{n+1})\mathbf{X}_{t_n} + \beta(\Delta t_{n+1})
\mathbf{Z}_{n+1}$ with $\mathbf{Z}_{n+1} \sim \mathcal{N}(\mathbf{0}, \mathbf{I})$ independent of
$(\mathbf{X}_{t_0}, \ldots, \mathbf{X}_{t_n})$. -/
theorem forwardOUMulti_grid_step_decomposition {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : Fin d → ℝ≥0 → Ω → ℝ}
    (hB : ∀ i, IsBrownianReal (B i) P) (hindB : iIndepFun (fun i ω t ↦ B i t ω) P)
    (G : TimeGrid) (x₀ : EuclideanSpace ℝ (Fin d)) {n : ℕ} (hn : n < G.numSteps) :
    let Z : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ (G.stepBeta n hn)⁻¹ •
      (forwardOUMulti x₀ B (G.timePoint (n + 1)).toNNReal ω -
        G.stepGamma n hn • forwardOUMulti x₀ B (G.timePoint n).toNNReal ω)
    (∀ ω, forwardOUMulti x₀ B (G.timePoint (n + 1)).toNNReal ω =
      G.stepGamma n hn • forwardOUMulti x₀ B (G.timePoint n).toNNReal ω +
        G.stepBeta n hn • Z ω) ∧
    HasLaw Z (stdGaussian (EuclideanSpace ℝ (Fin d))) P ∧
    IndepFun Z (fun ω (k : Fin (n + 1)) ↦ forwardOUMulti x₀ B (G.timePoint k).toNNReal ω) P := by
  intro Z
  have hβ_pos : 0 < G.stepBeta n hn := G.stepBeta_pos n hn
  have hβ_ne : G.stepBeta n hn ≠ 0 := hβ_pos.ne'
  have hm_inv : Measurable (fun v : EuclideanSpace ℝ (Fin d) ↦ (G.stepBeta n hn)⁻¹ • v) :=
    (continuous_const_smul (G.stepBeta n hn)⁻¹).measurable
  refine ⟨fun ω ↦ ?_, ?_, ?_⟩
  · dsimp only [Z]
    rw [smul_smul, mul_inv_cancel₀ hβ_ne, one_smul, add_sub_cancel]
  · have hres := hasLaw_forwardOUMulti_step_residual hB hindB G x₀ hn
    refine ⟨hm_inv.aemeasurable.comp_aemeasurable hres.aemeasurable, ?_⟩
    change P.map ((fun v ↦ (G.stepBeta n hn)⁻¹ • v) ∘ _) = _
    rw [← AEMeasurable.map_map_of_aemeasurable hm_inv.aemeasurable hres.aemeasurable, hres.map_eq]
    have hpsd : (G.stepBeta n hn ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
      (Matrix.PosSemidef.one (n := Fin d) (R := ℝ)).smul (sq_nonneg _)
    have haff := map_add_smul_multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) hpsd 0
      (G.stepBeta n hn)⁻¹
    simp only [zero_add, smul_zero, smul_smul] at haff
    have hinv_sq : ((G.stepBeta n hn)⁻¹) ^ 2 * G.stepBeta n hn ^ 2 = 1 := by field_simp
    rw [haff, hinv_sq, one_smul, multivariateGaussian_zero_one]
  · exact (indepFun_forwardOUMulti_step_residual hB hindB G x₀ hn).comp hm_inv measurable_id

/-- Mutual independence of a `Fin N`-indexed family whose `m`-th coordinate is independent of
some history `H m` from which all earlier coordinates `j < m` can be measurably recovered. -/
private lemma iIndepFun_of_step_indep_history {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ}
    {Z : Fin N → Ω → α}
    {H : ∀ m : Fin N, Ω → Fin (m.1 + 1) → α}
    (hind : ∀ m : Fin N, IndepFun (Z m) (H m) P)
    (hrec : ∀ (m j : Fin N), j.1 < m.1 →
      ∃ ψ : (Fin (m.1 + 1) → α) → α, Measurable ψ ∧ ∀ ω, Z j ω = ψ (H m ω)) :
    iIndepFun Z P := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S E hE
  suffices ∀ k : ℕ, ∀ T : Finset (Fin N), T.card = k →
      (∀ i ∈ T, MeasurableSet (E i)) →
      P (⋂ i ∈ T, Z i ⁻¹' E i) = ∏ i ∈ T, P (Z i ⁻¹' E i) from
    this S.card S rfl hE
  intro k
  induction k with
  | zero =>
    intro T hcard _
    rw [Finset.card_eq_zero.mp hcard]
    simp
  | succ k ih =>
    intro T hcard hTE
    have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
    let m : Fin N := T.max' hTne
    have hm_mem : m ∈ T := Finset.max'_mem T hTne
    let T' : Finset (Fin N) := T.erase m
    have hT_ins : insert m T' = T := Finset.insert_erase hm_mem
    have hm_notin : m ∉ T' := Finset.notMem_erase m T
    have hcard' : T'.card = k := by
      have hc : T'.card + 1 = T.card := by
        rw [← Finset.card_insert_of_notMem hm_notin, hT_ins]
      omega
    have hlt : ∀ j : T', j.1.1 < m.1 := fun j ↦ by
      have hjT : j.1 ∈ T := Finset.mem_of_mem_erase j.2
      have hjle : j.1 ≤ m := Finset.le_max' T j.1 hjT
      have hjne : j.1 ≠ m := Finset.ne_of_mem_erase j.2
      exact Nat.lt_of_le_of_ne hjle (fun h ↦ hjne (Fin.ext h))
    choose ψ hψ_meas hψ_eq using fun j : T' ↦ hrec m j.1 (hlt j)
    let Φ : (Fin (m.1 + 1) → α) → (T' → α) := fun h j ↦ ψ j h
    have hΦ_meas : Measurable Φ := measurable_pi_iff.mpr fun j ↦ hψ_meas j
    have hind_m : IndepFun (Z m) (fun ω (j : T') ↦ Z j.1 ω) P := by
      have hc := (hind m).comp measurable_id hΦ_meas
      refine hc.congr (ae_of_all _ fun _ ↦ rfl) (ae_of_all _ fun ω ↦ ?_)
      ext j
      exact (hψ_eq j ω).symm
    let Bset : Set (T' → α) := Set.pi Set.univ fun j : T' ↦ E j.1
    have hB_meas : MeasurableSet Bset :=
      MeasurableSet.univ_pi fun j ↦ hTE j.1 (Finset.mem_of_mem_erase j.2)
    have hpre : (fun ω (j : T') ↦ Z j.1 ω) ⁻¹' Bset = ⋂ j ∈ T', Z j ⁻¹' E j := by
      ext ω
      simp only [Set.mem_preimage, Bset, Set.mem_univ_pi, Subtype.forall, Set.mem_iInter]
    have hsplit : (⋂ i ∈ T, Z i ⁻¹' E i) =
        (Z m ⁻¹' E m) ∩ (⋂ j ∈ T', Z j ⁻¹' E j) := by
      rw [← hT_ins, Finset.set_biInter_insert]
    rw [hsplit, ← hpre, hind_m.measure_inter_preimage_eq_mul (E m) Bset (hTE m hm_mem) hB_meas,
      hpre, ih T' hcard' (fun j hj ↦ hTE j (Finset.mem_of_mem_erase hj)),
      ← hT_ins, Finset.prod_insert hm_notin]

/-- Standardized 1D step-innovation family of `forwardOU1D` on a `TimeGrid`
(`\label{cor_recursive}`):
$Z_{n+1} = \beta(\Delta t_{n+1})^{-1}(X_{t_{n+1}} - \gamma(\Delta t_{n+1}) X_{t_n})$. -/
def forwardOU1DStepNoise {Ω : Type*} (G : TimeGrid) (x₀ : ℝ) (B : ℝ≥0 → Ω → ℝ)
    (i : Fin G.numSteps) (ω : Ω) : ℝ :=
  (G.stepBeta i i.2)⁻¹ *
    (forwardOU1D x₀ B (G.timePoint (i.1 + 1)).toNNReal ω -
      G.stepGamma i i.2 * forwardOU1D x₀ B (G.timePoint i.1).toNNReal ω)

/-- Definitional function equality for `forwardOU1DStepNoise`. -/
theorem forwardOU1DStepNoise_def {Ω : Type*} (G : TimeGrid) (x₀ : ℝ) (B : ℝ≥0 → Ω → ℝ) :
    forwardOU1DStepNoise G x₀ B = fun (i : Fin G.numSteps) ω ↦
      (G.stepBeta i i.2)⁻¹ *
        (forwardOU1D x₀ B (G.timePoint (i.1 + 1)).toNNReal ω -
          G.stepGamma i i.2 * forwardOU1D x₀ B (G.timePoint i.1).toNNReal ω) := rfl

/-- Pointwise evaluation of `forwardOU1DStepNoise`. -/
@[simp, grind =]
theorem forwardOU1DStepNoise_apply {Ω : Type*} (G : TimeGrid) (x₀ : ℝ) (B : ℝ≥0 → Ω → ℝ)
    (i : Fin G.numSteps) (ω : Ω) :
    forwardOU1DStepNoise G x₀ B i ω =
      (G.stepBeta i i.2)⁻¹ *
        (forwardOU1D x₀ B (G.timePoint (i.1 + 1)).toNNReal ω -
          G.stepGamma i i.2 * forwardOU1D x₀ B (G.timePoint i.1).toNNReal ω) := rfl

/-- Each 1D discretized OU step innovation `forwardOU1DStepNoise G x₀ B i` is standard normal. -/
theorem hasLaw_forwardOU1DStepNoise {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (G : TimeGrid) (x₀ : ℝ)
    (i : Fin G.numSteps) :
    HasLaw (forwardOU1DStepNoise G x₀ B i) (gaussianReal 0 1) P :=
  (forwardOU1D_grid_step_decomposition hB G x₀ i.2).2.1

/-- Mutual independence (`iIndepFun`) of the 1D step innovations $Z_1, \ldots, Z_N$ of
`forwardOU1D` across a `TimeGrid` (`\label{cor_recursive}`). -/
theorem iIndepFun_forwardOU1DStepNoise {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (G : TimeGrid) (x₀ : ℝ) :
    iIndepFun (forwardOU1DStepNoise G x₀ B) P := by
  have : IsProbabilityMeasure P := @HasLaw.isProbabilityMeasure _ _ _ _ _ _ _
    (instIsProbabilityMeasureGaussianReal _ _) (hasLaw_forwardOU1D hB x₀ 0)
  refine iIndepFun_of_step_indep_history
    (H := fun m ω (k : Fin (m.1 + 1)) ↦ forwardOU1D x₀ B (G.timePoint k).toNNReal ω)
    (fun m ↦ (forwardOU1D_grid_step_decomposition hB G x₀ m.2).2.2)
    (fun m j hjm ↦ ?_)
  let k0 : Fin (m.1 + 1) := ⟨j.1, Nat.lt_succ_of_lt hjm⟩
  let k1 : Fin (m.1 + 1) := ⟨j.1 + 1, Nat.succ_lt_succ hjm⟩
  refine ⟨fun h ↦ (G.stepBeta j j.2)⁻¹ * (h k1 - G.stepGamma j j.2 * h k0),
    measurable_const.mul ((measurable_pi_apply k1).sub
      (measurable_const.mul (measurable_pi_apply k0))),
    fun _ ↦ rfl⟩

/-- Standardized $d$-dimensional step-innovation family of `forwardOUMulti` on a `TimeGrid`
(`\label{cor_recursive}`):
$\mathbf{Z}_{n+1} = \beta(\Delta t_{n+1})^{-1}(\mathbf{X}_{t_{n+1}} -
\gamma(\Delta t_{n+1})\mathbf{X}_{t_n})$. -/
def forwardOUMultiStepNoise {d : ℕ} {Ω : Type*} (G : TimeGrid) (x₀ : EuclideanSpace ℝ (Fin d))
    (B : Fin d → ℝ≥0 → Ω → ℝ) (i : Fin G.numSteps) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  (G.stepBeta i i.2)⁻¹ •
    (forwardOUMulti x₀ B (G.timePoint (i.1 + 1)).toNNReal ω -
      G.stepGamma i i.2 • forwardOUMulti x₀ B (G.timePoint i.1).toNNReal ω)

/-- Definitional function equality for `forwardOUMultiStepNoise`. -/
theorem forwardOUMultiStepNoise_def {d : ℕ} {Ω : Type*} (G : TimeGrid)
    (x₀ : EuclideanSpace ℝ (Fin d)) (B : Fin d → ℝ≥0 → Ω → ℝ) :
    forwardOUMultiStepNoise G x₀ B = fun (i : Fin G.numSteps) ω ↦
      (G.stepBeta i i.2)⁻¹ •
        (forwardOUMulti x₀ B (G.timePoint (i.1 + 1)).toNNReal ω -
          G.stepGamma i i.2 • forwardOUMulti x₀ B (G.timePoint i.1).toNNReal ω) := rfl

/-- Pointwise evaluation of `forwardOUMultiStepNoise`. -/
@[simp, grind =]
theorem forwardOUMultiStepNoise_apply {d : ℕ} {Ω : Type*} (G : TimeGrid)
    (x₀ : EuclideanSpace ℝ (Fin d)) (B : Fin d → ℝ≥0 → Ω → ℝ) (i : Fin G.numSteps) (ω : Ω) :
    forwardOUMultiStepNoise G x₀ B i ω =
      (G.stepBeta i i.2)⁻¹ •
        (forwardOUMulti x₀ B (G.timePoint (i.1 + 1)).toNNReal ω -
          G.stepGamma i i.2 • forwardOUMulti x₀ B (G.timePoint i.1).toNNReal ω) := rfl

/-- Corollary 1 (`\label{cor_recursive}`): each $d$-dimensional step innovation
`forwardOUMultiStepNoise G x₀ B i` has standard normal law $\mathcal{N}(\mathbf{0}, \mathbf{I})$. -/
theorem hasLaw_forwardOUMultiStepNoise {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : Fin d → ℝ≥0 → Ω → ℝ} (hB : ∀ i, IsBrownianReal (B i) P)
    (hindB : iIndepFun (fun i ω t ↦ B i t ω) P) (G : TimeGrid)
    (x₀ : EuclideanSpace ℝ (Fin d)) (i : Fin G.numSteps) :
    HasLaw (forwardOUMultiStepNoise G x₀ B i) (stdGaussian (EuclideanSpace ℝ (Fin d))) P :=
  (forwardOUMulti_grid_step_decomposition hB hindB G x₀ i.2).2.1

/-- Corollary 1 (`\label{cor_recursive}`): the $d$-dimensional step innovations
$\mathbf{Z}_1, \ldots, \mathbf{Z}_N$ of `forwardOUMulti` across a `TimeGrid` are mutually
independent (`iIndepFun`). -/
theorem iIndepFun_forwardOUMultiStepNoise {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : Fin d → ℝ≥0 → Ω → ℝ} (hB : ∀ i, IsBrownianReal (B i) P)
    (hindB : iIndepFun (fun i ω t ↦ B i t ω) P) (G : TimeGrid)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    iIndepFun (forwardOUMultiStepNoise G x₀ B) P := by
  have := hindB.isProbabilityMeasure
  refine iIndepFun_of_step_indep_history
    (H := fun m ω (k : Fin (m.1 + 1)) ↦ forwardOUMulti x₀ B (G.timePoint k).toNNReal ω)
    (fun m ↦ (forwardOUMulti_grid_step_decomposition hB hindB G x₀ m.2).2.2)
    (fun m j hjm ↦ ?_)
  let k0 : Fin (m.1 + 1) := ⟨j.1, Nat.lt_succ_of_lt hjm⟩
  let k1 : Fin (m.1 + 1) := ⟨j.1 + 1, Nat.succ_lt_succ hjm⟩
  have hsmul (c : ℝ) : Measurable (fun v : EuclideanSpace ℝ (Fin d) ↦ c • v) :=
    (continuous_const_smul c).measurable
  refine ⟨fun h ↦ (G.stepBeta j j.2)⁻¹ • (h k1 - G.stepGamma j j.2 • h k0),
    (hsmul _).comp ((measurable_pi_apply k1).sub ((hsmul _).comp (measurable_pi_apply k0))),
    fun _ ↦ rfl⟩

/-- Single step of the 1D discrete forward recursion `\eqref{eq:Forward_Solution_Recursive}`:
$x \mapsto \gamma(\Delta t_{n+1})x + \beta(\Delta t_{n+1})z$. -/
def forwardStep1D (G : TimeGrid) (n : ℕ) (hn : n < G.numSteps) (x z : ℝ) : ℝ :=
  G.stepGamma n hn * x + G.stepBeta n hn * z

/-- Definitional function equality for `forwardStep1D`. -/
theorem forwardStep1D_def (G : TimeGrid) (n : ℕ) (hn : n < G.numSteps) :
    forwardStep1D G n hn = fun x z ↦ G.stepGamma n hn * x + G.stepBeta n hn * z := rfl

/-- Pointwise evaluation of `forwardStep1D`. -/
@[simp, grind =]
theorem forwardStep1D_apply (G : TimeGrid) (n : ℕ) (hn : n < G.numSteps) (x z : ℝ) :
    forwardStep1D G n hn x z = G.stepGamma n hn * x + G.stepBeta n hn * z := rfl

/-- Discrete 1D forward Markov chain generated from $x_0$ and noise sequence
$Z : \mathrm{Fin}\,N \to \Omega \to \mathbb{R}$ via
$X_{n+1} = \gamma(\Delta t_{n+1}) X_n + \beta(\Delta t_{n+1}) Z_{n+1}$ for $n < N$. -/
def forwardChain1D {Ω : Type*} (G : TimeGrid) (x₀ : ℝ) (Z : Fin G.numSteps → Ω → ℝ) :
    ℕ → Ω → ℝ
  | 0 => fun _ ↦ x₀
  | n + 1 =>
      if hn : n < G.numSteps then
        fun ω ↦ forwardStep1D G n hn (forwardChain1D G x₀ Z n ω) (Z ⟨n, hn⟩ ω)
      else
        forwardChain1D G x₀ Z n

/-- Definitional unfolding of `forwardChain1D` at step $0$. -/
@[simp, grind =]
theorem forwardChain1D_zero {Ω : Type*} (G : TimeGrid) (x₀ : ℝ) (Z : Fin G.numSteps → Ω → ℝ) :
    forwardChain1D G x₀ Z 0 = fun _ ↦ x₀ := rfl

/-- Definitional unfolding of `forwardChain1D` at step $n + 1$ for $n < N$. -/
@[simp, grind =]
theorem forwardChain1D_succ {Ω : Type*} (G : TimeGrid) (x₀ : ℝ) (Z : Fin G.numSteps → Ω → ℝ)
    {n : ℕ} (hn : n < G.numSteps) (ω : Ω) :
    forwardChain1D G x₀ Z (n + 1) ω =
      forwardStep1D G n hn (forwardChain1D G x₀ Z n ω) (Z ⟨n, hn⟩ ω) := by
  simp [forwardChain1D, hn]

/-- Definitional function equality for `forwardChain1D` at step $n + 1$. -/
theorem forwardChain1D_def {Ω : Type*} (G : TimeGrid) (x₀ : ℝ) (Z : Fin G.numSteps → Ω → ℝ)
    (n : ℕ) :
    forwardChain1D G x₀ Z (n + 1) =
      if hn : n < G.numSteps then
        fun ω ↦ forwardStep1D G n hn (forwardChain1D G x₀ Z n ω) (Z ⟨n, hn⟩ ω)
      else
        forwardChain1D G x₀ Z n := rfl

/-- Pathwise agreement between the continuous-time 1D OU process at grid times $t_n$ and the
discrete Markov chain `forwardChain1D` driven by `forwardOU1DStepNoise` for all $n \le N$. -/
theorem forwardOU1D_eq_forwardChain1D {Ω : Type*} (G : TimeGrid) (x₀ : ℝ) (B : ℝ≥0 → Ω → ℝ)
    {n : ℕ} (hn : n ≤ G.numSteps) (ω : Ω) :
    forwardOU1D x₀ B (G.timePoint n).toNNReal ω =
      forwardChain1D G x₀ (forwardOU1DStepNoise G x₀ B) n ω := by
  induction n with
  | zero =>
    rw [forwardChain1D_zero, G.timePoint_zero, Real.toNNReal_zero, forwardOU1D_zero]
  | succ m ih =>
    have hm : m < G.numSteps := hn
    have hβ_ne : G.stepBeta m hm ≠ 0 := (G.stepBeta_pos m hm).ne'
    rw [forwardChain1D_succ G x₀ _ hm ω, forwardStep1D_apply, ← ih hm.le,
      forwardOU1DStepNoise_apply, ← mul_assoc, mul_inv_cancel₀ hβ_ne, one_mul]
    ring

private lemma forwardChain1D_eq_comp_prefix {Ω : Type*} (G : TimeGrid) (x₀ : ℝ)
    (Z : Fin G.numSteps → Ω → ℝ) (n : ℕ) (hn : n ≤ G.numSteps) :
    ∃ φ : ({i : Fin G.numSteps // (i : ℕ) < n} → ℝ) → ℝ,
      Measurable φ ∧
      ∀ ω, forwardChain1D G x₀ Z n ω = φ (fun j ↦ Z j.1 ω) := by
  induction n with
  | zero =>
    exact ⟨fun _ ↦ x₀, measurable_const, fun _ ↦ rfl⟩
  | succ m ih =>
    have hm : m < G.numSteps := hn
    obtain ⟨φ, hφ_meas, hφ_eq⟩ := ih hm.le
    let incl (j : {i : Fin G.numSteps // (i : ℕ) < m}) :
        {i : Fin G.numSteps // (i : ℕ) < m + 1} := ⟨j.1, Nat.lt_succ_of_lt j.2⟩
    let topIdx : {i : Fin G.numSteps // (i : ℕ) < m + 1} := ⟨⟨m, hm⟩, Nat.lt_succ_self m⟩
    let res : ({i : Fin G.numSteps // (i : ℕ) < m + 1} → ℝ) →
        ({i : Fin G.numSteps // (i : ℕ) < m} → ℝ) := fun g j ↦ g (incl j)
    have hres : Measurable res := measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (incl j)
    let ψ : ({i : Fin G.numSteps // (i : ℕ) < m + 1} → ℝ) → ℝ := fun g ↦
      forwardStep1D G m hm (φ (res g)) (g topIdx)
    have hψ : Measurable ψ := by
      dsimp only [ψ, forwardStep1D_apply]
      exact (measurable_const.mul (hφ_meas.comp hres)).add
        (measurable_const.mul (measurable_pi_apply topIdx))
    refine ⟨ψ, hψ, fun ω ↦ ?_⟩
    rw [forwardChain1D_succ G x₀ Z hm ω, hφ_eq ω]

/-- Exact marginal law $X_n \sim \mathcal{N}(\gamma_n x_0, \beta_n^2)$ for every step $n \le N$
of the 1D discrete forward recursion driven by i.i.d.\ standard normal innovations
(`\label{cor_recursive}`). -/
theorem hasLaw_forwardChain1D {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (G : TimeGrid) (x₀ : ℝ) {Z : Fin G.numSteps → Ω → ℝ}
    (hZ : ∀ i, HasLaw (Z i) (gaussianReal 0 1) P) (hind : iIndepFun Z P)
    {n : ℕ} (hn : n ≤ G.numSteps) :
    HasLaw (forwardChain1D G x₀ Z n)
      (gaussianReal (G.gamma n * x₀) ⟨G.beta n ^ 2, sq_nonneg _⟩) P := by
  induction n with
  | zero =>
    refine ⟨aemeasurable_const, ?_⟩
    have h0 : (0 : ℝ≥0) = ⟨G.beta 0 ^ 2, sq_nonneg _⟩ := Subtype.ext (by simp)
    rw [forwardChain1D_zero, Measure.map_const, measure_univ, one_smul, G.gamma_zero, one_mul,
      ← h0, gaussianReal_zero_var]
  | succ m ih =>
    have hm : m < G.numSteps := hn
    have hlaw_m := ih hm.le
    obtain ⟨φ, hφ_meas, hφ_eq⟩ := forwardChain1D_eq_comp_prefix G x₀ Z m hm.le
    let S₁ : Finset (Fin G.numSteps) := Finset.univ.filter fun i ↦ (i : ℕ) < m
    let S₂ : Finset (Fin G.numSteps) := {⟨m, hm⟩}
    have hdisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_singleton_right, Finset.mem_filter]
      rintro ⟨_, hlt⟩
      exact Nat.lt_irrefl m hlt
    have hind_fin := hind.indepFun_finset₀ S₁ S₂ hdisj fun i ↦ (hZ i).aemeasurable
    let idx₁ (j : {i : Fin G.numSteps // (i : ℕ) < m}) : S₁ :=
      ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ j.1, j.2⟩⟩
    let idx₂ : S₂ := ⟨⟨m, hm⟩, Finset.mem_singleton_self _⟩
    let castS₁ : (S₁ → ℝ) → ({i : Fin G.numSteps // (i : ℕ) < m} → ℝ) := fun g j ↦ g (idx₁ j)
    have hcastS₁ : Measurable castS₁ := measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (idx₁ j)
    have hind_step : IndepFun (forwardChain1D G x₀ Z m) (Z ⟨m, hm⟩) P := by
      have hc := hind_fin.comp (hφ_meas.comp hcastS₁) (measurable_pi_apply idx₂)
      refine hc.congr (ae_of_all _ fun ω ↦ (hφ_eq ω).symm) (ae_of_all _ fun _ ↦ rfl)
    have hind_scaled : IndepFun (fun ω ↦ G.stepGamma m hm * forwardChain1D G x₀ Z m ω)
        (fun ω ↦ G.stepBeta m hm * Z ⟨m, hm⟩ ω) P :=
      hind_step.comp (measurable_const_mul _) (measurable_const_mul _)
    have hX_scaled := gaussianReal_const_mul hlaw_m (G.stepGamma m hm)
    have hZ_scaled := gaussianReal_const_mul (hZ ⟨m, hm⟩) (G.stepBeta m hm)
    have hsum_map := gaussianReal_add_gaussianReal_of_indepFun hind_scaled hX_scaled hZ_scaled
    have hchain_eq : forwardChain1D G x₀ Z (m + 1) =
        (fun ω ↦ G.stepGamma m hm * forwardChain1D G x₀ Z m ω) +
          (fun ω ↦ G.stepBeta m hm * Z ⟨m, hm⟩ ω) := by
      ext ω
      exact forwardChain1D_succ G x₀ Z hm ω
    refine ⟨by rw [hchain_eq]; exact hX_scaled.aemeasurable.add hZ_scaled.aemeasurable, ?_⟩
    rw [hchain_eq, hsum_map]
    congr 1
    · rw [G.gamma_succ hm]
      ring
    · apply Subtype.ext
      change G.stepGamma m hm ^ 2 * G.beta m ^ 2 + G.stepBeta m hm ^ 2 * 1 =
        G.beta (m + 1) ^ 2
      linarith [G.beta_sq_succ hm]

/-- Single step of the $d$-dimensional discrete forward recursion
`\eqref{eq:Forward_Solution_Recursive}`:
$x \mapsto \gamma(\Delta t_{n+1})x + \beta(\Delta t_{n+1})z$. -/
def forwardStepMulti {d : ℕ} (G : TimeGrid) (n : ℕ) (hn : n < G.numSteps)
    (x z : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  G.stepGamma n hn • x + G.stepBeta n hn • z

/-- Definitional function equality for `forwardStepMulti`. -/
theorem forwardStepMulti_def {d : ℕ} (G : TimeGrid) (n : ℕ) (hn : n < G.numSteps) :
    forwardStepMulti (d := d) G n hn = fun x z ↦ G.stepGamma n hn • x + G.stepBeta n hn • z := rfl

/-- Pointwise evaluation of `forwardStepMulti`. -/
@[simp, grind =]
theorem forwardStepMulti_apply {d : ℕ} (G : TimeGrid) (n : ℕ) (hn : n < G.numSteps)
    (x z : EuclideanSpace ℝ (Fin d)) :
    forwardStepMulti G n hn x z = G.stepGamma n hn • x + G.stepBeta n hn • z := rfl

/-- Discrete $d$-dimensional forward Markov chain generated from $x_0$ and noise sequence
$\mathbf{Z} : \mathrm{Fin}\,N \to \Omega \to \mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,d)$
via $\mathbf{X}_{n+1} = \gamma(\Delta t_{n+1})\mathbf{X}_n + \beta(\Delta t_{n+1})\mathbf{Z}_{n+1}$
for $n < N$. -/
def forwardChainMulti {d : ℕ} {Ω : Type*} (G : TimeGrid) (x₀ : EuclideanSpace ℝ (Fin d))
    (Z : Fin G.numSteps → Ω → EuclideanSpace ℝ (Fin d)) :
    ℕ → Ω → EuclideanSpace ℝ (Fin d)
  | 0 => fun _ ↦ x₀
  | n + 1 =>
      if hn : n < G.numSteps then
        fun ω ↦ forwardStepMulti G n hn (forwardChainMulti G x₀ Z n ω) (Z ⟨n, hn⟩ ω)
      else
        forwardChainMulti G x₀ Z n

/-- Definitional unfolding of `forwardChainMulti` at step $0$. -/
@[simp, grind =]
theorem forwardChainMulti_zero {d : ℕ} {Ω : Type*} (G : TimeGrid) (x₀ : EuclideanSpace ℝ (Fin d))
    (Z : Fin G.numSteps → Ω → EuclideanSpace ℝ (Fin d)) :
    forwardChainMulti G x₀ Z 0 = fun _ ↦ x₀ := rfl

/-- Definitional unfolding of `forwardChainMulti` at step $n + 1$ for $n < N$. -/
@[simp, grind =]
theorem forwardChainMulti_succ {d : ℕ} {Ω : Type*} (G : TimeGrid) (x₀ : EuclideanSpace ℝ (Fin d))
    (Z : Fin G.numSteps → Ω → EuclideanSpace ℝ (Fin d)) {n : ℕ} (hn : n < G.numSteps) (ω : Ω) :
    forwardChainMulti G x₀ Z (n + 1) ω =
      forwardStepMulti G n hn (forwardChainMulti G x₀ Z n ω) (Z ⟨n, hn⟩ ω) := by
  simp [forwardChainMulti, hn]

/-- Definitional function equality for `forwardChainMulti` at step $n + 1$. -/
theorem forwardChainMulti_def {d : ℕ} (G : TimeGrid) {Ω : Type*} (x₀ : EuclideanSpace ℝ (Fin d))
    (Z : Fin G.numSteps → Ω → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    forwardChainMulti G x₀ Z (n + 1) =
      if hn : n < G.numSteps then
        fun ω ↦ forwardStepMulti G n hn (forwardChainMulti G x₀ Z n ω) (Z ⟨n, hn⟩ ω)
      else
        forwardChainMulti G x₀ Z n := rfl

/-- Corollary 1 (`\label{cor_recursive}`): pathwise agreement between the continuous-time
$d$-dimensional Ornstein--Uhlenbeck process `forwardOUMulti` at grid times $t_n$ and the discrete
Markov chain `forwardChainMulti` driven by `forwardOUMultiStepNoise` for all $n \le N$. -/
theorem forwardOUMulti_eq_forwardChainMulti {d : ℕ} {Ω : Type*} (G : TimeGrid)
    (x₀ : EuclideanSpace ℝ (Fin d)) (B : Fin d → ℝ≥0 → Ω → ℝ) {n : ℕ} (hn : n ≤ G.numSteps)
    (ω : Ω) :
    forwardOUMulti x₀ B (G.timePoint n).toNNReal ω =
      forwardChainMulti G x₀ (forwardOUMultiStepNoise G x₀ B) n ω := by
  induction n with
  | zero =>
    rw [forwardChainMulti_zero, G.timePoint_zero, Real.toNNReal_zero, forwardOUMulti_zero]
  | succ m ih =>
    have hm : m < G.numSteps := hn
    have hβ_ne : G.stepBeta m hm ≠ 0 := (G.stepBeta_pos m hm).ne'
    rw [forwardChainMulti_succ G x₀ _ hm ω, forwardStepMulti_apply, ← ih hm.le,
      forwardOUMultiStepNoise_apply, smul_smul, mul_inv_cancel₀ hβ_ne, one_smul, add_sub_cancel]

private lemma forwardChainMulti_eq_comp_prefix {d : ℕ} {Ω : Type*} (G : TimeGrid)
    (x₀ : EuclideanSpace ℝ (Fin d)) (Z : Fin G.numSteps → Ω → EuclideanSpace ℝ (Fin d))
    (n : ℕ) (hn : n ≤ G.numSteps) :
    ∃ φ : ({i : Fin G.numSteps // (i : ℕ) < n} → EuclideanSpace ℝ (Fin d)) →
        EuclideanSpace ℝ (Fin d),
      Measurable φ ∧
      ∀ ω, forwardChainMulti G x₀ Z n ω = φ (fun j ↦ Z j.1 ω) := by
  induction n with
  | zero =>
    exact ⟨fun _ ↦ x₀, measurable_const, fun _ ↦ rfl⟩
  | succ m ih =>
    have hm : m < G.numSteps := hn
    obtain ⟨φ, hφ_meas, hφ_eq⟩ := ih hm.le
    let incl (j : {i : Fin G.numSteps // (i : ℕ) < m}) :
        {i : Fin G.numSteps // (i : ℕ) < m + 1} := ⟨j.1, Nat.lt_succ_of_lt j.2⟩
    let topIdx : {i : Fin G.numSteps // (i : ℕ) < m + 1} := ⟨⟨m, hm⟩, Nat.lt_succ_self m⟩
    let res : ({i : Fin G.numSteps // (i : ℕ) < m + 1} → EuclideanSpace ℝ (Fin d)) →
        ({i : Fin G.numSteps // (i : ℕ) < m} → EuclideanSpace ℝ (Fin d)) :=
      fun g j ↦ g (incl j)
    have hres : Measurable res := measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (incl j)
    let ψ : ({i : Fin G.numSteps // (i : ℕ) < m + 1} → EuclideanSpace ℝ (Fin d)) →
        EuclideanSpace ℝ (Fin d) := fun g ↦
      forwardStepMulti G m hm (φ (res g)) (g topIdx)
    have hψ : Measurable ψ := by
      dsimp only [ψ, forwardStepMulti_apply]
      exact ((continuous_const_smul (G.stepGamma m hm)).measurable.comp (hφ_meas.comp hres)).add
        ((continuous_const_smul (G.stepBeta m hm)).measurable.comp
          (measurable_pi_apply topIdx))
    refine ⟨ψ, hψ, fun ω ↦ ?_⟩
    rw [forwardChainMulti_succ G x₀ Z hm ω, hφ_eq ω]

/-- Independence of `forwardChainMulti G x₀ Z m` from the next step innovation `Z ⟨m, hm⟩`. -/
theorem indepFun_forwardChainMulti_step {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (G : TimeGrid) (x₀ : EuclideanSpace ℝ (Fin d))
    {Z : Fin G.numSteps → Ω → EuclideanSpace ℝ (Fin d)}
    (hZaem : ∀ i, AEMeasurable (Z i) P) (hind : iIndepFun Z P)
    {m : ℕ} (hm : m < G.numSteps) :
    IndepFun (forwardChainMulti G x₀ Z m) (Z ⟨m, hm⟩) P := by
  obtain ⟨φ, hφ_meas, hφ_eq⟩ := forwardChainMulti_eq_comp_prefix G x₀ Z m hm.le
  let S₁ : Finset (Fin G.numSteps) := Finset.univ.filter fun i ↦ (i : ℕ) < m
  let S₂ : Finset (Fin G.numSteps) := {⟨m, hm⟩}
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_singleton_right, Finset.mem_filter]
    rintro ⟨_, hlt⟩; exact Nat.lt_irrefl m hlt
  have hind_fin := hind.indepFun_finset₀ S₁ S₂ hdisj hZaem
  let idx₁ (j : {i : Fin G.numSteps // (i : ℕ) < m}) : S₁ :=
    ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ j.1, j.2⟩⟩
  let idx₂ : S₂ := ⟨⟨m, hm⟩, Finset.mem_singleton_self _⟩
  let castS₁ : (S₁ → EuclideanSpace ℝ (Fin d)) →
      ({i : Fin G.numSteps // (i : ℕ) < m} → EuclideanSpace ℝ (Fin d)) := fun g j ↦ g (idx₁ j)
  have hcastS₁ : Measurable castS₁ := measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (idx₁ j)
  have hc := hind_fin.comp (hφ_meas.comp hcastS₁) (measurable_pi_apply idx₂)
  exact hc.congr (ae_of_all _ fun ω ↦ (hφ_eq ω).symm) (ae_of_all _ fun _ ↦ rfl)

/-- Exact marginal law $\mathbf{X}_n \sim \mathcal{N}(\gamma_n x_0, \beta_n^2 \mathbf{I})$ for
every step $n \le N$ of the $d$-dimensional discrete forward recursion driven by i.i.d.\ standard
normal innovations (`\label{cor_recursive}`). -/
theorem hasLaw_forwardChainMulti {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (G : TimeGrid) (x₀ : EuclideanSpace ℝ (Fin d))
    {Z : Fin G.numSteps → Ω → EuclideanSpace ℝ (Fin d)}
    (hZ : ∀ i, HasLaw (Z i) (stdGaussian (EuclideanSpace ℝ (Fin d))) P) (hind : iIndepFun Z P)
    {n : ℕ} (hn : n ≤ G.numSteps) :
    HasLaw (forwardChainMulti G x₀ Z n)
      (multivariateGaussian (G.gamma n • x₀)
        (G.beta n ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ))) P := by
  induction n with
  | zero =>
    refine ⟨aemeasurable_const, ?_⟩
    rw [forwardChainMulti_zero, Measure.map_const, measure_univ, one_smul, G.gamma_zero, one_smul,
      G.beta_zero, zero_pow two_ne_zero, zero_smul, multivariateGaussian_zero_right]
  | succ m ih =>
    have hm : m < G.numSteps := hn
    have hlaw_m := ih hm.le
    have hind_step := indepFun_forwardChainMulti_step G x₀ (fun i ↦ (hZ i).aemeasurable) hind hm
    have hm_γ : Measurable (fun v : EuclideanSpace ℝ (Fin d) ↦ G.stepGamma m hm • v) :=
      (continuous_const_smul (G.stepGamma m hm)).measurable
    have hm_β : Measurable (fun v : EuclideanSpace ℝ (Fin d) ↦ G.stepBeta m hm • v) :=
      (continuous_const_smul (G.stepBeta m hm)).measurable
    have hind_scaled : IndepFun (fun ω ↦ G.stepGamma m hm • forwardChainMulti G x₀ Z m ω)
        (fun ω ↦ G.stepBeta m hm • Z ⟨m, hm⟩ ω) P :=
      hind_step.comp hm_γ hm_β
    have hpsd_m : (G.beta m ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
      (Matrix.PosSemidef.one (n := Fin d) (R := ℝ)).smul (sq_nonneg _)
    have hX_scaled : HasLaw (fun ω ↦ G.stepGamma m hm • forwardChainMulti G x₀ Z m ω)
        (multivariateGaussian ((G.stepGamma m hm * G.gamma m) • x₀)
          ((G.stepGamma m hm ^ 2 * G.beta m ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))) P := by
      refine ⟨hm_γ.aemeasurable.comp_aemeasurable hlaw_m.aemeasurable, ?_⟩
      change P.map ((fun v ↦ G.stepGamma m hm • v) ∘ _) = _
      rw [← AEMeasurable.map_map_of_aemeasurable hm_γ.aemeasurable hlaw_m.aemeasurable,
        hlaw_m.map_eq]
      have haff := map_add_smul_multivariateGaussian (G.gamma m • x₀) hpsd_m 0 (G.stepGamma m hm)
      simpa [smul_smul] using haff
    have hZ_scaled : HasLaw (fun ω ↦ G.stepBeta m hm • Z ⟨m, hm⟩ ω)
        (multivariateGaussian 0 (G.stepBeta m hm ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ))) P := by
      refine ⟨hm_β.aemeasurable.comp_aemeasurable (hZ ⟨m, hm⟩).aemeasurable, ?_⟩
      change P.map ((fun v ↦ G.stepBeta m hm • v) ∘ _) = _
      rw [← AEMeasurable.map_map_of_aemeasurable hm_β.aemeasurable (hZ ⟨m, hm⟩).aemeasurable,
        (hZ ⟨m, hm⟩).map_eq]
      have haff := map_add_smul_multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
        (Matrix.PosSemidef.one (n := Fin d) (R := ℝ)) 0 (G.stepBeta m hm)
      simpa [multivariateGaussian_zero_one] using haff
    have hpsd₁ :
        ((G.stepGamma m hm ^ 2 * G.beta m ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
      (Matrix.PosSemidef.one (n := Fin d) (R := ℝ)).smul (by positivity)
    have hpsd₂ : (G.stepBeta m hm ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
      (Matrix.PosSemidef.one (n := Fin d) (R := ℝ)).smul (sq_nonneg _)
    have hsum := hind_scaled.hasLaw_add_multivariateGaussian hX_scaled hZ_scaled hpsd₁ hpsd₂
    have hchain_eq : forwardChainMulti G x₀ Z (m + 1) =
        (fun ω ↦ G.stepGamma m hm • forwardChainMulti G x₀ Z m ω) +
          (fun ω ↦ G.stepBeta m hm • Z ⟨m, hm⟩ ω) := by
      ext ω i
      simp [forwardChainMulti_succ G x₀ Z hm ω]
    have hmean_eq : (G.stepGamma m hm * G.gamma m) • x₀ + 0 = G.gamma (m + 1) • x₀ := by
      rw [add_zero, G.gamma_succ hm, mul_comm]
    have hcov_eq : (G.stepGamma m hm ^ 2 * G.beta m ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ) +
        G.stepBeta m hm ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ) =
        G.beta (m + 1) ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ) := by
      rw [← add_smul]
      congr 1
      linarith [G.beta_sq_succ hm]
    rw [hchain_eq]
    rwa [hmean_eq, hcov_eq] at hsum

/-- Joint non-vacuity witness on a nontrivial probability space realizing both the continuous
$2$-dimensional forward Ornstein--Uhlenbeck process (`hasLaw_forwardOUMulti`,
`iIndepFun_forwardOUMultiStepNoise`, `forwardOUMulti_eq_forwardChainMulti`) and the
$2$-dimensional discrete forward Markov recursion (`hasLaw_forwardChainMulti`) on
`exampleTimeGrid`. -/
theorem exists_forwardOUMulti_and_chain_witness (x₀ : EuclideanSpace ℝ (Fin 2)) :
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (B : Fin 2 → ℝ≥0 → Ω → ℝ),
      Nontrivial Ω ∧ IsProbabilityMeasure P ∧ (∀ i, IsBrownianReal (B i) P) ∧
      iIndepFun (fun i ω t ↦ B i t ω) P ∧
      iIndepFun (forwardOUMultiStepNoise exampleTimeGrid x₀ B) P ∧
      (∀ t : ℝ≥0, HasLaw (forwardOUMulti x₀ B t)
        (multivariateGaussian (gammaSchedule t • x₀)
          (betaSchedule t ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ))) P)) ∧
    (∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω')
        (Z : Fin exampleTimeGrid.numSteps → Ω' → EuclideanSpace ℝ (Fin 2)),
      IsProbabilityMeasure P' ∧
      (∀ i, HasLaw (Z i) (stdGaussian (EuclideanSpace ℝ (Fin 2))) P') ∧
      iIndepFun Z P' ∧
      ∀ ⦃n : ℕ⦄, n ≤ exampleTimeGrid.numSteps →
        HasLaw (forwardChainMulti exampleTimeGrid x₀ Z n)
          (multivariateGaussian (exampleTimeGrid.gamma n • x₀)
            (exampleTimeGrid.beta n ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ))) P') := by
  constructor
  · let W₀ := ℕ → C(unitInterval, ℝ)
    let P : Measure (Fin 2 → W₀) := Measure.pi fun _ : Fin 2 ↦ stdWienerInfinitePi
    let B : Fin 2 → ℝ≥0 → (Fin 2 → W₀) → ℝ := fun i t ω ↦ gluedWienerProcess t (ω i)
    have hmp (i : Fin 2) : MeasurePreserving (Function.eval i) P stdWienerInfinitePi :=
      measurePreserving_eval (fun _ : Fin 2 ↦ stdWienerInfinitePi) i
    have hB (i : Fin 2) : IsBrownianReal (B i) P :=
      { toIsPreBrownianReal := ⟨fun I ↦ by
          have hlaw := isBrownianReal_gluedWienerProcess.hasLaw I
          have hmI : Measurable (fun w : W₀ ↦ I.restrict (gluedWienerProcess · w)) :=
            measurable_pi_iff.mpr fun t ↦ measurable_gluedWienerProcess t.1
          refine ⟨hmI.comp (hmp i).measurable |>.aemeasurable, ?_⟩
          change P.map ((fun w ↦ I.restrict (gluedWienerProcess · w)) ∘ Function.eval i) = _
          rw [← Measure.map_map hmI (hmp i).measurable, (hmp i).map_eq, hlaw.map_eq]⟩
        cont := (hmp i).quasiMeasurePreserving.ae isBrownianReal_gluedWienerProcess.cont }
    have hindB : iIndepFun (fun i ω t ↦ B i t ω) P :=
      iIndepFun_pi fun _ ↦
        (measurable_pi_iff.mpr fun t ↦ measurable_gluedWienerProcess t).aemeasurable
    exact ⟨Fin 2 → W₀, inferInstance, P, B, inferInstance, inferInstance, hB, hindB,
      iIndepFun_forwardOUMultiStepNoise hB hindB exampleTimeGrid x₀,
      fun t ↦ hasLaw_forwardOUMulti hB hindB x₀ t⟩
  · let E := EuclideanSpace ℝ (Fin 2)
    let P' : Measure (Fin exampleTimeGrid.numSteps → E) :=
      Measure.pi fun _ ↦ stdGaussian E
    let Z : Fin exampleTimeGrid.numSteps → (Fin exampleTimeGrid.numSteps → E) → E :=
      fun i ω ↦ ω i
    have hZ (i : Fin exampleTimeGrid.numSteps) : HasLaw (Z i) (stdGaussian E) P' := by
      have hmp := measurePreserving_eval (fun _ : Fin exampleTimeGrid.numSteps ↦ stdGaussian E) i
      exact ⟨hmp.measurable.aemeasurable, hmp.map_eq⟩
    have hindZ : iIndepFun Z P' := iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
    exact ⟨Fin exampleTimeGrid.numSteps → E, inferInstance, P', Z, inferInstance, hZ, hindZ,
      fun _ hn ↦ hasLaw_forwardChainMulti exampleTimeGrid x₀ hZ hindZ hn⟩

end DiscreteRecursion

end Papers.arxiv_2412_10948
