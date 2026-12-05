module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takashi Kamihigashi, John Stachurski,
   "Quantitative convergence rates for stochastically monotone Markov chains", arXiv:2409.19874,
   https://arxiv.org/abs/2409.19874, DOI: https://doi.org/10.1017/jpr.2025.10055. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_19874.StochasticRecursion

import Mathlib.Topology.MetricSpace.Polish

/-!
# Wealth Dynamics Example (`arXiv:2409.19874`, Section 4.5)

Formalizes Section 4.5 (`Example: Wealth Dynamics`, `\eqref{eq:sigma}`, `\eqref{eq:fd}`) of
Takashi Kamihigashi and John Stachurski, *Quantitative convergence rates for stochastically
monotone Markov chains* (`arXiv:2409.19874`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2409_19874.wealthStep` and `Papers.arxiv_2409_19874.wealthKernel`: the
  wealth recursion `F(x, (η, ξ)) = η * G x + ξ` on `[0, ∞)` (`\eqref{eq:sigma}`) and its
  stochastically monotone transition kernel when `G` is measurable and monotone.
* `Papers.arxiv_2409_19874.wealthV`, `Papers.arxiv_2409_19874.driftH_wealthV_eq`,
  `Papers.arxiv_2409_19874.wealth_isGeometricDrift`, and
  `Papers.arxiv_2409_19874.driftSmallSet_wealthV_eq`: Lyapunov drift for `V(x) = x + 1`
  (`\eqref{eq:fd}`), `H_V(μ, μ') = (∫ x dμ + ∫ x dμ') / 2 + 1`, and small sets
  `C = {x ≥ 0 | x ≤ d - 1}` for `1 ≤ d`.
* `Papers.arxiv_2409_19874.wealthMixLower`,
  `Papers.arxiv_2409_19874.wealthMixLower_eq_srsOrderMixLower`, and
  `Papers.arxiv_2409_19874.wealthMixLower_le_smallSetOrderMixEps`: explicit order-mixing
  lower bound `e = P{η' G(d - 1) + ξ' ≤ η G(0) + ξ}` for `1 ≤ d`.
* `Papers.arxiv_2409_19874.wealth_kolmogorovMetric_le` and
  `Papers.arxiv_2409_19874.wealth_kolmogorovMetric_le_ennreal`: quantitative Kolmogorov
  convergence rate for wealth dynamics.

## Source correspondence

* `ocb2.tex` Section 4.5 (`Example: Wealth Dynamics`,
  lines 874–933): `\eqref{eq:sigma}`, `\eqref{eq:fd}`, and the Theorem 3.1 application.

## Formalization Notes

* Line 904 writes `C = {V ≤ d} = [0, d]` and lines 909–910 evaluate `G` at `d`; for
  `V(x) = x + 1` on `[0, ∞)` and `1 ≤ d`, `{x ≥ 0 | x + 1 ≤ d} = [0, d - 1]`, giving
  `e = P{η' G(d - 1) + ξ' ≤ η G(0) + ξ}`.
* Lines 920–928 include a leading `1/2` before `γ^t` and omit `+ 1` from `H_V(μ, μ')` (and
  write `2 \bar (\xi + 1)` on line 923); applying Theorem 3.1 to `V(x) = x + 1` yields
  `(1 - e)^j + (λ + 2 * (E[ξ] + 1) / d)^t * d^(j - 1) * ((∫ x dμ + ∫ x dμ') / 2 + 1)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2409_19874

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory

section WealthDynamics

local instance instPolishSpaceIciZeroWealth : PolishSpace (Set.Ici (0 : ℝ)) :=
  isClosed_Ici.polishSpace

/-! ### Wealth Recursion Step and Transition Kernel (`\eqref{eq:sigma}`) -/

/-- Wealth recursion update `F(x, (η, ξ)) = η * G x + ξ` on `[0, ∞)` (`\eqref{eq:sigma}`). -/
def wealthStep (G : Set.Ici (0 : ℝ) → Set.Ici (0 : ℝ)) (x : Set.Ici (0 : ℝ))
    (w : Set.Ici (0 : ℝ) × Set.Ici (0 : ℝ)) : Set.Ici (0 : ℝ) :=
  ⟨(w.1 : ℝ) * (G x : ℝ) + (w.2 : ℝ),
    Set.mem_Ici.mpr (add_nonneg (mul_nonneg (Set.mem_Ici.mp w.1.2)
      (Set.mem_Ici.mp (G x).2)) (Set.mem_Ici.mp w.2.2))⟩

/-- Definitional unfolding of `wealthStep`. -/
theorem wealthStep_def (G : Set.Ici (0 : ℝ) → Set.Ici (0 : ℝ)) :
    wealthStep G = fun x w ↦
      ⟨(w.1 : ℝ) * (G x : ℝ) + (w.2 : ℝ),
        Set.mem_Ici.mpr (add_nonneg (mul_nonneg (Set.mem_Ici.mp w.1.2)
          (Set.mem_Ici.mp (G x).2)) (Set.mem_Ici.mp w.2.2))⟩ := by rfl

/-- Pointwise evaluation of `wealthStep`. -/
@[simp]
theorem wealthStep_apply (G : Set.Ici (0 : ℝ) → Set.Ici (0 : ℝ)) (x : Set.Ici (0 : ℝ))
    (w : Set.Ici (0 : ℝ) × Set.Ici (0 : ℝ)) :
    wealthStep G x w =
      ⟨(w.1 : ℝ) * (G x : ℝ) + (w.2 : ℝ),
        Set.mem_Ici.mpr (add_nonneg (mul_nonneg (Set.mem_Ici.mp w.1.2)
          (Set.mem_Ici.mp (G x).2)) (Set.mem_Ici.mp w.2.2))⟩ := by rfl

/-- Real-valued coercion of `wealthStep`. -/
theorem coe_wealthStep (G : Set.Ici (0 : ℝ) → Set.Ici (0 : ℝ)) (x : Set.Ici (0 : ℝ))
    (w : Set.Ici (0 : ℝ) × Set.Ici (0 : ℝ)) :
    (wealthStep G x w : ℝ) = (w.1 : ℝ) * (G x : ℝ) + (w.2 : ℝ) := by rfl

/-- Joint measurability of `Function.uncurry (wealthStep G)` when `G` is measurable. -/
theorem measurable_wealthStep {G : Set.Ici (0 : ℝ) → Set.Ici (0 : ℝ)} (hG : Measurable G) :
    Measurable (Function.uncurry (wealthStep G)) := by
  rw [wealthStep_def]
  refine Measurable.subtype_mk ?_
  exact ((measurable_subtype_coe.comp (measurable_fst.comp measurable_snd)).mul
    (measurable_subtype_coe.comp (hG.comp measurable_fst))).add
    (measurable_subtype_coe.comp (measurable_snd.comp measurable_snd))

/-- Monotonicity of `x ↦ wealthStep G x w` when `G` is monotone. -/
theorem monotone_wealthStep {G : Set.Ici (0 : ℝ) → Set.Ici (0 : ℝ)} (hG : Monotone G)
    (w : Set.Ici (0 : ℝ) × Set.Ici (0 : ℝ)) : Monotone (fun x ↦ wealthStep G x w) := by
  intro x y hxy
  dsimp only
  rw [← Subtype.coe_le_coe, coe_wealthStep, coe_wealthStep]
  have hGxy : (G x : ℝ) ≤ (G y : ℝ) := hG hxy
  have hmul : (w.1 : ℝ) * (G x : ℝ) ≤ (w.1 : ℝ) * (G y : ℝ) :=
    mul_le_mul_of_nonneg_left hGxy (Set.mem_Ici.mp w.1.2)
  linarith

/-- Transition kernel of the wealth recursion `X_{t+1} = η_{t+1} * G(X_t) + ξ_{t+1}` with
independent shocks `(η, ξ) ~ phi × psi` (`\eqref{eq:sigma}`). -/
def wealthKernel (G : Set.Ici (0 : ℝ) → Set.Ici (0 : ℝ)) (hG_meas : Measurable G)
    (phi psi : Measure (Set.Ici (0 : ℝ))) : Kernel (Set.Ici (0 : ℝ)) (Set.Ici (0 : ℝ)) :=
  srsKernel (wealthStep G) (measurable_wealthStep hG_meas) (phi.prod psi)

/-- Definitional unfolding of `wealthKernel`. -/
theorem wealthKernel_def (G : Set.Ici (0 : ℝ) → Set.Ici (0 : ℝ)) (hG_meas : Measurable G)
    (phi psi : Measure (Set.Ici (0 : ℝ))) :
    wealthKernel G hG_meas phi psi =
      srsKernel (wealthStep G) (measurable_wealthStep hG_meas) (phi.prod psi) := by rfl

/-- Fiberwise probability measure of `wealthKernel`. -/
@[simp]
theorem wealthKernel_apply (G : Set.Ici (0 : ℝ) → Set.Ici (0 : ℝ)) (hG_meas : Measurable G)
    (phi psi : Measure (Set.Ici (0 : ℝ))) [SFinite phi] [SFinite psi]
    (x : Set.Ici (0 : ℝ)) :
    wealthKernel G hG_meas phi psi x = (phi.prod psi).map (wealthStep G x) := by
  rw [wealthKernel_def, srsKernel_apply]

/-- `wealthKernel` is a Markov kernel when `phi` and `psi` are probability measures. -/
instance isMarkovKernel_wealthKernel (G : Set.Ici (0 : ℝ) → Set.Ici (0 : ℝ))
    (hG_meas : Measurable G) (phi psi : Measure (Set.Ici (0 : ℝ)))
    [IsProbabilityMeasure phi] [IsProbabilityMeasure psi] :
    IsMarkovKernel (wealthKernel G hG_meas phi psi) := by
  rw [wealthKernel_def]
  infer_instance

/-- Stochastic monotonicity of `wealthKernel` when `G` is monotone (`ocb2.tex:888`). -/
theorem isStochasticallyMonotoneKernel_wealthKernel (G : Set.Ici (0 : ℝ) → Set.Ici (0 : ℝ))
    (hG_meas : Measurable G) (hG_mono : Monotone G) (phi psi : Measure (Set.Ici (0 : ℝ)))
    [SFinite phi] [SFinite psi] :
    IsStochasticallyMonotoneKernel (wealthKernel G hG_meas phi psi) := by
  rw [wealthKernel_def]
  exact isStochasticallyMonotoneKernel_srsKernel (wealthStep G)
    (measurable_wealthStep hG_meas) (phi.prod psi) (monotone_wealthStep hG_mono)

/-! ### Lyapunov Function `wealthV` and Geometric Drift (`\eqref{eq:fd}`) -/

/-- Lyapunov function `V(x) = x + 1` on `[0, ∞)` (`ocb2.tex:894–895`). -/
def wealthV (x : Set.Ici (0 : ℝ)) : ℝ := (x : ℝ) + 1

/-- Definitional unfolding of `wealthV`. -/
theorem wealthV_def : wealthV = fun x : Set.Ici (0 : ℝ) ↦ (x : ℝ) + 1 := by rfl

/-- Pointwise evaluation of `wealthV`. -/
@[simp]
theorem wealthV_apply (x : Set.Ici (0 : ℝ)) : wealthV x = (x : ℝ) + 1 := by rfl

/-- Measurability of `wealthV`. -/
theorem measurable_wealthV : Measurable wealthV := by
  rw [wealthV_def]
  exact measurable_subtype_coe.add_const 1

/-- Lower bound `1 ≤ wealthV x` for all `x ∈ [0, ∞)`. -/
theorem one_le_wealthV (x : Set.Ici (0 : ℝ)) : 1 ≤ wealthV x := by
  rw [wealthV_apply]
  linarith [Set.mem_Ici.mp x.2]

private lemma integrable_wealthV_of_integrable {μ : Measure (Set.Ici (0 : ℝ))}
    [IsFiniteMeasure μ] (hμ : Integrable (fun x : Set.Ici (0 : ℝ) ↦ (x : ℝ)) μ) :
    Integrable wealthV μ := by
  rw [wealthV_def]
  exact hμ.add (integrable_const 1)

/-- Initial drift energy `H_V(μ, μ') = (∫ x dμ + ∫ x dμ') / 2 + 1` for `V(x) = x + 1`. -/
theorem driftH_wealthV_eq (μ μ' : Measure (Set.Ici (0 : ℝ)))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    (hμ : Integrable (fun x : Set.Ici (0 : ℝ) ↦ (x : ℝ)) μ)
    (hμ' : Integrable (fun x : Set.Ici (0 : ℝ) ↦ (x : ℝ)) μ') :
    driftH wealthV μ μ' = (∫ x, (x : ℝ) ∂μ + ∫ x, (x : ℝ) ∂μ') / 2 + 1 := by
  rw [driftH_def]
  simp only [wealthV_apply]
  rw [integral_add hμ (integrable_const 1), integral_add hμ' (integrable_const 1)]
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]
  ring

private lemma integrable_fst_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure ν]
    {f : α → ℝ} (hf : Integrable f μ) : Integrable (fun w : α × β ↦ f w.1) (μ.prod ν) :=
  (by change Integrable f (μ.prod ν).fst; simpa using hf :
    Integrable f ((μ.prod ν).map Prod.fst)).comp_measurable measurable_fst

private lemma integrable_snd_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : β → ℝ} (hf : Integrable f ν) : Integrable (fun w : α × β ↦ f w.2) (μ.prod ν) :=
  (by change Integrable f (μ.prod ν).snd; simpa using hf :
    Integrable f ((μ.prod ν).map Prod.snd)).comp_measurable measurable_snd

private lemma integral_fst_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure ν]
    {f : α → ℝ} (hf : Integrable f μ) : ∫ w : α × β, f w.1 ∂(μ.prod ν) = ∫ a, f a ∂μ :=
  ((integral_map measurable_fst.aemeasurable (by
    change AEStronglyMeasurable f (μ.prod ν).fst
    simpa using hf.aestronglyMeasurable)).symm).trans
    (by change ∫ a, f a ∂(μ.prod ν).fst = _; simp)

private lemma integral_snd_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : β → ℝ} (hf : Integrable f ν) : ∫ w : α × β, f w.2 ∂(μ.prod ν) = ∫ b, f b ∂ν :=
  ((integral_map measurable_snd.aemeasurable (by
    change AEStronglyMeasurable f (μ.prod ν).snd
    simpa using hf.aestronglyMeasurable)).symm).trans
    (by change ∫ b, f b ∂(μ.prod ν).snd = _; simp)

/-- Geometric drift condition for `wealthKernel` with `wealthV` (`\eqref{eq:fd}`). -/
theorem wealth_isGeometricDrift {G : Set.Ici (0 : ℝ) → Set.Ici (0 : ℝ)}
    (hG_meas : Measurable G) {phi psi : Measure (Set.Ici (0 : ℝ))}
    [IsProbabilityMeasure phi] [IsProbabilityMeasure psi] {lam : ℝ}
    (hη_int : ∀ x : Set.Ici (0 : ℝ),
      Integrable (fun η : Set.Ici (0 : ℝ) ↦ (η : ℝ) * (G x : ℝ)) phi)
    (hη_le : ∀ x : Set.Ici (0 : ℝ),
      ∫ η : Set.Ici (0 : ℝ), (η : ℝ) * (G x : ℝ) ∂phi ≤ lam * (x : ℝ))
    (hξ_int : Integrable (fun ξ : Set.Ici (0 : ℝ) ↦ (ξ : ℝ)) psi) :
    IsGeometricDrift (wealthKernel G hG_meas phi psi) wealthV lam
      ((∫ ξ, (ξ : ℝ) ∂psi) + 1) := by
  have hlam : 0 ≤ lam := by
    have h0 : 0 ≤ ∫ η : Set.Ici (0 : ℝ), (η : ℝ) * (G ⟨1, zero_le_one⟩ : ℝ) ∂phi :=
      integral_nonneg fun η ↦
        mul_nonneg (Set.mem_Ici.mp η.2) (Set.mem_Ici.mp (G ⟨1, zero_le_one⟩).2)
    have h1 := hη_le ⟨1, zero_le_one⟩
    change _ ≤ lam * (1 : ℝ) at h1
    linarith
  have hbeta : 0 ≤ (∫ ξ : Set.Ici (0 : ℝ), (ξ : ℝ) ∂psi) + 1 := by
    have hξ0 : 0 ≤ ∫ ξ : Set.Ici (0 : ℝ), (ξ : ℝ) ∂psi :=
      integral_nonneg fun ξ ↦ Set.mem_Ici.mp ξ.2
    linarith
  rw [wealthKernel_def, isGeometricDrift_srsKernel_iff (wealthStep G)
    (measurable_wealthStep hG_meas) (phi.prod psi) measurable_wealthV]
  refine ⟨hlam, hbeta, one_le_wealthV, fun x ↦ ?_, fun x ↦ ?_⟩
  · have h1 := integrable_fst_prod (ν := psi) (hη_int x)
    have h2 := integrable_snd_prod (μ := phi) hξ_int
    have heq : (fun w ↦ wealthV (wealthStep G x w)) =
        fun w : Set.Ici (0 : ℝ) × Set.Ici (0 : ℝ) ↦
          (w.1 : ℝ) * (G x : ℝ) + (w.2 : ℝ) + 1 := by
      ext w
      rw [wealthV_apply, coe_wealthStep]
    rw [heq]
    exact (h1.add h2).add (integrable_const 1)
  · have h1 := integrable_fst_prod (ν := psi) (hη_int x)
    have h2 := integrable_snd_prod (μ := phi) hξ_int
    have h12 : Integrable (fun w : Set.Ici (0 : ℝ) × Set.Ici (0 : ℝ) ↦
        (w.1 : ℝ) * (G x : ℝ) + (w.2 : ℝ)) (phi.prod psi) := h1.add h2
    have hint1 := integral_fst_prod (ν := psi) (hη_int x)
    have hint2 := integral_snd_prod (μ := phi) hξ_int
    have heq : (fun w ↦ wealthV (wealthStep G x w)) =
        fun w : Set.Ici (0 : ℝ) × Set.Ici (0 : ℝ) ↦
          (w.1 : ℝ) * (G x : ℝ) + (w.2 : ℝ) + 1 := by
      ext w
      rw [wealthV_apply, coe_wealthStep]
    rw [heq, integral_add h12 (integrable_const 1), integral_add h1 h2, hint1, hint2]
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one, wealthV_apply]
    nlinarith [hη_le x, hlam]

/-- Characterization of the small set `driftSmallSet wealthV d = [0, d - 1]` for `1 ≤ d`. -/
theorem driftSmallSet_wealthV_eq {d : ℝ} (hd : 1 ≤ d) :
    driftSmallSet wealthV d = {x : Set.Ici (0 : ℝ) | (x : ℝ) ≤ d - 1} := by
  have hIic : driftSmallSet wealthV d = Set.Iic ⟨d - 1, Set.mem_Ici.mpr (sub_nonneg.mpr hd)⟩ := by
    ext x
    simp only [mem_driftSmallSet_iff, wealthV_apply, mem_Iic, ← Subtype.coe_le_coe]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hIic]
  ext x
  simp [mem_Iic, ← Subtype.coe_le_coe]

/-! ### Order-Mixing Lower Bound and Convergence Rate -/

/-- Explicit order-mixing lower bound `e = P{η' G(d - 1) + ξ' ≤ η G(0) + ξ}` for the small
set `C = {x ≥ 0 | x ≤ d - 1}` when `1 ≤ d` (`ocb2.tex:908–911`, with `d` repaired to
`d - 1`). -/
def wealthMixLower (G : Set.Ici (0 : ℝ) → Set.Ici (0 : ℝ))
    (phi psi : Measure (Set.Ici (0 : ℝ))) (d : ℝ) (hd : 1 ≤ d) : ℝ :=
  ((phi.prod psi).prod (phi.prod psi)).real
    {q | (q.2.1 : ℝ) * (G ⟨d - 1, sub_nonneg.mpr hd⟩ : ℝ) + (q.2.2 : ℝ) ≤
      (q.1.1 : ℝ) * (G ⟨0, le_rfl⟩ : ℝ) + (q.1.2 : ℝ)}

/-- Definitional unfolding of `wealthMixLower`. -/
theorem wealthMixLower_def (G : Set.Ici (0 : ℝ) → Set.Ici (0 : ℝ))
    (phi psi : Measure (Set.Ici (0 : ℝ))) (d : ℝ) (hd : 1 ≤ d) :
    wealthMixLower G phi psi d hd =
      ((phi.prod psi).prod (phi.prod psi)).real
        {q | (q.2.1 : ℝ) * (G ⟨d - 1, sub_nonneg.mpr hd⟩ : ℝ) + (q.2.2 : ℝ) ≤
          (q.1.1 : ℝ) * (G ⟨0, le_rfl⟩ : ℝ) + (q.1.2 : ℝ)} := by rfl

/-- Identification of `wealthMixLower` with `srsOrderMixLower` on `driftSmallSet wealthV d`. -/
theorem wealthMixLower_eq_srsOrderMixLower (G : Set.Ici (0 : ℝ) → Set.Ici (0 : ℝ))
    (hG_mono : Monotone G) (phi psi : Measure (Set.Ici (0 : ℝ)))
    [IsFiniteMeasure phi] [IsFiniteMeasure psi] {d : ℝ} (hd : 1 ≤ d) :
    wealthMixLower G phi psi d hd =
      srsOrderMixLower (wealthStep G) (driftSmallSet wealthV d) (phi.prod psi) := by
  let x₀ : Set.Ici (0 : ℝ) := ⟨0, le_rfl⟩
  let x₁ : Set.Ici (0 : ℝ) := ⟨d - 1, sub_nonneg.mpr hd⟩
  have hx₀ : x₀ ∈ driftSmallSet wealthV d := by
    rw [driftSmallSet_wealthV_eq hd]
    change (0 : ℝ) ≤ d - 1
    linarith
  have hx₁ : x₁ ∈ driftSmallSet wealthV d := by
    rw [driftSmallSet_wealthV_eq hd]
    change d - 1 ≤ d - 1
    exact le_rfl
  refine le_antisymm ?_ ?_
  · rw [srsOrderMixLower_eq_sInf (wealthStep G) ⟨x₀, hx₀⟩ (phi.prod psi)]
    refine le_csInf ((Set.Nonempty.prod ⟨x₀, hx₀⟩ ⟨x₀, hx₀⟩).image _) ?_
    rintro r ⟨p, hp, rfl⟩
    have hp1 : x₀ ≤ p.1 := by
      change (0 : ℝ) ≤ (p.1 : ℝ)
      exact Set.mem_Ici.mp p.1.2
    have hp2 : p.2 ≤ x₁ := by
      have hp2' := hp.2
      rw [driftSmallSet_wealthV_eq hd] at hp2'
      exact hp2'
    refine measureReal_mono fun q hq ↦ ?_
    change wealthStep G p.2 q.2 ≤ wealthStep G p.1 q.1
    rw [← Subtype.coe_le_coe, coe_wealthStep, coe_wealthStep]
    have hG1 : (G x₀ : ℝ) ≤ (G p.1 : ℝ) := hG_mono hp1
    have hG2 : (G p.2 : ℝ) ≤ (G x₁ : ℝ) := hG_mono hp2
    have h1 : (q.1.1 : ℝ) * (G x₀ : ℝ) ≤ (q.1.1 : ℝ) * (G p.1 : ℝ) :=
      mul_le_mul_of_nonneg_left hG1 (Set.mem_Ici.mp q.1.1.2)
    have h2 : (q.2.1 : ℝ) * (G p.2 : ℝ) ≤ (q.2.1 : ℝ) * (G x₁ : ℝ) :=
      mul_le_mul_of_nonneg_left hG2 (Set.mem_Ici.mp q.2.1.2)
    have hq' : (q.2.1 : ℝ) * (G x₁ : ℝ) + (q.2.2 : ℝ) ≤
        (q.1.1 : ℝ) * (G x₀ : ℝ) + (q.1.2 : ℝ) := hq
    linarith
  · have hle := srsOrderMixLower_le_apply (wealthStep G) (driftSmallSet wealthV d)
      (phi.prod psi) (p := (x₀, x₁)) ⟨hx₀, hx₁⟩
    have heq :
        {q : (Set.Ici (0 : ℝ) × Set.Ici (0 : ℝ)) × (Set.Ici (0 : ℝ) × Set.Ici (0 : ℝ)) |
          (q.2.1 : ℝ) * (G ⟨d - 1, sub_nonneg.mpr hd⟩ : ℝ) + (q.2.2 : ℝ) ≤
            (q.1.1 : ℝ) * (G ⟨0, le_rfl⟩ : ℝ) + (q.1.2 : ℝ)} =
          {q | wealthStep G (x₀, x₁).2 q.2 ≤ wealthStep G (x₀, x₁).1 q.1} := by
      ext q
      simp [← Subtype.coe_le_coe, x₀, x₁]
    rw [wealthMixLower_def, heq]
    exact hle

/-- Lower bound `wealthMixLower ≤ smallSetOrderMixEps` for `wealthKernel` (`\eqref{eq:ele}`). -/
theorem wealthMixLower_le_smallSetOrderMixEps (G : Set.Ici (0 : ℝ) → Set.Ici (0 : ℝ))
    (hG_meas : Measurable G) (hG_mono : Monotone G)
    (phi psi : Measure (Set.Ici (0 : ℝ))) [IsProbabilityMeasure phi] [IsProbabilityMeasure psi]
    {d : ℝ} (hd : 1 ≤ d) :
    wealthMixLower G phi psi d hd ≤
      smallSetOrderMixEps (wealthKernel G hG_meas phi psi) (driftSmallSet wealthV d) := by
  rw [wealthMixLower_eq_srsOrderMixLower G hG_mono phi psi hd, wealthKernel_def]
  exact srsOrderMixLower_le_smallSetOrderMixEps (wealthStep G)
    (measurable_wealthStep hG_meas) (driftSmallSet wealthV d) (phi.prod psi)

/-- **Wealth dynamics convergence rate** (Section 4.5, combining Theorem 3.1, `\eqref{eq:fd}`,
and `\eqref{eq:ele}`; repaired without the spurious `1 / 2` factor and retaining `+ 1` in
`H_V(μ, μ')`). -/
theorem wealth_kolmogorovMetric_le (G : Set.Ici (0 : ℝ) → Set.Ici (0 : ℝ))
    (hG_meas : Measurable G) (hG_mono : Monotone G)
    (phi psi : Measure (Set.Ici (0 : ℝ))) [IsProbabilityMeasure phi] [IsProbabilityMeasure psi]
    {lam d : ℝ}
    (hη_int : ∀ x : Set.Ici (0 : ℝ),
      Integrable (fun η : Set.Ici (0 : ℝ) ↦ (η : ℝ) * (G x : ℝ)) phi)
    (hη_le : ∀ x : Set.Ici (0 : ℝ),
      ∫ η : Set.Ici (0 : ℝ), (η : ℝ) * (G x : ℝ) ∂phi ≤ lam * (x : ℝ))
    (hξ_int : Integrable (fun ξ : Set.Ici (0 : ℝ) ↦ (ξ : ℝ)) psi)
    (hd : 1 ≤ d) (μ μ' : Measure (Set.Ici (0 : ℝ)))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    (hμ : Integrable (fun x : Set.Ici (0 : ℝ) ↦ (x : ℝ)) μ)
    (hμ' : Integrable (fun x : Set.Ici (0 : ℝ) ↦ (x : ℝ)) μ') (j t : ℕ) :
    kolmogorovMetric (iterLeftMarkovOp μ (wealthKernel G hG_meas phi psi) t)
        (iterLeftMarkovOp μ' (wealthKernel G hG_meas phi psi) t) ≤
      (1 - wealthMixLower G phi psi d hd) ^ j +
        (lam + 2 * ((∫ ξ, (ξ : ℝ) ∂psi) + 1) / d) ^ t * d ^ ((j : ℤ) - 1) *
          ((∫ x, (x : ℝ) ∂μ + ∫ x, (x : ℝ) ∂μ') / 2 + 1) := by
  have hdrift := wealth_isGeometricDrift hG_meas hη_int hη_le hξ_int
  rw [wealthKernel_def] at hdrift
  have hbase := kolmogorovMetric_srs_iterLeftMarkovOp_le (wealthStep G)
    (measurable_wealthStep hG_meas) (phi.prod psi) (monotone_wealthStep hG_mono) hdrift hd
    μ μ' (integrable_wealthV_of_integrable hμ) (integrable_wealthV_of_integrable hμ') j t
  rw [← wealthKernel_def, ← wealthMixLower_eq_srsOrderMixLower G hG_mono phi psi hd,
    driftGamma_def, driftH_wealthV_eq μ μ' hμ hμ'] at hbase
  exact hbase

/-- Extended-nonnegative **wealth dynamics convergence rate** without integrability assumptions
on `μ` and `μ'`. -/
theorem wealth_kolmogorovMetric_le_ennreal (G : Set.Ici (0 : ℝ) → Set.Ici (0 : ℝ))
    (hG_meas : Measurable G) (hG_mono : Monotone G)
    (phi psi : Measure (Set.Ici (0 : ℝ))) [IsProbabilityMeasure phi] [IsProbabilityMeasure psi]
    {lam d : ℝ}
    (hη_int : ∀ x : Set.Ici (0 : ℝ),
      Integrable (fun η : Set.Ici (0 : ℝ) ↦ (η : ℝ) * (G x : ℝ)) phi)
    (hη_le : ∀ x : Set.Ici (0 : ℝ),
      ∫ η : Set.Ici (0 : ℝ), (η : ℝ) * (G x : ℝ) ∂phi ≤ lam * (x : ℝ))
    (hξ_int : Integrable (fun ξ : Set.Ici (0 : ℝ) ↦ (ξ : ℝ)) psi)
    (hd : 1 ≤ d) (μ μ' : Measure (Set.Ici (0 : ℝ)))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] (j t : ℕ) :
    ENNReal.ofReal
        (kolmogorovMetric (iterLeftMarkovOp μ (wealthKernel G hG_meas phi psi) t)
          (iterLeftMarkovOp μ' (wealthKernel G hG_meas phi psi) t)) ≤
      ENNReal.ofReal ((1 - wealthMixLower G phi psi d hd) ^ j) +
        ENNReal.ofReal ((lam + 2 * ((∫ ξ, (ξ : ℝ) ∂psi) + 1) / d) ^ t * d ^ ((j : ℤ) - 1)) *
          ennrealDriftH wealthV μ μ' := by
  have hdrift := wealth_isGeometricDrift hG_meas hη_int hη_le hξ_int
  rw [wealthKernel_def] at hdrift
  have hbase := kolmogorovMetric_srs_iterLeftMarkovOp_le_ennreal (wealthStep G)
    (measurable_wealthStep hG_meas) (phi.prod psi) (monotone_wealthStep hG_mono) hdrift hd
    μ μ' j t
  rw [← wealthKernel_def, ← wealthMixLower_eq_srsOrderMixLower G hG_mono phi psi hd,
    driftGamma_def] at hbase
  exact hbase

end WealthDynamics

end Papers.arxiv_2409_19874
