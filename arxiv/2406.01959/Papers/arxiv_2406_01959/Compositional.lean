module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Jiang, Sifan Yang, Yibo Wang, Lijun
   Zhang, "Adaptive Variance Reduction for Stochastic Optimization under Weaker Assumptions",
   arXiv:2406.01959 (arXiv:2406.01959v1), https://arxiv.org/abs/2406.01959. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2406_01959.Compositional.Absorption
public import Papers.arxiv_2406_01959.Convergence

import PaperLib.Optimization.FirstOrder.AdaptivePowerSum
import PaperLib.Probability.StochasticApproximation.RandomizedStopping
import PaperLib.Probability.StochasticApproximation.Storm
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Independence.InfinitePi

/-!
# Compositional Ada-STORM: Theorem 3, Errata Counterexamples, and 2D Witness

Formalization of Theorem 3, genuine-carrier counterexamples for the
Section 4 / Appendix C oracle-batching and sample-sharing errata, and a nontrivial 2D Euclidean
non-convex compositional optimization witness from Wei Jiang, Sifan Yang, Yibo Wang, and Lijun
Zhang, *Adaptive Variance Reduction for Stochastic Optimization under Weaker Assumptions*
(`arXiv:2406.01959v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2406_01959.compositionalStorm_rate_explicit`,
  `Papers.arxiv_2406_01959.compositionalStorm_rate_nonneg`,
  `Papers.arxiv_2406_01959.compositionalStorm_rate`: explicit and `α`-factored `O(T^{-1/3})`
  convergence guarantees for Compositional STORM at an independent uniform stopping iterate
  (Theorem 3).
* `Papers.arxiv_2406_01959.compositional_unbatched_v0_counterexample`: genuine-carrier
  counterexample showing that an unbatched inner sample `ζ₁` in `v₁` (Section 4, line 325) forces
  `𝔼[(η₁ / β) ‖v₁ - G₁‖²] = T^{1/3}`, violating the `O(σ²)` initial-batch bound in Appendix C
  (lines 887–889).
* `Papers.arxiv_2406_01959.compositional_shared_zeta_counterexample`: genuine-carrier
  counterexample showing that reusing a single inner draw `ζ_{t+1}` across `u_{t+1}` and
  `v_{t+1}` biases `∇f(u_{t+1}; ξ_{t+1}) ∇g(x_{t+1}; ζ_{t+1})`
  and strictly violates the conditional variance-reduction inequality eq. `(881)` at a reachable
  `t = 0` Algorithm 2 state (`T = 512`).
* `Papers.arxiv_2406_01959.witness2DCompositionalProblem`,
  `Papers.arxiv_2406_01959.exists_euclidean_fin2_nonconvex_compositionalStorm_witness`:
  nontrivial 2D Euclidean non-convex compositional optimization witness satisfying every
  hypothesis and conclusion of `compositionalStorm_rate_explicit`.

## Source correspondence

From `neurips_2024.tex` (`arXiv:2406.01959v1`):
* Section 4 and Appendix C, Theorem `\label{thm:main_0+}` (`eq. 939-941`):
  `compositionalStorm_rate_explicit`, `compositionalStorm_rate_nonneg`,
  `compositionalStorm_rate`.

## Formalization Notes

1. **Unbatched inner sample `ζ₁` in initial estimator `v₁` (Section 4, line 325; Appendix C,
   lines 887–889)**: Section 4 defines `v₁ = (1 / B₀) ∑_{i=1}^{B₀} ∇f(u₁; ξ₁^i) ∇g(x₁; ζ₁)` with a
   single shared inner draw `ζ₁`, whereas Appendix C bounds `𝔼[(η₁ / β) ‖v₁ - G₁‖²]` as `O(σ²)` via
   mini-batch variance reduction. Theorem `compositional_unbatched_v0_counterexample` exhibits a
   `CompositionalStormProblem` (`C = L = σ = 1`) where the unbatched `v₁` yields
   `𝔼[(η₁ / β) ‖v₁ - G₁‖²] = T^{1/3}` (`= 10 > (1 + 4 C²) σ²` at `T = 1000`). Drawing independent
   initial inner samples `ζ_{v,0}^i` (`compositionalStormV_zero`) restores `O(C² σ²)`.
2. **Shared inner sample `ζ_{t+1}` between `u_{t+1}` and `v_{t+1}` (Section 4, eqs. `\ref{CP-u}`–
   `\ref{CP-v}`; Appendix C, lines 878–882)**: Reusing `ζ_{t+1}` in both `u_{t+1}` and `∇g(x_{t+1};
   ζ_{t+1})` couples `∇f(u_{t+1}; ξ_{t+1})` with `∇g(x_{t+1}; ζ_{t+1})`, breaking conditional
   unbiasedness in eq. `(878)` and violating eq. `(881)`
   (`compositional_shared_zeta_counterexample`). Drawing independent inner samples `ζ_{u,t}` and
   `ζ_{v,t}` (`compositionalStormU_succ`, `compositionalStormV_succ`) repairs conditional centering
   and proves Theorem 3.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2406_01959

/-! ### 1. Convergence Rate Guarantees (Theorem 3 / `thm:main_0+`) -/

section ConvergenceRates

variable {H₁ H₂ Ξ Ζ Ω : Type*} [mΞ : MeasurableSpace Ξ] [mΖ : MeasurableSpace Ζ]
  {μ : Measure Ξ} {ν : Measure Ζ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [MeasurableSpace H₁] [BorelSpace H₁] [SecondCountableTopology H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
  [MeasurableSpace H₂] [BorelSpace H₂] [SecondCountableTopology H₂]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

private lemma sigmaFam_le_comap_stream {B₀ : ℕ}
    (ζ_u0 ζ_v0 : Fin B₀ → Ω → Ζ) (ξ₀ : Fin B₀ → Ω → Ξ)
    (ζ_u ζ_v : ℕ → Ω → Ζ) (ξ : ℕ → Ω → Ξ) (idx : CompositionalOracleIdx B₀) :
    compositionalSigmaFam (Ξ := Ξ) (Ζ := Ζ) ζ_u0 ζ_v0 ξ₀ ζ_u ζ_v ξ idx ≤
      (MeasurableSpace.pi : MeasurableSpace (CompositionalOracleIdx B₀ → Ζ ⊕ Ξ)).comap
        (fun ω i ↦ compositionalOracleStream ζ_u0 ζ_v0 ξ₀ ζ_u ζ_v ξ i ω) := by
  let Θ : Ω → CompositionalOracleIdx B₀ → Ζ ⊕ Ξ :=
    fun ω i ↦ compositionalOracleStream ζ_u0 ζ_v0 ξ₀ ζ_u ζ_v ξ i ω
  have hcoord : ∀ j : CompositionalOracleIdx B₀,
      (Sum.instMeasurableSpace (m₁ := mΖ) (m₂ := mΞ)).comap (fun ω ↦ Θ ω j) ≤
        (MeasurableSpace.pi : MeasurableSpace (CompositionalOracleIdx B₀ → Ζ ⊕ Ξ)).comap Θ :=
    fun j ↦ ((measurable_pi_apply j).comp (Measurable.of_comap_le (f := Θ) le_rfl)).comap_le
  let mS : MeasurableSpace (Ζ ⊕ Ξ) := Sum.instMeasurableSpace (m₁ := mΖ) (m₂ := mΞ)
  cases idx with
  | zu0 i =>
    refine (MeasurableSpace.comap_mono (m₂ := mS.comap (Sum.inl : Ζ → Ζ ⊕ Ξ))
      fun s hs ↦ ⟨Sum.inl '' s, MeasurableSet.inl_image hs,
        Set.preimage_image_eq s Sum.inl_injective⟩).trans ?_
    rw [MeasurableSpace.comap_comp]; exact hcoord (.zu0 i)
  | zv0 i =>
    refine (MeasurableSpace.comap_mono (m₂ := mS.comap (Sum.inl : Ζ → Ζ ⊕ Ξ))
      fun s hs ↦ ⟨Sum.inl '' s, MeasurableSet.inl_image hs,
        Set.preimage_image_eq s Sum.inl_injective⟩).trans ?_
    rw [MeasurableSpace.comap_comp]; exact hcoord (.zv0 i)
  | xi0 i =>
    refine (MeasurableSpace.comap_mono (m₂ := mS.comap (Sum.inr : Ξ → Ζ ⊕ Ξ))
      fun s hs ↦ ⟨Sum.inr '' s, MeasurableSet.inr_image hs,
        Set.preimage_image_eq s Sum.inr_injective⟩).trans ?_
    rw [MeasurableSpace.comap_comp]; exact hcoord (.xi0 i)
  | zu t =>
    refine (MeasurableSpace.comap_mono (m₂ := mS.comap (Sum.inl : Ζ → Ζ ⊕ Ξ))
      fun s hs ↦ ⟨Sum.inl '' s, MeasurableSet.inl_image hs,
        Set.preimage_image_eq s Sum.inl_injective⟩).trans ?_
    rw [MeasurableSpace.comap_comp]; exact hcoord (.zu t)
  | zv t =>
    refine (MeasurableSpace.comap_mono (m₂ := mS.comap (Sum.inl : Ζ → Ζ ⊕ Ξ))
      fun s hs ↦ ⟨Sum.inl '' s, MeasurableSet.inl_image hs,
        Set.preimage_image_eq s Sum.inl_injective⟩).trans ?_
    rw [MeasurableSpace.comap_comp]; exact hcoord (.zv t)
  | xi t =>
    refine (MeasurableSpace.comap_mono (m₂ := mS.comap (Sum.inr : Ξ → Ζ ⊕ Ξ))
      fun s hs ↦ ⟨Sum.inr '' s, MeasurableSet.inr_image hs,
        Set.preimage_image_eq s Sum.inr_injective⟩).trans ?_
    rw [MeasurableSpace.comap_comp]; exact hcoord (.xi t)

/-- **Explicit-constant compositional Ada-STORM convergence bound:** under literal Assumptions 4–6
(`CompositionalStormProblem`), expected compositional gradient norm at an independent uniform
stopping iterate `τ : Ω → Fin T` decays at rate `compositionalExplicitConst α prob.ΔF
(Real.sqrt (2 * prob.C ^ 2 + 2 * prob.σ ^ 2)) prob.L prob.σ * (T : ℝ) ^ (-1 / 3 : ℝ)` for
`0 < α < 1 / 3` and `1 ≤ T`. -/
theorem compositionalStorm_rate_explicit
    (prob : CompositionalStormProblem H₁ H₂ Ξ Ζ μ ν) {T : ℕ} (hT : 1 ≤ T)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 3)
    {ζ_u0 ζ_v0 : Fin (adaStormB₀ T) → Ω → Ζ} {ξ₀ : Fin (adaStormB₀ T) → Ω → Ξ}
    {ζ_u ζ_v : ℕ → Ω → Ζ} {ξ : ℕ → Ω → Ξ}
    (hζu0_meas : ∀ i, Measurable (ζ_u0 i)) (hζv0_meas : ∀ i, Measurable (ζ_v0 i))
    (hξ0_meas : ∀ i, Measurable (ξ₀ i)) (hζu_meas : ∀ t, Measurable (ζ_u t))
    (hζv_meas : ∀ t, Measurable (ζ_v t)) (hξ_meas : ∀ t, Measurable (ξ t))
    (hζu0_map : ∀ i, P.map (ζ_u0 i) = ν) (hζv0_map : ∀ i, P.map (ζ_v0 i) = ν)
    (hξ0_map : ∀ i, P.map (ξ₀ i) = μ) (hζu_map : ∀ t, P.map (ζ_u t) = ν)
    (hζv_map : ∀ t, P.map (ζ_v t) = ν) (hξ_map : ∀ t, P.map (ξ t) = μ)
    (hIndep : iIndepFun (compositionalOracleStream ζ_u0 ζ_v0 ξ₀ ζ_u ζ_v ξ) P)
    {τ : Ω → Fin T} (hτ_meas : Measurable τ)
    (hτ_unif : ∀ k : Fin T, P {ω | τ ω = k} = ENNReal.ofReal (T : ℝ)⁻¹)
    (hτ_indep : IndepFun τ
      (fun ω i ↦ compositionalOracleStream ζ_u0 ζ_v0 ξ₀ ζ_u ζ_v ξ i ω) P) :
    ∫ ω, ‖compositionalGrad prob.dg prob.gradf prob.g
        (compositionalStormX prob.x₀ prob.gEst prob.dgEst prob.gradfEst
          T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v (τ ω) ω)‖ ∂P ≤
      compositionalExplicitConst α prob.ΔF
          (Real.sqrt (2 * prob.C ^ 2 + 2 * prob.σ ^ 2)) prob.L prob.σ *
        (T : ℝ) ^ (-1 / 3 : ℝ) := by
  let mprob := prob.toMomentProblem
  let x := compositionalStormX mprob.x₀ mprob.gEst mprob.dgEst mprob.gradfEst
    T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v
  let v := compositionalStormV mprob.x₀ mprob.gEst mprob.dgEst mprob.gradfEst
    T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v
  let ℱ := compositionalFiltration ζ_u0 ζ_v0 ξ₀ ζ_u ζ_v ξ
    hζu0_meas hζv0_meas hξ0_meas hζu_meas hζv_meas hξ_meas
  let G := compositionalGrad mprob.dg mprob.gradf mprob.g
  have hml := compositionalStorm_measurable_L2 mprob hT hα0.le hζu0_meas hζv0_meas hξ0_meas
    hζu_meas hζv_meas hξ_meas hζu0_map hζv0_map hξ0_map hζu_map hζv_map hξ_map hIndep
  have herr := compositionalStorm_errors_L2 mprob hT hα0.le hζu0_meas hζv0_meas hξ0_meas
    hζu_meas hζv_meas hξ_meas hζu0_map hζv0_map hξ0_map hζu_map hζv_map hξ_map hIndep
  have hG_L2 : ∀ t, MemLp (fun ω ↦ G (x t ω)) 2 P := fun t ↦ by
    have hsub := (hml t t le_rfl).2.2.2.2.2.2.1.sub (herr t).2.2
    exact hsub.congr_norm ((mprob.continuous_compositionalGrad.measurable.comp
      ((hml t t le_rfl).2.1.mono (ℱ.le t) le_rfl)).aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ by
        change ‖v t ω - (v t ω - G (x t ω))‖ = ‖G (x t ω)‖; rw [sub_sub_cancel])
  have hg_int : ∀ t < T, Integrable (fun ω ↦ ‖G (x t ω)‖) P := fun t _ ↦
    (hG_L2 t).norm.integrable one_le_two
  have hℱ_le : ∀ k, ℱ k ≤ (MeasurableSpace.pi :
      MeasurableSpace (CompositionalOracleIdx (adaStormB₀ T) → Ζ ⊕ Ξ)).comap
        (fun ω i ↦ compositionalOracleStream ζ_u0 ζ_v0 ξ₀ ζ_u ζ_v ξ i ω) := fun k ↦ by
    have hs := sigmaFam_le_comap_stream ζ_u0 ζ_v0 ξ₀ ζ_u ζ_v ξ
    exact sup_le (sup_le (sup_le (sup_le (sup_le
      (iSup_le fun i ↦ hs (.zu0 i)) (iSup_le fun i ↦ hs (.zv0 i)))
      (iSup_le fun i ↦ hs (.xi0 i))) (iSup₂_le fun s _ ↦ hs (.zu s)))
      (iSup₂_le fun s _ ↦ hs (.zv s))) (iSup₂_le fun s _ ↦ hs (.xi s))
  have hg_meas : ∀ k : Fin T, Measurable[ℱ k] (fun ω ↦ ‖G (x k ω)‖) := fun k ↦ by
    let : MeasurableSpace Ω := ℱ k
    exact (mprob.continuous_compositionalGrad.measurable.comp (hml k k le_rfl).2.1).norm
  have hind_k : ∀ k : Fin T, IndepFun τ (fun ω ↦ ‖G (x k ω)‖) P := fun k ↦
    ProbabilityTheory.indep_of_indep_of_le_right hτ_indep ((hg_meas k).comap_le.trans (hℱ_le k))
  have hstop := ProbabilityTheory.integral_norm_grad_stopping_eq hτ_meas hτ_unif hg_int hind_k
  have hv_int : ∀ t, Integrable (fun ω ↦ ‖v t ω‖) P := fun t ↦
    (hml t t le_rfl).2.2.2.2.2.2.1.norm.integrable one_le_two
  have he_int : ∀ t, Integrable (fun ω ↦ ‖v t ω - G (x t ω)‖) P := fun t ↦
    (herr t).2.2.norm.integrable one_le_two
  have htri : ∀ t < T, ∫ ω, ‖G (x t ω)‖ ∂P ≤
      ∫ ω, ‖v t ω‖ ∂P + ∫ ω, ‖v t ω - G (x t ω)‖ ∂P := fun t ht ↦ by
    have hve_int : Integrable (fun ω ↦ ‖v t ω‖ + ‖v t ω - G (x t ω)‖) P :=
      (hv_int t).add (he_int t)
    exact (integral_mono (hg_int t ht) hve_int fun ω ↦ by
      simpa only [sub_sub_cancel] using norm_sub_le (v t ω) (v t ω - G (x t ω))).trans_eq
      (integral_add (hv_int t) (he_int t))
  have hsum_tri : (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, ‖G (x t ω)‖ ∂P ≤
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, ‖v t ω‖ ∂P +
        (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, ‖v t ω - G (x t ω)‖ ∂P := by
    have h1 := Finset.sum_le_sum fun t ht ↦ htri t (Finset.mem_range.1 ht)
    rw [Finset.sum_add_distrib] at h1
    exact (mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 (Nat.cast_nonneg T))).trans_eq
      (mul_add _ _ _)
  have h1 := compositionalStorm_avg_v_norm_le mprob hT hα0 hα1 hζu0_meas hζv0_meas hξ0_meas
    hζu_meas hζv_meas hξ_meas hζu0_map hζv0_map hξ0_map hζu_map hζv_map hξ_map hIndep
  have h2 := compositionalStorm_error_sum_bound mprob hT hα0 hα1 hζu0_meas hζv0_meas hξ0_meas
    hζu_meas hζv_meas hξ_meas hζu0_map hζv0_map hξ0_map hζu_map hζv_map hξ_map hIndep
  change ∫ ω, ‖G (x (τ ω) ω)‖ ∂P ≤
    compositionalExplicitConst α mprob.ΔF mprob.C mprob.L mprob.σ * (T : ℝ) ^ (-1 / 3 : ℝ)
  rw [hstop, compositionalExplicitConst_def]
  dsimp only [G, x, v] at hsum_tri h1 h2 ⊢
  linarith

/-- Nonnegativity of `compositionalStorm_rate_explicit`'s upper bound. -/
theorem compositionalStorm_rate_nonneg {α ΔF C L σ : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 3)
    (hΔF : 0 ≤ ΔF) (hC : 0 ≤ C) (hL : 0 ≤ L) (T : ℕ) :
    0 ≤ compositionalExplicitConst α ΔF C L σ * (T : ℝ) ^ (-1 / 3 : ℝ) :=
  mul_nonneg (compositionalExplicitConst_nonneg hα0 hα1 hΔF hC hL)
    (Real.rpow_nonneg (Nat.cast_nonneg T) _)

private lemma compositionalExplicitConst_le_asymp {α ΔF C L σ : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1 / 3) (hΔF : 0 ≤ ΔF) (hC : 0 ≤ C) (hL : 0 ≤ L) (hσ : 0 ≤ σ) :
    compositionalExplicitConst α ΔF C L σ ≤
      compositionalAsympConst α * (1 + ΔF + C + L + σ) ^ (3 / α) := by
  generalize hB_def : 1 + ΔF + C + L + σ = B
  generalize hE_def : 6 * (1 - α) / α = E
  generalize hKA_def : 8 * C ^ 2 * L ^ 2 + 76 * C ^ 4 * L ^ 2 = KA
  generalize hKB_def : L * C ^ 2 + C * L = KB
  have h1B : 1 ≤ B := by linarith
  have hB0 : 0 ≤ B := zero_le_one.trans h1B
  have h1α : 0 < 1 - α := by linarith
  have h12α : 0 < 1 - 2 * α := by linarith
  have h13α : 0 < 1 - 3 * α := by linarith
  have h6E : (6 : ℝ) ≤ E := by rw [← hE_def, le_div_iff₀ hα0]; linarith
  have hΔ_B : ΔF ≤ B := by linarith
  have hC_B : C ≤ B := by linarith
  have hL_B : L ≤ B := by linarith
  have hσ_B : σ ≤ B := by linarith
  have hpow_le : ∀ {k : ℕ}, k ≤ 6 → B ^ k ≤ B ^ E := fun {k} hk ↦ by
    rw [← Real.rpow_natCast B k]
    exact Real.rpow_le_rpow_of_exponent_le h1B ((Nat.cast_le.2 hk).trans h6E)
  have hΔ_E : ΔF ≤ B ^ E := hΔ_B.trans ((pow_one B).symm.trans_le (hpow_le (by omega)))
  have hC2σ2_E : C ^ 2 * σ ^ 2 ≤ B ^ E :=
    ((mul_le_mul (pow_le_pow_left₀ hC hC_B 2) (pow_le_pow_left₀ hσ hσ_B 2)
      (sq_nonneg _) (sq_nonneg B)).trans_eq (by ring : B ^ 2 * B ^ 2 = B ^ 4)).trans
        (hpow_le (k := 4) (by omega))
  have hC2L2σ2_E : C ^ 2 * L ^ 2 * σ ^ 2 ≤ B ^ E := by
    have hcl := (mul_le_mul (pow_le_pow_left₀ hC hC_B 2) (pow_le_pow_left₀ hL hL_B 2)
      (sq_nonneg _) (sq_nonneg B)).trans_eq (by ring : B ^ 2 * B ^ 2 = B ^ 4)
    exact ((mul_le_mul hcl (pow_le_pow_left₀ hσ hσ_B 2) (sq_nonneg _)
      (pow_nonneg hB0 4)).trans_eq (by ring : B ^ 4 * B ^ 2 = B ^ 6)).trans (hpow_le le_rfl)
  have hKA_B6 : KA ≤ 84 * B ^ 6 := by
    have hc2 := pow_le_pow_left₀ hC hC_B 2
    have hc4 := pow_le_pow_left₀ hC hC_B 4
    have hl2 := pow_le_pow_left₀ hL hL_B 2
    have h1 : C ^ 2 * L ^ 2 ≤ B ^ 6 :=
      ((mul_le_mul hc2 hl2 (sq_nonneg _) (sq_nonneg B)).trans_eq
        (by ring : B ^ 2 * B ^ 2 = B ^ 4)).trans (pow_le_pow_right₀ h1B (by omega))
    have h2 : C ^ 4 * L ^ 2 ≤ B ^ 6 :=
      (mul_le_mul hc4 hl2 (sq_nonneg _) (pow_nonneg hB0 4)).trans_eq
        (by ring : B ^ 4 * B ^ 2 = B ^ 6)
    linarith
  have hKB_B3 : KB ≤ 2 * B ^ 3 := by
    have h1 : L * C ^ 2 ≤ B ^ 3 :=
      (mul_le_mul hL_B (pow_le_pow_left₀ hC hC_B 2) (sq_nonneg _) hB0).trans_eq
        (by ring : B * B ^ 2 = B ^ 3)
    have h2 : C * L ≤ B ^ 3 :=
      ((mul_le_mul hC_B hL_B hL hB0).trans_eq (by ring : B * B = B ^ 2)).trans
        (pow_le_pow_right₀ h1B (by omega))
    linarith
  have hrpow_B : ∀ (X X1 d p : ℝ) (k : ℕ), 0 ≤ X → 0 ≤ X1 → 0 < d → 0 ≤ p →
      X ≤ X1 * B ^ k → (k : ℝ) * p ≤ E → (X / d) ^ p ≤ (X1 / d) ^ p * B ^ E := by
    intro X X1 d p k hX hX1 hd hp hXB hkp
    have hdiv : X / d ≤ (X1 / d) * B ^ k := by
      rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hXB hd.le
    refine ((Real.rpow_le_rpow (div_nonneg hX hd.le) hdiv hp).trans_eq
      (Real.mul_rpow (div_nonneg hX1 hd.le) (pow_nonneg hB0 k))).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (div_nonneg hX1 hd.le) p)
    rw [← Real.rpow_natCast B k, ← Real.rpow_mul hB0]
    exact Real.rpow_le_rpow_of_exponent_le h1B hkp
  have hKA_nn : 0 ≤ KA := by
    rw [← hKA_def]; exact add_nonneg (by positivity) (by positivity)
  have hKB_nn : 0 ≤ KB := by
    rw [← hKB_def]; exact add_nonneg (mul_nonneg hL (sq_nonneg C)) (mul_nonneg hC hL)
  have hKA_E : KA ≤ 84 * B ^ E :=
    hKA_B6.trans (mul_le_mul_of_nonneg_left (hpow_le le_rfl) (by norm_num))
  have hKB_E : KB ≤ 2 * B ^ E :=
    hKB_B3.trans (mul_le_mul_of_nonneg_left (hpow_le (by omega)) (by norm_num))
  have he_1 : ((6 : ℕ) : ℝ) * (1 / (3 * α)) ≤ E := by
    rw [← hE_def, Nat.cast_ofNat, show (6 : ℝ) * (1 / (3 * α)) = 2 / α by
      field_simp [hα0.ne']; norm_num]
    exact div_le_div_of_nonneg_right (by linarith) hα0.le
  have he_2 : ((6 : ℕ) : ℝ) * ((1 - α) / (2 * α)) ≤ E := by
    rw [← hE_def, Nat.cast_ofNat,
      show (6 : ℝ) * ((1 - α) / (2 * α)) = 3 * (1 - α) / α by field_simp [hα0.ne']; ring]
    exact div_le_div_of_nonneg_right (by linarith) hα0.le
  have he_3 : ((3 : ℕ) : ℝ) * (1 / (2 * α)) ≤ E := by
    rw [← hE_def, Nat.cast_ofNat,
      show (3 : ℝ) * (1 / (2 * α)) = (3 / 2 : ℝ) / α by field_simp [hα0.ne']]
    exact div_le_div_of_nonneg_right (by linarith) hα0.le
  have he_4 : ((3 : ℕ) : ℝ) * ((1 - α) / α) ≤ E := by
    rw [← hE_def, Nat.cast_ofNat, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) hα0.le
  have he_5 : ((6 : ℕ) : ℝ) * (1 / (2 * α)) ≤ E := by
    rw [← hE_def, Nat.cast_ofNat,
      show (6 : ℝ) * (1 / (2 * α)) = 3 / α by field_simp [hα0.ne']; norm_num]
    exact div_le_div_of_nonneg_right (by linarith) hα0.le
  have he_6 : ((6 : ℕ) : ℝ) * ((1 - α) / α) ≤ E := by
    rw [← hE_def, Nat.cast_ofNat, mul_div_assoc]
  have hb1 := hrpow_B KA 84 (1 - 3 * α) (1 / (3 * α)) 6 hKA_nn (by norm_num) h13α
    (div_nonneg zero_le_one (by linarith)) hKA_B6 he_1
  have hb2 := hrpow_B KA 84 (1 - 3 * α) ((1 - α) / (2 * α)) 6 hKA_nn (by norm_num) h13α
    (div_nonneg h1α.le (by linarith)) hKA_B6 he_2
  have hb3 := hrpow_B KB 2 (1 - 2 * α) (1 / (2 * α)) 3 hKB_nn (by norm_num) h12α
    (div_nonneg zero_le_one (by linarith)) hKB_B3 he_3
  have hb4 := hrpow_B KB 2 (1 - 2 * α) ((1 - α) / α) 3 hKB_nn (by norm_num) h12α
    (div_nonneg h1α.le hα0.le) hKB_B3 he_4
  have he_b1 := hrpow_B KA 84 (1 - 2 * α) (1 / (2 * α)) 6 hKA_nn (by norm_num) h12α
    (div_nonneg zero_le_one (by linarith)) hKA_B6 he_5
  have he_b2 := hrpow_B KA 84 (1 - 2 * α) ((1 - α) / α) 6 hKA_nn (by norm_num) h12α
    (div_nonneg h1α.le hα0.le) hKA_B6 he_6
  have hc_t1 : 0 ≤ 3 * α * ((8 * (1 - 3 * α)) ^ ((1 - 3 * α) / (3 * α))) :=
    mul_nonneg (by linarith) (Real.rpow_nonneg (by linarith) _)
  have hc_t2 : 0 ≤ ((2 * α) / (1 - α)) *
      ((8 * (1 - 3 * α) / (1 - α)) ^ ((1 - 3 * α) / (2 * α))) :=
    mul_nonneg (div_nonneg (by linarith) h1α.le)
      (Real.rpow_nonneg (div_nonneg (by linarith) h1α.le) _)
  have hc_t3 : 0 ≤ 2 * α * ((8 * (1 - 2 * α)) ^ ((1 - 2 * α) / (2 * α))) :=
    mul_nonneg (by linarith) (Real.rpow_nonneg (by linarith) _)
  have hc_t4 : 0 ≤ (α / (1 - α)) * ((8 * (1 - 2 * α) / (1 - α)) ^ ((1 - 2 * α) / α)) :=
    mul_nonneg (div_nonneg hα0.le h1α.le)
      (Real.rpow_nonneg (div_nonneg (by linarith) h1α.le) _)
  have hc_e1 : 0 ≤ compositionalErrCoeff1 α :=
    mul_nonneg (by linarith) (Real.rpow_nonneg h12α.le _)
  have hc_e2 : 0 ≤ compositionalErrCoeff2 α :=
    mul_nonneg (div_nonneg hα0.le h1α.le) (Real.rpow_nonneg (div_nonneg h12α.le h1α.le) _)
  have hnoise_E : (12 * C ^ 2 + 102 * C ^ 2 * L ^ 2) * σ ^ 2 ≤ 114 * B ^ E := by
    rw [add_mul, mul_assoc, mul_assoc]; linarith [hC2σ2_E, hC2L2σ2_E]
  have hC0_bd : compositionalAbsorbC0 α ΔF C L σ ≤ compositionalAbsorbC0 α 1 1 1 1 * B ^ E := by
    have hm1 := mul_le_mul_of_nonneg_left hb1 hc_t1
    have hm2 := mul_le_mul_of_nonneg_left hb2 hc_t2
    have hm3 := mul_le_mul_of_nonneg_left hb3 hc_t3
    have hm4 := mul_le_mul_of_nonneg_left hb4 hc_t4
    rw [compositionalAbsorbC0_def, compositionalAbsorbC0_def, hKA_def, hKB_def,
      show 2 * (1 : ℝ) + (12 * 1 ^ 2 + 102 * 1 ^ 2 * 1 ^ 2) * 1 ^ 2 = 116 by norm_num,
      show 8 * (1 : ℝ) ^ 2 * 1 ^ 2 + 76 * 1 ^ 4 * 1 ^ 2 = 84 by norm_num,
      show (1 : ℝ) * 1 ^ 2 + 1 * 1 = 2 by norm_num,
      Optimization.adaptiveClippedAbsorbConst_def, Optimization.adaptiveClippedAbsorbConst_def]
    linarith [hΔ_E, hnoise_E, hKA_E, hKB_E]
  have hErr_bd : compositionalErrConst α ΔF C L σ ≤
      compositionalErrConst α 1 1 1 1 * B ^ E := by
    have hm1 := mul_le_mul_of_nonneg_left he_b1 hc_e1
    have hm2 := mul_le_mul_of_nonneg_left he_b2 hc_e2
    rw [compositionalErrConst_def, compositionalErrConst_def]
    dsimp only
    rw [hKA_def, show (12 * (1 : ℝ) ^ 2 + 102 * 1 ^ 2 * 1 ^ 2) * 1 ^ 2 = 114 by norm_num,
      show 8 * (1 : ℝ) ^ 2 * 1 ^ 2 + 76 * 1 ^ 4 * 1 ^ 2 = 84 by norm_num]
    linarith [hnoise_E, hKA_E, hC0_bd]
  have hC0_nn := compositionalAbsorbC0_nonneg hα0 hα1 hΔF hC hL (σ := σ)
  have hC0_1 := compositionalAbsorbC0_nonneg hα0 hα1 zero_le_one zero_le_one zero_le_one (σ := 1)
  have hErr_1 := compositionalErrConst_nonneg hα0 hα1 zero_le_one zero_le_one zero_le_one (σ := 1)
  have hBE_half : (B ^ E) ^ (1 / 2 : ℝ) ≤ B ^ (3 / α) := by
    rw [← Real.rpow_mul hB0]
    refine Real.rpow_le_rpow_of_exponent_le h1B ?_
    rw [← hE_def, show 6 * (1 - α) / α * (1 / 2 : ℝ) = (3 - 3 * α) / α by ring]
    exact div_le_div_of_nonneg_right (by linarith) hα0.le
  have hp1 : (compositionalAbsorbC0 α ΔF C L σ) ^ (1 / 2 : ℝ) ≤
      (compositionalAbsorbC0 α 1 1 1 1) ^ (1 / 2 : ℝ) * B ^ (3 / α) :=
    ((Real.rpow_le_rpow hC0_nn hC0_bd (by norm_num)).trans_eq
      (Real.mul_rpow hC0_1 (Real.rpow_nonneg hB0 E))).trans
        (mul_le_mul_of_nonneg_left hBE_half (Real.rpow_nonneg hC0_1 _))
  have hp2 : (4 * compositionalAbsorbC0 α ΔF C L σ) ^ (1 / (2 * (1 - α))) ≤
      (4 * compositionalAbsorbC0 α 1 1 1 1) ^ (1 / (2 * (1 - α))) * B ^ (3 / α) := by
    have hmul : 4 * compositionalAbsorbC0 α ΔF C L σ ≤
        (4 * compositionalAbsorbC0 α 1 1 1 1) * B ^ E := by linarith
    refine ((Real.rpow_le_rpow (mul_nonneg (by norm_num) hC0_nn) hmul
      (div_nonneg zero_le_one (by linarith))).trans_eq
      (Real.mul_rpow (mul_nonneg (by norm_num) hC0_1) (Real.rpow_nonneg hB0 E))).trans_eq ?_
    rw [← Real.rpow_mul hB0, ← hE_def,
      show 6 * (1 - α) / α * (1 / (2 * (1 - α))) = 3 / α by field_simp [hα0.ne', h1α.ne']; ring]
  have hp3 : Real.sqrt (compositionalErrConst α ΔF C L σ) ≤
      Real.sqrt (compositionalErrConst α 1 1 1 1) * B ^ (3 / α) := by
    refine ((Real.sqrt_le_sqrt hErr_bd).trans_eq (Real.sqrt_mul hErr_1 (B ^ E))).trans ?_
    rw [Real.sqrt_eq_rpow (B ^ E)]
    exact mul_le_mul_of_nonneg_left hBE_half (Real.sqrt_nonneg _)
  rw [compositionalAsympConst_def, compositionalExplicitConst_def, compositionalExplicitConst_def]
  linarith

/-- **`α`-factored `O(T^{-1/3})` compositional Ada-STORM convergence bound:** under literal
Assumptions 4–6 (`CompositionalStormProblem`), for `0 < α < 1 / 3` and `1 ≤ T`, the expected
compositional gradient norm at an independent uniform stopping iterate `τ : Ω → Fin T` is bounded
by `compositionalAsympConst α * (3 * (1 + prob.ΔF + prob.C + prob.L + prob.σ)) ^ (3 / α) *
(T : ℝ) ^ (-1 / 3 : ℝ)`. -/
theorem compositionalStorm_rate
    (prob : CompositionalStormProblem H₁ H₂ Ξ Ζ μ ν) {T : ℕ} (hT : 1 ≤ T)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 3)
    {ζ_u0 ζ_v0 : Fin (adaStormB₀ T) → Ω → Ζ} {ξ₀ : Fin (adaStormB₀ T) → Ω → Ξ}
    {ζ_u ζ_v : ℕ → Ω → Ζ} {ξ : ℕ → Ω → Ξ}
    (hζu0_meas : ∀ i, Measurable (ζ_u0 i)) (hζv0_meas : ∀ i, Measurable (ζ_v0 i))
    (hξ0_meas : ∀ i, Measurable (ξ₀ i)) (hζu_meas : ∀ t, Measurable (ζ_u t))
    (hζv_meas : ∀ t, Measurable (ζ_v t)) (hξ_meas : ∀ t, Measurable (ξ t))
    (hζu0_map : ∀ i, P.map (ζ_u0 i) = ν) (hζv0_map : ∀ i, P.map (ζ_v0 i) = ν)
    (hξ0_map : ∀ i, P.map (ξ₀ i) = μ) (hζu_map : ∀ t, P.map (ζ_u t) = ν)
    (hζv_map : ∀ t, P.map (ζ_v t) = ν) (hξ_map : ∀ t, P.map (ξ t) = μ)
    (hIndep : iIndepFun (compositionalOracleStream ζ_u0 ζ_v0 ξ₀ ζ_u ζ_v ξ) P)
    {τ : Ω → Fin T} (hτ_meas : Measurable τ)
    (hτ_unif : ∀ k : Fin T, P {ω | τ ω = k} = ENNReal.ofReal (T : ℝ)⁻¹)
    (hτ_indep : IndepFun τ
      (fun ω i ↦ compositionalOracleStream ζ_u0 ζ_v0 ξ₀ ζ_u ζ_v ξ i ω) P) :
    ∫ ω, ‖compositionalGrad prob.dg prob.gradf prob.g
        (compositionalStormX prob.x₀ prob.gEst prob.dgEst prob.gradfEst
          T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v (τ ω) ω)‖ ∂P ≤
      compositionalAsympConst α *
        (3 * (1 + prob.ΔF + prob.C + prob.L + prob.σ)) ^ (3 / α) *
        (T : ℝ) ^ (-1 / 3 : ℝ) := by
  let C' := Real.sqrt (2 * prob.C ^ 2 + 2 * prob.σ ^ 2)
  have hC'_le : C' ≤ 2 * (prob.C + prob.σ) := by
    refine Real.sqrt_le_iff.2
      ⟨mul_nonneg zero_le_two (add_nonneg prob.hC_nonneg prob.hσ_nonneg), ?_⟩
    nlinarith [sq_nonneg prob.C, sq_nonneg prob.σ, mul_nonneg prob.hC_nonneg prob.hσ_nonneg]
  have hB_le : 1 + prob.ΔF + C' + prob.L + prob.σ ≤
      3 * (1 + prob.ΔF + prob.C + prob.L + prob.σ) := by
    dsimp only [C'] at hC'_le ⊢
    linarith [hC'_le, prob.ΔF_nonneg, prob.hC_nonneg, prob.hL_nonneg, prob.hσ_nonneg]
  have hpow : (1 + prob.ΔF + C' + prob.L + prob.σ) ^ (3 / α) ≤
      (3 * (1 + prob.ΔF + prob.C + prob.L + prob.σ)) ^ (3 / α) :=
    Real.rpow_le_rpow
      (by linarith [prob.ΔF_nonneg, Real.sqrt_nonneg (2 * prob.C ^ 2 + 2 * prob.σ ^ 2),
        prob.hL_nonneg, prob.hσ_nonneg])
      hB_le (div_nonneg (by norm_num) hα0.le)
  have hca := compositionalExplicitConst_le_asymp (C := C') hα0 hα1 prob.ΔF_nonneg
    (Real.sqrt_nonneg _) prob.hL_nonneg prob.hσ_nonneg
  have hca2 : compositionalExplicitConst α prob.ΔF C' prob.L prob.σ ≤
      compositionalAsympConst α *
        (3 * (1 + prob.ΔF + prob.C + prob.L + prob.σ)) ^ (3 / α) :=
    hca.trans (mul_le_mul_of_nonneg_left hpow (compositionalAsympConst_nonneg hα0 hα1))
  exact (compositionalStorm_rate_explicit prob hT hα0 hα1 hζu0_meas hζv0_meas hξ0_meas hζu_meas
    hζv_meas hξ_meas hζu0_map hζv0_map hξ0_map hζu_map hζv_map hξ_map hIndep hτ_meas hτ_unif
    hτ_indep).trans (mul_le_mul_of_nonneg_right hca2 (Real.rpow_nonneg (Nat.cast_nonneg T) _))

end ConvergenceRates

/-! ### 2. Genuine-carrier counterexamples for Section 4 / Appendix C errata -/

section ErrataCounterexamples

private lemma memLp_bool_of_bound {E : Type*} [NormedAddCommGroup E]
    (f : Bool → E) (R : ℝ) (hf : ∀ b, ‖f b‖ ≤ R) :
    MemLp f 2 witnessCoinMeasure :=
  MemLp.of_bound continuous_of_discreteTopology.stronglyMeasurable.aestronglyMeasurable R
    (Eventually.of_forall hf)

private lemma integral_witnessCoinMeasure_le {f : Bool → ℝ} {R : ℝ} (hf : ∀ b, f b ≤ R) :
    ∫ b, f b ∂witnessCoinMeasure ≤ R := by
  rw [integral_witnessCoinMeasure_vec, smul_eq_mul]
  linarith [hf true, hf false]

private noncomputable def signedIdCLM (b : Bool) : ℝ →L[ℝ] ℝ :=
  if b then ContinuousLinearMap.id ℝ ℝ else -ContinuousLinearMap.id ℝ ℝ

private lemma norm_signedIdCLM_le (b : Bool) : ‖signedIdCLM b‖ ≤ 1 := by
  cases b <;> simp [signedIdCLM]

private lemma adjoint_signedIdCLM_apply (b : Bool) (y : ℝ) :
    (signedIdCLM b).adjoint y = if b then y else -y := by
  cases b <;> simp [signedIdCLM, ContinuousLinearMap.adjoint_id]

private noncomputable def unbatchedCounterexampleProblem :
    CompositionalStormProblem ℝ ℝ Bool Bool witnessCoinMeasure witnessCoinMeasure where
  f y := 1 + Real.sin y
  gradf y := Real.cos y
  gradfEst y _ := Real.cos y
  g _ := 0
  dg _ := 0
  gEst _ _ := 0
  dgEst _ b := signedIdCLM b
  x₀ := 0; L := 1; C := 1; σ := 1; FStar := 0; ΔF := 1
  hL_nonneg := zero_le_one; hC_nonneg := zero_le_one; hσ_nonneg := zero_le_one
  hFDeriv_f y := ((hasDerivAt_const y 1).fun_add (Real.hasDerivAt_sin y)).hasFDerivAt.congr_fderiv
    (by ext; simp)
  hFDeriv_g x := (hasFDerivAt_const (0 : ℝ) x).congr_fderiv rfl
  hF_lip y₁ y₂ := by
    rw [show (1 + Real.sin y₁) - (1 + Real.sin y₂) = Real.sin y₁ - Real.sin y₂ by ring,
      Real.norm_eq_abs, one_mul]
    exact Real.abs_sin_sub_sin_le y₁ y₂
  hGradfEst_cont _ := Real.continuous_cos
  hGradfEst_meas _ := stronglyMeasurable_const
  hGradfEst_L2 _ := memLp_const _
  hGradfEst_unbiased y := by rw [integral_const, probReal_univ, one_smul]
  hGradfEst_smooth y₁ y₂ := by
    rw [integral_const, probReal_univ, one_smul, one_pow, one_mul]
    have h := Real.lipschitzWith_cos.dist_le_mul y₁ y₂
    simp only [NNReal.coe_one, one_mul, dist_eq_norm] at h
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  hGradfEst_var _ := by simp
  hGEst_cont _ := continuous_const
  hGEst_meas _ := stronglyMeasurable_const
  hGEst_L2 _ := memLp_const _
  hGEst_unbiased _ := by simp
  hGEst_lip _ _ := by simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, integral_zero]; positivity
  hGEst_var _ := by simp
  hDgEst_cont _ := continuous_const
  hDgEst_meas _ := continuous_of_discreteTopology.stronglyMeasurable
  hDgEst_L2 _ := memLp_bool_of_bound _ 1 norm_signedIdCLM_le
  hDgEst_unbiased _ := by rw [integral_witnessCoinMeasure_vec]; simp [signedIdCLM]
  hDgEst_smooth _ _ := by simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, integral_zero]; positivity
  hDgEst_var _ := integral_witnessCoinMeasure_le fun b ↦ by
    rw [sub_zero]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_signedIdCLM_le b) 2
  hF_lower _ := by simp [Real.sin_zero]
  hInit_gap := by simp [Real.sin_zero]

/-- Unbatched initial mini-batch counterexample: on a `CompositionalStormProblem ℝ ℝ Bool Bool`
with `C = L = σ = 1`, defining `v₀` with a single shared inner sample `ζ₁` forces
`(η₀ / β) ‖v₀ - G₀‖² = 10 > (1 + 4 C²) σ²` pathwise at `T = 1000`. -/
theorem compositional_unbatched_v0_counterexample
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    (α : ℝ)
    (ζ_u0 : Fin (adaStormB₀ 1000) → Ω → Bool)
    (ξ₀ : Fin (adaStormB₀ 1000) → Ω → Bool)
    (ζ₁ : Ω → Bool) :
    ∃ prob : CompositionalStormProblem ℝ ℝ Bool Bool witnessCoinMeasure witnessCoinMeasure,
      prob.C = 1 ∧ prob.L = 1 ∧ prob.σ = 1 ∧
      (let B₀ := adaStormB₀ 1000
      let u₀ : Ω → ℝ := fun ω ↦ (B₀ : ℝ)⁻¹ • ∑ i : Fin B₀, prob.gEst prob.x₀ (ζ_u0 i ω)
      let G₀ : Ω → ℝ := fun ω ↦ (prob.dg prob.x₀).adjoint (prob.gradf (u₀ ω))
      let v₀_unbatched : Ω → ℝ := fun ω ↦
        (B₀ : ℝ)⁻¹ • ∑ i : Fin B₀,
          (prob.dgEst prob.x₀ (ζ₁ ω)).adjoint (prob.gradfEst (u₀ ω) (ξ₀ i ω))
      let η₀ : Ω → ℝ := fun ω ↦
        Optimization.adaptiveClippedStep (adaStormM 1000) α (fun _ ↦ ‖v₀_unbatched ω‖ ^ 2) 0
      (∀ ω, (η₀ ω / adaStormBeta 1000) * ‖v₀_unbatched ω - G₀ ω‖ ^ 2 = 10) ∧
      (1 + 4 * prob.C ^ 2) * prob.σ ^ 2 <
        ∫ ω, (η₀ ω / adaStormBeta 1000) * ‖v₀_unbatched ω - G₀ ω‖ ^ 2 ∂P) := by
  let prob := unbatchedCounterexampleProblem
  refine ⟨prob, rfl, rfl, rfl, ?_⟩
  intro B₀ u₀ G₀ v₀_unbatched η₀
  have h1000_t : (1000 : ℝ) ^ (1 / 3 : ℝ) = 10 := by
    rw [show (1000 : ℝ) = (10 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast (10 : ℝ) 3,
      ← Real.rpow_mul (by norm_num)]; norm_num
  have hB₀ : B₀ = 10 := by
    change Nat.ceil (((1000 : ℕ) : ℝ) ^ (1 / 3 : ℝ)) = 10
    rw [Nat.cast_ofNat, h1000_t]
    exact_mod_cast Nat.ceil_natCast 10
  have hM : adaStormM 1000 = 10 := by rw [adaStormM_def, Nat.cast_ofNat, h1000_t]
  have hβ_inv : (adaStormBeta 1000)⁻¹ = 100 := by
    rw [adaStormBeta_inv_eq_M_sq (by omega), hM]; norm_num
  have hu₀ : ∀ ω, u₀ ω = 0 := fun ω ↦ by simp [u₀, prob, unbatchedCounterexampleProblem]
  have hG₀ : ∀ ω, G₀ ω = 0 := fun ω ↦ by simp [G₀, prob, unbatchedCounterexampleProblem]
  have hv₀ : ∀ ω, v₀_unbatched ω = if ζ₁ ω then 1 else -1 := fun ω ↦ by
    dsimp only [v₀_unbatched]
    simp only [hu₀ ω, prob, unbatchedCounterexampleProblem, Real.cos_zero,
      adjoint_signedIdCLM_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, smul_eq_mul, hB₀]
    cases ζ₁ ω <;> norm_num
  have hv_sq : ∀ ω, ‖v₀_unbatched ω‖ ^ 2 = 1 := fun ω ↦ by
    rw [hv₀ ω]; cases ζ₁ ω <;> norm_num
  have hη₀ : ∀ ω, η₀ ω = 1 / 10 := fun ω ↦ by
    dsimp only [η₀]
    rw [Optimization.adaptiveClippedStep_def, Finset.range_one, Finset.sum_singleton, hv_sq ω, hM]
    norm_num
  have hpath : ∀ ω, (η₀ ω / adaStormBeta 1000) * ‖v₀_unbatched ω - G₀ ω‖ ^ 2 = 10 := fun ω ↦ by
    rw [hη₀ ω, hG₀ ω, sub_zero, hv_sq ω, div_eq_mul_inv, hβ_inv]; norm_num
  refine ⟨hpath, ?_⟩
  simp_rw [hpath, integral_const, probReal_univ, one_smul]
  norm_num [prob, unbatchedCounterexampleProblem]

private noncomputable def sharedZetaCounterexampleProblem :
    CompositionalStormProblem ℝ ℝ Bool Bool witnessCoinMeasure witnessCoinMeasure where
  f y := (1 / 2 : ℝ) * (1 - Real.cos y)
  gradf y := (1 / 2 : ℝ) * Real.sin y
  gradfEst y b := (1 / 2 : ℝ) * Real.sin y + if b then (1 / 4 : ℝ) else -(1 / 4 : ℝ)
  g _ := 0; dg _ := 0
  gEst _ b := if b then 1 else -1
  dgEst _ b := signedIdCLM b
  x₀ := 0; L := 1 / 2; C := 1; σ := 1; FStar := 0; ΔF := 0
  hL_nonneg := by norm_num
  hC_nonneg := zero_le_one
  hσ_nonneg := zero_le_one
  hFDeriv_f y := by
    have hd : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * (1 - Real.cos t))
        ((1 / 2 : ℝ) * Real.sin y) y := by
      simpa using ((hasDerivAt_const y (1 : ℝ)).sub (Real.hasDerivAt_cos y)).const_mul (1 / 2 : ℝ)
    exact hd.hasFDerivAt.congr_fderiv (by ext; simp)
  hFDeriv_g x := (hasFDerivAt_const (0 : ℝ) x).congr_fderiv rfl
  hF_lip y₁ y₂ := by
    rw [show (1 / 2 : ℝ) * (1 - Real.cos y₁) - (1 / 2 : ℝ) * (1 - Real.cos y₂) =
        (1 / 2 : ℝ) * (Real.cos y₂ - Real.cos y₁) by ring,
      Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num), one_mul, Real.norm_eq_abs]
    have hcos := Real.lipschitzWith_cos.dist_le_mul y₂ y₁
    simp only [NNReal.coe_one, one_mul, dist_eq_norm, Real.norm_eq_abs] at hcos
    rw [abs_sub_comm y₂ y₁] at hcos
    linarith [abs_nonneg (Real.cos y₂ - Real.cos y₁)]
  hGradfEst_cont _ := (continuous_const.mul Real.continuous_sin).add continuous_const
  hGradfEst_meas _ := continuous_of_discreteTopology.stronglyMeasurable
  hGradfEst_L2 y := memLp_bool_of_bound _ 1 fun b ↦ by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Real.norm_of_nonneg (by norm_num), Real.norm_eq_abs]
    have hs := Real.abs_sin_le_one y
    cases b <;> simp <;> linarith
  hGradfEst_unbiased y := by
    rw [integral_witnessCoinMeasure_vec, smul_eq_mul]
    simp only [↓reduceIte, Bool.false_eq_true]; ring
  hGradfEst_smooth y₁ y₂ := by
    refine integral_witnessCoinMeasure_le fun b ↦ ?_
    rw [add_sub_add_right_eq_sub, ← mul_sub, norm_mul, Real.norm_of_nonneg (by norm_num)]
    have hsq := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_sub_sin_le y₁ y₂) 2
    simp only [Real.norm_eq_abs] at hsq ⊢; nlinarith
  hGradfEst_var y := integral_witnessCoinMeasure_le fun b ↦ by
    rw [add_sub_cancel_left]; cases b <;> norm_num
  hGEst_cont _ := continuous_const
  hGEst_meas _ := continuous_of_discreteTopology.stronglyMeasurable
  hGEst_L2 _ := memLp_bool_of_bound _ 1 (fun b ↦ by cases b <;> norm_num)
  hGEst_unbiased _ := by rw [integral_witnessCoinMeasure_vec]; norm_num
  hGEst_lip _ _ := by simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, integral_zero]; positivity
  hGEst_var _ := integral_witnessCoinMeasure_le fun b ↦ by cases b <;> norm_num
  hDgEst_cont _ := continuous_const
  hDgEst_meas _ := continuous_of_discreteTopology.stronglyMeasurable
  hDgEst_L2 _ := memLp_bool_of_bound _ 1 norm_signedIdCLM_le
  hDgEst_unbiased _ := by rw [integral_witnessCoinMeasure_vec]; simp [signedIdCLM]
  hDgEst_smooth _ _ := by simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, integral_zero]; positivity
  hDgEst_var _ := integral_witnessCoinMeasure_le fun b ↦ by
    rw [sub_zero]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_signedIdCLM_le b) 2
  hF_lower _ := by linarith [Real.cos_le_one (0 : ℝ)]
  hInit_gap := by simp [Real.cos_zero]

/-- Shared-`ζ` counterexample: on a `CompositionalStormProblem ℝ ℝ Bool Bool` with `C = 1`,
`L = 1 / 2`, and `σ = 1` at `T = 512` (`B₀ = 8`, `β = 1 / 64`, `α = 1 / 4`), there exists an
initial mini-batch outcome producing `(x₀, u₀, v₀, η₀) = (0, 0, 1 / 4, 1 / 8)` at which updating
`u₁` and `v₁` with a shared inner sample `ζ₁` strictly violates the conditional variance-reduction
bound `(1 - β) ‖v₀ - G₀‖² + 4 C² σ² β² + 4 C² L² η₀² ‖v₀‖² + 4 C² L² 𝔼_{ζ₁}[‖u₁ - u₀‖²] <
𝔼_{ξ₁, ζ₁}[‖v₁ - G₁‖²]`. -/
theorem compositional_shared_zeta_counterexample :
    ∃ (prob : CompositionalStormProblem ℝ ℝ Bool Bool witnessCoinMeasure witnessCoinMeasure)
      (ζ_u0 ζ_v0 ξ₀ : Fin (adaStormB₀ 512) → Bool),
      let β := adaStormBeta 512
      let B₀ := adaStormB₀ 512
      let x₀ := prob.x₀
      let u₀ := (B₀ : ℝ)⁻¹ • ∑ i : Fin B₀, prob.gEst x₀ (ζ_u0 i)
      let v₀ := (B₀ : ℝ)⁻¹ •
        ∑ i : Fin B₀, (prob.dgEst x₀ (ζ_v0 i)).adjoint (prob.gradfEst u₀ (ξ₀ i))
      let η₀ := Optimization.adaptiveClippedStep (adaStormM 512) (1 / 4 : ℝ) (fun _ ↦ ‖v₀‖ ^ 2) 0
      let x₁ := x₀ - η₀ • v₀
      let G₀ := (prob.dg x₀).adjoint (prob.gradf u₀)
      let u₁ : Bool → ℝ := fun ζ₁ ↦
        (1 - β) • u₀ + prob.gEst x₁ ζ₁ - (1 - β) • prob.gEst x₀ ζ₁
      let G₁ : Bool → ℝ := fun ζ₁ ↦ (prob.dg x₁).adjoint (prob.gradf (u₁ ζ₁))
      let v₁_shared : Bool × Bool → ℝ := fun p ↦
        (1 - β) • v₀ + (prob.dgEst x₁ p.2).adjoint (prob.gradfEst (u₁ p.2) p.1) -
          (1 - β) • (prob.dgEst x₀ p.2).adjoint (prob.gradfEst u₀ p.1)
      (1 - β) * ‖v₀ - G₀‖ ^ 2 + 4 * prob.C ^ 2 * prob.σ ^ 2 * β ^ 2 +
          4 * prob.C ^ 2 * prob.L ^ 2 * η₀ ^ 2 * ‖v₀‖ ^ 2 +
          4 * prob.C ^ 2 * prob.L ^ 2 * (∫ ζ₁, ‖u₁ ζ₁ - u₀‖ ^ 2 ∂witnessCoinMeasure) <
        ∫ p, ‖v₁_shared p - G₁ p.2‖ ^ 2 ∂(witnessCoinMeasure.prod witnessCoinMeasure) := by
  let prob := sharedZetaCounterexampleProblem
  have h512 : (512 : ℝ) ^ (1 / 3 : ℝ) = 8 := by
    rw [show (512 : ℝ) = (8 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast (8 : ℝ) 3,
      ← Real.rpow_mul (by norm_num)]; norm_num
  have hB₀_eq : adaStormB₀ 512 = 8 := by
    change Nat.ceil (((512 : ℕ) : ℝ) ^ (1 / 3 : ℝ)) = 8
    rw [Nat.cast_ofNat, h512]
    exact_mod_cast Nat.ceil_natCast 8
  have hM : adaStormM 512 = 8 := by rw [adaStormM_def, Nat.cast_ofNat, h512]
  have hβ_eq : adaStormBeta 512 = 1 / 64 := by
    have hinv := adaStormBeta_inv_eq_M_sq (T := 512) (by omega)
    rw [hM] at hinv; exact inv_injective (by rw [hinv]; norm_num)
  let ζ_u0 : Fin (adaStormB₀ 512) → Bool := fun i ↦ decide (i.1 < 4)
  let ζ_v0 : Fin (adaStormB₀ 512) → Bool := fun _ ↦ true
  let ξ₀ : Fin (adaStormB₀ 512) → Bool := fun _ ↦ true
  refine ⟨prob, ζ_u0, ζ_v0, ξ₀, ?_⟩
  intro β B₀ x₀ u₀ v₀ η₀ x₁ G₀ u₁ G₁ v₁_shared
  have hβ : β = 1 / 64 := hβ_eq
  have hB₀ : B₀ = 8 := hB₀_eq
  have hu₀ : u₀ = 0 := by
    have hsum : ∑ i : Fin B₀, prob.gEst x₀ (ζ_u0 i) = 0 := by
      have hcast : ∀ n (_ : n = 8),
          ∑ i : Fin n, (if decide (i.1 < 4) then (1 : ℝ) else -1) = 0 := by
        rintro _ rfl; rw [Fin.sum_univ_eight]; norm_num
      exact hcast B₀ hB₀
    dsimp only [u₀]; rw [hsum, smul_zero]
  have hv₀ : v₀ = 1 / 4 := by
    dsimp only [v₀]; rw [hu₀]
    simp only [prob, sharedZetaCounterexampleProblem, ζ_v0, ξ₀, Real.sin_zero, mul_zero,
      zero_add, ↓reduceIte, adjoint_signedIdCLM_apply, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, smul_eq_mul, hB₀]
    norm_num
  have hη₀ : η₀ = 1 / 8 := by
    dsimp only [η₀]
    rw [Optimization.adaptiveClippedStep_def, Finset.range_one, Finset.sum_singleton, hv₀, hM]
    norm_num
  have hG₀ : G₀ = 0 := by dsimp only [G₀]; simp [prob, sharedZetaCounterexampleProblem]
  have hG₁ : ∀ ζ₁, G₁ ζ₁ = 0 := fun _ ↦ by
    dsimp only [G₁]; simp [prob, sharedZetaCounterexampleProblem]
  have hu₁ : ∀ ζ₁ : Bool, u₁ ζ₁ = if ζ₁ then (1 / 64 : ℝ) else -(1 / 64 : ℝ) := fun ζ₁ ↦ by
    dsimp only [u₁]; rw [hu₀, hβ]
    cases ζ₁ <;> simp [prob, sharedZetaCounterexampleProblem]; norm_num
  have hu_int : ∫ ζ₁, ‖u₁ ζ₁ - u₀‖ ^ 2 ∂witnessCoinMeasure = 1 / 4096 := by
    simp_rw [hu₁, hu₀, sub_zero]
    rw [integral_witnessCoinMeasure_vec, smul_eq_mul]; norm_num
  have hrhs_eq : (1 - β) * ‖v₀ - G₀‖ ^ 2 + 4 * prob.C ^ 2 * prob.σ ^ 2 * β ^ 2 +
      4 * prob.C ^ 2 * prob.L ^ 2 * η₀ ^ 2 * ‖v₀‖ ^ 2 +
      4 * prob.C ^ 2 * prob.L ^ 2 * (∫ ζ₁, ‖u₁ ζ₁ - u₀‖ ^ 2 ∂witnessCoinMeasure) =
      261 / 4096 := by
    rw [hu_int, hβ, hv₀, hη₀, hG₀]
    norm_num [prob, sharedZetaCounterexampleProblem]
  have hprod_int : ∀ h : Bool × Bool → ℝ,
      ∫ p, h p ∂(witnessCoinMeasure.prod witnessCoinMeasure) =
        (1 / 4 : ℝ) * (h (true, true) + h (true, false) + h (false, true) + h (false, false)) := by
    intro h
    rw [integral_prod _ Integrable.of_finite]
    simp_rw [integral_witnessCoinMeasure_vec, smul_eq_mul]
    ring
  rw [hrhs_eq, hprod_int]
  dsimp only [v₁_shared]
  simp only [hG₁, hu₁, hu₀, hv₀, hβ, prob, sharedZetaCounterexampleProblem, sub_zero,
    adjoint_signedIdCLM_apply, Real.sin_zero, mul_zero, zero_add, ↓reduceIte,
    Bool.false_eq_true, Real.sin_neg, smul_eq_mul, Real.norm_eq_abs, sq_abs]
  have hring : ∀ s : ℝ,
      (1 / 4 : ℝ) * (((1 - 1 / 64) * (1 / 4) + (1 / 2 * s + 1 / 4) - (1 - 1 / 64) * (1 / 4)) ^ 2 +
        ((1 - 1 / 64) * (1 / 4) + -(1 / 2 * -s + 1 / 4) - (1 - 1 / 64) * -(1 / 4)) ^ 2 +
        ((1 - 1 / 64) * (1 / 4) + (1 / 2 * s + -(1 / 4)) - (1 - 1 / 64) * -(1 / 4)) ^ 2 +
        ((1 - 1 / 64) * (1 / 4) + -(1 / 2 * -s + -(1 / 4)) - (1 - 1 / 64) * - -(1 / 4)) ^ 2) =
      (63 / 256 + 1 / 2 * s) ^ 2 + 1 / 65536 := fun _ ↦ by ring
  rw [hring (Real.sin (1 / 64))]
  have hsin : (63 : ℝ) / 4096 < Real.sin (1 / 64 : ℝ) := by
    have hcube := Real.sin_gt_sub_cube (x := (1 / 64 : ℝ)) (by norm_num)
    linarith [show (63 : ℝ) / 4096 < 1 / 64 - (1 / 64 : ℝ) ^ 3 / 6 by norm_num]
  have hbase : (2079 : ℝ) / 8192 < 63 / 256 + 1 / 2 * Real.sin (1 / 64 : ℝ) := by linarith
  have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2079 / 8192) hbase.le 2
  linarith [show (261 : ℝ) / 4096 < (2079 / 8192) ^ 2 + 1 / 65536 by norm_num]

end ErrataCounterexamples

/-! ### 3. Nontrivial 2D Euclidean Non-Convex Compositional Witness -/

section NonVacuityWitness

/-- Smooth bounded non-convex 2D outer objective `f(y₀, y₁) = cos y₀ + cos y₁`. -/
noncomputable def compWitnessOuterF (y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.cos (y 0) + Real.cos (y 1)

/-- Exact gradient `∇f(y₀, y₁) = (-sin y₀, -sin y₁)` of `compWitnessOuterF`. -/
noncomputable def compWitnessOuterGrad (y : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-Real.sin (y 0), -Real.sin (y 1)]

/-- Unbiased coin-flip outer gradient oracle `∇f(y) ± (1, 0)`. -/
noncomputable def compWitnessOuterOracle (y : EuclideanSpace ℝ (Fin 2)) (b : Bool) :
    EuclideanSpace ℝ (Fin 2) :=
  compWitnessOuterGrad y +
    if b then WithLp.toLp 2 ![(1 : ℝ), 0] else WithLp.toLp 2 ![(-1 : ℝ), 0]

/-- Unbiased coin-flip inner value oracle `x ± (1, 0)` for `g = id`. -/
noncomputable def compWitnessInnerValOracle (x : EuclideanSpace ℝ (Fin 2)) (b : Bool) :
    EuclideanSpace ℝ (Fin 2) :=
  x + if b then WithLp.toLp 2 ![(1 : ℝ), 0] else WithLp.toLp 2 ![(-1 : ℝ), 0]

/-- Unbiased coin-flip inner Jacobian oracle `2 • id` / `0` for `Dg = id`. -/
noncomputable def compWitnessInnerJacOracle (_ : EuclideanSpace ℝ (Fin 2)) (b : Bool) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  if b then (2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) else 0

private lemma compWitnessOuterF_hasFDerivAt (y : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt compWitnessOuterF (innerSL ℝ (compWitnessOuterGrad y)) y := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have h0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (z 0))
      ((-Real.sin (y 0)) • p0) y :=
    (Real.hasDerivAt_cos (p0 y)).comp_hasFDerivAt y p0.hasFDerivAt
  have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (z 1))
      ((-Real.sin (y 1)) • p1) y :=
    (Real.hasDerivAt_cos (p1 y)).comp_hasFDerivAt y p1.hasFDerivAt
  refine (h0.add h1).congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial, Fin.sum_univ_two, compWitnessOuterGrad,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [show p0 v = v 0 from rfl, show p1 v = v 1 from rfl]; ring

private lemma compWitnessOuterGrad_lipschitz (y₁ y₂ : EuclideanSpace ℝ (Fin 2)) :
    ‖compWitnessOuterGrad y₁ - compWitnessOuterGrad y₂‖ ^ 2 ≤ ‖y₁ - y₂‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, compWitnessOuterGrad, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have h0 : (-Real.sin (y₁ 0) - -Real.sin (y₂ 0)) ^ 2 ≤ (y₁ 0 - y₂ 0) ^ 2 := by
    rw [show -Real.sin (y₁ 0) - -Real.sin (y₂ 0) = -(Real.sin (y₁ 0) - Real.sin (y₂ 0)) by ring,
      neg_sq, ← sq_abs (Real.sin (y₁ 0) - Real.sin (y₂ 0)), ← sq_abs (y₁ 0 - y₂ 0)]
    exact pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_sub_sin_le (y₁ 0) (y₂ 0)) 2
  have h1 : (-Real.sin (y₁ 1) - -Real.sin (y₂ 1)) ^ 2 ≤ (y₁ 1 - y₂ 1) ^ 2 := by
    rw [show -Real.sin (y₁ 1) - -Real.sin (y₂ 1) = -(Real.sin (y₁ 1) - Real.sin (y₂ 1)) by ring,
      neg_sq, ← sq_abs (Real.sin (y₁ 1) - Real.sin (y₂ 1)), ← sq_abs (y₁ 1 - y₂ 1)]
    exact pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_sub_sin_le (y₁ 1) (y₂ 1)) 2
  linarith

private lemma compWitnessOuterGrad_norm_le (y : EuclideanSpace ℝ (Fin 2)) :
    ‖compWitnessOuterGrad y‖ ≤ 2 := by
  rw [← sq_le_sq₀ (norm_nonneg _) zero_le_two, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [compWitnessOuterGrad, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, neg_sq]
  linarith [Real.sin_sq_le_one (y 0), Real.sin_sq_le_one (y 1)]

/-- Concrete non-convex 2D Euclidean `CompositionalStormProblem` with `L = 1`, `C = 3`, `σ = 1`,
`FStar = -2`, `ΔF = 3`, and `x₀ = (π / 2, 0)`. -/
noncomputable def witness2DCompositionalProblem :
    CompositionalStormProblem (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
      Bool Bool witnessCoinMeasure witnessCoinMeasure where
  f := compWitnessOuterF
  gradf := compWitnessOuterGrad
  gradfEst := compWitnessOuterOracle
  g x := x
  dg _ := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
  gEst := compWitnessInnerValOracle
  dgEst := compWitnessInnerJacOracle
  x₀ := WithLp.toLp 2 ![Real.pi / 2, 0]
  L := 1; C := 3; σ := 1; FStar := -2; ΔF := 3
  hL_nonneg := zero_le_one
  hC_nonneg := by norm_num
  hσ_nonneg := zero_le_one
  hFDeriv_f := compWitnessOuterF_hasFDerivAt
  hFDeriv_g _ := ContinuousLinearMap.hasFDerivAt (ContinuousLinearMap.id ℝ _)
  hF_lip y₁ y₂ := by
    dsimp only [compWitnessOuterF]
    have htri : ‖Real.cos (y₁ 0) + Real.cos (y₁ 1) - (Real.cos (y₂ 0) + Real.cos (y₂ 1))‖ ≤
        |Real.cos (y₁ 0) - Real.cos (y₂ 0)| + |Real.cos (y₁ 1) - Real.cos (y₂ 1)| := by
      rw [show Real.cos (y₁ 0) + Real.cos (y₁ 1) - (Real.cos (y₂ 0) + Real.cos (y₂ 1)) =
        (Real.cos (y₁ 0) - Real.cos (y₂ 0)) + (Real.cos (y₁ 1) - Real.cos (y₂ 1)) by ring]
      exact abs_add_le _ _
    have hc0 : |Real.cos (y₁ 0) - Real.cos (y₂ 0)| ≤ |y₁ 0 - y₂ 0| := by
      simpa [dist_eq_norm, Real.norm_eq_abs] using Real.lipschitzWith_cos.dist_le_mul (y₁ 0) (y₂ 0)
    have hc1 : |Real.cos (y₁ 1) - Real.cos (y₂ 1)| ≤ |y₁ 1 - y₂ 1| := by
      simpa [dist_eq_norm, Real.norm_eq_abs] using Real.lipschitzWith_cos.dist_le_mul (y₁ 1) (y₂ 1)
    have hsq : (|y₁ 0 - y₂ 0| + |y₁ 1 - y₂ 1|) ^ 2 ≤ (3 * ‖y₁ - y₂‖) ^ 2 := by
      have hn : ‖y₁ - y₂‖ ^ 2 = (y₁ 0 - y₂ 0) ^ 2 + (y₁ 1 - y₂ 1) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      nlinarith [sq_abs (y₁ 0 - y₂ 0), sq_abs (y₁ 1 - y₂ 1),
        sq_nonneg (|y₁ 0 - y₂ 0| - |y₁ 1 - y₂ 1|)]
    have hlin : |y₁ 0 - y₂ 0| + |y₁ 1 - y₂ 1| ≤ 3 * ‖y₁ - y₂‖ :=
      (le_of_sq_le_sq hsq (mul_nonneg (by norm_num) (norm_nonneg _)))
    exact htri.trans ((add_le_add hc0 hc1).trans hlin)
  hGradfEst_cont _ :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun y₁ y₂ ↦ by
      simpa [dist_eq_norm] using Real.le_sqrt_of_sq_le (compWitnessOuterGrad_lipschitz y₁ y₂)
        |>.trans_eq (Real.sqrt_sq (norm_nonneg _))).continuous.add continuous_const
  hGradfEst_meas _ := continuous_of_discreteTopology.stronglyMeasurable
  hGradfEst_L2 y := memLp_bool_of_bound _ 3 fun b ↦ by
    have h1 : ‖if b then (WithLp.toLp 2 ![(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))
        else WithLp.toLp 2 ![(-1 : ℝ), 0]‖ = 1 := by
      cases b <;> simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    exact (norm_add_le _ _).trans (by linarith [compWitnessOuterGrad_norm_le y, h1])
  hGradfEst_unbiased y := by
    rw [integral_witnessCoinMeasure_vec]
    ext i; fin_cases i <;> simp [compWitnessOuterOracle, smul_eq_mul] <;> ring
  hGradfEst_smooth y₁ y₂ := by
    refine integral_witnessCoinMeasure_le fun b ↦ ?_
    dsimp only [compWitnessOuterOracle]; rw [add_sub_add_right_eq_sub, one_pow, one_mul]
    exact compWitnessOuterGrad_lipschitz y₁ y₂
  hGradfEst_var _ := integral_witnessCoinMeasure_le fun b ↦ by
    dsimp only [compWitnessOuterOracle]; rw [add_sub_cancel_left]
    cases b <;> simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  hGEst_cont _ := continuous_id.add continuous_const
  hGEst_meas _ := continuous_of_discreteTopology.stronglyMeasurable
  hGEst_L2 x := memLp_bool_of_bound _ (‖x‖ + 1) fun b ↦ by
    have h1 : ‖if b then (WithLp.toLp 2 ![(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))
        else WithLp.toLp 2 ![(-1 : ℝ), 0]‖ = 1 := by
      cases b <;> simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    exact (norm_add_le _ _).trans (by linarith [h1])
  hGEst_unbiased x := by
    rw [integral_witnessCoinMeasure_vec]
    ext i; fin_cases i <;> simp [compWitnessInnerValOracle, smul_eq_mul] <;> ring
  hGEst_lip x₁ x₂ := integral_witnessCoinMeasure_le fun b ↦ by
    dsimp only [compWitnessInnerValOracle]; rw [add_sub_add_right_eq_sub]
    nlinarith [sq_nonneg ‖x₁ - x₂‖]
  hGEst_var x := integral_witnessCoinMeasure_le fun b ↦ by
    dsimp only [compWitnessInnerValOracle]; rw [add_sub_cancel_left]
    cases b <;> simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  hDgEst_cont _ := continuous_const
  hDgEst_meas _ := continuous_of_discreteTopology.stronglyMeasurable
  hDgEst_L2 x := memLp_bool_of_bound _ 2 fun b ↦ by
    cases b
    · simp [compWitnessInnerJacOracle]
    · simp only [compWitnessInnerJacOracle, ↓reduceIte, norm_smul, Real.norm_ofNat]
      linarith [ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 2))]
  hDgEst_unbiased _ := by
    rw [integral_witnessCoinMeasure_vec]
    ext v i; simp [compWitnessInnerJacOracle]
  hDgEst_smooth _ _ := by
    simp only [compWitnessInnerJacOracle, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, integral_zero]
    positivity
  hDgEst_var x := integral_witnessCoinMeasure_le fun b ↦ by
    have hbd : ‖compWitnessInnerJacOracle x b -
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))‖ ≤ 1 := by
      cases b
      · simp [compWitnessInnerJacOracle]
      · rw [show compWitnessInnerJacOracle x true - ContinuousLinearMap.id ℝ _ =
          ContinuousLinearMap.id ℝ _ by
            ext v i
            simp only [compWitnessInnerJacOracle, ↓reduceIte, sub_apply, smul_apply,
              ContinuousLinearMap.id_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
            ring]
        exact ContinuousLinearMap.norm_id_le
    exact pow_le_pow_left₀ (norm_nonneg _) hbd 2
  hF_lower x := by
    dsimp only [compWitnessOuterF]
    linarith [Real.neg_one_le_cos (x 0), Real.neg_one_le_cos (x 1)]
  hInit_gap := by
    simp only [compWitnessOuterF, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Real.cos_pi_div_two, Real.cos_zero]
    norm_num

/-- **Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`:** for every horizon `T ≥ 1`, there exists
a product probability space `(Ω, P)`, six mutually independent fair-coin oracle streams
`(ζ_u0, ζ_v0, ξ₀, ζ_u, ζ_v, ξ)`, and an independent uniform stopping index `τ : Ω → Fin T`
satisfying every hypothesis and conclusion of `compositionalStorm_rate_explicit` for the non-convex
2D compositional problem `witness2DCompositionalProblem` (with `∇F(x₀) ≠ 0`). -/
theorem exists_euclidean_fin2_nonconvex_compositionalStorm_witness (T : ℕ) (hT : 1 ≤ T) :
    let prob := witness2DCompositionalProblem
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ζ_u0 ζ_v0 : Fin (adaStormB₀ T) → Ω → Bool) (ξ₀ : Fin (adaStormB₀ T) → Ω → Bool)
      (ζ_u ζ_v : ℕ → Ω → Bool) (ξ : ℕ → Ω → Bool) (τ : Ω → Fin T),
      ¬ ConvexOn ℝ Set.univ (prob.f ∘ prob.g) ∧
        compositionalGrad prob.dg prob.gradf prob.g prob.x₀ ≠ 0 ∧
        (∀ i, Measurable (ζ_u0 i)) ∧ (∀ i, Measurable (ζ_v0 i)) ∧
        (∀ i, Measurable (ξ₀ i)) ∧ (∀ t, Measurable (ζ_u t)) ∧
        (∀ t, Measurable (ζ_v t)) ∧ (∀ t, Measurable (ξ t)) ∧
        (∀ i, P.map (ζ_u0 i) = witnessCoinMeasure) ∧
        (∀ i, P.map (ζ_v0 i) = witnessCoinMeasure) ∧
        (∀ i, P.map (ξ₀ i) = witnessCoinMeasure) ∧
        (∀ t, P.map (ζ_u t) = witnessCoinMeasure) ∧
        (∀ t, P.map (ζ_v t) = witnessCoinMeasure) ∧
        (∀ t, P.map (ξ t) = witnessCoinMeasure) ∧
        iIndepFun (compositionalOracleStream ζ_u0 ζ_v0 ξ₀ ζ_u ζ_v ξ) P ∧
        Measurable τ ∧
        (∀ k : Fin T, P {ω | τ ω = k} = ENNReal.ofReal (T : ℝ)⁻¹) ∧
        IndepFun τ (fun ω i ↦ compositionalOracleStream ζ_u0 ζ_v0 ξ₀ ζ_u ζ_v ξ i ω) P ∧
        ∫ ω, ‖compositionalGrad prob.dg prob.gradf prob.g
            (compositionalStormX prob.x₀ prob.gEst prob.dgEst prob.gradfEst
              T (1 / 4 : ℝ) ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v (τ ω) ω)‖ ∂P ≤
          compositionalExplicitConst (1 / 4 : ℝ) prob.ΔF
              (Real.sqrt (2 * prob.C ^ 2 + 2 * prob.σ ^ 2)) prob.L prob.σ *
            (T : ℝ) ^ (-1 / 3 : ℝ) := by
  intro prob
  let Idx := CompositionalOracleIdx (adaStormB₀ T)
  let Pπ : Measure (Idx → Bool) := Measure.infinitePi fun _ ↦ witnessCoinMeasure
  let Ω := (Idx → Bool) × Fin T
  let P : Measure Ω := Pπ.prod (ProbabilityTheory.uniformFinMeasure T hT)
  let coord : Idx → Ω → Bool := fun idx ω ↦ ω.1 idx
  let ζ_u0 : Fin (adaStormB₀ T) → Ω → Bool := fun i ↦ coord (.zu0 i)
  let ζ_v0 : Fin (adaStormB₀ T) → Ω → Bool := fun i ↦ coord (.zv0 i)
  let ξ₀ : Fin (adaStormB₀ T) → Ω → Bool := fun i ↦ coord (.xi0 i)
  let ζ_u : ℕ → Ω → Bool := fun t ↦ coord (.zu t)
  let ζ_v : ℕ → Ω → Bool := fun t ↦ coord (.zv t)
  let ξ : ℕ → Ω → Bool := fun t ↦ coord (.xi t)
  let τ : Ω → Fin T := Prod.snd
  have hnc : ¬ ConvexOn ℝ Set.univ (prob.f ∘ prob.g) := fun hc ↦ by
    have hineq := hc.2 (Set.mem_univ (WithLp.toLp 2 ![Real.pi, 0]))
      (Set.mem_univ (WithLp.toLp 2 ![3 * Real.pi, 0])) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hmid : (1 / 2 : ℝ) • WithLp.toLp 2 ![Real.pi, (0 : ℝ)] +
        (1 / 2 : ℝ) • WithLp.toLp 2 ![3 * Real.pi, (0 : ℝ)] =
        WithLp.toLp 2 ![2 * Real.pi, 0] := by ext i; fin_cases i <;> simp; ring
    rw [hmid] at hineq
    simp only [Function.comp_apply, prob, witness2DCompositionalProblem, compWitnessOuterF,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.cos_pi,
      Real.cos_two_pi, Real.cos_zero] at hineq
    have hcos3 : Real.cos (3 * Real.pi) = -1 := by
      rw [show 3 * Real.pi = Real.pi + 2 * Real.pi by ring, Real.cos_add_two_pi, Real.cos_pi]
    rw [hcos3] at hineq; norm_num at hineq
  have hgrad0 : compositionalGrad prob.dg prob.gradf prob.g prob.x₀ ≠ 0 := fun h0 ↦ by
    have h := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h0
    simp [compositionalGrad_def, prob, witness2DCompositionalProblem,
      ContinuousLinearMap.adjoint_id, compWitnessOuterGrad, Real.sin_pi_div_two] at h
  have hcoord_meas : ∀ idx : Idx, Measurable (coord idx) := fun idx ↦
    (measurable_pi_apply idx).comp measurable_fst
  have hfst : P.map Prod.fst = Pπ := by rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hcoord_map : ∀ idx : Idx, P.map (coord idx) = witnessCoinMeasure := fun idx ↦ by
    rw [show coord idx = (fun x : Idx → Bool ↦ x idx) ∘ Prod.fst from rfl,
      ← Measure.map_map (measurable_pi_apply idx) measurable_fst, hfst]
    dsimp only [Pπ]; rw [Measure.infinitePi_map_eval]
  have hcoord_indep : iIndepFun coord P := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S sets hsets
    have hi := (TauCeti.Probability.iIndepFun_eval_infinitePi
      (fun _ : Idx ↦ witnessCoinMeasure)).measure_inter_preimage_eq_mul S hsets
    have hinter : (⋂ i ∈ S, coord i ⁻¹' sets i) =
        Prod.fst ⁻¹' (⋂ i ∈ S, (fun x : Idx → Bool ↦ x i) ⁻¹' sets i) := by ext ω; simp [coord]
    have hmS : MeasurableSet (⋂ i ∈ S, (fun x : Idx → Bool ↦ x i) ⁻¹' sets i) :=
      MeasurableSet.biInter S.countable_toSet fun i hi ↦ (measurable_pi_apply i) (hsets i hi)
    rw [hinter, ← Measure.map_apply measurable_fst hmS, hfst, hi]
    exact Finset.prod_congr rfl fun i hi ↦ by
      rw [show coord i ⁻¹' sets i = Prod.fst ⁻¹' ((fun x : Idx → Bool ↦ x i) ⁻¹' sets i) from rfl,
        ← Measure.map_apply measurable_fst ((measurable_pi_apply i) (hsets i hi)), hfst]
  let tag : Idx → Bool → Bool ⊕ Bool
    | .zu0 _ | .zv0 _ | .zu _ | .zv _ => Sum.inl
    | .xi0 _ | .xi _ => Sum.inr
  have hstream_eq : compositionalOracleStream ζ_u0 ζ_v0 ξ₀ ζ_u ζ_v ξ =
      fun idx ↦ tag idx ∘ coord idx := by ext idx ω; cases idx <;> rfl
  have hIndep : iIndepFun (compositionalOracleStream ζ_u0 ζ_v0 ξ₀ ζ_u ζ_v ξ) P := by
    rw [hstream_eq]
    exact hcoord_indep.comp tag fun idx ↦ measurable_of_countable _
  have hτ_unif : ∀ k : Fin T, P {ω | τ ω = k} = ENNReal.ofReal (T : ℝ)⁻¹ := fun k ↦ by
    rw [show {ω : Ω | τ ω = k} = Set.univ ×ˢ ({k} : Set (Fin T)) from by rw [Set.univ_prod]; rfl,
      Measure.prod_prod, measure_univ, one_mul, ProbabilityTheory.uniformFinMeasure_apply_singleton,
      ENNReal.ofReal_inv_of_pos (Nat.cast_pos.2 hT), ENNReal.ofReal_natCast]
  have hτ_indep : IndepFun τ
      (fun ω i ↦ compositionalOracleStream ζ_u0 ζ_v0 ξ₀ ζ_u ζ_v ξ i ω) P := by
    let pack : (Idx → Bool) → (Idx → Bool ⊕ Bool) := fun f idx ↦ tag idx (f idx)
    have hpack : Measurable pack := Measurable.of_eval fun idx ↦
      (measurable_of_countable (tag idx)).comp (measurable_pi_apply idx)
    have heq : (fun (ω : Ω) (i : Idx) ↦ compositionalOracleStream ζ_u0 ζ_v0 ξ₀ ζ_u ζ_v ξ i ω) =
        pack ∘ Prod.fst := by ext ω idx; cases idx <;> rfl
    rw [heq]
    exact (ProbabilityTheory.indepFun_prod hpack measurable_id).symm
  exact ⟨Ω, inferInstance, P, inferInstance, ζ_u0, ζ_v0, ξ₀, ζ_u, ζ_v, ξ, τ, hnc, hgrad0,
    (fun i ↦ hcoord_meas (.zu0 i)), (fun i ↦ hcoord_meas (.zv0 i)),
    (fun i ↦ hcoord_meas (.xi0 i)), (fun t ↦ hcoord_meas (.zu t)),
    (fun t ↦ hcoord_meas (.zv t)), (fun t ↦ hcoord_meas (.xi t)),
    (fun i ↦ hcoord_map (.zu0 i)), (fun i ↦ hcoord_map (.zv0 i)),
    (fun i ↦ hcoord_map (.xi0 i)), (fun t ↦ hcoord_map (.zu t)),
    (fun t ↦ hcoord_map (.zv t)), (fun t ↦ hcoord_map (.xi t)),
    hIndep, measurable_snd, hτ_unif, hτ_indep,
    compositionalStorm_rate_explicit prob hT (by norm_num) (by norm_num)
      (fun i ↦ hcoord_meas (.zu0 i)) (fun i ↦ hcoord_meas (.zv0 i))
      (fun i ↦ hcoord_meas (.xi0 i)) (fun t ↦ hcoord_meas (.zu t))
      (fun t ↦ hcoord_meas (.zv t)) (fun t ↦ hcoord_meas (.xi t))
      (fun i ↦ hcoord_map (.zu0 i)) (fun i ↦ hcoord_map (.zv0 i))
      (fun i ↦ hcoord_map (.xi0 i)) (fun t ↦ hcoord_map (.zu t))
      (fun t ↦ hcoord_map (.zv t)) (fun t ↦ hcoord_map (.xi t))
      hIndep measurable_snd hτ_unif hτ_indep⟩

end NonVacuityWitness

end Papers.arxiv_2406_01959

end
