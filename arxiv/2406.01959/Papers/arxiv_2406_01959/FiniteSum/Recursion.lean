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

public import PaperLib.Optimization.FirstOrder.Katyusha
public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.FirstOrder.AdaptivePowerSum
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2406_01959.FiniteSum.Algorithm

import PaperLib.Probability.StochasticApproximation.Storm
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Process.Filtration

/-!
# SAG-STORM Lemma `SAG` and Variance-Reduction Error Bounds

Lean 4 formalization under standard Lean axioms of Lemma `SAG` and the weighted and unweighted STORM
variance-reduction error bounds from Section 5 and Appendix D of Wei Jiang, Sifan Yang, Yibo Wang,
and Lijun Zhang, *Adaptive Variance Reduction for Stochastic Optimization under Weaker Assumptions*
(`arXiv:2406.01959v1`).

## Main declarations

* `sagStormTableDistSq`: average squared distance between component gradients and the memory table.
* `sagStorm_sag_lemma`: Appendix D Lemma `SAG`.
* `sagStorm_weighted_error_le`, `sagStorm_weighted_error_le_cubic`,
  `sagStorm_unweighted_error_le`: weighted and unweighted STORM gradient-error bounds.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2406_01959

/-! ### 3. Lemma `SAG` and weighted/unweighted STORM error bounds -/

section LemmaSAGAndErrorBounds

private lemma sagIntegral_mul_condExp_eq {Ω : Type*} {m mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] (hm : m ≤ mΩ) {w Y : Ω → ℝ} (hw_sm : StronglyMeasurable[m] w)
    (hw_bdd : ∃ C, ∀ ω, ‖w ω‖ ≤ C) (hY : Integrable Y P) :
    ∫ ω, w ω * P[Y | m] ω ∂P = ∫ ω, w ω * Y ω ∂P := by
  obtain ⟨C, hC⟩ := hw_bdd
  calc ∫ ω, w ω * P[Y | m] ω ∂P = ∫ ω, P[w * Y | m] ω ∂P :=
        integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hw_sm ((memLp_top_of_bound
          (hw_sm.mono hm).aestronglyMeasurable C (Eventually.of_forall hC)).integrable_mul
          (memLp_one_iff_integrable.mpr hY)) hY (m := m)).symm
    _ = ∫ ω, (w * Y) ω ∂P := integral_condExp hm

/-- Average squared distance `D_t = n⁻¹ ∑_{i=0}^{n-1} ‖gradf i (x_t) - g_t^i‖ ^ 2`. -/
noncomputable def sagStormTableDistSq {n : ℕ} {H : Type*} [NormedAddCommGroup H]
    (gradf : Fin n → H → H) (x : H) (g : Fin n → H) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, ‖gradf i x - g i‖ ^ 2
/-- Definitional formula for `sagStormTableDistSq`. -/
theorem sagStormTableDistSq_def {n : ℕ} {H : Type*} [NormedAddCommGroup H]
    (gradf : Fin n → H → H) (x : H) (g : Fin n → H) :
    sagStormTableDistSq gradf x g = (n : ℝ)⁻¹ * ∑ i : Fin n, ‖gradf i x - g i‖ ^ 2 := rfl

private lemma sagStormTableDistSq_nonneg {n : ℕ} {H : Type*} [NormedAddCommGroup H]
    (gradf : Fin n → H → H) (x : H) (g : Fin n → H) : 0 ≤ sagStormTableDistSq gradf x g :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private lemma norm_add_sq_le_peterPaul {H : Type*} [NormedAddCommGroup H] (u v : H)
    {r : ℝ} (hr : 0 < r) : ‖u + v‖ ^ 2 ≤ (1 + r) * ‖u‖ ^ 2 + (1 + r⁻¹) * ‖v‖ ^ 2 := by
  have hsq : ‖u + v‖ ^ 2 ≤ (‖u‖ + ‖v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2
  have hsr : Real.sqrt r * (Real.sqrt r)⁻¹ = 1 := mul_inv_cancel₀ (Real.sqrt_pos.mpr hr).ne'
  have hquad : 0 ≤ r * ‖u‖ ^ 2 - 2 * ‖u‖ * ‖v‖ + r⁻¹ * ‖v‖ ^ 2 := by
    have h := sq_nonneg (Real.sqrt r * ‖u‖ - (Real.sqrt r)⁻¹ * ‖v‖)
    rw [sub_sq, mul_pow, mul_pow, inv_pow, Real.sq_sqrt hr.le,
      show 2 * (Real.sqrt r * ‖u‖) * ((Real.sqrt r)⁻¹ * ‖v‖) =
        2 * (Real.sqrt r * (Real.sqrt r)⁻¹) * ‖u‖ * ‖v‖ by ring, hsr, mul_one] at h; linarith
  nlinarith

private lemma sagStorm_scalar_telescope {T : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    {E A : ℕ → ℝ} (hE0 : E 0 ≤ A 0) (hEnn : ∀ t, 0 ≤ E t)
    (hstep : ∀ t, E (t + 1) ≤ (1 - ρ) * E t + A (t + 1)) :
    ∑ t ∈ Finset.range T, E t ≤ ρ⁻¹ * ∑ t ∈ Finset.range T, A t := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp
  · obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hT.ne'
    have htel : ρ * ∑ t ∈ Finset.range (N + 1), E t ≤ ∑ t ∈ Finset.range (N + 1), A t := by
      have hinner : ∑ t ∈ Finset.range N, ρ * E t ≤
          (E 0 - E N) + ∑ t ∈ Finset.range N, A (t + 1) := by
        have hsum : ∑ t ∈ Finset.range N, ρ * E t ≤
            ∑ t ∈ Finset.range N, ((E t - E (t + 1)) + A (t + 1)) :=
          Finset.sum_le_sum fun t _ ↦ by linarith [hstep t]
        rwa [Finset.sum_add_distrib, Finset.sum_range_sub' E N] at hsum
      have hlast : ρ * E N ≤ E N := mul_le_of_le_one_left (hEnn N) hρ1
      rw [Finset.sum_range_succ (f := E) N, mul_add, Finset.mul_sum]
      linarith [show A 0 + ∑ t ∈ Finset.range N, A (t + 1) = ∑ t ∈ Finset.range (N + 1), A t by
        rw [add_comm, Finset.sum_range_succ' A N]]
    have hmul := mul_le_mul_of_nonneg_left htel (inv_nonneg.mpr hρ0.le)
    rwa [inv_mul_cancel_left₀ hρ0.ne'] at hmul

private lemma sagStorm_weight_sm_bdd {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ} (hn : 0 < n)
    {idx : ℕ → Ω → Fin n} (hidx_meas : ∀ t, Measurable (idx t)) {W : ℕ → (ℕ → Fin n) → ℝ}
    (hW_lt : ∀ t seq₁ seq₂, (∀ k < t, seq₁ k = seq₂ k) → W t seq₁ = W t seq₂) (t : ℕ) :
    StronglyMeasurable[sagFiltration idx hidx_meas t] (fun ω ↦ W t (fun k ↦ idx k ω)) ∧
      ∃ C, ∀ ω, ‖W t (fun k ↦ idx k ω)‖ ≤ C := by
  refine ⟨sagStronglyMeasurable_of_agree_lt hn hidx_meas t (W t) (hW_lt t),
    ⟨∑ p : Fin t → Fin n, ‖W t (sagExtendPrefix hn p)‖, fun ω ↦ ?_⟩⟩
  rw [hW_lt t _ (sagExtendPrefix hn (sagPrefixIdx idx t ω)) fun k hk ↦
    (sagExtendPrefix_prefixIdx_eq_of_lt hn idx ω hk).symm]
  exact Finset.single_le_sum (fun p _ ↦ norm_nonneg (W t (sagExtendPrefix hn p)))
    (Finset.mem_univ _)

private lemma sagStorm_z_err_int {Ω H : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup H]
    [Module ℝ H] {P : Measure Ω} [IsFiniteMeasure P] {n : ℕ} (hn : 0 < n)
    (gradf : Fin n → H → H) (α : ℝ) (x₀ : H) {idx : ℕ → Ω → Fin n}
    (hidx_meas : ∀ t, Measurable (idx t)) (t : ℕ) :
    Integrable (fun ω ↦ ‖TauCeti.finiteSumGrad gradf
      (sagStormX gradf α x₀ (fun k ↦ idx k ω) (t + 1)) -
      sagStormZ gradf α x₀ (fun k ↦ idx k ω) (t + 1)‖ ^ 2) P :=
  sagIntegrable_of_agree_lt hn hidx_meas (t + 1) (fun seq ↦ ‖TauCeti.finiteSumGrad gradf
    (sagStormX gradf α x₀ seq (t + 1)) - sagStormZ gradf α x₀ seq (t + 1)‖ ^ 2)
    (fun _ _ h ↦ by rw [sagStormX_succ_eq_of_lt _ _ _ fun k hk ↦ h k (Nat.lt_succ_of_lt hk),
      sagStormZ_succ_eq_of_lt _ _ _ h])

private lemma sagStorm_grad_diff_sq_le {n : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {L α : ℝ} {f : Fin n → H → ℝ} {gradf : Fin n → H → H}
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (gradf i)) (x₀ : H)
    (seq : ℕ → Fin n) (k : ℕ) (i : Fin n) :
    ‖gradf i (sagStormX gradf α x₀ seq (k + 1)) - gradf i (sagStormX gradf α x₀ seq k)‖ ^ 2 ≤
      L ^ 2 * (sagStormEta gradf α x₀ seq k) ^ 2 * ‖sagStormV gradf α x₀ seq k‖ ^ 2 := by
  have hsq := pow_le_pow_left₀ (norm_nonneg _)
    ((hsmooth i).lipschitz (sagStormX gradf α x₀ seq (k + 1)) (sagStormX gradf α x₀ seq k)) 2
  rw [show sagStormX gradf α x₀ seq (k + 1) - sagStormX gradf α x₀ seq k =
      -(sagStormEta gradf α x₀ seq k • sagStormV gradf α x₀ seq k) from by
        simp only [sagStormX_succ, sub_sub_cancel_left], norm_neg, norm_smul,
    Real.norm_of_nonneg (sagStormEta_nonneg _ _ _ _ _), mul_pow, mul_pow] at hsq
  exact hsq.trans_eq (by ring)

private lemma sagStorm_agree0 {n t : ℕ} {H : Type*} [NormedAddCommGroup H] [Module ℝ H]
    (gradf : Fin n → H → H) (α : ℝ) (x₀ : H) {seq₁ seq₂ : ℕ → Fin n}
    (h : ∀ k < t, seq₁ k = seq₂ k) : sagStormX gradf α x₀ seq₁ t = sagStormX gradf α x₀ seq₂ t ∧
      sagStormX gradf α x₀ seq₁ (t + 1) = sagStormX gradf α x₀ seq₂ (t + 1) ∧
      sagStormV gradf α x₀ seq₁ t = sagStormV gradf α x₀ seq₂ t ∧
      sagStormG gradf α x₀ seq₁ (t + 1) = sagStormG gradf α x₀ seq₂ (t + 1) ∧
      sagStormEta gradf α x₀ seq₁ t = sagStormEta gradf α x₀ seq₂ t :=
  ⟨sagStormX_eq_of_lt _ _ _ h, sagStormX_succ_eq_of_lt _ _ _ h, sagStormV_eq_of_lt _ _ _ h,
    sagStormG_succ_eq_of_lt _ _ _ h, sagStormEta_eq_of_lt _ _ _ h⟩

private lemma sagStorm_agree1 {n t : ℕ} {H : Type*} [NormedAddCommGroup H] [Module ℝ H]
    (gradf : Fin n → H → H) (α : ℝ) (x₀ : H) {seq₁ seq₂ : ℕ → Fin n}
    (h : ∀ k < t + 1, seq₁ k = seq₂ k) : seq₁ t = seq₂ t ∧
      sagStormX gradf α x₀ seq₁ t = sagStormX gradf α x₀ seq₂ t ∧
      sagStormX gradf α x₀ seq₁ (t + 1) = sagStormX gradf α x₀ seq₂ (t + 1) ∧
      sagStormV gradf α x₀ seq₁ (t + 1) = sagStormV gradf α x₀ seq₂ (t + 1) ∧
      sagStormG gradf α x₀ seq₁ (t + 1) = sagStormG gradf α x₀ seq₂ (t + 1) ∧
      sagStormZ gradf α x₀ seq₁ (t + 1) = sagStormZ gradf α x₀ seq₂ (t + 1) :=
  have hlt : ∀ k < t, seq₁ k = seq₂ k := fun k hk ↦ h k (Nat.lt_succ_of_lt hk)
  ⟨h t (Nat.lt_succ_self t), sagStormX_eq_of_lt _ _ _ hlt, sagStormX_succ_eq_of_lt _ _ _ hlt,
    sagStormV_eq_of_lt _ _ _ h, sagStormG_succ_eq_of_lt _ _ _ hlt, sagStormZ_succ_eq_of_lt _ _ _ h⟩

private lemma sagStorm_sum_eq_zero {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} (T : ℕ)
    {g : ℕ → Ω → ℝ} (hg : ∀ t ω, g t ω = 0) :
    ∑ t ∈ Finset.range T, ∫ ω, g t ω ∂P = 0 :=
  Finset.sum_eq_zero fun t _ ↦ by
    rw [integral_congr_ae (g := fun _ ↦ (0 : ℝ)) (Eventually.of_forall (hg t)), integral_zero]

private lemma sagStorm_weighted_bounds {Ω H : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    (hn : 0 < n) {L α : ℝ} {f : Fin n → H → ℝ} {gradf : Fin n → H → H}
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (gradf i)) (x₀ : H)
    {idx : ℕ → Ω → Fin n} (hidx_meas : ∀ t, Measurable (idx t)) (hidx_indep : iIndepFun idx P)
    (hidx_law : ∀ t (i : Fin n), P {ω | idx t ω = i} = ENNReal.ofReal (n : ℝ)⁻¹)
    {W : ℕ → (ℕ → Fin n) → ℝ} (hW_nn : ∀ t seq, 0 ≤ W t seq)
    (hW_lt : ∀ t seq₁ seq₂, (∀ k < t, seq₁ k = seq₂ k) → W t seq₁ = W t seq₂)
    (hW_anti : ∀ t ω, W (t + 1) (fun k ↦ idx k ω) ≤ W t (fun k ↦ idx k ω)) (T : ℕ) :
    let w : ℕ → Ω → ℝ := fun t ω ↦ W t (fun k ↦ idx k ω)
    (2 * (n : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, w t ω * ‖TauCeti.finiteSumGrad gradf
        (sagStormX (n := n) gradf α x₀ (fun k ↦ idx k ω) (t + 1)) -
        sagStormZ (n := n) gradf α x₀ (fun k ↦ idx k ω) (t + 1)‖ ^ 2 ∂P ≤
      12 * (n : ℝ) * L ^ 2 * ∑ t ∈ Finset.range T, ∫ ω, w t ω *
        (sagStormEta (n := n) gradf α x₀ (fun k ↦ idx k ω) t) ^ 2 *
        ‖sagStormV (n := n) gradf α x₀ (fun k ↦ idx k ω) t‖ ^ 2 ∂P) ∧
    (∑ t ∈ Finset.range T, ∫ ω, w t ω * ‖TauCeti.finiteSumGrad gradf
        (sagStormX (n := n) gradf α x₀ (fun k ↦ idx k ω) t) -
        sagStormV (n := n) gradf α x₀ (fun k ↦ idx k ω) t‖ ^ 2 ∂P ≤
      2 * (n : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, w t ω * ‖TauCeti.finiteSumGrad gradf
          (sagStormX (n := n) gradf α x₀ (fun k ↦ idx k ω) (t + 1)) -
          sagStormZ (n := n) gradf α x₀ (fun k ↦ idx k ω) (t + 1)‖ ^ 2 ∂P +
        2 * (n : ℝ) * L ^ 2 * ∑ t ∈ Finset.range T, ∫ ω, w t ω *
          (sagStormEta (n := n) gradf α x₀ (fun k ↦ idx k ω) t) ^ 2 *
          ‖sagStormV (n := n) gradf α x₀ (fun k ↦ idx k ω) t‖ ^ 2 ∂P) := by
  intro w; have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1n_ge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hβ0 : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr hn_pos.le
  have hβ1 : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1n_ge
  let ℱ := sagFiltration idx hidx_meas
  let x : ℕ → Ω → H := fun t ω ↦ sagStormX gradf α x₀ (fun k ↦ idx k ω) t
  let v : ℕ → Ω → H := fun t ω ↦ sagStormV gradf α x₀ (fun k ↦ idx k ω) t
  let g : ℕ → Ω → Fin n → H := fun t ω ↦ sagStormG gradf α x₀ (fun k ↦ idx k ω) t
  let η : ℕ → Ω → ℝ := fun t ω ↦ sagStormEta gradf α x₀ (fun k ↦ idx k ω) t
  let z : ℕ → Ω → H := fun t ω ↦ sagStormZ gradf α x₀ (fun k ↦ idx k ω) t
  let D : ℕ → Ω → ℝ := fun t ω ↦ sagStormTableDistSq gradf (x t ω) (g t ω)
  let ep (t : ℕ) (ω : Ω) := sagExtendPrefix hn (sagPrefixIdx idx t ω)
  have hlt_ep (t : ℕ) (ω : Ω) : x (t + 1) ω = sagStormX gradf α x₀ (ep t ω) (t + 1) ∧
      x t ω = sagStormX gradf α x₀ (ep t ω) t ∧
      g (t + 1) ω = sagStormG gradf α x₀ (ep t ω) (t + 1) :=
    have hk := fun _ hk ↦ (sagExtendPrefix_prefixIdx_eq_of_lt hn idx ω hk).symm
    ⟨sagStormX_succ_eq_of_lt gradf α x₀ hk, sagStormX_eq_of_lt gradf α x₀ hk,
      sagStormG_succ_eq_of_lt gradf α x₀ hk⟩
  have hsag : 2 * (n : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, w t ω *
        ‖TauCeti.finiteSumGrad gradf (x (t + 1) ω) - z (t + 1) ω‖ ^ 2 ∂P ≤
      12 * (n : ℝ) * L ^ 2 * ∑ t ∈ Finset.range T, ∫ ω, w t ω * (η t ω) ^ 2 * ‖v t ω‖ ^ 2 ∂P := by
    have hstep1 (t : ℕ) : ∫ ω, w t ω * ‖TauCeti.finiteSumGrad gradf (x (t + 1) ω) - z (t + 1) ω‖
        ^ 2 ∂P ≤ ∫ ω, w t ω * D (t + 1) ω ∂P := by
      obtain ⟨hw_sm, ⟨C, hC⟩⟩ := sagStorm_weight_sm_bdd hn hidx_meas hW_lt t
      let U : Ω → H := fun ω ↦ gradf (idx t ω) (x (t + 1) ω) - g (t + 1) ω (idx t ω)
      let μ : Ω → H := fun ω ↦
        TauCeti.finiteSumGrad gradf (x (t + 1) ω) - (n : ℝ)⁻¹ • ∑ i : Fin n, g (t + 1) ω i
      let φU : (Fin t → Fin n) → Fin n → H := fun p j ↦ gradf j (sagStormX gradf α x₀
        (sagExtendPrefix hn p) (t + 1)) - sagStormG gradf α x₀ (sagExtendPrefix hn p) (t + 1) j
      have hU_L2 : MemLp U 2 P := sagMemLp_of_agree_lt hn hidx_meas (t + 1) (fun seq ↦ gradf (seq t)
        (sagStormX gradf α x₀ seq (t + 1)) - sagStormG gradf α x₀ seq (t + 1) (seq t))
        (fun _ _ h ↦ by simp only [sagStorm_agree1 gradf α x₀ h]) 2
      have hFμ_lt s₁ s₂ (h : ∀ k < t, s₁ k = s₂ k) : TauCeti.finiteSumGrad gradf (sagStormX gradf α
          x₀ s₁ (t + 1)) - (n : ℝ)⁻¹ • ∑ i : Fin n, sagStormG gradf α x₀ s₁ (t + 1) i =
          TauCeti.finiteSumGrad gradf (sagStormX gradf α x₀ s₂ (t + 1)) - (n : ℝ)⁻¹ • ∑ i : Fin n,
          sagStormG gradf α x₀ s₂ (t + 1) i := by simp only [sagStorm_agree0 gradf α x₀ h]
      have hU_ce : P[U | ℱ t] =ᵐ[P] μ := by
        rw [show U = fun ω ↦ φU (sagPrefixIdx idx t ω) (idx t ω) from by
          ext ω; dsimp only [U, φU]; rw [(hlt_ep t ω).1, (hlt_ep t ω).2.2]]
        filter_upwards [sagCondExp_prodMk_prefix_eq_avg hidx_meas hidx_indep hidx_law t φU]
          with ω hω
        rw [hω]; dsimp only [φU, μ]; rw [(hlt_ep t ω).1, (hlt_ep t ω).2.2]; dsimp only [ep]
        simp only [Finset.sum_sub_distrib, smul_sub, TauCeti.finiteSumGrad_def]
      have hD_eq : P[fun ω ↦ ‖U ω‖ ^ 2 | ℱ t] =ᵐ[P] D (t + 1) := by
        rw [show (fun ω ↦ ‖U ω‖ ^ 2) = fun ω ↦ (fun p j ↦ ‖φU p j‖ ^ 2) (sagPrefixIdx idx t ω)
          (idx t ω) from by ext ω; dsimp only [U, φU]; rw [(hlt_ep t ω).1, (hlt_ep t ω).2.2]]
        filter_upwards [sagCondExp_prodMk_prefix_eq_avg hidx_meas hidx_indep hidx_law t
          (fun p j ↦ ‖φU p j‖ ^ 2)] with ω hω
        rw [hω]; dsimp only [φU, D, sagStormTableDistSq, smul_eq_mul]
        rw [(hlt_ep t ω).1, (hlt_ep t ω).2.2]
      have hce_mono : P[fun ω ↦ ‖TauCeti.finiteSumGrad gradf (x (t + 1) ω) - z (t + 1) ω‖ ^ 2 |
          ℱ t] ≤ᵐ[P] D (t + 1) := by
        filter_upwards [ProbabilityTheory.condExp_norm_sub_condExp_sq_ae_le (ℱ.le t) hU_L2
          (sagStronglyMeasurable_of_agree_lt hn hidx_meas t _ hFμ_lt)
          (sagMemLp_of_agree_lt hn hidx_meas t _ hFμ_lt 2) hU_ce, hD_eq] with ω hv hd
        have heq : (fun ω ↦ ‖TauCeti.finiteSumGrad gradf (x (t + 1) ω) - z (t + 1) ω‖ ^ 2) =
            fun ω ↦ ‖U ω - μ ω‖ ^ 2 := funext fun _ ↦ by
          dsimp only [U, μ, z, x, g]; rw [sagStormZ_succ, norm_sub_rev]; congr 2; module
        change P[fun ω ↦ ‖TauCeti.finiteSumGrad gradf (x (t + 1) ω) - z (t + 1) ω‖ ^ 2 | ℱ t] ω ≤ _
        rw [heq]; exact hv.trans_eq hd
      rw [← sagIntegral_mul_condExp_eq (ℱ.le t) hw_sm ⟨C, hC⟩
        (sagStorm_z_err_int hn gradf α x₀ hidx_meas t)]
      exact integral_mono_ae ((memLp_top_of_bound (hw_sm.mono (ℱ.le t)).aestronglyMeasurable C
          (Eventually.of_forall hC)).integrable_mul
          (memLp_one_iff_integrable.mpr integrable_condExp))
        (sagIntegrable_of_agree_lt hn hidx_meas t (fun seq ↦ W t seq * sagStormTableDistSq gradf
          (sagStormX gradf α x₀ seq (t + 1)) (sagStormG gradf α x₀ seq (t + 1)))
          (fun _ _ h ↦ by simp only [sagStorm_agree0 gradf α x₀ h, hW_lt t _ _ h]))
        (by filter_upwards [hce_mono] with ω hω; exact mul_le_mul_of_nonneg_left hω (hW_nn t _))
    let E : ℕ → ℝ := fun t ↦ ∫ ω, w t ω * D (t + 1) ω ∂P
    let A : ℕ → ℝ := fun t ↦ 3 * (n : ℝ) * L ^ 2 * ∫ ω, w t ω * (η t ω) ^ 2 * ‖v t ω‖ ^ 2 ∂P
    have hE_nn (t : ℕ) : 0 ≤ E t :=
      integral_nonneg fun ω ↦ mul_nonneg (hW_nn t _) (sagStormTableDistSq_nonneg _ _ _)
    have hE0 : E 0 ≤ A 0 := by
      refine (integral_mono (sagIntegrable_of_agree_lt hn hidx_meas 0 (fun seq ↦ W 0 seq *
          sagStormTableDistSq gradf (sagStormX gradf α x₀ seq 1) (sagStormG gradf α x₀ seq 1))
          (fun _ _ h ↦ by simp only [sagStorm_agree0 gradf α x₀ h, hW_lt 0 _ _ h]))
        ((sagIntegrable_of_agree_lt hn hidx_meas 0 (fun seq ↦ W 0 seq *
          (sagStormEta gradf α x₀ seq 0)
          ^ 2 * ‖sagStormV gradf α x₀ seq 0‖ ^ 2) (fun _ _ h ↦ by simp only [sagStorm_agree0 gradf
          α x₀ h, hW_lt 0 _ _ h])).const_mul (3 * (n : ℝ) * L ^ 2)) fun ω ↦ ?_).trans_eq
        (integral_const_mul _ _)
      have hD1 : D (0 + 1) ω ≤ L ^ 2 * (η 0 ω) ^ 2 * ‖v 0 ω‖ ^ 2 := by
        calc D (0 + 1) ω
            = (n : ℝ)⁻¹ * ∑ i : Fin n, ‖gradf i (x 1 ω) - gradf i (x 0 ω)‖ ^ 2 := by
              dsimp only [D, sagStormTableDistSq, g, x]; rw [sagStormG_one, sagStormX_zero]
          _ ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, L ^ 2 * (η 0 ω) ^ 2 * ‖v 0 ω‖ ^ 2 :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
                sagStorm_grad_diff_sq_le hsmooth x₀ (fun k ↦ idx k ω) 0 i)
                (inv_nonneg.mpr hn_pos.le)
          _ = L ^ 2 * (η 0 ω) ^ 2 * ‖v 0 ω‖ ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                inv_mul_cancel_left₀ hn_pos.ne']
      exact (mul_le_mul_of_nonneg_left hD1 (hW_nn 0 _)).trans
        ((le_mul_of_one_le_left (mul_nonneg (hW_nn 0 _) (by positivity))
          (by linarith : 1 ≤ 3 * (n : ℝ))).trans_eq (by ring))
    have hE_step (k : ℕ) : E (k + 1) ≤ (1 - (2 * (n : ℝ))⁻¹) * E k + A (k + 1) := by
      let c₁ := (1 + (2 * (n : ℝ))⁻¹) * (n : ℝ)⁻¹
      have hpt (ω : Ω) : w (k + 1) ω * D (k + 2) ω ≤ 3 * (n : ℝ) * L ^ 2 * (w (k + 1) ω *
          (η (k + 1) ω) ^ 2 * ‖v (k + 1) ω‖ ^ 2) + c₁ * ∑ i : Fin n, (if idx k ω = i then (0 : ℝ)
          else 1) * (w k ω * ‖gradf i (x (k + 1) ω) - g (k + 1) ω i‖ ^ 2) := by
        have hcomp (i : Fin n) : ‖gradf i (x (k + 2) ω) - g (k + 2) ω i‖ ^ 2 ≤ 3 * (n : ℝ) *
            L ^ 2 * (η (k + 1) ω) ^ 2 * ‖v (k + 1) ω‖ ^ 2 + (1 + (2 * (n : ℝ))⁻¹) * ((if idx k ω =
            i then (0 : ℝ) else 1) * ‖gradf i (x (k + 1) ω) - g (k + 1) ω i‖ ^ 2) := by
          have hpp := norm_add_sq_le_peterPaul (gradf i (x (k + 2) ω) - gradf i (x (k + 1) ω))
            (gradf i (x (k + 1) ω) - g (k + 2) ω i) (r := 2 * (n : ℝ)) (by positivity)
          rw [show gradf i (x (k + 2) ω) - gradf i (x (k + 1) ω) + (gradf i (x (k + 1) ω) -
            g (k + 2) ω i) = gradf i (x (k + 2) ω) - g (k + 2) ω i by abel] at hpp
          have h2 : ‖gradf i (x (k + 1) ω) - g (k + 2) ω i‖ ^ 2 = (if idx k ω = i then (0 : ℝ)
              else 1) * ‖gradf i (x (k + 1) ω) - g (k + 1) ω i‖ ^ 2 := by
            dsimp only [g]; rw [sagStormG_succ_succ]
            by_cases hij : idx k ω = i <;> simp [hij, x, Ne.symm]
          have ht1 : (1 + 2 * (n : ℝ)) * ‖gradf i (x (k + 2) ω) - gradf i (x (k + 1) ω)‖ ^ 2 ≤
              3 * (n : ℝ) * L ^ 2 * (η (k + 1) ω) ^ 2 * ‖v (k + 1) ω‖ ^ 2 :=
            (mul_le_mul (by linarith : 1 + 2 * (n : ℝ) ≤ 3 * (n : ℝ))
              (sagStorm_grad_diff_sq_le (α := α) hsmooth x₀ (fun m ↦ idx m ω) (k + 1) i)
              (sq_nonneg _) (by positivity)).trans_eq (by ring)
          rw [h2] at hpp; linarith
        have hD_le : D (k + 2) ω ≤ 3 * (n : ℝ) * L ^ 2 * (η (k + 1) ω) ^ 2 * ‖v (k + 1) ω‖ ^ 2 +
            c₁ * ∑ i : Fin n, (if idx k ω = i then (0 : ℝ) else 1) *
              ‖gradf i (x (k + 1) ω) - g (k + 1) ω i‖ ^ 2 :=
          (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun i _ ↦ hcomp i).trans_eq (by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, ← Finset.mul_sum])) (inv_nonneg.mpr hn_pos.le)).trans_eq (by
            dsimp only [c₁]; rw [mul_add]; congr 1; { field_simp [hn_pos.ne'] }; ring)
        have hsec : w (k + 1) ω * ∑ i : Fin n, (if idx k ω = i then (0 : ℝ) else 1) *
              ‖gradf i (x (k + 1) ω) - g (k + 1) ω i‖ ^ 2 ≤ ∑ i : Fin n, (if idx k ω = i then
              (0 : ℝ) else 1) * (w k ω * ‖gradf i (x (k + 1) ω) - g (k + 1) ω i‖ ^ 2) := by
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
          exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hW_anti k ω) (sq_nonneg _))
            (by split_ifs <;> norm_num)).trans_eq' (by ring)
        have h1 := mul_le_mul_of_nonneg_left hD_le (hW_nn (k + 1) (fun m ↦ idx m ω))
        have h2 := mul_le_mul_of_nonneg_left hsec (show 0 ≤ c₁ by dsimp only [c₁]; positivity)
        linarith [show w (k + 1) ω * (3 * (n : ℝ) * L ^ 2 * (η (k + 1) ω) ^ 2 *
            ‖v (k + 1) ω‖ ^ 2 + c₁ * ∑ i : Fin n, (if idx k ω = i then (0 : ℝ) else 1) *
            ‖gradf i (x (k + 1) ω) - g (k + 1) ω i‖ ^ 2) = 3 * (n : ℝ) * L ^ 2 * (w (k + 1) ω *
            (η (k + 1) ω) ^ 2 * ‖v (k + 1) ω‖ ^ 2) + c₁ * (w (k + 1) ω * ∑ i : Fin n,
            (if idx k ω = i then (0 : ℝ) else 1) *
            ‖gradf i (x (k + 1) ω) - g (k + 1) ω i‖ ^ 2) by ring]
      have hint_a := (sagIntegrable_of_agree_lt (P := P) hn hidx_meas (k + 1)
        (fun seq ↦ W (k + 1) seq * (sagStormEta gradf α x₀ seq (k + 1)) ^ 2 *
          ‖sagStormV gradf α x₀ seq (k + 1)‖ ^ 2)
        (fun _ _ h ↦ by simp only [sagStorm_agree0 gradf α x₀ h, hW_lt (k + 1) _ _ h])).const_mul
        (3 * (n : ℝ) * L ^ 2)
      have hint_i (i : Fin n) : Integrable (fun ω ↦ (if idx k ω = i then (0 : ℝ) else 1) *
          (w k ω * ‖gradf i (x (k + 1) ω) - g (k + 1) ω i‖ ^ 2)) P :=
        sagIntegrable_of_agree_lt hn hidx_meas (k + 1) (fun seq ↦ (if seq k = i then (0 : ℝ)
          else 1) *
          (W k seq * ‖gradf i (sagStormX gradf α x₀ seq (k + 1)) - sagStormG gradf α x₀ seq (k + 1)
          i‖ ^ 2)) fun _ _ h ↦ by simp only [sagStorm_agree1 gradf α x₀ h,
            hW_lt k _ _ fun m hm ↦ h m (Nat.lt_succ_of_lt hm)]
      have hint_rhs := (integrable_finsetSum Finset.univ fun i _ ↦ hint_i i).const_mul c₁
      have hint_mono := (integral_mono (sagIntegrable_of_agree_lt hn hidx_meas (k + 1)
        (fun seq ↦ W (k + 1) seq * sagStormTableDistSq gradf (sagStormX gradf α x₀ seq (k + 2))
          (sagStormG gradf α x₀ seq (k + 2)))
        (fun _ _ h ↦ by simp only [sagStorm_agree0 gradf α x₀ h, hW_lt (k + 1) _ _ h]))
        (hint_a.add hint_rhs) hpt).trans_eq (integral_add hint_a hint_rhs)
      rw [integral_const_mul, integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦
        hint_i i] at hint_mono
      have hFw_lt (i : Fin n) s₁ s₂ (h : ∀ m < k, s₁ m = s₂ m) : W k s₁ * ‖gradf i (sagStormX
          gradf α x₀ s₁ (k + 1)) - sagStormG gradf α x₀ s₁ (k + 1) i‖ ^ 2 = W k s₂ * ‖gradf i
          (sagStormX gradf α x₀ s₂ (k + 1)) - sagStormG gradf α x₀ s₂ (k + 1) i‖ ^ 2 := by
        simp only [sagStorm_agree0 gradf α x₀ h, hW_lt k _ _ h]
      have hind_sum : ∑ i : Fin n, ∫ ω, (if idx k ω = i then (0 : ℝ) else 1) *
            (w k ω * ‖gradf i (x (k + 1) ω) - g (k + 1) ω i‖ ^ 2) ∂P =
          (1 - (n : ℝ)⁻¹) * (n : ℝ) * E k := by
        have hint_wD (i : Fin n) : Integrable (fun ω ↦ w k ω * ‖gradf i (x (k + 1) ω) -
            g (k + 1) ω i‖ ^ 2) P := sagIntegrable_of_agree_lt hn hidx_meas k _ (hFw_lt i)
        rw [Finset.sum_congr rfl (fun i _ ↦ sagIntegral_ind_ne_mul_of_indep hidx_meas hidx_indep
            hidx_law i (sagStronglyMeasurable_of_agree_lt hn hidx_meas k _ (hFw_lt i)) (hint_wD i)),
          ← Finset.mul_sum, ← integral_finsetSum Finset.univ fun i _ ↦ hint_wD i,
          show E k = (n : ℝ)⁻¹ * ∫ ω, ∑ i : Fin n, w k ω * ‖gradf i (x (k + 1) ω) -
            g (k + 1) ω i‖ ^ 2 ∂P from by
          dsimp only [E, D, sagStormTableDistSq]; rw [← integral_const_mul]
          exact integral_congr_ae (Eventually.of_forall fun ω ↦ by
            dsimp only; rw [← mul_assoc, mul_comm (w k ω), mul_assoc, Finset.mul_sum])]
        field_simp [hn_pos.ne']
      rw [hind_sum] at hint_mono
      have hmul_c := mul_le_mul_of_nonneg_right (show c₁ * ((1 - (n : ℝ)⁻¹) * (n : ℝ)) ≤
          1 - (2 * (n : ℝ))⁻¹ from by
        dsimp only [c₁]; rw [show (1 + (2 * (n : ℝ))⁻¹) * (n : ℝ)⁻¹ * ((1 - (n : ℝ)⁻¹) * (n : ℝ)) =
            1 - (2 * (n : ℝ))⁻¹ - (2 * (n : ℝ) ^ 2)⁻¹ by field_simp [hn_pos.ne']; ring]
        linarith [inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ) ^ 2)]) (hE_nn k)
      have hA_eq : A (k + 1) = 3 * (n : ℝ) * L ^ 2 *
          ∫ ω, w (k + 1) ω * (η (k + 1) ω) ^ 2 * ‖v (k + 1) ω‖ ^ 2 ∂P := rfl
      linarith
    have htel := sagStorm_scalar_telescope (T := T) (ρ := (2 * (n : ℝ))⁻¹) (by positivity)
      (inv_le_one_of_one_le₀ (by linarith)) hE0 hE_nn hE_step
    refine (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun t _ ↦ hstep1 t).trans htel)
      (by positivity : 0 ≤ 2 * (n : ℝ)⁻¹)).trans_eq ?_
    dsimp only [A, w, η, v]; rw [inv_inv, ← Finset.mul_sum]; field_simp [hn_pos.ne']; ring
  have hstorm_sum : ∑ t ∈ Finset.range T, ∫ ω, w t ω *
        ‖TauCeti.finiteSumGrad gradf (x t ω) - v t ω‖ ^ 2 ∂P ≤
      2 * (n : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, w t ω *
          ‖TauCeti.finiteSumGrad gradf (x (t + 1) ω) - z (t + 1) ω‖ ^ 2 ∂P +
        2 * (n : ℝ) * L ^ 2 * ∑ t ∈ Finset.range T, ∫ ω, w t ω * (η t ω) ^ 2 * ‖v t ω‖ ^ 2 ∂P := by
    let e : ℕ → Ω → H := fun k ω ↦ v k ω - TauCeti.finiteSumGrad gradf (x k ω)
    let A : ℕ → ℝ := fun t ↦ L ^ 2 * ∫ ω, w t ω * (η t ω) ^ 2 * ‖v t ω‖ ^ 2 ∂P
    let B : ℕ → ℝ := fun t ↦
      ∫ ω, w t ω * ‖TauCeti.finiteSumGrad gradf (x (t + 1) ω) - z (t + 1) ω‖ ^ 2 ∂P
    have het_int (t : ℕ) : Integrable (fun ω ↦ w t ω * ‖e t ω‖ ^ 2) P :=
      sagIntegrable_of_agree_lt hn hidx_meas t (fun seq ↦ W t seq * ‖sagStormV gradf α x₀ seq t -
        TauCeti.finiteSumGrad gradf (sagStormX gradf α x₀ seq t)‖ ^ 2)
        fun _ _ h ↦ by simp only [sagStorm_agree0 gradf α x₀ h, hW_lt t _ _ h]
    have he1w_int (t : ℕ) : Integrable (fun ω ↦ w t ω * ‖e (t + 1) ω‖ ^ 2) P :=
      sagIntegrable_of_agree_lt hn hidx_meas (t + 1) (fun seq ↦ W t seq * ‖sagStormV gradf α x₀ seq
        (t + 1) - TauCeti.finiteSumGrad gradf (sagStormX gradf α x₀ seq (t + 1))‖ ^ 2)
        fun _ _ h ↦ by simp only [sagStorm_agree1 gradf α x₀ h, hW_lt t _ _ fun k hk ↦ h k
          (Nat.lt_succ_of_lt hk)]
    have hstep : ∀ t < T, ∫ ω, w t ω * ‖e (t + 1) ω‖ ^ 2 ∂P ≤
        (1 - (n : ℝ)⁻¹) * ∫ ω, w t ω * ‖e t ω‖ ^ 2 ∂P + 2 * A t + 2 * ((n : ℝ)⁻¹) ^ 2 * B t := by
      intro t _
      let U : Ω → H := fun ω ↦ gradf (idx t ω) (x (t + 1) ω) - gradf (idx t ω) (x t ω)
      let μ : Ω → H := fun ω ↦
        TauCeti.finiteSumGrad gradf (x (t + 1) ω) - TauCeti.finiteSumGrad gradf (x t ω)
      let δ₁ : Ω → H := fun ω ↦ (1 - (n : ℝ)⁻¹) • (U ω - μ ω)
      let δ₂ : Ω → H := fun ω ↦ z (t + 1) ω - TauCeti.finiteSumGrad gradf (x (t + 1) ω)
      have hU_L2 : MemLp U 2 P := sagMemLp_of_agree_lt hn hidx_meas (t + 1) (fun seq ↦ gradf (seq t)
        (sagStormX gradf α x₀ seq (t + 1)) - gradf (seq t) (sagStormX gradf α x₀ seq t))
        (fun _ _ h ↦ by simp only [sagStorm_agree1 gradf α x₀ h]) 2
      have Fμ_lt s₁ s₂ (h : ∀ k < t, s₁ k = s₂ k) : TauCeti.finiteSumGrad gradf (sagStormX gradf α
          x₀ s₁ (t + 1)) - TauCeti.finiteSumGrad gradf (sagStormX gradf α x₀ s₁ t) =
          TauCeti.finiteSumGrad gradf (sagStormX gradf α x₀ s₂ (t + 1)) - TauCeti.finiteSumGrad
          gradf (sagStormX gradf α x₀ s₂ t) := by simp only [sagStorm_agree0 gradf α x₀ h]
      have hμ_sm := sagStronglyMeasurable_of_agree_lt hn hidx_meas t _ Fμ_lt
      have hμ_L2 := sagMemLp_of_agree_lt (P := P) hn hidx_meas t _ Fμ_lt 2
      let φU : (Fin t → Fin n) → Fin n → H := fun p j ↦ gradf j (sagStormX gradf α x₀
        (sagExtendPrefix hn p) (t + 1)) - gradf j (sagStormX gradf α x₀ (sagExtendPrefix hn p) t)
      have hU_ce : P[U | ℱ t] =ᵐ[P] μ := by
        rw [show U = fun ω ↦ φU (sagPrefixIdx idx t ω) (idx t ω) from by
          ext ω; dsimp only [U, φU]; rw [(hlt_ep t ω).1, (hlt_ep t ω).2.1]]
        filter_upwards [sagCondExp_prodMk_prefix_eq_avg hidx_meas hidx_indep hidx_law t φU]
          with ω hω
        rw [hω]; dsimp only [φU, μ]; rw [(hlt_ep t ω).1, (hlt_ep t ω).2.1]; dsimp only [ep]
        simp only [Finset.sum_sub_distrib, smul_sub, TauCeti.finiteSumGrad_def]
      have hδ₁_ce : P[δ₁ | ℱ t] =ᵐ[P] 0 := by
        have hμ_fx := condExp_of_stronglyMeasurable (ℱ.le t) hμ_sm (hμ_L2.integrable one_le_two)
        filter_upwards [condExp_smul (μ := P) (1 - (n : ℝ)⁻¹) (U - μ) (ℱ t),
          condExp_sub (hU_L2.integrable one_le_two) (hμ_L2.integrable one_le_two) (ℱ t), hU_ce]
          with ω hp hs hc
        change P[δ₁ | ℱ t] ω = 0
        rw [show δ₁ = (1 - (n : ℝ)⁻¹) • (U - μ) from rfl, hp, Pi.smul_apply, hs, Pi.sub_apply, hc,
          hμ_fx, sub_self, smul_zero]
      have hδ₂_ce : P[δ₂ | ℱ t] =ᵐ[P] 0 := by
        let φ₂ : (Fin t → Fin n) → Fin n → H := fun p j ↦ gradf j (sagStormX gradf α x₀
          (sagExtendPrefix hn p) (t + 1)) - sagStormG gradf α x₀ (sagExtendPrefix hn p) (t + 1) j +
          (n : ℝ)⁻¹ • ∑ i : Fin n, sagStormG gradf α x₀ (sagExtendPrefix hn p) (t + 1) i -
          TauCeti.finiteSumGrad gradf (sagStormX gradf α x₀ (sagExtendPrefix hn p) (t + 1))
        rw [show δ₂ = fun ω ↦ φ₂ (sagPrefixIdx idx t ω) (idx t ω) from by
          ext ω; dsimp only [δ₂, φ₂, z, x]; rw [sagStormZ_succ]
          have hk : ∀ k < t, idx k ω = sagExtendPrefix hn (sagPrefixIdx idx t ω) k :=
            fun _ hk ↦ (sagExtendPrefix_prefixIdx_eq_of_lt hn idx ω hk).symm
          rw [sagStormX_succ_eq_of_lt gradf α x₀ hk, sagStormG_succ_eq_of_lt gradf α x₀ hk]]
        filter_upwards [sagCondExp_prodMk_prefix_eq_avg hidx_meas hidx_indep hidx_law t φ₂]
          with ω hω
        change P[fun ω ↦ φ₂ (sagPrefixIdx idx t ω) (idx t ω) | ℱ t] ω = 0; rw [hω]; dsimp only [φ₂]
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, TauCeti.finiteSumGrad_def, ← Nat.cast_smul_eq_nsmul ℝ,
          smul_smul, mul_inv_cancel₀ hn_pos.ne', one_smul]; module
      have Fe_lt s₁ s₂ (h : ∀ k < t, s₁ k = s₂ k) : sagStormV gradf α x₀ s₁ t -
          TauCeti.finiteSumGrad gradf (sagStormX gradf α x₀ s₁ t) =
          sagStormV gradf α x₀ s₂ t - TauCeti.finiteSumGrad gradf (sagStormX gradf α x₀ s₂ t) := by
        simp only [sagStorm_agree0 gradf α x₀ h]
      have Fe1_lt s₁ s₂ (h : ∀ k < t + 1, s₁ k = s₂ k) : sagStormZ gradf α x₀ s₁ (t + 1) -
          TauCeti.finiteSumGrad gradf (sagStormX gradf α x₀ s₁ (t + 1)) =
          sagStormZ gradf α x₀ s₂ (t + 1) -
            TauCeti.finiteSumGrad gradf (sagStormX gradf α x₀ s₂ (t + 1)) := by
        simp only [sagStorm_agree1 gradf α x₀ h]
      have hδ₁_L2 : MemLp δ₁ 2 P := (hU_L2.sub hμ_L2).const_smul (1 - (n : ℝ)⁻¹)
      have hstorm := ProbabilityTheory.condExp_storm_error_sq_le (m := ℱ t) (mΩ := mΩ) (P := P)
        (ℱ.le t) hβ0 hβ1 (sagStronglyMeasurable_of_agree_lt hn hidx_meas t _ Fe_lt)
        (sagMemLp_of_agree_lt (P := P) hn hidx_meas t _ Fe_lt 2) hδ₁_L2
        (sagMemLp_of_agree_lt (P := P) hn hidx_meas (t + 1) _ Fe1_lt 2) hδ₁_ce hδ₂_ce
        (e_next := e (t + 1)) (Eventually.of_forall fun ω ↦ by
          dsimp only [e, δ₁, δ₂, U, μ, v, x, z]; rw [sagStormV_succ_eq_z]; module)
      have hUL_lt s₁ s₂ (h : ∀ k < t, s₁ k = s₂ k) : L ^ 2 * (sagStormEta gradf α x₀ s₁ t) ^ 2 *
          ‖sagStormV gradf α x₀ s₁ t‖ ^ 2 = L ^ 2 * (sagStormEta gradf α x₀ s₂ t) ^ 2 *
          ‖sagStormV gradf α x₀ s₂ t‖ ^ 2 := by simp only [sagStorm_agree0 gradf α x₀ h]
      have hU2_ce : P[fun ω ↦ ‖U ω‖ ^ 2 | ℱ t] ≤ᵐ[P] fun ω ↦ L ^ 2 * (η t ω) ^ 2 * ‖v t ω‖ ^ 2 :=
        (condExp_mono (hU_L2.integrable_norm_pow (by norm_num))
          (sagIntegrable_of_agree_lt (P := P) hn hidx_meas t _ hUL_lt)
          (Eventually.of_forall fun ω ↦
            sagStorm_grad_diff_sq_le hsmooth x₀ (fun m ↦ idx m ω) t (idx t ω))).trans_eq
          (Eventually.of_forall (congrFun (condExp_of_stronglyMeasurable (ℱ.le t)
            (sagStronglyMeasurable_of_agree_lt hn hidx_meas t _ hUL_lt)
            (sagIntegrable_of_agree_lt (P := P) hn hidx_meas t _ hUL_lt))))
      have hδ₁_sq_le :
          P[fun ω ↦ ‖δ₁ ω‖ ^ 2 | ℱ t] ≤ᵐ[P] fun ω ↦ L ^ 2 * (η t ω) ^ 2 * ‖v t ω‖ ^ 2 := by
        have hc_le : (1 - (n : ℝ)⁻¹) ^ 2 ≤ 1 := by
          have := sub_nonneg.mpr hβ1; have := sub_le_self 1 hβ0; nlinarith
        filter_upwards [condExp_smul ((1 - (n : ℝ)⁻¹) ^ 2) (fun ω ↦ ‖U ω - μ ω‖ ^ 2) (ℱ t),
          ProbabilityTheory.condExp_norm_sub_condExp_sq_ae_le (ℱ.le t) hU_L2 hμ_sm hμ_L2 hU_ce,
          hU2_ce, condExp_nonneg (Eventually.of_forall fun _ ↦ show (0 : ℝ) ≤ _ from sq_nonneg _)]
          with ω hcs hvu hu2 hnn
        rw [show (fun ω ↦ ‖δ₁ ω‖ ^ 2) = ((1 - (n : ℝ)⁻¹) ^ 2) • fun ω ↦ ‖U ω - μ ω‖ ^ 2 from by
          ext ω'; simp only [δ₁, Pi.smul_apply, smul_eq_mul, norm_smul,
            Real.norm_of_nonneg (sub_nonneg.mpr hβ1), mul_pow], hcs, Pi.smul_apply, smul_eq_mul]
        exact (mul_le_mul_of_nonneg_right hc_le hnn).trans (by linarith)
      obtain ⟨hw_sm, ⟨C, hC⟩⟩ := sagStorm_weight_sm_bdd hn hidx_meas hW_lt t
      have hw_top : MemLp (fun ω ↦ W t (fun k ↦ idx k ω)) ⊤ P :=
        memLp_top_of_bound (hw_sm.mono (ℱ.le t)).aestronglyMeasurable C (Eventually.of_forall hC)
      have hr2 := (sagIntegrable_of_agree_lt (P := P) hn hidx_meas t (fun seq ↦ W t seq *
        (sagStormEta gradf α x₀ seq t) ^ 2 * ‖sagStormV gradf α x₀ seq t‖ ^ 2)
        (fun _ _ h ↦ by simp only [sagStorm_agree0 gradf α x₀ h, hW_lt t _ _ h])).const_mul
          (2 * L ^ 2)
      have hr3 := (hw_top.integrable_mul (memLp_one_iff_integrable.mpr (integrable_condExp
        (m := ℱ t) (μ := P) (f := fun ω ↦ ‖TauCeti.finiteSumGrad gradf (x (t + 1) ω) -
        z (t + 1) ω‖ ^ 2)))).const_mul (2 * ((n : ℝ)⁻¹) ^ 2)
      have him := (integral_mono_ae (hw_top.integrable_mul (memLp_one_iff_integrable.mpr
        (integrable_condExp (m := ℱ t) (μ := P) (f := fun ω ↦ ‖e (t + 1) ω‖ ^ 2))))
        (((het_int t).const_mul (1 - (n : ℝ)⁻¹)).add hr2 |>.add hr3) (by
          filter_upwards [hstorm, hδ₁_sq_le] with ω hs h1
          rw [show (fun ω ↦ ‖sagStormZ gradf α x₀ (fun k ↦ idx k ω) (t + 1) -
              TauCeti.finiteSumGrad gradf (sagStormX gradf α x₀ (fun k ↦ idx k ω) (t + 1))‖ ^ 2) =
              fun ω ↦ ‖TauCeti.finiteSumGrad gradf (x (t + 1) ω) - z (t + 1) ω‖ ^ 2 from
            funext fun ω' ↦ by dsimp only [x, z]; rw [norm_sub_rev]] at hs
          dsimp only [Pi.mul_apply, Pi.add_apply]
          have hpt_le : P[fun ω ↦ ‖e (t + 1) ω‖ ^ 2 | ℱ t] ω ≤ (1 - (n : ℝ)⁻¹) * ‖e t ω‖ ^ 2 +
              2 * L ^ 2 * (η t ω) ^ 2 * ‖v t ω‖ ^ 2 + 2 * ((n : ℝ)⁻¹) ^ 2 *
                P[fun ω ↦ ‖TauCeti.finiteSumGrad gradf (x (t + 1) ω) - z (t + 1) ω‖ ^ 2 |
                  ℱ t] ω := by dsimp only [e, v, x, η] at hs h1 ⊢; linarith
          exact (mul_le_mul_of_nonneg_left hpt_le (hW_nn t _)).trans_eq
            (by dsimp only [w, η, v]; ring))).trans_eq
        ((integral_add (((het_int t).const_mul (1 - (n : ℝ)⁻¹)).add hr2) hr3).trans
          (congrArg (· + _) (integral_add ((het_int t).const_mul (1 - (n : ℝ)⁻¹)) hr2)))
      dsimp only [Pi.mul_apply] at him
      have he1_int : Integrable (fun ω ↦ ‖e (t + 1) ω‖ ^ 2) P :=
        sagIntegrable_of_agree_lt (P := P) hn hidx_meas (t + 1) (fun seq ↦ ‖sagStormV gradf α x₀
          seq (t + 1) - TauCeti.finiteSumGrad gradf (sagStormX gradf α x₀ seq (t + 1))‖ ^ 2)
          fun _ _ h ↦ by simp only [sagStorm_agree1 gradf α x₀ h]
      rw [sagIntegral_mul_condExp_eq (ℱ.le t) hw_sm ⟨C, hC⟩ he1_int, integral_const_mul,
        integral_const_mul, integral_const_mul, sagIntegral_mul_condExp_eq (ℱ.le t) hw_sm ⟨C, hC⟩
          (sagStorm_z_err_int hn gradf α x₀ hidx_meas t)] at him
      exact him.trans_eq (by dsimp only [A, B, w, η, v]; ring)
    have htel := ProbabilityTheory.integral_storm_weighted_error_sum_le (inv_pos.mpr hn_pos)
      (T := T) (η := w) (e := e) (A := A) (B := B) (Eventually.of_forall fun ω ↦ hW_nn 0 _)
      (fun t _ ↦ Eventually.of_forall fun ω ↦ hW_nn t _) (fun t _ ↦ Eventually.of_forall fun ω ↦
        hW_anti t ω) (fun t _ ↦ het_int t) (fun t _ ↦ he1w_int t) hstep
    rw [show ∫ ω, w 0 ω * ‖e 0 ω‖ ^ 2 ∂P = 0 from by rw [integral_congr_ae (g := fun _ ↦ (0 : ℝ))
        (Eventually.of_forall fun ω ↦ by simp [e, v, x]), integral_zero], mul_zero, zero_add,
      Finset.sum_add_distrib] at htel
    simp_rw [← show ∀ t, ∫ ω, w t ω * ‖TauCeti.finiteSumGrad gradf (x t ω) - v t ω‖ ^ 2 ∂P =
        ∫ ω, w t ω * ‖e t ω‖ ^ 2 ∂P from fun t ↦ integral_congr_ae (Eventually.of_forall fun ω ↦ by
      simp only [e, norm_sub_rev])] at htel
    refine htel.trans_eq ?_; rw [add_comm]; congr 1
    · dsimp only [B, w, x, z]; rw [← Finset.mul_sum]
    · dsimp only [A, w, η, v]; rw [← Finset.mul_sum, ← Finset.mul_sum, inv_inv]; ring
  exact ⟨hsag, hstorm_sum⟩

private lemma sagStorm_eta_rhs_eq {Ω H : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup H]
    [Module ℝ H] {P : Measure Ω} {n : ℕ} {c L α : ℝ} (gradf : Fin n → H → H) (x₀ : H)
    (idx : ℕ → Ω → Fin n) (T : ℕ) :
    c * (n : ℝ) * L ^ 2 * ∑ t ∈ Finset.range T, ∫ ω, sagStormEta gradf α x₀ (fun k ↦ idx k ω) t *
        (sagStormEta gradf α x₀ (fun k ↦ idx k ω) t) ^ 2 *
        ‖sagStormV gradf α x₀ (fun k ↦ idx k ω) t‖ ^ 2 ∂P =
      c * L ^ 2 * ∑ t ∈ Finset.range T, ∫ ω, ((sagStormEta gradf α x₀ (fun k ↦ idx k ω) t) ^ 3 /
        (n : ℝ)⁻¹) * ‖sagStormV gradf α x₀ (fun k ↦ idx k ω) t‖ ^ 2 ∂P := by
  rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [← integral_const_mul, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun ω ↦ by
    dsimp only; rw [div_eq_mul_inv, inv_inv]; ring)

/-- **Lemma `SAG` (Appendix D):** for `0 < n`, `0 < α`, `L`-smooth `f_i`, and i.i.d. uniform `idx`,
`2*β*∑_{t<T} E[η_t ‖∇F(x_{t+1})-z_{t+1}‖²] ≤ 12*L²*∑_{t<T} E[(η_t³/β)‖v_t‖²]` (`β = n⁻¹`). -/
theorem sagStorm_sag_lemma {Ω H : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    (hn : 0 < n) {L α : ℝ} (hα0 : 0 < α) {f : Fin n → H → ℝ} {gradf : Fin n → H → H}
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (gradf i)) (x₀ : H)
    {idx : ℕ → Ω → Fin n} (hidx_meas : ∀ t, Measurable (idx t)) (hidx_indep : iIndepFun idx P)
    (hidx_law : ∀ t (i : Fin n), P {ω | idx t ω = i} = ENNReal.ofReal (n : ℝ)⁻¹) (T : ℕ) :
    2 * (n : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, sagStormEta (n := n) gradf α x₀
        (fun k ↦ idx k ω) t * ‖TauCeti.finiteSumGrad gradf (sagStormX (n := n) gradf α x₀
          (fun k ↦ idx k ω) (t + 1)) - sagStormZ (n := n) gradf α x₀ (fun k ↦ idx k ω)
          (t + 1)‖ ^ 2 ∂P ≤
      12 * L ^ 2 * ∑ t ∈ Finset.range T, ∫ ω, ((sagStormEta (n := n) gradf α x₀ (fun k ↦ idx k ω)
          t) ^ 3 / (n : ℝ)⁻¹) * ‖sagStormV (n := n) gradf α x₀ (fun k ↦ idx k ω) t‖ ^ 2 ∂P := by
  by_cases hx₀ : TauCeti.finiteSumGrad gradf x₀ = 0
  · have hz := fun t ω ↦ sagStorm_eq_of_grad_zero hα0 gradf hx₀ (fun k ↦ idx k ω) t
    rw [sagStorm_sum_eq_zero T (fun t ω ↦ by simp [(hz t ω).2.1]),
      sagStorm_sum_eq_zero T (fun t ω ↦ by simp [(hz t ω).1, (hz t ω).2.1]), mul_zero, mul_zero]
  · exact (sagStorm_weighted_bounds (α := α) hn hsmooth x₀ hidx_meas hidx_indep hidx_law
      (W := fun t seq ↦ sagStormEta gradf α x₀ seq t) (fun _ _ ↦ sagStormEta_nonneg _ _ _ _ _)
      (fun _ _ _ h ↦ sagStormEta_eq_of_lt _ _ _ h)
      (fun t ω ↦ sagStormEta_antitone hα0.le gradf hx₀ (fun k ↦ idx k ω) (Nat.le_succ t)) T).1
      |>.trans_eq (sagStorm_eta_rhs_eq gradf x₀ idx T)

/-- **Weighted STORM variance-reduction error bound (Appendix D, first lemma):**
`∑_{t<T} E[η_t * ‖∇F(x_t) - v_t‖²] ≤ 2*β*∑_{t<T} E[η_t * ‖∇F(x_{t+1}) - z_{t+1}‖²] +`
`2*L²*∑_{t<T} E[(η_t³ / β) * ‖v_t‖²]`. -/
theorem sagStorm_weighted_error_le {Ω H : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    (hn : 0 < n) {L α : ℝ} (hα0 : 0 < α) {f : Fin n → H → ℝ} {gradf : Fin n → H → H}
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (gradf i)) (x₀ : H)
    {idx : ℕ → Ω → Fin n} (hidx_meas : ∀ t, Measurable (idx t)) (hidx_indep : iIndepFun idx P)
    (hidx_law : ∀ t (i : Fin n), P {ω | idx t ω = i} = ENNReal.ofReal (n : ℝ)⁻¹) (T : ℕ) :
    ∑ t ∈ Finset.range T, ∫ ω, sagStormEta (n := n) gradf α x₀ (fun k ↦ idx k ω) t *
        ‖TauCeti.finiteSumGrad gradf (sagStormX (n := n) gradf α x₀ (fun k ↦ idx k ω) t) -
          sagStormV (n := n) gradf α x₀ (fun k ↦ idx k ω) t‖ ^ 2 ∂P ≤
      2 * (n : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, sagStormEta (n := n) gradf α x₀
          (fun k ↦ idx k ω) t * ‖TauCeti.finiteSumGrad gradf (sagStormX (n := n) gradf α x₀
            (fun k ↦ idx k ω) (t + 1)) - sagStormZ (n := n) gradf α x₀ (fun k ↦ idx k ω)
            (t + 1)‖ ^ 2 ∂P +
        2 * L ^ 2 * ∑ t ∈ Finset.range T, ∫ ω, ((sagStormEta (n := n) gradf α x₀ (fun k ↦ idx k ω)
            t) ^ 3 / (n : ℝ)⁻¹) * ‖sagStormV (n := n) gradf α x₀ (fun k ↦ idx k ω) t‖ ^ 2 ∂P := by
  by_cases hx₀ : TauCeti.finiteSumGrad gradf x₀ = 0
  · have hz := fun t ω ↦ sagStorm_eq_of_grad_zero hα0 gradf hx₀ (fun k ↦ idx k ω) t
    rw [sagStorm_sum_eq_zero T (fun t ω ↦ by simp [(hz t ω).2.1]),
      sagStorm_sum_eq_zero T (fun t ω ↦ by simp [(hz t ω).2.1]),
      sagStorm_sum_eq_zero T (fun t ω ↦ by simp [(hz t ω).1, (hz t ω).2.1])]; norm_num
  · exact (sagStorm_weighted_bounds (α := α) hn hsmooth x₀ hidx_meas hidx_indep hidx_law
      (W := fun t seq ↦ sagStormEta gradf α x₀ seq t) (fun _ _ ↦ sagStormEta_nonneg _ _ _ _ _)
      (fun _ _ _ h ↦ sagStormEta_eq_of_lt _ _ _ h)
      (fun t ω ↦ sagStormEta_antitone hα0.le gradf hx₀ (fun k ↦ idx k ω) (Nat.le_succ t)) T).2
      |>.trans_eq (congrArg _ (sagStorm_eta_rhs_eq gradf x₀ idx T))

/-- Combined weighted STORM variance-reduction error bound using Lemma `SAG`:
`∑_{t<T} E[η_t * ‖∇F(x_t) - v_t‖²] ≤ 14 * L² * ∑_{t<T} E[(η_t³ / β) * ‖v_t‖²]`. -/
theorem sagStorm_weighted_error_le_cubic {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) {L α : ℝ} (hα0 : 0 < α) {f : Fin n → H → ℝ}
    {gradf : Fin n → H → H} (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (gradf i))
    (x₀ : H) {idx : ℕ → Ω → Fin n} (hidx_meas : ∀ t, Measurable (idx t))
    (hidx_indep : iIndepFun idx P)
    (hidx_law : ∀ t (i : Fin n), P {ω | idx t ω = i} = ENNReal.ofReal (n : ℝ)⁻¹) (T : ℕ) :
    ∑ t ∈ Finset.range T, ∫ ω, sagStormEta (n := n) gradf α x₀ (fun k ↦ idx k ω) t *
        ‖TauCeti.finiteSumGrad gradf (sagStormX (n := n) gradf α x₀ (fun k ↦ idx k ω) t) -
          sagStormV (n := n) gradf α x₀ (fun k ↦ idx k ω) t‖ ^ 2 ∂P ≤
      14 * L ^ 2 * ∑ t ∈ Finset.range T, ∫ ω, ((sagStormEta (n := n) gradf α x₀ (fun k ↦ idx k ω)
          t) ^ 3 / (n : ℝ)⁻¹) * ‖sagStormV (n := n) gradf α x₀ (fun k ↦ idx k ω) t‖ ^ 2 ∂P :=
  by linarith [sagStorm_weighted_error_le hn hα0 hsmooth x₀ hidx_meas hidx_indep hidx_law T,
    sagStorm_sag_lemma hn hα0 hsmooth x₀ hidx_meas hidx_indep hidx_law T]

/-- **Unweighted STORM variance-reduction error bound (Appendix D):**
`∑_{t<T} E[‖∇F(x_t) - v_t‖²] ≤ 14 * n * L² * ∑_{t<T} E[η_t² * ‖v_t‖²]`. -/
theorem sagStorm_unweighted_error_le {Ω H : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    (hn : 0 < n) {L α : ℝ} {f : Fin n → H → ℝ} {gradf : Fin n → H → H}
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (gradf i)) (x₀ : H)
    {idx : ℕ → Ω → Fin n} (hidx_meas : ∀ t, Measurable (idx t)) (hidx_indep : iIndepFun idx P)
    (hidx_law : ∀ t (i : Fin n), P {ω | idx t ω = i} = ENNReal.ofReal (n : ℝ)⁻¹) (T : ℕ) :
    ∑ t ∈ Finset.range T, ∫ ω, ‖TauCeti.finiteSumGrad gradf
        (sagStormX (n := n) gradf α x₀ (fun k ↦ idx k ω) t) -
        sagStormV (n := n) gradf α x₀ (fun k ↦ idx k ω) t‖ ^ 2 ∂P ≤
      14 * (n : ℝ) * L ^ 2 * ∑ t ∈ Finset.range T, ∫ ω, (sagStormEta (n := n) gradf α x₀
        (fun k ↦ idx k ω) t) ^ 2 * ‖sagStormV (n := n) gradf α x₀ (fun k ↦ idx k ω) t‖ ^ 2 ∂P := by
  have ⟨h1, h2⟩ := sagStorm_weighted_bounds (α := α) hn hsmooth x₀ hidx_meas hidx_indep hidx_law
    (W := fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ zero_le_one) (fun _ _ _ _ ↦ rfl) (fun _ _ ↦ le_rfl) T
  simp only [one_mul] at h1 h2; linarith [h1, h2]

end LemmaSAGAndErrorBounds

end Papers.arxiv_2406_01959
