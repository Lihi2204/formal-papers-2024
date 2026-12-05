module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yichen Zhou, Yanglei Song, Serdar Yüksel,
   "Robustness to Model Approximation, Model Learning From Data, and Sample Complexity in
   Wasserstein Regular MDPs", arXiv:2410.14116 (v1), https://arxiv.org/abs/2410.14116v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.MetricSpace.Polish
public import Papers.arxiv_2410_14116.Defs
public import Papers.arxiv_2410_14116.OptimalityEquations
public import Papers.arxiv_2410_14116.Quantization
public import Papers.arxiv_2410_14116.MarkovConcentration
public import Papers.arxiv_2410_14116.RestartConcentration

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Papers.arxiv_2410_14116.ModelRobustness
import Papers.arxiv_2410_14116.VanishingDiscount
import Papers.arxiv_2410_14116.WassersteinCorollaries

/-!
# Sample Complexity of Empirical Model Learning for Wasserstein-Regular MDPs

Formalizes `ZSYModelApproximation.tex` (`arXiv:2410.14116v1`),
Section 3.2 (lines 1492–1665): expected performance-loss bounds when solving an empirically
estimated finite-state MDP and lifting the resulting policy to the true continuous-state MDP via
piecewise-constant extension I (`extIPolicy`).

## Main declarations

- `Papers.arxiv_2410_14116.supNorm_sub_extICost_emp_le`,
  `Papers.arxiv_2410_14116.kernelFunDist_extIIKernel_emp_le`,
  `Papers.arxiv_2410_14116.discounted_emp_model_loss_le`,
  `Papers.arxiv_2410_14116.average_emp_model_loss_le`:
  deterministic triangle-inequality and robustness bounds comparing `(c, T)` to an empirical
  finite-state model `(cFin, S)` through `(quantizedCost P π c, quantizedKernel P π T)`.
- `Papers.arxiv_2410_14116.thrm_single_trajectory_discounted`:
  Theorem 3.1, single-trajectory discounted-cost bound.
- `Papers.arxiv_2410_14116.thrm_single_trajectory_average`:
  Theorem 3.2, single-trajectory minorized average-cost bound.
- `Papers.arxiv_2410_14116.thrm_independent_transitions_discounted`,
  `Papers.arxiv_2410_14116.thrm_independent_transitions_average`,
  `Papers.arxiv_2410_14116.thrm_independent_transitions_both`:
  Theorem 3.3, restart-simulator (i.i.d. transition)
  discounted-cost and average-cost bounds.

All results are proved under standard Lean axioms.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2410_14116

/-! ### 1. Structural Helpers and Deterministic Empirical-Model Bounds -/

section BasicHelpers

private lemma probMeasure_eq_of_subsingleton {α : Type*} [MeasurableSpace α] [Subsingleton α]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] : μ = ν := by
  ext s _
  rcases Set.eq_empty_or_nonempty s with rfl | ⟨a, ha⟩
  · simp
  · rw [Set.eq_univ_of_forall (s := s) fun b ↦ Subsingleton.elim b a ▸ ha,
      measure_univ, measure_univ]

private lemma subsingleton_admissiblePolicy {X U : Type*} [MeasurableSpace X] [MeasurableSpace U]
    [Subsingleton U] : Subsingleton (AdmissiblePolicy X U) where
  allEq γ₁ γ₂ := by
    ext1
    · exact Kernel.ext fun x ↦ probMeasure_eq_of_subsingleton (γ₁.policy0 x) (γ₂.policy0 x)
    · exact funext fun t ↦ Kernel.ext fun h ↦
        probMeasure_eq_of_subsingleton (γ₁.policySucc t h) (γ₂.policySucc t h)

private lemma supNorm_sub_iInf_eq_zero_of_subsingleton {X ι : Type*} [Subsingleton ι]
    (V : ι → X → ℝ) (γ : ι) : supNorm (fun x ↦ V γ x - ⨅ γ' : ι, V γ' x) = 0 := by
  have : Nonempty ι := ⟨γ⟩
  simp_rw [show ∀ x, V γ x - ⨅ γ' : ι, V γ' x = 0 from fun x ↦ by
    rw [show (fun γ' : ι ↦ V γ' x) = fun _ ↦ V γ x from funext fun γ' ↦ by
      rw [Subsingleton.elim γ' γ], ciInf_const, sub_self], supNorm_zero]

private lemma supNorm_discounted_loss_eq_zero_of_cost_zero {X U : Type*} [MeasurableSpace X]
    [MeasurableSpace U] [Nonempty U] {c : X × U → ℝ} (T : Kernel (X × U) X) [IsMarkovKernel T]
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hc_nn : ∀ p, 0 ≤ c p)
    (hc_bdd : ∃ B : ℝ, ∀ p, |c p| ≤ B) (hc0 : supNorm c = 0) (γ : AdmissiblePolicy X U) :
    supNorm (fun x ↦ discountedValue c T β γ x - optDiscountedValue c T β x) = 0 := by
  have hle : ∀ p, c p ≤ 0 := fun p ↦ (le_abs_self _).trans
    ((abs_le_supNorm_of_bdd hc_bdd p).trans hc0.le)
  simp_rw [show ∀ x, discountedValue c T β γ x - optDiscountedValue c T β x = 0 from fun x ↦ by
    rw [le_antisymm ((discountedValue_le T hβ0 hβ1 γ x hc_nn hle).trans_eq (zero_div _))
        (discountedValue_nonneg T hβ0 γ x hc_nn),
      le_antisymm ((optDiscountedValue_le_div T hβ0 hβ1 x hc_nn hle).trans_eq (zero_div _))
        (optDiscountedValue_nonneg T hβ0 x hc_nn), sub_self], supNorm_zero]

private lemma supNorm_average_loss_eq_zero_of_cost_zero {X U : Type*} [MeasurableSpace X]
    [MeasurableSpace U] [Nonempty U] {c : X × U → ℝ} (T : Kernel (X × U) X) [IsMarkovKernel T]
    (hc_nn : ∀ p, 0 ≤ c p) (hc_bdd : ∃ B : ℝ, ∀ p, |c p| ≤ B) (hc0 : supNorm c = 0)
    (γ : AdmissiblePolicy X U) :
    supNorm (fun x ↦ averageValue c T γ x - optAverageValue c T x) = 0 := by
  have hle : ∀ p, c p ≤ 0 := fun p ↦ (le_abs_self _).trans
    ((abs_le_supNorm_of_bdd hc_bdd p).trans hc0.le)
  simp_rw [show ∀ x, averageValue c T γ x - optAverageValue c T x = 0 from fun x ↦ by
    rw [le_antisymm (averageValue_le T γ x hc_nn hle) (averageValue_nonneg T γ x hc_nn ⟨0, hle⟩),
      le_antisymm (optAverageValue_le_bound T x hc_nn hle)
        (optAverageValue_nonneg T x hc_nn ⟨0, hle⟩), sub_self], supNorm_zero]

private lemma supNorm_average_loss_le_supNorm_cost {X U : Type*} [MeasurableSpace X]
    [MeasurableSpace U] {c : X × U → ℝ} (T : Kernel (X × U) X) [IsMarkovKernel T]
    (hc_nn : ∀ p, 0 ≤ c p) (hc_bdd : ∃ B : ℝ, ∀ p, |c p| ≤ B) (γ : AdmissiblePolicy X U) :
    supNorm (fun x ↦ averageValue c T γ x - optAverageValue c T x) ≤ supNorm c := by
  have hle : ∀ p, c p ≤ supNorm c := fun p ↦ (le_abs_self _).trans (abs_le_supNorm_of_bdd hc_bdd p)
  refine supNorm_le (supNorm_nonneg c) fun x ↦ ?_
  have h1 := optAverageValue_le T γ x hc_nn ⟨supNorm c, hle⟩
  have h2 := optAverageValue_nonneg T x hc_nn ⟨supNorm c, hle⟩
  have h3 := averageValue_le T γ x hc_nn hle
  rw [abs_of_nonneg (sub_nonneg.2 h1)]; linarith

private lemma integrable_comp_finPolicy {Ω U : Type*} [MeasurableSpace Ω] [Finite U]
    [MeasurableSpace U] [DiscreteMeasurableSpace U] {M : ℕ} {P_prob : Measure Ω}
    [IsProbabilityMeasure P_prob] (F : (Fin M → U) → ℝ) {γHat : Ω → Fin M → U}
    (hγ : ∀ i, Measurable (fun ω ↦ γHat ω i)) : Integrable (fun ω ↦ F (γHat ω)) P_prob := by
  classical
  have : Fintype U := Fintype.ofFinite U
  have hmeas : Measurable (fun ω ↦ F (γHat ω)) := fun s _ ↦ by
    rw [show (fun ω ↦ F (γHat ω)) ⁻¹' s = ⋃ g ∈ Finset.univ.filter (fun g : Fin M → U ↦ F g ∈ s),
        ⋂ i : Fin M, (fun ω ↦ γHat ω i) ⁻¹' {g i} by
      ext ω; simp only [Set.mem_preimage, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ,
        true_and, Set.mem_iInter, Set.mem_singleton_iff]
      exact ⟨fun h ↦ ⟨γHat ω, h, fun _ ↦ rfl⟩, fun ⟨g, hg, heq⟩ ↦ (funext heq : γHat ω = g) ▸ hg⟩]
    exact Finset.measurableSet_biUnion _ fun g _ ↦
      MeasurableSet.iInter fun i ↦ hγ i (MeasurableSet.singleton (g i))
  obtain ⟨B, hB⟩ := (Set.finite_range fun g : Fin M → U ↦ |F g|).bddAbove
  exact .of_bound hmeas.aestronglyMeasurable B
    (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using hB ⟨γHat ω, rfl⟩)

private lemma integrable_of_bdd_meas {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Measurable f) (hbdd : ∃ B : ℝ, ∀ ω, |f ω| ≤ B) :
    Integrable f μ :=
  let ⟨B, hB⟩ := hbdd
  .of_bound hf.aestronglyMeasurable B (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using hB ω)

private lemma bddBelow_bellman_range {X U : Type*} [MeasurableSpace X] [MeasurableSpace U]
    {c : X × U → ℝ} {T : Kernel (X × U) X} [IsMarkovKernel T] {β : ℝ} (hβ0 : 0 ≤ β)
    (hc_bdd : ∃ B : ℝ, ∀ p, |c p| ≤ B) {v : X → ℝ} (hv : Measurable v)
    (hv_bdd : ∃ B : ℝ, ∀ y, |v y| ≤ B) (x : X) :
    BddBelow (Set.range fun u : U ↦ c (x, u) + β * ∫ y, v y ∂(T (x, u))) := by
  obtain ⟨Mc, hMc⟩ := hc_bdd; obtain ⟨Mv, hMv⟩ := hv_bdd
  refine ⟨-(max Mc 0 + β * max Mv 0), forall_mem_range.2 fun u ↦ ?_⟩
  have h1 : |c (x, u)| ≤ max Mc 0 := (hMc (x, u)).trans (le_max_left _ _)
  have h2 : |∫ y, v y ∂(T (x, u))| ≤ max Mv 0 :=
    calc |∫ y, v y ∂(T (x, u))|
      _ ≤ ∫ y, |v y| ∂(T (x, u)) := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm v
      _ ≤ ∫ _, max Mv 0 ∂(T (x, u)) :=
          integral_mono (integrable_of_bdd_meas hv ⟨Mv, hMv⟩).abs (integrable_const _)
            fun y ↦ (hMv y).trans (le_max_left _ _)
      _ = max Mv 0 := by simp
  have h3 : |β * ∫ y, v y ∂(T (x, u))| ≤ β * max Mv 0 := by
    rw [abs_mul, abs_of_nonneg hβ0]; exact mul_le_mul_of_nonneg_left h2 hβ0
  linarith [(abs_le.1 h1).1, (abs_le.1 h3).1]

private lemma mul_exp_neg_le {A C X K a : ℝ} (hC : 0 < C) (hAC : A ≤ C) (hX : 0 ≤ X) (hK : 0 < K)
    (hKC : K⁻¹ ≤ C) (ha : 0 ≤ a) : A * X * Real.exp (-K * a) ≤ C * X * Real.exp (-C⁻¹ * a) :=
  mul_le_mul (mul_le_mul_of_nonneg_right hAC hX)
    (Real.exp_le_exp.mpr (by have : C⁻¹ ≤ K := (inv_le_comm₀ hC hK).2 hKC; nlinarith))
    (Real.exp_pos _).le (mul_nonneg hC.le hX)

private lemma iidCostEst_nonneg {Ω X U : Type*} [MeasurableSpace X] {M N₀ : ℕ}
    (P : StatePartition X M) {c : X × U → ℝ} (hc : ∀ z, 0 ≤ c z)
    (Xsim : Fin N₀ → Fin M → U → Ω → X) (ω : Ω) (p : Fin M × U) :
    0 ≤ iidCostEst P c Xsim ω p :=
  (iidCostEst_def P c Xsim ω p).symm ▸
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N₀)) (Finset.sum_nonneg fun _ _ ↦ hc _)

private lemma integral_const_add_scaled_add {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {c₀ a₁ a₂ : ℝ} {f₁ f₂ : Ω → ℝ}
    (hf₁ : Integrable f₁ μ) (hf₂ : Integrable f₂ μ) :
    ∫ ω, (c₀ + a₁ * f₁ ω + a₂ * f₂ ω) ∂μ = c₀ + a₁ * (∫ ω, f₁ ω ∂μ) + a₂ * (∫ ω, f₂ ω ∂μ) := by
  have h1 : Integrable (fun ω ↦ c₀ + a₁ * f₁ ω) μ := (integrable_const c₀).add (hf₁.const_mul a₁)
  rw [integral_add h1 (hf₂.const_mul a₂), integral_add (integrable_const c₀) (hf₁.const_mul a₁),
    integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul]

/-- Measurability of the restart-simulator minorization failure event `badMinorEventIID`. -/
theorem measurableSet_badMinorEventIID {Ω X U : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [Countable U] [MeasurableSpace U] {M N₀ : ℕ} (P : StatePartition X M) (π : Measure X)
    (T : Kernel (X × U) X) {Ysim : Fin N₀ → Fin M → U → Ω → X}
    (hY : ∀ k i u, Measurable (Ysim k i u)) :
    MeasurableSet (badMinorEventIID P π T Ysim) := by
  classical
  have hm : ∀ i u j, Measurable (fun ω ↦ iidTransProb P Ysim ω i u j) := fun i u j ↦ by
    rw [funext fun ω ↦ iidTransProb_def P Ysim ω i u j]
    exact measurable_const.mul (Finset.measurable_sum _ fun k _ ↦
      Measurable.ite (hY k i u (P.bins_measurable j)) measurable_const measurable_const)
  rw [show badMinorEventIID P π T Ysim = ⋃ (i : Fin M) (j : Fin M) (u : U),
    {ω | iidTransProb P Ysim ω i u j < (1 / 2 : ℝ) * (quantizedKernel P π T (i, u)).real {j}} by
    ext ω; simp [mem_badMinorEventIID]]
  exact MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun u ↦
    measurableSet_lt (hm i u j) measurable_const

end BasicHelpers

section DeterministicBounds
variable {X U : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- **Cost triangle bound for empirical models**:
`‖c - extICost P cFin‖_∞ ≤ Lc * δ_M + ‖cFin - quantizedCost P π c‖_∞`. -/
theorem supNorm_sub_extICost_emp_le {M : ℕ} (P : StatePartition X M) {π : Measure X}
    [IsFiniteMeasure π] {c : X × U → ℝ} {Lc : ℝ≥0}
    (hLip_c : ∀ u : U, LipschitzWith Lc (fun x ↦ c (x, u))) (hc_bdd : ∃ B : ℝ, ∀ p, |c p| ≤ B)
    (hbdd : ∀ i, Bornology.IsBounded (P.bins i)) (hπ : ∀ i, 0 < π (P.bins i))
    (cFin : Fin M × U → ℝ) (hcFin_bdd : ∃ B : ℝ, ∀ q, |cFin q| ≤ B) :
    supNorm (fun p : X × U ↦ c p - extICost P cFin p) ≤
      (Lc : ℝ) * P.quantizationError +
        supNorm (fun q : Fin M × U ↦ cFin q - quantizedCost P π c q) := by
  obtain ⟨Bc, hBc⟩ := hc_bdd; obtain ⟨Bf, hBf⟩ := hcFin_bdd
  have hq : ∀ q, |quantizedCost P π c q| ≤ max 0 Bc := fun q ↦
    abs_quantizedCost_le P hπ (le_max_left 0 Bc) (fun p ↦ (hBc p).trans (le_max_right 0 Bc)) q
  have h1 : BddAbove (Set.range fun p : X × U ↦ |c p - extICost P (quantizedCost P π c) p|) :=
    ⟨Bc + max 0 Bc, forall_mem_range.2 fun p ↦ (abs_sub _ _).trans
      (add_le_add (hBc p) (by rw [extICost_apply]; exact hq _))⟩
  have h2 : BddAbove (Set.range fun p : X × U ↦
      |extICost P (quantizedCost P π c) p - extICost P cFin p|) :=
    ⟨max 0 Bc + Bf, forall_mem_range.2 fun p ↦ (abs_sub _ _).trans
      (add_le_add (by rw [extICost_apply]; exact hq _) (by rw [extICost_apply]; exact hBf _))⟩
  have htri := supNorm_sub_le_add h1 h2
  rw [supNorm_extICost_sub_eq, supNorm_sub_comm (quantizedCost P π c) cFin] at htri
  exact htri.trans (add_le_add_left
    (supNorm_sub_extICost_le P hLip_c (fun u ↦ (hLip_c u).continuous.measurable) ⟨Bc, hBc⟩ hbdd hπ)
    _)

variable [SecondCountableTopology X] [StandardBorelSpace X] [MeasurableSpace U]

/-- **Kernel triangle bound for empirical models**: for any bounded measurable `Lv`-Lipschitz test
function `v : X → ℝ`,
`d_v(T, extIIKernel P S) ≤ Lv * (1 + LT) * δ_M + d_{v ∘ P.reps}(S, quantizedKernel P π T)`. -/
theorem kernelFunDist_extIIKernel_emp_le {M : ℕ} (P : StatePartition X M) {π : Measure X}
    [IsFiniteMeasure π] {T : Kernel (X × U) X} [IsMarkovKernel T] {LT Lv : ℝ≥0}
    (hLip_T : ∀ u : U, ∀ x y : X,
      TauCeti.wassersteinEDist 1 (T (x, u)) (T (y, u)) ≤ (LT : ℝ≥0∞) * edist x y)
    (hbdd : ∀ i, Bornology.IsBounded (P.bins i)) (hπ : ∀ i, 0 < π (P.bins i))
    {v : X → ℝ} (hv_meas : Measurable v) (hv_bdd : ∃ B : ℝ, ∀ y, |v y| ≤ B)
    (hv_lip : LipschitzWith Lv v) (S : Kernel (Fin M × U) (Fin M)) [IsMarkovKernel S] :
    kernelFunDist v T (extIIKernel P S) ≤
      (Lv : ℝ) * (1 + (LT : ℝ)) * P.quantizationError +
        kernelFunDist (v ∘ P.reps) S (quantizedKernel P π T) := by
  have : IsMarkovKernel (quantizedKernel P π T) := isMarkovKernel_quantizedKernel P T hπ
  obtain ⟨Bv, hBv⟩ := hv_bdd
  have hbdd_pair : ∀ (K₁ K₂ : Kernel (X × U) X) [IsMarkovKernel K₁] [IsMarkovKernel K₂],
      BddAbove (Set.range fun p : X × U ↦ |∫ y, v y ∂(K₁ p) - ∫ y, v y ∂(K₂ p)|) :=
    fun K₁ K₂ _ _ ↦ ⟨2 * Bv, forall_mem_range.2 fun p ↦ (abs_sub _ _).trans <| by
      have hi : ∀ (K : Kernel (X × U) X) [IsMarkovKernel K], |∫ y, v y ∂(K p)| ≤ Bv :=
        fun K _ ↦ abs_integral_le_integral_abs.trans
          ((integral_mono (integrable_of_bdd_meas hv_meas ⟨Bv, hBv⟩).abs (integrable_const Bv)
            hBv).trans_eq (by simp))
      linarith [hi K₁, hi K₂]⟩
  have htri := kernelFunDist_triangle (f := v) (T := T)
    (R := extIIKernel P (quantizedKernel P π T)) (S := extIIKernel P S)
    (hbdd_pair _ _) (hbdd_pair _ _)
  have hW := kernelWassersteinEDist_extIIKernel_quantized_le P hLip_T hbdd hπ
  have htop : (1 + (LT : ℝ≥0∞)) * ENNReal.ofReal P.quantizationError ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.coe_ne_top⟩)
      ENNReal.ofReal_ne_top
  have hfirst : kernelFunDist v T (extIIKernel P (quantizedKernel P π T)) ≤
      (Lv : ℝ) * (1 + (LT : ℝ)) * P.quantizationError := by
    rw [kernelFunDist_symm]
    have hkr := kernelFunDist_le_mul_wassersteinEDist_toReal hv_lip
      (fun _ ↦ integrable_of_bdd_meas hv_meas ⟨Bv, hBv⟩)
      (fun _ ↦ integrable_of_bdd_meas hv_meas ⟨Bv, hBv⟩) (ne_top_of_le_ne_top htop hW)
    have htoReal : (kernelWassersteinEDist (extIIKernel P (quantizedKernel P π T)) T).toReal ≤
        (1 + (LT : ℝ)) * P.quantizationError := by
      have h1 := ENNReal.toReal_mono htop hW
      rwa [ENNReal.toReal_mul, ENNReal.toReal_add ENNReal.one_ne_top ENNReal.coe_ne_top,
        ENNReal.toReal_one, ENNReal.coe_toReal,
        ENNReal.toReal_ofReal P.quantizationError_nonneg] at h1
    exact (hkr.trans (mul_le_mul_of_nonneg_left htoReal Lv.coe_nonneg)).trans_eq (by ring)
  rw [kernelFunDist_extIIKernel_eq P (quantizedKernel P π T) S v hv_meas,
    kernelFunDist_symm (v ∘ P.reps)] at htri
  exact htri.trans (add_le_add_left hfirst _)

/-- **Deterministic discounted performance-loss bound for an empirical finite-state model**. -/
theorem discounted_emp_model_loss_le [Finite U] [Nonempty U] [TopologicalSpace U] [PolishSpace U]
    [CompactSpace U] [BorelSpace U] [DiscreteMeasurableSpace U] [OpensMeasurableSpace (X × U)]
    {M : ℕ} (P : StatePartition X M) {π : Measure X} [IsFiniteMeasure π]
    {c : X × U → ℝ} {T : Kernel (X × U) X} [IsMarkovKernel T] {β : ℝ} {Lc LT : ℝ≥0}
    (hW : WassersteinRegular c T β Lc LT) (hbdd : ∀ i, Bornology.IsBounded (P.bins i))
    (hπ : ∀ i, 0 < π (P.bins i)) {cFin : Fin M × U → ℝ} {S : Kernel (Fin M × U) (Fin M)}
    [IsMarkovKernel S] (hcFin_nn : ∀ q, 0 ≤ cFin q) (hcFin_bdd : ∃ B : ℝ, ∀ q, |cFin q| ≤ B)
    {γFin : Fin M → U}
    (hopt : ∀ i : Fin M,
      discountedValue cFin S β (stationaryPolicy γFin (measurable_of_finite γFin)) i =
        optDiscountedValue cFin S β i) :
    supNorm (fun x ↦ discountedValue c T β
        (stationaryPolicy (extIPolicy P γFin) (measurable_extIPolicy P γFin)) x -
      optDiscountedValue c T β x) ≤
      ((2 / (1 - β) ^ 2) * (Lc : ℝ) +
        (2 * β / (1 - β) ^ 2) * ((Lc : ℝ) / (1 - β * (LT : ℝ))) * (1 + (LT : ℝ))) *
        P.quantizationError +
      (2 / (1 - β) ^ 2) * supNorm (fun q : Fin M × U ↦ cFin q - quantizedCost P π c q) +
      (2 * β / (1 - β) ^ 2) *
        kernelFunDist (optDiscountedValue c T β ∘ P.reps) S (quantizedKernel P π T) := by
  have hMDP_fin : BoundedMeasurableMDP cFin S :=
    ⟨inferInstance, hcFin_nn, hcFin_bdd, measurable_of_finite cFin⟩
  have hMDP_ext := hMDP_fin.extII P
  obtain ⟨-, hv_bdd, hv_fix, -⟩ :=
    dcoe_boundedMeasurable_fintype hMDP_fin hW.beta_pos.le hW.beta_lt_one
  set vFin := optDiscountedValue cFin S β
  obtain ⟨Bv, hBv⟩ := (Set.finite_range fun i : Fin M ↦ |vFin i|).bddAbove
  obtain ⟨hstat_eq, hopt_eq⟩ := optDiscountedValue_eq_of_bellman_eq (extIIKernel P S)
    hW.beta_pos.le hW.beta_lt_one hMDP_ext.cost_measurable hMDP_ext.cost_bdd
    ((measurable_of_finite vFin).comp P.measurable_binIndex) ⟨Bv, fun x ↦ hBv ⟨P.binIndex x, rfl⟩⟩
    (measurable_extIPolicy P γFin)
    (fun x u ↦ by
      dsimp only [Function.comp_apply]
      rw [extICost_apply, integral_comp_binIndex_extIIKernel, hv_fix (P.binIndex x),
        bellmanOp_apply]
      exact ciInf_le (bddBelow_bellman_range hW.beta_pos.le hMDP_fin.cost_bdd
        (measurable_of_finite vFin) hv_bdd (P.binIndex x)) u)
    (fun x ↦ by
      dsimp only [Function.comp_apply]
      rw [extICost_apply, extIPolicy_apply, integral_comp_binIndex_extIIKernel]
      have hfun : discountedValue cFin S β (stationaryPolicy γFin (measurable_of_finite γFin)) =
          vFin := funext hopt
      simpa only [hfun] using discountedValue_stationary_bellman cFin S hW.beta_pos.le
        hW.beta_lt_one (measurable_of_finite γFin) (P.binIndex x) hMDP_fin.cost_measurable
        hMDP_fin.cost_bdd)
  have hrob := discounted_robust_one_fintype hW.toBasicRegularity.toBoundedMeasurableMDP hMDP_ext
    hW.beta_pos.le hW.beta_lt_one (measurable_extIPolicy P γFin)
    fun x ↦ (hstat_eq x).trans (hopt_eq x).symm
  have hc_err := supNorm_sub_extICost_emp_le P hW.cost_lipschitz_x hW.cost_bdd hbdd hπ cFin
    hcFin_bdd
  obtain ⟨hcont_v, hbdd_v, -⟩ :=
    dcoe_basicRegularity hW.toBasicRegularity hW.beta_pos.le hW.beta_lt_one
  have hK_err : kernelFunDist (optDiscountedValue c T β) T (extIIKernel P S) ≤
      ((Lc : ℝ) / (1 - β * (LT : ℝ))) * (1 + (LT : ℝ)) * P.quantizationError +
        kernelFunDist (optDiscountedValue c T β ∘ P.reps) S (quantizedKernel P π T) :=
    kernelFunDist_extIIKernel_emp_le P hW.kernel_lipschitz_x hbdd hπ
      hcont_v.measurable hbdd_v (lipschitzWith_optDiscountedValue hW) S
  have ha₁ : 0 ≤ 2 / (1 - β) ^ 2 := div_nonneg (by norm_num) (sq_nonneg _)
  have ha₂ : 0 ≤ 2 * β / (1 - β) ^ 2 :=
    div_nonneg (mul_nonneg (by norm_num) hW.beta_pos.le) (sq_nonneg _)
  exact (hrob.trans (add_le_add (mul_le_mul_of_nonneg_left hc_err ha₁)
    (mul_le_mul_of_nonneg_left hK_err ha₂))).trans_eq (by ring)

/-- **Deterministic average-cost performance-loss bound for an empirical finite-state model**. -/
theorem average_emp_model_loss_le [Finite U] [Nonempty U] [TopologicalSpace U] [CompactSpace U]
    [DiscreteMeasurableSpace U] [OpensMeasurableSpace (X × U)]
    {M : ℕ} (P : StatePartition X M) {π : Measure X} [IsFiniteMeasure π]
    {c : X × U → ℝ} {T : Kernel (X × U) X} [IsMarkovKernel T] {ρ : Measure X} {ε : ℝ}
    {Lc LT : ℝ≥0} (hAW : AverageWassersteinRegular c T Lc LT) (hmin : Minorization T ρ ε)
    (hbdd : ∀ i, Bornology.IsBounded (P.bins i)) (hπ : ∀ i, 0 < π (P.bins i))
    {cFin : Fin M × U → ℝ} {S : Kernel (Fin M × U) (Fin M)} [IsMarkovKernel S]
    (hcFin_nn : ∀ q, 0 ≤ cFin q) (hcFin_bdd : ∃ B : ℝ, ∀ q, |cFin q| ≤ B)
    (hmin_S : Minorization (extIIKernel P S) (quantizedMinorant P ρ) (ε / 2))
    {γFin : Fin M → U}
    (hacoe_fin : ∃ (gFin : ℝ) (hFin : Fin M → ℝ),
      (∀ (i : Fin M) (u : U), gFin + hFin i ≤ cFin (i, u) + ∫ j, hFin j ∂(S (i, u))) ∧
      (∀ i : Fin M, gFin + hFin i = cFin (i, γFin i) + ∫ j, hFin j ∂(S (i, γFin i)))) :
    supNorm (fun x ↦ averageValue c T
        (stationaryPolicy (extIPolicy P γFin) (measurable_extIPolicy P γFin)) x -
      optAverageValue c T x) ≤
      ((4 / ε) * ((Lc : ℝ) + ((Lc : ℝ) / (1 - (LT : ℝ))) * (1 + (LT : ℝ))) +
        2 * ((Lc : ℝ) / (1 - (LT : ℝ)))) * P.quantizationError +
      (4 / ε) * supNorm (fun q : Fin M × U ↦ cFin q - quantizedCost P π c q) +
      (4 / ε) *
        kernelFunDist (minorRelValue c T ρ (ε / 2) ∘ P.reps) S (quantizedKernel P π T) := by
  have : IsProbabilityMeasure ρ := hmin.rho_prob
  have hMDP_fin : BoundedMeasurableMDP cFin S :=
    ⟨inferInstance, hcFin_nn, hcFin_bdd, measurable_of_finite cFin⟩
  have hMDP_ext := hMDP_fin.extII P
  have hmin_half : Minorization T ρ (ε / 2) :=
    hmin.mono (half_pos hmin.eps_pos) (by linarith [hmin.eps_pos])
  obtain ⟨gFin, hFin, hle_fin, heq_fin⟩ := hacoe_fin
  obtain ⟨Bh, hBh⟩ := (Set.finite_range fun i : Fin M ↦ |hFin i|).bddAbove
  have hh_m : Measurable (hFin ∘ P.binIndex) :=
    (measurable_of_finite hFin).comp P.measurable_binIndex
  have hh_b : ∃ B : ℝ, ∀ x : X, |(hFin ∘ P.binIndex) x| ≤ B :=
    ⟨Bh, fun x ↦ hBh ⟨P.binIndex x, rfl⟩⟩
  obtain ⟨hm_ext, hb_ext, -, -, hacoe_ext, -, γ_ext, _, hγ_ext_att, -⟩ :=
    minoracoe_boundedMeasurable_fintype hMDP_ext hmin_S
  set cExt := extICost P cFin; set SExt := extIIKernel P S; set τM := quantizedMinorant P ρ
  set hExt := minorRelValue cExt SExt τM (ε / 2); set gExt := (ε / 2) * ∫ y, hExt y ∂τM
  have hatt_lift : ∀ x, gFin + (hFin ∘ P.binIndex) x =
      cExt (x, extIPolicy P γFin x) +
        ∫ y, (hFin ∘ P.binIndex) y ∂(SExt (x, extIPolicy P γFin x)) := fun x ↦ by
    dsimp only [Function.comp_apply, cExt, SExt]
    rw [extICost_apply, extIPolicy_apply, integral_comp_binIndex_extIIKernel]
    exact heq_fin (P.binIndex x)
  obtain ⟨hg_eq, hdiff_const⟩ := acoe_sub_const_of_minorization hmin_S hm_ext hb_ext hh_m hh_b
    (fun x u ↦ by
      rw [hacoe_ext x]; simpa only [one_mul] using ciInf_le
        (bddBelow_bellman_range zero_le_one hMDP_ext.cost_bdd hm_ext hb_ext x) u)
    (fun x u ↦ by
      dsimp only [Function.comp_apply, cExt, SExt]
      rw [extICost_apply, integral_comp_binIndex_extIIKernel]; exact hle_fin (P.binIndex x) u)
    (fun x ↦ ⟨γ_ext x, hγ_ext_att x⟩) (fun x ↦ ⟨extIPolicy P γFin x, hatt_lift x⟩)
  set C₀ : ℝ := ∫ y, (hExt y - (hFin ∘ P.binIndex) y) ∂τM
  have hγ_acoe : ∀ x, gExt + hExt x =
      cExt (x, extIPolicy P γFin x) + ∫ y, hExt y ∂(SExt (x, extIPolicy P γFin x)) := fun x ↦ by
    have hint : ∫ y, hExt y ∂(SExt (x, extIPolicy P γFin x)) =
        ∫ y, (hFin ∘ P.binIndex) y ∂(SExt (x, extIPolicy P γFin x)) + C₀ := by
      conv_lhs => rw [show hExt = fun y ↦ (hFin ∘ P.binIndex) y + C₀ from
        funext fun y ↦ by linarith [hdiff_const y]]
      rw [integral_add (integrable_of_bdd_meas hh_m hh_b) (integrable_const C₀)]; simp
    rw [hg_eq, hint]; linarith [hdiff_const x, hatt_lift x]
  have hrob := (upperbound3acoe_mixed_fintype hAW.toBasicRegularity hMDP_ext hmin_half hmin_S
    (measurable_extIPolicy P γFin) hγ_acoe).1
  rw [show 2 / (ε / 2) = 4 / ε by field_simp [hmin.eps_pos.ne']; ring] at hrob
  have hc_err := supNorm_sub_extICost_emp_le P hAW.cost_lipschitz_x hAW.cost_bdd hbdd hπ cFin
    hcFin_bdd
  obtain ⟨hcont_h, hbdd_h, -⟩ :=
    minorRelValue_isFixedPt_of_basicRegularity hAW.toBasicRegularity hmin_half
  have hlip_h := lipschitzWith_minorRelValue hAW hmin_half
  have hK_err : kernelFunDist (minorRelValue c T ρ (ε / 2)) T (extIIKernel P S) ≤
      ((Lc : ℝ) / (1 - (LT : ℝ))) * (1 + (LT : ℝ)) * P.quantizationError +
        kernelFunDist (minorRelValue c T ρ (ε / 2) ∘ P.reps) S (quantizedKernel P π T) :=
    kernelFunDist_extIIKernel_emp_le P hAW.kernel_lipschitz_x hbdd hπ
      hcont_h.measurable hbdd_h hlip_h S
  have hW_minor := wassersteinEDist_quantizedMinorant_le P ρ hbdd
  have hΔ_err : minorMeasureDelta c T ρ τM (ε / 2) ≤
      ((Lc : ℝ) / (1 - (LT : ℝ))) * P.quantizationError := by
    have h1 := minorMeasureDelta_le_mul_wassersteinEDist hlip_h hcont_h.measurable hbdd_h
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hW_minor)
    have h2 : (TauCeti.wassersteinEDist 1 ρ τM).toReal ≤ P.quantizationError := by
      have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hW_minor
      rwa [ENNReal.toReal_ofReal P.quantizationError_nonneg] at h
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (NNReal.coe_nonneg _))
  exact (hrob.trans (add_le_add (mul_le_mul_of_nonneg_left (add_le_add hc_err hK_err)
    (by have := hmin.eps_pos; positivity))
    (mul_le_mul_of_nonneg_left hΔ_err (by norm_num)))).trans_eq (by ring)

end DeterministicBounds

private lemma abs_optDiscountedValue_reps_le {X U : Type*} [MeasurableSpace X] [Nonempty U]
    [MeasurableSpace U] {M : ℕ} (P : StatePartition X M) {c : X × U → ℝ}
    {T : Kernel (X × U) X} [IsMarkovKernel T] {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hc_nn : ∀ p, 0 ≤ c p) (hc_bdd : ∃ B : ℝ, ∀ p, |c p| ≤ B) (j : Fin M) :
    |(optDiscountedValue c T β ∘ P.reps) j| ≤ supNorm c / (1 - β) := by
  dsimp only [Function.comp_apply]
  rw [abs_of_nonneg (optDiscountedValue_nonneg T hβ0 _ hc_nn)]
  exact optDiscountedValue_le_div T hβ0 hβ1 _ hc_nn
    fun p ↦ (le_abs_self _).trans (abs_le_supNorm_of_bdd hc_bdd p)

private lemma abs_minorRelValue_half_reps_le {X U : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [Nonempty U] [TopologicalSpace U] [CompactSpace U]
    [MeasurableSpace U] {M : ℕ} (P : StatePartition X M) {c : X × U → ℝ}
    {T : Kernel (X × U) X} [IsMarkovKernel T] {ρ : Measure X} {ε : ℝ}
    (hreg : BasicRegularity c T) (hmin : Minorization T ρ ε) (j : Fin M) :
    |(minorRelValue c T ρ (ε / 2) ∘ P.reps) j| ≤ 2 * supNorm c / ε := by
  have hε0 : 0 < ε := hmin.eps_pos
  obtain ⟨-, hbdd_h, -⟩ :=
    minorRelValue_isFixedPt_of_basicRegularity hreg (hmin.mono (half_pos hε0) (by linarith))
  exact (abs_le_supNorm_of_bdd hbdd_h (P.reps j)).trans
    ((supNorm_minorRelValue_le hreg hmin (half_pos hε0) (by linarith)).trans_eq
      (by field_simp [hε0.ne']))

section ExpectationBridges
variable {Ω X U : Type*} [MeasurableSpace Ω] [PseudoMetricSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] [SecondCountableTopology X] [StandardBorelSpace X]
  [Fintype U] [Nonempty U] [TopologicalSpace U] [CompactSpace U]
  [MeasurableSpace U] [DiscreteMeasurableSpace U] [OpensMeasurableSpace (X × U)]
  {P_prob : Measure Ω} [IsProbabilityMeasure P_prob]

private lemma discounted_emp_expectation_le [PolishSpace U] [BorelSpace U]
    {M : ℕ} (P : StatePartition X M) (hM : 0 < M) {π : Measure X} [IsFiniteMeasure π]
    {c : X × U → ℝ} {T : Kernel (X × U) X} [IsMarkovKernel T] {β : ℝ} {Lc LT : ℝ≥0}
    (hW : WassersteinRegular c T β Lc LT) (hbdd : ∀ i, Bornology.IsBounded (P.bins i))
    (hπ : ∀ i, 0 < π (P.bins i)) {cEst : Ω → Fin M × U → ℝ}
    {SEst : Ω → Kernel (Fin M × U) (Fin M)} (hS_markov : ∀ ω, IsMarkovKernel (SEst ω))
    (hcEst_nn : ∀ ω q, 0 ≤ cEst ω q) (hcEst_bdd : ∀ ω, ∃ B : ℝ, ∀ q, |cEst ω q| ≤ B)
    {γHat : Ω → Fin M → U} (hγHat_meas : ∀ i, Measurable (fun ω ↦ γHat ω i))
    (hγHat_opt : ∀ ω (i : Fin M),
      have : IsMarkovKernel (SEst ω) := hS_markov ω
      discountedValue (cEst ω) (SEst ω) β
          (stationaryPolicy (γHat ω) (measurable_of_finite (γHat ω))) i =
        optDiscountedValue (cEst ω) (SEst ω) β i)
    {R : ℝ} (hR_nn : 0 ≤ R)
    (hmain : 2 ≤ M * Fintype.card U → 0 < supNorm c → ∃ B_cost B_kern : ℝ,
      (Integrable (fun ω ↦ supNorm (fun q ↦ cEst ω q - quantizedCost P π c q)) P_prob ∧
        ∫ ω, supNorm (fun q ↦ cEst ω q - quantizedCost P π c q) ∂P_prob ≤ B_cost) ∧
      (Integrable (fun ω ↦ kernelFunDist (optDiscountedValue c T β ∘ P.reps) (SEst ω)
          (quantizedKernel P π T)) P_prob ∧
        ∫ ω, kernelFunDist (optDiscountedValue c T β ∘ P.reps) (SEst ω)
          (quantizedKernel P π T) ∂P_prob ≤ B_kern) ∧
      ((2 / (1 - β) ^ 2) * (Lc : ℝ) +
        (2 * β / (1 - β) ^ 2) * ((Lc : ℝ) / (1 - β * (LT : ℝ))) * (1 + (LT : ℝ))) *
        P.quantizationError +
      (2 / (1 - β) ^ 2) * B_cost + (2 * β / (1 - β) ^ 2) * B_kern ≤ R) :
    Integrable (fun ω ↦ supNorm (fun x ↦ discountedValue c T β
        (stationaryPolicy (extIPolicy P (γHat ω)) (measurable_extIPolicy P (γHat ω))) x -
      optDiscountedValue c T β x)) P_prob ∧
    ∫ ω, supNorm (fun x ↦ discountedValue c T β
        (stationaryPolicy (extIPolicy P (γHat ω)) (measurable_extIPolicy P (γHat ω))) x -
      optDiscountedValue c T β x) ∂P_prob ≤ R := by
  have hF_int := integrable_comp_finPolicy (P_prob := P_prob)
    (fun g : Fin M → U ↦ supNorm (fun x ↦ discountedValue c T β
      (stationaryPolicy (extIPolicy P g) (measurable_extIPolicy P g)) x -
      optDiscountedValue c T β x)) hγHat_meas
  refine ⟨hF_int, ?_⟩
  rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt (Fintype.card_pos (α := U))) with hU1 | hU2
  · have : Subsingleton U := Fintype.card_le_one_iff_subsingleton.mp hU1.symm.le
    have : Subsingleton (AdmissiblePolicy X U) := subsingleton_admissiblePolicy
    simp_rw [optDiscountedValue_def,
      supNorm_sub_iInf_eq_zero_of_subsingleton (discountedValue c T β), integral_zero]
    exact hR_nn
  · rcases (supNorm_nonneg c).eq_or_lt with hc0 | hc_pos
    · simp_rw [supNorm_discounted_loss_eq_zero_of_cost_zero T hW.beta_pos.le hW.beta_lt_one
        hW.cost_nonneg hW.cost_bdd hc0.symm, integral_zero]; exact hR_nn
    · obtain ⟨B_cost, B_kern, hcost, hkern, hleR⟩ := hmain (by nlinarith) hc_pos
      let a₁ : ℝ := 2 / (1 - β) ^ 2; let a₂ : ℝ := 2 * β / (1 - β) ^ 2
      let c₀ : ℝ := (a₁ * (Lc : ℝ) + a₂ * ((Lc : ℝ) / (1 - β * (LT : ℝ))) * (1 + (LT : ℝ))) *
        P.quantizationError
      have ha₁ : 0 ≤ a₁ := div_nonneg (by norm_num) (sq_nonneg _)
      have ha₂ : 0 ≤ a₂ := div_nonneg (mul_nonneg (by norm_num) hW.beta_pos.le) (sq_nonneg _)
      have hG_int : Integrable (fun ω ↦ c₀ + a₁ * supNorm (fun q ↦ cEst ω q - quantizedCost P π c q)
          + a₂ * kernelFunDist (optDiscountedValue c T β ∘ P.reps) (SEst ω)
            (quantizedKernel P π T)) P_prob :=
        ((integrable_const c₀).add (hcost.1.const_mul a₁)).add (hkern.1.const_mul a₂)
      have h1 := (integral_mono hF_int hG_int fun ω ↦ by
        have : IsMarkovKernel (SEst ω) := hS_markov ω
        exact discounted_emp_model_loss_le P hW hbdd hπ (hcEst_nn ω) (hcEst_bdd ω)
          (hγHat_opt ω)).trans_eq (integral_const_add_scaled_add hcost.1 hkern.1)
      exact (h1.trans (add_le_add (add_le_add_right (mul_le_mul_of_nonneg_left hcost.2 ha₁) _)
        (mul_le_mul_of_nonneg_left hkern.2 ha₂))).trans hleR

private lemma average_emp_expectation_le {M : ℕ} (P : StatePartition X M) (hM : 0 < M)
    {π : Measure X} [IsFiniteMeasure π] {c : X × U → ℝ} {T : Kernel (X × U) X} [IsMarkovKernel T]
    {ρ : Measure X} {ε : ℝ} {Lc LT : ℝ≥0}
    (hAW : AverageWassersteinRegular c T Lc LT) (hmin : Minorization T ρ ε)
    (hbdd : ∀ i, Bornology.IsBounded (P.bins i)) (hπ : ∀ i, 0 < π (P.bins i))
    {E : Set Ω} (hE_meas : MeasurableSet E)
    {cEst : Ω → Fin M × U → ℝ} {SEst : Ω → Kernel (Fin M × U) (Fin M)}
    (hS_markov : ∀ ω, IsMarkovKernel (SEst ω))
    (hcEst_nn : ∀ ω q, 0 ≤ cEst ω q) (hcEst_bdd : ∀ ω, ∃ B : ℝ, ∀ q, |cEst ω q| ≤ B)
    (hmin_good : ∀ ω, ω ∉ E → Minorization (extIIKernel P (SEst ω)) (quantizedMinorant P ρ) (ε / 2))
    {γHat : Ω → Fin M → U} (hγHat_meas : ∀ i, Measurable (fun ω ↦ γHat ω i))
    (hγHat_acoe : ∀ ω, ω ∉ E → ∃ (g_ω : ℝ) (h_ω : Fin M → ℝ),
      (∀ (i : Fin M) (u : U), g_ω + h_ω i ≤ cEst ω (i, u) + ∫ j, h_ω j ∂(SEst ω (i, u))) ∧
      (∀ i : Fin M, g_ω + h_ω i = cEst ω (i, γHat ω i) + ∫ j, h_ω j ∂(SEst ω (i, γHat ω i))))
    {R : ℝ} (hR_nn : 0 ≤ R)
    (hmain : 2 ≤ M * Fintype.card U → 0 < supNorm c → ∃ B_cost B_kern : ℝ,
      (Integrable (fun ω ↦ supNorm (fun q ↦ cEst ω q - quantizedCost P π c q)) P_prob ∧
        ∫ ω, supNorm (fun q ↦ cEst ω q - quantizedCost P π c q) ∂P_prob ≤ B_cost) ∧
      (Integrable (fun ω ↦ kernelFunDist (minorRelValue c T ρ (ε / 2) ∘ P.reps) (SEst ω)
          (quantizedKernel P π T)) P_prob ∧
        ∫ ω, kernelFunDist (minorRelValue c T ρ (ε / 2) ∘ P.reps) (SEst ω)
          (quantizedKernel P π T) ∂P_prob ≤ B_kern) ∧
      ((4 / ε) * ((Lc : ℝ) + ((Lc : ℝ) / (1 - (LT : ℝ))) * (1 + (LT : ℝ))) +
        2 * ((Lc : ℝ) / (1 - (LT : ℝ)))) * P.quantizationError +
      (4 / ε) * B_cost + (4 / ε) * B_kern + supNorm c * P_prob.real E ≤ R) :
    Integrable (fun ω ↦ supNorm (fun x ↦ averageValue c T
        (stationaryPolicy (extIPolicy P (γHat ω)) (measurable_extIPolicy P (γHat ω))) x -
      optAverageValue c T x)) P_prob ∧
    ∫ ω, supNorm (fun x ↦ averageValue c T
        (stationaryPolicy (extIPolicy P (γHat ω)) (measurable_extIPolicy P (γHat ω))) x -
      optAverageValue c T x) ∂P_prob ≤ R := by
  have hF_int := integrable_comp_finPolicy (P_prob := P_prob)
    (fun g : Fin M → U ↦ supNorm (fun x ↦ averageValue c T
      (stationaryPolicy (extIPolicy P g) (measurable_extIPolicy P g)) x -
      optAverageValue c T x)) hγHat_meas
  refine ⟨hF_int, ?_⟩
  rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt (Fintype.card_pos (α := U))) with hU1 | hU2
  · have : Subsingleton U := Fintype.card_le_one_iff_subsingleton.mp hU1.symm.le
    have : Subsingleton (AdmissiblePolicy X U) := subsingleton_admissiblePolicy
    simp_rw [optAverageValue_def,
      supNorm_sub_iInf_eq_zero_of_subsingleton (averageValue c T), integral_zero]
    exact hR_nn
  · rcases (supNorm_nonneg c).eq_or_lt with hc0 | hc_pos
    · simp_rw [supNorm_average_loss_eq_zero_of_cost_zero T hAW.cost_nonneg hAW.cost_bdd hc0.symm,
        integral_zero]; exact hR_nn
    · obtain ⟨B_cost, B_kern, hcost, hkern, hleR⟩ := hmain (by nlinarith) hc_pos
      have hε0 : 0 < ε := hmin.eps_pos; have h1LT : 0 < 1 - (LT : ℝ) := sub_pos.2 hAW.LT_lt_one
      let a : ℝ := 4 / ε
      let c₀ : ℝ := (a * ((Lc : ℝ) + ((Lc : ℝ) / (1 - (LT : ℝ))) * (1 + (LT : ℝ))) +
        2 * ((Lc : ℝ) / (1 - (LT : ℝ)))) * P.quantizationError
      have ha : 0 ≤ a := by positivity
      have hbad : ∫ ω in E, supNorm (fun x ↦ averageValue c T
          (stationaryPolicy (extIPolicy P (γHat ω)) (measurable_extIPolicy P (γHat ω))) x -
          optAverageValue c T x) ∂P_prob ≤ supNorm c * P_prob.real E := by
        have h1 := setIntegral_mono_on hF_int.integrableOn (integrable_const _).integrableOn
          hE_meas fun ω _ ↦ supNorm_average_loss_le_supNorm_cost T hAW.cost_nonneg hAW.cost_bdd _
        rwa [setIntegral_const, smul_eq_mul, mul_comm] at h1
      let G : Ω → ℝ := fun ω ↦ c₀ + a * supNorm (fun q ↦ cEst ω q - quantizedCost P π c q) +
        a * kernelFunDist (minorRelValue c T ρ (ε / 2) ∘ P.reps) (SEst ω) (quantizedKernel P π T)
      have hG_int : Integrable G P_prob :=
        ((integrable_const c₀).add (hcost.1.const_mul a)).add (hkern.1.const_mul a)
      have hG_nn : ∀ ω, 0 ≤ G ω := fun ω ↦ by
        have hc₀_nn : 0 ≤ c₀ := mul_nonneg (add_nonneg (mul_nonneg ha (add_nonneg Lc.coe_nonneg
          (mul_nonneg (div_nonneg Lc.coe_nonneg h1LT.le) (by positivity))))
          (mul_nonneg (by norm_num) (div_nonneg Lc.coe_nonneg h1LT.le))) P.quantizationError_nonneg
        exact add_nonneg (add_nonneg hc₀_nn (mul_nonneg ha (supNorm_nonneg _)))
          (mul_nonneg ha (kernelFunDist_nonneg _ _ _))
      have hgood : ∫ ω in Eᶜ, supNorm (fun x ↦ averageValue c T
          (stationaryPolicy (extIPolicy P (γHat ω)) (measurable_extIPolicy P (γHat ω))) x -
          optAverageValue c T x) ∂P_prob ≤ c₀ + a * B_cost + a * B_kern := by
        have h1 := ((setIntegral_mono_on hF_int.integrableOn hG_int.integrableOn hE_meas.compl
          fun ω hω ↦ by
            have : IsMarkovKernel (SEst ω) := hS_markov ω
            exact average_emp_model_loss_le P hAW hmin hbdd hπ (hcEst_nn ω) (hcEst_bdd ω)
              (hmin_good ω hω) (hγHat_acoe ω hω)).trans
          (setIntegral_le_integral hG_int (ae_of_all _ hG_nn))).trans_eq
          (integral_const_add_scaled_add hcost.1 hkern.1)
        exact h1.trans (add_le_add (add_le_add_right (mul_le_mul_of_nonneg_left hcost.2 ha) _)
          (mul_le_mul_of_nonneg_left hkern.2 ha))
      rw [← integral_add_compl hE_meas hF_int]; linarith

end ExpectationBridges

/-! ### 2. Theorems 3.1, 3.2, and 3.3: Sample Complexity of Empirical Model Learning -/

section MainTheorems
variable {Ω X U : Type*} [MeasurableSpace Ω] [PseudoMetricSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] [SecondCountableTopology X] [StandardBorelSpace X]
  [Fintype U] [Nonempty U] [TopologicalSpace U] [CompactSpace U]
  [MeasurableSpace U] [DiscreteMeasurableSpace U] [OpensMeasurableSpace (X × U)]
  {P_prob : Measure Ω} [IsProbabilityMeasure P_prob]
  {c : X × U → ℝ} {T : Kernel (X × U) X} [IsMarkovKernel T]

/-- **Theorem 3.1**: expected discounted-cost performance-loss
bound for single-trajectory empirical model learning. The constant `C > 0` depends only on
`C₀, c₀, Lc, LT, β, supNorm c` and is independent of `P`, `M`, `N`, `π`, `φ`, `(Xseq, Useq)`,
and `γHat`. -/
theorem thrm_single_trajectory_discounted [PolishSpace U] [BorelSpace U]
    {β : ℝ} {Lc LT : ℝ≥0} (hW : WassersteinRegular c T β Lc LT) (c₀ C₀ : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {M : ℕ} (P : StatePartition X M), 0 < M →
        (∀ i, Bornology.IsBounded (P.bins i)) →
        ∀ {π : Measure X} {φ : U → ℝ} {Xseq : ℕ → Ω → X} {Useq : ℕ → Ω → U} {N : ℕ}, 1 ≤ N →
          MarkovLearningAssump P_prob T π φ Xseq Useq P c₀ C₀ →
          ∀ (γHat : Ω → Fin M → U), (∀ i, Measurable (fun ω ↦ γHat ω i)) →
          (∀ ω (i : Fin M),
            discountedValue (empCostEst P c Xseq Useq N ω) (empKernelEst P Xseq Useq N ω) β
                (stationaryPolicy (γHat ω) (measurable_of_finite (γHat ω))) i =
              optDiscountedValue (empCostEst P c Xseq Useq N ω)
                (empKernelEst P Xseq Useq N ω) β i) →
          Integrable (fun ω ↦ supNorm (fun x ↦ discountedValue c T β
              (stationaryPolicy (extIPolicy P (γHat ω)) (measurable_extIPolicy P (γHat ω))) x -
            optDiscountedValue c T β x)) P_prob ∧
          ∫ ω, supNorm (fun x ↦ discountedValue c T β
              (stationaryPolicy (extIPolicy P (γHat ω)) (measurable_extIPolicy P (γHat ω))) x -
            optDiscountedValue c T β x) ∂P_prob ≤
            C * (P.quantizationError + (kappaPi P π φ)⁻¹ *
              Real.sqrt (Real.log ((M : ℝ) * (Fintype.card U : ℝ)) / (N : ℝ))) +
            C * (M : ℝ) * (Fintype.card U : ℝ) *
              Real.exp (-C⁻¹ * kappaPi P π φ ^ 2 * (N : ℝ)) := by
  have h1β : 0 < 1 - β := sub_pos.2 hW.beta_lt_one
  let a₁ : ℝ := 2 / (1 - β) ^ 2; let a₂ : ℝ := 2 * β / (1 - β) ^ 2
  let A_δ : ℝ := a₁ * (Lc : ℝ) + a₂ * ((Lc : ℝ) / (1 - β * (LT : ℝ))) * (1 + (LT : ℝ))
  let A_stat : ℝ := (a₁ * 24 + a₂ * 48 / (1 - β)) * Real.sqrt ((1 + 2 * C₀) / c₀) * supNorm c
  let A_exp : ℝ := (a₁ + a₂ / (1 - β)) * 2 * C₀ * supNorm c
  let C : ℝ := max 1 (max A_δ (max A_stat (max A_exp (c₀ / 4)⁻¹)))
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C, hC_pos, fun {M} P hM hbdd {π} {φ} {Xseq} {Useq} {N} hN hassump γHat hγHat_meas
      hγHat_opt ↦ ?_⟩
  have : IsProbabilityMeasure π := hassump.pi_prob
  have hκ_pos : 0 < kappaPi P π φ := kappaPi_pos P hM hassump.pi_bins_pos hassump.phi_pos
  have hc₀ : 0 < c₀ := hassump.c0_pos
  refine discounted_emp_expectation_le P hM hW hbdd hassump.pi_bins_pos (fun _ ↦ inferInstance)
    (fun ω ↦ empCostEst_nonneg P hW.cost_nonneg Xseq Useq N ω)
    (fun ω ↦ ⟨supNorm c, abs_empCostEst_le P (supNorm_nonneg c)
      (fun p ↦ abs_le_supNorm_of_bdd hW.cost_bdd p) Xseq Useq N ω⟩)
    hγHat_meas hγHat_opt (add_nonneg (mul_nonneg hC_pos.le (add_nonneg P.quantizationError_nonneg
      (mul_nonneg (inv_nonneg.2 hκ_pos.le) (Real.sqrt_nonneg _)))) (by positivity))
    fun hcard hc_pos ↦ ⟨_, _,
      lemma_markov_con_cost_of_two_le P hassump hW.cost_continuous.measurable
        hW.cost_nonneg hW.cost_bdd hM hcard hN,
      lemma_markov_con_kernel P hassump (div_pos hc_pos h1β)
        (abs_optDiscountedValue_reps_le P hW.beta_pos.le hW.beta_lt_one hW.cost_nonneg hW.cost_bdd)
        hM hN, ?_⟩
  have ht1 := mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _) : A_δ ≤ C)
    P.quantizationError_nonneg
  have ht2 := mul_le_mul_of_nonneg_right
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)) : A_stat ≤ C)
    (mul_nonneg (inv_nonneg.2 hκ_pos.le)
      (Real.sqrt_nonneg (Real.log ((M : ℝ) * (Fintype.card U : ℝ)) / (N : ℝ))))
  have ht3 := mul_exp_neg_le hC_pos
    (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))) : A_exp ≤ C)
    (by positivity : 0 ≤ (M : ℝ) * (Fintype.card U : ℝ)) (by positivity : 0 < c₀ / 4)
    (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_right _ _))))
    (mul_nonneg (sq_nonneg (kappaPi P π φ)) (Nat.cast_nonneg N))
  rw [show -C⁻¹ * kappaPi P π φ ^ 2 * (N : ℝ) = -C⁻¹ * (kappaPi P π φ ^ 2 * (N : ℝ)) by ring,
    show -(c₀ / 4) * kappaPi P π φ ^ 2 * (N : ℝ) = -(c₀ / 4) * (kappaPi P π φ ^ 2 * (N : ℝ)) by
      ring]
  refine le_trans (le_of_eq (show _ = A_δ * P.quantizationError + A_stat * ((kappaPi P π φ)⁻¹ *
      Real.sqrt (Real.log ((M : ℝ) * (Fintype.card U : ℝ)) / (N : ℝ))) +
      A_exp * ((M : ℝ) * (Fintype.card U : ℝ)) *
        Real.exp (-(c₀ / 4) * (kappaPi P π φ ^ 2 * (N : ℝ))) by
    dsimp only [A_δ, A_stat, A_exp, a₁, a₂]; ring)) ?_
  linarith

/-- **Theorem 3.2**: expected average-cost performance-loss bound under
minorization for single-trajectory empirical model learning. The constant `C > 0` depends only on
`C₀, c₀, Lc, LT, supNorm c, ε` and is independent of `P`, `M`, `N`, `π`, `φ`, `(Xseq, Useq)`,
and `γHat`. -/
theorem thrm_single_trajectory_average {ρ : Measure X} {ε : ℝ} {Lc LT : ℝ≥0}
    (hAW : AverageWassersteinRegular c T Lc LT) (hmin : Minorization T ρ ε) (c₀ C₀ : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {M : ℕ} (P : StatePartition X M), 0 < M →
        (∀ i, Bornology.IsBounded (P.bins i)) →
        ∀ {π : Measure X} {φ : U → ℝ} {Xseq : ℕ → Ω → X} {Useq : ℕ → Ω → U} {N : ℕ}, 1 ≤ N →
          MarkovLearningAssump P_prob T π φ Xseq Useq P c₀ C₀ →
          ∀ (γHat : Ω → Fin M → U), (∀ i, Measurable (fun ω ↦ γHat ω i)) →
          (∀ ω, ω ∉ badMinorEvent P π T Xseq Useq N →
            ∃ (g_ω : ℝ) (h_ω : Fin M → ℝ),
              (∀ (i : Fin M) (u : U), g_ω + h_ω i ≤
                empCostEst P c Xseq Useq N ω (i, u) +
                  ∫ j, h_ω j ∂(empKernelEst P Xseq Useq N ω (i, u))) ∧
              (∀ i : Fin M, g_ω + h_ω i =
                empCostEst P c Xseq Useq N ω (i, γHat ω i) +
                  ∫ j, h_ω j ∂(empKernelEst P Xseq Useq N ω (i, γHat ω i)))) →
          Integrable (fun ω ↦ supNorm (fun x ↦ averageValue c T
              (stationaryPolicy (extIPolicy P (γHat ω)) (measurable_extIPolicy P (γHat ω))) x -
            optAverageValue c T x)) P_prob ∧
          ∫ ω, supNorm (fun x ↦ averageValue c T
              (stationaryPolicy (extIPolicy P (γHat ω)) (measurable_extIPolicy P (γHat ω))) x -
            optAverageValue c T x) ∂P_prob ≤
            C * (P.quantizationError + (kappaPi P π φ)⁻¹ *
              Real.sqrt (Real.log ((M : ℝ) * (Fintype.card U : ℝ)) / (N : ℝ))) +
            C * (M : ℝ) * (Fintype.card U : ℝ) *
              Real.exp (-C⁻¹ * kappaPi P π φ ^ 2 * (N : ℝ)) +
            C * (M : ℝ) ^ 2 * (Fintype.card U : ℝ) *
              Real.exp (-C⁻¹ * kappaPi P π φ ^ 2 * kappaT P π T ^ 2 * (N : ℝ)) := by
  have hε0 : 0 < ε := hmin.eps_pos
  let a : ℝ := 4 / ε
  let A_δ : ℝ := a * ((Lc : ℝ) + ((Lc : ℝ) / (1 - (LT : ℝ))) * (1 + (LT : ℝ))) +
    2 * ((Lc : ℝ) / (1 - (LT : ℝ)))
  let A_stat : ℝ := a * (24 + 96 / ε) * Real.sqrt ((1 + 2 * C₀) / c₀) * supNorm c
  let A_exp1 : ℝ := a * (1 + 2 / ε) * 2 * C₀ * supNorm c
  let A_exp2 : ℝ := 6 * C₀ * supNorm c
  let C : ℝ := max 1 (max A_δ (max A_stat (max A_exp1 (max A_exp2 (c₀ / 64)⁻¹))))
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C, hC_pos, fun {M} P hM hbdd {π} {φ} {Xseq} {Useq} {N} hN hassump γHat hγHat_meas
      hγHat_acoe ↦ ?_⟩
  have : IsProbabilityMeasure π := hassump.pi_prob
  have hκ_pos : 0 < kappaPi P π φ := kappaPi_pos P hM hassump.pi_bins_pos hassump.phi_pos
  have hc₀ : 0 < c₀ := hassump.c0_pos
  refine average_emp_expectation_le P hM hAW hmin hbdd hassump.pi_bins_pos
    (measurableSet_badMinorEvent P hassump.Xseq_meas hassump.Useq_meas N π T)
    (fun _ ↦ inferInstance) (fun ω ↦ empCostEst_nonneg P hAW.cost_nonneg Xseq Useq N ω)
    (fun ω ↦ ⟨supNorm c, abs_empCostEst_le P (supNorm_nonneg c)
      (fun p ↦ abs_le_supNorm_of_bdd hAW.cost_bdd p) Xseq Useq N ω⟩)
    (fun ω hω ↦ minorization_extIIKernel_empKernelEst P Xseq Useq N hmin hassump.pi_bins_pos hω)
    hγHat_meas hγHat_acoe
    (add_nonneg (add_nonneg (mul_nonneg hC_pos.le (add_nonneg P.quantizationError_nonneg
      (mul_nonneg (inv_nonneg.2 hκ_pos.le) (Real.sqrt_nonneg _)))) (by positivity)) (by positivity))
    fun hcard hc_pos ↦ ⟨_, _,
      lemma_markov_con_cost_of_two_le P hassump hAW.cost_continuous.measurable
        hAW.cost_nonneg hAW.cost_bdd hM hcard hN,
      lemma_markov_con_kernel P hassump (by positivity : 0 < 2 * supNorm c / ε)
        (abs_minorRelValue_half_reps_le P hAW.toBasicRegularity hmin) hM hN, ?_⟩
  have hbad : supNorm c * P_prob.real (badMinorEvent P π T Xseq Useq N) ≤
      A_exp2 * ((M : ℝ) ^ 2 * (Fintype.card U : ℝ)) *
        Real.exp (-(c₀ / 64) * (kappaPi P π φ ^ 2 * kappaT P π T ^ 2 * (N : ℝ))) := by
    have h1 := mul_le_mul_of_nonneg_left (lemma_markov_con_badMinorEvent P hassump hM hN) hc_pos.le
    rw [show -(c₀ / 4) * kappaPi P π φ ^ 2 * kappaT P π T ^ 2 * (N : ℝ) / 16 =
      -(c₀ / 64) * (kappaPi P π φ ^ 2 * kappaT P π T ^ 2 * (N : ℝ)) by ring] at h1
    exact h1.trans_eq (by dsimp only [A_exp2]; ring)
  have hK2 : (c₀ / 64)⁻¹ ≤ C := le_max_of_le_right <| le_max_of_le_right <|
    le_max_of_le_right <| le_max_of_le_right <| le_max_right _ _
  have hK1 : (c₀ / 4)⁻¹ ≤ C :=
    ((inv_le_inv₀ (by positivity) (by positivity)).2 (by linarith : c₀ / 64 ≤ c₀ / 4)).trans hK2
  have ht1 := mul_le_mul_of_nonneg_right
    (le_max_of_le_right (le_max_left _ _) : A_δ ≤ C) P.quantizationError_nonneg
  have ht2 := mul_le_mul_of_nonneg_right
    (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)) : A_stat ≤ C)
    (mul_nonneg (inv_nonneg.2 hκ_pos.le)
      (Real.sqrt_nonneg (Real.log ((M : ℝ) * (Fintype.card U : ℝ)) / (N : ℝ))))
  have ht3 := mul_exp_neg_le hC_pos
    (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))) : A_exp1 ≤ C)
    (by positivity : 0 ≤ (M : ℝ) * (Fintype.card U : ℝ)) (by positivity : 0 < c₀ / 4) hK1
    (mul_nonneg (sq_nonneg (kappaPi P π φ)) (Nat.cast_nonneg N))
  have ht4 := mul_exp_neg_le hC_pos
    (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
      (le_max_of_le_right (le_max_left _ _)))) : A_exp2 ≤ C)
    (by positivity : 0 ≤ (M : ℝ) ^ 2 * (Fintype.card U : ℝ)) (by positivity : 0 < c₀ / 64) hK2
    (mul_nonneg (mul_nonneg (sq_nonneg (kappaPi P π φ)) (sq_nonneg (kappaT P π T)))
      (Nat.cast_nonneg N))
  rw [show -C⁻¹ * kappaPi P π φ ^ 2 * (N : ℝ) = -C⁻¹ * (kappaPi P π φ ^ 2 * (N : ℝ)) by ring,
    show -(c₀ / 4) * kappaPi P π φ ^ 2 * (N : ℝ) = -(c₀ / 4) * (kappaPi P π φ ^ 2 * (N : ℝ)) by
      ring,
    show -C⁻¹ * kappaPi P π φ ^ 2 * kappaT P π T ^ 2 * (N : ℝ) =
      -C⁻¹ * (kappaPi P π φ ^ 2 * kappaT P π T ^ 2 * (N : ℝ)) by ring]
  refine (add_le_add (le_of_eq (show _ = A_δ * P.quantizationError +
      A_stat * ((kappaPi P π φ)⁻¹ *
        Real.sqrt (Real.log ((M : ℝ) * (Fintype.card U : ℝ)) / (N : ℝ))) +
      A_exp1 * ((M : ℝ) * (Fintype.card U : ℝ)) *
        Real.exp (-(c₀ / 4) * (kappaPi P π φ ^ 2 * (N : ℝ))) by
    dsimp only [A_δ, A_stat, A_exp1, a]; ring)) hbad).trans ?_
  linarith

/-- **Theorem 3.3 (`\label{thm:independent_transitions_both}`, discounted part)**: expected
discounted-cost performance-loss bound under independently generated transitions (Algorithm 2).
The constant `C > 0` depends only on `Lc, LT, supNorm c, β` and is independent of `P`, `M`, `N₀`,
`π`, `(Xsim, Ysim)`, and `γHat`. -/
theorem thrm_independent_transitions_discounted [PolishSpace U] [BorelSpace U]
    {β : ℝ} {Lc LT : ℝ≥0} (hW : WassersteinRegular c T β Lc LT) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {M : ℕ} (P : StatePartition X M), 0 < M →
        (∀ i, Bornology.IsBounded (P.bins i)) →
        ∀ {π : Measure X} {N₀ : ℕ} (hN₀ : 1 ≤ N₀)
          {Xsim Ysim : Fin N₀ → Fin M → U → Ω → X},
          IIDTransitionSample P_prob T π P Xsim Ysim →
          ∀ (γHat : Ω → Fin M → U), (∀ i, Measurable (fun ω ↦ γHat ω i)) →
          (∀ ω (i : Fin M),
            have : IsMarkovKernel (iidKernelEst P Ysim ω) :=
              isMarkovKernel_iidKernelEst P Ysim hN₀ ω
            discountedValue (iidCostEst P c Xsim ω) (iidKernelEst P Ysim ω) β
                (stationaryPolicy (γHat ω) (measurable_of_finite (γHat ω))) i =
              optDiscountedValue (iidCostEst P c Xsim ω) (iidKernelEst P Ysim ω) β i) →
          Integrable (fun ω ↦ supNorm (fun x ↦ discountedValue c T β
              (stationaryPolicy (extIPolicy P (γHat ω)) (measurable_extIPolicy P (γHat ω))) x -
            optDiscountedValue c T β x)) P_prob ∧
          ∫ ω, supNorm (fun x ↦ discountedValue c T β
              (stationaryPolicy (extIPolicy P (γHat ω)) (measurable_extIPolicy P (γHat ω))) x -
            optDiscountedValue c T β x) ∂P_prob ≤
            C * (P.quantizationError +
              Real.sqrt (Real.log ((M : ℝ) * (Fintype.card U : ℝ)) / (N₀ : ℝ))) := by
  have h1β : 0 < 1 - β := sub_pos.2 hW.beta_lt_one
  let a₁ : ℝ := 2 / (1 - β) ^ 2; let a₂ : ℝ := 2 * β / (1 - β) ^ 2
  let A_δ : ℝ := a₁ * (Lc : ℝ) + a₂ * ((Lc : ℝ) / (1 - β * (LT : ℝ))) * (1 + (LT : ℝ))
  let A_stat : ℝ := (a₁ * 6 + a₂ * 12 / (1 - β)) * Real.sqrt (3 / 2) * supNorm c
  let C : ℝ := max 1 (max A_δ A_stat)
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C, hC_pos, fun {M} P hM hbdd {π} {N₀} hN₀ {Xsim} {Ysim} hs γHat hγHat_meas
      hγHat_opt ↦ ?_⟩
  have : IsProbabilityMeasure π := hs.pi_prob
  refine discounted_emp_expectation_le P hM hW hbdd hs.pi_bins_pos
    (isMarkovKernel_iidKernelEst P Ysim hN₀) (fun ω ↦ iidCostEst_nonneg P hW.cost_nonneg Xsim ω)
    (fun ω ↦ ⟨supNorm c, abs_iidCostEst_le P
      (fun p ↦ abs_le_supNorm_of_bdd hW.cost_bdd p) Xsim hN₀ ω⟩)
    hγHat_meas hγHat_opt
    (mul_nonneg hC_pos.le (add_nonneg P.quantizationError_nonneg (Real.sqrt_nonneg _)))
    fun hcard hc_pos ↦ ⟨_, _,
      iid_con_cost_of_two_le P hs hW.cost_continuous.measurable hW.cost_nonneg hW.cost_bdd
        hM hcard hN₀,
      iid_con_kernel P hs (div_pos hc_pos h1β)
        (abs_optDiscountedValue_reps_le P hW.beta_pos.le hW.beta_lt_one hW.cost_nonneg hW.cost_bdd)
        hM hN₀, ?_⟩
  have ht1 := mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _) : A_δ ≤ C)
    P.quantizationError_nonneg
  have ht2 := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _) : A_stat ≤ C)
    (Real.sqrt_nonneg (Real.log ((M : ℝ) * (Fintype.card U : ℝ)) / (N₀ : ℝ)))
  refine le_trans (le_of_eq (show _ = A_δ * P.quantizationError +
      A_stat * Real.sqrt (Real.log ((M : ℝ) * (Fintype.card U : ℝ)) / (N₀ : ℝ)) by
    dsimp only [A_δ, A_stat, a₁, a₂]; ring)) ?_
  linarith

/-- **Theorem 3.3 (`\label{thm:independent_transitions_both}`, average-cost part)**: expected
average-cost performance-loss bound under minorization and independently generated transitions
(Algorithm 2). The constant `C > 0` depends only on `Lc, LT, supNorm c, ε` and is independent of
`P`, `M`, `N₀`, `π`, `(Xsim, Ysim)`, and `γHat`. -/
theorem thrm_independent_transitions_average {ρ : Measure X} {ε : ℝ} {Lc LT : ℝ≥0}
    (hAW : AverageWassersteinRegular c T Lc LT) (hmin : Minorization T ρ ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {M : ℕ} (P : StatePartition X M), 0 < M →
        (∀ i, Bornology.IsBounded (P.bins i)) →
        ∀ {π : Measure X} {N₀ : ℕ}, 1 ≤ N₀ →
          ∀ {Xsim Ysim : Fin N₀ → Fin M → U → Ω → X},
            IIDTransitionSample P_prob T π P Xsim Ysim →
            ∀ (γHat : Ω → Fin M → U), (∀ i, Measurable (fun ω ↦ γHat ω i)) →
            (∀ ω, ω ∉ badMinorEventIID P π T Ysim →
              ∃ (g_ω : ℝ) (h_ω : Fin M → ℝ),
                (∀ (i : Fin M) (u : U), g_ω + h_ω i ≤
                  iidCostEst P c Xsim ω (i, u) + ∫ j, h_ω j ∂(iidKernelEst P Ysim ω (i, u))) ∧
                (∀ i : Fin M, g_ω + h_ω i =
                  iidCostEst P c Xsim ω (i, γHat ω i) +
                    ∫ j, h_ω j ∂(iidKernelEst P Ysim ω (i, γHat ω i)))) →
            Integrable (fun ω ↦ supNorm (fun x ↦ averageValue c T
                (stationaryPolicy (extIPolicy P (γHat ω)) (measurable_extIPolicy P (γHat ω))) x -
              optAverageValue c T x)) P_prob ∧
            ∫ ω, supNorm (fun x ↦ averageValue c T
                (stationaryPolicy (extIPolicy P (γHat ω)) (measurable_extIPolicy P (γHat ω))) x -
              optAverageValue c T x) ∂P_prob ≤
              C * (P.quantizationError +
                Real.sqrt (Real.log ((M : ℝ) * (Fintype.card U : ℝ)) / (N₀ : ℝ))) +
              C * (M : ℝ) ^ 2 * (Fintype.card U : ℝ) *
                Real.exp (-C⁻¹ * kappaT P π T * (N₀ : ℝ)) := by
  have hε0 : 0 < ε := hmin.eps_pos
  let a : ℝ := 4 / ε
  let A_δ : ℝ := a * ((Lc : ℝ) + ((Lc : ℝ) / (1 - (LT : ℝ))) * (1 + (LT : ℝ))) +
    2 * ((Lc : ℝ) / (1 - (LT : ℝ)))
  let A_stat : ℝ := a * (6 + 24 / ε) * Real.sqrt (3 / 2) * supNorm c
  let C : ℝ := max ((3 / 28 : ℝ)⁻¹) (max A_δ (max A_stat (supNorm c)))
  have hC_pos : 0 < C := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  refine ⟨C, hC_pos, fun {M} P hM hbdd {π} {N₀} hN₀ {Xsim} {Ysim} hs γHat hγHat_meas
      hγHat_acoe ↦ ?_⟩
  have : IsProbabilityMeasure π := hs.pi_prob
  refine average_emp_expectation_le P hM hAW hmin hbdd hs.pi_bins_pos
    (measurableSet_badMinorEventIID P π T hs.Ysim_meas)
    (isMarkovKernel_iidKernelEst P Ysim hN₀) (fun ω ↦ iidCostEst_nonneg P hAW.cost_nonneg Xsim ω)
    (fun ω ↦ ⟨supNorm c, abs_iidCostEst_le P
      (fun p ↦ abs_le_supNorm_of_bdd hAW.cost_bdd p) Xsim hN₀ ω⟩)
    (fun ω hω ↦ minorization_extIIKernel_iidKernelEst P Ysim hmin hs.pi_bins_pos hω)
    hγHat_meas hγHat_acoe
    (add_nonneg (mul_nonneg hC_pos.le (add_nonneg P.quantizationError_nonneg (Real.sqrt_nonneg _)))
      (by positivity))
    fun hcard hc_pos ↦ ⟨_, _,
      iid_con_cost_of_two_le P hs hAW.cost_continuous.measurable hAW.cost_nonneg hAW.cost_bdd
        hM hcard hN₀,
      iid_con_kernel P hs (by positivity : 0 < 2 * supNorm c / ε)
        (abs_minorRelValue_half_reps_le P hAW.toBasicRegularity hmin) hM hN₀, ?_⟩
  have hbad : supNorm c * P_prob.real (badMinorEventIID P π T Ysim) ≤
      supNorm c * ((M : ℝ) ^ 2 * (Fintype.card U : ℝ)) *
        Real.exp (-(3 / 28 : ℝ) * (kappaT P π T * (N₀ : ℝ))) := by
    have h1 := mul_le_mul_of_nonneg_left (iid_con_badMinorEvent P hs hM hN₀) hc_pos.le
    rw [show -(3 / 28 : ℝ) * kappaT P π T * (N₀ : ℝ) =
      -(3 / 28 : ℝ) * (kappaT P π T * (N₀ : ℝ)) by ring] at h1
    exact h1.trans_eq (by ring)
  have ht1 : A_δ * P.quantizationError ≤ C * P.quantizationError :=
    mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_left _ _)) P.quantizationError_nonneg
  have ht2 : A_stat * Real.sqrt (Real.log ((M : ℝ) * (Fintype.card U : ℝ)) / (N₀ : ℝ)) ≤
      C * Real.sqrt (Real.log ((M : ℝ) * (Fintype.card U : ℝ)) / (N₀ : ℝ)) :=
    mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
      (Real.sqrt_nonneg _)
  have ht3 := mul_exp_neg_le hC_pos
    (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)) : supNorm c ≤ C)
    (by positivity : 0 ≤ (M : ℝ) ^ 2 * (Fintype.card U : ℝ))
    (by norm_num : (0 : ℝ) < 3 / 28) (le_max_left _ _)
    (mul_nonneg (kappaT_pos P T hM hs.pi_bins_pos).le (Nat.cast_nonneg N₀))
  rw [show -C⁻¹ * kappaT P π T * (N₀ : ℝ) = -C⁻¹ * (kappaT P π T * (N₀ : ℝ)) by ring]
  refine (add_le_add (le_of_eq (show _ = A_δ * P.quantizationError +
      A_stat * Real.sqrt (Real.log ((M : ℝ) * (Fintype.card U : ℝ)) / (N₀ : ℝ)) by
    dsimp only [A_δ, A_stat, a]; ring)) hbad).trans ?_
  linarith

/-- **Theorem 3.3 (`\label{thm:independent_transitions_both}`, combined)**: simultaneously packages
both the discounted-cost and average-cost expected performance-loss bounds for restart-simulator
(i.i.d. transition) empirical model learning. -/
theorem thrm_independent_transitions_both [PolishSpace U] [BorelSpace U]
    {ρ : Measure X} {ε β : ℝ} {Lc LT : ℝ≥0}
    (hAW : AverageWassersteinRegular c T Lc LT) (hmin : Minorization T ρ ε)
    (hβ0 : 0 < β) (hβ1 : β < 1) :
    (∃ C : ℝ, 0 < C ∧
      ∀ {M : ℕ} (P : StatePartition X M), 0 < M →
        (∀ i, Bornology.IsBounded (P.bins i)) →
        ∀ {π : Measure X} {N₀ : ℕ} (hN₀ : 1 ≤ N₀)
          {Xsim Ysim : Fin N₀ → Fin M → U → Ω → X},
          IIDTransitionSample P_prob T π P Xsim Ysim →
          ∀ (γHat : Ω → Fin M → U), (∀ i, Measurable (fun ω ↦ γHat ω i)) →
          (∀ ω (i : Fin M),
            have : IsMarkovKernel (iidKernelEst P Ysim ω) :=
              isMarkovKernel_iidKernelEst P Ysim hN₀ ω
            discountedValue (iidCostEst P c Xsim ω) (iidKernelEst P Ysim ω) β
                (stationaryPolicy (γHat ω) (measurable_of_finite (γHat ω))) i =
              optDiscountedValue (iidCostEst P c Xsim ω) (iidKernelEst P Ysim ω) β i) →
          Integrable (fun ω ↦ supNorm (fun x ↦ discountedValue c T β
              (stationaryPolicy (extIPolicy P (γHat ω)) (measurable_extIPolicy P (γHat ω))) x -
            optDiscountedValue c T β x)) P_prob ∧
          ∫ ω, supNorm (fun x ↦ discountedValue c T β
              (stationaryPolicy (extIPolicy P (γHat ω)) (measurable_extIPolicy P (γHat ω))) x -
            optDiscountedValue c T β x) ∂P_prob ≤
            C * (P.quantizationError +
              Real.sqrt (Real.log ((M : ℝ) * (Fintype.card U : ℝ)) / (N₀ : ℝ)))) ∧
    (∃ C : ℝ, 0 < C ∧
      ∀ {M : ℕ} (P : StatePartition X M), 0 < M →
        (∀ i, Bornology.IsBounded (P.bins i)) →
        ∀ {π : Measure X} {N₀ : ℕ}, 1 ≤ N₀ →
          ∀ {Xsim Ysim : Fin N₀ → Fin M → U → Ω → X},
            IIDTransitionSample P_prob T π P Xsim Ysim →
            ∀ (γHat : Ω → Fin M → U), (∀ i, Measurable (fun ω ↦ γHat ω i)) →
            (∀ ω, ω ∉ badMinorEventIID P π T Ysim →
              ∃ (g_ω : ℝ) (h_ω : Fin M → ℝ),
                (∀ (i : Fin M) (u : U), g_ω + h_ω i ≤
                  iidCostEst P c Xsim ω (i, u) + ∫ j, h_ω j ∂(iidKernelEst P Ysim ω (i, u))) ∧
                (∀ i : Fin M, g_ω + h_ω i =
                  iidCostEst P c Xsim ω (i, γHat ω i) +
                    ∫ j, h_ω j ∂(iidKernelEst P Ysim ω (i, γHat ω i)))) →
            Integrable (fun ω ↦ supNorm (fun x ↦ averageValue c T
                (stationaryPolicy (extIPolicy P (γHat ω)) (measurable_extIPolicy P (γHat ω))) x -
              optAverageValue c T x)) P_prob ∧
            ∫ ω, supNorm (fun x ↦ averageValue c T
                (stationaryPolicy (extIPolicy P (γHat ω)) (measurable_extIPolicy P (γHat ω))) x -
              optAverageValue c T x) ∂P_prob ≤
              C * (P.quantizationError +
                Real.sqrt (Real.log ((M : ℝ) * (Fintype.card U : ℝ)) / (N₀ : ℝ))) +
              C * (M : ℝ) ^ 2 * (Fintype.card U : ℝ) *
                Real.exp (-C⁻¹ * kappaT P π T * (N₀ : ℝ))) :=
  ⟨thrm_independent_transitions_discounted (hAW.toWassersteinRegular hβ0 hβ1),
    thrm_independent_transitions_average hAW hmin⟩

end MainTheorems

end Papers.arxiv_2410_14116
