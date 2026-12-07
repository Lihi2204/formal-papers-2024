module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yichen Zhou, Yanglei Song, Serdar Yüksel,
   "Robustness to Model Approximation, Model Learning From Data, and Sample Complexity in
   Wasserstein Regular MDPs", arXiv:2410.14116 (v6), https://arxiv.org/abs/2410.14116v6. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_14116.Defs
public import Papers.arxiv_2410_14116.Quantization
public import Papers.arxiv_2410_14116.MarkovConcentration

import PaperLib.Probability.Concentration.Bennett
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Moments.SubGaussian
import Papers.arxiv_2410_14116.EmpiricalProcess

/-!
# Restart-Simulator (I.I.D. Transition) Estimators and Concentration Bounds

Formalizes `ZSYModelApproximation.tex` (`arXiv:2410.14116v6`),
Section 3.2.2:
the independent-transition data model `IIDTransitionSample`, empirical cost and kernel
estimators `iidCostEst`, `iidTransProb`, `iidKernelEst`, minorization-failure event
`badMinorEventIID`, Hoeffding concentration bounds `iid_con_cost`, `iid_con_cost_of_two_le`,
`iid_con_kernel`, and Bernstein's inequality bound `iid_con_badMinorEvent`.
-/

public section
noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2410_14116

section LocalHelpers

private lemma measureReal_le_one_of_prob {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (s : Set α) : μ.real s ≤ 1 :=
  measureReal_def (μ := μ) s ▸ ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by simpa using prob_le_one (μ := μ) (s := s))

private lemma mem_bins_iff_eq_binIndex {X : Type*} [MeasurableSpace X] {M : ℕ}
    (P : StatePartition X M) (x : X) (j : Fin M) : x ∈ P.bins j ↔ j = P.binIndex x :=
  ⟨fun hj ↦ (P.binIndex_of_mem hj).symm, fun hj ↦ hj ▸ P.mem_bins_binIndex x⟩

private lemma finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (f : ι → Measure α) (A : Set α) : (∑ i ∈ s, f i) A = ∑ i ∈ s, f i A := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, FunLike.coe_add, Pi.add_apply, Finset.sum_insert hat, ih]

private def kernelOfRowProbs {U : Type*} [MeasurableSpace U] [DiscreteMeasurableSpace U] {M : ℕ}
    (w : Fin M → U → Fin M → ℝ) : Kernel (Fin M × U) (Fin M) where
  toFun p := ∑ j : Fin M, ENNReal.ofReal (w p.1 p.2 j) • Measure.dirac j
  measurable' s _ := by
    rw [show (fun p : Fin M × U ↦ ∑ j : Fin M, ENNReal.ofReal (w p.1 p.2 j) • Measure.dirac j)
      ⁻¹' s = ⋃ i : Fin M, ({i} : Set (Fin M)) ×ˢ (Prod.mk i ⁻¹'
        ((fun p : Fin M × U ↦ ∑ j : Fin M, ENNReal.ofReal (w p.1 p.2 j) • Measure.dirac j)
          ⁻¹' s)) by ext ⟨i, u⟩; simp]
    exact MeasurableSet.iUnion fun i ↦
      (MeasurableSet.singleton i).prod (DiscreteMeasurableSpace.forall_measurableSet _)

private lemma kernelOfRowProbs_singleton {U : Type*} [MeasurableSpace U]
    [DiscreteMeasurableSpace U] {M : ℕ} (w : Fin M → U → Fin M → ℝ) (i : Fin M) (u : U)
    (j : Fin M) : kernelOfRowProbs w (i, u) {j} = ENNReal.ofReal (w i u j) := by
  change (∑ k : Fin M, ENNReal.ofReal (w i u k) • Measure.dirac k) {j} = ENNReal.ofReal (w i u j)
  rw [finset_sum_measure_apply]
  simp [show ∀ k : Fin M, (ENNReal.ofReal (w i u k) • Measure.dirac k) {j} =
    if k = j then ENNReal.ofReal (w i u k) else 0 from fun k ↦ by
      rw [smul_apply, smul_eq_mul, Measure.dirac_apply' k (MeasurableSet.singleton j)]
      by_cases hkj : k = j <;> simp [hkj]]

private lemma isMarkovKernel_kernelOfRowProbs {U : Type*} [MeasurableSpace U]
    [DiscreteMeasurableSpace U] {M : ℕ} {w : Fin M → U → Fin M → ℝ}
    (hnn : ∀ i u j, 0 ≤ w i u j) (hsum : ∀ i u, ∑ j : Fin M, w i u j = 1) :
    IsMarkovKernel (kernelOfRowProbs w) where
  isProbabilityMeasure p := ⟨by
    rcases p with ⟨i, u⟩
    change (∑ k : Fin M, ENNReal.ofReal (w i u k) • Measure.dirac k) Set.univ = 1
    rw [finset_sum_measure_apply]
    simp only [smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ hnn i u j, hsum i u, ENNReal.ofReal_one]⟩

private lemma minorization_extIIKernel_of_half_le_real {X U : Type*}
    [MeasurableSpace X] [MeasurableSpace U] {M : ℕ}
    (P : StatePartition X M) {π : Measure X} [IsFiniteMeasure π]
    {T : Kernel (X × U) X} [IsMarkovKernel T] {ρ : Measure X} {ε : ℝ}
    (hmin : Minorization T ρ ε) (hπ : ∀ i, 0 < π (P.bins i)) (Khat : Kernel (Fin M × U) (Fin M))
    (hK : ∀ (i j : Fin M) (u : U),
      (1 / 2 : ℝ) * (quantizedKernel P π T (i, u)).real {j} ≤ (Khat (i, u)).real {j}) :
    Minorization (extIIKernel P Khat) (quantizedMinorant P ρ) (ε / 2) := by
  have : IsProbabilityMeasure ρ := hmin.rho_prob
  have : IsMarkovKernel (quantizedKernel P π T) := isMarkovKernel_quantizedKernel P T hπ
  refine minorization_extIIKernel_of_le_singleton P (half_pos hmin.eps_pos) fun i j u ↦ ?_
  calc ENNReal.ofReal (ε / 2) * ρ (P.bins j)
      = ENNReal.ofReal (1 / 2) * (ENNReal.ofReal ε * ρ (P.bins j)) := by
          rw [show ε / 2 = (1 / 2 : ℝ) * ε by ring, ENNReal.ofReal_mul (by positivity), mul_assoc]
    _ ≤ ENNReal.ofReal (1 / 2) * quantizedKernel P π T (i, u) {j} :=
        mul_le_mul_right (hmin.le_quantizedKernel_singleton P hπ i j u) _
    _ = ENNReal.ofReal ((1 / 2 : ℝ) * (quantizedKernel P π T (i, u)).real {j}) := by
          rw [ENNReal.ofReal_mul (by positivity), measureReal_def,
            ENNReal.ofReal_toReal (measure_ne_top _ _)]
    _ ≤ ENNReal.ofReal ((Khat (i, u)).real {j}) := ENNReal.ofReal_le_ofReal (hK i j u)
    _ ≤ Khat (i, u) {j} := ENNReal.ofReal_toReal_le

private lemma supNorm_eq_sup'_abs {α : Type*} [Fintype α] (hne : (Finset.univ : Finset α).Nonempty)
    (f : α → ℝ) : supNorm f = (Finset.univ : Finset α).sup' hne (fun a ↦ |f a|) := by
  obtain ⟨a₀, -⟩ := hne; have : Nonempty α := ⟨a₀⟩
  refine le_antisymm ?_ (Finset.sup'_le _ _ fun a _ ↦
    abs_le_supNorm (Set.finite_range _).bddAbove a)
  rw [supNorm_def]; refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨a, rfl⟩; exact Finset.le_sup' (fun b ↦ |f b|) (Finset.mem_univ a)

private lemma kernelFunDist_eq_zero_of_one {U : Type*} [MeasurableSpace U] (g : Fin 1 → ℝ)
    (K₁ K₂ : Kernel (Fin 1 × U) (Fin 1)) [IsMarkovKernel K₁] [IsMarkovKernel K₂] :
    kernelFunDist g K₁ K₂ = 0 := by
  refine le_antisymm (kernelFunDist_le le_rfl fun p ↦ ?_) (kernelFunDist_nonneg _ _ _)
  have h1 : ∀ (K : Kernel (Fin 1 × U) (Fin 1)) [IsMarkovKernel K], ∫ j, g j ∂(K p) = g 0 := by
    intro K _; rw [integral_fintype (hf := Integrable.of_finite), Fin.sum_univ_one,
      show ({(0 : Fin 1)} : Set (Fin 1)) = Set.univ from
        Set.eq_univ_of_forall fun x ↦ Subsingleton.elim x _, probReal_univ, one_smul]
  simp [h1 K₁, h1 K₂]

private lemma measureReal_biUnion_finset_le {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (s : Finset ι) (f : ι → Set Ω) {R : ℝ} (hR : 0 ≤ R)
    (hf : ∀ i ∈ s, μ.real (f i) ≤ R) : μ.real (⋃ i ∈ s, f i) ≤ (s.card : ℝ) * R := by
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg (Nat.cast_nonneg _) hR)
    ((measure_biUnion_finset_le s f).trans <| (Finset.sum_le_sum fun i hi ↦
      (ENNReal.ofReal_toReal (measure_ne_top μ (f i))) ▸ ENNReal.ofReal_le_ofReal (hf i hi)
    ).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]))

private lemma subgaussian_scaled_sup'_le {Ω U : Type*} [MeasurableSpace Ω] [Fintype U]
    [Nonempty U] {M N : ℕ} (hM : 0 < M) (hN : 1 ≤ N) {P_prob : Measure Ω}
    [IsProbabilityMeasure P_prob] {C₀ c₀ B : ℝ} (hC₀ : 0 < C₀) (hc₀ : 0 < c₀) (hB : 0 < B)
    {Z : Fin M × U → Ω → ℝ} (hZ_meas : ∀ q, Measurable (Z q))
    (hZ_tail : ∀ q, ∀ ε : ℝ, 0 < ε →
      P_prob.real {ω | B * ε ≤ |Z q ω|} ≤ 2 * C₀ * Real.exp (-c₀ * (N : ℝ) * ε ^ 2)) :
    let hne : (Finset.univ : Finset (Fin M × U)).Nonempty :=
      ⟨(⟨0, hM⟩, Classical.arbitrary U), Finset.mem_univ _⟩
    Integrable (fun ω ↦ (Finset.univ : Finset (Fin M × U)).sup' hne (fun q ↦ |Z q ω|)) P_prob ∧
    ∫ ω, (Finset.univ : Finset (Fin M × U)).sup' hne (fun q ↦ |Z q ω|) ∂P_prob ≤
      4 * Real.sqrt ((1 + 2 * C₀) / c₀) * B *
        Real.sqrt (Real.log (1 + (M : ℝ) * (Fintype.card U : ℝ)) / (N : ℝ)) := by
  intro hne; have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
  let Y : Fin M × U → Ω → ℝ := fun q ω ↦ Real.sqrt (N : ℝ) * (Z q ω / B)
  obtain ⟨hintY, hboundY⟩ := integral_sup'_abs_le_of_subgaussian_tail hne (Y := Y)
    (fun q _ ↦ measurable_const.mul ((hZ_meas q).div measurable_const)) hC₀ hc₀ fun q _ t ht ↦ by
      rw [show {ω | t ≤ |Y q ω|} = {ω | B * (t / Real.sqrt (N : ℝ)) ≤ |Z q ω|} by
        ext ω; simp only [Set.mem_ofPred_eq, Y, abs_mul, abs_div, abs_of_pos hsqrt_pos,
          abs_of_pos hB, ← div_le_iff₀' hsqrt_pos, le_div_iff₀ hB, mul_comm B]]
      exact (hZ_tail q (t / Real.sqrt (N : ℝ)) (div_pos ht hsqrt_pos)).trans_eq
        (by congr 2; rw [div_pow, Real.sq_sqrt hN_pos.le]; field_simp [hN_pos.ne'])
  let c : ℝ := B * (Real.sqrt (N : ℝ))⁻¹; have hc : 0 < c := by positivity
  have hscale : ∀ ω, (Finset.univ : Finset (Fin M × U)).sup' hne (fun q ↦ |Z q ω|) =
      c * (Finset.univ : Finset (Fin M × U)).sup' hne (fun q ↦ |Y q ω|) := fun ω ↦ by
    have hpt : ∀ q : Fin M × U, |Z q ω| = c * |Y q ω| := fun q ↦ by
      dsimp only [Y, c]; rw [abs_mul, abs_div, abs_of_pos hsqrt_pos, abs_of_pos hB]
      field_simp [hsqrt_pos.ne', hB.ne']
    refine le_antisymm (Finset.sup'_le _ _ fun q hq ↦
        (hpt q).symm ▸ mul_le_mul_of_nonneg_left (Finset.le_sup' (fun p ↦ |Y p ω|) hq) hc.le) ?_
    rw [mul_comm c, ← le_div_iff₀ hc]; refine Finset.sup'_le _ _ fun q hq ↦ ?_
    rw [le_div_iff₀ hc, mul_comm _ c, ← hpt q]; exact Finset.le_sup' (fun p ↦ |Z p ω|) hq
  simp_rw [hscale]; refine ⟨hintY.const_mul _, ?_⟩
  rw [integral_const_mul]
  rw [show ((Finset.univ : Finset (Fin M × U)).card : ℝ) = (M : ℝ) * (Fintype.card U : ℝ) by simp]
    at hboundY
  refine (mul_le_mul_of_nonneg_left hboundY hc.le).trans_eq ?_
  have : (0 : ℝ) ≤ (M : ℝ) * (Fintype.card U : ℝ) := by positivity
  dsimp only [c]; rw [Real.sqrt_div (Real.log_nonneg (by linarith)), div_eq_mul_inv]; ring

private lemma log_one_add_le_three_halves {U : Type*} [Fintype U] {a : ℝ} (ha : 0 ≤ a)
    {M N : ℕ} (hcard : 2 ≤ M * Fintype.card U) :
    a * Real.sqrt (Real.log (1 + (M : ℝ) * (Fintype.card U : ℝ)) / (N : ℝ)) ≤
      (3 / 2 : ℝ) * a * Real.sqrt (Real.log ((M : ℝ) * (Fintype.card U : ℝ)) / (N : ℝ)) := by
  have hm : (2 : ℝ) ≤ (M : ℝ) * (Fintype.card U : ℝ) := by exact_mod_cast hcard
  have hlog_pos : 0 < Real.log ((M : ℝ) * (Fintype.card U : ℝ)) := Real.log_pos (by linarith)
  have hlog_le : Real.log (1 + (M : ℝ) * (Fintype.card U : ℝ)) ≤
      2 * Real.log ((M : ℝ) * (Fintype.card U : ℝ)) :=
    (Real.log_le_log (by linarith) (by nlinarith : 1 + (M : ℝ) * (Fintype.card U : ℝ) ≤
      ((M : ℝ) * (Fintype.card U : ℝ)) ^ 2)).trans_eq (by rw [Real.log_pow]; norm_num)
  have hsqrt : Real.sqrt (Real.log (1 + (M : ℝ) * (Fintype.card U : ℝ))) ≤
      (3 / 2 : ℝ) * Real.sqrt (Real.log ((M : ℝ) * (Fintype.card U : ℝ))) :=
    (sq_le_sq₀ (by positivity) (by positivity)).mp <| by
      rw [mul_pow, Real.sq_sqrt (Real.log_nonneg (by linarith)), Real.sq_sqrt hlog_pos.le]; linarith
  rw [Real.sqrt_div (Real.log_nonneg (by linarith)), Real.sqrt_div hlog_pos.le]
  exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsqrt (Real.sqrt_nonneg _))
    ha).trans_eq (by ring)

end LocalHelpers

/-! ### 1. Restart-Simulator (I.I.D. Transition) Data Model and Estimators -/
section RestartSimulator

/-- **Independent-transition (simulator with restart) data-generation assumption**
(Algorithm 2 `\label{alg:sampling_restart}`, Section 3.2.2). -/
structure IIDTransitionSample {Ω X U : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [Fintype U] [MeasurableSpace U] (P_prob : Measure Ω) (T : Kernel (X × U) X)
    (π : Measure X) {M : ℕ} (part : StatePartition X M) {N₀ : ℕ}
    (Xsim Ysim : Fin N₀ → Fin M → U → Ω → X) : Prop where
  /-- Weighting measure $\pi$ is a probability measure. -/ pi_prob : IsProbabilityMeasure π
  /-- Every bin $B_i$ has positive $\pi$-measure. -/ pi_bins_pos : ∀ i : Fin M, 0 < π (part.bins i)
  /-- Initial states $X_{k, i, u}$ are measurable. -/ Xsim_meas : ∀ k i u, Measurable (Xsim k i u)
  /-- Next states $Y_{k, i, u}$ are measurable. -/ Ysim_meas : ∀ k i u, Measurable (Ysim k i u)
  /-- Mutual independence of $(X_{k, i, u}, Y_{k, i, u})$ across $k$. -/
  indep : ∀ (i : Fin M) (u : U), iIndepFun (fun k ω ↦ (Xsim k i u ω, Ysim k i u ω)) P_prob
  /-- Joint law $\hat{\pi}_i \otimes T(\cdot \mid \cdot, u)$ of each simulated pair. -/
  law : ∀ (k : Fin N₀) (i : Fin M) (u : U),
    P_prob.map (fun ω ↦ (Xsim k i u ω, Ysim k i u ω)) =
      (binCondMeasure part π i) ⊗ₘ (T.comap (fun z : X ↦ (z, u)) measurable_prodMk_right)

/-- Characterization of `IIDTransitionSample`. -/
@[simp, grind =]
theorem iidTransitionSample_iff {Ω X U : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [Fintype U] [MeasurableSpace U] (P_prob : Measure Ω) (T : Kernel (X × U) X)
    (π : Measure X) {M : ℕ} (part : StatePartition X M) {N₀ : ℕ}
    (Xsim Ysim : Fin N₀ → Fin M → U → Ω → X) :
    IIDTransitionSample P_prob T π part Xsim Ysim ↔
      IsProbabilityMeasure π ∧ (∀ i : Fin M, 0 < π (part.bins i)) ∧
        (∀ k i u, Measurable (Xsim k i u)) ∧ (∀ k i u, Measurable (Ysim k i u)) ∧
        (∀ (i : Fin M) (u : U), iIndepFun (fun k ω ↦ (Xsim k i u ω, Ysim k i u ω)) P_prob) ∧
        (∀ (k : Fin N₀) (i : Fin M) (u : U),
          P_prob.map (fun ω ↦ (Xsim k i u ω, Ysim k i u ω)) =
            (binCondMeasure part π i) ⊗ₘ
              (T.comap (fun z : X ↦ (z, u)) measurable_prodMk_right)) :=
  ⟨fun h ↦ ⟨h.pi_prob, h.pi_bins_pos, h.Xsim_meas, h.Ysim_meas, h.indep, h.law⟩,
    fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, h4, h5, h6⟩⟩

section IIDEstimators
variable {Ω X U : Type*} [MeasurableSpace X] {M N₀ : ℕ} (P : StatePartition X M)

/-- Restart-simulator empirical quantized cost estimator $\hat{c}_N(y_i, u)$. -/
def iidCostEst (_P : StatePartition X M) (c : X × U → ℝ)
    (Xsim : Fin N₀ → Fin M → U → Ω → X) (ω : Ω) (p : Fin M × U) : ℝ :=
  (N₀ : ℝ)⁻¹ * ∑ k : Fin N₀, c (Xsim k p.1 p.2 ω, p.2)

/-- Definitional unfolding of `iidCostEst`. -/
theorem iidCostEst_def (c : X × U → ℝ) (Xsim : Fin N₀ → Fin M → U → Ω → X) (ω : Ω)
    (p : Fin M × U) :
    iidCostEst P c Xsim ω p = (N₀ : ℝ)⁻¹ * ∑ k : Fin N₀, c (Xsim k p.1 p.2 ω, p.2) := by rfl

/-- Uniform bound $|\hat{c}_N(p)| \le B$ when $|c| \le B$ and $1 \le N_0$. -/
theorem abs_iidCostEst_le {c : X × U → ℝ} {B : ℝ} (hc : ∀ z, |c z| ≤ B)
    (Xsim : Fin N₀ → Fin M → U → Ω → X) (hN₀ : 1 ≤ N₀) (ω : Ω) (p : Fin M × U) :
    |iidCostEst P c Xsim ω p| ≤ B := by
  have hN₀_pos : (0 : ℝ) < N₀ := Nat.cast_pos.mpr (by omega)
  rw [iidCostEst_def, abs_mul, abs_of_pos (inv_pos.mpr hN₀_pos)]
  exact (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun _ _ ↦ hc _)) (by positivity)).trans_eq (by simp [hN₀_pos.ne'])

/-- Restart-simulator empirical transition probability $\hat{\mathcal{T}}_N(y_j \mid y_i, u)$. -/
def iidTransProb (Ysim : Fin N₀ → Fin M → U → Ω → X) (ω : Ω) (i : Fin M) (u : U)
    (j : Fin M) : ℝ := by
  classical
  exact (N₀ : ℝ)⁻¹ * ∑ k : Fin N₀, if Ysim k i u ω ∈ P.bins j then (1 : ℝ) else 0

/-- Definitional unfolding of `iidTransProb`. -/
theorem iidTransProb_def [∀ j, DecidablePred (· ∈ P.bins j)]
    (Ysim : Fin N₀ → Fin M → U → Ω → X) (ω : Ω) (i : Fin M) (u : U) (j : Fin M) :
    iidTransProb P Ysim ω i u j =
      (N₀ : ℝ)⁻¹ * ∑ k : Fin N₀, if Ysim k i u ω ∈ P.bins j then (1 : ℝ) else 0 := by
  dsimp only [iidTransProb]; congr 2; ext k; by_cases h : Ysim k i u ω ∈ P.bins j <;> simp [h]

/-- Nonnegativity of `iidTransProb`. -/
theorem iidTransProb_nonneg (Ysim : Fin N₀ → Fin M → U → Ω → X) (ω : Ω) (i : Fin M) (u : U)
    (j : Fin M) : 0 ≤ iidTransProb P Ysim ω i u j := by
  classical
  exact (iidTransProb_def P Ysim ω i u j).symm ▸ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N₀))
    (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)

/-- Row-stochasticity $\sum_{j \in [M]} \hat{\mathcal{T}}_N(y_j \mid y_i, u) = 1$ ($1 \le N_0$). -/
theorem sum_iidTransProb_eq_one (Ysim : Fin N₀ → Fin M → U → Ω → X) (hN₀ : 1 ≤ N₀)
    (ω : Ω) (i : Fin M) (u : U) : ∑ j : Fin M, iidTransProb P Ysim ω i u j = 1 := by
  classical
  have hN₀_pos : (0 : ℝ) < N₀ := Nat.cast_pos.mpr (by omega)
  simp_rw [iidTransProb_def, ← Finset.mul_sum]; rw [Finset.sum_comm]
  simp [mem_bins_iff_eq_binIndex, hN₀_pos.ne']

/-- Restart-simulator minorization failure event $\mathcal{E}_{N, M}^{\mathrm{iid}}$. -/
def badMinorEventIID [MeasurableSpace U] (π : Measure X) (T : Kernel (X × U) X)
    (Ysim : Fin N₀ → Fin M → U → Ω → X) : Set Ω :=
  {ω | ∃ (i j : Fin M) (u : U),
    iidTransProb P Ysim ω i u j < (1 / 2 : ℝ) * (quantizedKernel P π T (i, u)).real {j}}

/-- Membership characterization for `badMinorEventIID`. -/
@[simp]
theorem mem_badMinorEventIID [MeasurableSpace U] (π : Measure X) (T : Kernel (X × U) X)
    (Ysim : Fin N₀ → Fin M → U → Ω → X) (ω : Ω) : ω ∈ badMinorEventIID P π T Ysim ↔
      ∃ (i j : Fin M) (u : U), iidTransProb P Ysim ω i u j <
        (1 / 2 : ℝ) * (quantizedKernel P π T (i, u)).real {j} := by rfl

section IIDKernel
variable [MeasurableSpace U] [DiscreteMeasurableSpace U] (Ysim : Fin N₀ → Fin M → U → Ω → X)

/-- Restart-simulator empirical transition kernel estimator $\hat{\mathcal{T}}_N(\omega)$. -/
def iidKernelEst (ω : Ω) : Kernel (Fin M × U) (Fin M) := kernelOfRowProbs (iidTransProb P Ysim ω)

/-- Definitional evaluation of `iidKernelEst`. -/
theorem iidKernelEst_apply (ω : Ω) (i : Fin M) (u : U) : iidKernelEst P Ysim ω (i, u) =
    ∑ j : Fin M, ENNReal.ofReal (iidTransProb P Ysim ω i u j) • Measure.dirac j := by rfl

/-- Exact singleton mass of `iidKernelEst` in `ℝ≥0∞`. -/
@[simp]
theorem iidKernelEst_singleton (ω : Ω) (i : Fin M) (u : U) (j : Fin M) :
    iidKernelEst P Ysim ω (i, u) {j} = ENNReal.ofReal (iidTransProb P Ysim ω i u j) :=
  kernelOfRowProbs_singleton _ i u j

/-- Exact real singleton mass of `iidKernelEst`. -/
@[simp]
theorem iidKernelEst_real_singleton (ω : Ω) (i : Fin M) (u : U) (j : Fin M) :
    (iidKernelEst P Ysim ω (i, u)).real {j} = iidTransProb P Ysim ω i u j := by
  rw [measureReal_def, iidKernelEst_singleton,
    ENNReal.toReal_ofReal (iidTransProb_nonneg P Ysim ω i u j)]

/-- `iidKernelEst P Ysim ω` is a Markov kernel whenever `1 ≤ N₀`. -/
theorem isMarkovKernel_iidKernelEst (hN₀ : 1 ≤ N₀) (ω : Ω) :
    IsMarkovKernel (iidKernelEst P Ysim ω) :=
  isMarkovKernel_kernelOfRowProbs (iidTransProb_nonneg P Ysim ω)
    (sum_iidTransProb_eq_one P Ysim hN₀ ω)

/-- Bochner integral against `iidKernelEst P Ysim ω (i, u)`. -/
theorem integral_iidKernelEst (hN₀ : 1 ≤ N₀) (ω : Ω) (i : Fin M) (u : U) (g : Fin M → ℝ) :
    ∫ j, g j ∂(iidKernelEst P Ysim ω (i, u)) = ∑ j : Fin M, iidTransProb P Ysim ω i u j * g j := by
  have : IsMarkovKernel (iidKernelEst P Ysim ω) := isMarkovKernel_iidKernelEst P Ysim hN₀ ω
  rw [integral_fintype (hf := Integrable.of_finite)]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_eq_mul, iidKernelEst_real_singleton]

/-- Minorization preservation for $\widetilde{\hat{\mathcal{T}}_N(\omega)}$ outside
$\mathcal{E}_{N, M}^{\mathrm{iid}}$. -/
theorem minorization_extIIKernel_iidKernelEst {π : Measure X} [IsFiniteMeasure π]
    {T : Kernel (X × U) X} [IsMarkovKernel T] {ρ : Measure X} {ε : ℝ}
    (hmin : Minorization T ρ ε) (hπ : ∀ i, 0 < π (P.bins i)) {ω : Ω}
    (hω : ω ∉ badMinorEventIID P π T Ysim) :
    Minorization (extIIKernel P (iidKernelEst P Ysim ω)) (quantizedMinorant P ρ) (ε / 2) := by
  rw [mem_badMinorEventIID] at hω; push Not at hω
  exact minorization_extIIKernel_of_half_le_real P hmin hπ _ fun i j u ↦ by
    rw [iidKernelEst_real_singleton]; exact hω i j u

end IIDKernel
end IIDEstimators

/-! ### 2. Restart-Simulator Concentration Bounds -/
section IIDConcentrationProof
variable {Ω X U : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [Fintype U]
  [MeasurableSpace U] {M N₀ : ℕ}

omit [MeasurableSpace U] in
private lemma iid_hoeffding_scaled_sup'_le [Nonempty U] (hM : 0 < M) (hN₀ : 1 ≤ N₀)
    {P_prob : Measure Ω} [IsProbabilityMeasure P_prob] {a b W : ℝ}
    (hba : b - a = W) (hW : 0 < W) {Z : Fin N₀ → Fin M × U → Ω → ℝ} {m : Fin M × U → ℝ}
    (hZ_meas : ∀ k q, Measurable (Z k q))
    (hZ_indep : ∀ q, iIndepFun (fun k ω ↦ Z k q ω) P_prob)
    (hZ_Icc : ∀ k q ω, Z k q ω ∈ Set.Icc a b)
    (hZ_mean : ∀ k q, ∫ ω, Z k q ω ∂P_prob = m q) :
    let hne : (Finset.univ : Finset (Fin M × U)).Nonempty :=
      ⟨(⟨0, hM⟩, Classical.arbitrary U), Finset.mem_univ _⟩
    Integrable (fun ω ↦ (Finset.univ : Finset (Fin M × U)).sup' hne
      (fun q ↦ |(N₀ : ℝ)⁻¹ * (∑ k : Fin N₀, Z k q ω) - m q|)) P_prob ∧
    ∫ ω, (Finset.univ : Finset (Fin M × U)).sup' hne
      (fun q ↦ |(N₀ : ℝ)⁻¹ * (∑ k : Fin N₀, Z k q ω) - m q|) ∂P_prob ≤
      4 * Real.sqrt (3 / 2) * W *
        Real.sqrt (Real.log (1 + (M : ℝ) * (Fintype.card U : ℝ)) / (N₀ : ℝ)) := by
  intro hne; have hN₀_pos : (0 : ℝ) < N₀ := Nat.cast_pos.mpr (by omega)
  have hres := subgaussian_scaled_sup'_le (P_prob := P_prob) hM hN₀ zero_lt_one
    (by norm_num : (0 : ℝ) < 2) hW (Z := fun q ω ↦ (N₀ : ℝ)⁻¹ * (∑ k : Fin N₀, Z k q ω) - m q)
    (fun q ↦ (measurable_const.mul (Finset.measurable_sum _ fun k _ ↦ hZ_meas k q)).sub
      measurable_const) fun q ε hε ↦ by
      let c : ℝ≥0 := (‖b - a‖₊ / 2) ^ 2
      have hsg : ∀ k : Fin N₀, HasSubgaussianMGF (fun ω ↦ Z k q ω - m q) c P_prob := fun k ↦
        hZ_mean k q ▸ hasSubgaussianMGF_of_mem_Icc (hZ_meas k q).aemeasurable
          (ae_of_all _ (hZ_Icc k q))
      have hexp : -((N₀ : ℝ) * (W * ε)) ^ 2 / (2 * ↑(∑ _k : Fin N₀, c)) =
          -2 * (N₀ : ℝ) * ε ^ 2 := by
        have hc_val : (c : ℝ) = W ^ 2 / 4 := by
          simp only [c, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, coe_nnNorm, hba,
            Real.norm_of_nonneg hW.le]; ring
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          NNReal.coe_mul, NNReal.coe_natCast, hc_val]; field_simp [hN₀_pos.ne', hW.ne']; ring
      have hup := hexp ▸ HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
        ((hZ_indep q).comp (fun _ x ↦ x - m q) fun _ ↦ measurable_id.sub measurable_const)
        (c := fun _ ↦ c) (s := Finset.univ) (fun k _ ↦ hsg k) (ε := (N₀ : ℝ) * (W * ε))
        (by positivity)
      have hlo := hexp ▸ HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
        ((hZ_indep q).comp (fun _ x ↦ -(x - m q))
          fun _ ↦ measurable_neg.comp (measurable_id.sub measurable_const))
        (c := fun _ ↦ c) (s := Finset.univ) (fun k _ ↦ (hsg k).neg) (ε := (N₀ : ℝ) * (W * ε))
        (by positivity)
      refine (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top P_prob _)).trans
        ((measureReal_union_le _ _).trans ((add_le_add hup hlo).trans_eq (by ring)))
      simp only [Set.mem_ofPred_eq, Set.mem_union, Function.comp_apply] at hω ⊢
      have hmul : (N₀ : ℝ) * (W * ε) ≤ |∑ k : Fin N₀, (Z k q ω - m q)| := by
        rw [← show (N₀ : ℝ) * ((N₀ : ℝ)⁻¹ * (∑ k : Fin N₀, Z k q ω) - m q) =
            ∑ k : Fin N₀, (Z k q ω - m q) by
          rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hN₀_pos.ne', one_mul, Finset.sum_sub_distrib,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul],
          abs_mul, abs_of_pos hN₀_pos]
        exact mul_le_mul_of_nonneg_left hω hN₀_pos.le
      rcases le_total 0 (∑ k : Fin N₀, (Z k q ω - m q)) with hp | hn
      · exact Or.inl (hmul.trans_eq (abs_of_nonneg hp))
      · refine Or.inr ?_
        rw [show (∑ x : Fin N₀, -(Z x q ω - m q)) = -(∑ k : Fin N₀, (Z k q ω - m q)) by
          rw [Finset.sum_neg_distrib]]
        exact hmul.trans_eq (abs_of_nonpos hn)
  exact ⟨hres.1, hres.2.trans_eq (by norm_num [show ((1 + 2 * (1 : ℝ)) / 2) = 3 / 2 by norm_num])⟩

section IIDSampleCtx
variable (P : StatePartition X M) {P_prob : Measure Ω} {T : Kernel (X × U) X} [IsMarkovKernel T]
  {π : Measure X} {Xsim Ysim : Fin N₀ → Fin M → U → Ω → X}
  (hs : IIDTransitionSample P_prob T π P Xsim Ysim)
include hs

private lemma iidSample_map_binIndex_Ysim (k : Fin N₀) (i : Fin M) (u : U) :
    P_prob.map (P.binIndex ∘ Ysim k i u) = quantizedKernel P π T (i, u) := by
  have : IsProbabilityMeasure π := hs.pi_prob
  have : IsProbabilityMeasure (binCondMeasure P π i) :=
    isProbabilityMeasure_binCondMeasure P (hs.pi_bins_pos i)
  have hY : P_prob.map (Ysim k i u) = binAvgKernel P π T (i, u) := by
    ext A hA
    rw [Measure.map_apply (hs.Ysim_meas k i u) hA,
      show Ysim k i u ⁻¹' A = (fun ω ↦ (Xsim k i u ω, Ysim k i u ω)) ⁻¹' (Set.univ ×ˢ A) by
        ext ω; simp,
      ← Measure.map_apply ((hs.Xsim_meas k i u).prodMk (hs.Ysim_meas k i u))
        (MeasurableSet.univ.prod hA), hs.law k i u,
      Measure.compProd_apply_prod MeasurableSet.univ hA, setLIntegral_univ,
      binAvgKernel_apply P T hs.pi_bins_pos i u]
    change ∫⁻ a, (T.comap (fun z : X ↦ (z, u)) measurable_prodMk_right) a A
      ∂(binCondMeasure P π i) = ((⇑T ∘ fun z : X ↦ (z, u)) ∘ₘ binCondMeasure P π i) A
    rw [Measure.bind_apply hA (T.measurable.comp measurable_prodMk_right).aemeasurable]
    simp [Kernel.comap_apply]
  rw [quantizedKernel_apply, ← hY, Measure.map_map P.measurable_binIndex (hs.Ysim_meas k i u)]

/-- **Restart-simulator cost concentration (all $M \ge 1, |\mathbb{U}| \ge 1$, Hoeffding)**. -/
theorem iid_con_cost [Nonempty U] [IsProbabilityMeasure P_prob]
    {c : X × U → ℝ} (hc_meas : Measurable c) (hc_nn : ∀ p, 0 ≤ c p)
    (hc_bdd : ∃ M₀ : ℝ, ∀ p, |c p| ≤ M₀) (hM : 0 < M) (hN₀ : 1 ≤ N₀) :
    Integrable (fun ω ↦ supNorm (fun p ↦ iidCostEst P c Xsim ω p - quantizedCost P π c p)) P_prob ∧
    ∫ ω, supNorm (fun p ↦ iidCostEst P c Xsim ω p - quantizedCost P π c p) ∂P_prob ≤
      4 * Real.sqrt (3 / 2) * supNorm c *
        Real.sqrt (Real.log (1 + (M : ℝ) * (Fintype.card U : ℝ)) / (N₀ : ℝ)) := by
  have : IsProbabilityMeasure π := hs.pi_prob
  set B : ℝ := supNorm c; have hB_nn : 0 ≤ B := supNorm_nonneg c
  have hc_le : ∀ p, c p ≤ B := fun p ↦ (le_abs_self _).trans (abs_le_supNorm_of_bdd hc_bdd p)
  rcases hB_nn.eq_or_lt with hB0 | hB_pos
  · have hc0 : ∀ p, c p = 0 := fun p ↦ le_antisymm ((hc_le p).trans hB0.symm.le) (hc_nn p)
    simp_rw [show ∀ ω p, iidCostEst P c Xsim ω p - quantizedCost P π c p = 0 from
      fun ω ⟨i, u⟩ ↦ by simp [iidCostEst_def, quantizedCost_apply, hc0], supNorm_zero, ← hB0]
    exact ⟨integrable_const 0, by simp⟩
  · have hne : (Finset.univ : Finset (Fin M × U)).Nonempty :=
      ⟨(⟨0, hM⟩, Classical.arbitrary U), Finset.mem_univ _⟩
    simp_rw [supNorm_eq_sup'_abs hne, iidCostEst_def]
    exact iid_hoeffding_scaled_sup'_le hM hN₀ (sub_zero B) hB_pos
      (Z := fun k q ω ↦ c (Xsim k q.1 q.2 ω, q.2)) (m := quantizedCost P π c)
      (fun k q ↦ hc_meas.comp ((hs.Xsim_meas k q.1 q.2).prodMk measurable_const))
      (fun q ↦ (hs.indep q.1 q.2).comp (fun _ z ↦ c (z.1, q.2))
        fun _ ↦ hc_meas.comp (measurable_fst.prodMk measurable_const))
      (fun k q ω ↦ ⟨hc_nn _, hc_le _⟩) fun k ⟨i, u⟩ ↦ by
        have : IsProbabilityMeasure (binCondMeasure P π i) :=
          isProbabilityMeasure_binCondMeasure P (hs.pi_bins_pos i)
        have hmap : P_prob.map (Xsim k i u) = binCondMeasure P π i := by
          have hfst : P_prob.map (Xsim k i u) =
              (P_prob.map (fun ω ↦ (Xsim k i u ω, Ysim k i u ω))).fst := by
            rw [Measure.fst, Measure.map_map measurable_fst
              ((hs.Xsim_meas k i u).prodMk (hs.Ysim_meas k i u))]; rfl
          rw [hfst, hs.law k i u, Measure.fst_compProd]
        calc ∫ ω, c (Xsim k i u ω, u) ∂P_prob = ∫ z, c (z, u) ∂(P_prob.map (Xsim k i u)) :=
              (integral_map (hs.Xsim_meas k i u).aemeasurable
                (hc_meas.comp measurable_prodMk_right).aestronglyMeasurable).symm
          _ = quantizedCost P π c (i, u) := by rw [hmap, quantizedCost_apply]

/-- **Restart-simulator cost concentration ($2 \le M |\mathbb{U}|$, exact $\log(M |\mathbb{U}|)$
rate)**. -/
theorem iid_con_cost_of_two_le [Nonempty U] [IsProbabilityMeasure P_prob]
    {c : X × U → ℝ} (hc_meas : Measurable c) (hc_nn : ∀ p, 0 ≤ c p)
    (hc_bdd : ∃ M₀ : ℝ, ∀ p, |c p| ≤ M₀) (hM : 0 < M) (hcard : 2 ≤ M * Fintype.card U)
    (hN₀ : 1 ≤ N₀) :
    Integrable (fun ω ↦ supNorm (fun p ↦ iidCostEst P c Xsim ω p - quantizedCost P π c p)) P_prob ∧
    ∫ ω, supNorm (fun p ↦ iidCostEst P c Xsim ω p - quantizedCost P π c p) ∂P_prob ≤
      6 * Real.sqrt (3 / 2) * supNorm c *
        Real.sqrt (Real.log ((M : ℝ) * (Fintype.card U : ℝ)) / (N₀ : ℝ)) := by
  obtain ⟨hint, hbase⟩ := iid_con_cost P hs hc_meas hc_nn hc_bdd hM hN₀
  have := supNorm_nonneg c
  exact ⟨hint, hbase.trans ((log_one_add_le_three_halves (N := N₀)
    (a := 4 * Real.sqrt (3 / 2) * supNorm c) (by positivity) hcard).trans_eq (by ring))⟩

/-- **Restart-simulator kernel test-function concentration ($\log(1 + M |\mathbb{U}|)$ form)**. -/
theorem iid_con_kernel_log_one_add [Nonempty U] [DiscreteMeasurableSpace U]
    [IsProbabilityMeasure P_prob] {g : Fin M → ℝ} {L : ℝ} (hL : 0 < L) (hg : ∀ j, |g j| ≤ L)
    (hM : 0 < M) (hN₀ : 1 ≤ N₀) :
    Integrable (fun ω ↦ kernelFunDist g (iidKernelEst P Ysim ω)
      (quantizedKernel P π T)) P_prob ∧
    ∫ ω, kernelFunDist g (iidKernelEst P Ysim ω) (quantizedKernel P π T) ∂P_prob ≤
      8 * Real.sqrt (3 / 2) * L *
        Real.sqrt (Real.log (1 + (M : ℝ) * (Fintype.card U : ℝ)) / (N₀ : ℝ)) := by
  classical
  have : IsProbabilityMeasure π := hs.pi_prob
  have : IsMarkovKernel (quantizedKernel P π T) := isMarkovKernel_quantizedKernel P T hs.pi_bins_pos
  have hne : (Finset.univ : Finset (Fin M × U)).Nonempty :=
    ⟨(⟨0, hM⟩, Classical.arbitrary U), Finset.mem_univ _⟩
  simp_rw [show ∀ ω, kernelFunDist g (iidKernelEst P Ysim ω) (quantizedKernel P π T) =
      (Finset.univ : Finset (Fin M × U)).sup' hne (fun q : Fin M × U ↦
        |(N₀ : ℝ)⁻¹ * (∑ k : Fin N₀, g (P.binIndex (Ysim k q.1 q.2 ω))) -
          ∫ j, g j ∂(quantizedKernel P π T q)|) from fun ω ↦ by
    rw [kernelFunDist_eq_supNorm, supNorm_eq_sup'_abs hne]
    refine Finset.sup'_congr hne rfl fun ⟨i, u⟩ _ ↦ ?_; congr 2
    rw [integral_iidKernelEst P Ysim hN₀]
    simp_rw [iidTransProb_def, mul_assoc, ← Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
    exact congrArg ((N₀ : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun k _ ↦ by
      simp [mem_bins_iff_eq_binIndex])]
  have hres := iid_hoeffding_scaled_sup'_le hM hN₀ (a := -L) (b := L) (W := 2 * L)
    (by ring) (by positivity) (Z := fun k q ω ↦ g (P.binIndex (Ysim k q.1 q.2 ω)))
    (m := fun q ↦ ∫ j, g j ∂(quantizedKernel P π T q))
    (fun k q ↦ (measurable_of_finite g).comp (P.measurable_binIndex.comp (hs.Ysim_meas k q.1 q.2)))
    (fun q ↦ (hs.indep q.1 q.2).comp (fun _ z ↦ g (P.binIndex z.2))
      fun _ ↦ (measurable_of_finite g).comp (P.measurable_binIndex.comp measurable_snd))
    (fun k q ω ↦ abs_le.mp (hg _)) fun k ⟨i, u⟩ ↦ by
      calc ∫ ω, g (P.binIndex (Ysim k i u ω)) ∂P_prob
          = ∫ j, g j ∂(P_prob.map (P.binIndex ∘ Ysim k i u)) :=
              (integral_map (P.measurable_binIndex.comp (hs.Ysim_meas k i u)).aemeasurable
                (measurable_of_finite g).aestronglyMeasurable).symm
        _ = ∫ j, g j ∂(quantizedKernel P π T (i, u)) := by
              rw [iidSample_map_binIndex_Ysim P hs k i u]
  exact ⟨hres.1, hres.2.trans_eq (by ring)⟩

/-- **Restart-simulator kernel test-function concentration (exact $\log(M |\mathbb{U}|)$ rate for
all $M \ge 1, |\mathbb{U}| \ge 1$, Hoeffding)**. -/
theorem iid_con_kernel [Nonempty U] [DiscreteMeasurableSpace U] [IsProbabilityMeasure P_prob]
    {g : Fin M → ℝ} {L : ℝ} (hL : 0 < L) (hg : ∀ j, |g j| ≤ L)
    (hM : 0 < M) (hN₀ : 1 ≤ N₀) :
    Integrable (fun ω ↦ kernelFunDist g (iidKernelEst P Ysim ω)
      (quantizedKernel P π T)) P_prob ∧
    ∫ ω, kernelFunDist g (iidKernelEst P Ysim ω) (quantizedKernel P π T) ∂P_prob ≤
      12 * Real.sqrt (3 / 2) * L *
        Real.sqrt (Real.log ((M : ℝ) * (Fintype.card U : ℝ)) / (N₀ : ℝ)) := by
  have : IsProbabilityMeasure π := hs.pi_prob
  have : IsMarkovKernel (quantizedKernel P π T) := isMarkovKernel_quantizedKernel P T hs.pi_bins_pos
  rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hM) with rfl | hM2
  · simp_rw [show ∀ ω, kernelFunDist g (iidKernelEst P Ysim ω) (quantizedKernel P π T) = 0 from
      fun ω ↦ by
        have := isMarkovKernel_iidKernelEst P Ysim hN₀ ω; exact kernelFunDist_eq_zero_of_one g _ _]
    refine ⟨integrable_const 0, ?_⟩; rw [integral_const, smul_eq_mul, mul_zero]
    exact mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  · obtain ⟨hint, hbase⟩ := iid_con_kernel_log_one_add P hs hL hg hM hN₀
    exact ⟨hint, hbase.trans ((log_one_add_le_three_halves (N := N₀)
      (a := 8 * Real.sqrt (3 / 2) * L) (by positivity)
      (by have : 1 ≤ Fintype.card U := Fintype.card_pos; nlinarith)).trans_eq (by ring))⟩

/-- **Restart-simulator minorization-failure probability bound (Bernstein's inequality)**
(Section 3.2.2). -/
theorem iid_con_badMinorEvent [IsProbabilityMeasure P_prob]
    (_hM : 0 < M) (hN₀ : 1 ≤ N₀) :
    P_prob.real (badMinorEventIID P π T Ysim) ≤
      (M : ℝ) ^ 2 * (Fintype.card U : ℝ) *
        Real.exp (-(3 / 28 : ℝ) * kappaT P π T * (N₀ : ℝ)) := by
  classical
  have : IsProbabilityMeasure π := hs.pi_prob
  have : IsMarkovKernel (quantizedKernel P π T) := isMarkovKernel_quantizedKernel P T hs.pi_bins_pos
  have hN₀_pos : (0 : ℝ) < N₀ := Nat.cast_pos.mpr (by omega)
  let R : ℝ := Real.exp (-(3 / 28 : ℝ) * kappaT P π T * (N₀ : ℝ))
  have hu := measureReal_biUnion_finset_le P_prob (Finset.univ : Finset (Fin M × Fin M × U))
    (fun q ↦ {ω | iidTransProb P Ysim ω q.1 q.2.2 q.2.1 <
      (1 / 2 : ℝ) * (quantizedKernel P π T (q.1, q.2.2)).real {q.2.1}}) (R := R) (Real.exp_pos _).le
    fun ⟨i, j, u⟩ _ ↦ by
      set p : ℝ := (quantizedKernel P π T (i, u)).real {j}
      have hp_le1 : p ≤ 1 := measureReal_le_one_of_prob (quantizedKernel P π T (i, u)) _
      rcases le_or_gt p 0 with hp0 | hp_pos
      · rw [show {ω | iidTransProb P Ysim ω i u j < (1 / 2 : ℝ) * p} = ∅ by
          ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt,
            le_antisymm hp0 measureReal_nonneg, mul_zero]; exact iidTransProb_nonneg P Ysim ω i u j,
          measureReal_empty]
        exact (Real.exp_pos _).le
      · have hκ_le_p : kappaT P π T ≤ p := kappaT_le_of_pos P π T hp_pos
        let ind : Fin N₀ → Ω → ℝ := fun k ω ↦ if Ysim k i u ω ∈ P.bins j then (1 : ℝ) else 0
        let W : Fin N₀ → Ω → ℝ := fun k ω ↦ p - ind k ω
        have hind_m : ∀ k, Measurable (ind k) := fun k ↦
          Measurable.ite ((hs.Ysim_meas k i u) (P.bins_measurable j))
            measurable_const measurable_const
        have hW_indep : iIndepFun W P_prob :=
          (hs.indep i u).comp (fun _ z ↦ p - if z.2 ∈ P.bins j then (1 : ℝ) else 0)
            fun _ ↦ measurable_const.sub (Measurable.ite (measurable_snd (P.bins_measurable j))
              measurable_const measurable_const)
        have hW_lp : ∀ k, MemLp (W k) 2 P_prob := fun k ↦ MemLp.of_bound
          (measurable_const.sub (hind_m k)).aestronglyMeasurable 2 (ae_of_all _ fun ω ↦ by
            rw [Real.norm_eq_abs, abs_le]; dsimp only [W, ind]
            split_ifs <;> constructor <;> linarith)
        have hind_int : ∀ k, ∫ ω, ind k ω ∂P_prob = p := fun k ↦ by
          rw [show ind k = (Ysim k i u ⁻¹' P.bins j).indicator (1 : Ω → ℝ) by
              ext ω; simp [ind, Set.indicator_apply],
            integral_indicator_one ((hs.Ysim_meas k i u) (P.bins_measurable j)),
            show Ysim k i u ⁻¹' P.bins j = (P.binIndex ∘ Ysim k i u) ⁻¹' {j} by ext ω; simp,
            measureReal_def,
            ← Measure.map_apply (P.measurable_binIndex.comp (hs.Ysim_meas k i u))
              (MeasurableSet.singleton j),
            iidSample_map_binIndex_Ysim P hs k i u, ← measureReal_def]
        have hind_i : ∀ k, Integrable (ind k) P_prob := fun k ↦ Integrable.of_bound
          (hind_m k).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
            rw [Real.norm_eq_abs]; dsimp only [ind]; split_ifs <;> norm_num)
        have hW_sq : ∀ k, ∫ ω, W k ω ^ 2 ∂P_prob = p * (1 - p) := fun k ↦ by
          simp_rw [show ∀ ω, W k ω ^ 2 = p ^ 2 + (1 - 2 * p) * ind k ω from
            fun ω ↦ by dsimp only [W, ind]; split_ifs <;> ring]
          rw [integral_add (integrable_const _) ((hind_i k).const_mul _), integral_const,
            probReal_univ, one_smul, integral_const_mul, hind_int k]; ring
        let eps : ℝ := (N₀ : ℝ) * (p / 2); have heps : 0 < eps := by positivity
        set v : ℝ := ∑ k : Fin N₀, ∫ ω, W k ω ^ 2 ∂P_prob
        have hv_eq : v = (N₀ : ℝ) * p * (1 - p) := by simp [v, hW_sq, Finset.sum_const, mul_assoc]
        have hv_nn : 0 ≤ v := hv_eq ▸ mul_nonneg (by positivity) (sub_nonneg.mpr hp_le1)
        have hsub : {ω | iidTransProb P Ysim ω i u j < (1 / 2 : ℝ) * p} ⊆
            {ω | eps ≤ ∑ k : Fin N₀, W k ω} := fun ω hω ↦ by
          simp only [Set.mem_ofPred_eq, iidTransProb_def] at hω ⊢
          have h1 := mul_lt_mul_of_pos_left hω hN₀_pos
          rw [← mul_assoc, mul_inv_cancel₀ hN₀_pos.ne', one_mul] at h1
          have hsw : ∑ k : Fin N₀, W k ω = (N₀ : ℝ) * p - ∑ k : Fin N₀, ind k ω := by
            simp only [W, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul]
          dsimp only [eps]; linarith
        refine (measureReal_mono hsub (measure_ne_top P_prob _)).trans ?_
        rcases hv_nn.eq_or_lt with hv0 | hv_pos
        · rw [hW_indep.measureReal_sum_ge_eq_zero_of_sum_integral_sq_eq_zero
            (fun k _ ↦ hW_lp k) hv0.symm heps]; exact (Real.exp_pos _).le
        · refine (hW_indep.measureReal_sum_ge_le_exp_bennettRate (fun k _ ↦ hW_lp k)
            (fun k _ ↦ by
              change ∫ ω, (p - ind k ω) ∂P_prob = 0
              rw [integral_sub (integrable_const p) (hind_i k), integral_const, probReal_univ,
                one_smul, hind_int k, sub_self])
            (fun k _ ↦ ae_of_all _ fun ω ↦ by dsimp only [W, ind]; split_ifs <;> linarith)
            zero_lt_one hv_pos heps.le).trans
            ((exp_neg_bennettRate_le_exp_neg_bernstein zero_lt_one hv_pos heps.le).trans
              (Real.exp_le_exp.mpr ?_))
          have hden : 2 * (v + 1 * eps / 3) ≤ (7 / 3 : ℝ) * (N₀ : ℝ) * p := by
            have : (N₀ : ℝ) * p * (1 - p) ≤ (N₀ : ℝ) * p * 1 :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            dsimp only [eps]; linarith
          have : (3 / 28 : ℝ) * p * (N₀ : ℝ) ≤ eps ^ 2 / (2 * (v + 1 * eps / 3)) := by
            rw [← show eps ^ 2 / ((7 / 3 : ℝ) * (N₀ : ℝ) * p) = (3 / 28 : ℝ) * p * (N₀ : ℝ) by
              dsimp only [eps]; field_simp [hN₀_pos.ne', hp_pos.ne']; ring]
            exact div_le_div_of_nonneg_left (sq_nonneg eps) (by positivity) hden
          have : (3 / 28 : ℝ) * kappaT P π T * (N₀ : ℝ) ≤ (3 / 28 : ℝ) * p * (N₀ : ℝ) := by gcongr
          linarith [show -eps ^ 2 / (2 * (v + 1 * eps / 3)) =
            -(eps ^ 2 / (2 * (v + 1 * eps / 3))) by ring]
  rw [show ((Finset.univ : Finset (Fin M × Fin M × U)).card : ℝ) =
    (M : ℝ) ^ 2 * (Fintype.card U : ℝ) by simp [sq]; ring] at hu
  have hcov : badMinorEventIID P π T Ysim ⊆ ⋃ q ∈ (Finset.univ : Finset (Fin M × Fin M × U)),
      {ω | iidTransProb P Ysim ω q.1 q.2.2 q.2.1 <
        (1 / 2 : ℝ) * (quantizedKernel P π T (q.1, q.2.2)).real {q.2.1}} :=
    fun ω ⟨i, j, u, hlt⟩ ↦ Set.mem_iUnion₂.mpr ⟨(i, j, u), Finset.mem_univ _, hlt⟩
  exact (measureReal_mono hcov (measure_ne_top P_prob _)).trans hu

end IIDSampleCtx
end IIDConcentrationProof
end RestartSimulator

end Papers.arxiv_2410_14116
