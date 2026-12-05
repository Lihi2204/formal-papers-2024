module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian Gerstenberg, Ralph Neininger, Denis
   Spiegel, "On Policy Evaluation Algorithms in Distributional Reinforcement Learning",
   arXiv:2407.14175 (v1), https://arxiv.org/abs/2407.14175. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_14175.MdpTrajectory

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Return Moment Transfers and Weak Convergence of DBO Iterations

This module formalizes the transfer of boundedness, compact support, polynomial moments, and
exponential moments from the immediate reward distributions to the discounted return distributions
$\eta^*_s = \mathcal{L}(G^* \mid S^{(0)} = s)$ (`\label{rem:moment}`), and proves Theorem 2
(`\label{thm:weak}`): $\eta^*$ is the unique fixed point of the Distributional Bellman Operator
$\mathcal{T}$, and $\mathcal{T}^{\circ n} \eta \to_w \eta^*$ weakly for every initial
distribution vector $\eta \in \mathscr{P}(\mathbb{R})^{\mathcal{S}}$ under `(A1)`.

## Main declarations

- `Papers.«arxiv-2407.14175».DistributionalMDP.returnDist_ae_mem_Icc_of_hasBoundedRewards`,
  `DistributionalMDP.exists_compact_support_returnDist_of_hasFiniteSupportRewards`,
  `Papers.«arxiv-2407.14175».DistributionalMDP.hasPolyMoment_returnDist_of_hasPolyMoment`,
  `Papers.«arxiv-2407.14175».DistributionalMDP.hasExpMoment_returnDist_of_hasExpMoment`: moment
  and support transfer from immediate rewards to `returnDist`.
- `Papers.«arxiv-2407.14175».DistributionalMDP.dbo_returnDist`: fixed-point identity
  $\mathcal{T} \eta^* = \eta^*$ under `(A1)`.
- `Papers.«arxiv-2407.14175».DistributionalMDP.tendsto_iterate_dbo_returnDist`: weak convergence
  $\mathcal{T}^{\circ n} \eta \to_w \eta^*$ for arbitrary $\eta$ under `(A1)`.
- `Papers.«arxiv-2407.14175».DistributionalMDP.eq_returnDist_of_dbo_eq`: uniqueness of the
  fixed point $\mathcal{T} \eta = \eta \iff \eta = \eta^*$ under `(A1)`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2407.14175v1`, Section 2):
- `\label{rem:moment}` (return transfers): `returnDist_ae_mem_Icc_of_hasBoundedRewards`,
  `exists_compact_support_returnDist_of_hasFiniteSupportRewards`,
  `hasPolyMoment_returnDist_of_hasPolyMoment`, `hasExpMoment_returnDist_of_hasExpMoment`.
- `\label{thm:weak}`: `dbo_returnDist`, `tendsto_iterate_dbo_returnDist`,
  `eq_returnDist_of_dbo_eq`.

## Formalization notes

None for Section 2.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2407_14175

namespace DistributionalMDP

section MomentTransfers

variable {S A : Type*} [Fintype S] [Fintype A] (mdp : DistributionalMDP S A)

private lemma ae_reward_mem_Icc_of_hasBoundedRewards {rmin rmax : ℝ}
    (hbdd : mdp.HasBoundedRewards rmin rmax) (s₀ : S) :
    ∀ᵐ ω ∂(mdp.mdpPathMeasure s₀), ∀ t : ℕ, ω.2 t ∈ Set.Icc rmin rmax := by
  rw [hasBoundedRewards_def] at hbdd
  rw [ae_all_iff]
  intro t
  have hm_set : MeasurableSet
      {ω : (ℕ → MdpTransition S A) × (ℕ → ℝ) | ω.2 t ∉ Set.Icc rmin rmax} :=
    measurableSet_Icc.compl.preimage ((measurable_pi_apply t).comp measurable_snd)
  rw [ae_iff]
  change mdp.mdpPathMeasure s₀
    {ω : (ℕ → MdpTransition S A) × (ℕ → ℝ) | ω.2 t ∉ Set.Icc rmin rmax} = 0
  rw [mdpPathMeasure_def, Measure.compProd_apply hm_set]
  have hzero : ∀ sas : ℕ → MdpTransition S A,
      mdp.rewardChainKernel sas
        (Prod.mk sas ⁻¹' {ω : (ℕ → MdpTransition S A) × (ℕ → ℝ) | ω.2 t ∉ Set.Icc rmin rmax}) =
        0 := by
    intro sas
    have hpre : Prod.mk sas ⁻¹'
        {ω : (ℕ → MdpTransition S A) × (ℕ → ℝ) | ω.2 t ∉ Set.Icc rmin rmax} =
        (fun r : ℕ → ℝ ↦ r t) ⁻¹' (Set.Icc rmin rmax)ᶜ := rfl
    rw [hpre, ← Measure.map_apply (measurable_pi_apply t) measurableSet_Icc.compl,
      rewardChainKernel_apply, Measure.infinitePi_map_eval, rewardMeasure_def]
    exact ae_iff.mp (hbdd.2 (sas t).state (sas t).action (sas t).nextState)
  simp_rw [hzero, lintegral_zero]

/-- Under `(A1.B)` with bounding interval `[rmin, rmax]`, each return distribution
`mdp.returnDist s₀` is almost surely supported on `[rmin / (1 - γ), rmax / (1 - γ)]`
(`\label{rem:moment}`). -/
theorem returnDist_ae_mem_Icc_of_hasBoundedRewards {rmin rmax : ℝ}
    (hbdd : mdp.HasBoundedRewards rmin rmax) (s₀ : S) :
    ∀ᵐ x ∂(mdp.returnDist s₀ : Measure ℝ),
      x ∈ Set.Icc (rmin / (1 - mdp.γ)) (rmax / (1 - mdp.γ)) := by
  rw [returnDist_def]
  refine (ae_map_iff mdp.measurable_returnRV.aemeasurable measurableSet_Icc).mpr ?_
  have hae := mdp.ae_reward_mem_Icc_of_hasBoundedRewards hbdd s₀
  filter_upwards [hae] with ω hω
  let B : ℝ := max |rmin| |rmax|
  have hB : ∀ t : ℕ, ‖mdp.γ ^ t * ω.2 t‖ ≤ B * mdp.γ ^ t := fun t ↦ by
    have hmem := hω t
    have habs : |ω.2 t| ≤ B := abs_le.mpr
      ⟨by linarith [hmem.1, neg_abs_le rmin, le_max_left |rmin| |rmax|],
       by linarith [hmem.2, le_abs_self rmax, le_max_right |rmin| |rmax|]⟩
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg mdp.γ_nonneg _), mul_comm]
    exact mul_le_mul_of_nonneg_right habs (pow_nonneg mdp.γ_nonneg _)
  have hsum_geom : Summable (fun t : ℕ ↦ mdp.γ ^ t) :=
    summable_geometric_of_lt_one mdp.γ_nonneg mdp.γ_lt_one
  have hsum_ω : Summable (fun t : ℕ ↦ mdp.γ ^ t * ω.2 t) :=
    Summable.of_norm_bounded (hsum_geom.mul_left B) (fun t ↦ by simpa [mul_comm] using hB t)
  have hsum_lo : Summable (fun t : ℕ ↦ mdp.γ ^ t * rmin) := hsum_geom.mul_right rmin
  have hsum_hi : Summable (fun t : ℕ ↦ mdp.γ ^ t * rmax) := hsum_geom.mul_right rmax
  have hle_lo : ∑' t : ℕ, mdp.γ ^ t * rmin ≤ mdp.returnRV ω := by
    rw [returnRV_def]
    exact hsum_lo.tsum_le_tsum (fun t ↦ mul_le_mul_of_nonneg_left (hω t).1
      (pow_nonneg mdp.γ_nonneg _)) hsum_ω
  have hle_hi : mdp.returnRV ω ≤ ∑' t : ℕ, mdp.γ ^ t * rmax := by
    rw [returnRV_def]
    exact hsum_ω.tsum_le_tsum (fun t ↦ mul_le_mul_of_nonneg_left (hω t).2
      (pow_nonneg mdp.γ_nonneg _)) hsum_hi
  have hgeo : ∑' t : ℕ, mdp.γ ^ t = (1 - mdp.γ)⁻¹ :=
    tsum_geometric_of_lt_one mdp.γ_nonneg mdp.γ_lt_one
  rw [tsum_mul_right, hgeo, ← div_eq_inv_mul] at hle_lo hle_hi
  exact ⟨hle_lo, hle_hi⟩

/-- Under `(A2.Fin)`, there exist `vmin ≤ vmax` such that every `mdp.returnDist s₀` is almost
surely supported on `[vmin, vmax]` (`\label{rem:moment}`). -/
theorem exists_compact_support_returnDist_of_hasFiniteSupportRewards
    (hfin : mdp.HasFiniteSupportRewards) :
    ∃ vmin vmax : ℝ, vmin ≤ vmax ∧
      ∀ s₀ : S, ∀ᵐ x ∂(mdp.returnDist s₀ : Measure ℝ), x ∈ Set.Icc vmin vmax := by
  obtain ⟨rmin, rmax, hbdd⟩ := mdp.exists_hasBoundedRewards_of_hasFiniteSupportRewards hfin
  have hr : rmin ≤ rmax := (hasBoundedRewards_def _ _ _).mp hbdd |>.1
  have h1γ : 0 < 1 - mdp.γ := sub_pos.mpr mdp.γ_lt_one
  refine ⟨rmin / (1 - mdp.γ), rmax / (1 - mdp.γ), div_le_div_of_nonneg_right hr h1γ.le, ?_⟩
  exact fun s₀ ↦ mdp.returnDist_ae_mem_Icc_of_hasBoundedRewards hbdd s₀

private lemma add_rpow_le_rpow_add {a b α : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hα0 : 0 < α) (hα1 : α ≤ 1) :
    (a + b) ^ α ≤ a ^ α + b ^ α := by
  rcases eq_or_lt_of_le (add_nonneg ha hb) with h0 | hpos
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    simp [ha0, hb0, hα0.ne']
  · have h1 : a / (a + b) ≤ (a / (a + b)) ^ α := by
      simpa using Real.rpow_le_rpow_of_exponent_ge' (div_nonneg ha hpos.le)
        (div_le_one_of_le₀ (le_add_of_nonneg_right hb) hpos.le) hα0.le hα1
    have h2 : b / (a + b) ≤ (b / (a + b)) ^ α := by
      simpa using Real.rpow_le_rpow_of_exponent_ge' (div_nonneg hb hpos.le)
        (div_le_one_of_le₀ (le_add_of_nonneg_left ha) hpos.le) hα0.le hα1
    rw [Real.div_rpow ha hpos.le] at h1
    rw [Real.div_rpow hb hpos.le] at h2
    have hsum : (a + b) / (a + b) ≤ (a ^ α + b ^ α) / (a + b) ^ α := by
      rw [add_div, add_div]
      exact add_le_add h1 h2
    rw [div_self hpos.ne', one_le_div (Real.rpow_pos_of_pos hpos α)] at hsum
    exact hsum

private lemma finset_sum_rpow_le_sum_rpow {ι : Type*} (I : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ I, 0 ≤ f i) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    (∑ i ∈ I, f i) ^ α ≤ ∑ i ∈ I, (f i) ^ α := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [hα0.ne']
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have hfi : 0 ≤ f i := hf i (Finset.mem_insert_self i I)
    have hI : ∀ j ∈ I, 0 ≤ f j := fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hsum_nn : 0 ≤ ∑ j ∈ I, f j := Finset.sum_nonneg hI
    exact (add_rpow_le_rpow_add hfi hsum_nn hα0 hα1).trans
      (add_le_add le_rfl (ih hI))

private lemma lintegral_abs_rpow_reward_le {α : ℝ} (_hα : 0 < α) (_hpoly : mdp.HasPolyMoment α)
    (s₀ : S) (t : ℕ) :
    (∫⁻ ω, ENNReal.ofReal (|ω.2 t| ^ α) ∂(mdp.mdpPathMeasure s₀)) ≤
      ∑ k : MdpTransition S A, ∫⁻ x : ℝ, ENNReal.ofReal (|x| ^ α)
        ∂(mdp.rewardMeasure k.state k.action k.nextState) := by
  rw [mdpPathMeasure_def, Measure.lintegral_compProd (by fun_prop)]
  have hcoord : ∀ sas : ℕ → MdpTransition S A,
      (∫⁻ r : ℕ → ℝ, ENNReal.ofReal (|r t| ^ α) ∂(mdp.rewardChainKernel sas)) =
        ∫⁻ x : ℝ, ENNReal.ofReal (|x| ^ α)
          ∂(mdp.rewardMeasure (sas t).state (sas t).action (sas t).nextState) := by
    intro sas
    rw [← MeasureTheory.lintegral_map (f := fun x : ℝ ↦ ENNReal.ofReal (|x| ^ α))
        (by fun_prop) (measurable_pi_apply t),
      rewardChainKernel_apply, Measure.infinitePi_map_eval]
  simp_rw [hcoord]
  calc ∫⁻ sas, ∫⁻ x : ℝ, ENNReal.ofReal (|x| ^ α)
          ∂(mdp.rewardMeasure (sas t).state (sas t).action (sas t).nextState)
        ∂(mdp.stateChainMeasure s₀)
    _ ≤ ∫⁻ (_ : ℕ → MdpTransition S A), ∑ k : MdpTransition S A,
          ∫⁻ x : ℝ, ENNReal.ofReal (|x| ^ α)
            ∂(mdp.rewardMeasure k.state k.action k.nextState)
          ∂(mdp.stateChainMeasure s₀) := by
        refine lintegral_mono fun sas ↦ ?_
        exact Finset.single_le_sum
          (f := fun k : MdpTransition S A ↦ ∫⁻ x : ℝ, ENNReal.ofReal (|x| ^ α)
            ∂(mdp.rewardMeasure k.state k.action k.nextState))
          (fun _ _ ↦ zero_le) (Finset.mem_univ (sas t))
    _ = ∑ k : MdpTransition S A, ∫⁻ x : ℝ, ENNReal.ofReal (|x| ^ α)
          ∂(mdp.rewardMeasure k.state k.action k.nextState) := by
        rw [lintegral_const, measure_univ, mul_one]

/-- Under `(A1.P\alpha)` for `\alpha > 0`, every return distribution `mdp.returnDist s₀` has
finite `\alpha`-th moment (`\label{rem:moment}`). -/
theorem hasPolyMoment_returnDist_of_hasPolyMoment {α : ℝ} (hα : 0 < α)
    (hpoly : mdp.HasPolyMoment α) (s₀ : S) :
    TauCeti.HasFiniteMoment (ENNReal.ofReal α) (mdp.returnDist s₀ : Measure ℝ) ∧
      Integrable (fun x : ℝ ↦ |x| ^ α) (mdp.returnDist s₀ : Measure ℝ) := by
  have hlog : mdp.HasLogMoment := mdp.hasLogMoment_of_hasPolyMoment hα hpoly
  have hae_sum : ∀ᵐ ω ∂(mdp.mdpPathMeasure s₀), Summable (fun t : ℕ ↦ mdp.γ ^ t * |ω.2 t|) :=
    mdp.ae_summable_abs_returnRV hlog s₀
  have hpoly_int := (mdp.hasPolyMoment_iff_integrable hα).mp hpoly
  let M : ℝ≥0∞ := ∑ k : MdpTransition S A,
    ∫⁻ x : ℝ, ENNReal.ofReal (|x| ^ α) ∂(mdp.rewardMeasure k.state k.action k.nextState)
  have hM_lt : M < ∞ := by
    refine ENNReal.sum_lt_top.mpr fun k _ ↦ ?_
    have heq : (fun x : ℝ ↦ ENNReal.ofReal (|x| ^ α)) = fun x ↦ ‖|x| ^ α‖ₑ := by
      ext x
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _)]
    rw [heq, rewardMeasure_def]
    exact (hpoly_int k.state k.action k.nextState).hasFiniteIntegral
  have hpartial_le : ∀ ω : (ℕ → MdpTransition S A) × (ℕ → ℝ),
      Summable (fun t : ℕ ↦ mdp.γ ^ t * |ω.2 t|) →
      (|mdp.returnRV ω| ^ α) ≤
        ⨆ N : ℕ, (∑ t ∈ Finset.range N, mdp.γ ^ t * |ω.2 t|) ^ α := by
    intro ω hω
    have hnorm_sum : Summable (fun t : ℕ ↦ ‖mdp.γ ^ t * ω.2 t‖) := by
      have hnorm : (fun t : ℕ ↦ ‖mdp.γ ^ t * ω.2 t‖) = fun t ↦ mdp.γ ^ t * |ω.2 t| := by
        ext t
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg mdp.γ_nonneg _)]
      rw [hnorm]
      exact hω
    have habs_le : |mdp.returnRV ω| ≤ ∑' t : ℕ, mdp.γ ^ t * |ω.2 t| := by
      rw [returnRV_def]
      calc |∑' t : ℕ, mdp.γ ^ t * ω.2 t|
        _ = ‖∑' t : ℕ, mdp.γ ^ t * ω.2 t‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∑' t : ℕ, ‖mdp.γ ^ t * ω.2 t‖ := norm_tsum_le_tsum_norm hnorm_sum
        _ = ∑' t : ℕ, mdp.γ ^ t * |ω.2 t| := by
            congr 1; ext t
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg mdp.γ_nonneg _)]
    have hpow_le : |mdp.returnRV ω| ^ α ≤ (∑' t : ℕ, mdp.γ ^ t * |ω.2 t|) ^ α :=
      Real.rpow_le_rpow (abs_nonneg _) habs_le hα.le
    have htend : Tendsto (fun N : ℕ ↦ (∑ t ∈ Finset.range N, mdp.γ ^ t * |ω.2 t|) ^ α)
        atTop (𝓝 ((∑' t : ℕ, mdp.γ ^ t * |ω.2 t|) ^ α)) :=
      ((Real.continuous_rpow_const hα.le).tendsto _).comp hω.hasSum.tendsto_sum_nat
    have hmono : Monotone (fun N : ℕ ↦ (∑ t ∈ Finset.range N, mdp.γ ^ t * |ω.2 t|) ^ α) := by
      intro m n hmn
      refine Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦
          mul_nonneg (pow_nonneg mdp.γ_nonneg _) (abs_nonneg _)) ?_ hα.le
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn)
        (fun _ _ _ ↦ mul_nonneg (pow_nonneg mdp.γ_nonneg _) (abs_nonneg _))
    have hbdd_seq : BddAbove (Set.range fun N : ℕ ↦
        (∑ t ∈ Finset.range N, mdp.γ ^ t * |ω.2 t|) ^ α) := by
      refine ⟨(∑' t : ℕ, mdp.γ ^ t * |ω.2 t|) ^ α, ?_⟩
      rintro _ ⟨N, rfl⟩
      exact Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦
          mul_nonneg (pow_nonneg mdp.γ_nonneg _) (abs_nonneg _))
        (hω.sum_le_tsum (Finset.range N) (fun _ _ ↦ mul_nonneg (pow_nonneg mdp.γ_nonneg _)
          (abs_nonneg _)))
        hα.le
    have hsup_eq : ⨆ N : ℕ, (∑ t ∈ Finset.range N, mdp.γ ^ t * |ω.2 t|) ^ α =
        (∑' t : ℕ, mdp.γ ^ t * |ω.2 t|) ^ α :=
      tendsto_nhds_unique (tendsto_atTop_ciSup hmono hbdd_seq) htend
    simpa [hsup_eq] using hpow_le
  have hofReal_le : ∀ ω : (ℕ → MdpTransition S A) × (ℕ → ℝ),
      Summable (fun t : ℕ ↦ mdp.γ ^ t * |ω.2 t|) →
      ENNReal.ofReal (|mdp.returnRV ω| ^ α) ≤
        ⨆ N : ℕ, ENNReal.ofReal ((∑ t ∈ Finset.range N, mdp.γ ^ t * |ω.2 t|) ^ α) := by
    intro ω hω
    have htend_e : Tendsto (fun N : ℕ ↦
        ENNReal.ofReal ((∑ t ∈ Finset.range N, mdp.γ ^ t * |ω.2 t|) ^ α))
        atTop (𝓝 (ENNReal.ofReal ((∑' t : ℕ, mdp.γ ^ t * |ω.2 t|) ^ α))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp
        (((Real.continuous_rpow_const hα.le).tendsto _).comp hω.hasSum.tendsto_sum_nat)
    have hmono_e : Monotone (fun N : ℕ ↦
        ENNReal.ofReal ((∑ t ∈ Finset.range N, mdp.γ ^ t * |ω.2 t|) ^ α)) := by
      intro m n hmn
      refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦
          mul_nonneg (pow_nonneg mdp.γ_nonneg _) (abs_nonneg _)) ?_ hα.le)
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn)
        (fun _ _ _ ↦ mul_nonneg (pow_nonneg mdp.γ_nonneg _) (abs_nonneg _))
    have hsup_e :
        (⨆ N : ℕ, ENNReal.ofReal ((∑ t ∈ Finset.range N, mdp.γ ^ t * |ω.2 t|) ^ α)) =
          ENNReal.ofReal ((∑' t : ℕ, mdp.γ ^ t * |ω.2 t|) ^ α) :=
      tendsto_nhds_unique (tendsto_atTop_iSup hmono_e) htend_e
    rw [hsup_e]
    refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (abs_nonneg _) ?_ hα.le)
    rw [returnRV_def]
    have hnorm_sum : Summable (fun t : ℕ ↦ ‖mdp.γ ^ t * ω.2 t‖) := by
      have hnorm : (fun t : ℕ ↦ ‖mdp.γ ^ t * ω.2 t‖) = fun t ↦ mdp.γ ^ t * |ω.2 t| := by
        ext t
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg mdp.γ_nonneg _)]
      rw [hnorm]
      exact hω
    calc |∑' t : ℕ, mdp.γ ^ t * ω.2 t|
      _ = ‖∑' t : ℕ, mdp.γ ^ t * ω.2 t‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' t : ℕ, ‖mdp.γ ^ t * ω.2 t‖ := norm_tsum_le_tsum_norm hnorm_sum
      _ = ∑' t : ℕ, mdp.γ ^ t * |ω.2 t| := by
          congr 1; ext t
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg mdp.γ_nonneg _)]
  have hlint_lt :
      (∫⁻ ω, ENNReal.ofReal (|mdp.returnRV ω| ^ α) ∂(mdp.mdpPathMeasure s₀)) < ∞ := by
    have hmono_fn : ∀ N M_idx : ℕ, N ≤ M_idx →
        ∀ ω : (ℕ → MdpTransition S A) × (ℕ → ℝ),
          ENNReal.ofReal ((∑ t ∈ Finset.range N, mdp.γ ^ t * |ω.2 t|) ^ α) ≤
            ENNReal.ofReal ((∑ t ∈ Finset.range M_idx, mdp.γ ^ t * |ω.2 t|) ^ α) := by
      intro N M_idx hNM ω
      refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦
          mul_nonneg (pow_nonneg mdp.γ_nonneg _) (abs_nonneg _)) ?_ hα.le)
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hNM)
        (fun _ _ _ ↦ mul_nonneg (pow_nonneg mdp.γ_nonneg _) (abs_nonneg _))
    have hmeas_N : ∀ N : ℕ, Measurable fun ω : (ℕ → MdpTransition S A) × (ℕ → ℝ) ↦
        ENNReal.ofReal ((∑ t ∈ Finset.range N, mdp.γ ^ t * |ω.2 t|) ^ α) := fun N ↦ by
      refine ENNReal.measurable_ofReal.comp ((Measurable.pow_const ?_ α))
      exact Finset.measurable_sum (Finset.range N) fun t _ ↦
        measurable_const.mul (continuous_abs.measurable.comp ((measurable_pi_apply t).comp
          measurable_snd))
    have hsup_lint :
        (∫⁻ ω, ENNReal.ofReal (|mdp.returnRV ω| ^ α) ∂(mdp.mdpPathMeasure s₀)) ≤
          ⨆ N : ℕ, ∫⁻ ω, ENNReal.ofReal ((∑ t ∈ Finset.range N, mdp.γ ^ t * |ω.2 t|) ^ α)
            ∂(mdp.mdpPathMeasure s₀) := by
      calc ∫⁻ ω, ENNReal.ofReal (|mdp.returnRV ω| ^ α) ∂(mdp.mdpPathMeasure s₀)
        _ ≤ ∫⁻ ω, ⨆ N : ℕ, ENNReal.ofReal ((∑ t ∈ Finset.range N, mdp.γ ^ t * |ω.2 t|) ^ α)
              ∂(mdp.mdpPathMeasure s₀) := by
            refine lintegral_mono_ae ?_
            filter_upwards [hae_sum] with ω hω
            exact hofReal_le ω hω
        _ = ⨆ N : ℕ, ∫⁻ ω, ENNReal.ofReal ((∑ t ∈ Finset.range N, mdp.γ ^ t * |ω.2 t|) ^ α)
              ∂(mdp.mdpPathMeasure s₀) :=
            lintegral_iSup hmeas_N (fun m n hmn ω ↦ hmono_fn m n hmn ω)
    rcases le_or_gt α 1 with hα1 | hα1
    · have hγα_lt : mdp.γ ^ α < 1 := Real.rpow_lt_one mdp.γ_nonneg mdp.γ_lt_one hα
      have hγα_nn : 0 ≤ mdp.γ ^ α := Real.rpow_nonneg mdp.γ_nonneg α
      have hN_le : ∀ N : ℕ,
          (∫⁻ ω, ENNReal.ofReal ((∑ t ∈ Finset.range N, mdp.γ ^ t * |ω.2 t|) ^ α)
              ∂(mdp.mdpPathMeasure s₀)) ≤
            ENNReal.ofReal (1 - mdp.γ ^ α)⁻¹ * M := by
        intro N
        have hpt : ∀ ω : (ℕ → MdpTransition S A) × (ℕ → ℝ),
            ENNReal.ofReal ((∑ t ∈ Finset.range N, mdp.γ ^ t * |ω.2 t|) ^ α) ≤
              ∑ t ∈ Finset.range N, ENNReal.ofReal ((mdp.γ ^ α) ^ t) *
                ENNReal.ofReal (|ω.2 t| ^ α) := by
          intro ω
          have h1 : (∑ t ∈ Finset.range N, mdp.γ ^ t * |ω.2 t|) ^ α ≤
              ∑ t ∈ Finset.range N, (mdp.γ ^ t * |ω.2 t|) ^ α :=
            finset_sum_rpow_le_sum_rpow (Finset.range N) (fun t ↦ mdp.γ ^ t * |ω.2 t|)
              (fun t _ ↦ mul_nonneg (pow_nonneg mdp.γ_nonneg _) (abs_nonneg _)) hα hα1
          calc ENNReal.ofReal ((∑ t ∈ Finset.range N, mdp.γ ^ t * |ω.2 t|) ^ α)
            _ ≤ ENNReal.ofReal (∑ t ∈ Finset.range N, (mdp.γ ^ t * |ω.2 t|) ^ α) :=
                ENNReal.ofReal_le_ofReal h1
            _ = ∑ t ∈ Finset.range N, ENNReal.ofReal ((mdp.γ ^ t * |ω.2 t|) ^ α) :=
                ENNReal.ofReal_sum_of_nonneg fun t _ ↦
                  Real.rpow_nonneg (mul_nonneg (pow_nonneg mdp.γ_nonneg _) (abs_nonneg _)) _
            _ = ∑ t ∈ Finset.range N, ENNReal.ofReal ((mdp.γ ^ α) ^ t) *
                  ENNReal.ofReal (|ω.2 t| ^ α) := by
                refine Finset.sum_congr rfl fun t _ ↦ ?_
                rw [Real.mul_rpow (pow_nonneg mdp.γ_nonneg _) (abs_nonneg _),
                  ← Real.rpow_natCast mdp.γ t, ← Real.rpow_mul mdp.γ_nonneg, mul_comm (t : ℝ) α,
                  Real.rpow_mul mdp.γ_nonneg, Real.rpow_natCast,
                  ENNReal.ofReal_mul (pow_nonneg hγα_nn _)]
        calc ∫⁻ ω, ENNReal.ofReal ((∑ t ∈ Finset.range N, mdp.γ ^ t * |ω.2 t|) ^ α)
              ∂(mdp.mdpPathMeasure s₀)
          _ ≤ ∫⁻ ω, ∑ t ∈ Finset.range N, ENNReal.ofReal ((mdp.γ ^ α) ^ t) *
                ENNReal.ofReal (|ω.2 t| ^ α) ∂(mdp.mdpPathMeasure s₀) := lintegral_mono hpt
          _ = ∑ t ∈ Finset.range N, ENNReal.ofReal ((mdp.γ ^ α) ^ t) *
                ∫⁻ ω, ENNReal.ofReal (|ω.2 t| ^ α) ∂(mdp.mdpPathMeasure s₀) := by
              rw [lintegral_finsetSum (f := fun t (ω : (ℕ → MdpTransition S A) × (ℕ → ℝ)) ↦
                    ENNReal.ofReal ((mdp.γ ^ α) ^ t) * ENNReal.ofReal (|ω.2 t| ^ α))
                  (Finset.range N) (fun t _ ↦ measurable_const.mul
                    (ENNReal.measurable_ofReal.comp ((continuous_abs.measurable.comp
                      ((measurable_pi_apply t).comp measurable_snd)).pow_const α)))]
              refine Finset.sum_congr rfl fun t _ ↦ lintegral_const_mul _ (by fun_prop)
          _ ≤ ∑ t ∈ Finset.range N, ENNReal.ofReal ((mdp.γ ^ α) ^ t) * M :=
              Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left
                (mdp.lintegral_abs_rpow_reward_le hα hpoly s₀ t) zero_le
          _ = (∑ t ∈ Finset.range N, ENNReal.ofReal ((mdp.γ ^ α) ^ t)) * M :=
              (Finset.sum_mul _ _ _).symm
          _ ≤ ENNReal.ofReal (1 - mdp.γ ^ α)⁻¹ * M := by
              refine mul_le_mul_of_nonneg_right ?_ zero_le
              rw [← ENNReal.ofReal_sum_of_nonneg (fun t _ ↦ pow_nonneg hγα_nn _)]
              refine ENNReal.ofReal_le_ofReal ?_
              rw [← tsum_geometric_of_lt_one hγα_nn hγα_lt]
              exact (summable_geometric_of_lt_one hγα_nn hγα_lt).sum_le_tsum (Finset.range N)
                (fun _ _ ↦ pow_nonneg hγα_nn _)
      exact lt_of_le_of_lt (hsup_lint.trans (iSup_le hN_le))
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hM_lt)
    · have h1α : 1 ≤ α := hα1.le
      have hconv : ConvexOn ℝ (Set.Ici 0) (fun x : ℝ ↦ x ^ α) := convexOn_rpow h1α
      have h1γ_pos : 0 < 1 - mdp.γ := sub_pos.mpr mdp.γ_lt_one
      have hN_le : ∀ N : ℕ,
          (∫⁻ ω, ENNReal.ofReal ((∑ t ∈ Finset.range N, mdp.γ ^ t * |ω.2 t|) ^ α)
              ∂(mdp.mdpPathMeasure s₀)) ≤
            ENNReal.ofReal ((1 - mdp.γ)⁻¹ ^ α) * M := by
        intro N
        cases N with
        | zero => simp [hα.ne']
        | succ k =>
          let S_N : ℝ := ∑ t ∈ Finset.range (k + 1), mdp.γ ^ t
          have hSN_pos : 0 < S_N := by
            have h0 : (0 : ℕ) ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ k)
            calc (0 : ℝ) < mdp.γ ^ 0 := by simp
              _ ≤ S_N := Finset.single_le_sum
                  (f := fun t : ℕ ↦ mdp.γ ^ t) (fun _ _ ↦ pow_nonneg mdp.γ_nonneg _) h0
          have hSN_le : S_N ≤ (1 - mdp.γ)⁻¹ := by
            rw [← tsum_geometric_of_lt_one mdp.γ_nonneg mdp.γ_lt_one]
            exact (summable_geometric_of_lt_one mdp.γ_nonneg mdp.γ_lt_one).sum_le_tsum
              (Finset.range (k + 1)) (fun _ _ ↦ pow_nonneg mdp.γ_nonneg _)
          have hpt : ∀ ω : (ℕ → MdpTransition S A) × (ℕ → ℝ),
              ENNReal.ofReal ((∑ t ∈ Finset.range (k + 1), mdp.γ ^ t * |ω.2 t|) ^ α) ≤
                ∑ t ∈ Finset.range (k + 1),
                  ENNReal.ofReal ((1 - mdp.γ)⁻¹ ^ (α - 1) * mdp.γ ^ t) *
                    ENNReal.ofReal (|ω.2 t| ^ α) := by
            intro ω
            let w : ℕ → ℝ := fun t ↦ mdp.γ ^ t / S_N
            have hw_nn : ∀ t ∈ Finset.range (k + 1), 0 ≤ w t := fun t _ ↦
              div_nonneg (pow_nonneg mdp.γ_nonneg _) hSN_pos.le
            have hw_sum : ∑ t ∈ Finset.range (k + 1), w t = 1 := by
              rw [← Finset.sum_div, div_self hSN_pos.ne']
            have hjensen := hconv.map_sum_le hw_nn hw_sum
              (fun t _ ↦ Set.mem_Ici.mpr (abs_nonneg (ω.2 t)))
            simp only [smul_eq_mul] at hjensen
            have havg_eq : (∑ t ∈ Finset.range (k + 1), w t * |ω.2 t|) =
                (∑ t ∈ Finset.range (k + 1), mdp.γ ^ t * |ω.2 t|) / S_N := by
              rw [Finset.sum_div]
              refine Finset.sum_congr rfl fun t _ ↦ ?_
              dsimp only [w]
              ring
            rw [havg_eq, Real.div_rpow (Finset.sum_nonneg fun t _ ↦
                mul_nonneg (pow_nonneg mdp.γ_nonneg _) (abs_nonneg _)) hSN_pos.le] at hjensen
            have hmul := mul_le_mul_of_nonneg_left hjensen (Real.rpow_nonneg hSN_pos.le α)
            rw [mul_div_cancel₀ _ (Real.rpow_pos_of_pos hSN_pos α).ne'] at hmul
            have hrhs_eq : S_N ^ α * ∑ t ∈ Finset.range (k + 1), w t * |ω.2 t| ^ α =
                ∑ t ∈ Finset.range (k + 1), (S_N ^ (α - 1) * mdp.γ ^ t) * |ω.2 t| ^ α := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun t _ ↦ ?_
              dsimp only [w]
              have hrp : S_N ^ α / S_N = S_N ^ (α - 1) :=
                (Real.rpow_sub_one hSN_pos.ne' α).symm
              calc S_N ^ α * (mdp.γ ^ t / S_N * |ω.2 t| ^ α)
                _ = (S_N ^ α / S_N * mdp.γ ^ t) * |ω.2 t| ^ α := by ring
                _ = (S_N ^ (α - 1) * mdp.γ ^ t) * |ω.2 t| ^ α := by rw [hrp]
            have hSN_pow_le : S_N ^ (α - 1) ≤ (1 - mdp.γ)⁻¹ ^ (α - 1) :=
              Real.rpow_le_rpow hSN_pos.le hSN_le (sub_nonneg.mpr h1α)
            have hsum_bd :
                (∑ t ∈ Finset.range (k + 1), mdp.γ ^ t * |ω.2 t|) ^ α ≤
                  ∑ t ∈ Finset.range (k + 1),
                    ((1 - mdp.γ)⁻¹ ^ (α - 1) * mdp.γ ^ t) * |ω.2 t| ^ α := by
              refine hmul.trans (hrhs_eq ▸ Finset.sum_le_sum fun t _ ↦ ?_)
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hSN_pow_le (pow_nonneg mdp.γ_nonneg _))
                (Real.rpow_nonneg (abs_nonneg _) _)
            calc ENNReal.ofReal ((∑ t ∈ Finset.range (k + 1), mdp.γ ^ t * |ω.2 t|) ^ α)
              _ ≤ ENNReal.ofReal (∑ t ∈ Finset.range (k + 1),
                    ((1 - mdp.γ)⁻¹ ^ (α - 1) * mdp.γ ^ t) * |ω.2 t| ^ α) :=
                  ENNReal.ofReal_le_ofReal hsum_bd
              _ = ∑ t ∈ Finset.range (k + 1),
                    ENNReal.ofReal (((1 - mdp.γ)⁻¹ ^ (α - 1) * mdp.γ ^ t) * |ω.2 t| ^ α) :=
                  ENNReal.ofReal_sum_of_nonneg fun t _ ↦ mul_nonneg
                    (mul_nonneg (Real.rpow_nonneg (inv_nonneg.mpr h1γ_pos.le) _)
                      (pow_nonneg mdp.γ_nonneg _))
                    (Real.rpow_nonneg (abs_nonneg _) _)
              _ = ∑ t ∈ Finset.range (k + 1),
                    ENNReal.ofReal ((1 - mdp.γ)⁻¹ ^ (α - 1) * mdp.γ ^ t) *
                      ENNReal.ofReal (|ω.2 t| ^ α) := by
                  refine Finset.sum_congr rfl fun t _ ↦ ENNReal.ofReal_mul (mul_nonneg
                    (Real.rpow_nonneg (inv_nonneg.mpr h1γ_pos.le) _)
                    (pow_nonneg mdp.γ_nonneg _))
          calc ∫⁻ ω, ENNReal.ofReal ((∑ t ∈ Finset.range (k + 1), mdp.γ ^ t * |ω.2 t|) ^ α)
                ∂(mdp.mdpPathMeasure s₀)
            _ ≤ ∫⁻ ω, ∑ t ∈ Finset.range (k + 1),
                  ENNReal.ofReal ((1 - mdp.γ)⁻¹ ^ (α - 1) * mdp.γ ^ t) *
                    ENNReal.ofReal (|ω.2 t| ^ α) ∂(mdp.mdpPathMeasure s₀) := lintegral_mono hpt
            _ = ∑ t ∈ Finset.range (k + 1),
                  ENNReal.ofReal ((1 - mdp.γ)⁻¹ ^ (α - 1) * mdp.γ ^ t) *
                    ∫⁻ ω, ENNReal.ofReal (|ω.2 t| ^ α) ∂(mdp.mdpPathMeasure s₀) := by
                rw [lintegral_finsetSum (f := fun t (ω : (ℕ → MdpTransition S A) × (ℕ → ℝ)) ↦
                      ENNReal.ofReal ((1 - mdp.γ)⁻¹ ^ (α - 1) * mdp.γ ^ t) *
                        ENNReal.ofReal (|ω.2 t| ^ α))
                    (Finset.range (k + 1)) (fun t _ ↦ measurable_const.mul
                      (ENNReal.measurable_ofReal.comp ((continuous_abs.measurable.comp
                        ((measurable_pi_apply t).comp measurable_snd)).pow_const α)))]
                refine Finset.sum_congr rfl fun t _ ↦ lintegral_const_mul _ (by fun_prop)
            _ ≤ ∑ t ∈ Finset.range (k + 1),
                  ENNReal.ofReal ((1 - mdp.γ)⁻¹ ^ (α - 1) * mdp.γ ^ t) * M :=
                Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left
                  (mdp.lintegral_abs_rpow_reward_le hα hpoly s₀ t) zero_le
            _ = (∑ t ∈ Finset.range (k + 1),
                  ENNReal.ofReal ((1 - mdp.γ)⁻¹ ^ (α - 1) * mdp.γ ^ t)) * M :=
                (Finset.sum_mul _ _ _).symm
            _ ≤ ENNReal.ofReal ((1 - mdp.γ)⁻¹ ^ α) * M := by
                refine mul_le_mul_of_nonneg_right ?_ zero_le
                rw [← ENNReal.ofReal_sum_of_nonneg (fun t _ ↦ mul_nonneg
                  (Real.rpow_nonneg (inv_nonneg.mpr h1γ_pos.le) _)
                  (pow_nonneg mdp.γ_nonneg _))]
                refine ENNReal.ofReal_le_ofReal ?_
                rw [← Finset.mul_sum]
                have hsum_le : ∑ t ∈ Finset.range (k + 1), mdp.γ ^ t ≤ (1 - mdp.γ)⁻¹ := by
                  rw [← tsum_geometric_of_lt_one mdp.γ_nonneg mdp.γ_lt_one]
                  exact (summable_geometric_of_lt_one mdp.γ_nonneg mdp.γ_lt_one).sum_le_tsum
                    (Finset.range (k + 1)) (fun _ _ ↦ pow_nonneg mdp.γ_nonneg _)
                calc (1 - mdp.γ)⁻¹ ^ (α - 1) * ∑ t ∈ Finset.range (k + 1), mdp.γ ^ t
                  _ ≤ (1 - mdp.γ)⁻¹ ^ (α - 1) * (1 - mdp.γ)⁻¹ :=
                      mul_le_mul_of_nonneg_left hsum_le
                        (Real.rpow_nonneg (inv_nonneg.mpr h1γ_pos.le) _)
                  _ = (1 - mdp.γ)⁻¹ ^ α := by
                      conv_rhs => rw [← sub_add_cancel α 1]
                      rw [Real.rpow_add (inv_pos.mpr h1γ_pos), Real.rpow_one]
      exact lt_of_le_of_lt (hsup_lint.trans (iSup_le hN_le))
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hM_lt)
  have hint_ret : Integrable (fun x : ℝ ↦ |x| ^ α) (mdp.returnDist s₀ : Measure ℝ) := by
    refine ⟨(by fun_prop), ?_⟩
    rw [HasFiniteIntegral, returnDist_def,
      MeasureTheory.lintegral_map (by fun_prop) mdp.measurable_returnRV]
    have heq : (fun ω ↦ ‖|mdp.returnRV ω| ^ α‖ₑ) =
        fun ω ↦ ENNReal.ofReal (|mdp.returnRV ω| ^ α) := by
      ext ω
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    rw [heq]
    exact hlint_lt
  have hm_ret : TauCeti.HasFiniteMoment (ENNReal.ofReal α) (mdp.returnDist s₀ : Measure ℝ) := by
    have hp0 : ENNReal.ofReal α ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hα
    have hptop : ENNReal.ofReal α ≠ ∞ := ENNReal.ofReal_ne_top
    rw [TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top hp0 hptop (0 : ℝ),
      ENNReal.toReal_ofReal hα.le]
    have heq : (∫⁻ y : ℝ, edist (0 : ℝ) y ^ α ∂(mdp.returnDist s₀ : Measure ℝ)) =
        ∫⁻ x : ℝ, ‖|x| ^ α‖ₑ ∂(mdp.returnDist s₀ : Measure ℝ) := by
      refine lintegral_congr fun x ↦ ?_
      rw [edist_dist, Real.dist_eq, zero_sub, abs_neg,
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg x) hα.le, Real.eNorm_eq_ofReal_abs,
        abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _)]
    rw [heq]
    exact hint_ret.2.ne
  exact ⟨hm_ret, hint_ret⟩

private lemma lintegral_infinitePi_range_prod (μ : ℕ → Measure ℝ) [∀ t, IsProbabilityMeasure (μ t)]
    (f : ℕ → ℝ → ℝ≥0∞) (hf : ∀ t, Measurable (f t)) (N : ℕ) :
    (∫⁻ r : ℕ → ℝ, ∏ t ∈ Finset.range N, f t (r t) ∂(Measure.infinitePi μ)) =
      ∏ t ∈ Finset.range N, ∫⁻ x : ℝ, f t x ∂(μ t) := by
  induction N generalizing μ f with
  | zero => simp
  | succ N ih =>
    have hmeas_tail : Measurable (fun r : ℕ → ℝ ↦ ∏ t ∈ Finset.range N, f (t + 1) (r t)) :=
      Finset.measurable_prod (Finset.range N) fun t _ ↦ (hf (t + 1)).comp (measurable_pi_apply t)
    have hprod_id :
        (fun r : ℕ → ℝ ↦ ∏ t ∈ Finset.range (N + 1), f t (r t)) =
          fun r ↦ f 0 (r 0) * ∏ t ∈ Finset.range N, f (t + 1) (shiftPath r t) := by
      ext r
      simp only [Finset.prod_range_succ', shiftPath_def]
      ring
    have hcomp_mul :
        (fun r : ℕ → ℝ ↦ f 0 (r 0) * ∏ t ∈ Finset.range N, f (t + 1) (shiftPath r t)) =
          (fun p : ℝ × (ℕ → ℝ) ↦ f 0 p.1 * ∏ t ∈ Finset.range N, f (t + 1) (p.2 t)) ∘
            (fun r : ℕ → ℝ ↦ (r 0, shiftPath r)) := rfl
    have hlint_map :
        (∫⁻ p : ℝ × (ℕ → ℝ), f 0 p.1 * ∏ t ∈ Finset.range N, f (t + 1) (p.2 t)
            ∂((Measure.infinitePi μ).map (fun r : ℕ → ℝ ↦ (r 0, shiftPath r)))) =
          ∫⁻ r : ℕ → ℝ,
            f 0 (r 0) * ∏ t ∈ Finset.range N, f (t + 1) (shiftPath r t)
            ∂(Measure.infinitePi μ) := by
      simpa [hcomp_mul] using MeasureTheory.lintegral_map
        (f := fun p : ℝ × (ℕ → ℝ) ↦ f 0 p.1 * ∏ t ∈ Finset.range N, f (t + 1) (p.2 t))
        ((hf 0).comp measurable_fst |>.mul (hmeas_tail.comp measurable_snd))
        ((measurable_pi_apply 0).prodMk measurable_shiftPath)
    rw [hprod_id, ← hlint_map, infinitePi_cons_map,
      MeasureTheory.lintegral_prod_mul (hf 0).aemeasurable hmeas_tail.aemeasurable,
      ih (fun t ↦ μ (t + 1)) (fun t ↦ f (t + 1)) (fun t ↦ hf (t + 1)),
      Finset.prod_range_succ']
    ring

private lemma exp_theta_mul_le {θ u : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    Real.exp (θ * u) ≤ 1 + θ * Real.exp u := by
  have hc := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ u) (sub_nonneg.mpr hθ1) hθ0
    (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hc
  linarith

/-- Under `(A1.E\lambda)` for `\lambda > 0`, every return distribution `mdp.returnDist s₀` has
finite exponential moment `\mathbb{E}[\exp(\lambda |G^*_s|)] < \infty` (`\label{rem:moment}`). -/
theorem hasExpMoment_returnDist_of_hasExpMoment {lam : ℝ} (hlam : 0 < lam)
    (hexp : mdp.HasExpMoment lam) (s₀ : S) :
    Integrable (fun x : ℝ ↦ Real.exp (lam * |x|)) (mdp.returnDist s₀ : Measure ℝ) := by
  have hpoly1 : mdp.HasPolyMoment 1 := mdp.hasPolyMoment_of_hasExpMoment hlam zero_lt_one hexp
  have hlog : mdp.HasLogMoment := mdp.hasLogMoment_of_hasPolyMoment zero_lt_one hpoly1
  have hae_sum : ∀ᵐ ω ∂(mdp.mdpPathMeasure s₀), Summable (fun t : ℕ ↦ mdp.γ ^ t * |ω.2 t|) :=
    mdp.ae_summable_abs_returnRV hlog s₀
  rw [hasExpMoment_def] at hexp
  let M : ℝ := ∑ k : MdpTransition S A, ∫ x : ℝ, Real.exp (lam * |x|)
    ∂(mdp.rewardMeasure k.state k.action k.nextState)
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun k _ ↦
    integral_nonneg fun x ↦ (Real.exp_pos _).le
  have hlint_k : ∀ k : MdpTransition S A,
      (∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (lam * |x|))
          ∂(mdp.rewardMeasure k.state k.action k.nextState)) =
        ENNReal.ofReal (∫ x : ℝ, Real.exp (lam * |x|)
          ∂(mdp.rewardMeasure k.state k.action k.nextState)) := by
    intro k
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal]
    · rw [rewardMeasure_def]
      exact hexp k.state k.action k.nextState
    · exact ae_of_all _ fun x ↦ (Real.exp_pos _).le
  have hγt_le1 : ∀ t : ℕ, mdp.γ ^ t ≤ 1 := fun t ↦ pow_le_one₀ mdp.γ_nonneg mdp.γ_lt_one.le
  have hstep_le : ∀ (k : MdpTransition S A) (t : ℕ),
      (∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (lam * (mdp.γ ^ t * |x|)))
          ∂(mdp.rewardMeasure k.state k.action k.nextState)) ≤
        ENNReal.ofReal (Real.exp (mdp.γ ^ t * M)) := by
    intro k t
    have hpt : ∀ x : ℝ, Real.exp (lam * (mdp.γ ^ t * |x|)) ≤
        1 + mdp.γ ^ t * Real.exp (lam * |x|) := by
      intro x
      have heq : lam * (mdp.γ ^ t * |x|) = mdp.γ ^ t * (lam * |x|) := by ring
      rw [heq]
      exact exp_theta_mul_le (pow_nonneg mdp.γ_nonneg t) (hγt_le1 t)
    have h1 :
        (∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (lam * (mdp.γ ^ t * |x|)))
            ∂(mdp.rewardMeasure k.state k.action k.nextState)) ≤
          ∫⁻ x : ℝ, (1 + ENNReal.ofReal (mdp.γ ^ t) * ENNReal.ofReal (Real.exp (lam * |x|)))
            ∂(mdp.rewardMeasure k.state k.action k.nextState) := by
      refine lintegral_mono fun x ↦ ?_
      calc ENNReal.ofReal (Real.exp (lam * (mdp.γ ^ t * |x|)))
        _ ≤ ENNReal.ofReal (1 + mdp.γ ^ t * Real.exp (lam * |x|)) :=
            ENNReal.ofReal_le_ofReal (hpt x)
        _ = 1 + ENNReal.ofReal (mdp.γ ^ t * Real.exp (lam * |x|)) := by
            rw [ENNReal.ofReal_add zero_le_one (mul_nonneg (pow_nonneg mdp.γ_nonneg _)
              (Real.exp_pos _).le), ENNReal.ofReal_one]
        _ = 1 + ENNReal.ofReal (mdp.γ ^ t) * ENNReal.ofReal (Real.exp (lam * |x|)) := by
            rw [ENNReal.ofReal_mul (pow_nonneg mdp.γ_nonneg _)]
    have h2 :
        (∫⁻ x : ℝ, (1 + ENNReal.ofReal (mdp.γ ^ t) * ENNReal.ofReal (Real.exp (lam * |x|)))
            ∂(mdp.rewardMeasure k.state k.action k.nextState)) ≤
          ENNReal.ofReal (1 + mdp.γ ^ t * M) := by
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
        lintegral_const_mul _ (by fun_prop), hlint_k k]
      have hk_le :
          ∫ x : ℝ, Real.exp (lam * |x|) ∂(mdp.rewardMeasure k.state k.action k.nextState) ≤ M :=
        Finset.single_le_sum
          (f := fun j : MdpTransition S A ↦
            ∫ x : ℝ, Real.exp (lam * |x|) ∂(mdp.rewardMeasure j.state j.action j.nextState))
          (fun j _ ↦ integral_nonneg fun x ↦ (Real.exp_pos _).le) (Finset.mem_univ k)
      calc 1 + ENNReal.ofReal (mdp.γ ^ t) *
            ENNReal.ofReal (∫ x : ℝ, Real.exp (lam * |x|)
              ∂(mdp.rewardMeasure k.state k.action k.nextState))
        _ ≤ 1 + ENNReal.ofReal (mdp.γ ^ t) * ENNReal.ofReal M :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hk_le)
              zero_le)
        _ = ENNReal.ofReal (1 + mdp.γ ^ t * M) := by
            rw [← ENNReal.ofReal_mul (pow_nonneg mdp.γ_nonneg _),
              ← ENNReal.ofReal_one,
              ← ENNReal.ofReal_add zero_le_one (mul_nonneg (pow_nonneg mdp.γ_nonneg _) hM_nn)]
    exact h1.trans (h2.trans (ENNReal.ofReal_le_ofReal
      ((Real.add_one_le_exp (mdp.γ ^ t * M)).trans_eq (by ring) |>.trans' (by linarith))))
  have h1γ_pos : 0 < 1 - mdp.γ := sub_pos.mpr mdp.γ_lt_one
  have hN_bound : ∀ N : ℕ,
      (∫⁻ ω, ENNReal.ofReal (Real.exp (lam * ∑ t ∈ Finset.range N, mdp.γ ^ t * |ω.2 t|))
          ∂(mdp.mdpPathMeasure s₀)) ≤
        ENNReal.ofReal (Real.exp (M / (1 - mdp.γ))) := by
    intro N
    have hprod_fn :
        (fun ω : (ℕ → MdpTransition S A) × (ℕ → ℝ) ↦
          ENNReal.ofReal (Real.exp (lam * ∑ t ∈ Finset.range N, mdp.γ ^ t * |ω.2 t|))) =
          fun ω ↦ ∏ t ∈ Finset.range N,
            ENNReal.ofReal (Real.exp (lam * (mdp.γ ^ t * |ω.2 t|))) := by
      ext ω
      rw [Finset.mul_sum, Real.exp_sum,
        ENNReal.ofReal_prod_of_nonneg fun t _ ↦ (Real.exp_pos _).le]
    rw [hprod_fn, mdpPathMeasure_def, Measure.lintegral_compProd (by fun_prop)]
    have hsas_le : ∀ sas : ℕ → MdpTransition S A,
        (∫⁻ r : ℕ → ℝ, ∏ t ∈ Finset.range N,
            ENNReal.ofReal (Real.exp (lam * (mdp.γ ^ t * |r t|)))
            ∂(mdp.rewardChainKernel sas)) ≤
          ENNReal.ofReal (Real.exp (M / (1 - mdp.γ))) := by
      intro sas
      let f_step : ℕ → ℝ → ℝ≥0∞ := fun t x ↦
        ENNReal.ofReal (Real.exp (lam * (mdp.γ ^ t * |x|)))
      have hf_step_m : ∀ t : ℕ, Measurable (f_step t) := fun t ↦
        ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
          (measurable_const.mul (measurable_const.mul continuous_abs.measurable)))
      rw [rewardChainKernel_apply]
      have hprod_int := lintegral_infinitePi_range_prod
        (fun t ↦ mdp.rewardMeasure (sas t).state (sas t).action (sas t).nextState)
        f_step hf_step_m N
      change (∫⁻ r : ℕ → ℝ, ∏ t ∈ Finset.range N, f_step t (r t) ∂_) ≤ _
      rw [hprod_int]
      calc ∏ t ∈ Finset.range N, ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (lam * (mdp.γ ^ t * |x|)))
              ∂(mdp.rewardMeasure (sas t).state (sas t).action (sas t).nextState)
        _ ≤ ∏ t ∈ Finset.range N, ENNReal.ofReal (Real.exp (mdp.γ ^ t * M)) :=
            Finset.prod_le_prod fun t _ ↦ hstep_le (sas t) t
        _ = ENNReal.ofReal (∏ t ∈ Finset.range N, Real.exp (mdp.γ ^ t * M)) :=
            (ENNReal.ofReal_prod_of_nonneg fun t _ ↦ (Real.exp_pos _).le).symm
        _ = ENNReal.ofReal (Real.exp (∑ t ∈ Finset.range N, mdp.γ ^ t * M)) := by
            rw [Real.exp_sum]
        _ ≤ ENNReal.ofReal (Real.exp (M / (1 - mdp.γ))) := by
            refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
            rw [← Finset.sum_mul, mul_comm _ M, div_eq_mul_inv]
            refine mul_le_mul_of_nonneg_left ?_ hM_nn
            rw [← tsum_geometric_of_lt_one mdp.γ_nonneg mdp.γ_lt_one]
            exact (summable_geometric_of_lt_one mdp.γ_nonneg mdp.γ_lt_one).sum_le_tsum
              (Finset.range N) (fun _ _ ↦ pow_nonneg mdp.γ_nonneg _)
    calc ∫⁻ sas, ∫⁻ r, ∏ t ∈ Finset.range N,
            ENNReal.ofReal (Real.exp (lam * (mdp.γ ^ t * |r t|)))
            ∂(mdp.rewardChainKernel sas) ∂(mdp.stateChainMeasure s₀)
      _ ≤ ∫⁻ (_ : ℕ → MdpTransition S A), ENNReal.ofReal (Real.exp (M / (1 - mdp.γ)))
            ∂(mdp.stateChainMeasure s₀) := lintegral_mono hsas_le
      _ = ENNReal.ofReal (Real.exp (M / (1 - mdp.γ))) := by
          rw [lintegral_const, measure_univ, mul_one]
  have hmono_exp : Monotone fun N : ℕ ↦ fun ω : (ℕ → MdpTransition S A) × (ℕ → ℝ) ↦
      ENNReal.ofReal (Real.exp (lam * ∑ t ∈ Finset.range N, mdp.γ ^ t * |ω.2 t|)) := by
    intro m n hmn ω
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hlam.le))
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn)
      (fun _ _ _ ↦ mul_nonneg (pow_nonneg mdp.γ_nonneg _) (abs_nonneg _))
  have hmeas_exp : ∀ N : ℕ, Measurable fun ω : (ℕ → MdpTransition S A) × (ℕ → ℝ) ↦
      ENNReal.ofReal (Real.exp (lam * ∑ t ∈ Finset.range N, mdp.γ ^ t * |ω.2 t|)) := fun N ↦
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul
      (Finset.measurable_sum (Finset.range N) fun t _ ↦
        measurable_const.mul (continuous_abs.measurable.comp ((measurable_pi_apply t).comp
          measurable_snd)))))
  have hsup_le :
      (∫⁻ ω, ENNReal.ofReal (Real.exp (lam * |mdp.returnRV ω|)) ∂(mdp.mdpPathMeasure s₀)) ≤
        ENNReal.ofReal (Real.exp (M / (1 - mdp.γ))) := by
    calc ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * |mdp.returnRV ω|)) ∂(mdp.mdpPathMeasure s₀)
      _ ≤ ∫⁻ ω, ⨆ N : ℕ, ENNReal.ofReal
            (Real.exp (lam * ∑ t ∈ Finset.range N, mdp.γ ^ t * |ω.2 t|))
            ∂(mdp.mdpPathMeasure s₀) := by
          refine lintegral_mono_ae ?_
          filter_upwards [hae_sum] with ω hω
          have htend : Tendsto (fun N : ℕ ↦ ENNReal.ofReal
              (Real.exp (lam * ∑ t ∈ Finset.range N, mdp.γ ^ t * |ω.2 t|)))
              atTop (𝓝 (ENNReal.ofReal (Real.exp (lam * ∑' t : ℕ, mdp.γ ^ t * |ω.2 t|)))) :=
            (ENNReal.continuous_ofReal.tendsto _).comp
              ((Real.continuous_exp.tendsto _).comp
                ((continuous_const.mul continuous_id).tendsto _ |>.comp
                  hω.hasSum.tendsto_sum_nat))
          have hsup_eq := tendsto_nhds_unique (tendsto_atTop_iSup fun m n hmn ↦ hmono_exp hmn ω)
            htend
          rw [hsup_eq]
          refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left ?_ hlam.le))
          have hnorm_sum : Summable (fun t : ℕ ↦ ‖mdp.γ ^ t * ω.2 t‖) := by
            have hnorm : (fun t : ℕ ↦ ‖mdp.γ ^ t * ω.2 t‖) = fun t ↦ mdp.γ ^ t * |ω.2 t| := by
              ext t
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg mdp.γ_nonneg _)]
            rw [hnorm]
            exact hω
          rw [returnRV_def]
          calc |∑' t : ℕ, mdp.γ ^ t * ω.2 t|
            _ = ‖∑' t : ℕ, mdp.γ ^ t * ω.2 t‖ := (Real.norm_eq_abs _).symm
            _ ≤ ∑' t : ℕ, ‖mdp.γ ^ t * ω.2 t‖ := norm_tsum_le_tsum_norm hnorm_sum
            _ = ∑' t : ℕ, mdp.γ ^ t * |ω.2 t| := by
                congr 1; ext t
                rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg mdp.γ_nonneg _)]
      _ = ⨆ N : ℕ, ∫⁻ ω, ENNReal.ofReal
            (Real.exp (lam * ∑ t ∈ Finset.range N, mdp.γ ^ t * |ω.2 t|))
            ∂(mdp.mdpPathMeasure s₀) := lintegral_iSup hmeas_exp hmono_exp
      _ ≤ ENNReal.ofReal (Real.exp (M / (1 - mdp.γ))) := iSup_le hN_bound
  refine ⟨(by fun_prop), ?_⟩
  rw [HasFiniteIntegral, returnDist_def,
    MeasureTheory.lintegral_map (by fun_prop) mdp.measurable_returnRV]
  have heq : (fun ω ↦ ‖Real.exp (lam * |mdp.returnRV ω|)‖ₑ) =
      fun ω ↦ ENNReal.ofReal (Real.exp (lam * |mdp.returnRV ω|)) := by
    ext ω
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.exp_pos _).le]
  rw [heq]
  exact lt_of_le_of_lt hsup_le ENNReal.ofReal_lt_top

end MomentTransfers

section WeakConvergence

variable {S A : Type*} [Fintype S] [Fintype A] (mdp : DistributionalMDP S A)

private lemma map_prod_snd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [SFinite ν] :
    (μ.prod ν).map Prod.snd = ν := by
  ext B hB
  rw [Measure.map_apply measurable_snd hB]
  have hpre : (Prod.snd : α × β → β) ⁻¹' B = (Set.univ : Set α) ×ˢ B := by
    ext ⟨a, b⟩
    simp
  rw [hpre, Measure.prod_prod, measure_univ, one_mul]

private lemma prod_map_prod_apply {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] (μ : Measure α) (ν : Measure β)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : α → γ} {g : β → δ} (hf : Measurable f) (hg : Measurable g) :
    (μ.prod ν).map (Prod.map f g) = (μ.map f).prod (ν.map g) := by
  have hprob : IsProbabilityMeasure ((μ.prod ν).map (Prod.map f g)) :=
    ⟨by rw [Measure.map_apply (hf.prodMap hg) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  refine Measure.ext_prod fun {U} {V} hU hV ↦ ?_
  rw [Measure.map_apply (hf.prodMap hg) (hU.prod hV), Measure.prod_prod,
    Measure.map_apply hf hU, Measure.map_apply hg hV]
  have hpre : Prod.map f g ⁻¹' (U ×ˢ V) = (f ⁻¹' U) ×ˢ (g ⁻¹' V) := by
    ext ⟨a, b⟩
    simp
  rw [hpre, Measure.prod_prod]

/-- **Theorem 2(a) (`thm:weak`)**: Under `(A1)`, the return distribution vector `mdp.returnDist`
is a fixed point of the Distributional Bellman Operator: `mdp.dbo mdp.returnDist = mdp.returnDist`.
-/
theorem dbo_returnDist (hlog : mdp.HasLogMoment) :
    mdp.dbo mdp.returnDist = mdp.returnDist := by
  ext s₀ : 1
  apply ProbabilityMeasure.toMeasure_injective
  rw [dbo_apply_measure]
  let g : MdpTransition S A × (ℝ × ((ℕ → MdpTransition S A) × (ℕ → ℝ))) → ℝ :=
    fun p ↦ p.2.1 + mdp.γ * mdp.returnRV p.2.2
  have hg : Measurable g :=
    (measurable_fst.comp measurable_snd).add
      (measurable_const.mul (mdp.measurable_returnRV.comp (measurable_snd.comp measurable_snd)))
  have hae_eq :
      mdp.returnRV =ᵐ[mdp.mdpPathMeasure s₀] g ∘ decomposeStep := by
    filter_upwards [mdp.ae_summable_returnRV hlog s₀] with ω hω
    dsimp only [Function.comp_apply, g]
    rw [decomposeStep_def, returnRV_def, returnRV_def, hω.tsum_eq_zero_add, pow_zero, one_mul]
    congr 1
    have hshift : (fun t : ℕ ↦ mdp.γ ^ (t + 1) * ω.2 (t + 1)) =
        fun t ↦ mdp.γ * (mdp.γ ^ t * shiftPath ω.2 t) := by
      ext t
      rw [shiftPath_def, pow_succ']
      ring
    rw [hshift, tsum_mul_left]
  rw [returnDist_def, Measure.map_congr hae_eq, ← Measure.map_map hg measurable_decomposeStep,
    mdpPathMeasure_decompose]
  ext B hB
  rw [Measure.map_apply hg hB]
  simp only [sum_apply, smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun s' _ ↦ ?_
  congr 1
  rw [← Measure.map_apply hg hB]
  let g0 : ℝ × ((ℕ → MdpTransition S A) × (ℕ → ℝ)) → ℝ :=
    fun q ↦ q.1 + mdp.γ * mdp.returnRV q.2
  have hg0 : Measurable g0 :=
    measurable_fst.add (measurable_const.mul (mdp.measurable_returnRV.comp measurable_snd))
  have hg_comp : g = g0 ∘ Prod.snd := rfl
  rw [hg_comp, ← Measure.map_map hg0 measurable_snd,
    map_prod_snd (Measure.dirac (⟨s₀, a, s'⟩ : MdpTransition S A))
      ((mdp.rewardMeasure s₀ a s').prod (mdp.mdpPathMeasure s'))]
  have hg0_comp : g0 = (fun p : ℝ × ℝ ↦ p.1 + p.2) ∘
      Prod.map id (fun ω' ↦ mdp.γ * mdp.returnRV ω') := rfl
  have hm_map : Measurable (fun ω' : (ℕ → MdpTransition S A) × (ℕ → ℝ) ↦
      mdp.γ * mdp.returnRV ω') :=
    measurable_const.mul mdp.measurable_returnRV
  have hgm : (fun ω' : (ℕ → MdpTransition S A) × (ℕ → ℝ) ↦ mdp.γ * mdp.returnRV ω') =
      (fun y : ℝ ↦ mdp.γ * y) ∘ mdp.returnRV := rfl
  rw [hg0_comp, ← Measure.map_map (g := (fun p : ℝ × ℝ ↦ p.1 + p.2))
      (f := Prod.map id (fun ω' ↦ mdp.γ * mdp.returnRV ω'))
      (measurable_fst.add measurable_snd) (measurable_id.prodMap hm_map),
    prod_map_prod_apply _ _ measurable_id hm_map, Measure.map_id, hgm,
    ← Measure.map_map (g := fun y : ℝ ↦ mdp.γ * y) (f := mdp.returnRV)
      (measurable_const.mul measurable_id) mdp.measurable_returnRV,
    ← returnDist_def, ← rewardMeasure_def]
  rfl

/-- Partial discounted sum of the first `n` rewards along trajectory `ω`. -/
private def truncReturn (n : ℕ) (ω : (ℕ → MdpTransition S A) × (ℕ → ℝ)) : ℝ :=
  ∑ t ∈ Finset.range n, mdp.γ ^ t * ω.2 t

private lemma measurable_truncReturn (n : ℕ) : Measurable (mdp.truncReturn n) :=
  Finset.measurable_sum (Finset.range n) fun t _ ↦
    measurable_const.mul ((measurable_pi_apply t).comp measurable_snd)

/-- State visited after `n` transitions starting from `s₀` along trajectory `sas`. -/
private def stateAt {S A : Type*} (s₀ : S) (n : ℕ) (sas : ℕ → MdpTransition S A) : S :=
  match n with
  | 0 => s₀
  | k + 1 => (sas k).nextState

private lemma measurable_stateAt {S A : Type*} (s₀ : S) (n : ℕ) :
    @Measurable (ℕ → MdpTransition S A) S inferInstance ⊤ (stateAt s₀ n) := by
  let _ : MeasurableSpace S := ⊤
  cases n with
  | zero => exact measurable_const
  | succ k =>
    exact (measurable_from_top : Measurable fun t : MdpTransition S A ↦ t.nextState).comp
      (measurable_pi_apply k)

private lemma integral_finset_sum_measure_real {α ι : Type*} [MeasurableSpace α]
    (I : Finset ι) (f : α → ℝ) (μ : ι → Measure α) [∀ i, IsFiniteMeasure (μ i)]
    (hf : ∀ i ∈ I, Integrable f (μ i)) :
    ∫ a, f a ∂(∑ i ∈ I, μ i) = ∑ i ∈ I, ∫ a, f a ∂(μ i) := by
  classical
  have hf_sum : ∀ (K : Finset ι), (∀ j ∈ K, Integrable f (μ j)) →
      Integrable f (∑ j ∈ K, μ j) := by
    intro K
    induction K using Finset.induction_on with
    | empty =>
      intro _
      simp
    | @insert k J hk ihJ =>
      intro hK
      rw [Finset.sum_insert hk]
      exact (hK k (Finset.mem_insert_self k J)).add_measure
        (ihJ fun j hj ↦ hK j (Finset.mem_insert_of_mem hj))
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    have hfin_I : IsFiniteMeasure (∑ j ∈ I, μ j) := by
      refine ⟨?_⟩
      rw [sum_apply]
      exact ENNReal.sum_lt_top.mpr fun j _ ↦ measure_lt_top (μ j) Set.univ
    have hf_I : Integrable f (∑ j ∈ I, μ j) :=
      hf_sum I (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      integral_add_measure (hf i (Finset.mem_insert_self i I)) hf_I,
      ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))]

private lemma integral_dbo (η : S → ProbabilityMeasure ℝ) (s₀ : S)
    (f : BoundedContinuousFunction ℝ ℝ) :
    ∫ x, f x ∂(mdp.dbo η s₀ : Measure ℝ) =
      ∑ a : A, ∑ s' : S, mdp.transitionWeight s₀ a s' *
        ∫ y : ℝ, (∫ z : ℝ, f (y + mdp.γ * z) ∂(η s' : Measure ℝ))
          ∂(mdp.rewardMeasure s₀ a s') := by
  have hint_prod : ∀ a s',
      Integrable (fun q : ℝ × ℝ ↦ f (q.1 + mdp.γ * q.2))
        ((mdp.rewardMeasure s₀ a s').prod (η s' : Measure ℝ)) := fun a s' ↦
    Integrable.of_bound
      ((f.continuous.comp
        (continuous_fst.add (continuous_const.mul continuous_snd))).aestronglyMeasurable)
      ‖f‖ (ae_of_all _ fun q ↦ f.norm_coe_le_norm _)
  have hint_conv : ∀ a s',
      Integrable (fun x : ℝ ↦ f x)
        ((mdp.rewardMeasure s₀ a s') ∗ ((η s' : Measure ℝ).map (fun y ↦ mdp.γ * y))) :=
    fun a s' ↦ Integrable.of_bound f.continuous.aestronglyMeasurable ‖f‖
      (ae_of_all _ fun x ↦ f.norm_coe_le_norm x)
  rw [dbo_apply_measure]
  simp_rw [← rewardMeasure_def]
  let ν : A → S → Measure ℝ := fun a s' ↦
    mdp.transitionEWeight s₀ a s' •
      ((mdp.rewardMeasure s₀ a s') ∗ ((η s' : Measure ℝ).map (fun y ↦ mdp.γ * y)))
  have hfin_inner : ∀ a s', IsFiniteMeasure (ν a s') := fun a s' ↦ ⟨by
    simp only [ν, smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top (mdp.transitionEWeight_ne_top s₀ a s').lt_top (measure_lt_top _ _)⟩
  have hfin_outer : ∀ a : A, IsFiniteMeasure (∑ s' : S, ν a s') := fun a ↦ ⟨by
    rw [sum_apply]
    exact ENNReal.sum_lt_top.mpr fun s' _ ↦ @measure_lt_top _ _ _ (hfin_inner a s') Set.univ⟩
  have hint_inner_sum : ∀ a : A, Integrable (fun x : ℝ ↦ f x) (∑ s' : S, ν a s') := fun a ↦
    Integrable.of_bound f.continuous.aestronglyMeasurable ‖f‖
      (ae_of_all _ fun x ↦ f.norm_coe_le_norm x)
  change ∫ x, f x ∂(∑ a : A, ∑ s' : S, ν a s') = _
  rw [integral_finset_sum_measure_real Finset.univ f _ (fun a _ ↦ hint_inner_sum a)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [integral_finset_sum_measure_real Finset.univ f _ (fun s' _ ↦
    (hint_conv a s').smul_measure (mdp.transitionEWeight_ne_top s₀ a s'))]
  refine Finset.sum_congr rfl fun s' _ ↦ ?_
  rw [integral_smul_measure, smul_eq_mul, toReal_transitionEWeight]
  congr 1
  change ∫ x, f x ∂(((mdp.rewardMeasure s₀ a s').prod
      ((η s' : Measure ℝ).map (fun y ↦ mdp.γ * y))).map (fun p : ℝ × ℝ ↦ p.1 + p.2)) = _
  have hm_scale : Measurable (fun y : ℝ ↦ mdp.γ * y) := by fun_prop
  have hprod_eq :
      (mdp.rewardMeasure s₀ a s').prod ((η s' : Measure ℝ).map (fun y ↦ mdp.γ * y)) =
        ((mdp.rewardMeasure s₀ a s').prod (η s' : Measure ℝ)).map
          (Prod.map id (fun y : ℝ ↦ mdp.γ * y)) := by
    rw [prod_map_prod_apply _ _ measurable_id hm_scale, Measure.map_id]
  rw [MeasureTheory.integral_map (f := fun x : ℝ ↦ f x) (φ := fun p : ℝ × ℝ ↦ p.1 + p.2)
      (measurable_fst.add measurable_snd).aemeasurable f.continuous.aestronglyMeasurable,
    hprod_eq,
    MeasureTheory.integral_map (f := fun p : ℝ × ℝ ↦ f (p.1 + p.2))
      (φ := Prod.map id (fun y : ℝ ↦ mdp.γ * y))
      (measurable_id.prodMap hm_scale).aemeasurable
      (f.continuous.comp (continuous_fst.add continuous_snd)).aestronglyMeasurable]
  simpa using integral_prod (fun q : ℝ × ℝ ↦ f (q.1 + mdp.γ * q.2)) (hint_prod a s')

private lemma integral_iterate_dbo (η : S → ProbabilityMeasure ℝ) (n : ℕ) (s₀ : S)
    (f : BoundedContinuousFunction ℝ ℝ) :
    ∫ x, f x ∂(mdp.dbo^[n] η s₀ : Measure ℝ) =
      ∫ ω, (∫ z : ℝ, f (mdp.truncReturn n ω + mdp.γ ^ n * z)
        ∂(η (stateAt s₀ n ω.1) : Measure ℝ)) ∂(mdp.mdpPathMeasure s₀) := by
  induction n generalizing s₀ f with
  | zero =>
    simp [truncReturn, stateAt]
  | succ n ih =>
    rw [Function.iterate_succ_apply', mdp.integral_dbo]
    have hK_eq : ∀ s' : S, ∀ a : A,
        (∫ y : ℝ, (∫ w : ℝ, f (y + mdp.γ * w) ∂(mdp.dbo^[n] η s' : Measure ℝ))
            ∂(mdp.rewardMeasure s₀ a s')) =
          ∫ y : ℝ, (∫ ω' : (ℕ → MdpTransition S A) × (ℕ → ℝ),
            (∫ z : ℝ, f ((y + mdp.γ * mdp.truncReturn n ω') + mdp.γ ^ (n + 1) * z)
              ∂(η (stateAt s' n ω'.1) : Measure ℝ))
            ∂(mdp.mdpPathMeasure s')) ∂(mdp.rewardMeasure s₀ a s') := by
      intro s' a
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      let gy : BoundedContinuousFunction ℝ ℝ :=
        { toFun := fun w ↦ f (y + mdp.γ * w)
          continuous_toFun :=
            f.continuous.comp (continuous_const.add (continuous_const.mul continuous_id))
          map_bounded' := ⟨2 * ‖f‖, fun w₁ w₂ ↦ by
            calc dist (f (y + mdp.γ * w₁)) (f (y + mdp.γ * w₂))
              _ ≤ ‖f (y + mdp.γ * w₁)‖ + ‖f (y + mdp.γ * w₂)‖ := dist_le_norm_add_norm _ _
              _ ≤ ‖f‖ + ‖f‖ := add_le_add (f.norm_coe_le_norm _) (f.norm_coe_le_norm _)
              _ = 2 * ‖f‖ := by ring⟩ }
      have hih :
          ∫ w : ℝ, gy w ∂(mdp.dbo^[n] η s' : Measure ℝ) =
            ∫ ω' : (ℕ → MdpTransition S A) × (ℕ → ℝ),
              ∫ z : ℝ, gy (mdp.truncReturn n ω' + mdp.γ ^ n * z)
                ∂(η (stateAt s' n ω'.1) : Measure ℝ) ∂(mdp.mdpPathMeasure s') :=
        ih s' gy
      change ∫ w : ℝ, gy w ∂(mdp.dbo^[n] η s' : Measure ℝ) = _
      rw [hih]
      refine integral_congr_ae (ae_of_all _ fun ω' ↦ ?_)
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      dsimp only [gy, BoundedContinuousFunction.coe_mk]
      rw [pow_succ']
      ring_nf
    let K : MdpTransition S A × (ℝ × ((ℕ → MdpTransition S A) × (ℕ → ℝ))) → ℝ :=
      fun p ↦ ∫ z : ℝ, f ((p.2.1 + mdp.γ * mdp.truncReturn n p.2.2) + mdp.γ ^ (n + 1) * z)
        ∂(η (stateAt p.1.nextState n p.2.2.1) : Measure ℝ)
    have hK_meas : StronglyMeasurable K := by
      classical
      have hsplit : K = fun p ↦
          ∑ s' : S, if stateAt p.1.nextState n p.2.2.1 = s' then
            ∫ z : ℝ, f ((p.2.1 + mdp.γ * mdp.truncReturn n p.2.2) + mdp.γ ^ (n + 1) * z)
              ∂(η s' : Measure ℝ)
          else 0 := by
        ext p
        rw [Finset.sum_eq_single (stateAt p.1.nextState n p.2.2.1)]
        · simp [K]
        · intro s' _ hs'
          simp [hs'.symm]
        · intro h
          exact absurd (Finset.mem_univ _) h
      rw [hsplit]
      refine Finset.stronglyMeasurable_fun_sum Finset.univ fun s' _ ↦ ?_
      have hm_cond : MeasurableSet
          {p : MdpTransition S A × (ℝ × ((ℕ → MdpTransition S A) × (ℕ → ℝ))) |
            stateAt p.1.nextState n p.2.2.1 = s'} := by
        let fn : MdpTransition S A × (ℝ × ((ℕ → MdpTransition S A) × (ℕ → ℝ))) → S :=
          fun p ↦ stateAt p.1.nextState n p.2.2.1
        have hfn : @Measurable _ S inferInstance ⊤ fn := by
          let _ : MeasurableSpace S := ⊤
          cases n with
          | zero => exact (measurable_from_top : Measurable fun t : MdpTransition S A ↦
              t.nextState).comp measurable_fst
          | succ k =>
            exact (measurable_from_top : Measurable fun t : MdpTransition S A ↦
              t.nextState).comp ((measurable_pi_apply k).comp (measurable_fst.comp
                (measurable_snd.comp measurable_snd)))
        let sSet : Set S := {s'}
        exact @MeasurableSet.preimage _ S fn inferInstance ⊤ sSet
          (@MeasurableSet.of_discrete S ⊤ _ sSet) hfn
      refine StronglyMeasurable.ite hm_cond ?_ stronglyMeasurable_const
      have hsm_pair : StronglyMeasurable
          (Function.uncurry fun p : MdpTransition S A × (ℝ × ((ℕ → MdpTransition S A) × (ℕ → ℝ)))
              ↦ fun z : ℝ ↦
                f ((p.2.1 + mdp.γ * mdp.truncReturn n p.2.2) + mdp.γ ^ (n + 1) * z)) := by
        have hm_arg : Measurable (fun q :
            (MdpTransition S A × (ℝ × ((ℕ → MdpTransition S A) × (ℕ → ℝ)))) × ℝ ↦
            (q.1.2.1 + mdp.γ * mdp.truncReturn n q.1.2.2) + mdp.γ ^ (n + 1) * q.2) :=
          ((measurable_fst.comp (measurable_snd.comp measurable_fst)).add
            (measurable_const.mul ((mdp.measurable_truncReturn n).comp
              (measurable_snd.comp (measurable_snd.comp measurable_fst))))).add
            (measurable_const.mul measurable_snd)
        exact (f.continuous.measurable.comp hm_arg).stronglyMeasurable
      exact StronglyMeasurable.integral_prod_right hsm_pair
    have hK_bd : ∀ p, ‖K p‖ ≤ ‖f‖ := fun p ↦ by
      calc ‖∫ z : ℝ, f ((p.2.1 + mdp.γ * mdp.truncReturn n p.2.2) + mdp.γ ^ (n + 1) * z)
              ∂(η (stateAt p.1.nextState n p.2.2.1) : Measure ℝ)‖
        _ ≤ ∫ z : ℝ, ‖f ((p.2.1 + mdp.γ * mdp.truncReturn n p.2.2) + mdp.γ ^ (n + 1) * z)‖
              ∂(η (stateAt p.1.nextState n p.2.2.1) : Measure ℝ) := norm_integral_le_integral_norm _
        _ ≤ ∫ (_z : ℝ), ‖f‖ ∂(η (stateAt p.1.nextState n p.2.2.1) : Measure ℝ) :=
            integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
              (integrable_const _) (ae_of_all _ fun z ↦ f.norm_coe_le_norm _)
        _ = ‖f‖ := by simp
    let μK : A → S → Measure (MdpTransition S A × (ℝ × ((ℕ → MdpTransition S A) × (ℕ → ℝ)))) :=
      fun a s' ↦ (Measure.dirac (⟨s₀, a, s'⟩ : MdpTransition S A)).prod
        ((mdp.rewardMeasure s₀ a s').prod (mdp.mdpPathMeasure s'))
    have hK_int : ∀ a s', Integrable K (μK a s') := fun a s' ↦
      Integrable.of_bound hK_meas.aestronglyMeasurable ‖f‖ (ae_of_all _ hK_bd)
    have hrhs_eq :
        (∑ a : A, ∑ s' : S, mdp.transitionWeight s₀ a s' *
          ∫ y : ℝ, (∫ w : ℝ, f (y + mdp.γ * w) ∂(mdp.dbo^[n] η s' : Measure ℝ))
            ∂(mdp.rewardMeasure s₀ a s')) =
          ∫ ω, K (decomposeStep ω) ∂(mdp.mdpPathMeasure s₀) := by
      rw [← integral_map measurable_decomposeStep.aemeasurable hK_meas.aestronglyMeasurable,
        mdpPathMeasure_decompose]
      have hfin_sm : ∀ a s', IsFiniteMeasure (mdp.transitionEWeight s₀ a s' • μK a s') :=
        fun a s' ↦ ⟨by
          simp only [smul_apply, smul_eq_mul]
          exact ENNReal.mul_lt_top (mdp.transitionEWeight_ne_top s₀ a s').lt_top
            (measure_lt_top _ _)⟩
      have hfin_out : ∀ a : A,
          IsFiniteMeasure (∑ s' : S, mdp.transitionEWeight s₀ a s' • μK a s') := fun a ↦ ⟨by
        rw [sum_apply]
        exact ENNReal.sum_lt_top.mpr fun s' _ ↦ @measure_lt_top _ _ _ (hfin_sm a s') Set.univ⟩
      have hint_sum : ∀ a : A,
          Integrable K (∑ s' : S, mdp.transitionEWeight s₀ a s' • μK a s') := fun a ↦
        Integrable.of_bound hK_meas.aestronglyMeasurable ‖f‖ (ae_of_all _ hK_bd)
      change _ = ∫ p, K p ∂(∑ a : A, ∑ s' : S, mdp.transitionEWeight s₀ a s' • μK a s')
      rw [integral_finset_sum_measure_real Finset.univ K _ (fun a _ ↦ hint_sum a)]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [integral_finset_sum_measure_real Finset.univ K _ (fun s' _ ↦
        (hK_int a s').smul_measure (mdp.transitionEWeight_ne_top s₀ a s'))]
      refine Finset.sum_congr rfl fun s' _ ↦ ?_
      rw [integral_smul_measure, smul_eq_mul, toReal_transitionEWeight]
      congr 1
      change _ = ∫ p, K p ∂((Measure.dirac (⟨s₀, a, s'⟩ : MdpTransition S A)).prod
        ((mdp.rewardMeasure s₀ a s').prod (mdp.mdpPathMeasure s')))
      have hK_dirac :
          (∫ p, K p ∂((Measure.dirac (⟨s₀, a, s'⟩ : MdpTransition S A)).prod
              ((mdp.rewardMeasure s₀ a s').prod (mdp.mdpPathMeasure s')))) =
            ∫ q : ℝ × ((ℕ → MdpTransition S A) × (ℕ → ℝ)),
              K ((⟨s₀, a, s'⟩ : MdpTransition S A), q)
              ∂((mdp.rewardMeasure s₀ a s').prod (mdp.mdpPathMeasure s')) := by
        rw [integral_prod K (hK_int a s'), integral_dirac]
      have hK_snd_int :
          Integrable (fun q : ℝ × ((ℕ → MdpTransition S A) × (ℕ → ℝ)) ↦
              K ((⟨s₀, a, s'⟩ : MdpTransition S A), q))
            ((mdp.rewardMeasure s₀ a s').prod (mdp.mdpPathMeasure s')) :=
        Integrable.of_bound
          ((hK_meas.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
          ‖f‖ (ae_of_all _ fun q ↦ hK_bd _)
      rw [hK_dirac, integral_prod _ hK_snd_int]
      simpa [K] using hK_eq s' a
    rw [hrhs_eq]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    have htrunc_succ : mdp.truncReturn (n + 1) ω =
        ω.2 0 + mdp.γ * mdp.truncReturn n (shiftPath ω.1, shiftPath ω.2) := by
      simp only [truncReturn, Finset.sum_range_succ', Finset.mul_sum, shiftPath_def, pow_zero,
        one_mul]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [pow_succ']
      ring
    have hstate_succ : stateAt s₀ (n + 1) ω.1 = stateAt (ω.1 0).nextState n (shiftPath ω.1) := by
      cases n with
      | zero => rfl
      | succ k => simp [stateAt, shiftPath_def]
    dsimp only [K]
    rw [decomposeStep_def, htrunc_succ, hstate_succ]

/-- **Theorem 2(b) (`thm:weak`)**: Under `(A1)`, for every initial state-distribution family
`η : S → ProbabilityMeasure ℝ` and every state `s₀ : S`, the iterates `mdp.dbo^[n] η s₀` converge
weakly to `mdp.returnDist s₀` in `ProbabilityMeasure ℝ`. -/
theorem tendsto_iterate_dbo_returnDist (hlog : mdp.HasLogMoment)
    (η : S → ProbabilityMeasure ℝ) (s₀ : S) :
    Tendsto (fun n : ℕ ↦ mdp.dbo^[n] η s₀) atTop (𝓝 (mdp.returnDist s₀)) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  simp_rw [mdp.integral_iterate_dbo η _ s₀ f]
  have hret_int :
      (∫ x : ℝ, f x ∂(mdp.returnDist s₀ : Measure ℝ)) =
        ∫ ω, f (mdp.returnRV ω) ∂(mdp.mdpPathMeasure s₀) := by
    rw [returnDist_def, integral_map mdp.measurable_returnRV.aemeasurable
      f.continuous.aestronglyMeasurable]
  rw [hret_int]
  let F : ℕ → ((ℕ → MdpTransition S A) × (ℕ → ℝ)) → ℝ := fun n ω ↦
    ∫ z : ℝ, f (mdp.truncReturn n ω + mdp.γ ^ n * z) ∂(η (stateAt s₀ n ω.1) : Measure ℝ)
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) (mdp.mdpPathMeasure s₀) := by
    intro n
    classical
    have hsplit : F n = fun ω ↦ ∑ s' : S, if stateAt s₀ n ω.1 = s' then
        ∫ z : ℝ, f (mdp.truncReturn n ω + mdp.γ ^ n * z) ∂(η s' : Measure ℝ) else 0 := by
      ext ω
      rw [Finset.sum_eq_single (stateAt s₀ n ω.1)]
      · simp [F]
      · intro s' _ hs'
        simp [hs'.symm]
      · intro h
        exact absurd (Finset.mem_univ _) h
    rw [hsplit]
    refine (Finset.stronglyMeasurable_fun_sum Finset.univ fun s' _ ↦ ?_).aestronglyMeasurable
    have hm_cond : MeasurableSet
        {ω : (ℕ → MdpTransition S A) × (ℕ → ℝ) | stateAt s₀ n ω.1 = s'} := by
      let fn : (ℕ → MdpTransition S A) × (ℕ → ℝ) → S := fun ω ↦ stateAt s₀ n ω.1
      let sSet : Set S := {s'}
      exact @MeasurableSet.preimage _ S fn inferInstance ⊤ sSet
        (@MeasurableSet.of_discrete S ⊤ _ sSet) ((measurable_stateAt s₀ n).comp measurable_fst)
    refine StronglyMeasurable.ite hm_cond ?_ stronglyMeasurable_const
    have hsm_pair : StronglyMeasurable
        (Function.uncurry fun ω : (ℕ → MdpTransition S A) × (ℕ → ℝ) ↦ fun z : ℝ ↦
          f (mdp.truncReturn n ω + mdp.γ ^ n * z)) := by
      have hm_arg : Measurable (fun q : ((ℕ → MdpTransition S A) × (ℕ → ℝ)) × ℝ ↦
          mdp.truncReturn n q.1 + mdp.γ ^ n * q.2) :=
        ((mdp.measurable_truncReturn n).comp measurable_fst).add
          (measurable_const.mul measurable_snd)
      exact (f.continuous.measurable.comp hm_arg).stronglyMeasurable
    exact StronglyMeasurable.integral_prod_right hsm_pair
  have hF_bd : ∀ n : ℕ, ∀ᵐ ω ∂(mdp.mdpPathMeasure s₀), ‖F n ω‖ ≤ ‖f‖ := fun n ↦
    ae_of_all _ fun ω ↦ by
      calc ‖F n ω‖
        _ ≤ ∫ z : ℝ, ‖f (mdp.truncReturn n ω + mdp.γ ^ n * z)‖
              ∂(η (stateAt s₀ n ω.1) : Measure ℝ) := norm_integral_le_integral_norm _
        _ ≤ ∫ (_z : ℝ), ‖f‖ ∂(η (stateAt s₀ n ω.1) : Measure ℝ) :=
            integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
              (integrable_const _) (ae_of_all _ fun z ↦ f.norm_coe_le_norm _)
        _ = ‖f‖ := by simp
  have hγ_tend : Tendsto (fun n : ℕ ↦ mdp.γ ^ n) atTop (𝓝 (0 : ℝ)) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one mdp.γ_nonneg mdp.γ_lt_one
  have hF_lim : ∀ᵐ ω ∂(mdp.mdpPathMeasure s₀),
      Tendsto (fun n : ℕ ↦ F n ω) atTop (𝓝 (f (mdp.returnRV ω))) := by
    filter_upwards [mdp.ae_summable_returnRV hlog s₀] with ω hω
    have htrunc_tend : Tendsto (fun n : ℕ ↦ mdp.truncReturn n ω) atTop (𝓝 (mdp.returnRV ω)) := by
      simpa only [truncReturn, returnRV_def] using hω.hasSum.tendsto_sum_nat
    have hs_tend : ∀ s' : S,
        Tendsto (fun n : ℕ ↦ ∫ z : ℝ, ‖f (mdp.truncReturn n ω + mdp.γ ^ n * z) -
          f (mdp.returnRV ω)‖ ∂(η s' : Measure ℝ)) atTop (𝓝 (0 : ℝ)) := by
      intro s'
      have h0 : (0 : ℝ) = ∫ (_z : ℝ), (0 : ℝ) ∂(η s' : Measure ℝ) := by simp
      rw [h0]
      refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ 2 * ‖f‖)
        (fun n ↦ (continuous_norm.measurable.comp ((f.continuous.measurable.comp
          (measurable_const.add (measurable_const.mul measurable_id))).sub
          measurable_const)).aestronglyMeasurable)
        (integrable_const _) (fun n ↦ ae_of_all _ fun z ↦ by
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          calc ‖f (mdp.truncReturn n ω + mdp.γ ^ n * z) - f (mdp.returnRV ω)‖
            _ ≤ ‖f (mdp.truncReturn n ω + mdp.γ ^ n * z)‖ + ‖f (mdp.returnRV ω)‖ :=
                norm_sub_le _ _
            _ ≤ ‖f‖ + ‖f‖ := add_le_add (f.norm_coe_le_norm _) (f.norm_coe_le_norm _)
            _ = 2 * ‖f‖ := by ring) ?_
      refine ae_of_all _ fun z ↦ ?_
      have harg : Tendsto (fun n : ℕ ↦ mdp.truncReturn n ω + mdp.γ ^ n * z)
          atTop (𝓝 (mdp.returnRV ω)) := by
        simpa using htrunc_tend.add (hγ_tend.mul_const z)
      have hsub := ((f.continuous.tendsto _).comp harg).sub
        (tendsto_const_nhds (x := f (mdp.returnRV ω)))
      simpa using hsub.norm
    have hsum_tend :
        Tendsto (fun n : ℕ ↦ ∑ s' : S, ∫ z : ℝ, ‖f (mdp.truncReturn n ω + mdp.γ ^ n * z) -
          f (mdp.returnRV ω)‖ ∂(η s' : Measure ℝ)) atTop (𝓝 (0 : ℝ)) := by
      have h0 : (0 : ℝ) = ∑ _s' : S, (0 : ℝ) := by simp
      rw [h0]
      exact tendsto_finsetSum Finset.univ fun s' _ ↦ hs_tend s'
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ ?_) hsum_tend
    calc ‖F n ω - f (mdp.returnRV ω)‖
      _ = ‖∫ z : ℝ, (f (mdp.truncReturn n ω + mdp.γ ^ n * z) - f (mdp.returnRV ω))
            ∂(η (stateAt s₀ n ω.1) : Measure ℝ)‖ := by
          congr 1
          have hsub_int :
              (∫ z : ℝ, (f (mdp.truncReturn n ω + mdp.γ ^ n * z) - f (mdp.returnRV ω))
                ∂(η (stateAt s₀ n ω.1) : Measure ℝ)) =
              (∫ z : ℝ, f (mdp.truncReturn n ω + mdp.γ ^ n * z)
                ∂(η (stateAt s₀ n ω.1) : Measure ℝ)) -
              (∫ (_z : ℝ), f (mdp.returnRV ω) ∂(η (stateAt s₀ n ω.1) : Measure ℝ)) :=
            integral_sub
              (Integrable.of_bound (f.continuous.comp
                (continuous_const.add (continuous_const.mul continuous_id))).aestronglyMeasurable
                ‖f‖ (ae_of_all _ fun z ↦ f.norm_coe_le_norm _))
              (integrable_const _)
          rw [hsub_int]
          simp [F]
      _ ≤ ∫ z : ℝ, ‖f (mdp.truncReturn n ω + mdp.γ ^ n * z) - f (mdp.returnRV ω)‖
            ∂(η (stateAt s₀ n ω.1) : Measure ℝ) := norm_integral_le_integral_norm _
      _ ≤ ∑ s' : S, ∫ z : ℝ, ‖f (mdp.truncReturn n ω + mdp.γ ^ n * z) - f (mdp.returnRV ω)‖
            ∂(η s' : Measure ℝ) :=
          Finset.single_le_sum
            (f := fun s' : S ↦ ∫ z : ℝ, ‖f (mdp.truncReturn n ω + mdp.γ ^ n * z) -
              f (mdp.returnRV ω)‖ ∂(η s' : Measure ℝ))
            (fun s' _ ↦ integral_nonneg fun z ↦ norm_nonneg _)
            (Finset.mem_univ (stateAt s₀ n ω.1))
  exact MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖)
    hF_meas (integrable_const _) hF_bd hF_lim

/-- **Theorem 2(a) (`thm:weak`)**: Under `(A1)`, `mdp.returnDist` is the unique fixed point of
`mdp.dbo` in `S → ProbabilityMeasure ℝ`. -/
theorem eq_returnDist_of_dbo_eq (hlog : mdp.HasLogMoment) {η : S → ProbabilityMeasure ℝ} :
    mdp.dbo η = η ↔ η = mdp.returnDist := by
  constructor
  · intro hfix
    have hiter : ∀ n : ℕ, mdp.dbo^[n] η = η := fun n ↦ Function.iterate_fixed hfix n
    ext s₀ : 1
    have hconst : (fun n : ℕ ↦ mdp.dbo^[n] η s₀) = fun _ ↦ η s₀ :=
      funext fun n ↦ congrArg (fun f ↦ f s₀) (hiter n)
    have ht1 : Tendsto (fun _ : ℕ ↦ η s₀) atTop (𝓝 (mdp.returnDist s₀)) := by
      simpa [hconst] using mdp.tendsto_iterate_dbo_returnDist hlog η s₀
    exact tendsto_nhds_unique tendsto_const_nhds ht1
  · rintro rfl
    exact mdp.dbo_returnDist hlog

end WeakConvergence

end DistributionalMDP

end Papers.arxiv_2407_14175
