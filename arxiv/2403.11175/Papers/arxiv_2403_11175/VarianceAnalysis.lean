module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingru Li, Zhi-Quan Luo, "Prior-dependent
   analysis of posterior sampling reinforcement learning with function approximation",
   arXiv:2403.11175 (v1), https://arxiv.org/abs/2403.11175v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Moments.ConditionalCovariance
public import Mathlib.Probability.CondVar
public import Mathlib.Probability.Process.Filtration
public import Papers.arxiv_2403_11175.MDP
public import Papers.arxiv_2403_11175.PSRLProcess
public import Papers.arxiv_2403_11175.PSRLCondIndep
public import Papers.arxiv_2403_11175.PSRLValueDecomp
public import Papers.arxiv_2403_11175.PSRLPosteriorVar

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Cumulative Value Variance, Variance Difference, and Horizon-Scale Clipped Variance

Formalization in Lean with standard axioms of the trajectory and PSRL cumulative true-value
variance identities,
the conditional variance difference bound between virtual and true value functions, and the
horizon-scale clipped cumulative variance bound
( Case 1) from Yingru Li and Zhi-Quan Luo,
*"Prior-dependent analysis of posterior sampling reinforcement learning with function
approximation"* (`arXiv:2403.11175v1`).

## Main declarations

- `Papers.arxiv_2403_11175.measurable_valFun_of_isLinearMixture`: parametric joint
  measurability of `valFun` over linear mixture MDPs.
- `Papers.arxiv_2403_11175.sum_true_value_variance_traj`,
  `Papers.arxiv_2403_11175.sum_true_value_variance_traj_zero`: trajectory law-of-total-variance
  recursion along `trajMeasureMDP`.
- `Papers.arxiv_2403_11175.sum_true_value_variance_psrl`,
  `Papers.arxiv_2403_11175.sum_true_value_variance_psrl_zero`,
  `Papers.arxiv_2403_11175.cor_sum_true_value_variance`: PSRL cumulative true-value variance
  identity and $L H^2$ upper bound.
- `Papers.arxiv_2403_11175.var_virtual_sub_var_true_le`: conditional variance difference bound
  between virtual and true values.
- `Papers.arxiv_2403_11175.stageVar_clipped_horizon_ae_eq`,
  `Papers.arxiv_2403_11175.prop_sum_virtual_value_variance_horizon`: horizon-scale ($\sigma_{\min}
  = H$) clipped variance simplification and $L H^3$ bound (
  Case 1).

## Source correspondence

- `appendix/tech_proof.tex`: ,
  , .
- `sections/sketch.tex`:  (Case 1, $\sigma_{\min} = H$).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2403_11175

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

/-! ### 1. Conditional Variance and Linear Mixture Measurability Helpers -/

section VarianceHelpers

private lemma memLp_of_abs_le_m {Ω : Type*} [m₀ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Measurable f) (C : ℝ) (hbdd : ∀ ω, |f ω| ≤ C) :
    MemLp f 2 μ :=
  MemLp.of_bound hf.aestronglyMeasurable (max C 0) <| Eventually.of_forall fun ω ↦ by
    rw [Real.norm_eq_abs]
    exact (hbdd ω).trans (le_max_left C 0)

private lemma measurable_prodMk_m {Ω α β : Type*} {m : MeasurableSpace Ω} [MeasurableSpace α]
    [MeasurableSpace β] {f : Ω → α} {g : Ω → β} (hf : Measurable[m] f) (hg : Measurable[m] g) :
    Measurable[m] (fun ω ↦ (f ω, g ω)) := by
  let : MeasurableSpace Ω := m; exact hf.prodMk hg

private lemma measurable_comp_m {Ω α β : Type*} {m : MeasurableSpace Ω} [MeasurableSpace α]
    [MeasurableSpace β] {f : Ω → α} {g : α → β} (hg : Measurable g) (hf : Measurable[m] f) :
    Measurable[m] (fun ω ↦ g (f ω)) := by
  let : MeasurableSpace Ω := m; exact hg.comp hf

private lemma measurable_inner_m {Ω : Type*} {m : MeasurableSpace Ω} {d : ℕ}
    {f g : Ω → EuclideanSpace ℝ (Fin d)} (hf : Measurable[m] f) (hg : Measurable[m] g) :
    Measurable[m] (fun ω ↦ ⟪f ω, g ω⟫) := by
  let : MeasurableSpace Ω := m
  exact (continuous_inner (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin d))).measurable.comp (hf.prodMk hg)

private lemma measurable_of_comap_le_m {Ω α : Type*} {m : MeasurableSpace Ω} [MeasurableSpace α]
    {f : Ω → α} (hf : MeasurableSpace.comap f inferInstance ≤ m) : Measurable[m] f := by
  let : MeasurableSpace Ω := m; exact Measurable.of_comap_le hf

private lemma condVar_congr_ae' {Ω : Type*} {m₀ m : MeasurableSpace Ω} {μ : Measure[m₀] Ω}
    {X X' : Ω → ℝ} (hX : X =ᵐ[μ] X') :
    Var[X; μ | m] =ᵐ[μ] Var[X'; μ | m] := by
  rw [← condCov_self, ← condCov_self]
  exact condCov_congr_ae hX hX

private lemma condVar_add_stronglyMeasurable_left_ae {Ω : Type*} {m₀ m : MeasurableSpace Ω}
    {μ : Measure[m₀] Ω} (hm : m ≤ m₀) [IsFiniteMeasure μ] {X Z : Ω → ℝ}
    (hZ_sm : StronglyMeasurable[m] Z) (hZ_lp : MemLp Z 2 μ) (hX_lp : MemLp X 2 μ) :
    Var[Z + X; μ | m] =ᵐ[μ] Var[X; μ | m] := by
  have h0 : Var[Z; μ | m] = 0 := condVar_of_stronglyMeasurable_eq_zero (hm := hm) hZ_sm
    (hZ_lp.integrable one_le_two)
  have hc0 : cov[Z, X; μ | m] = 0 := condCov_of_stronglyMeasurable_left (hm := hm) hZ_sm
    (hZ_lp.integrable one_le_two)
  filter_upwards [condVar_add_ae (m := m) hZ_lp hX_lp] with ω hω
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hω
  rw [hω, h0, hc0]
  simp

private lemma condVar_le_of_mem_Icc {Ω : Type*} {m₀ m : MeasurableSpace Ω} {μ : Measure[m₀] Ω}
    (hm : m ≤ m₀) [IsFiniteMeasure μ] {X : Ω → ℝ} (hX_lp : MemLp X 2 μ) {C : ℝ} (hC : 0 ≤ C)
    (hbdd : ∀ ω, X ω ∈ Set.Icc (0 : ℝ) C) :
    Var[X; μ | m] ≤ᵐ[μ] fun _ ↦ C ^ 2 := by
  have hpyth := condExp_sub_sq_ae_eq (μ := μ) hm hX_lp (memLp_const (0 : ℝ))
    (stronglyMeasurable_const (b := (0 : ℝ))).aestronglyMeasurable
  have hsub0 : (X - fun _ : Ω ↦ (0 : ℝ)) ^ 2 = X ^ 2 := by ext ω; simp
  rw [hsub0] at hpyth
  have hle : X ^ 2 ≤ᵐ[μ] fun _ ↦ C ^ 2 := Eventually.of_forall fun ω ↦
    sq_le_sq' (by linarith [(hbdd ω).1, hC]) (hbdd ω).2
  have hmono := condExp_mono (m := m) hX_lp.integrable_sq (integrable_const (C ^ 2)) hle
  filter_upwards [hpyth, hmono] with ω h1 h2
  rw [condExp_const hm (C ^ 2)] at h2
  have h2' : μ[X ^ 2 | m] ω ≤ C ^ 2 := h2
  simp only [Pi.add_apply, Pi.pow_apply, Pi.sub_apply, sub_zero] at h1
  have hsq_nn : 0 ≤ μ[X | m] ω ^ 2 := sq_nonneg _
  linarith

private lemma measurable_piLE_coord {S : Type*} [MeasurableSpace S] {i k : ℕ} (hik : i ≤ k) :
    Measurable[MeasureTheory.Filtration.piLE k] (fun traj : ℕ → S ↦ traj i) := by
  rw [MeasureTheory.Filtration.piLE_eq_comap_frestrictLe]
  have heq : (fun traj : ℕ → S ↦ traj i) =
      (fun u : Π _ : Finset.Iic k, S ↦ u ⟨i, Finset.mem_Iic.mpr hik⟩) ∘
        Preorder.frestrictLe k := rfl
  rw [heq]
  exact (measurable_pi_apply _).comp (Measurable.of_comap_le le_rfl)

private lemma filter_ge_split_insert {H : ℕ} (j : Fin H) :
    Finset.univ.filter (fun r : Fin H ↦ j.1 ≤ r.1) =
      insert j (Finset.univ.filter (fun r : Fin H ↦ j.1 + 1 ≤ r.1)) ∧
    j ∉ Finset.univ.filter (fun r : Fin H ↦ j.1 + 1 ≤ r.1) := by
  refine ⟨?_, ?_⟩
  · ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]
    omega

private lemma filter_zero_eq_univ {H : ℕ} :
    Finset.univ.filter (fun r : Fin H ↦ 0 ≤ r.1) = Finset.univ := by
  ext r; simp

private def linValFunV {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {H d : ℕ}
    (ν : Measure S) (φ : Fin H → S → A → S → EuclideanSpace ℝ (Fin d))
    (rew : Fin H → S → A → ℝ) (θ : Fin H → EuclideanSpace ℝ (Fin d))
    (π : DetPolicy S A H) (j : ℕ) (s : S) : ℝ :=
  if hj : j < H then
    max 0 (min (H : ℝ)
      (rew ⟨j, hj⟩ s (π.act ⟨j, hj⟩ s) +
        ⟪θ ⟨j, hj⟩, valueCorFeat ν φ (linValFunV ν φ rew θ π (j + 1))
          ⟨j, hj⟩ s (π.act ⟨j, hj⟩ s)⟫))
  else 0
termination_by H - j

private lemma valFun_eq_linValFunV {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {H d : ℕ}
    (ν : Measure S) (φ : Fin H → S → A → S → EuclideanSpace ℝ (Fin d))
    (rew : Fin H → S → A → ℝ) (M : FiniteHorizonMDP S A H)
    (θ : Fin H → EuclideanSpace ℝ (Fin d))
    (hlin : IsLinearMixtureKernel ν φ M θ) (hrew : M.reward = rew)
    (π : DetPolicy S A H) (j : ℕ) (s : S) :
    valFun M π j s = linValFunV ν φ rew θ π j s := by
  by_cases hj : j < H
  · rw [valFun_succ_of_lt M π hj s, linValFunV, dite_eq_left hj, hrew]
    have ih : valFun M π (j + 1) = linValFunV ν φ rew θ π (j + 1) :=
      funext fun s' ↦ valFun_eq_linValFunV ν φ rew M θ hlin hrew π (j + 1) s'
    have hker : kernelOp M (valFun M π (j + 1)) ⟨j, hj⟩ s (π.act ⟨j, hj⟩ s) =
        ⟪θ ⟨j, hj⟩, valueCorFeat ν φ (linValFunV ν φ rew θ π (j + 1))
          ⟨j, hj⟩ s (π.act ⟨j, hj⟩ s)⟫ := by
      rw [kernelOp_apply, ← ih]
      exact hlin ⟨j, hj⟩ s (π.act ⟨j, hj⟩ s) (valFun M π (j + 1)) (measurable_valFun M π (j + 1))
        ⟨(H : ℝ), fun y ↦ by
          have hy := valFun_mem_Icc M π (j + 1) y
          rw [abs_of_nonneg hy.1]
          exact hy.2⟩
    have hmem := valFun_mem_Icc M π j s
    rw [valFun_succ_of_lt M π hj s, hrew, hker] at hmem
    rw [hker, min_eq_right hmem.2, max_eq_right hmem.1]
  · rw [valFun_ge_horizon M π (not_lt.mp hj) s, linValFunV, dite_eq_right hj]
termination_by H - j

private lemma measurable_linValFunV_param {S A Θ Pol : Type*} [MeasurableSpace S]
    [MeasurableSpace A] [MeasurableSpace Θ] [MeasurableSpace Pol] {H d : ℕ}
    (ν : Measure S) [SFinite ν] (φ : Fin H → S → A → S → EuclideanSpace ℝ (Fin d))
    (hφ : ∀ h, Measurable (fun q : S × A × S ↦ φ h q.1 q.2.1 q.2.2))
    (rew : Fin H → S → A → ℝ) (hrew : ∀ h, Measurable (fun q : S × A ↦ rew h q.1 q.2))
    (evalPol : Pol → DetPolicy S A H)
    (heval : ∀ h, Measurable (fun q : Pol × S ↦ (evalPol q.1).act h q.2))
    {θ : Θ → Fin H → EuclideanSpace ℝ (Fin d)} (hθ : Measurable θ)
    {p : Θ → Pol} (hp : Measurable p) (j : ℕ) :
    Measurable (fun q : Θ × S ↦ linValFunV ν φ rew (θ q.1) (evalPol (p q.1)) j q.2) := by
  by_cases hj : j < H
  · have heq :
        (fun q : Θ × S ↦ linValFunV ν φ rew (θ q.1) (evalPol (p q.1)) j q.2) =
        fun q : Θ × S ↦ max 0 (min (H : ℝ)
          (rew ⟨j, hj⟩ q.2 ((evalPol (p q.1)).act ⟨j, hj⟩ q.2) +
            ⟪θ q.1 ⟨j, hj⟩, valueCorFeat ν φ
              (linValFunV ν φ rew (θ q.1) (evalPol (p q.1)) (j + 1))
              ⟨j, hj⟩ q.2 ((evalPol (p q.1)).act ⟨j, hj⟩ q.2)⟫)) := by
      ext q; rw [linValFunV, dite_eq_left hj]
    rw [heq]
    have ih := measurable_linValFunV_param ν φ hφ rew hrew evalPol heval hθ hp (j + 1)
    have hact : Measurable (fun q : Θ × S ↦ (evalPol (p q.1)).act ⟨j, hj⟩ q.2) :=
      (heval ⟨j, hj⟩).comp ((hp.comp measurable_fst).prodMk measurable_snd)
    have hrew_q : Measurable (fun q : Θ × S ↦
        rew ⟨j, hj⟩ q.2 ((evalPol (p q.1)).act ⟨j, hj⟩ q.2)) :=
      (hrew ⟨j, hj⟩).comp (measurable_snd.prodMk hact)
    have hV : Measurable (Function.uncurry
        (fun (q : Θ × S) (y : S) ↦
          linValFunV ν φ rew (θ q.1) (evalPol (p q.1)) (j + 1) y)) :=
      ih.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    have hfeat := measurable_valueCorFeat_param ν φ hφ ⟨j, hj⟩ measurable_snd hact hV
    have hθj : Measurable (fun q : Θ × S ↦ θ q.1 ⟨j, hj⟩) :=
      (measurable_pi_apply ⟨j, hj⟩).comp (hθ.comp measurable_fst)
    have hinner : Measurable (fun q : Θ × S ↦
        ⟪θ q.1 ⟨j, hj⟩, valueCorFeat ν φ
          (linValFunV ν φ rew (θ q.1) (evalPol (p q.1)) (j + 1))
          ⟨j, hj⟩ q.2 ((evalPol (p q.1)).act ⟨j, hj⟩ q.2)⟫) :=
      (continuous_inner (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin d))).measurable.comp
        (hθj.prodMk hfeat)
    exact (continuous_const.max (continuous_const.min continuous_id)).measurable.comp
      (hrew_q.add hinner)
  · have heq : (fun q : Θ × S ↦ linValFunV ν φ rew (θ q.1) (evalPol (p q.1)) j q.2) =
        fun _ ↦ 0 := by ext q; rw [linValFunV, dite_eq_right hj]
    rw [heq]; exact measurable_const
termination_by H - j

/-- Joint parametric measurability of `valFun` over linear mixture MDPs with shared reward
function. -/
lemma measurable_valFun_of_isLinearMixture {S A Θ Pol : Type*} [MeasurableSpace S]
    [MeasurableSpace A] [MeasurableSpace Pol] {H d : ℕ}
    (ν : Measure S) [SFinite ν] (φ : Fin H → S → A → S → EuclideanSpace ℝ (Fin d))
    (hφ : ∀ h, Measurable (fun q : S × A × S ↦ φ h q.1 q.2.1 q.2.2))
    (M_lin : (Fin H → EuclideanSpace ℝ (Fin d)) → FiniteHorizonMDP S A H)
    (hM_rew : ∀ θ₁ θ₂, (M_lin θ₁).reward = (M_lin θ₂).reward)
    (evalPol : Pol → DetPolicy S A H)
    (heval : ∀ h, Measurable (fun q : Pol × S ↦ (evalPol q.1).act h q.2))
    (m : MeasurableSpace Θ) {θ : Θ → Fin H → EuclideanSpace ℝ (Fin d)}
    (hθ : Measurable[m] θ) {p : Θ → Pol} (hp : Measurable[m] p)
    (hlin : ∀ ω, IsLinearMixtureKernel ν φ (M_lin (θ ω)) (θ ω)) (j : ℕ) :
    @Measurable (Θ × S) ℝ (m.prod inferInstance) inferInstance
      (fun q ↦ valFun (M_lin (θ q.1)) (evalPol (p q.1)) j q.2) := by
  have heq :
      (fun q : Θ × S ↦ valFun (M_lin (θ q.1)) (evalPol (p q.1)) j q.2) =
      fun q : Θ × S ↦ linValFunV ν φ (M_lin 0).reward (θ q.1) (evalPol (p q.1)) j q.2 := by
    ext q
    exact valFun_eq_linValFunV ν φ (M_lin 0).reward (M_lin (θ q.1)) (θ q.1) (hlin q.1)
      (hM_rew (θ q.1) 0) (evalPol (p q.1)) j q.2
  rw [heq]
  exact @measurable_linValFunV_param S A Θ Pol _ _ m _ H d ν _ φ hφ (M_lin 0).reward
    (M_lin 0).measurable_reward evalPol heval θ hθ p hp j

end VarianceHelpers

/-! ### 2. Trajectory Law of Total Variance -/

section TrajectoryTotalVariance

private lemma condExp_valFun_trajMeasureMDP {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    {H : ℕ} (M : FiniteHorizonMDP S A H) (π : DetPolicy S A H) (j : Fin H) :
    (trajMeasureMDP M π)[fun traj ↦ valFun M π (j.1 + 1) (traj (j.1 + 1)) |
        MeasureTheory.Filtration.piLE j.1] =ᵐ[trajMeasureMDP M π]
      fun traj ↦ kernelOp M (valFun M π (j.1 + 1)) j (traj j.1) (π.act j (traj j.1)) := by
  let μ := trajMeasureMDP M π
  let mj : MeasurableSpace (ℕ → S) := MeasureTheory.Filtration.piLE j.1
  let Δ : (ℕ → S) → S → ℝ := fun _ y ↦ valFun M π (j.1 + 1) y
  have hΔ_meas : Measurable[mj.prod inferInstance] (Function.uncurry Δ) := by
    let : MeasurableSpace (ℕ → S) := mj
    exact (measurable_valFun M π (j.1 + 1)).comp measurable_snd
  have hΔ_bdd : ∃ C : ℝ, ∀ traj y, |Δ traj y| ≤ C := ⟨(H : ℝ), fun _ y ↦ by
    have hy := valFun_mem_Icc M π (j.1 + 1) y
    rw [abs_of_nonneg hy.1]
    exact hy.2⟩
  have hmd := condExp_stage_martingaleDiff M π j hΔ_meas hΔ_bdd
  let ker : (ℕ → S) → ℝ := fun traj ↦
    kernelOp M (valFun M π (j.1 + 1)) j (traj j.1) (π.act j (traj j.1))
  let ev : (ℕ → S) → ℝ := fun traj ↦ valFun M π (j.1 + 1) (traj (j.1 + 1))
  have hker_sm : StronglyMeasurable[mj] ker :=
    ((measurable_kernelOp_policy M π j (measurable_valFun M π (j.1 + 1))).comp
      (measurable_piLE_coord le_rfl)).stronglyMeasurable
  have hker_int : Integrable ker μ := by
    refine Integrable.mono' (integrable_const (H : ℝ))
      (hker_sm.mono (MeasureTheory.Filtration.piLE.le j.1)).aestronglyMeasurable
      (Eventually.of_forall fun traj ↦ ?_)
    have hm := kernelOp_mem_Icc M j (traj j.1) (π.act j (traj j.1))
      fun y ↦ valFun_mem_Icc M π (j.1 + 1) y
    rw [Real.norm_eq_abs, abs_of_nonneg hm.1]
    exact hm.2
  have hev_int : Integrable ev μ := by
    refine Integrable.mono' (integrable_const (H : ℝ))
      ((measurable_valFun M π (j.1 + 1)).comp (measurable_pi_apply _)).aestronglyMeasurable
      (Eventually.of_forall fun traj ↦ ?_)
    have hm := valFun_mem_Icc M π (j.1 + 1) (traj (j.1 + 1))
    rw [Real.norm_eq_abs, abs_of_nonneg hm.1]
    exact hm.2
  have hce_ker : μ[ker | mj] = ker :=
    condExp_of_stronglyMeasurable (MeasureTheory.Filtration.piLE.le j.1) hker_sm hker_int
  filter_upwards [hmd, condExp_sub hker_int hev_int mj] with traj h0 hsub
  have h0' : μ[ker - ev | mj] traj = 0 := h0
  rw [hsub, Pi.sub_apply, hce_ker, sub_eq_zero] at h0'
  exact h0'.symm

private def trajRewSum {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {H : ℕ}
    (M : FiniteHorizonMDP S A H) (π : DetPolicy S A H) (r : Fin (H + 1)) (traj : ℕ → S) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin H ↦ r.1 ≤ j.1),
    M.reward j (traj j.1) (π.act j (traj j.1))

private lemma sum_true_value_variance_traj_aux {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    {H : ℕ} (M : FiniteHorizonMDP S A H) (π : DetPolicy S A H) :
    ∀ (n : ℕ) (k : Fin (H + 1)), H - k.1 = n →
      let μ := trajMeasureMDP M π
      μ[trajRewSum M π k | MeasureTheory.Filtration.piLE k.1] =ᵐ[μ]
        (fun traj ↦ valFun M π k.1 (traj k.1)) ∧
      Var[trajRewSum M π k; μ | MeasureTheory.Filtration.piLE k.1] =ᵐ[μ]
        μ[fun traj ↦ ∑ j ∈ Finset.univ.filter (fun j : Fin H ↦ k.1 ≤ j.1),
            Var[fun traj' ↦ valFun M π (j.1 + 1) (traj' (j.1 + 1));
              μ | MeasureTheory.Filtration.piLE j.1] traj |
          MeasureTheory.Filtration.piLE k.1] := by
  intro n
  let μ := trajMeasureMDP M π
  let stageV : Fin H → (ℕ → S) → ℝ := fun j traj ↦
    Var[fun traj' ↦ valFun M π (j.1 + 1) (traj' (j.1 + 1));
      μ | MeasureTheory.Filtration.piLE j.1] traj
  have hrew_meas : ∀ (j : Fin H) (t : ℕ) (_ : j.1 ≤ t),
      Measurable[MeasureTheory.Filtration.piLE t]
        (fun traj : ℕ → S ↦ M.reward j (traj j.1) (π.act j (traj j.1))) := by
    intro j t hjt
    let : MeasurableSpace (ℕ → S) := MeasureTheory.Filtration.piLE t
    have hs := measurable_piLE_coord (S := S) hjt
    exact (M.measurable_reward j).comp (hs.prodMk ((π.measurable_act j).comp hs))
  have hrewSum_lp : ∀ r : Fin (H + 1), MemLp (trajRewSum M π r) 2 μ := fun r ↦ by
    refine memLp_of_abs_le_m ?_ (H : ℝ) fun traj ↦ ?_
    · refine Finset.measurable_sum _ fun j _ ↦ ?_
      exact (hrew_meas j j.1 le_rfl).mono (MeasureTheory.Filtration.piLE.le j.1) le_rfl
    · have hsum_nn : 0 ≤ trajRewSum M π r traj := Finset.sum_nonneg fun j _ ↦
        (M.reward_mem_Icc j (traj j.1) (π.act j (traj j.1))).1
      rw [abs_of_nonneg hsum_nn]
      calc trajRewSum M π r traj
          ≤ ∑ _j ∈ Finset.univ.filter (fun j : Fin H ↦ r.1 ≤ j.1), (1 : ℝ) :=
            Finset.sum_le_sum fun j _ ↦ (M.reward_mem_Icc j (traj j.1) (π.act j (traj j.1))).2
        _ ≤ ∑ _j : Fin H, (1 : ℝ) := Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.filter_subset _ _) fun _ _ _ ↦ zero_le_one
        _ = (H : ℝ) := by simp
  have hval_lp : ∀ r : ℕ, MemLp (fun traj : ℕ → S ↦ valFun M π r (traj r)) 2 μ := fun r ↦ by
    refine memLp_of_abs_le_m ((measurable_valFun M π r).comp (measurable_pi_apply r)) (H : ℝ)
      fun traj ↦ ?_
    have hm := valFun_mem_Icc M π r (traj r)
    rw [abs_of_nonneg hm.1]
    exact hm.2
  induction n with
  | zero =>
    intro k hk
    have hkH : k.1 = H := by omega
    have hfil : Finset.univ.filter (fun j : Fin H ↦ k.1 ≤ j.1) = ∅ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_le]; omega
    have hrew0 : trajRewSum M π k = 0 := by ext traj; simp [trajRewSum, hfil]
    have hval0 : (fun traj : ℕ → S ↦ valFun M π k.1 (traj k.1)) = 0 := by
      ext traj; simp [hkH, valFun_horizon]
    have hsum0 : (fun traj ↦ ∑ j ∈ Finset.univ.filter (fun j : Fin H ↦ k.1 ≤ j.1),
        stageV j traj) = 0 := by ext traj; simp [hfil]
    change μ[trajRewSum M π k | MeasureTheory.Filtration.piLE k.1] =ᵐ[μ] _ ∧
      Var[trajRewSum M π k; μ | MeasureTheory.Filtration.piLE k.1] =ᵐ[μ]
        μ[fun traj ↦ ∑ j ∈ Finset.univ.filter (fun j : Fin H ↦ k.1 ≤ j.1), stageV j traj |
          MeasureTheory.Filtration.piLE k.1]
    rw [hrew0, hval0, hsum0, condExp_zero, condVar_zero]
    exact ⟨EventuallyEq.rfl, EventuallyEq.rfl⟩
  | succ n ih =>
    intro k hk
    have hk_lt : k.1 < H := by omega
    let j : Fin H := ⟨k.1, hk_lt⟩
    have hk_eq : k = j.castSucc := Fin.ext rfl
    obtain ⟨ih_ce, ih_var⟩ := ih j.succ (by simp [j]; omega)
    simp only [Fin.val_succ] at ih_ce ih_var
    obtain ⟨hsplit, hj_nmem⟩ := filter_ge_split_insert j
    let rj : (ℕ → S) → ℝ := fun traj ↦ M.reward j (traj j.1) (π.act j (traj j.1))
    have hrew_split : trajRewSum M π j.castSucc = rj + trajRewSum M π j.succ := by
      ext traj
      change ∑ r ∈ Finset.univ.filter (fun r : Fin H ↦ j.1 ≤ r.1),
          M.reward r (traj r.1) (π.act r (traj r.1)) =
        rj traj + ∑ r ∈ Finset.univ.filter (fun r : Fin H ↦ j.1 + 1 ≤ r.1),
          M.reward r (traj r.1) (π.act r (traj r.1))
      rw [hsplit, Finset.sum_insert hj_nmem]
    have hrj_sm_j : StronglyMeasurable[MeasureTheory.Filtration.piLE j.1] rj :=
      (hrew_meas j j.1 le_rfl).stronglyMeasurable
    have hrj_sm_j1 : StronglyMeasurable[MeasureTheory.Filtration.piLE (j.1 + 1)] rj :=
      (hrew_meas j (j.1 + 1) (Nat.le_succ j.1)).stronglyMeasurable
    have hrj_lp : MemLp rj 2 μ := memLp_of_abs_le_m
      (hrj_sm_j.measurable.mono (MeasureTheory.Filtration.piLE.le j.1) le_rfl) (1 : ℝ)
      fun traj ↦ by
        have hm := M.reward_mem_Icc j (traj j.1) (π.act j (traj j.1))
        rw [abs_of_nonneg hm.1]
        exact hm.2
    have hm_j : (MeasureTheory.Filtration.piLE j.1 : MeasurableSpace (ℕ → S)) ≤
        (MeasurableSpace.pi : MeasurableSpace (ℕ → S)) :=
      MeasureTheory.Filtration.piLE.le j.1
    have hm_j1 : (MeasureTheory.Filtration.piLE (j.1 + 1) : MeasurableSpace (ℕ → S)) ≤
        (MeasurableSpace.pi : MeasurableSpace (ℕ → S)) :=
      MeasureTheory.Filtration.piLE.le (j.1 + 1)
    have hm_jj1 : (MeasureTheory.Filtration.piLE j.1 : MeasurableSpace (ℕ → S)) ≤
        MeasureTheory.Filtration.piLE (j.1 + 1) :=
      MeasureTheory.Filtration.piLE.mono (Nat.le_succ j.1)
    have hce_j1 : μ[trajRewSum M π j.castSucc | MeasureTheory.Filtration.piLE (j.1 + 1)] =ᵐ[μ]
        rj + fun traj ↦ valFun M π (j.1 + 1) (traj (j.1 + 1)) := by
      rw [hrew_split]
      have hrj_ce : μ[rj | MeasureTheory.Filtration.piLE (j.1 + 1)] = rj :=
        condExp_of_stronglyMeasurable hm_j1 hrj_sm_j1 (hrj_lp.integrable one_le_two)
      filter_upwards [condExp_add (hrj_lp.integrable one_le_two)
        ((hrewSum_lp j.succ).integrable one_le_two) (MeasureTheory.Filtration.piLE (j.1 + 1)),
        ih_ce] with traj h1 h2
      rw [h1, Pi.add_apply, hrj_ce, h2]
      rfl
    have hce_j : μ[trajRewSum M π j.castSucc | MeasureTheory.Filtration.piLE j.1] =ᵐ[μ]
        fun traj ↦ valFun M π j.1 (traj j.1) := by
      have hrj_ce_j : μ[rj | MeasureTheory.Filtration.piLE j.1] = rj :=
        condExp_of_stronglyMeasurable hm_j hrj_sm_j (hrj_lp.integrable one_le_two)
      have htower := condExp_condExp_of_le (μ := μ) (f := trajRewSum M π j.castSucc) hm_jj1 hm_j1
      filter_upwards [htower, condExp_congr_ae (m := MeasureTheory.Filtration.piLE j.1) hce_j1,
        condExp_add (hrj_lp.integrable one_le_two) ((hval_lp (j.1 + 1)).integrable one_le_two)
          (MeasureTheory.Filtration.piLE j.1),
        condExp_valFun_trajMeasureMDP M π j] with traj ht hc ha hv
      rw [← ht, hc, ha, Pi.add_apply, hrj_ce_j, hv, valFun_succ_of_lt M π j.2 (traj j.1)]
    have hvar_j1 : Var[trajRewSum M π j.castSucc; μ | MeasureTheory.Filtration.piLE (j.1 + 1)] =ᵐ[μ]
        μ[fun traj ↦ ∑ r ∈ Finset.univ.filter (fun r : Fin H ↦ j.1 + 1 ≤ r.1), stageV r traj |
          MeasureTheory.Filtration.piLE (j.1 + 1)] := by
      rw [hrew_split]
      exact (condVar_add_stronglyMeasurable_left_ae hm_j1 hrj_sm_j1 hrj_lp
        (hrewSum_lp j.succ)).trans ih_var
    have hvar_ce : Var[μ[trajRewSum M π j.castSucc | MeasureTheory.Filtration.piLE (j.1 + 1)];
          μ | MeasureTheory.Filtration.piLE j.1] =ᵐ[μ] stageV j := by
      have h1 := condVar_congr_ae' (m := MeasureTheory.Filtration.piLE j.1) hce_j1
      have h2 := condVar_add_stronglyMeasurable_left_ae hm_j hrj_sm_j hrj_lp (hval_lp (j.1 + 1))
      exact h1.trans h2
    have hstage_int : ∀ r : Fin H, Integrable (stageV r) μ := fun _ ↦ integrable_condVar
    have htail_int : Integrable (fun traj ↦
        ∑ r ∈ Finset.univ.filter (fun r : Fin H ↦ j.1 + 1 ≤ r.1), stageV r traj) μ :=
      integrable_finsetSum _ fun r _ ↦ hstage_int r
    have hlotv := condExp_condVar_add_condVar_condExp hm_jj1 hm_j1 (hrewSum_lp j.castSucc)
    have htower_v := condExp_condExp_of_le (μ := μ) (f := fun traj ↦
        ∑ r ∈ Finset.univ.filter (fun r : Fin H ↦ j.1 + 1 ≤ r.1), stageV r traj) hm_jj1 hm_j1
    have hce_j_self : μ[stageV j | MeasureTheory.Filtration.piLE j.1] = stageV j :=
      condExp_of_stronglyMeasurable hm_j stronglyMeasurable_condVar (hstage_int j)
    have hsum_add : (fun traj ↦ ∑ r ∈ Finset.univ.filter (fun r : Fin H ↦ j.1 ≤ r.1),
        stageV r traj) = stageV j + fun traj ↦
          ∑ r ∈ Finset.univ.filter (fun r : Fin H ↦ j.1 + 1 ≤ r.1), stageV r traj := by
      ext traj
      dsimp only [Pi.add_apply]
      rw [hsplit, Finset.sum_insert hj_nmem]
    have hvar_j : Var[trajRewSum M π j.castSucc; μ | MeasureTheory.Filtration.piLE j.1] =ᵐ[μ]
        μ[fun traj ↦ ∑ r ∈ Finset.univ.filter (fun r : Fin H ↦ j.1 ≤ r.1), stageV r traj |
          MeasureTheory.Filtration.piLE j.1] := by
      filter_upwards [hlotv, condExp_congr_ae (m := MeasureTheory.Filtration.piLE j.1) hvar_j1,
        htower_v, hvar_ce, condExp_add (hstage_int j) htail_int
          (MeasureTheory.Filtration.piLE j.1)] with traj htv hc1 htw hvc hadd
      have htv' : μ[Var[trajRewSum M π j.castSucc; μ | MeasureTheory.Filtration.piLE (j.1 + 1)] |
            MeasureTheory.Filtration.piLE j.1] traj +
          Var[μ[trajRewSum M π j.castSucc | MeasureTheory.Filtration.piLE (j.1 + 1)];
            μ | MeasureTheory.Filtration.piLE j.1] traj =
          Var[trajRewSum M π j.castSucc; μ | MeasureTheory.Filtration.piLE j.1] traj := htv
      rw [← htv', hc1, htw, hvc]
      rw [hsum_add, hadd, Pi.add_apply, hce_j_self]
      ring
    rw [hk_eq]
    exact ⟨hce_j, hvar_j⟩

/-- Trajectory law of total variance recursion:
for any finite-horizon MDP `M`, deterministic policy `π`, and stage `h`, the conditional
variance of the suffix reward sum given `piLE h` equals the conditional expectation of the sum of
one-step conditional variances of future value functions. -/
theorem sum_true_value_variance_traj {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    {H : ℕ} (M : FiniteHorizonMDP S A H) (π : DetPolicy S A H) (h : Fin (H + 1)) :
    Var[fun traj : ℕ → S ↦ ∑ j ∈ Finset.univ.filter (fun j : Fin H ↦ h.1 ≤ j.1),
        M.reward j (traj j.1) (π.act j (traj j.1));
      trajMeasureMDP M π | MeasureTheory.Filtration.piLE h.1] =ᵐ[trajMeasureMDP M π]
      (trajMeasureMDP M π)[fun traj : ℕ → S ↦
          ∑ j ∈ Finset.univ.filter (fun j : Fin H ↦ h.1 ≤ j.1),
            Var[fun traj' ↦ valFun M π (j.1 + 1) (traj' (j.1 + 1));
              trajMeasureMDP M π | MeasureTheory.Filtration.piLE j.1] traj |
        MeasureTheory.Filtration.piLE h.1] :=
  (sum_true_value_variance_traj_aux M π (H - h.1) h rfl).2

/-- Stage-`0` trajectory law of total variance. -/
theorem sum_true_value_variance_traj_zero {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    {H : ℕ} (M : FiniteHorizonMDP S A H) (π : DetPolicy S A H) :
    Var[fun traj : ℕ → S ↦ ∑ j : Fin H, M.reward j (traj j.1) (π.act j (traj j.1));
      trajMeasureMDP M π | MeasureTheory.Filtration.piLE 0] =ᵐ[trajMeasureMDP M π]
      (trajMeasureMDP M π)[fun traj : ℕ → S ↦
          ∑ j : Fin H, Var[fun traj' ↦ valFun M π (j.1 + 1) (traj' (j.1 + 1));
            trajMeasureMDP M π | MeasureTheory.Filtration.piLE j.1] traj |
        MeasureTheory.Filtration.piLE 0] := by
  have h := sum_true_value_variance_traj M π 0
  have hfil : Finset.univ.filter (fun j : Fin H ↦ (0 : Fin (H + 1)).1 ≤ j.1) = Finset.univ := by
    ext j; simp
  rw [hfil] at h
  simpa only [Fin.val_zero] using h

end TrajectoryTotalVariance

/-! ### 3. PSRL Cumulative True-Value Variance and Upper Bound -/

private def psrlRewSum {S A Ω : Type*} [MeasurableSpace S] [MeasurableSpace A] {L H d : ℕ}
    (M_lin : (Fin H → EuclideanSpace ℝ (Fin d)) → FiniteHorizonMDP S A H)
    (θStar : Fin H → Ω → EuclideanSpace ℝ (Fin d))
    (s : Fin L → Fin (H + 1) → Ω → S) (a : Fin L → Fin H → Ω → A)
    (ℓ : Fin L) (r : Fin (H + 1)) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin H ↦ r.1 ≤ j.1),
    (M_lin (fun u ↦ θStar u ω)).reward j (s ℓ j.castSucc ω) (a ℓ j ω)

section PSRLTrueValueVariance

variable {S A Ω 𝒰 Pol 𝒱 : Type*} [MeasurableSpace S] [MeasurableSpace A]
  [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace 𝒰]
  [MeasurableSpace Pol] [MeasurableSpace 𝒱] {L H d : ℕ} {ν : Measure S}
  {φ : Fin H → S → A → S → EuclideanSpace ℝ (Fin d)}
  {M_lin : (Fin H → EuclideanSpace ℝ (Fin d)) → FiniteHorizonMDP S A H}
  {evalPol : Pol → DetPolicy S A H} {evalVal : 𝒱 → S → ℝ} {P : Measure Ω}
  [IsProbabilityMeasure P] {θStar : Fin H → Ω → EuclideanSpace ℝ (Fin d)} {U : Fin L → Ω → 𝒰}
  {θHat : Fin L → Fin H → Ω → EuclideanSpace ℝ (Fin d)} {π : Fin L → Ω → Pol}
  {Vhat : Fin L → Fin (H + 2) → Ω → 𝒱} {s : Fin L → Fin (H + 1) → Ω → S}
  {a : Fin L → Fin H → Ω → A}

@[instance_reducible]
private def mTrueStage (θStar : Fin H → Ω → EuclideanSpace ℝ (Fin d))
    (s : Fin L → Fin (H + 1) → Ω → S) (a : Fin L → Fin H → Ω → A)
    (π : Fin L → Ω → Pol) (Vhat : Fin L → Fin (H + 2) → Ω → 𝒱)
    (ℓ : Fin L) (k : Fin (H + 1)) : MeasurableSpace Ω :=
  MeasurableSpace.comap (fun ω r ↦ θStar r ω) inferInstance ⊔ stageHist s a π Vhat ℓ k

private lemma mTrueStage_le
    (hPSRL : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
    (ℓ : Fin L) (k : Fin (H + 1)) :
    mTrueStage θStar s a π Vhat ℓ k ≤ m₀ :=
  sup_le (measurable_pi_iff.mpr hPSRL.measurable_θStar).comap_le (hPSRL.stageHist_le ℓ k)

omit m₀ [StandardBorelSpace Ω] in
private lemma mTrueStage_mono (ℓ : Fin L) {k₁ k₂ : Fin (H + 1)} (hk : k₁ ≤ k₂) :
    mTrueStage θStar s a π Vhat ℓ k₁ ≤ mTrueStage θStar s a π Vhat ℓ k₂ :=
  sup_le le_sup_left ((stageHist_mono s a π Vhat ℓ hk).trans le_sup_right)

private lemma mTrueStage_le_mFull
    (hPSRL : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
    (ℓ : Fin L) (j : Fin H) :
    mTrueStage θStar s a π Vhat ℓ j.castSucc ≤ mFull θStar s a U Vhat ℓ j :=
  sup_le (all_θStar_le_mFull ℓ j) (stageHist_le_mFull hPSRL ℓ j)

private lemma condExp_trueVal_mTrueStage
    (hPSRL : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
    [SFinite ν] (ℓ : Fin L) (j : Fin H) :
    P[fun ω ↦ valFun (M_lin (fun r ↦ θStar r ω)) (evalPol (π ℓ ω)) (j.1 + 1) (s ℓ j.succ ω) |
        mTrueStage θStar s a π Vhat ℓ j.castSucc] =ᵐ[P]
      fun ω ↦ kernelOp (M_lin (fun r ↦ θStar r ω))
        (valFun (M_lin (fun r ↦ θStar r ω)) (evalPol (π ℓ ω)) (j.1 + 1))
        j (s ℓ j.castSucc ω) (a ℓ j ω) := by
  let mj : Unit → MeasurableSpace Ω := fun _ ↦ mTrueStage θStar s a π Vhat ℓ j.castSucc
  let F : Ω → S → ℝ := fun ω y ↦
    valFun (M_lin (fun r ↦ θStar r ω)) (evalPol (π ℓ ω)) (j.1 + 1) y
  have hm_mF : mj () ≤ mFull θStar s a U Vhat ℓ j := mTrueStage_le_mFull hPSRL ℓ j
  have hmF_le : mFull θStar s a U Vhat ℓ j ≤ m₀ := mFull_le hPSRL ℓ j
  have hθ_mj : Measurable[mj ()] (fun ω r ↦ θStar r ω) :=
    (measurable_of_comap_le_m (le_rfl : MeasurableSpace.comap (fun ω r ↦ θStar r ω)
      inferInstance ≤ _)).mono le_sup_left le_rfl
  have hπ_mj : Measurable[mj ()] (π ℓ) :=
    (measurable_pi_stageHist s a π Vhat ℓ j.castSucc).mono le_sup_right le_rfl
  have hF_mj : Measurable[(mj ()).prod inferInstance] (Function.uncurry F) :=
    measurable_valFun_of_isLinearMixture ν φ hPSRL.measurable_φ M_lin hPSRL.reward_eq evalPol
      hPSRL.measurable_evalPol (mj ()) hθ_mj hπ_mj hPSRL.isLinearMixtureKernel_θStar (j.1 + 1)
  have hF_mF : Measurable[(mFull θStar s a U Vhat ℓ j).prod inferInstance] (Function.uncurry F) :=
    hF_mj.mono (MeasurableSpace.prod_mono hm_mF le_rfl) le_rfl
  have hF_bdd : ∃ C : ℝ, ∀ ω y, |F ω y| ≤ C := ⟨(H : ℝ), fun ω y ↦ by
    have hy := valFun_mem_Icc (M_lin (fun r ↦ θStar r ω)) (evalPol (π ℓ ω)) (j.1 + 1) y
    rw [abs_of_nonneg hy.1]
    exact hy.2⟩
  have hce_mF := condExp_mFull_stageSucc hPSRL ℓ j hF_mF hF_bdd
  have hker_eq : (fun ω ↦ ∫ y, F ω y ∂((M_lin (fun r ↦ θStar r ω)).transition j
      (s ℓ j.castSucc ω) (a ℓ j ω))) =
      fun ω ↦ ⟪θStar j ω, valueCorFeat ν φ (F ω) j (s ℓ j.castSucc ω) (a ℓ j ω)⟫ := by
    ext ω
    exact hPSRL.isLinearMixtureKernel_θStar ω j (s ℓ j.castSucc ω) (a ℓ j ω) (F ω)
      (measurable_valFun _ _ _) (by
        refine ⟨(H : ℝ), fun y ↦ ?_⟩
        have hy := valFun_mem_Icc (M_lin (fun r ↦ θStar r ω)) (evalPol (π ℓ ω)) (j.1 + 1) y
        rw [abs_of_nonneg hy.1]
        exact hy.2)
  have hs_mj : Measurable[mj ()] (s ℓ j.castSucc) :=
    (measurable_s_stageHist s a π Vhat ℓ (j := j.castSucc) le_rfl).mono le_sup_right le_rfl
  have ha_mj : Measurable[mj ()] (a ℓ j) :=
    (measurable_a_stageHist_castSucc s a π Vhat ℓ j).mono le_sup_right le_rfl
  have hθj_mj : Measurable[mj ()] (θStar j) := by
    let : MeasurableSpace Ω := mj ()
    exact (measurable_pi_apply j).comp hθ_mj
  have hfeat_mj : Measurable[mj ()]
      (fun ω ↦ valueCorFeat ν φ (F ω) j (s ℓ j.castSucc ω) (a ℓ j ω)) :=
    @measurable_valueCorFeat_param S A Ω _ _ (mj ()) H d ν _ φ hPSRL.measurable_φ j
      _ hs_mj _ ha_mj _ hF_mj
  have hker_sm : StronglyMeasurable[mj ()]
      (fun ω ↦ kernelOp (M_lin (fun r ↦ θStar r ω)) (F ω) j (s ℓ j.castSucc ω) (a ℓ j ω)) := by
    have heq : (fun ω ↦ kernelOp (M_lin (fun r ↦ θStar r ω)) (F ω) j
        (s ℓ j.castSucc ω) (a ℓ j ω)) =
        fun ω ↦ ⟪θStar j ω, valueCorFeat ν φ (F ω) j (s ℓ j.castSucc ω) (a ℓ j ω)⟫ := by
      ext ω; rw [kernelOp_apply]; exact congrFun hker_eq ω
    rw [heq]
    exact (measurable_inner_m hθj_mj hfeat_mj).stronglyMeasurable
  have hker_int : Integrable (fun ω ↦ kernelOp (M_lin (fun r ↦ θStar r ω)) (F ω) j
      (s ℓ j.castSucc ω) (a ℓ j ω)) P := by
    refine Integrable.mono' (integrable_const (H : ℝ))
      (hker_sm.mono (mTrueStage_le hPSRL ℓ j.castSucc)).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    have hm := kernelOp_mem_Icc (M_lin (fun r ↦ θStar r ω)) j (s ℓ j.castSucc ω) (a ℓ j ω)
      fun y ↦ valFun_mem_Icc (M_lin (fun r ↦ θStar r ω)) (evalPol (π ℓ ω)) (j.1 + 1) y
    rw [Real.norm_eq_abs, abs_of_nonneg hm.1]
    exact hm.2
  have hce_ker := condExp_of_stronglyMeasurable (mTrueStage_le hPSRL ℓ j.castSucc) hker_sm hker_int
  have htower := condExp_condExp_of_le (μ := P)
    (f := fun ω ↦ F ω (s ℓ j.succ ω)) hm_mF hmF_le
  filter_upwards [htower, condExp_congr_ae (m := mj ()) hce_mF] with ω ht hc
  change P[fun ω' ↦ F ω' (s ℓ j.succ ω') | mj ()] ω =
    kernelOp (M_lin (fun r ↦ θStar r ω)) (F ω) j (s ℓ j.castSucc ω) (a ℓ j ω)
  rw [← ht, hc]
  have h1 : P[fun ω' ↦ ∫ y, F ω' y ∂((M_lin (fun r ↦ θStar r ω')).transition j
      (s ℓ j.castSucc ω') (a ℓ j ω')) | mj ()] ω =
      P[fun ω' ↦ kernelOp (M_lin (fun r ↦ θStar r ω')) (F ω') j
        (s ℓ j.castSucc ω') (a ℓ j ω') | mj ()] ω := rfl
  rw [h1, hce_ker]

private lemma sum_true_value_variance_psrl_aux
    (hPSRL : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
    [SFinite ν] (ℓ : Fin L) :
    ∀ (n : ℕ) (k : Fin (H + 1)), H - k.1 = n →
      P[psrlRewSum M_lin θStar s a ℓ k | mTrueStage θStar s a π Vhat ℓ k] =ᵐ[P]
        (fun ω ↦ valFun (M_lin (fun u ↦ θStar u ω)) (evalPol (π ℓ ω)) k.1 (s ℓ k ω)) ∧
      Var[psrlRewSum M_lin θStar s a ℓ k; P | mTrueStage θStar s a π Vhat ℓ k] =ᵐ[P]
        P[fun ω ↦ ∑ j ∈ Finset.univ.filter (fun j : Fin H ↦ k.1 ≤ j.1),
            Var[fun ω' ↦ valFun (M_lin (fun u ↦ θStar u ω')) (evalPol (π ℓ ω'))
                (j.1 + 1) (s ℓ j.succ ω');
              P | mTrueStage θStar s a π Vhat ℓ j.castSucc] ω |
          mTrueStage θStar s a π Vhat ℓ k] := by
  intro n
  let stageV : Fin H → Ω → ℝ := fun j ω ↦
    Var[fun ω' ↦ valFun (M_lin (fun u ↦ θStar u ω')) (evalPol (π ℓ ω'))
        (j.1 + 1) (s ℓ j.succ ω');
      P | mTrueStage θStar s a π Vhat ℓ j.castSucc] ω
  have hrew_meas : ∀ (j : Fin H) (t : Fin (H + 1)), j.castSucc ≤ t →
      Measurable[mTrueStage θStar s a π Vhat ℓ t]
        (fun ω ↦ (M_lin (fun u ↦ θStar u ω)).reward j (s ℓ j.castSucc ω) (a ℓ j ω)) := by
    intro j t hjt
    have heq : (fun ω ↦ (M_lin (fun u ↦ θStar u ω)).reward j (s ℓ j.castSucc ω) (a ℓ j ω)) =
        fun ω ↦ (M_lin 0).reward j (s ℓ j.castSucc ω) (a ℓ j ω) := by
      ext ω; rw [hPSRL.reward_eq _ 0]
    rw [heq]
    have hs_t : Measurable[mTrueStage θStar s a π Vhat ℓ t] (s ℓ j.castSucc) :=
      (measurable_s_stageHist s a π Vhat ℓ hjt).mono le_sup_right le_rfl
    have ha_t : Measurable[mTrueStage θStar s a π Vhat ℓ t] (a ℓ j) :=
      ((measurable_a_stageHist_castSucc s a π Vhat ℓ j).mono
        (stageHist_mono s a π Vhat ℓ hjt) le_rfl).mono le_sup_right le_rfl
    exact measurable_comp_m ((M_lin 0).measurable_reward j) (measurable_prodMk_m hs_t ha_t)
  have hrewSum_lp : ∀ r : Fin (H + 1), MemLp (psrlRewSum M_lin θStar s a ℓ r) 2 P := fun r ↦ by
    refine memLp_of_abs_le_m ?_ (H : ℝ) fun ω ↦ ?_
    · refine Finset.measurable_sum _ fun j _ ↦ ?_
      exact (hrew_meas j j.castSucc le_rfl).mono (mTrueStage_le hPSRL ℓ j.castSucc) le_rfl
    · have hsum_nn : 0 ≤ psrlRewSum M_lin θStar s a ℓ r ω := Finset.sum_nonneg fun j _ ↦
        ((M_lin (fun u ↦ θStar u ω)).reward_mem_Icc j (s ℓ j.castSucc ω) (a ℓ j ω)).1
      rw [abs_of_nonneg hsum_nn]
      calc psrlRewSum M_lin θStar s a ℓ r ω
          ≤ ∑ _j ∈ Finset.univ.filter (fun j : Fin H ↦ r.1 ≤ j.1), (1 : ℝ) :=
            Finset.sum_le_sum fun j _ ↦
              ((M_lin (fun u ↦ θStar u ω)).reward_mem_Icc j (s ℓ j.castSucc ω) (a ℓ j ω)).2
        _ ≤ ∑ _j : Fin H, (1 : ℝ) := Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.filter_subset _ _) fun _ _ _ ↦ zero_le_one
        _ = (H : ℝ) := by simp
  have hval_lp : ∀ k : Fin (H + 1),
      MemLp (fun ω ↦ valFun (M_lin (fun u ↦ θStar u ω)) (evalPol (π ℓ ω)) k.1 (s ℓ k ω)) 2 P :=
    fun k ↦ by
      have hθ : Measurable (fun ω u ↦ θStar u ω) := measurable_pi_iff.mpr hPSRL.measurable_θStar
      have hV := measurable_valFun_of_isLinearMixture ν φ hPSRL.measurable_φ M_lin hPSRL.reward_eq
        evalPol hPSRL.measurable_evalPol m₀ hθ (hPSRL.measurable_π ℓ)
        hPSRL.isLinearMixtureKernel_θStar k.1
      refine memLp_of_abs_le_m (hV.comp (measurable_id.prodMk (hPSRL.measurable_s ℓ k))) (H : ℝ)
        fun ω ↦ ?_
      have hm := valFun_mem_Icc (M_lin (fun u ↦ θStar u ω)) (evalPol (π ℓ ω)) k.1 (s ℓ k ω)
      rw [abs_of_nonneg hm.1]
      exact hm.2
  induction n with
  | zero =>
    intro k hk
    have hkH : k.1 = H := by omega
    have hfil : Finset.univ.filter (fun j : Fin H ↦ k.1 ≤ j.1) = ∅ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_le]; omega
    have hrew0 : psrlRewSum M_lin θStar s a ℓ k = 0 := by ext ω; simp [psrlRewSum, hfil]
    have hval0 : (fun ω ↦ valFun (M_lin (fun u ↦ θStar u ω))
        (evalPol (π ℓ ω)) k.1 (s ℓ k ω)) = 0 := by
      ext ω; simp [hkH, valFun_horizon]
    have hsum0 : (fun ω ↦ ∑ j ∈ Finset.univ.filter (fun j : Fin H ↦ k.1 ≤ j.1),
        stageV j ω) = 0 := by ext ω; simp [hfil]
    change P[psrlRewSum M_lin θStar s a ℓ k | mTrueStage θStar s a π Vhat ℓ k] =ᵐ[P] _ ∧
      Var[psrlRewSum M_lin θStar s a ℓ k; P | mTrueStage θStar s a π Vhat ℓ k] =ᵐ[P]
        P[fun ω ↦ ∑ j ∈ Finset.univ.filter (fun j : Fin H ↦ k.1 ≤ j.1), stageV j ω |
          mTrueStage θStar s a π Vhat ℓ k]
    rw [hrew0, hval0, hsum0, condExp_zero, condVar_zero]
    exact ⟨EventuallyEq.rfl, EventuallyEq.rfl⟩
  | succ n ih =>
    intro k hk
    have hk_lt : k.1 < H := by omega
    let j : Fin H := ⟨k.1, hk_lt⟩
    have hk_eq : k = j.castSucc := Fin.ext rfl
    obtain ⟨ih_ce, ih_var⟩ := ih j.succ (by simp [j]; omega)
    simp only [Fin.val_succ] at ih_ce ih_var
    obtain ⟨hsplit, hj_nmem⟩ := filter_ge_split_insert j
    let rj : Ω → ℝ := fun ω ↦
      (M_lin (fun u ↦ θStar u ω)).reward j (s ℓ j.castSucc ω) (a ℓ j ω)
    let mj : Unit → MeasurableSpace Ω := fun _ ↦ mTrueStage θStar s a π Vhat ℓ j.castSucc
    let mj1 : Unit → MeasurableSpace Ω := fun _ ↦ mTrueStage θStar s a π Vhat ℓ j.succ
    have hm_j : mj () ≤ m₀ := mTrueStage_le hPSRL ℓ j.castSucc
    have hm_j1 : mj1 () ≤ m₀ := mTrueStage_le hPSRL ℓ j.succ
    have hm_jj1 : mj () ≤ mj1 () := mTrueStage_mono ℓ (Fin.castSucc_le_succ j)
    have hrj_sm_j : StronglyMeasurable[mj ()] rj :=
      (hrew_meas j j.castSucc le_rfl).stronglyMeasurable
    have hrj_sm_j1 : StronglyMeasurable[mj1 ()] rj :=
      (hrew_meas j j.succ (Fin.castSucc_le_succ j)).stronglyMeasurable
    have hrj_lp : MemLp rj 2 P := memLp_of_abs_le_m
      (hrj_sm_j.measurable.mono hm_j le_rfl) (1 : ℝ) fun ω ↦ by
        have hm := (M_lin (fun u ↦ θStar u ω)).reward_mem_Icc j (s ℓ j.castSucc ω) (a ℓ j ω)
        rw [abs_of_nonneg hm.1]
        exact hm.2
    have hval_succ_lp : MemLp (fun ω ↦
        valFun (M_lin (fun u ↦ θStar u ω)) (evalPol (π ℓ ω)) (j.1 + 1) (s ℓ j.succ ω)) 2 P := by
      simpa only [Fin.val_succ] using hval_lp j.succ
    have hrew_split : psrlRewSum M_lin θStar s a ℓ j.castSucc =
        rj + psrlRewSum M_lin θStar s a ℓ j.succ := by
      ext ω
      change ∑ r ∈ Finset.univ.filter (fun r : Fin H ↦ j.1 ≤ r.1),
          (M_lin (fun u ↦ θStar u ω)).reward r (s ℓ r.castSucc ω) (a ℓ r ω) =
        rj ω + ∑ r ∈ Finset.univ.filter (fun r : Fin H ↦ j.1 + 1 ≤ r.1),
          (M_lin (fun u ↦ θStar u ω)).reward r (s ℓ r.castSucc ω) (a ℓ r ω)
      rw [hsplit, Finset.sum_insert hj_nmem]
    have hce_j1 : P[psrlRewSum M_lin θStar s a ℓ j.castSucc | mj1 ()] =ᵐ[P]
        rj + fun ω ↦ valFun (M_lin (fun u ↦ θStar u ω)) (evalPol (π ℓ ω))
          (j.1 + 1) (s ℓ j.succ ω) := by
      rw [hrew_split]
      have hrj_ce : P[rj | mj1 ()] = rj :=
        condExp_of_stronglyMeasurable hm_j1 hrj_sm_j1 (hrj_lp.integrable one_le_two)
      filter_upwards [condExp_add (hrj_lp.integrable one_le_two)
        ((hrewSum_lp j.succ).integrable one_le_two) (mj1 ()), ih_ce] with ω h1 h2
      rw [h1, Pi.add_apply, hrj_ce, h2]
      rfl
    have hce_j : P[psrlRewSum M_lin θStar s a ℓ j.castSucc | mj ()] =ᵐ[P]
        fun ω ↦ valFun (M_lin (fun u ↦ θStar u ω)) (evalPol (π ℓ ω)) j.1
          (s ℓ j.castSucc ω) := by
      have hrj_ce_j : P[rj | mj ()] = rj :=
        condExp_of_stronglyMeasurable hm_j hrj_sm_j (hrj_lp.integrable one_le_two)
      have htower := condExp_condExp_of_le (μ := P)
        (f := psrlRewSum M_lin θStar s a ℓ j.castSucc) hm_jj1 hm_j1
      filter_upwards [htower, condExp_congr_ae (m := mj ()) hce_j1,
        condExp_add (hrj_lp.integrable one_le_two) (hval_succ_lp.integrable one_le_two) (mj ()),
        condExp_trueVal_mTrueStage hPSRL ℓ j] with ω ht hc ha hv
      rw [← ht, hc, ha, Pi.add_apply, hrj_ce_j, hv,
        valFun_succ_of_lt (M_lin (fun u ↦ θStar u ω)) (evalPol (π ℓ ω)) j.2 (s ℓ j.castSucc ω)]
      dsimp only [rj]
      rw [hPSRL.a_eq ℓ j ω]
    have hvar_j1 : Var[psrlRewSum M_lin θStar s a ℓ j.castSucc; P | mj1 ()] =ᵐ[P]
        P[fun ω ↦ ∑ r ∈ Finset.univ.filter (fun r : Fin H ↦ j.1 + 1 ≤ r.1), stageV r ω |
          mj1 ()] := by
      rw [hrew_split]
      exact (condVar_add_stronglyMeasurable_left_ae hm_j1 hrj_sm_j1 hrj_lp
        (hrewSum_lp j.succ)).trans ih_var
    have hvar_ce : Var[P[psrlRewSum M_lin θStar s a ℓ j.castSucc | mj1 ()]; P | mj ()] =ᵐ[P]
        stageV j := by
      have h1 := condVar_congr_ae' (m := mj ()) hce_j1
      have h2 := condVar_add_stronglyMeasurable_left_ae hm_j hrj_sm_j hrj_lp hval_succ_lp
      exact h1.trans h2
    have hstage_int : ∀ r : Fin H, Integrable (stageV r) P := fun _ ↦ integrable_condVar
    have htail_int : Integrable (fun ω ↦
        ∑ r ∈ Finset.univ.filter (fun r : Fin H ↦ j.1 + 1 ≤ r.1), stageV r ω) P :=
      integrable_finsetSum _ fun r _ ↦ hstage_int r
    have hlotv := condExp_condVar_add_condVar_condExp hm_jj1 hm_j1 (hrewSum_lp j.castSucc)
    have htower_v := condExp_condExp_of_le (μ := P) (f := fun ω ↦
        ∑ r ∈ Finset.univ.filter (fun r : Fin H ↦ j.1 + 1 ≤ r.1), stageV r ω) hm_jj1 hm_j1
    have hce_j_self : P[stageV j | mj ()] = stageV j :=
      condExp_of_stronglyMeasurable hm_j stronglyMeasurable_condVar (hstage_int j)
    have hsum_add : (fun ω ↦ ∑ r ∈ Finset.univ.filter (fun r : Fin H ↦ j.1 ≤ r.1), stageV r ω) =
        stageV j + fun ω ↦
          ∑ r ∈ Finset.univ.filter (fun r : Fin H ↦ j.1 + 1 ≤ r.1), stageV r ω := by
      ext ω; dsimp only [Pi.add_apply]; rw [hsplit, Finset.sum_insert hj_nmem]
    have hvar_j : Var[psrlRewSum M_lin θStar s a ℓ j.castSucc; P | mj ()] =ᵐ[P]
        P[fun ω ↦ ∑ r ∈ Finset.univ.filter (fun r : Fin H ↦ j.1 ≤ r.1), stageV r ω | mj ()] := by
      filter_upwards [hlotv, condExp_congr_ae (m := mj ()) hvar_j1,
        htower_v, hvar_ce, condExp_add (hstage_int j) htail_int (mj ())] with
        ω htv hc1 htw hvc hadd
      have htv' : P[Var[psrlRewSum M_lin θStar s a ℓ j.castSucc; P | mj1 ()] | mj ()] ω +
          Var[P[psrlRewSum M_lin θStar s a ℓ j.castSucc | mj1 ()]; P | mj ()] ω =
          Var[psrlRewSum M_lin θStar s a ℓ j.castSucc; P | mj ()] ω := htv
      rw [← htv', hc1, htw, hvc, hsum_add, hadd, Pi.add_apply, hce_j_self]
      ring
    rw [hk_eq]
    exact ⟨hce_j, hvar_j⟩

/-- PSRL cumulative true-value variance recursion. -/
theorem sum_true_value_variance_psrl
    (hPSRL : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
    [SFinite ν] (ℓ : Fin L) (k : Fin (H + 1)) :
    Var[fun ω ↦ ∑ j ∈ Finset.univ.filter (fun j : Fin H ↦ k.1 ≤ j.1),
        (M_lin (fun u ↦ θStar u ω)).reward j (s ℓ j.castSucc ω) (a ℓ j ω);
      P | MeasurableSpace.comap (fun ω' u ↦ θStar u ω') inferInstance ⊔
        stageHist s a π Vhat ℓ k] =ᵐ[P]
      P[fun ω ↦ ∑ j ∈ Finset.univ.filter (fun j : Fin H ↦ k.1 ≤ j.1),
          Var[fun ω' ↦ valFun (M_lin (fun u ↦ θStar u ω')) (evalPol (π ℓ ω'))
              (j.1 + 1) (s ℓ j.succ ω');
            P | MeasurableSpace.comap (fun ω' u ↦ θStar u ω') inferInstance ⊔
              stageHist s a π Vhat ℓ j.castSucc] ω |
        MeasurableSpace.comap (fun ω' u ↦ θStar u ω') inferInstance ⊔
          stageHist s a π Vhat ℓ k] :=
  (sum_true_value_variance_psrl_aux hPSRL ℓ (H - k.1) k rfl).2

/-- Stage-`0` PSRL cumulative true-value variance identity. -/
theorem sum_true_value_variance_psrl_zero
    (hPSRL : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
    [SFinite ν] (ℓ : Fin L) :
    Var[fun ω ↦ ∑ j : Fin H,
        (M_lin (fun u ↦ θStar u ω)).reward j (s ℓ j.castSucc ω) (a ℓ j ω);
      P | MeasurableSpace.comap (fun ω' u ↦ θStar u ω') inferInstance ⊔
        stageHist s a π Vhat ℓ 0] =ᵐ[P]
      P[fun ω ↦ ∑ j : Fin H,
          Var[fun ω' ↦ valFun (M_lin (fun u ↦ θStar u ω')) (evalPol (π ℓ ω'))
              (j.1 + 1) (s ℓ j.succ ω');
            P | MeasurableSpace.comap (fun ω' u ↦ θStar u ω') inferInstance ⊔
              stageHist s a π Vhat ℓ j.castSucc] ω |
        MeasurableSpace.comap (fun ω' u ↦ θStar u ω') inferInstance ⊔
          stageHist s a π Vhat ℓ 0] := by
  have h := sum_true_value_variance_psrl hPSRL ℓ 0
  have hfil : Finset.univ.filter (fun j : Fin H ↦ (0 : Fin (H + 1)).1 ≤ j.1) = Finset.univ := by
    ext j; simp
  rw [hfil] at h
  simpa only [Fin.val_zero] using h

/-- Expected cumulative true-value variance bound `\le L H^2`. -/
theorem cor_sum_true_value_variance
    (hPSRL : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
    [SFinite ν] :
    ∑ ℓ : Fin L, ∫ ω, ∑ h : Fin H,
      Var[fun ω' ↦ valFun (M_lin (fun k ↦ θStar k ω')) (evalPol (π ℓ ω')) (h.1 + 1)
          (s ℓ h.succ ω'); P |
        MeasurableSpace.comap (fun ω' k ↦ θStar k ω') inferInstance ⊔
          stageHist s a π Vhat ℓ h.castSucc] ω ∂P ≤ (L : ℝ) * (H : ℝ) ^ 2 := by
  have hterm : ∀ ℓ : Fin L, ∫ ω, ∑ h : Fin H,
      Var[fun ω' ↦ valFun (M_lin (fun k ↦ θStar k ω')) (evalPol (π ℓ ω')) (h.1 + 1)
          (s ℓ h.succ ω'); P |
        MeasurableSpace.comap (fun ω' k ↦ θStar k ω') inferInstance ⊔
          stageHist s a π Vhat ℓ h.castSucc] ω ∂P ≤ (H : ℝ) ^ 2 := fun ℓ ↦ by
    let m0 : Unit → MeasurableSpace Ω := fun _ ↦
      MeasurableSpace.comap (fun ω' u ↦ θStar u ω') inferInstance ⊔ stageHist s a π Vhat ℓ 0
    have hm0 : m0 () ≤ m₀ := mTrueStage_le hPSRL ℓ 0
    let rewTot : Ω → ℝ := fun ω ↦
      ∑ j : Fin H, (M_lin (fun u ↦ θStar u ω)).reward j (s ℓ j.castSucc ω) (a ℓ j ω)
    have hrew_meas : Measurable rewTot := by
      have heq : rewTot = fun ω ↦ ∑ j : Fin H, (M_lin 0).reward j (s ℓ j.castSucc ω) (a ℓ j ω) :=
        funext fun ω ↦ Finset.sum_congr rfl fun j _ ↦ hPSRL.reward_eq _ 0 ▸ rfl
      rw [heq]
      exact Finset.measurable_sum _ fun j _ ↦
        ((M_lin 0).measurable_reward j).comp
          ((hPSRL.measurable_s ℓ _).prodMk (hPSRL.measurable_a ℓ j))
    have hrew_Icc : ∀ ω, rewTot ω ∈ Set.Icc (0 : ℝ) (H : ℝ) := fun ω ↦ by
      refine ⟨Finset.sum_nonneg fun j _ ↦
        ((M_lin (fun u ↦ θStar u ω)).reward_mem_Icc j (s ℓ j.castSucc ω) (a ℓ j ω)).1, ?_⟩
      calc rewTot ω ≤ ∑ _j : Fin H, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦
            ((M_lin (fun u ↦ θStar u ω)).reward_mem_Icc j (s ℓ j.castSucc ω) (a ℓ j ω)).2
        _ = (H : ℝ) := by simp
    have hrew_lp : MemLp rewTot 2 P := memLp_of_abs_le_m hrew_meas (H : ℝ) fun ω ↦ by
      rw [abs_of_nonneg (hrew_Icc ω).1]; exact (hrew_Icc ω).2
    have hvar_le : Var[rewTot; P | m0 ()] ≤ᵐ[P] fun _ ↦ (H : ℝ) ^ 2 :=
      condVar_le_of_mem_Icc hm0 hrew_lp (Nat.cast_nonneg H) hrew_Icc
    have hid := sum_true_value_variance_psrl_zero hPSRL ℓ
    calc ∫ ω, ∑ h : Fin H,
          Var[fun ω' ↦ valFun (M_lin (fun k ↦ θStar k ω')) (evalPol (π ℓ ω')) (h.1 + 1)
              (s ℓ h.succ ω'); P |
            MeasurableSpace.comap (fun ω' k ↦ θStar k ω') inferInstance ⊔
              stageHist s a π Vhat ℓ h.castSucc] ω ∂P
        = ∫ ω, P[fun ω' ↦ ∑ h : Fin H,
            Var[fun ω' ↦ valFun (M_lin (fun k ↦ θStar k ω')) (evalPol (π ℓ ω')) (h.1 + 1)
                (s ℓ h.succ ω'); P |
              MeasurableSpace.comap (fun ω' k ↦ θStar k ω') inferInstance ⊔
                stageHist s a π Vhat ℓ h.castSucc] ω' | m0 ()] ω ∂P :=
          (integral_condExp hm0).symm
      _ = ∫ ω, Var[rewTot; P | m0 ()] ω ∂P := integral_congr_ae hid.symm
      _ ≤ ∫ _ : Ω, (H : ℝ) ^ 2 ∂P :=
          integral_mono_ae integrable_condVar (integrable_const _) hvar_le
      _ = (H : ℝ) ^ 2 := by simp
  calc ∑ ℓ : Fin L, ∫ ω, ∑ h : Fin H,
        Var[fun ω' ↦ valFun (M_lin (fun k ↦ θStar k ω')) (evalPol (π ℓ ω')) (h.1 + 1)
            (s ℓ h.succ ω'); P |
          MeasurableSpace.comap (fun ω' k ↦ θStar k ω') inferInstance ⊔
            stageHist s a π Vhat ℓ h.castSucc] ω ∂P
      ≤ ∑ _ℓ : Fin L, (H : ℝ) ^ 2 := Finset.sum_le_sum fun ℓ _ ↦ hterm ℓ
    _ = (L : ℝ) * (H : ℝ) ^ 2 := by simp

end PSRLTrueValueVariance

/-! ### 4. Variance Difference and Horizon-Scale Clipped Variance -/

section VarianceDifferenceAndHorizon

variable {S A Ω 𝒰 Pol 𝒱 : Type*} [MeasurableSpace S] [MeasurableSpace A]
  [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace 𝒰]
  [MeasurableSpace Pol] [MeasurableSpace 𝒱] {L H d : ℕ} {ν : Measure S}
  {φ : Fin H → S → A → S → EuclideanSpace ℝ (Fin d)}
  {M_lin : (Fin H → EuclideanSpace ℝ (Fin d)) → FiniteHorizonMDP S A H}
  {evalPol : Pol → DetPolicy S A H} {evalVal : 𝒱 → S → ℝ} {P : Measure Ω}
  [IsProbabilityMeasure P] {θStar : Fin H → Ω → EuclideanSpace ℝ (Fin d)} {U : Fin L → Ω → 𝒰}
  {θHat : Fin L → Fin H → Ω → EuclideanSpace ℝ (Fin d)} {π : Fin L → Ω → Pol}
  {Vhat : Fin L → Fin (H + 2) → Ω → 𝒱} {s : Fin L → Fin (H + 1) → Ω → S}
  {a : Fin L → Fin H → Ω → A}

/-- Variance difference bound between virtual and true next-stage value functions. -/
theorem var_virtual_sub_var_true_le
    (hPSRL : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
    [SFinite ν] (ℓ : Fin L) (h : Fin H) :
    (fun ω ↦
      Var[responseHist evalVal Vhat s ℓ h; P |
          MeasurableSpace.comap (fun ω' k ↦ θStar k ω') inferInstance ⊔
            stageHist s a π Vhat ℓ h.castSucc] ω -
        Var[fun ω' ↦ valFun (M_lin (fun k ↦ θStar k ω')) (evalPol (π ℓ ω')) (h.1 + 1)
            (s ℓ h.succ ω'); P |
          MeasurableSpace.comap (fun ω' k ↦ θStar k ω') inferInstance ⊔
            stageHist s a π Vhat ℓ h.castSucc] ω) ≤ᵐ[P]
      fun ω ↦ 2 * (H : ℝ) *
        P[fun ω' ↦ |estErr M_lin evalPol θStar θHat π ℓ (h.1 + 1) ω' (s ℓ h.succ ω')| |
          MeasurableSpace.comap (fun ω' k ↦ θStar k ω') inferInstance ⊔
            stageHist s a π Vhat ℓ h.castSucc] ω := by
  let mAll : Unit → MeasurableSpace Ω := fun _ ↦
    MeasurableSpace.comap (fun ω' k ↦ θStar k ω') inferInstance ⊔ stageHist s a π Vhat ℓ h.castSucc
  let Yhat : Ω → ℝ := responseHist evalVal Vhat s ℓ h
  let Ystar : Ω → ℝ := fun ω' ↦
    valFun (M_lin (fun k ↦ θStar k ω')) (evalPol (π ℓ ω')) (h.1 + 1) (s ℓ h.succ ω')
  have hmAll : mAll () ≤ m₀ := mTrueStage_le hPSRL ℓ h.castSucc
  have hYhat_lp : MemLp Yhat 2 P := memLp_responseHist hPSRL ℓ h
  have hYstar_Icc : ∀ ω, Ystar ω ∈ Set.Icc (0 : ℝ) (H : ℝ) := fun ω ↦ valFun_mem_Icc _ _ _ _
  have hYstar_lp : MemLp Ystar 2 P := by
    have hθ : Measurable (fun ω u ↦ θStar u ω) := measurable_pi_iff.mpr hPSRL.measurable_θStar
    have hV := measurable_valFun_of_isLinearMixture ν φ hPSRL.measurable_φ M_lin hPSRL.reward_eq
      evalPol hPSRL.measurable_evalPol m₀ hθ (hPSRL.measurable_π ℓ)
      hPSRL.isLinearMixtureKernel_θStar (h.1 + 1)
    refine memLp_of_abs_le_m (hV.comp (measurable_id.prodMk (hPSRL.measurable_s ℓ h.succ))) (H : ℝ)
      fun ω ↦ ?_
    rw [abs_of_nonneg (hYstar_Icc ω).1]
    exact (hYstar_Icc ω).2
  have hpos_lp : MemLp (fun ω' ↦ max (Yhat ω' - Ystar ω') 0) 2 P :=
    (hYhat_lp.sub hYstar_lp).sup (memLp_const (0 : ℝ))
  have hneg_lp : MemLp (fun ω' ↦ max (Ystar ω' - Yhat ω') 0) 2 P :=
    (hYstar_lp.sub hYhat_lp).sup (memLp_const (0 : ℝ))
  have hvar_hat := condCov_ae_eq_condExp_mul_sub_mul_condExp hmAll hYhat_lp hYhat_lp
  have hvar_star := condCov_ae_eq_condExp_mul_sub_mul_condExp hmAll hYstar_lp hYstar_lp
  have ha_pt : ∀ ω', (Yhat * Yhat - Ystar * Ystar) ω' ≤
      (2 * (H : ℝ)) * max (Yhat ω' - Ystar ω') 0 := fun ω' ↦ by
    have h1 := responseHist_mem_Icc hPSRL ℓ h ω'
    have h2 := hYstar_Icc ω'
    simp only [Pi.sub_apply, Pi.mul_apply]
    have hfac : Yhat ω' * Yhat ω' - Ystar ω' * Ystar ω' =
        (Yhat ω' - Ystar ω') * (Yhat ω' + Ystar ω') := by ring
    rw [hfac]
    by_cases hcmp : Ystar ω' ≤ Yhat ω'
    · rw [max_eq_left (sub_nonneg.mpr hcmp)]
      nlinarith [h1.1, h1.2, h2.1, h2.2]
    · have hlt : Yhat ω' - Ystar ω' ≤ 0 := by linarith
      rw [max_eq_right hlt, mul_zero]
      exact mul_nonpos_of_nonpos_of_nonneg hlt (add_nonneg h1.1 h2.1)
  have ha_ce : P[Yhat * Yhat | mAll ()] - P[Ystar * Ystar | mAll ()] ≤ᵐ[P]
      fun ω ↦ (2 * (H : ℝ)) * P[fun ω' ↦ max (Yhat ω' - Ystar ω') 0 | mAll ()] ω := by
    have hmono := condExp_mono (m := mAll ())
      ((hYhat_lp.integrable_mul hYhat_lp).sub (hYstar_lp.integrable_mul hYstar_lp))
      ((hpos_lp.integrable one_le_two).const_mul (2 * (H : ℝ))) (Eventually.of_forall ha_pt)
    filter_upwards [hmono,
      condExp_sub (hYhat_lp.integrable_mul hYhat_lp) (hYstar_lp.integrable_mul hYstar_lp) (mAll ()),
      condExp_smul (μ := P) (2 * (H : ℝ)) (fun ω' ↦ max (Yhat ω' - Ystar ω') 0) (mAll ())] with
      ω hm hs hsm
    change P[Yhat * Yhat - Ystar * Ystar | mAll ()] ω ≤
      P[(2 * (H : ℝ)) • fun ω' ↦ max (Yhat ω' - Ystar ω') 0 | mAll ()] ω at hm
    rw [hs, hsm, Pi.smul_apply, smul_eq_mul] at hm
    exact hm
  have hYhat_ce_Icc : ∀ᵐ ω ∂P, P[Yhat | mAll ()] ω ∈ Set.Icc (0 : ℝ) (H : ℝ) := by
    have h0 : 0 ≤ᵐ[P] P[Yhat | mAll ()] :=
      condExp_nonneg (Eventually.of_forall fun ω ↦ (responseHist_mem_Icc hPSRL ℓ h ω).1)
    have hH := condExp_mono (m := mAll ()) (hYhat_lp.integrable one_le_two)
      (integrable_const (H : ℝ))
      (Eventually.of_forall fun ω ↦ (responseHist_mem_Icc hPSRL ℓ h ω).2)
    filter_upwards [h0, hH] with ω h1 h2
    rw [condExp_const hmAll (H : ℝ)] at h2
    exact ⟨h1, h2⟩
  have hYstar_ce_Icc : ∀ᵐ ω ∂P, P[Ystar | mAll ()] ω ∈ Set.Icc (0 : ℝ) (H : ℝ) := by
    have h0 : 0 ≤ᵐ[P] P[Ystar | mAll ()] :=
      condExp_nonneg (Eventually.of_forall fun ω ↦ (hYstar_Icc ω).1)
    have hH := condExp_mono (m := mAll ()) (hYstar_lp.integrable one_le_two)
      (integrable_const (H : ℝ)) (Eventually.of_forall fun ω ↦ (hYstar_Icc ω).2)
    filter_upwards [h0, hH] with ω h1 h2
    rw [condExp_const hmAll (H : ℝ)] at h2
    exact ⟨h1, h2⟩
  have hdiff_le : P[Ystar | mAll ()] - P[Yhat | mAll ()] ≤ᵐ[P]
      P[fun ω' ↦ max (Ystar ω' - Yhat ω') 0 | mAll ()] := by
    have hmono := condExp_mono (m := mAll ())
      ((hYstar_lp.integrable one_le_two).sub (hYhat_lp.integrable one_le_two))
      (hneg_lp.integrable one_le_two) (Eventually.of_forall fun ω' ↦ le_max_left _ 0)
    filter_upwards [hmono,
      condExp_sub (hYstar_lp.integrable one_le_two) (hYhat_lp.integrable one_le_two) (mAll ())]
      with ω hm hs
    rw [← hs]
    exact hm
  have hneg_ce_nn : 0 ≤ᵐ[P] P[fun ω' ↦ max (Ystar ω' - Yhat ω') 0 | mAll ()] :=
    condExp_nonneg (Eventually.of_forall fun _ ↦ le_max_right _ 0)
  have herr_sum : (fun ω' ↦ |estErr M_lin evalPol θStar θHat π ℓ (h.1 + 1) ω' (s ℓ h.succ ω')|) =
      (fun ω' ↦ max (Yhat ω' - Ystar ω') 0) + fun ω' ↦ max (Ystar ω' - Yhat ω') 0 := by
    ext ω'
    have hest : estErr M_lin evalPol θStar θHat π ℓ (h.1 + 1) ω' (s ℓ h.succ ω') =
        Yhat ω' - Ystar ω' := by
      rw [estErr_def, virtualVal_def]
      dsimp only [Yhat, Ystar]
      rw [responseHist_def, hPSRL.evalVal_Vhat_eq ℓ h.castSucc.succ ω' (s ℓ h.succ ω')]
      rfl
    rw [hest]
    dsimp only [Pi.add_apply]
    rcases le_total (Yhat ω') (Ystar ω') with hle | hle
    · rw [abs_of_nonpos (sub_nonpos.mpr hle), max_eq_right (sub_nonpos.mpr hle),
        max_eq_left (sub_nonneg.mpr hle), zero_add, neg_sub]
    · rw [abs_of_nonneg (sub_nonneg.mpr hle), max_eq_left (sub_nonneg.mpr hle),
        max_eq_right (sub_nonpos.mpr hle), add_zero]
  have hce_sum := condExp_add (hpos_lp.integrable one_le_two) (hneg_lp.integrable one_le_two)
    (mAll ())
  filter_upwards [hvar_hat, hvar_star, ha_ce, hYhat_ce_Icc, hYstar_ce_Icc, hdiff_le, hneg_ce_nn,
    hce_sum] with ω hvh hvs ha hh hs hdl hnn hsum
  change Var[Yhat; P | mAll ()] ω - Var[Ystar; P | mAll ()] ω ≤
    2 * (H : ℝ) *
      P[fun ω' ↦ |estErr M_lin evalPol θStar θHat π ℓ (h.1 + 1) ω' (s ℓ h.succ ω')| | mAll ()] ω
  rw [← condCov_self, ← condCov_self]
  rw [hvh, hvs]
  simp only [Pi.sub_apply, Pi.mul_apply] at ha hdl ⊢
  have hb : P[Ystar | mAll ()] ω * P[Ystar | mAll ()] ω -
        P[Yhat | mAll ()] ω * P[Yhat | mAll ()] ω ≤
      2 * (H : ℝ) * P[fun ω' ↦ max (Ystar ω' - Yhat ω') 0 | mAll ()] ω := by
    have hfac : P[Ystar | mAll ()] ω * P[Ystar | mAll ()] ω -
          P[Yhat | mAll ()] ω * P[Yhat | mAll ()] ω =
        (P[Ystar | mAll ()] ω - P[Yhat | mAll ()] ω) *
          (P[Ystar | mAll ()] ω + P[Yhat | mAll ()] ω) := by
      ring
    rw [hfac]
    have hsum_nn : 0 ≤ P[Ystar | mAll ()] ω + P[Yhat | mAll ()] ω := add_nonneg hs.1 hh.1
    have hsum_le : P[Ystar | mAll ()] ω + P[Yhat | mAll ()] ω ≤ 2 * (H : ℝ) := by
      linarith [hs.2, hh.2]
    calc (P[Ystar | mAll ()] ω - P[Yhat | mAll ()] ω) *
            (P[Ystar | mAll ()] ω + P[Yhat | mAll ()] ω)
        ≤ P[fun ω' ↦ max (Ystar ω' - Yhat ω') 0 | mAll ()] ω *
            (P[Ystar | mAll ()] ω + P[Yhat | mAll ()] ω) :=
          mul_le_mul_of_nonneg_right hdl hsum_nn
      _ ≤ P[fun ω' ↦ max (Ystar ω' - Yhat ω') 0 | mAll ()] ω * (2 * (H : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_le hnn
      _ = 2 * (H : ℝ) * P[fun ω' ↦ max (Ystar ω' - Yhat ω') 0 | mAll ()] ω := by ring
  rw [herr_sum, hsum]
  dsimp only [Pi.add_apply]
  linarith

/-- For the horizon-scale floor $\sigma_{\min} = H$, the clipped conditional stage variance
$\bar{\sigma}_{\ell, h}^2$ equals $H^2$ almost surely. -/
lemma stageVar_clipped_horizon_ae_eq
    (hPSRL : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
    (ℓ : Fin L) (h : Fin H) :
    clippedStageStdSq P θStar evalVal Vhat π s a (H : ℝ) ℓ h =ᵐ[P] fun _ ↦ (H : ℝ) ^ 2 := by
  have hle : P[stageVar P θStar evalVal Vhat π s a ℓ h | stageHist s a π Vhat ℓ h.castSucc] ≤ᵐ[P]
      fun _ ↦ (H : ℝ) ^ 2 := by
    have hm := condExp_mono (m := stageHist s a π Vhat ℓ h.castSucc) integrable_condVar
      (integrable_const ((H : ℝ) ^ 2)) (stageVar_ae_nonneg_le hPSRL ℓ h).2
    filter_upwards [hm] with ω hω
    rwa [condExp_const (hPSRL.stageHist_le ℓ h.castSucc) ((H : ℝ) ^ 2)] at hω
  filter_upwards [hle] with ω hω
  rw [clippedStageStdSq_def, max_eq_right hω]

/-- Cumulative virtual value variance bound under $\sigma_{\min} = H$
( Case 1):
$\mathbb{E}[\sum_{\ell=1}^L \sum_{h=0}^{H-1} \bar{\sigma}_{\ell, h}^2] \le L H^3$. -/
theorem prop_sum_virtual_value_variance_horizon
    (hPSRL : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a) :
    ∫ ω, ∑ ℓ : Fin L, ∑ h : Fin H,
      clippedStageStdSq P θStar evalVal Vhat π s a (H : ℝ) ℓ h ω ∂P ≤
      (L : ℝ) * (H : ℝ) ^ 3 := by
  have hae : (fun ω ↦ ∑ ℓ : Fin L, ∑ h : Fin H,
      clippedStageStdSq P θStar evalVal Vhat π s a (H : ℝ) ℓ h ω) =ᵐ[P]
      fun _ ↦ (L : ℝ) * (H : ℝ) ^ 3 := by
    have hall : ∀ p : Fin L × Fin H,
        clippedStageStdSq P θStar evalVal Vhat π s a (H : ℝ) p.1 p.2 =ᵐ[P]
          fun _ ↦ (H : ℝ) ^ 2 :=
      fun p ↦ stageVar_clipped_horizon_ae_eq hPSRL p.1 p.2
    filter_upwards [ae_all_iff.mpr hall] with ω hω
    calc ∑ ℓ : Fin L, ∑ h : Fin H, clippedStageStdSq P θStar evalVal Vhat π s a (H : ℝ) ℓ h ω
        = ∑ _ℓ : Fin L, ∑ _h : Fin H, (H : ℝ) ^ 2 :=
          Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun h _ ↦ hω (ℓ, h)
      _ = (L : ℝ) * (H : ℝ) ^ 3 := by simp [pow_succ, mul_assoc]
  rw [integral_congr_ae hae, integral_const]
  simp

end VarianceDifferenceAndHorizon

end Papers.arxiv_2403_11175

end
end
