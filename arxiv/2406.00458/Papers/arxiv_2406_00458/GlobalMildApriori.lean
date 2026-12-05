module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Changbing Hu, Junyuan Yang, James D. Johnson, and Jiaxu Li, "Modeling the distribution of insulin
in pancreas", arXiv:2406.00458 (v1), https://arxiv.org/abs/2406.00458v1. Original paper copyright
(c) 2024 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.Semigroups.SemilinearGlobal
public import Papers.arxiv_2406_00458.Defs
public import TauCeti.Analysis.Semigroups.Basic
public import TauCeti.Analysis.Semigroups.GrowthBound

import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.ODE.Gronwall

/-!
# Two-Stage Grönwall A Priori Bounds and Global Mild Solutions for Decoupled Semigroups

Establishes an unconditional two-stage Grönwall a priori bound for the pancreatic glucose--insulin
reaction nonlinearity `reactionMap p` and deduces global existence and uniqueness of mild solutions
on `[0, ∞)` for any decoupled strongly continuous product semigroup `S = (S₁, S₂)` on `SpaceY p.L`
and on any reaction-invariant closed product subspace `WithLp 2 (X₁ × X₂)`. Because
`0 ≤ hillSecretion p G < σ` holds for every `G : ℝ` without sign restrictions, the insulin
component satisfies a self-contained linear integral Grönwall inequality independent of `G` and of
the truncation radius `R`, which then bounds the glucose component `G` globally in time.

## Main declarations

* `Papers.arxiv_2406_00458.integral_gronwall_Icc`: integral Grönwall inequality on `[0, T]`.
* `Papers.arxiv_2406_00458.decoupledSemigroup`,
  `Papers.arxiv_2406_00458.hasGrowthBound_decoupledSemigroup`: product $C_0$-semigroup on
  `WithLp 2 (E₁ × E₂)` and its exponential growth bound.
* `Papers.arxiv_2406_00458.two_stage_gronwall_bound`: reusable two-stage a priori Grönwall bound.
* `Papers.arxiv_2406_00458.existsUnique_global_mildSolution_of_decoupled`: global `[0, ∞)` mild
  existence and uniqueness on `SpaceY p.L` for any decoupled $C_0$-semigroup.
* `Papers.arxiv_2406_00458.reactionMapSubspace`,
  `Papers.arxiv_2406_00458.existsUnique_global_mildSolution_of_decoupled_subspace`: global mild
  existence and uniqueness on any reaction-invariant closed product subspace `WithLp 2 (X₁ × X₂)`.
-/

public section

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace Papers.arxiv_2406_00458

open TauCeti.Semigroups

/-! ### 1. Integral Grönwall inequality on `[0, T]` -/

/-- Integral Grönwall inequality on `[0, T]`: if `φ` is continuous and nonnegative on `[0, T]` and
satisfies `φ t ≤ A + K * ∫ τ in 0..t, φ τ` with `A ≥ 0` and `K ≥ 0`, then
`φ t ≤ A * exp (K * t)` for all `t ∈ [0, T]`. -/
theorem integral_gronwall_Icc {T A K : ℝ} (_hT : 0 ≤ T) (_hA : 0 ≤ A) (hK : 0 ≤ K)
    {φ : ℝ → ℝ} (hφ_cont : ContinuousOn φ (Set.Icc 0 T))
    (_hφ_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ φ t)
    (hineq : ∀ t ∈ Set.Icc 0 T, φ t ≤ A + K * ∫ τ in (0 : ℝ)..t, φ τ) :
    ∀ t ∈ Set.Icc 0 T, φ t ≤ A * Real.exp (K * t) := fun t ht ↦ by
  simpa only [sub_zero] using TauCeti.le_mul_exp_of_le_add_mul_integral hφ_cont hK hineq t ht

/-! ### 2. Decoupled product `C₀`-semigroup on `WithLp 2 (E₁ × E₂)` -/

section DecoupledSemigroup

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]

private noncomputable def prodLpCLM (A : E₁ →L[ℝ] E₁) (B : E₂ →L[ℝ] E₂) :
    WithLp 2 (E₁ × E₂) →L[ℝ] WithLp 2 (E₁ × E₂) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ WithLp.toLp 2 (A x.ofLp.1, B x.ofLp.2)
      map_add' := fun x y ↦ WithLp.ofLp_injective 2 <|
        Prod.ext (map_add A x.ofLp.1 y.ofLp.1) (map_add B x.ofLp.2 y.ofLp.2)
      map_smul' := fun r x ↦ WithLp.ofLp_injective 2 <|
        Prod.ext (map_smul A r x.ofLp.1) (map_smul B r x.ofLp.2) }
    (max ‖A‖ ‖B‖) fun x ↦ by
      set C : ℝ := max ‖A‖ ‖B‖
      have hC : 0 ≤ C := le_trans (norm_nonneg A) (le_max_left _ _)
      have h1 := (A.le_opNorm x.ofLp.1).trans
        (mul_le_mul_of_nonneg_right (le_max_left ‖A‖ ‖B‖) (norm_nonneg _))
      have h2 := (B.le_opNorm x.ofLp.2).trans
        (mul_le_mul_of_nonneg_right (le_max_right ‖A‖ ‖B‖) (norm_nonneg _))
      have hsq : ‖WithLp.toLp 2 (A x.ofLp.1, B x.ofLp.2)‖ ^ 2 ≤ (C * ‖x‖) ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2, mul_pow, WithLp.prod_norm_sq_eq_of_L2]
        have hs1 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        have hs2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
        change ‖A x.ofLp.1‖ ^ 2 + ‖B x.ofLp.2‖ ^ 2 ≤ C ^ 2 * (‖x.ofLp.1‖ ^ 2 + ‖x.ofLp.2‖ ^ 2)
        nlinarith [sq_nonneg C, sq_nonneg ‖x.ofLp.1‖, sq_nonneg ‖x.ofLp.2‖]
      change ‖WithLp.toLp 2 (A x.ofLp.1, B x.ofLp.2)‖ ≤ C * ‖x‖
      nlinarith [norm_nonneg (WithLp.toLp 2 (A x.ofLp.1, B x.ofLp.2)),
        mul_nonneg hC (norm_nonneg x)]

private lemma norm_prodLpCLM_le (A : E₁ →L[ℝ] E₁) (B : E₂ →L[ℝ] E₂) :
    ‖prodLpCLM A B‖ ≤ max ‖A‖ ‖B‖ :=
  LinearMap.mkContinuous_norm_le _ (le_trans (norm_nonneg A) (le_max_left _ _)) _

/-- Product strongly continuous semigroup acting independently as `S₁` on the first factor and
`S₂` on the second factor of `WithLp 2 (E₁ × E₂)`. -/
noncomputable def decoupledSemigroup
    (S₁ : StronglyContinuousSemigroup E₁) (S₂ : StronglyContinuousSemigroup E₂) :
    StronglyContinuousSemigroup (WithLp 2 (E₁ × E₂)) where
  toFun t := prodLpCLM (S₁ t) (S₂ t)
  map_zero' := by
    ext x : 1
    exact WithLp.ofLp_injective 2 <|
      Prod.ext (S₁.map_zero_apply x.ofLp.1) (S₂.map_zero_apply x.ofLp.2)
  map_add' s t := by
    ext x : 1
    exact WithLp.ofLp_injective 2 <|
      Prod.ext (S₁.map_add_apply s t x.ofLp.1) (S₂.map_add_apply s t x.ofLp.2)
  continuousAt_zero' x :=
    (WithLp.prod_continuous_toLp 2 E₁ E₂).continuousAt.comp
      ((S₁.continuousAt_zero x.ofLp.1).prodMk (S₂.continuousAt_zero x.ofLp.2))

/-- First coordinate of the action of `decoupledSemigroup S₁ S₂`. -/
theorem decoupledSemigroup_apply_fst (S₁ : StronglyContinuousSemigroup E₁)
    (S₂ : StronglyContinuousSemigroup E₂) (t : ℝ≥0) (x : WithLp 2 (E₁ × E₂)) :
    ((decoupledSemigroup S₁ S₂) t x).ofLp.1 = S₁ t x.ofLp.1 := by rfl

/-- Second coordinate of the action of `decoupledSemigroup S₁ S₂`. -/
theorem decoupledSemigroup_apply_snd (S₁ : StronglyContinuousSemigroup E₁)
    (S₂ : StronglyContinuousSemigroup E₂) (t : ℝ≥0) (x : WithLp 2 (E₁ × E₂)) :
    ((decoupledSemigroup S₁ S₂) t x).ofLp.2 = S₂ t x.ofLp.2 := by rfl

/-- First coordinate of `(decoupledSemigroup S₁ S₂).realOperator t x`. -/
theorem decoupledSemigroup_realOperator_fst (S₁ : StronglyContinuousSemigroup E₁)
    (S₂ : StronglyContinuousSemigroup E₂) (t : ℝ) (x : WithLp 2 (E₁ × E₂)) :
    ((decoupledSemigroup S₁ S₂).realOperator t x).ofLp.1 = S₁.realOperator t x.ofLp.1 := by
  rw [StronglyContinuousSemigroup.realOperator_def, StronglyContinuousSemigroup.realOperator_def]
  exact decoupledSemigroup_apply_fst S₁ S₂ t.toNNReal x

/-- Second coordinate of `(decoupledSemigroup S₁ S₂).realOperator t x`. -/
theorem decoupledSemigroup_realOperator_snd (S₁ : StronglyContinuousSemigroup E₁)
    (S₂ : StronglyContinuousSemigroup E₂) (t : ℝ) (x : WithLp 2 (E₁ × E₂)) :
    ((decoupledSemigroup S₁ S₂).realOperator t x).ofLp.2 = S₂.realOperator t x.ofLp.2 := by
  rw [StronglyContinuousSemigroup.realOperator_def, StronglyContinuousSemigroup.realOperator_def]
  exact decoupledSemigroup_apply_snd S₁ S₂ t.toNNReal x

/-- Exponential growth bound for a decoupled product semigroup `decoupledSemigroup S₁ S₂`. -/
theorem hasGrowthBound_decoupledSemigroup
    {S₁ : StronglyContinuousSemigroup E₁} {S₂ : StronglyContinuousSemigroup E₂}
    {ω₁ M₁ ω₂ M₂ : ℝ} (h₁ : S₁.HasGrowthBound ω₁ M₁) (h₂ : S₂.HasGrowthBound ω₂ M₂) :
    (decoupledSemigroup S₁ S₂).HasGrowthBound (max ω₁ ω₂) (max M₁ M₂) := by
  refine StronglyContinuousSemigroup.hasGrowthBound_of_bound
    (h₁.one_le.trans (le_max_left M₁ M₂)) fun t ht ↦ ?_
  rw [StronglyContinuousSemigroup.realOperator_def]
  refine (norm_prodLpCLM_le (S₁ t.toNNReal) (S₂ t.toNNReal)).trans (max_le ?_ ?_)
  · rw [← StronglyContinuousSemigroup.realOperator_def]
    exact (h₁.mono (le_max_left ω₁ ω₂) (le_max_left M₁ M₂)).bound t ht
  · rw [← StronglyContinuousSemigroup.realOperator_def]
    exact (h₂.mono (le_max_right ω₁ ω₂) (le_max_right M₁ M₂)).bound t ht

end DecoupledSemigroup

/-! ### 3. Two-stage Grönwall a priori bound -/

private lemma continuousOn_exp_sub (ω t : ℝ) (s : Set ℝ) :
    ContinuousOn (fun τ : ℝ ↦ Real.exp (ω * (t - τ))) s :=
  (Real.continuous_exp.comp
    (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn

private lemma intervalIntegrable_exp_mul {M ω t : ℝ} (ht : 0 ≤ t) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 t)) :
    IntervalIntegrable (fun τ ↦ M * Real.exp (ω * (t - τ)) * f τ) volume 0 t := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [Set.uIcc_of_le ht]
  exact (continuousOn_const.mul (continuousOn_exp_sub ω t _)).mul hf

private lemma exp_kernel_gronwall_Icc {T M ω x₀ C K : ℝ}
    (hT : 0 ≤ T) (hM : 0 ≤ M) (hω : 0 ≤ ω) (hx₀ : 0 ≤ x₀) (hC : 0 ≤ C) (hK : 0 ≤ K)
    {φ : ℝ → ℝ} (hφ_cont : ContinuousOn φ (Set.Icc 0 T))
    (hφ_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ φ t)
    (hineq : ∀ t ∈ Set.Icc 0 T,
      φ t ≤ M * Real.exp (ω * t) * x₀ +
        ∫ τ in (0 : ℝ)..t, M * Real.exp (ω * (t - τ)) * (C + K * φ τ)) :
    ∀ t ∈ Set.Icc 0 T, φ t ≤ (M * x₀ + M * C * T) * Real.exp ((ω + M * K) * T) := by
  let ψ : ℝ → ℝ := fun τ ↦ Real.exp (-ω * τ) * φ τ
  have hψ_cont : ContinuousOn ψ (Set.Icc 0 T) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hφ_cont
  have hψ_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ ψ t := fun t ht ↦
    mul_nonneg (Real.exp_nonneg _) (hφ_nn t ht)
  have hψ_ineq : ∀ t ∈ Set.Icc 0 T,
      ψ t ≤ (M * x₀ + M * C * T) + (M * K) * ∫ τ in (0 : ℝ)..t, ψ τ := by
    intro t ht
    have hmul : ψ t ≤ Real.exp (-ω * t) * (M * Real.exp (ω * t) * x₀) +
        Real.exp (-ω * t) *
          ∫ τ in (0 : ℝ)..t, M * Real.exp (ω * (t - τ)) * (C + K * φ τ) := by
      simpa only [mul_add] using mul_le_mul_of_nonneg_left (hineq t ht) (Real.exp_nonneg (-ω * t))
    have hterm1 : Real.exp (-ω * t) * (M * Real.exp (ω * t) * x₀) = M * x₀ := by
      have hexp : Real.exp (-ω * t) * Real.exp (ω * t) = 1 := by
        rw [← Real.exp_add, show -ω * t + ω * t = 0 by ring, Real.exp_zero]
      calc Real.exp (-ω * t) * (M * Real.exp (ω * t) * x₀)
          = M * (Real.exp (-ω * t) * Real.exp (ω * t)) * x₀ := by ring
        _ = M * x₀ := by rw [hexp, mul_one]
    have hsub : Set.Icc 0 t ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right ht.2
    have hψ_sub : ContinuousOn ψ (Set.Icc 0 t) := hψ_cont.mono hsub
    have hmono : Real.exp (-ω * t) *
          ∫ τ in (0 : ℝ)..t, M * Real.exp (ω * (t - τ)) * (C + K * φ τ) ≤
        ∫ τ in (0 : ℝ)..t, (M * C + (M * K) * ψ τ) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on ht.1
        ((intervalIntegrable_exp_mul (M := M) (ω := ω) ht.1
          (continuousOn_const.add (continuousOn_const.mul (hφ_cont.mono hsub)))).const_mul _)
        (ContinuousOn.intervalIntegrable (by
          rw [Set.uIcc_of_le ht.1]; exact continuousOn_const.add (continuousOn_const.mul hψ_sub)))
        fun τ hτ ↦ ?_
      have hexp : Real.exp (-ω * t) * Real.exp (ω * (t - τ)) = Real.exp (-ω * τ) := by
        rw [← Real.exp_add]; congr 1; ring
      have hrew : Real.exp (-ω * t) * (M * Real.exp (ω * (t - τ)) * (C + K * φ τ)) =
          M * C * Real.exp (-ω * τ) + (M * K) * ψ τ := by
        dsimp only [ψ]; linear_combination M * (C + K * φ τ) * hexp
      rw [hrew]
      have hMC_le : M * C * Real.exp (-ω * τ) ≤ M * C := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left
          (Real.exp_le_one_iff.mpr (by nlinarith [hτ.1])) (mul_nonneg hM hC)
      linarith
    have hsplit : ∫ τ in (0 : ℝ)..t, (M * C + (M * K) * ψ τ) =
        M * C * t + (M * K) * ∫ τ in (0 : ℝ)..t, ψ τ := by
      rw [intervalIntegral.integral_add intervalIntegrable_const (ContinuousOn.intervalIntegrable
          (by rw [Set.uIcc_of_le ht.1]; exact continuousOn_const.mul hψ_sub)),
        intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm t (M * C),
        intervalIntegral.integral_const_mul]
    have hMCt : M * C * t ≤ M * C * T := mul_le_mul_of_nonneg_left ht.2 (mul_nonneg hM hC)
    linarith
  have hA_nn : 0 ≤ M * x₀ + M * C * T :=
    add_nonneg (mul_nonneg hM hx₀) (mul_nonneg (mul_nonneg hM hC) hT)
  have hgron := integral_gronwall_Icc hT hA_nn (mul_nonneg hM hK) hψ_cont hψ_nn hψ_ineq
  intro t ht
  have hφ_eq : φ t = Real.exp (ω * t) * ψ t := by
    dsimp only [ψ]
    rw [← mul_assoc, ← Real.exp_add, show ω * t + -ω * t = 0 by ring, Real.exp_zero, one_mul]
  rw [hφ_eq]
  calc Real.exp (ω * t) * ψ t
      ≤ Real.exp (ω * t) * ((M * x₀ + M * C * T) * Real.exp (M * K * t)) :=
        mul_le_mul_of_nonneg_left (hgron t ht) (Real.exp_nonneg _)
    _ = (M * x₀ + M * C * T) * Real.exp ((ω + M * K) * t) := by
        rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
    _ ≤ (M * x₀ + M * C * T) * Real.exp ((ω + M * K) * T) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left ht.2 (add_nonneg hω (mul_nonneg hM hK)))) hA_nn

/-- Two-stage Grönwall a priori bound for the pancreatic glucose--insulin integral inequalities on
`[0, T]`: the insulin norm `iNorm` is bounded first independently of `gNorm`, and substituting that
bound into the glucose integral inequality yields an explicit exponential bound on `gNorm`. -/
theorem two_stage_gronwall_bound (p : Params) {T M ω G₀_n I₀_n : ℝ}
    (hT : 0 ≤ T) (hM : 0 ≤ M) (hω : 0 ≤ ω) (hG₀ : 0 ≤ G₀_n) (hI₀ : 0 ≤ I₀_n)
    {gNorm iNorm : ℝ → ℝ}
    (hg_cont : ContinuousOn gNorm (Set.Icc 0 T))
    (hi_cont : ContinuousOn iNorm (Set.Icc 0 T))
    (hg_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ gNorm t)
    (hi_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ iNorm t)
    (hi_ineq : ∀ t ∈ Set.Icc 0 T,
      iNorm t ≤ M * Real.exp (ω * t) * I₀_n +
        ∫ τ in (0 : ℝ)..t, M * Real.exp (ω * (t - τ)) * (p.σ + p.dI * iNorm τ))
    (hg_ineq : ∀ t ∈ Set.Icc 0 T,
      gNorm t ≤ M * Real.exp (ω * t) * G₀_n +
        ∫ τ in (0 : ℝ)..t, M * Real.exp (ω * (t - τ)) * (p.gIn + p.a * gNorm τ * iNorm τ)) :
    ∀ t ∈ Set.Icc 0 T,
      iNorm t ≤ (M * I₀_n + M * p.σ * T) * Real.exp ((ω + M * p.dI) * T) ∧
      gNorm t ≤ (M * G₀_n + M * p.gIn * T) *
        Real.exp ((ω + M * p.a *
          ((M * I₀_n + M * p.σ * T) * Real.exp ((ω + M * p.dI) * T))) * T) := by
  let B_I : ℝ := (M * I₀_n + M * p.σ * T) * Real.exp ((ω + M * p.dI) * T)
  have hBI_bound := exp_kernel_gronwall_Icc hT hM hω hI₀ p.hσ.le p.hdI.le hi_cont hi_nn hi_ineq
  have hBI_nn : 0 ≤ B_I := mul_nonneg (add_nonneg (mul_nonneg hM hI₀)
    (mul_nonneg (mul_nonneg hM p.hσ.le) hT)) (Real.exp_nonneg _)
  have hg_lin : ∀ t ∈ Set.Icc 0 T,
      gNorm t ≤ M * Real.exp (ω * t) * G₀_n +
        ∫ τ in (0 : ℝ)..t, M * Real.exp (ω * (t - τ)) * (p.gIn + (p.a * B_I) * gNorm τ) := by
    intro t ht
    have hsub : Set.Icc 0 t ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right ht.2
    have hg_sub := hg_cont.mono hsub
    have hmono : ∫ τ in (0 : ℝ)..t,
          M * Real.exp (ω * (t - τ)) * (p.gIn + p.a * gNorm τ * iNorm τ) ≤
        ∫ τ in (0 : ℝ)..t,
          M * Real.exp (ω * (t - τ)) * (p.gIn + (p.a * B_I) * gNorm τ) := by
      refine intervalIntegral.integral_mono_on ht.1
        (intervalIntegrable_exp_mul ht.1
          (continuousOn_const.add ((continuousOn_const.mul hg_sub).mul (hi_cont.mono hsub))))
        (intervalIntegrable_exp_mul ht.1 (continuousOn_const.add (continuousOn_const.mul hg_sub)))
        fun τ hτ ↦ ?_
      have hτT := hsub hτ
      have hprod : p.a * gNorm τ * iNorm τ ≤ (p.a * B_I) * gNorm τ :=
        (mul_le_mul_of_nonneg_left (hBI_bound τ hτT)
          (mul_nonneg p.ha.le (hg_nn τ hτT))).trans_eq (by ring)
      exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hM (Real.exp_nonneg _))
    linarith [hg_ineq t ht]
  have hBG_bound := exp_kernel_gronwall_Icc hT hM hω hG₀ p.hgIn.le (mul_nonneg p.ha.le hBI_nn)
    hg_cont hg_nn hg_lin
  intro t ht
  refine ⟨hBI_bound t ht, ?_⟩
  have h := hBG_bound t ht
  dsimp only [B_I] at h
  rwa [← mul_assoc M p.a] at h

/-! ### 4. Global `[0, ∞)` mild solutions for decoupled semigroups -/

section ProductHelpers

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]

private noncomputable def fstLpCLM : WithLp 2 (E₁ × E₂) →L[ℝ] E₁ :=
  (ContinuousLinearMap.fst ℝ E₁ E₂).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).toContinuousLinearMap

private noncomputable def sndLpCLM : WithLp 2 (E₁ × E₂) →L[ℝ] E₂ :=
  (ContinuousLinearMap.snd ℝ E₁ E₂).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).toContinuousLinearMap

private lemma norm_radialRetract_map_le {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {R : ℝ} (hR : 0 ≤ R) (π : X →ₗ[ℝ] E) (u : X) :
    ‖π (radialRetract R u)‖ ≤ ‖π u‖ := by
  rw [radialRetract_def]; split_ifs with hu
  · exact le_rfl
  · have hu_pos : 0 < ‖u‖ := lt_of_le_of_lt hR (lt_of_not_ge hu)
    rw [map_smul, norm_smul, Real.norm_of_nonneg (div_nonneg hR hu_pos.le)]
    exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hu_pos).mpr (le_of_not_ge hu))

omit [NormedSpace ℝ E₁] [NormedSpace ℝ E₂] in
private lemma norm_withLp_le_add (u : WithLp 2 (E₁ × E₂)) : ‖u‖ ≤ ‖u.ofLp.1‖ + ‖u.ofLp.2‖ := by
  have hsq : ‖u‖ ^ 2 ≤ (‖u.ofLp.1‖ + ‖u.ofLp.2‖) ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖u.ofLp.1‖ ^ 2 + ‖u.ofLp.2‖ ^ 2 ≤ (‖u.ofLp.1‖ + ‖u.ofLp.2‖) ^ 2
    nlinarith [norm_nonneg u.ofLp.1, norm_nonneg u.ofLp.2]
  nlinarith [norm_nonneg u, norm_nonneg u.ofLp.1, norm_nonneg u.ofLp.2]

end ProductHelpers

private lemma norm_mild_proj_le {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {S : StronglyContinuousSemigroup X} {S₀ : StronglyContinuousSemigroup E}
    {ω M T : ℝ} (hM : 0 ≤ M) (hb : S₀.HasGrowthBound ω M) (π : X →L[ℝ] E)
    {u f : ℝ → X} {u₀ : X} {ψ : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Icc 0 T)) (hψ_cont : ContinuousOn ψ (Set.Icc 0 T))
    (hint_u : ∀ s ∈ Set.Icc 0 T,
      IntervalIntegrable (fun τ ↦ S.realOperator (s - τ) (f τ)) volume 0 s)
    (heq : ∀ s ∈ Set.Icc 0 T,
      u s = S.realOperator s u₀ + ∫ τ in (0 : ℝ)..s, S.realOperator (s - τ) (f τ))
    (hcomm : ∀ (r : ℝ) (x : X), π (S.realOperator r x) = S₀.realOperator r (π x))
    (hf_bd : ∀ τ ∈ Set.Icc 0 T, ‖π (f τ)‖ ≤ ψ τ) :
    ∀ s ∈ Set.Icc 0 T, ‖π (u s)‖ ≤ M * Real.exp (ω * s) * ‖π u₀‖ +
      ∫ τ in (0 : ℝ)..s, M * Real.exp (ω * (s - τ)) * ψ τ := by
  intro s hs
  have hsub : Set.Icc 0 s ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right hs.2
  have hproj_eq : π (u s) =
      S₀.realOperator s (π u₀) + ∫ τ in (0 : ℝ)..s, S₀.realOperator (s - τ) (π (f τ)) := by
    have h := congrArg π (heq s hs)
    rw [map_add, ← π.intervalIntegral_comp_comm (hint_u s hs), hcomm] at h
    simpa only [Function.comp_apply, hcomm] using h
  have h1 := ((S₀.realOperator s).le_opNorm (π u₀)).trans
    (mul_le_mul_of_nonneg_right (hb.bound s hs.1) (norm_nonneg _))
  have hint_l : IntervalIntegrable (fun τ ↦ ‖S₀.realOperator (s - τ) (π (f τ))‖) volume 0 s :=
    ContinuousOn.intervalIntegrable (by
      rw [Set.uIcc_of_le hs.1]
      exact (S₀.continuousOn_realOperator_apply (continuous_const.sub continuous_id).continuousOn
        ((π.continuous.comp_continuousOn hf_cont).mono hsub)).norm)
  have h2 : ‖∫ τ in (0 : ℝ)..s, S₀.realOperator (s - τ) (π (f τ))‖ ≤
      ∫ τ in (0 : ℝ)..s, M * Real.exp (ω * (s - τ)) * ψ τ :=
    (intervalIntegral.norm_integral_le_integral_norm hs.1).trans <|
      intervalIntegral.integral_mono_on hs.1 hint_l
        (intervalIntegrable_exp_mul hs.1 (hψ_cont.mono hsub)) fun τ hτ ↦
          ((S₀.realOperator _).le_opNorm _).trans
            (mul_le_mul (hb.bound (s - τ) (sub_nonneg.mpr hτ.2)) (hf_bd τ (hsub hτ))
              (norm_nonneg _) (mul_nonneg hM (Real.exp_nonneg _)))
  rw [hproj_eq]
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

private lemma existsUnique_global_mildSolution_of_decoupled_core {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂]
    (p : Params) (S₁ : StronglyContinuousSemigroup E₁) (S₂ : StronglyContinuousSemigroup E₂)
    {F : WithLp 2 (E₁ × E₂) → WithLp 2 (E₁ × E₂)}
    (hF_lip : ∀ r : ℝ, 0 ≤ r → ∃ L : ℝ, 0 ≤ L ∧
      ∀ x ∈ Metric.closedBall (0 : WithLp 2 (E₁ × E₂)) r,
      ∀ y ∈ Metric.closedBall (0 : WithLp 2 (E₁ × E₂)) r, ‖F x - F y‖ ≤ L * ‖x - y‖)
    (hF_fst : ∀ u : WithLp 2 (E₁ × E₂),
      ‖(F u).ofLp.1‖ ≤ p.gIn + p.a * ‖u.ofLp.1‖ * ‖u.ofLp.2‖)
    (hF_snd : ∀ u : WithLp 2 (E₁ × E₂),
      ‖(F u).ofLp.2‖ ≤ p.σ + p.dI * ‖u.ofLp.2‖)
    (u₀ : WithLp 2 (E₁ × E₂)) :
    ∃ u : ℝ → WithLp 2 (E₁ × E₂),
      (∀ T : ℝ, 0 ≤ T →
        FractionalEvolution.IsSemilinearMildSolutionOn (decoupledSemigroup S₁ S₂) F u₀ T u) ∧
      ∀ T : ℝ, 0 ≤ T → ∀ v : ℝ → WithLp 2 (E₁ × E₂),
        FractionalEvolution.IsSemilinearMildSolutionOn (decoupledSemigroup S₁ S₂) F u₀ T v →
          Set.EqOn v u (Set.Icc 0 T) := by
  obtain ⟨ω₁, M₁, hω₁, hb₁⟩ := S₁.existsGrowthBound_ge_omega 0
  obtain ⟨ω₂, M₂, _, hb₂⟩ := S₂.existsGrowthBound_ge_omega 0
  let ω : ℝ := max ω₁ ω₂
  let M : ℝ := max M₁ M₂
  have hω : 0 ≤ ω := hω₁.trans (le_max_left ω₁ ω₂)
  have hM : 0 ≤ M := (zero_le_one.trans hb₁.one_le).trans (le_max_left M₁ M₂)
  have hb₁' : S₁.HasGrowthBound ω M := hb₁.mono (le_max_left ω₁ ω₂) (le_max_left M₁ M₂)
  have hb₂' : S₂.HasGrowthBound ω M := hb₂.mono (le_max_right ω₁ ω₂) (le_max_right M₁ M₂)
  let B_I : ℝ → ℝ := fun T ↦ (M * ‖u₀.ofLp.2‖ + M * p.σ * T) * Real.exp ((ω + M * p.dI) * T)
  let B_G : ℝ → ℝ := fun T ↦
    (M * ‖u₀.ofLp.1‖ + M * p.gIn * T) * Real.exp ((ω + M * p.a * B_I T) * T)
  refine exists_global_semilinearMildSolution_of_bounded (decoupledSemigroup S₁ S₂) hF_lip u₀
    (fun T ↦ B_G T + B_I T) fun T hT ↦ ?_
  have hBT_nn : 0 ≤ B_G T + B_I T := add_nonneg
    (mul_nonneg (add_nonneg (mul_nonneg hM (norm_nonneg _))
      (mul_nonneg (mul_nonneg hM p.hgIn.le) hT)) (Real.exp_nonneg _))
    (mul_nonneg (add_nonneg (mul_nonneg hM (norm_nonneg _))
      (mul_nonneg (mul_nonneg hM p.hσ.le) hT)) (Real.exp_nonneg _))
  refine ⟨hBT_nn, fun R hR hTR t ht ↦ ?_⟩
  have hR_nn : 0 ≤ R := hBT_nn.trans hR
  let uR : ℝ → WithLp 2 (E₁ × E₂) :=
    fun s ↦ semilinearMildFlow (decoupledSemigroup S₁ S₂) (truncateLipschitz F R) hTR s u₀
  have hsol := isSemilinearMildSolutionOn_semilinearMildFlow
    (decoupledSemigroup S₁ S₂) (truncateLipschitz F R) hTR u₀ hT
  have hFRu_cont : ContinuousOn (fun τ ↦ truncateLipschitz F R (uR τ)) (Set.Icc 0 T) := by
    obtain ⟨L', hL', hLip'⟩ := hTR
    exact (LipschitzWith.of_dist_le_mul (K := ⟨L', hL'⟩) fun x y ↦ by
      rw [dist_eq_norm, dist_eq_norm]; exact hLip' x y).continuous.comp_continuousOn
      hsol.continuousOn
  let gNorm : ℝ → ℝ := fun s ↦ ‖(uR s).ofLp.1‖
  let iNorm : ℝ → ℝ := fun s ↦ ‖(uR s).ofLp.2‖
  have hg_cont : ContinuousOn gNorm (Set.Icc 0 T) :=
    (fstLpCLM.continuous.comp_continuousOn hsol.continuousOn).norm
  have hi_cont : ContinuousOn iNorm (Set.Icc 0 T) :=
    (sndLpCLM.continuous.comp_continuousOn hsol.continuousOn).norm
  have hint_full : ∀ s ∈ Set.Icc 0 T, IntervalIntegrable
      (fun τ ↦ (decoupledSemigroup S₁ S₂).realOperator (s - τ) (truncateLipschitz F R (uR τ)))
      volume 0 s := fun s hs ↦ ContinuousOn.intervalIntegrable (by
    rw [Set.uIcc_of_le hs.1]
    exact (decoupledSemigroup S₁ S₂).continuousOn_realOperator_apply
      (continuous_const.sub continuous_id).continuousOn
      (hFRu_cont.mono (Set.Icc_subset_Icc_right hs.2)))
  have hi_ineq : ∀ s ∈ Set.Icc 0 T, iNorm s ≤ M * Real.exp (ω * s) * ‖u₀.ofLp.2‖ +
      ∫ τ in (0 : ℝ)..s, M * Real.exp (ω * (s - τ)) * (p.σ + p.dI * iNorm τ) :=
    norm_mild_proj_le hM hb₂' sndLpCLM hFRu_cont
      (continuousOn_const.add (continuousOn_const.mul hi_cont)) hint_full
      (fun s hs ↦ hsol.eq_integral hs) (decoupledSemigroup_realOperator_snd S₁ S₂)
      (fun τ _ ↦ by
        change ‖(truncateLipschitz F R (uR τ)).ofLp.2‖ ≤ p.σ + p.dI * iNorm τ
        rw [truncateLipschitz_def]
        exact (hF_snd (radialRetract R (uR τ))).trans <| add_le_add le_rfl
          (mul_le_mul_of_nonneg_left
            (norm_radialRetract_map_le hR_nn sndLpCLM.toLinearMap (uR τ)) p.hdI.le))
  have hg_ineq : ∀ s ∈ Set.Icc 0 T, gNorm s ≤ M * Real.exp (ω * s) * ‖u₀.ofLp.1‖ +
      ∫ τ in (0 : ℝ)..s, M * Real.exp (ω * (s - τ)) * (p.gIn + p.a * gNorm τ * iNorm τ) :=
    norm_mild_proj_le hM hb₁' fstLpCLM hFRu_cont
      (continuousOn_const.add ((continuousOn_const.mul hg_cont).mul hi_cont)) hint_full
      (fun s hs ↦ hsol.eq_integral hs) (decoupledSemigroup_realOperator_fst S₁ S₂)
      (fun τ _ ↦ by
        change ‖(truncateLipschitz F R (uR τ)).ofLp.1‖ ≤ p.gIn + p.a * gNorm τ * iNorm τ
        rw [truncateLipschitz_def]
        exact (hF_fst (radialRetract R (uR τ))).trans <| add_le_add le_rfl <|
          mul_le_mul (mul_le_mul_of_nonneg_left
            (norm_radialRetract_map_le hR_nn fstLpCLM.toLinearMap (uR τ)) p.ha.le)
            (norm_radialRetract_map_le hR_nn sndLpCLM.toLinearMap (uR τ)) (norm_nonneg _)
            (mul_nonneg p.ha.le (norm_nonneg _)))
  obtain ⟨hi_bd, hg_bd⟩ := two_stage_gronwall_bound p hT hM hω (norm_nonneg _) (norm_nonneg _)
    hg_cont hi_cont (fun _ _ ↦ norm_nonneg _) (fun _ _ ↦ norm_nonneg _) hi_ineq hg_ineq t ht
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (norm_withLp_le_add (uR t)).trans (add_le_add hg_bd hi_bd)

private lemma norm_reactionMap_fst_le (p : Params) (u : SpaceY p.L) :
    ‖(reactionMap p u).ofLp.1‖ ≤ p.gIn + p.a * ‖u.ofLp.1‖ * ‖u.ofLp.2‖ := by
  rw [BoundedContinuousFunction.norm_le (add_nonneg p.hgIn.le
    (mul_nonneg (mul_nonneg p.ha.le (norm_nonneg _)) (norm_nonneg _)))]
  intro x; rw [Real.norm_eq_abs]
  change |p.gIn - p.a * u.ofLp.1 x * u.ofLp.2 x| ≤ _
  refine (abs_sub _ _).trans ?_
  rw [abs_of_pos p.hgIn, abs_mul, abs_mul, abs_of_pos p.ha]
  exact add_le_add le_rfl <| mul_le_mul
    (mul_le_mul_of_nonneg_left (BoundedContinuousFunction.norm_coe_le_norm u.ofLp.1 x) p.ha.le)
    (BoundedContinuousFunction.norm_coe_le_norm u.ofLp.2 x) (abs_nonneg _)
    (mul_nonneg p.ha.le (norm_nonneg _))

private lemma norm_reactionMap_snd_le (p : Params) (u : SpaceY p.L) :
    ‖(reactionMap p u).ofLp.2‖ ≤ p.σ + p.dI * ‖u.ofLp.2‖ := by
  rw [BoundedContinuousFunction.norm_le (add_nonneg p.hσ.le (mul_nonneg p.hdI.le (norm_nonneg _)))]
  intro x; rw [Real.norm_eq_abs]
  change |hillSecretion p (u.ofLp.1 x) - p.dI * u.ofLp.2 x| ≤ _
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (hillSecretion_nonneg p _), abs_mul, abs_of_pos p.hdI]
  exact add_le_add (hillSecretion_lt_sigma p _).le
    (mul_le_mul_of_nonneg_left (BoundedContinuousFunction.norm_coe_le_norm u.ofLp.2 x) p.hdI.le)

/-- Global `[0, ∞)` existence and uniqueness of mild solutions to the pancreatic glucose--insulin
reaction system on `SpaceY p.L` driven by any decoupled strongly continuous semigroup
`decoupledSemigroup S₁ S₂`, for every initial datum `u₀ : SpaceY p.L` without sign restrictions. -/
theorem existsUnique_global_mildSolution_of_decoupled (p : Params)
    (S₁ S₂ : StronglyContinuousSemigroup (SpaceX p.L)) (u₀ : SpaceY p.L) :
    ∃ u : ℝ → SpaceY p.L,
      (∀ T : ℝ, 0 ≤ T →
        FractionalEvolution.IsSemilinearMildSolutionOn (decoupledSemigroup S₁ S₂)
          (reactionMap p) u₀ T u) ∧
      ∀ T : ℝ, 0 ≤ T → ∀ v : ℝ → SpaceY p.L,
        FractionalEvolution.IsSemilinearMildSolutionOn (decoupledSemigroup S₁ S₂)
          (reactionMap p) u₀ T v → Set.EqOn v u (Set.Icc 0 T) :=
  existsUnique_global_mildSolution_of_decoupled_core p S₁ S₂
    (fun r hr ↦ ⟨2 * p.a * r + p.σ / p.b + p.dI,
      add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) p.ha.le) hr)
        (div_nonneg p.hσ.le p.hb.le)) p.hdI.le,
      fun x hx y hy ↦ reactionMap_lipschitzOn_closedBall p hr x y
        (mem_closedBall_zero_iff.mp hx) (mem_closedBall_zero_iff.mp hy)⟩)
    (norm_reactionMap_fst_le p) (norm_reactionMap_snd_le p) u₀

/-! ### 5. Global `[0, ∞)` mild solutions on reaction-invariant closed product subspaces -/

section ReactionSubspace

variable (p : Params) {X₁ X₂ : Submodule ℝ (SpaceX p.L)}
  (hinv : ∀ u : WithLp 2 (X₁ × X₂),
    (reactionMap p (WithLp.toLp 2 (u.ofLp.1.1, u.ofLp.2.1))).ofLp.1 ∈ X₁ ∧
    (reactionMap p (WithLp.toLp 2 (u.ofLp.1.1, u.ofLp.2.1))).ofLp.2 ∈ X₂)

/-- Restriction of the Nemytskii reaction operator `reactionMap p` to a reaction-invariant product
subspace `WithLp 2 (X₁ × X₂)` of `SpaceY p.L`. -/
noncomputable def reactionMapSubspace (u : WithLp 2 (X₁ × X₂)) : WithLp 2 (X₁ × X₂) :=
  WithLp.toLp 2
    (⟨(reactionMap p (WithLp.toLp 2 (u.ofLp.1.1, u.ofLp.2.1))).ofLp.1, (hinv u).1⟩,
     ⟨(reactionMap p (WithLp.toLp 2 (u.ofLp.1.1, u.ofLp.2.1))).ofLp.2, (hinv u).2⟩)

/-- Definitional unfolding of `reactionMapSubspace`. -/
theorem reactionMapSubspace_def (u : WithLp 2 (X₁ × X₂)) :
    reactionMapSubspace p hinv u =
      WithLp.toLp 2
        (⟨(reactionMap p (WithLp.toLp 2 (u.ofLp.1.1, u.ofLp.2.1))).ofLp.1, (hinv u).1⟩,
         ⟨(reactionMap p (WithLp.toLp 2 (u.ofLp.1.1, u.ofLp.2.1))).ofLp.2, (hinv u).2⟩) := by
  rfl

/-- First coordinate of `reactionMapSubspace` coerced into `SpaceX p.L`. -/
theorem reactionMapSubspace_apply_fst (u : WithLp 2 (X₁ × X₂)) :
    ((reactionMapSubspace p hinv u).ofLp.1 : SpaceX p.L) =
      (reactionMap p (WithLp.toLp 2 (u.ofLp.1.1, u.ofLp.2.1))).ofLp.1 := by rfl

/-- Second coordinate of `reactionMapSubspace` coerced into `SpaceX p.L`. -/
theorem reactionMapSubspace_apply_snd (u : WithLp 2 (X₁ × X₂)) :
    ((reactionMapSubspace p hinv u).ofLp.2 : SpaceX p.L) =
      (reactionMap p (WithLp.toLp 2 (u.ofLp.1.1, u.ofLp.2.1))).ofLp.2 := by rfl

end ReactionSubspace

private lemma norm_embed_subspace {L : ℝ} {X₁ X₂ : Submodule ℝ (SpaceX L)}
    (u : WithLp 2 (X₁ × X₂)) : ‖(WithLp.toLp 2 (u.ofLp.1.1, u.ofLp.2.1) : SpaceY L)‖ = ‖u‖ := by
  have hsq : ‖(WithLp.toLp 2 (u.ofLp.1.1, u.ofLp.2.1) : SpaceY L)‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]; rfl
  nlinarith [norm_nonneg (WithLp.toLp 2 (u.ofLp.1.1, u.ofLp.2.1) : SpaceY L), norm_nonneg u]

private lemma embed_subspace_sub {L : ℝ} {X₁ X₂ : Submodule ℝ (SpaceX L)}
    (u v : WithLp 2 (X₁ × X₂)) :
    (WithLp.toLp 2 ((u - v).ofLp.1.1, (u - v).ofLp.2.1) : SpaceY L) =
      WithLp.toLp 2 (u.ofLp.1.1, u.ofLp.2.1) - WithLp.toLp 2 (v.ofLp.1.1, v.ofLp.2.1) :=
  WithLp.ofLp_injective 2 (Prod.ext rfl rfl)

/-- Global `[0, ∞)` existence and uniqueness of mild solutions to `reactionMapSubspace p hinv` on
any reaction-invariant closed product subspace `WithLp 2 (X₁ × X₂)` driven by a decoupled strongly
continuous semigroup `decoupledSemigroup S₁ S₂`. -/
theorem existsUnique_global_mildSolution_of_decoupled_subspace (p : Params)
    {X₁ X₂ : Submodule ℝ (SpaceX p.L)} [CompleteSpace X₁] [CompleteSpace X₂]
    (hinv : ∀ u : WithLp 2 (X₁ × X₂),
      (reactionMap p (WithLp.toLp 2 (u.ofLp.1.1, u.ofLp.2.1))).ofLp.1 ∈ X₁ ∧
      (reactionMap p (WithLp.toLp 2 (u.ofLp.1.1, u.ofLp.2.1))).ofLp.2 ∈ X₂)
    (S₁ : StronglyContinuousSemigroup X₁) (S₂ : StronglyContinuousSemigroup X₂)
    (u₀ : WithLp 2 (X₁ × X₂)) :
    ∃ u : ℝ → WithLp 2 (X₁ × X₂),
      (∀ T : ℝ, 0 ≤ T →
        FractionalEvolution.IsSemilinearMildSolutionOn (decoupledSemigroup S₁ S₂)
          (reactionMapSubspace p hinv) u₀ T u) ∧
      ∀ T : ℝ, 0 ≤ T → ∀ v : ℝ → WithLp 2 (X₁ × X₂),
        FractionalEvolution.IsSemilinearMildSolutionOn (decoupledSemigroup S₁ S₂)
          (reactionMapSubspace p hinv) u₀ T v → Set.EqOn v u (Set.Icc 0 T) := by
  refine existsUnique_global_mildSolution_of_decoupled_core p S₁ S₂ ?_
    (fun u ↦ by simpa only [← reactionMapSubspace_apply_fst p hinv u, Submodule.norm_coe] using
      norm_reactionMap_fst_le p (WithLp.toLp 2 (u.ofLp.1.1, u.ofLp.2.1)))
    (fun u ↦ by simpa only [← reactionMapSubspace_apply_snd p hinv u, Submodule.norm_coe] using
      norm_reactionMap_snd_le p (WithLp.toLp 2 (u.ofLp.1.1, u.ofLp.2.1))) u₀
  intro r hr
  refine ⟨2 * p.a * r + p.σ / p.b + p.dI, add_nonneg (add_nonneg
    (mul_nonneg (mul_nonneg (by norm_num) p.ha.le) hr) (div_nonneg p.hσ.le p.hb.le)) p.hdI.le,
    fun x hx y hy ↦ ?_⟩
  let ex : SpaceY p.L := WithLp.toLp 2 (x.ofLp.1.1, x.ofLp.2.1)
  let ey : SpaceY p.L := WithLp.toLp 2 (y.ofLp.1.1, y.ofLp.2.1)
  have hL : ‖reactionMapSubspace p hinv x - reactionMapSubspace p hinv y‖ =
      ‖reactionMap p ex - reactionMap p ey‖ := by
    rw [← norm_embed_subspace, embed_subspace_sub]; rfl
  have hR : ‖x - y‖ = ‖ex - ey‖ := by rw [← norm_embed_subspace, embed_subspace_sub]
  rw [hL, hR]
  exact reactionMap_lipschitzOn_closedBall p hr ex ey
    (by rw [norm_embed_subspace]; exact mem_closedBall_zero_iff.mp hx)
    (by rw [norm_embed_subspace]; exact mem_closedBall_zero_iff.mp hy)

end Papers.arxiv_2406_00458
