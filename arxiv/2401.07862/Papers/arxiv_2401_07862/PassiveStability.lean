module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxence Lamarque, Luke Bhan, Yuanyuan Shi,
   Miroslav Krstic, "Adaptive Neural-Operator Backstepping Control of a Benchmark Hyperbolic
   PDE", arXiv:2401.07862 (v1), https://arxiv.org/abs/2401.07862v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_07862.PassiveTransport

import Papers.arxiv_2401_07862.LyapunovTargetSystem
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Stability of Passive-Identifier Adaptive Backstepping Control (Theorem 6)

Formalizes Section 6 Theorem 6 (`passive_identifier_stability`) of Lamarque–Bhan–Shi–Krstic
(`arXiv:2401.07862v1`) under standard Lean axioms, building on `PassiveTransport` (exact-kernel
transport, integrating-factor error ISS bound, sliding-window $L^1$ lemma), `PassiveObserver`
(Krstic Lemma B.6 and observer Lyapunov bound), and `PassiveIdentifier` (Lemma 4):

- Integrability $\|u\|, \|\hat{u}\|, \|u\|_\infty, \|\hat{u}\|_\infty \in L^2([0, \infty)) \cap
  L^\infty([0, \infty))$ (`passive_partA_lyapunov`, `passive_partB_sup_and_convergence`).
- Asymptotic uniform convergence $\|u(\cdot, t)\|_\infty, \|\hat{u}(\cdot, t)\|_\infty \to 0$.
- Global stability $S(t) \le R(B, \gamma)\,S(0)\,\exp(\rho(B, \gamma, \gamma_0)\,S(0))$
  (`passive_partC_global_bound`, `passive_identifier_stability`).

## Main declarations

- `Papers.arxiv_2401_07862.passive_identifier_stability`

## Source correspondence

- Section 6 Theorem 6 (`\label{eq:s_gs_ppty}`–`\label{eq:theorem_identifier_convergence}`,
  lines 934–1184, `arXiv:2401.07862v1`): `passive_identifier_stability`.

## Formalization notes

- Line 943 writes $\hat{k}(x - y, t)$ instead of $\hat{k}(1 - y, t)$.
- `\label{eq-Rbound}` (line 1180), `\label{eq-l1bar}` (lines 1129, 1135), `\label{eq:l_2_bound}`
  (line 1130), and `\label{eq:e_infty_bound}` (line 1088) are repaired in `PassiveTransport`.
-/

public section

namespace Papers.arxiv_2401_07862

open MeasureTheory Set Filter Topology intervalIntegral

/-! ### 4. Section 6 Theorem 6: Global Stability of Passive-Identifier Adaptive Control -/

section Theorem6PassiveStability

private lemma uIcc_subset_Ici_of_le {t₀ a b : ℝ} (ha : t₀ ≤ a) (hb : t₀ ≤ b) :
    uIcc a b ⊆ Ici t₀ := fun _ hx ↦ (le_min ha hb).trans hx.1

private lemma integrableOn_Ici_one_comp_sub_one {q : ℝ → ℝ}
    (hq_cont : ContinuousOn q (Ici (0 : ℝ))) (hq_nn : ∀ t ≥ 0, 0 ≤ q t)
    (hq_int : IntegrableOn q (Ici (0 : ℝ)) volume) :
    IntegrableOn (fun t ↦ q (t - 1)) (Ici (1 : ℝ)) volume := by
  refine (integrableOn_Ici_and_integral_le_of_intervalIntegral_le (q := fun t ↦ q (t - 1))
    (hq_cont.comp (continuousOn_id.sub continuousOn_const)
      (show MapsTo (fun t : ℝ ↦ t - 1) (Ici (1 : ℝ)) (Ici (0 : ℝ)) from
        fun t ht ↦ show 0 ≤ t - 1 by linarith [mem_Ici.mp ht]))
    (fun t ht ↦ hq_nn (t - 1) (by linarith)) (C := ∫ s in Ici (0 : ℝ), q s) fun T hT ↦ ?_).1
  rw [intervalIntegral.integral_comp_sub_right q 1, sub_self,
    intervalIntegral.integral_of_le (by linarith)]
  exact setIntegral_mono_set hq_int (ae_restrict_of_forall_mem measurableSet_Ici hq_nn)
    (Eventually.of_forall fun _ (h : _ ∈ Ioc (0 : ℝ) (T - 1)) ↦ (h.1.le : _ ∈ Ici (0 : ℝ)))

private lemma integrableOn_Ici_of_Icc_union_Ici {q : ℝ → ℝ}
    (h1 : IntegrableOn q (Icc (0 : ℝ) 1) volume) (h2 : IntegrableOn q (Ici (1 : ℝ)) volume) :
    IntegrableOn q (Ici (0 : ℝ)) volume :=
  (h1.union h2).mono_set fun x hx ↦
    (le_or_gt x 1).elim (fun h ↦ Or.inl ⟨hx, h⟩) (fun h ↦ Or.inr h.le)

private lemma continuousOn_slice_pt {f : ℝ → ℝ → ℝ} {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hf : ContinuousOn (Function.uncurry f) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ))) :
    ContinuousOn (fun t ↦ f x t) (Ici (0 : ℝ)) :=
  hf.comp (continuousOn_const.prodMk continuousOn_id) fun _ ht ↦ ⟨hx, ht⟩

private lemma abs_integral_mul_le_const_mul_l2Norm01 {k f : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hk_c : ContinuousOn k (Icc (0 : ℝ) 1)) (hf_c : ContinuousOn f (Icc (0 : ℝ) 1))
    (hk_bdd : ∀ x ∈ Icc (0 : ℝ) 1, |k x| ≤ M) :
    |∫ x in (0 : ℝ)..1, k x * f x| ≤ M * l2Norm01 f :=
  (abs_integral_mul_le_l2Norm01 ((hk_c.pow 2).intervalIntegrable_of_Icc zero_le_one)
    ((hf_c.pow 2).intervalIntegrable_of_Icc zero_le_one)
    ((hk_c.mul hf_c).intervalIntegrable_of_Icc zero_le_one)).trans
    (mul_le_mul_of_nonneg_right (l2Norm01_le_of_bdd hM
      (hk_c.aestronglyMeasurable measurableSet_Icc) hk_bdd) (l2Norm01_nonneg _))

private lemma sq_le_two_mul_sq_add {a b c : ℝ} (h0 : 0 ≤ a) (h : a ≤ b + c) :
    a ^ 2 ≤ 2 * (b ^ 2 + c ^ 2) := by nlinarith [pow_le_pow_left₀ h0 h 2, sq_nonneg (b - c)]

private lemma l2Sq01_le_two_mul_add {h f g : ℝ → ℝ} (hle : l2Norm01 h ≤ l2Norm01 f + l2Norm01 g) :
    l2Sq01 h ≤ 2 * (l2Sq01 f + l2Sq01 g) := by
  rw [← l2Norm01_sq h, ← l2Norm01_sq f, ← l2Norm01_sq g]
  exact sq_le_two_mul_sq_add (l2Norm01_nonneg _) hle

private lemma integrableOn_Ici_of_nonneg_le {f g : ℝ → ℝ} {C : ℝ}
    (hf_c : ContinuousOn f (Ici (0 : ℝ))) (hf_nn : ∀ t ≥ 0, 0 ≤ f t)
    (hg : IntegrableOn g (Ici (0 : ℝ)) volume) (hle : ∀ t ≥ 0, f t ≤ C * g t) :
    IntegrableOn f (Ici (0 : ℝ)) volume := by
  refine Integrable.mono' (hg.const_mul C) (hf_c.aestronglyMeasurable measurableSet_Ici) ?_
  rw [ae_restrict_iff' measurableSet_Ici]; filter_upwards with t ht
  rw [Real.norm_of_nonneg (hf_nn t ht)]; exact hle t ht

private lemma tendsto_l2Norm01_zero_of_sq {f : ℝ → ℝ → ℝ}
    (h : Tendsto (fun t ↦ l2Sq01 (fun x ↦ f x t)) atTop (𝓝 0)) :
    Tendsto (fun t ↦ l2Norm01 (fun x ↦ f x t)) atTop (𝓝 0) := by
  rw [show (fun t ↦ l2Norm01 (fun x ↦ f x t)) =
    (fun x ↦ Real.sqrt x) ∘ (fun t ↦ l2Sq01 (fun x ↦ f x t)) from
      funext fun t ↦ l2Norm01_def _]
  simpa only [Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp h

private lemma passive_projOp_meas_and_bdd {B γ : ℝ} (hγ : 0 < γ) {u uhat βhat : ℝ → ℝ → ℝ}
    (hu_cont : ContinuousOn (Function.uncurry u) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    (huhat_cont : ContinuousOn (Function.uncurry uhat) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    (hβhat_cont : ContinuousOn (Function.uncurry βhat) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ))) :
    (∀ t ≥ 0, AEStronglyMeasurable (fun x ↦
      projOp B (passiveTau γ (fun y ↦ u y t) (fun y ↦ uhat y t) x) (βhat x t))
      (volume.restrict (Icc (0 : ℝ) 1))) ∧
    (∀ T > 0, ∃ Bt : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) T,
      |projOp B (passiveTau γ (fun y ↦ u y t) (fun y ↦ uhat y t) x) (βhat x t)| ≤ Bt) := by
  refine ⟨fun t ht ↦ ?_, fun T _ ↦ ?_⟩
  · have he_sl := (intervalIntegral.continuousOn_slice_left hu_cont ht).sub
      (intervalIntegral.continuousOn_slice_left huhat_cont ht)
    rw [show (fun x ↦ projOp B (passiveTau γ (fun y ↦ u y t) (fun y ↦ uhat y t) x) (βhat x t)) =
        fun x ↦ projOp B (γ * (u x t - uhat x t) * u 0 t) (βhat x t) from
      funext fun x ↦ by rw [passiveTau_apply]]
    exact aestronglyMeasurable_projOp B
      (((continuousOn_const.mul he_sl).mul continuousOn_const).aestronglyMeasurable
        measurableSet_Icc)
      ((intervalIntegral.continuousOn_slice_left hβhat_cont ht).aestronglyMeasurable
        measurableSet_Icc)
  · obtain ⟨Ce, hCe⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      ((hu_cont.sub huhat_cont).mono (Set.prod_mono Subset.rfl Icc_subset_Ici_self))
    obtain ⟨Cu0, hCu0⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (hu_cont.comp (continuousOn_const.prodMk continuousOn_snd) fun _
        (hp : _ ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) T) ↦
          ⟨⟨le_rfl, zero_le_one⟩, Icc_subset_Ici_self hp.2⟩)
    refine ⟨γ * max Ce 0 * max Cu0 0, fun x hx t ht ↦ (abs_projOp_le B _ _).trans ?_⟩
    rw [passiveTau_apply, abs_mul, abs_mul, abs_of_pos hγ]
    exact mul_le_mul (mul_le_mul_of_nonneg_left
      (((Real.norm_eq_abs _).symm.trans_le (hCe (x, t) ⟨hx, ht⟩)).trans (le_max_left _ _)) hγ.le)
      (((Real.norm_eq_abs _).symm.trans_le (hCu0 (x, t) ⟨hx, ht⟩)).trans (le_max_left _ _))
      (abs_nonneg _) (mul_nonneg hγ.le (le_max_right _ _))

private lemma passive_partA_lyapunov {B γ γ₀ ε : ℝ} {β : ℝ → ℝ}
    {u uhat uhatt uhatx βhat khat : ℝ → ℝ → ℝ}
    (hB : 0 < B) (hγ : 0 < γ) (hγ₀ : 0 < γ₀) (hε0 : 0 ≤ ε) (hε : ε < passiveEps0 B)
    (hu_cont : ContinuousOn (Function.uncurry u) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    (huhat_cont : ContinuousOn (Function.uncurry uhat) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    (huhatx_cont : ContinuousOn (Function.uncurry uhatx) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    (hβhat_cont : ContinuousOn (Function.uncurry βhat) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    (hβhat_bdd : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0, |βhat x t| ≤ B)
    (hkhat_cont : ∀ t ≥ 0, ContinuousOn (fun x ↦ khat x t) (Icc (0 : ℝ) 1))
    (hkhat_approx : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0,
      |exactKernelOp (fun y ↦ βhat y t) x - khat x t| ≤ ε)
    (huhat_t : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0,
      HasDerivWithinAt (fun s ↦ uhat x s) (uhatt x t) (Ici (0 : ℝ)) t)
    (huhat_x : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0,
      HasDerivWithinAt (fun y ↦ uhat y t) (uhatx x t) (Icc (0 : ℝ) 1) x)
    (huhat_pde : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0,
      uhatt x t = uhatx x t + βhat x t * u 0 t + γ₀ * (u x t - uhat x t) * (u 0 t) ^ 2)
    (huhat_bc : ∀ t ≥ 0, uhat 1 t = ∫ y in (0 : ℝ)..1, khat (1 - y) t * uhat y t)
    (hβhat_t : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0, HasDerivWithinAt (fun s ↦ βhat x s)
      (projOp B (passiveTau γ (fun y ↦ u y t) (fun y ↦ uhat y t) x) (βhat x t)) (Ici (0 : ℝ)) t)
    (hβhatt_meas : ∀ t ≥ 0, AEStronglyMeasurable (fun x ↦
      projOp B (passiveTau γ (fun y ↦ u y t) (fun y ↦ uhat y t) x) (βhat x t))
      (volume.restrict (Icc (0 : ℝ) 1)))
    (hβhatt_bdd : ∀ T > 0, ∃ Bt : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) T,
      |projOp B (passiveTau γ (fun y ↦ u y t) (fun y ↦ uhat y t) x) (βhat x t)| ≤ Bt)
    (hβhatt_l2_le : ∀ t ≥ 0,
      l2Sq01 (fun x ↦ projOp B (passiveTau γ (fun y ↦ u y t) (fun y ↦ uhat y t) x) (βhat x t)) ≤
        γ ^ 2 * l2Sq01 (fun x ↦ u x t - uhat x t) * (u 0 t) ^ 2)
    (he0_int : IntegrableOn (fun t ↦ (u 0 t - uhat 0 t) ^ 2) (Ici (0 : ℝ)) volume)
    (he0_int_le : (∫ t in Ici (0 : ℝ), (u 0 t - uhat 0 t) ^ 2) ≤
      passiveIdentifierLyapunov γ (fun x ↦ u x 0 - uhat x 0) β (fun x ↦ βhat x 0))
    (heu0_int : IntegrableOn
      (fun t ↦ l2Sq01 (fun x ↦ u x t - uhat x t) * (u 0 t) ^ 2) (Ici (0 : ℝ)) volume)
    (heu0_int_le : (∫ t in Ici (0 : ℝ), l2Sq01 (fun x ↦ u x t - uhat x t) * (u 0 t) ^ 2) ≤
      passiveIdentifierLyapunov γ (fun x ↦ u x 0 - uhat x 0) β (fun x ↦ βhat x 0) / (2 * γ₀)) :
    let e : ℝ → ℝ → ℝ := fun x t ↦ u x t - uhat x t
    let V : ℝ → ℝ := fun t ↦ weightedL2Sq01 3
      (fun x ↦ backsteppingOp (fun y ↦ uhat y t) (exactKernelOp (fun y ↦ βhat y t)) x)
    let V₁ : ℝ → ℝ := fun t ↦ passiveIdentifierLyapunov γ (fun x ↦ e x t) β (fun x ↦ βhat x t)
    let l₂ : ℝ → ℝ := fun t ↦ (Real.exp 3 * (B * Real.exp B) ^ 2 + 1) * (e 0 t) ^ 2
    let a : ℝ := 1 - Real.exp 3 * ε ^ 2 * (1 + B) ^ 2
    ContinuousOn V (Ici (0 : ℝ)) ∧ ContinuousOn l₂ (Ici (0 : ℝ)) ∧ (∀ t ≥ 0, 0 ≤ l₂ t) ∧
    IntegrableOn l₂ (Ici (0 : ℝ)) volume ∧
    (∀ ⦃t₀ t : ℝ⦄, 0 ≤ t₀ → t₀ ≤ t →
      V t ≤ (Real.exp (-a * (t - t₀)) * V t₀ + ∫ s in t₀..t, l₂ s) *
        Real.exp (passiveL1Bar B γ γ₀ * V₁ 0)) ∧
    (∀ t ≥ 0, V t ≤ (Real.exp (-a * t) * V 0 + passiveL2Bar B * V₁ 0) *
      Real.exp (passiveL1Bar B γ γ₀ * V₁ 0)) ∧
    IntegrableOn V (Ici (0 : ℝ)) volume ∧ Tendsto V atTop (𝓝 0) := by
  intro e V V₁ l₂ a
  obtain ⟨_, V', hV_deriv_le⟩ := passive_lyapunov_vdot_bound hB.le hγ₀.le hε0 hu_cont huhat_cont
    huhatx_cont hβhat_cont hβhat_bdd hkhat_cont hkhat_approx huhat_t huhat_x huhat_pde huhat_bc
    hβhat_t hβhatt_meas hβhatt_bdd
  let M : ℝ := 1 + B * Real.exp B * (2 + B * Real.exp B)
  let C₁ : ℝ := 2 * (1 + B * Real.exp B) ^ 2 * γ₀ ^ 2 * Real.exp 6 +
    Real.exp 3 * (1 + B) ^ 2 * M ^ 2 * γ ^ 2
  let l₁_tilde : ℝ → ℝ := fun t ↦ C₁ * (l2Sq01 (fun x ↦ e x t) * (u 0 t) ^ 2)
  have he_cont : ContinuousOn (Function.uncurry e) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) :=
    hu_cont.sub huhat_cont
  have hl₁_cont : ContinuousOn l₁_tilde (Ici (0 : ℝ)) := continuousOn_const.mul
    ((continuousOn_l2Sq01_Ici he_cont).mul
      ((continuousOn_slice_pt (x := 0) ⟨le_rfl, zero_le_one⟩ hu_cont).pow 2))
  have hl₂_cont : ContinuousOn l₂ (Ici (0 : ℝ)) :=
    continuousOn_const.mul ((continuousOn_slice_pt (x := 0) ⟨le_rfl, zero_le_one⟩ he_cont).pow 2)
  have hl₁_nn : ∀ t ≥ 0, 0 ≤ l₁_tilde t :=
    fun t _ ↦ mul_nonneg (by positivity) (mul_nonneg (l2Sq01_nonneg _) (sq_nonneg _))
  have hl₂_nn : ∀ t ≥ 0, 0 ≤ l₂ t := fun t _ ↦ mul_nonneg (by positivity) (sq_nonneg _)
  have hl₁_int_le : ∫ t in Ici (0 : ℝ), l₁_tilde t ≤ passiveL1Bar B γ γ₀ * V₁ 0 := by
    rw [show (∫ t in Ici (0 : ℝ), l₁_tilde t) =
        C₁ * ∫ t in Ici (0 : ℝ), l2Sq01 (fun x ↦ e x t) * (u 0 t) ^ 2 from
      MeasureTheory.integral_const_mul C₁ _]
    refine (mul_le_mul_of_nonneg_left heu0_int_le (by positivity)).trans_eq ?_
    dsimp [C₁, M]; rw [passiveL1Bar_apply]; field_simp [hγ₀.ne']; ring
  have hl₂_int_le : ∫ t in Ici (0 : ℝ), l₂ t ≤ passiveL2Bar B * V₁ 0 := by
    rw [show (∫ t in Ici (0 : ℝ), l₂ t) =
        (Real.exp 3 * (B * Real.exp B) ^ 2 + 1) * ∫ t in Ici (0 : ℝ), (e 0 t) ^ 2 from
      MeasureTheory.integral_const_mul _ _]
    have hcoeff : Real.exp 3 * (B * Real.exp B) ^ 2 + 1 ≤ passiveL2Bar B := by
      rw [passiveL2Bar_apply]
      nlinarith [show (B * Real.exp B) ^ 2 ≤ (1 + B * Real.exp B) ^ 2 by
        nlinarith [show (0 : ℝ) ≤ B * Real.exp B by positivity], Real.exp_pos 3]
    exact (mul_le_mul_of_nonneg_left he0_int_le (by positivity)).trans
      (mul_le_mul_of_nonneg_right hcoeff (passiveIdentifierLyapunov_nonneg hγ.le _ _ _))
  have hV_le : ∀ t ≥ 0, V' t ≤ -a * V t + l₁_tilde t * V t + l₂ t := fun t ht ↦ by
    obtain ⟨_, h1, _⟩ := hV_deriv_le t ht; obtain ⟨Bt, hBt⟩ := hβhatt_bdd (t + 1) (by linarith)
    have hkdt_l2 := l2Norm01_kernelDerivOp_le_of_sq hB.le
      (intervalIntegral.continuousOn_slice_left hβhat_cont (mem_Ici.mpr ht))
      (fun z hz ↦ hβhat_bdd z hz t ht) (hβhatt_meas t ht)
      (intervalIntegrable_sq_of_aestronglyMeasurable_bdd (hβhatt_meas t ht)
        fun z hz ↦ hBt z hz t ⟨ht, by linarith⟩)
    have hkdt_sq : l2Sq01 (fun x ↦ kernelDerivOp (fun y ↦ βhat y t)
        (fun y ↦ projOp B (passiveTau γ (fun z ↦ u z t) (fun z ↦ uhat z t) y) (βhat y t)) x) ≤
        M ^ 2 * γ ^ 2 * l2Sq01 (fun x ↦ e x t) * (u 0 t) ^ 2 := by
      rw [← l2Norm01_sq]
      calc (l2Norm01 _) ^ 2 ≤ (l2Norm01 (fun y ↦ projOp B (passiveTau γ (fun z ↦ u z t)
              (fun z ↦ uhat z t) y) (βhat y t)) * M) ^ 2 :=
            pow_le_pow_left₀ (l2Norm01_nonneg _) hkdt_l2 2
        _ = M ^ 2 * l2Sq01 (fun y ↦ projOp B (passiveTau γ (fun z ↦ u z t)
              (fun z ↦ uhat z t) y) (βhat y t)) := by rw [← l2Norm01_sq]; ring
        _ ≤ M ^ 2 * γ ^ 2 * l2Sq01 (fun x ↦ e x t) * (u 0 t) ^ 2 :=
            (mul_le_mul_of_nonneg_left (hβhatt_l2_le t ht) (sq_nonneg M)).trans_eq (by ring)
    have hVnn : 0 ≤ V t := weightedL2Sq01_nonneg 3 _
    have hmul_le := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hkdt_sq (by positivity : 0 ≤ Real.exp 3 * (1 + B) ^ 2)) hVnn
    dsimp [l₁_tilde, C₁, M]; linarith
  have hl₁_int : IntegrableOn l₁_tilde (Ici (0 : ℝ)) volume := heu0_int.const_mul C₁
  have hl₂_int : IntegrableOn l₂ (Ici (0 : ℝ)) volume :=
    he0_int.const_mul (Real.exp 3 * (B * Real.exp B) ^ 2 + 1)
  obtain ⟨hB2, hBg, hV_int, hV_tend⟩ := krstic_lemma_B6
    (lt_trans (by norm_num) (half_lt_one_sub_exp_three_mul_sq_of_lt_passiveEps0 hB hε0 hε))
    (fun _ _ ↦ weightedL2Sq01_nonneg 3 _) hl₁_nn hl₂_nn hl₁_cont hl₂_cont hl₁_int hl₂_int
    (fun t ht ↦ (hV_deriv_le t ht).1) hV_le
  refine ⟨fun t ht ↦ (hV_deriv_le t ht).1.continuousWithinAt, hl₂_cont, hl₂_nn, hl₂_int,
    fun t₀ t ht₀ ht₀t ↦ ?_, fun t ht ↦ ?_, hV_int, hV_tend⟩
  · have h_seg : ∫ s in t₀..t, l₁_tilde s ≤ ∫ s in Ici (0 : ℝ), l₁_tilde s := by
      rw [intervalIntegral.integral_of_le ht₀t]
      exact setIntegral_mono_set hl₁_int (ae_restrict_of_forall_mem measurableSet_Ici hl₁_nn)
        (Eventually.of_forall fun s (hs : s ∈ Ioc t₀ t) ↦ (ht₀.trans hs.1.le : s ∈ Ici 0))
    exact (hB2 ht₀ ht₀t).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (h_seg.trans hl₁_int_le))
      (add_nonneg (mul_nonneg (Real.exp_pos _).le (weightedL2Sq01_nonneg 3 _))
        (intervalIntegral.integral_nonneg (μ := volume) ht₀t
          fun s hs ↦ hl₂_nn s (ht₀.trans hs.1))))
  · exact (hBg t ht).trans (mul_le_mul (add_le_add le_rfl hl₂_int_le)
      (Real.exp_le_exp.mpr hl₁_int_le) (Real.exp_pos _).le
      (add_nonneg (mul_nonneg (Real.exp_pos _).le (weightedL2Sq01_nonneg 3 _))
        (mul_nonneg (passiveL2Bar_pos B).le (passiveIdentifierLyapunov_nonneg hγ.le _ _ _))))

private lemma passive_partB_sup_and_convergence {B ε : ℝ} {β : ℝ → ℝ}
    {u ut ux uhat βhat khat : ℝ → ℝ → ℝ} (hB : 0 < B) (hε0 : 0 ≤ ε)
    (hβ_cont : ContinuousOn β (Icc (0 : ℝ) 1)) (hβ_bdd : ∀ x ∈ Icc (0 : ℝ) 1, |β x| ≤ B)
    (hβhat_bdd : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0, |βhat x t| ≤ B)
    (hkhat_cont : ∀ t ≥ 0, ContinuousOn (fun x ↦ khat x t) (Icc (0 : ℝ) 1))
    (hkhat_approx : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0,
      |exactKernelOp (fun y ↦ βhat y t) x - khat x t| ≤ ε)
    (hu_cont : ContinuousOn (Function.uncurry u) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    (hux_cont : ContinuousOn (Function.uncurry ux) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    (huhat_cont : ContinuousOn (Function.uncurry uhat) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    (hu_t : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0, HasDerivWithinAt (fun s ↦ u x s) (ut x t) (Ici 0) t)
    (hu_x : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0, HasDerivWithinAt (fun y ↦ u y t) (ux x t) (Icc 0 1) x)
    (hu_pde : ∀ x ∈ Ico (0 : ℝ) 1, ∀ t ≥ 0, ut x t = ux x t + β x * u 0 t)
    (hu_bc : ∀ t ≥ 0, u 1 t = ∫ y in (0 : ℝ)..1, khat (1 - y) t * uhat y t)
    {V l₂ : ℝ → ℝ} {a I₁ Cu Cuh : ℝ} (ha_pos : 0 < a) (hV_cont : ContinuousOn V (Ici (0 : ℝ)))
    (hl₂_cont : ContinuousOn l₂ (Ici (0 : ℝ))) (hl₂_nn : ∀ t ≥ 0, 0 ≤ l₂ t)
    (hl₂_int : IntegrableOn l₂ (Ici (0 : ℝ)) volume) (hV_nn : ∀ t ≥ 0, 0 ≤ V t)
    (hV_int : IntegrableOn V (Ici (0 : ℝ)) volume)
    (hV_two : ∀ ⦃t₀ t : ℝ⦄, 0 ≤ t₀ → t₀ ≤ t →
      V t ≤ (Real.exp (-a * (t - t₀)) * V t₀ + ∫ s in t₀..t, l₂ s) * Real.exp I₁)
    (hu_l2_int : IntegrableOn (fun t ↦ l2Sq01 (fun x ↦ u x t)) (Ici (0 : ℝ)) volume)
    (huhat_l2_int : IntegrableOn (fun t ↦ l2Sq01 (fun x ↦ uhat x t)) (Ici (0 : ℝ)) volume)
    (hu_l2_bdd : ∀ t ≥ 0, l2Norm01 (fun x ↦ u x t) ≤ Cu)
    (huhat_l2_bdd : ∀ t ≥ 0, l2Norm01 (fun x ↦ uhat x t) ≤ Cuh)
    (huhat_l2_sq_le_V : ∀ t ≥ 0, l2Sq01 (fun x ↦ uhat x t) ≤ (1 + B) ^ 2 * V t)
    (huhat_l2_tend : Tendsto (fun t ↦ l2Norm01 (fun x ↦ uhat x t)) atTop (𝓝 0))
    (he_sup_le : ∀ t ≥ 1, sup01 (fun x ↦ u x t - uhat x t) ≤
      2 * B * sup01 (fun y ↦ backsteppingOp (fun z ↦ u z (t - 1)) (exactKernelOp β) y)) :
    IntegrableOn (fun t ↦ (sup01 (fun x ↦ u x t)) ^ 2) (Ici (0 : ℝ)) volume ∧
    IntegrableOn (fun t ↦ (sup01 (fun x ↦ uhat x t)) ^ 2) (Ici (0 : ℝ)) volume ∧
    (∃ C : ℝ, ∀ t ≥ 0, sup01 (fun x ↦ u x t) ≤ C) ∧
    (∃ C : ℝ, ∀ t ≥ 0, sup01 (fun x ↦ uhat x t) ≤ C) ∧
    Tendsto (fun t ↦ sup01 (fun x ↦ u x t)) atTop (𝓝 0) ∧
    Tendsto (fun t ↦ sup01 (fun x ↦ uhat x t)) atTop (𝓝 0) := by
  have hu_pde_all := ut_eq_ux_add_beta_mul_u0_on_Icc_of_Ico hβ_cont hu_cont hux_cont hu_t hu_pde
  have hut_cont := continuousOn_ut_of_pde hβ_cont hu_cont hux_cont hu_pde_all
  obtain ⟨hα_c, hαx_c, hα1, hα0, hα_dx, hα_dt⟩ := passive_exact_backstepping_transport
    hu_cont hux_cont hut_cont huhat_cont hkhat_cont hβ_cont hu_x hu_t hu_pde hu_bc
  obtain ⟨hchar1, hchar0⟩ := transport_characteristics_unit hα_c hαx_c hαx_c hα_dx hα_dt
    fun _ _ _ _ ↦ rfl
  let k0 : ℝ → ℝ := exactKernelOp β
  let α : ℝ → ℝ → ℝ := fun x t ↦ backsteppingOp (fun y ↦ u y t) k0 x
  let Cα : ℝ := B * Real.exp B + ε
  have hCα_nn : 0 ≤ Cα := by positivity
  have hk0_c : ContinuousOn k0 (Icc (0 : ℝ) 1) := continuousOn_exactKernelOp hβ_cont
  have hkhat_bdd : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0, |khat x t| ≤ Cα := fun x hx t ht ↦ by
    have h1 := abs_exactKernelOp_le_exp hB.le (fun y hy ↦ hβhat_bdd y hy t ht) hx
    have h2 := hkhat_approx x hx t ht; rw [abs_sub_comm] at h2
    have htr := abs_add_le (khat x t - exactKernelOp (fun y ↦ βhat y t) x)
      (exactKernelOp (fun y ↦ βhat y t) x)
    rw [sub_add_cancel] at htr; linarith
  have h1y_c : ContinuousOn (fun y : ℝ ↦ 1 - y) (Icc (0 : ℝ) 1) :=
    continuousOn_const.sub continuousOn_id
  have h1y_m : MapsTo (fun y : ℝ ↦ 1 - y) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) :=
    fun y hy ↦ ⟨sub_nonneg.mpr hy.2, sub_le_self 1 hy.1⟩
  have hu1_le : ∀ t ≥ 0, |u 1 t| ≤ Cα * l2Norm01 (fun y ↦ uhat y t) := fun t ht ↦ by
    rw [hu_bc t ht]
    exact abs_integral_mul_le_const_mul_l2Norm01 hCα_nn ((hkhat_cont t ht).comp h1y_c h1y_m)
      (intervalIntegral.continuousOn_slice_left huhat_cont (mem_Ici.mpr ht))
      fun y hy ↦ hkhat_bdd (1 - y) (h1y_m hy) t ht
  have hα1_le : ∀ t ≥ 0,
      |α 1 t| ≤ Cα * (l2Norm01 (fun y ↦ uhat y t) + l2Norm01 (fun y ↦ u y t)) := fun t ht ↦ by
    have hu_sl := intervalIntegral.continuousOn_slice_left hu_cont (mem_Ici.mpr ht)
    have huh_sl := intervalIntegral.continuousOn_slice_left huhat_cont (mem_Ici.mpr ht)
    have hi1 : IntervalIntegrable (fun y ↦ khat (1 - y) t * uhat y t) volume 0 1 :=
      (((hkhat_cont t ht).comp h1y_c h1y_m).mul huh_sl).intervalIntegrable_of_Icc zero_le_one
    have hi2 : IntervalIntegrable (fun y ↦ k0 (1 - y) * u y t) volume 0 1 :=
      ((hk0_c.comp h1y_c h1y_m).mul hu_sl).intervalIntegrable_of_Icc zero_le_one
    have hα1_t := hα1 t ht; dsimp only at hα1_t; dsimp only [α, k0]
    rw [hα1_t, intervalIntegral.integral_sub hi1 hi2]
    have h2a := abs_integral_mul_le_const_mul_l2Norm01 hCα_nn (hk0_c.comp h1y_c h1y_m) hu_sl
      fun y hy ↦ (abs_exactKernelOp_le_exp hB.le hβ_bdd (h1y_m hy)).trans
        (by dsimp [Cα]; linarith)
    have h1 := hu1_le t ht; rw [← hu_bc t ht]
    have htri := abs_sub (u 1 t) (∫ y in (0 : ℝ)..1, exactKernelOp β (1 - y) * u y t)
    dsimp only [k0] at h2a
    exact htri.trans ((add_le_add h1 h2a).trans_eq (by ring))
  obtain ⟨Mα0_raw, hMα0_raw⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (intervalIntegral.continuousOn_slice_left hα_c (mem_Ici.mpr le_rfl))
  let Mα : ℝ := max (Cα * (Cuh + Cu)) (max Mα0_raw 0)
  have hα_sup_bdd : ∀ t ≥ 0, sup01 (fun x ↦ α x t) ≤ Mα := fun t ht ↦
    sup01_le_of_bdd fun x hx ↦ by
      dsimp only [α]; rcases le_total 1 (x + t) with hxt | hxt
      · rw [hchar1 x hx t ht hxt]
        exact ((hα1_le (t + x - 1) (by linarith)).trans (mul_le_mul_of_nonneg_left
          (add_le_add (huhat_l2_bdd _ (by linarith)) (hu_l2_bdd _ (by linarith))) hCα_nn)).trans
          (le_max_left _ _)
      · rw [hchar0 x hx t ht hxt]
        exact ((Real.norm_eq_abs _).symm.trans_le
          (hMα0_raw (x + t) ⟨add_nonneg hx.1 ht, hxt⟩)).trans
          ((le_max_left _ _).trans (le_max_right _ _))
  have hsup_u_le : ∀ t ≥ 0, sup01 (fun x ↦ u x t) ≤ (1 + B) * sup01 (fun x ↦ α x t) :=
    fun t ht ↦ sup01_le_of_bdd fun x hx ↦ by
      have hu_sl := intervalIntegral.continuousOn_slice_left hu_cont (mem_Ici.mpr ht)
      have hα_sl := intervalIntegral.continuousOn_slice_left hα_c (mem_Ici.mpr ht)
      have hback : u x t = backsteppingOp (fun y ↦ α y t) β x :=
        (((backsteppingOp_eq_iff hu_sl hα_sl hk0_c).mp fun _ _ ↦ rfl) hx).trans
          (backsteppingOp_congr_Icc (fun _ _ ↦ rfl) (exactKernelOp_involution_eqOn hβ_cont) hx)
      rw [hback, backsteppingOp_apply]
      have hconv := abs_halfLineConv_le_mul hB.le (sup01_nonneg _) hβ_bdd
        (fun y hy ↦ abs_le_sup01 hα_sl hy) hx
      linarith [abs_sub (α x t) (halfLineConv β (fun y ↦ α y t) x), abs_le_sup01 hα_sl hx]
  let Cu_inf : ℝ := (1 + B) * Mα
  have hsup_u_bdd : ∀ t ≥ 0, sup01 (fun x ↦ u x t) ≤ Cu_inf := fun t ht ↦
    (hsup_u_le t ht).trans (mul_le_mul_of_nonneg_left (hα_sup_bdd t ht) (by positivity))
  let g : ℝ → ℝ := fun t ↦ l2Sq01 (fun x ↦ u x t)
  let g' : ℝ → ℝ := fun t ↦ (u 1 t) ^ 2 - (u 0 t) ^ 2 + 2 * u 0 t * ∫ x in (0 : ℝ)..1, β x * u x t
  have hg_cont : ContinuousOn g (Ici (0 : ℝ)) := continuousOn_l2Sq01_Ici hu_cont
  have hg_deriv : ∀ t ≥ 0, HasDerivWithinAt g (g' t) (Ici (0 : ℝ)) t := fun t₀ ht₀ ↦ by
    have hFt_c : ContinuousOn (Function.uncurry fun x s ↦ 2 * u x s * ut x s)
        (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) :=
      ((continuousOn_const (c := (2 : ℝ))).mul hu_cont).mul hut_cont
    have hd := hasDerivWithinAt_integral01_Ici_of_dominated (F := fun s x ↦ (u x s) ^ 2)
      (Ft := fun s x ↦ 2 * u x s * ut x s)
      (fun s hs ↦ ((intervalIntegral.continuousOn_slice_left hu_cont
        (mem_Ici.mpr hs)).pow 2).intervalIntegrable_of_Icc zero_le_one)
      (fun x hx s hs ↦ (((hu_t x hx s hs).pow 2).congr (fun _ _ ↦ rfl) rfl).congr_deriv (by ring))
      (fun T _ ↦ by obtain ⟨M, _, hM⟩ := exists_nonneg_bound_on_rect hFt_c T; exact ⟨M, hM⟩) ht₀
    have hu_sl := intervalIntegral.continuousOn_slice_left hu_cont (mem_Ici.mpr ht₀)
    have hux_sl := intervalIntegral.continuousOn_slice_left hux_cont (mem_Ici.mpr ht₀)
    have hibp : ∫ x in (0 : ℝ)..1, 2 * u x t₀ * ux x t₀ = (u 1 t₀) ^ 2 - (u 0 t₀) ^ 2 :=
      integral_eq_sub_of_hasDerivWithinAt_Icc01
        (fun x hx ↦ (((hu_x x hx t₀ ht₀).pow 2).congr (fun _ _ ↦ rfl) rfl).congr_deriv (by ring))
        (((continuousOn_const (c := (2 : ℝ))).mul hu_sl).mul hux_sl)
    have hi1 : IntervalIntegrable (fun x ↦ 2 * u x t₀ * ux x t₀) volume 0 1 :=
      (((continuousOn_const (c := (2 : ℝ))).mul hu_sl).mul hux_sl).intervalIntegrable_of_Icc
        zero_le_one
    have hi2 : IntervalIntegrable (fun x ↦ β x * u x t₀) volume 0 1 :=
      (hβ_cont.mul hu_sl).intervalIntegrable_of_Icc zero_le_one
    have hsplit : ∫ x in (0 : ℝ)..1, 2 * u x t₀ * ut x t₀ = g' t₀ := by
      rw [intervalIntegral.integral_congr (fun x hx ↦ show 2 * u x t₀ * ut x t₀ =
          2 * u x t₀ * ux x t₀ + (2 * u 0 t₀) * (β x * u x t₀) by
        rw [hu_pde_all x ((uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)) ▸ hx) t₀ ht₀]; ring),
        intervalIntegral.integral_add hi1 (hi2.const_mul (2 * u 0 t₀)),
        intervalIntegral.integral_const_mul, hibp]
    rw [hsplit] at hd; simpa [g, l2Sq01_apply] using hd
  have hu0_cont := continuousOn_slice_pt (x := 0) ⟨le_rfl, zero_le_one⟩ hu_cont
  have hu1_cont := continuousOn_slice_pt (x := 1) ⟨zero_le_one, le_rfl⟩ hu_cont
  have hβu_cont : ContinuousOn (fun t ↦ ∫ x in (0 : ℝ)..1, β x * u x t) (Ici (0 : ℝ)) :=
    fun t₀ ht₀ ↦ by
      set T : ℝ := t₀ + 1
      have hF : ContinuousOn (Function.uncurry fun x t ↦ β x * u x t)
          (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) T) :=
        (hβ_cont.comp continuousOn_fst fun _ (hp : _ ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) T) ↦ hp.1).mul
          (hu_cont.mono (Set.prod_mono Subset.rfl Icc_subset_Ici_self))
      exact (intervalIntegral.continuousOn_integral_upper_of_continuousOn hF ⟨le_rfl, zero_le_one⟩
        continuousOn_const (fun _ _ ↦ ⟨zero_le_one, le_rfl⟩) t₀
        ⟨ht₀, by dsimp [T]; linarith⟩).mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr
          ⟨Iio T, isOpen_Iio, by change t₀ < T; dsimp [T]; linarith, fun s hs ↦ ⟨hs.2, hs.1.le⟩⟩)
  have hg'_cont : ContinuousOn g' (Ici (0 : ℝ)) :=
    ((hu1_cont.pow 2).sub (hu0_cont.pow 2)).add
      (((continuousOn_const (c := (2 : ℝ))).mul hu0_cont).mul hβu_cont)
  have hβu_le : ∀ t ≥ 0, |∫ x in (0 : ℝ)..1, β x * u x t| ≤ B * l2Norm01 (fun x ↦ u x t) :=
    fun t ht ↦ abs_integral_mul_le_const_mul_l2Norm01 hB.le hβ_cont
      (intervalIntegral.continuousOn_slice_left hu_cont ht) hβ_bdd
  have hg'_bdd : ∀ t ≥ 0, |g' t| ≤ Cu_inf ^ 2 + Cu_inf ^ 2 + 2 * B * Cu_inf * Cu := fun t ht ↦ by
    have hb1 := (abs_le_sup01 (intervalIntegral.continuousOn_slice_left hu_cont ht)
      ⟨zero_le_one, le_rfl⟩).trans (hsup_u_bdd t ht)
    have hb0 := (abs_le_sup01 (intervalIntegral.continuousOn_slice_left hu_cont ht)
      ⟨le_rfl, zero_le_one⟩).trans (hsup_u_bdd t ht)
    have hC_nn : 0 ≤ Cu_inf := by
      have := (sup01_nonneg (fun x ↦ α x 0)).trans (hα_sup_bdd 0 le_rfl)
      dsimp [Cu_inf]; positivity
    have h_cross : |2 * u 0 t * ∫ x in (0 : ℝ)..1, β x * u x t| ≤ 2 * B * Cu_inf * Cu := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      linarith [mul_le_mul hb0 ((hβu_le t ht).trans
        (mul_le_mul_of_nonneg_left (hu_l2_bdd t ht) hB.le)) (abs_nonneg _) hC_nn]
    have h2 := abs_sub ((u 1 t) ^ 2) ((u 0 t) ^ 2)
    rw [abs_of_nonneg (sq_nonneg (u 1 t)), abs_of_nonneg (sq_nonneg (u 0 t))] at h2
    nlinarith [abs_add_le ((u 1 t) ^ 2 - (u 0 t) ^ 2) (2 * u 0 t * ∫ x in (0 : ℝ)..1, β x * u x t),
      sq_abs (u 1 t), sq_abs (u 0 t), pow_le_pow_left₀ (abs_nonneg _) hb1 2,
      pow_le_pow_left₀ (abs_nonneg _) hb0 2]
  have hu_l2_tend : Tendsto (fun t ↦ l2Norm01 (fun x ↦ u x t)) atTop (𝓝 0) :=
    tendsto_l2Norm01_zero_of_sq
      (ODE.tendsto_zero_of_integrableOn_of_hasDerivWithinAt_add (ξ := fun _ ↦ (0 : ℝ)) (ν := g')
        (a := 0) hu_l2_int hg_cont
        (fun t ht ↦ ((hg_deriv t ht.le).mono fun _ hs ↦ ht.le.trans (le_of_lt hs)).congr_deriv
          (zero_add _).symm)
        integrableOn_zero (memLp_top_of_bound (hg'_cont.aestronglyMeasurable measurableSet_Ici)
          (Cu_inf ^ 2 + Cu_inf ^ 2 + 2 * B * Cu_inf * Cu)
          ((ae_restrict_iff' measurableSet_Ici).mpr (Eventually.of_forall fun t ht ↦ by
            rw [Real.norm_eq_abs]; exact hg'_bdd t ht)))).2
  have hα1_tend : Tendsto (fun t ↦ α 1 t) atTop (𝓝 0) :=
    squeeze_zero_norm' (a := fun t ↦ Cα * (l2Norm01 (fun y ↦ uhat y t) +
        l2Norm01 (fun y ↦ u y t))) (Eventually.mono (eventually_ge_atTop (0 : ℝ)) fun t ht ↦ by
      rw [Real.norm_eq_abs]; exact hα1_le t ht)
      (by simpa using (huhat_l2_tend.add hu_l2_tend).const_mul Cα)
  have hα_sup_tend : Tendsto (fun t ↦ sup01 (fun x ↦ α x t)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro δ hδ
    obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hα1_tend (δ / 2) (half_pos hδ)
    refine ⟨max T 0 + 1, fun t ht ↦ ?_⟩
    have hsup_le : sup01 (fun x ↦ α x t) ≤ δ / 2 := sup01_le_of_bdd fun x hx ↦ by
      have hdist := hT (t + x - 1) (by linarith [le_max_left T 0, hx.1])
      dsimp only [α] at hdist ⊢
      rw [hchar1 x hx t (by linarith [le_max_right T 0]) (by linarith [le_max_right T 0, hx.1])]
      simpa [Real.dist_eq] using hdist.le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sup01_nonneg _)]; linarith
  have hα1_c := (continuousOn_slice_pt (x := 1) ⟨zero_le_one, le_rfl⟩ hα_c).pow 2
  have hα1_sq_int : IntegrableOn (fun s ↦ (α 1 s) ^ 2) (Ici (0 : ℝ)) volume :=
    integrableOn_Ici_of_nonneg_le (C := 2 * Cα ^ 2) hα1_c (fun _ _ ↦ sq_nonneg _)
      (huhat_l2_int.add hu_l2_int) fun s hs ↦ by
        have hsq := sq_le_two_mul_sq_add (abs_nonneg (α 1 s))
          ((hα1_le s hs).trans_eq (mul_add Cα _ _))
        rw [sq_abs, mul_pow, mul_pow, l2Norm01_sq, l2Norm01_sq] at hsq
        exact hsq.trans_eq (by simp only [Pi.add_apply]; ring)
  have hu0_sq_int : IntegrableOn (fun τ ↦ (u 0 τ) ^ 2) (Ici (0 : ℝ)) volume :=
    integrableOn_Ici_of_Icc_union_Ici ((hu0_cont.mono Icc_subset_Ici_self).pow 2).integrableOn_Icc
      ((integrableOn_Ici_one_comp_sub_one hα1_c (fun _ _ ↦ sq_nonneg _) hα1_sq_int).congr_fun
        (fun τ (hτ : 1 ≤ τ) ↦ by
          dsimp only [α, k0]
          simp only [Pi.pow_apply]
          rw [show u 0 τ = backsteppingOp (fun y ↦ u y τ) (exactKernelOp β) 0 from (hα0 τ).symm,
            hchar1 0 ⟨le_rfl, zero_le_one⟩ τ (zero_le_one.trans hτ) (by linarith),
            show τ + 0 - 1 = τ - 1 by ring])
        measurableSet_Ici)
  have hu1_sq_int : IntegrableOn (fun τ ↦ (u 1 τ) ^ 2) (Ici (0 : ℝ)) volume :=
    integrableOn_Ici_of_nonneg_le (C := Cα ^ 2) (hu1_cont.pow 2) (fun _ _ ↦ sq_nonneg _)
      huhat_l2_int fun τ hτ ↦ by
        rw [← sq_abs (u 1 τ)]
        exact (pow_le_pow_left₀ (abs_nonneg _) (hu1_le τ hτ) 2).trans_eq
          (by rw [mul_pow, l2Norm01_sq])
  let h_u : ℝ → ℝ := fun τ ↦ (u 1 τ) ^ 2 + (1 + B) * (u 0 τ) ^ 2 + B * l2Sq01 (fun x ↦ u x τ)
  have h_u_cont : ContinuousOn h_u (Ici (0 : ℝ)) :=
    ((hu1_cont.pow 2).add (continuousOn_const.mul (hu0_cont.pow 2))).add
      (continuousOn_const.mul hg_cont)
  have h_u_nn : ∀ τ ≥ 0, 0 ≤ h_u τ := fun τ _ ↦
    add_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg (by positivity) (sq_nonneg _)))
      (mul_nonneg hB.le (l2Sq01_nonneg _))
  have h_u_int : IntegrableOn h_u (Ici (0 : ℝ)) volume :=
    (hu1_sq_int.add (hu0_sq_int.const_mul (1 + B))).add (hu_l2_int.const_mul B)
  have hanti_u := antitoneOn_add_integral_of_hasDerivWithinAt_le
    (V := fun τ ↦ -g τ) (V' := fun τ ↦ -g' τ) (q := fun τ ↦ -h_u τ) (t₀ := 0)
    (fun τ hτ ↦ (hg_deriv τ hτ).neg) h_u_cont.neg fun τ hτ ↦ by
      have hcross : |2 * u 0 τ * ∫ x in (0 : ℝ)..1, β x * u x τ| ≤
          B * ((u 0 τ) ^ 2 + l2Sq01 (fun x ↦ u x τ)) := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        have h1 : 2 * |u 0 τ| * |∫ x in (0 : ℝ)..1, β x * u x τ| ≤
            2 * B * (|u 0 τ| * l2Norm01 (fun x ↦ u x τ)) := by
          nlinarith [abs_nonneg (u 0 τ), hβu_le τ hτ]
        nlinarith [sq_nonneg (|u 0 τ| - l2Norm01 (fun x ↦ u x τ)), sq_abs (u 0 τ),
          l2Norm01_sq (fun x ↦ u x τ)]
      have h1 := abs_add_le ((u 1 τ) ^ 2 - (u 0 τ) ^ 2)
        (2 * u 0 τ * ∫ x in (0 : ℝ)..1, β x * u x τ)
      have h2 := abs_sub ((u 1 τ) ^ 2) ((u 0 τ) ^ 2)
      rw [abs_of_nonneg (sq_nonneg (u 1 τ)), abs_of_nonneg (sq_nonneg (u 0 τ))] at h2
      linarith [(abs_le.mp (show |g' τ| ≤ h_u τ by dsimp [h_u]; linarith)).1]
  let Φ : ℝ → ℝ := fun t ↦ 2 * Cα ^ 2 * ((1 + B) ^ 2 * Real.exp I₁ *
    (V (t - 1) + ∫ τ in (t - 1)..t, l₂ τ) + (g t + ∫ τ in (t - 1)..t, h_u τ))
  have hα_sup_sq_le : ∀ t ≥ 1, (sup01 (fun x ↦ α x t)) ^ 2 ≤ Φ t := fun t ht ↦ by
    have hΦ_nn : 0 ≤ Φ t := by
      have h1 := hV_nn (t - 1) (by linarith); have h4 := l2Sq01_nonneg (fun x ↦ u x t)
      have h2 : 0 ≤ ∫ τ in (t - 1)..t, l₂ τ := intervalIntegral.integral_nonneg (μ := volume)
        (by linarith) fun τ hτ ↦ hl₂_nn τ (by linarith [hτ.1])
      have h3 : 0 ≤ ∫ τ in (t - 1)..t, h_u τ := intervalIntegral.integral_nonneg (μ := volume)
        (by linarith) fun τ hτ ↦ h_u_nn τ (by linarith [hτ.1])
      dsimp [Φ]; positivity
    have hsup_le : sup01 (fun x ↦ α x t) ≤ Real.sqrt (Φ t) := sup01_le_of_bdd fun x hx ↦ by
      let s : ℝ := t + x - 1
      have hs_mem : s ∈ Icc (t - 1) t := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hs0 : 0 ≤ s := by linarith [ht, hs_mem.1]
      have h_gs : g s ≤ g t + ∫ τ in (t - 1)..t, h_u τ := by
        have ha := hanti_u hs0 hs_mem.2; change -g t + ∫ τ in s..t, -h_u τ ≤ -g s at ha
        rw [intervalIntegral.integral_neg] at ha
        have hadj : (∫ τ in (t - 1)..s, h_u τ) + ∫ τ in s..t, h_u τ =
            ∫ τ in (t - 1)..t, h_u τ := intervalIntegral.integral_add_adjacent_intervals
          ((h_u_cont.mono (uIcc_subset_Ici_of_le (by linarith) hs0)).intervalIntegrable
            (μ := volume))
          ((h_u_cont.mono (uIcc_subset_Ici_of_le hs0 (by linarith))).intervalIntegrable
            (μ := volume))
        have hnn1 : 0 ≤ ∫ τ in (t - 1)..s, h_u τ := intervalIntegral.integral_nonneg
          (μ := volume) hs_mem.1 fun τ hτ ↦ h_u_nn τ (by linarith [hτ.1])
        linarith
      have h_Vs : V s ≤ (V (t - 1) + ∫ τ in (t - 1)..t, l₂ τ) * Real.exp I₁ := by
        have hexp1 : Real.exp (-a * (s - (t - 1))) ≤ 1 := Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [hs_mem.1]))
        have hadj : (∫ τ in (t - 1)..s, l₂ τ) + ∫ τ in s..t, l₂ τ =
            ∫ τ in (t - 1)..t, l₂ τ := intervalIntegral.integral_add_adjacent_intervals
          ((hl₂_cont.mono (uIcc_subset_Ici_of_le (by linarith) hs0)).intervalIntegrable
            (μ := volume))
          ((hl₂_cont.mono (uIcc_subset_Ici_of_le hs0 (by linarith))).intervalIntegrable
            (μ := volume))
        have hnn2 : 0 ≤ ∫ τ in s..t, l₂ τ := intervalIntegral.integral_nonneg (μ := volume)
          hs_mem.2 fun τ hτ ↦ hl₂_nn τ (by linarith [hs_mem.1, hτ.1])
        have hmul1 := mul_le_of_le_one_left (hV_nn (t - 1) (by linarith)) hexp1
        exact (hV_two (by linarith : 0 ≤ t - 1) hs_mem.1).trans
          (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
      have h1sq : (α 1 s) ^ 2 ≤ 2 * Cα ^ 2 * (l2Sq01 (fun y ↦ uhat y s) + g s) := by
        have hp := sq_le_two_mul_sq_add (abs_nonneg (α 1 s))
          ((hα1_le s hs0).trans_eq (mul_add Cα _ _))
        rw [sq_abs, mul_pow, mul_pow, l2Norm01_sq, l2Norm01_sq] at hp
        exact hp.trans_eq (by dsimp [g]; ring)
      have hsq : (α x t) ^ 2 ≤ Φ t := by
        rw [show α x t = α 1 s from hchar1 x hx t (by linarith) (by linarith [hx.1])]
        have h2 := huhat_l2_sq_le_V s hs0
        have hVmul := mul_le_mul_of_nonneg_left h_Vs (sq_nonneg (1 + B))
        dsimp [Φ]; nlinarith [sq_nonneg Cα]
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq
    exact (pow_le_pow_left₀ (sup01_nonneg _) hsup_le 2).trans_eq (Real.sq_sqrt hΦ_nn)
  have hΦ_int : IntegrableOn Φ (Ici (1 : ℝ)) volume :=
    ((((integrableOn_Ici_one_comp_sub_one hV_cont hV_nn hV_int).add
      (integrableOn_Ici_slidingIntegral hl₂_cont hl₂_nn hl₂_int).1).const_mul
      ((1 + B) ^ 2 * Real.exp I₁)).add ((hu_l2_int.mono_set (Ici_subset_Ici.mpr zero_le_one)).add
      (integrableOn_Ici_slidingIntegral h_u_cont h_u_nn h_u_int).1)).const_mul (2 * Cα ^ 2)
  have hα_sup_sq_int : IntegrableOn (fun t ↦ (sup01 (fun x ↦ α x t)) ^ 2) (Ici (0 : ℝ)) volume :=
    integrableOn_Ici_of_Icc_union_Ici
      (((continuousOn_sup01_Ici hα_c).mono Icc_subset_Ici_self).pow 2).integrableOn_Icc
      (Integrable.mono' hΦ_int (((continuousOn_sup01_Ici hα_c).pow 2).aestronglyMeasurable
        measurableSet_Ici |>.mono_measure (Measure.restrict_mono (Ici_subset_Ici.mpr zero_le_one)
          le_rfl))
        (by rw [ae_restrict_iff' measurableSet_Ici]; filter_upwards with t ht
            rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hα_sup_sq_le t ht))
  have hu_sup_sq_int :
      IntegrableOn (fun t ↦ (sup01 (fun x ↦ u x t)) ^ 2) (Ici (0 : ℝ)) volume :=
    integrableOn_Ici_of_nonneg_le (C := (1 + B) ^ 2) ((continuousOn_sup01_Ici hu_cont).pow 2)
      (fun _ _ ↦ sq_nonneg _) hα_sup_sq_int fun t ht ↦
      (pow_le_pow_left₀ (sup01_nonneg _) (hsup_u_le t ht) 2).trans_eq (by ring)
  have hu_sup_tend : Tendsto (fun t ↦ sup01 (fun x ↦ u x t)) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.mono (eventually_ge_atTop (0 : ℝ)) fun t _ ↦ sup01_nonneg _)
      (Eventually.mono (eventually_ge_atTop (0 : ℝ)) hsup_u_le)
      (by simpa using hα_sup_tend.const_mul (1 + B))
  let e : ℝ → ℝ → ℝ := fun x t ↦ u x t - uhat x t
  have he_cont : ContinuousOn (Function.uncurry e) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) :=
    hu_cont.sub huhat_cont
  obtain ⟨Ce0, hCe0⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (he_cont.mono (Set.prod_mono Subset.rfl Icc_subset_Ici_self))
  let Ce : ℝ := max (2 * B * Mα) (max Ce0 0)
  have he_sup_bdd : ∀ t ≥ 0, sup01 (fun x ↦ e x t) ≤ Ce := fun t ht ↦ by
    rcases le_or_gt 1 t with ht1 | ht1
    · exact ((he_sup_le t ht1).trans (mul_le_mul_of_nonneg_left
        (hα_sup_bdd (t - 1) (by linarith)) (by positivity))).trans (le_max_left _ _)
    · exact (sup01_le_of_bdd fun x hx ↦ ((Real.norm_eq_abs _).symm.trans_le
        (hCe0 (x, t) ⟨hx, ht, ht1.le⟩)).trans (le_max_left _ _)).trans (le_max_right _ _)
  have he_sup_tend : Tendsto (fun t ↦ sup01 (fun x ↦ e x t)) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.mono (eventually_ge_atTop (1 : ℝ)) fun t _ ↦ sup01_nonneg _)
      (Eventually.mono (eventually_ge_atTop (1 : ℝ)) he_sup_le) ?_
    have htend : Tendsto (fun t ↦ 2 * B * sup01 (fun y ↦ α y (t - 1))) atTop (𝓝 (2 * B * 0)) :=
      ((hα_sup_tend.comp (tendsto_atTop_add_const_right atTop (-1) tendsto_id)).const_mul
        (2 * B)).congr fun t ↦ by dsimp only [Function.comp_def, id_eq]; rw [← sub_eq_add_neg]
    rwa [mul_zero] at htend
  have he_sup_sq_int : IntegrableOn (fun t ↦ (sup01 (fun x ↦ e x t)) ^ 2) (Ici (0 : ℝ)) volume :=
    integrableOn_Ici_of_Icc_union_Ici
      (((continuousOn_sup01_Ici he_cont).mono Icc_subset_Ici_self).pow 2).integrableOn_Icc
      (Integrable.mono'
        ((integrableOn_Ici_one_comp_sub_one ((continuousOn_sup01_Ici hα_c).pow 2)
          (fun _ _ ↦ sq_nonneg _) hα_sup_sq_int).const_mul ((2 * B) ^ 2))
        (((continuousOn_sup01_Ici he_cont).pow 2).aestronglyMeasurable
          measurableSet_Ici |>.mono_measure
          (Measure.restrict_mono (Ici_subset_Ici.mpr zero_le_one) le_rfl))
        (by rw [ae_restrict_iff' measurableSet_Ici]; filter_upwards with t ht
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            exact (pow_le_pow_left₀ (sup01_nonneg _) (he_sup_le t ht) 2).trans_eq
              (mul_pow (2 * B) (sup01 (fun y ↦ α y (t - 1))) 2)))
  have huhat_sup_le : ∀ t ≥ 0, sup01 (fun x ↦ uhat x t) ≤
      sup01 (fun x ↦ u x t) + sup01 (fun x ↦ e x t) := fun t ht ↦ by
    rw [sup01_congr_Icc (fun x _ ↦ by dsimp [e]; ring : EqOn _ (fun x ↦ u x t - e x t) (Icc 0 1))]
    exact sup01_sub_le (intervalIntegral.continuousOn_slice_left hu_cont ht)
      (intervalIntegral.continuousOn_slice_left he_cont ht)
  have huhat_sup_sq_int :
      IntegrableOn (fun t ↦ (sup01 (fun x ↦ uhat x t)) ^ 2) (Ici (0 : ℝ)) volume :=
    integrableOn_Ici_of_nonneg_le (C := 2) ((continuousOn_sup01_Ici huhat_cont).pow 2)
      (fun _ _ ↦ sq_nonneg _) (hu_sup_sq_int.add he_sup_sq_int)
      fun t ht ↦ (sq_le_two_mul_sq_add (sup01_nonneg _) (huhat_sup_le t ht)).trans_eq
        (by simp only [Pi.add_apply])
  have huhat_sup_tend : Tendsto (fun t ↦ sup01 (fun x ↦ uhat x t)) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.mono (eventually_ge_atTop (0 : ℝ)) fun t _ ↦ sup01_nonneg _)
      (Eventually.mono (eventually_ge_atTop (0 : ℝ)) huhat_sup_le)
      (by simpa using hu_sup_tend.add he_sup_tend)
  exact ⟨hu_sup_sq_int, huhat_sup_sq_int, ⟨Cu_inf, hsup_u_bdd⟩,
    ⟨Cu_inf + Ce, fun t ht ↦ (huhat_sup_le t ht).trans (add_le_add (hsup_u_bdd t ht)
      (he_sup_bdd t ht))⟩, hu_sup_tend, huhat_sup_tend⟩

private lemma passive_partC_global_bound {B γ γ₀ : ℝ} {β : ℝ → ℝ} {u uhat βhat : ℝ → ℝ → ℝ}
    (hB : 0 < B) (hγ : 0 < γ) (hγ₀ : 0 < γ₀)
    (hβ_cont : ContinuousOn β (Icc (0 : ℝ) 1))
    (hβhat_cont : ContinuousOn (Function.uncurry βhat) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    (hβhat_bdd : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0, |βhat x t| ≤ B)
    (hu_cont : ContinuousOn (Function.uncurry u) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    (huhat_cont : ContinuousOn (Function.uncurry uhat) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    (hV₁_mono : ∀ t ≥ 0,
      passiveIdentifierLyapunov γ (fun x ↦ u x t - uhat x t) β (fun x ↦ βhat x t) ≤
        passiveIdentifierLyapunov γ (fun x ↦ u x 0 - uhat x 0) β (fun x ↦ βhat x 0))
    {a : ℝ} (ha_pos : 0 < a)
    (hV_global : ∀ t ≥ 0,
      weightedL2Sq01 3 (fun x ↦ backsteppingOp (fun y ↦ uhat y t)
          (fun y ↦ exactKernelOp (fun z ↦ βhat z t) y) x) ≤
        (Real.exp (-a * t) * weightedL2Sq01 3 (fun x ↦ backsteppingOp (fun y ↦ uhat y 0)
            (fun y ↦ exactKernelOp (fun z ↦ βhat z 0) y) x) +
          passiveL2Bar B *
            passiveIdentifierLyapunov γ (fun x ↦ u x 0 - uhat x 0) β (fun x ↦ βhat x 0)) *
          Real.exp (passiveL1Bar B γ γ₀ *
            passiveIdentifierLyapunov γ (fun x ↦ u x 0 - uhat x 0) β (fun x ↦ βhat x 0)))
    (huhat_l2_sq_le_V : ∀ t ≥ 0, l2Sq01 (fun x ↦ uhat x t) ≤ (1 + B) ^ 2 *
      weightedL2Sq01 3 (fun x ↦ backsteppingOp (fun y ↦ uhat y t)
        (fun y ↦ exactKernelOp (fun z ↦ βhat z t) y) x)) :
    ∀ t ≥ 0,
      passiveStateNormSq (fun x ↦ u x t) (fun x ↦ uhat x t) β (fun x ↦ βhat x t) ≤
        passiveGlobalR B γ *
          passiveStateNormSq (fun x ↦ u x 0) (fun x ↦ uhat x 0) β (fun x ↦ βhat x 0) *
          Real.exp (passiveGlobalRho B γ γ₀ *
            passiveStateNormSq (fun x ↦ u x 0) (fun x ↦ uhat x 0) β (fun x ↦ βhat x 0)) := by
  intro t ht
  let e : ℝ → ℝ → ℝ := fun x s ↦ u x s - uhat x s
  let w : ℝ → ℝ → ℝ := fun x s ↦
    backsteppingOp (fun y ↦ uhat y s) (fun y ↦ exactKernelOp (fun z ↦ βhat z s) y) x
  let V₁ : ℝ → ℝ := fun s ↦ passiveIdentifierLyapunov γ (fun x ↦ e x s) β (fun x ↦ βhat x s)
  let V : ℝ → ℝ := fun s ↦ weightedL2Sq01 3 (fun x ↦ w x s)
  let V₃ : ℝ → ℝ := fun s ↦ V₁ s + V s
  let S : ℝ → ℝ := fun s ↦
    passiveStateNormSq (fun x ↦ u x s) (fun x ↦ uhat x s) β (fun x ↦ βhat x s)
  have hV1_0 : 0 ≤ V₁ 0 := passiveIdentifierLyapunov_nonneg hγ.le _ _ _
  have hV_0 : 0 ≤ V 0 := weightedL2Sq01_nonneg 3 _
  have h1l2 : 1 ≤ passiveL2Bar B := one_le_passiveL2Bar B
  have hl1_nn : 0 ≤ passiveL1Bar B γ γ₀ := (passiveL1Bar_pos hB hγ hγ₀).le
  have hV₃_bd : V₃ t ≤ 2 * passiveL2Bar B * V₃ 0 * Real.exp (passiveL1Bar B γ γ₀ * V₃ 0) := by
    have hexp1 : Real.exp (-a * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha_pos.le) ht)
    have hV_le2 : V t ≤ passiveL2Bar B * V₃ 0 * Real.exp (passiveL1Bar B γ γ₀ * V₃ 0) :=
      ((hV_global t ht).trans (mul_le_mul_of_nonneg_right
        (add_le_add (mul_le_of_le_one_left hV_0 hexp1) le_rfl) (Real.exp_pos _).le)).trans
        (mul_le_mul (by dsimp [V₃]; nlinarith) (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (by dsimp [V₃]; linarith) hl1_nn))
          (Real.exp_pos _).le (mul_nonneg (passiveL2Bar_pos B).le (by dsimp [V₃]; linarith)))
    have h1_le_exp : 1 ≤ Real.exp (passiveL1Bar B γ γ₀ * V₃ 0) :=
      Real.one_le_exp (mul_nonneg hl1_nn (by dsimp [V₃]; linarith))
    have hV₁_le2 : V₁ t ≤ passiveL2Bar B * V₃ 0 * Real.exp (passiveL1Bar B γ γ₀ * V₃ 0) :=
      (hV₁_mono t ht).trans (by
        have h1 : V₁ 0 ≤ passiveL2Bar B * V₃ 0 := by dsimp [V₃]; nlinarith
        nlinarith [h1_le_exp, mul_nonneg (passiveL2Bar_pos B).le
          (show 0 ≤ V₃ 0 by dsimp [V₃]; linarith)])
    dsimp [V₃]; linarith
  have hS_lower : S t ≤ max γ (4 * (1 + B) ^ 2) * V₃ t := by
    have hu_sl := intervalIntegral.continuousOn_slice_left hu_cont ht
    have huh_sl := intervalIntegral.continuousOn_slice_left huhat_cont ht
    have he_sl : ContinuousOn (fun x ↦ e x t) (Icc (0 : ℝ) 1) := hu_sl.sub huh_sl
    have hlb1 := l2Sq01_add_le_passiveIdentifierLyapunov hγ.le he_sl hβ_cont
      (intervalIntegral.continuousOn_slice_left hβhat_cont ht)
    have huh_sq_le := huhat_l2_sq_le_V t ht
    have htri1 : l2Norm01 (fun x ↦ u x t) ≤
        l2Norm01 (fun x ↦ e x t) + l2Norm01 (fun x ↦ uhat x t) := by
      rw [l2Norm01_congr_Icc (show EqOn (fun x ↦ u x t) ((fun x ↦ e x t) + fun x ↦ uhat x t)
        (Icc 0 1) from fun x _ ↦ by change u x t = e x t + uhat x t; dsimp [e]; ring)]
      exact l2Norm01_add_le_of_continuousOn he_sl huh_sl
    have hquad : l2Sq01 (fun x ↦ u x t) + l2Sq01 (fun x ↦ uhat x t) ≤
        4 * (l2Sq01 (fun x ↦ e x t) + l2Sq01 (fun x ↦ uhat x t)) := by
      have h2 := l2Sq01_le_two_mul_add htri1
      linarith [l2Sq01_nonneg (fun x ↦ e x t), l2Sq01_nonneg (fun x ↦ uhat x t)]
    have h_u_uh : l2Sq01 (fun x ↦ u x t) + l2Sq01 (fun x ↦ uhat x t) ≤
        4 * (1 + B) ^ 2 * (l2Sq01 (fun x ↦ e x t) + V t) := by
      have h1B : (1 : ℝ) ≤ (1 + B) ^ 2 := by nlinarith
      nlinarith [l2Sq01_nonneg (fun x ↦ e x t), weightedL2Sq01_nonneg 3 (fun x ↦ w x t)]
    have hβ_le : l2Sq01 (fun x ↦ β x - βhat x t) ≤
        γ * ((1 / γ) * l2Sq01 (fun x ↦ β x - βhat x t)) := by field_simp [hγ.ne']; exact le_rfl
    have hmax1 := le_max_left γ (4 * (1 + B) ^ 2)
    have hmax2 := le_max_right γ (4 * (1 + B) ^ 2)
    have hnn1 := mul_nonneg (div_nonneg zero_le_one hγ.le)
      (l2Sq01_nonneg (fun x ↦ β x - βhat x t))
    have hnn2 := add_nonneg (l2Sq01_nonneg (fun x ↦ e x t))
      (weightedL2Sq01_nonneg 3 (fun x ↦ w x t))
    dsimp [S, V₃]; rw [passiveStateNormSq_apply]; nlinarith
  let M₀ : ℝ := max (2 / γ) (4 + Real.exp 3 * (1 + B * Real.exp B) ^ 2)
  have hV₃_upper : V₃ 0 ≤ M₀ * S 0 := by
    have hu0_sl := intervalIntegral.continuousOn_slice_left hu_cont le_rfl
    have huh0_sl := intervalIntegral.continuousOn_slice_left huhat_cont le_rfl
    have hβhat0_sl := intervalIntegral.continuousOn_slice_left hβhat_cont le_rfl
    have he0_sl : ContinuousOn (fun x ↦ e x 0) (Icc (0 : ℝ) 1) := hu0_sl.sub huh0_sl
    have hw0_sl := continuousOn_backsteppingOp huh0_sl (continuousOn_exactKernelOp hβhat0_sl)
    have hub1 := passiveIdentifierLyapunov_le_two_mul hγ.le he0_sl hβ_cont hβhat0_sl
    have hub2 :=
      weightedL2Sq01_le_exp_mul_l2Sq01_of_continuousOn (c := (3 : ℝ)) (by norm_num) hw0_sl
    have he0_tri : l2Norm01 (fun x ↦ e x 0) ≤
        l2Norm01 (fun x ↦ u x 0) + l2Norm01 (fun x ↦ uhat x 0) := by
      rw [l2Norm01_congr_Icc (show EqOn (fun x ↦ e x 0) ((fun x ↦ u x 0) + fun x ↦ -uhat x 0)
        (Icc 0 1) from fun x _ ↦ by change e x 0 = u x 0 + -uhat x 0; dsimp [e]; ring)]
      exact (l2Norm01_add_le_of_continuousOn hu0_sl huh0_sl.neg).trans_eq
        (by simp [l2Norm01_apply])
    have he0_sq := l2Sq01_le_two_mul_add he0_tri
    have hw0_norm := l2Norm01_backsteppingOp_le_of_continuousOn (by positivity) huh0_sl
      (continuousOn_exactKernelOp hβhat0_sl)
      fun y hy ↦ abs_exactKernelOp_le_exp hB.le (fun z hz ↦ hβhat_bdd z hz 0 le_rfl) hy
    have hw0_sq : l2Sq01 (fun x ↦ w x 0) ≤
        (1 + B * Real.exp B) ^ 2 * l2Sq01 (fun x ↦ uhat x 0) := by
      rw [← l2Norm01_sq (fun x ↦ w x 0), ← l2Norm01_sq (fun x ↦ uhat x 0)]
      exact (pow_le_pow_left₀ (l2Norm01_nonneg _) hw0_norm 2).trans_eq (by ring)
    have h4_le : 4 ≤ M₀ := (le_add_of_nonneg_right (by positivity)).trans (le_max_right _ _)
    have h2γ_le : 2 / γ ≤ M₀ := le_max_left _ _
    have huhat_le : 4 + Real.exp 3 * (1 + B * Real.exp B) ^ 2 ≤ M₀ := le_max_right _ _
    dsimp [V₃, S]; rw [passiveStateNormSq_apply]
    nlinarith [l2Sq01_nonneg (fun x ↦ u x 0), l2Sq01_nonneg (fun x ↦ uhat x 0),
      l2Sq01_nonneg (fun x ↦ β x - βhat x 0), Real.exp_pos 3]
  have hV₃_exp : V₃ 0 * Real.exp (passiveL1Bar B γ γ₀ * V₃ 0) ≤
      (M₀ * S 0) * Real.exp (passiveL1Bar B γ γ₀ * (M₀ * S 0)) :=
    mul_le_mul hV₃_upper (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hV₃_upper hl1_nn))
      (Real.exp_pos _).le (mul_nonneg ((div_nonneg two_pos.le hγ.le).trans (le_max_left _ _))
        (passiveStateNormSq_nonneg _ _ _ _))
  have hfinal : V₃ t ≤
      2 * passiveL2Bar B * M₀ * S 0 * Real.exp (passiveL1Bar B γ γ₀ * (M₀ * S 0)) :=
    hV₃_bd.trans (calc
      2 * passiveL2Bar B * V₃ 0 * Real.exp (passiveL1Bar B γ γ₀ * V₃ 0)
        = 2 * passiveL2Bar B * (V₃ 0 * Real.exp (passiveL1Bar B γ γ₀ * V₃ 0)) := by ring
      _ ≤ 2 * passiveL2Bar B * (M₀ * S 0 * Real.exp (passiveL1Bar B γ γ₀ * (M₀ * S 0))) :=
          mul_le_mul_of_nonneg_left hV₃_exp (by positivity)
      _ = 2 * passiveL2Bar B * M₀ * S 0 * Real.exp (passiveL1Bar B γ γ₀ * (M₀ * S 0)) := by ring)
  exact (hS_lower.trans (mul_le_mul_of_nonneg_left hfinal (lt_max_of_lt_left hγ).le)).trans_eq
    (by
      rw [passiveGlobalR_def, passiveGlobalRho_def]
      dsimp [S, M₀]
      rw [mul_assoc (passiveL1Bar B γ γ₀)]
      ring)

/-- **Section 6 Theorem 6 (`\label{eq:s_gs_ppty}`–`\label{eq:theorem_identifier_convergence}`,
lines 934–1184)**:
Under $B, \gamma, \gamma_0 > 0$ and $0 \le \varepsilon < \varepsilon_0(B)$, every solution
$(u, \hat{u}, \hat{\beta})$ of the plant, passive observer, adaptive boundary control
$U(t) = \int_0^1 \hat{k}(1 - y, t)\hat{u}(y, t)\,dy$, and projected update law satisfies
$\|u\|, \|\hat{u}\|, \|u\|_\infty, \|\hat{u}\|_\infty \in
L^2([0, \infty)) \cap L^\infty([0, \infty))$,
$\|u(\cdot, t)\|_\infty, \|\hat{u}(\cdot, t)\|_\infty \to 0$, and global stability
$S(t) \le R(B, \gamma)\,S(0)\,\exp(\rho(B, \gamma, \gamma_0)\,S(0))$. -/
theorem passive_identifier_stability {B γ γ₀ ε : ℝ} {β : ℝ → ℝ}
    {u ut ux uhat uhatt uhatx βhat khat : ℝ → ℝ → ℝ}
    (hB : 0 < B) (hγ : 0 < γ) (hγ₀ : 0 < γ₀) (hε0 : 0 ≤ ε) (hε : ε < passiveEps0 B)
    (hβ_cont : ContinuousOn β (Icc (0 : ℝ) 1)) (hβ_bdd : ∀ x ∈ Icc (0 : ℝ) 1, |β x| ≤ B)
    (hβhat0_bdd : ∀ x ∈ Icc (0 : ℝ) 1, |βhat x 0| ≤ B)
    (hu_cont : ContinuousOn (Function.uncurry u) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    (hux_cont : ContinuousOn (Function.uncurry ux) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    (huhat_cont : ContinuousOn (Function.uncurry uhat) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    (huhatx_cont : ContinuousOn (Function.uncurry uhatx) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    (hβhat_cont : ContinuousOn (Function.uncurry βhat) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    (hkhat_cont : ∀ t ≥ 0, ContinuousOn (fun x ↦ khat x t) (Icc (0 : ℝ) 1))
    (hkhat_approx : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0,
      |exactKernelOp (fun y ↦ βhat y t) x - khat x t| ≤ ε)
    (hu_t : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0, HasDerivWithinAt (fun s ↦ u x s) (ut x t) (Ici 0) t)
    (hu_x : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0, HasDerivWithinAt (fun y ↦ u y t) (ux x t) (Icc 0 1) x)
    (hu_pde : ∀ x ∈ Ico (0 : ℝ) 1, ∀ t ≥ 0, ut x t = ux x t + β x * u 0 t)
    (hu_bc : ∀ t ≥ 0, u 1 t = ∫ y in (0 : ℝ)..1, khat (1 - y) t * uhat y t)
    (huhat_t : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0,
      HasDerivWithinAt (fun s ↦ uhat x s) (uhatt x t) (Ici 0) t)
    (huhat_x : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0,
      HasDerivWithinAt (fun y ↦ uhat y t) (uhatx x t) (Icc 0 1) x)
    (huhat_pde : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0,
      uhatt x t = uhatx x t + βhat x t * u 0 t + γ₀ * (u x t - uhat x t) * (u 0 t) ^ 2)
    (huhat_bc : ∀ t ≥ 0, uhat 1 t = ∫ y in (0 : ℝ)..1, khat (1 - y) t * uhat y t)
    (hβhat_t : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0,
      HasDerivWithinAt (fun s ↦ βhat x s)
        (projOp B (passiveTau γ (fun y ↦ u y t) (fun y ↦ uhat y t) x) (βhat x t)) (Ici 0) t) :
    let S : ℝ → ℝ := fun t ↦
      passiveStateNormSq (fun x ↦ u x t) (fun x ↦ uhat x t) β (fun x ↦ βhat x t)
    IntegrableOn (fun t ↦ l2Sq01 (fun x ↦ u x t)) (Ici (0 : ℝ)) volume ∧
    IntegrableOn (fun t ↦ l2Sq01 (fun x ↦ uhat x t)) (Ici (0 : ℝ)) volume ∧
    IntegrableOn (fun t ↦ (sup01 (fun x ↦ u x t)) ^ 2) (Ici (0 : ℝ)) volume ∧
    IntegrableOn (fun t ↦ (sup01 (fun x ↦ uhat x t)) ^ 2) (Ici (0 : ℝ)) volume ∧
    (∃ C : ℝ, ∀ t ≥ 0, l2Norm01 (fun x ↦ u x t) ≤ C) ∧
    (∃ C : ℝ, ∀ t ≥ 0, l2Norm01 (fun x ↦ uhat x t) ≤ C) ∧
    (∃ C : ℝ, ∀ t ≥ 0, sup01 (fun x ↦ u x t) ≤ C) ∧
    (∃ C : ℝ, ∀ t ≥ 0, sup01 (fun x ↦ uhat x t) ≤ C) ∧
    Tendsto (fun t ↦ sup01 (fun x ↦ u x t)) atTop (𝓝 0) ∧
    Tendsto (fun t ↦ sup01 (fun x ↦ uhat x t)) atTop (𝓝 0) ∧
    (∀ t ≥ 0, S t ≤ passiveGlobalR B γ * S 0 * Real.exp (passiveGlobalRho B γ γ₀ * S 0)) ∧
    0 < passiveEps0 B ∧ 0 < passiveGlobalR B γ ∧ 0 < passiveGlobalRho B γ γ₀ := by
  intro S
  obtain ⟨_, _, hβhat_bdd, _, _, hV₁_mono, _, he_l2_bdd, he_l2_int, he0_int, he0_int_le, heu0_int,
    heu0_int_le, hβhatt_l2_le, _, _⟩ :=
    passive_identifier_properties hB hγ hγ₀ hβ_cont hβ_bdd hβhat0_bdd hu_cont hux_cont huhat_cont
      huhatx_cont hβhat_cont hu_t hu_x hu_pde hu_bc huhat_t huhat_x huhat_pde huhat_bc hβhat_t
  obtain ⟨hβhatt_meas, hβhatt_bdd⟩ :=
    passive_projOp_meas_and_bdd (B := B) hγ hu_cont huhat_cont hβhat_cont
  obtain ⟨hV_cont, hl₂_cont, hl₂_nn, hl₂_int, hV_two, hV_global, hV_int, hV_tend⟩ :=
    passive_partA_lyapunov hB hγ hγ₀ hε0 hε hu_cont huhat_cont huhatx_cont hβhat_cont hβhat_bdd
      hkhat_cont hkhat_approx huhat_t huhat_x huhat_pde huhat_bc hβhat_t hβhatt_meas hβhatt_bdd
      hβhatt_l2_le he0_int he0_int_le heu0_int heu0_int_le
  have ha_pos : 0 < 1 - Real.exp 3 * ε ^ 2 * (1 + B) ^ 2 :=
    lt_trans (by norm_num) (half_lt_one_sub_exp_three_mul_sq_of_lt_passiveEps0 hB hε0 hε)
  obtain ⟨huhat_inv, _, _, _, _, _⟩ := passive_observer_target_system hB.le hu_cont huhat_cont
    huhatx_cont hβhat_cont hβhat_bdd hkhat_cont huhat_t huhat_x huhat_pde huhat_bc hβhat_t
    hβhatt_meas hβhatt_bdd
  let w : ℝ → ℝ → ℝ := fun x t ↦
    backsteppingOp (fun y ↦ uhat y t) (fun y ↦ exactKernelOp (fun z ↦ βhat z t) y) x
  let V : ℝ → ℝ := fun t ↦ weightedL2Sq01 3 (fun x ↦ w x t)
  let V₁ : ℝ → ℝ := fun t ↦
    passiveIdentifierLyapunov γ (fun x ↦ u x t - uhat x t) β (fun x ↦ βhat x t)
  have hMV : ∀ t ≥ 0,
      V t ≤ (V 0 + passiveL2Bar B * V₁ 0) * Real.exp (passiveL1Bar B γ γ₀ * V₁ 0) :=
    fun t ht ↦ (hV_global t ht).trans (mul_le_mul_of_nonneg_right (add_le_add
      (mul_le_of_le_one_left (weightedL2Sq01_nonneg 3 _) (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha_pos.le) ht))) le_rfl)
      (Real.exp_pos _).le)
  have huhat_l2_sq_le_V : ∀ t ≥ 0, l2Sq01 (fun x ↦ uhat x t) ≤ (1 + B) ^ 2 * V t := fun t ht ↦ by
    have hw_c := continuousOn_backsteppingOp
      (intervalIntegral.continuousOn_slice_left huhat_cont ht)
      (continuousOn_exactKernelOp (intervalIntegral.continuousOn_slice_left hβhat_cont ht))
    have hnorm : l2Norm01 (fun x ↦ uhat x t) ≤ (1 + B) * l2Norm01 (fun x ↦ w x t) := by
      rw [l2Norm01_congr_Icc (fun x hx ↦ huhat_inv x hx t ht)]
      exact l2Norm01_backsteppingOp_le_of_continuousOn hB.le hw_c
        (intervalIntegral.continuousOn_slice_left hβhat_cont ht) fun z hz ↦ hβhat_bdd z hz t ht
    have hsq : l2Sq01 (fun x ↦ uhat x t) ≤ (1 + B) ^ 2 * l2Sq01 (fun x ↦ w x t) := by
      rw [← l2Norm01_sq (fun x ↦ uhat x t), ← l2Norm01_sq (fun x ↦ w x t)]
      exact (pow_le_pow_left₀ (l2Norm01_nonneg _) hnorm 2).trans_eq (by ring)
    exact hsq.trans (mul_le_mul_of_nonneg_left
      (l2Sq01_le_weightedL2Sq01_of_continuousOn (c := (3 : ℝ)) (by norm_num) hw_c) (sq_nonneg _))
  have huhat_l2_int : IntegrableOn (fun t ↦ l2Sq01 (fun x ↦ uhat x t)) (Ici (0 : ℝ)) volume :=
    integrableOn_Ici_of_nonneg_le (continuousOn_l2Sq01_Ici huhat_cont) (fun _ _ ↦ l2Sq01_nonneg _)
      hV_int huhat_l2_sq_le_V
  let Cuh : ℝ := (1 + B) *
    Real.sqrt (max ((V 0 + passiveL2Bar B * V₁ 0) * Real.exp (passiveL1Bar B γ γ₀ * V₁ 0)) 0)
  have huhat_l2_bdd : ∀ t ≥ 0, l2Norm01 (fun x ↦ uhat x t) ≤ Cuh := fun t ht ↦ by
    rw [l2Norm01_def]
    exact (Real.sqrt_le_sqrt ((huhat_l2_sq_le_V t ht).trans (mul_le_mul_of_nonneg_left
      ((hMV t ht).trans (le_max_left _ _)) (sq_nonneg _)))).trans_eq
      (by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)])
  have huhat_l2_tend : Tendsto (fun t ↦ l2Norm01 (fun x ↦ uhat x t)) atTop (𝓝 0) :=
    tendsto_l2Norm01_zero_of_sq (squeeze_zero'
      (Eventually.mono (eventually_ge_atTop (0 : ℝ)) fun _ _ ↦ l2Sq01_nonneg _)
      (Eventually.mono (eventually_ge_atTop (0 : ℝ)) huhat_l2_sq_le_V)
      (by simpa [V, w] using hV_tend.const_mul ((1 + B) ^ 2)))
  have hu_l2_tri : ∀ t ≥ 0, l2Norm01 (fun x ↦ u x t) ≤
      l2Norm01 (fun x ↦ uhat x t) + l2Norm01 (fun x ↦ u x t - uhat x t) := fun t ht ↦ by
    have huh_sl := intervalIntegral.continuousOn_slice_left huhat_cont ht
    rw [l2Norm01_congr_Icc (show EqOn (fun x ↦ u x t)
        ((fun x ↦ uhat x t) + fun x ↦ u x t - uhat x t) (Icc 0 1) from
      fun x _ ↦ by simp only [Pi.add_apply]; ring)]
    exact l2Norm01_add_le_of_continuousOn huh_sl
      ((intervalIntegral.continuousOn_slice_left hu_cont ht).sub huh_sl)
  have hu_l2_int : IntegrableOn (fun t ↦ l2Sq01 (fun x ↦ u x t)) (Ici (0 : ℝ)) volume :=
    integrableOn_Ici_of_nonneg_le (C := 2) (continuousOn_l2Sq01_Ici hu_cont)
      (fun _ _ ↦ l2Sq01_nonneg _) (huhat_l2_int.add he_l2_int)
      fun t ht ↦ (l2Sq01_le_two_mul_add (hu_l2_tri t ht)).trans_eq (by simp only [Pi.add_apply])
  let Cu : ℝ := Cuh + Real.sqrt (V₁ 0)
  have hu_l2_bdd : ∀ t ≥ 0, l2Norm01 (fun x ↦ u x t) ≤ Cu := fun t ht ↦
    (hu_l2_tri t ht).trans (add_le_add (huhat_l2_bdd t ht)
      (by rw [l2Norm01_def]; exact Real.sqrt_le_sqrt (he_l2_bdd t ht)))
  have he_sup_le : ∀ t ≥ 1, sup01 (fun x ↦ u x t - uhat x t) ≤
      2 * B * sup01 (fun y ↦ backsteppingOp (fun z ↦ u z (t - 1)) (exactKernelOp β) y) :=
    fun t ht ↦ sup01_le_of_bdd fun z hz ↦ by
      have hres := (passive_error_hat_transport_bound hB.le hγ₀.le hβ_cont hβ_bdd hβhat_cont
        hβhat_bdd hkhat_cont hu_cont hux_cont huhat_cont huhatx_cont hu_t hu_x hu_pde hu_bc
        huhat_t huhat_x huhat_pde huhat_bc ht (1 - z) ⟨by linarith [hz.2], by linarith [hz.1]⟩).2
      rw [sub_sub_cancel] at hres; exact hres
  obtain ⟨hu_sup_sq_int, huhat_sup_sq_int, hu_sup_bdd, huhat_sup_bdd, hu_sup_tend,
    huhat_sup_tend⟩ := passive_partB_sup_and_convergence hB hε0 hβ_cont hβ_bdd hβhat_bdd hkhat_cont
      hkhat_approx hu_cont hux_cont huhat_cont hu_t hu_x hu_pde hu_bc ha_pos hV_cont hl₂_cont
      hl₂_nn hl₂_int (fun _ _ ↦ weightedL2Sq01_nonneg 3 _) hV_int hV_two hu_l2_int huhat_l2_int
      hu_l2_bdd huhat_l2_bdd huhat_l2_sq_le_V huhat_l2_tend he_sup_le
  exact ⟨hu_l2_int, huhat_l2_int, hu_sup_sq_int, huhat_sup_sq_int, ⟨Cu, hu_l2_bdd⟩,
    ⟨Cuh, huhat_l2_bdd⟩, hu_sup_bdd, huhat_sup_bdd, hu_sup_tend, huhat_sup_tend,
    passive_partC_global_bound hB hγ hγ₀ hβ_cont hβhat_cont hβhat_bdd hu_cont huhat_cont hV₁_mono
      ha_pos hV_global huhat_l2_sq_le_V,
    passiveEps0_pos hB, passiveGlobalR_pos hγ, passiveGlobalRho_pos hB hγ hγ₀⟩

end Theorem6PassiveStability

end Papers.arxiv_2401_07862
