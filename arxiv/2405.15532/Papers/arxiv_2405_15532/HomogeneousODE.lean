module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Achraf Zinihi, Moulay Rchid Sidi Ammi,
   Matthias Ehrhardt, Ahmed Bachir, "Dynamical Analysis of a Cocaine-Heroin Epidemiological
   Model with Spatial Distributions", arXiv:2405.15532 (v1), https://arxiv.org/abs/2405.15532,
   DOI: https://doi.org/10.1186/s13662-025-03924-w. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_15532.ExtendedModel
public import Papers.arxiv_2405_15532.ParabolicBridge

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Spatially Homogeneous `C¹` Positive ODE Solver and PDE Instability Toolkit

This module constructs global non-negative `C¹` ODE trajectories on `[0, ∞)` for quasi-positive
dissipative locally Lipschitz systems (`schrReaction`, `extSchrReaction`), constant-field `H²`/`L²`
equilibrium norm estimates, and general escape / stationary-witness refutations of `L²(𝒰)`
Lyapunov and global asymptotic stability for `arXiv:2405.15532v1`, proved under standard
Lean axioms.

## Main declarations

- `Papers.«arxiv-2405.15532».exists_global_schr_ode`, `exists_global_extSchr_ode`: global
  non-negative `C¹` ODE solutions on `[0, ∞)` for the 4- and 6-compartment systems.
- `Papers.«arxiv-2405.15532».volume_real_pos_of_smoothConnected`,
  `not_isLyapunovStableL2_of_escape`, `not_isGloballyAsymptoticallyStableL2_of_stationary`:
  constant-field `L²(𝒰)` instability and stationary-trajectory GAS refutation principles.

## Source correspondence

- `paper.tex` (`arXiv:2405.15532v1`):
  Section 5 (Theorem 3 instability), Section 6 (Theorem 4 boundary), Section 7.2.

## Formalization notes

None in this toolkit; used by `InstabilityCounterexamples` for Section 6 and Section 7.2
counterexamples.
-/

public section

namespace Papers.arxiv_2405_15532

open Filter MeasureTheory Metric Set TopologicalSpace Topology TauCeti TauCeti.PDE PaperLib.PDE
open scoped ENNReal NNReal Topology

private lemma nonneg_of_hasDerivAt_nonneg_of_neg {f f' : ℝ → ℝ} {b : ℝ}
    (hf_cont : Continuous f) (hf0 : 0 ≤ f 0)
    (hf_deriv : ∀ t ∈ Icc 0 b, HasDerivAt f (f' t) t)
    (hf_sign : ∀ t ∈ Icc 0 b, f t < 0 → 0 ≤ f' t) : ∀ t ∈ Icc 0 b, 0 ≤ f t := by
  intro t ht
  by_contra hneg
  push Not at hneg
  let S : Set ℝ := Icc 0 t ∩ {s : ℝ | 0 ≤ f s}
  have hS_bdd : BddAbove S := ⟨t, fun _ hs ↦ hs.1.2⟩
  let s₀ : ℝ := sSup S
  have hs₀ : s₀ ∈ S := (isClosed_Icc.inter (isClosed_Ici.preimage hf_cont)).csSup_mem
    ⟨0, ⟨le_rfl, ht.1⟩, hf0⟩ hS_bdd
  have hfs₀ : 0 ≤ f s₀ := hs₀.2
  have hs₀_lt : s₀ < t := lt_of_le_of_ne hs₀.1.2 fun heq ↦ by
    have hmem : 0 ≤ f s₀ := hfs₀
    rw [heq] at hmem
    linarith
  obtain ⟨c, hc_oo, hc_eq⟩ := exists_hasDerivAt_eq_slope f f' hs₀_lt hf_cont.continuousOn
    fun x hx ↦ hf_deriv x ⟨hs₀.1.1.trans hx.1.le, hx.2.le.trans ht.2⟩
  have hfc_neg : f c < 0 := by
    by_contra hfc_nn
    push Not at hfc_nn
    linarith [hc_oo.1, le_csSup hS_bdd ⟨⟨hs₀.1.1.trans hc_oo.1.le, hc_oo.2.le⟩, hfc_nn⟩]
  have hf'_nn := hf_sign c ⟨hs₀.1.1.trans hc_oo.1.le, hc_oo.2.le.trans ht.2⟩ hfc_neg
  have : (f t - f s₀) / (t - s₀) < 0 := div_neg_of_neg_of_pos (by linarith) (sub_pos.mpr hs₀_lt)
  linarith

private lemma continuous_of_lipschitz_sum {m : ℕ} {G : (Fin m → ℝ) → Fin m → ℝ} {L : ℝ}
    (hL : 0 ≤ L) (hLip : ∀ y z i, |G y i - G z i| ≤ L * ∑ j : Fin m, |y j - z j|) (i : Fin m) :
    Continuous (fun y ↦ G y i) := by
  refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (L * m)) fun y z ↦ ?_).continuous
  rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, dist_eq_norm]
  calc |G y i - G z i| ≤ L * ∑ j : Fin m, |y j - z j| := hLip y z i
    _ ≤ L * ∑ _ : Fin m, ‖y - z‖ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ by
        simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (y - z) j) hL
    _ = (L * m) * ‖y - z‖ := by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

private lemma existsUnique_ode_Icc_of_lipschitz {m : ℕ} {b L : ℝ} (hb : 0 < b) (hL : 0 ≤ L)
    (G : (Fin m → ℝ) → Fin m → ℝ)
    (hLip : ∀ y z i, |G y i - G z i| ≤ L * ∑ j : Fin m, |y j - z j|) (y₀ : Fin m → ℝ) :
    ∃ y : ℝ → Fin m → ℝ, y 0 = y₀ ∧
      (∀ t ≤ 0, ∀ i : Fin m, y t i = y₀ i + t * G y₀ i) ∧
      (∀ t : ℝ, ∀ i : Fin m, HasDerivAt (fun s ↦ y s i) (G (y (Set.projIcc 0 b hb.le t)) i) t) ∧
      ∀ w : ℝ → Fin m → ℝ, w 0 = y₀ →
        (∀ t ∈ Icc 0 b, ∀ i : Fin m, HasDerivAt (fun s ↦ w s i) (G (w t) i) t) →
        EqOn w y (Icc 0 b) := by
  have hG_cont := continuous_of_lipschitz_sum hL hLip
  let lam : ℝ := 4 * (L * (m : ℝ) + 1)
  have hlam_pos : 0 < lam := by positivity
  let X := BoundedContinuousFunction (Icc (0 : ℝ) b) (Fin m → ℝ)
  let vOf : X → ℝ → Fin m → ℝ := fun z s ↦
    Real.exp (lam * (Set.projIcc 0 b hb.le s : ℝ)) • z (Set.projIcc 0 b hb.le s)
  have hvOf_cont : ∀ z : X, Continuous (vOf z) := fun z ↦
    (Real.continuous_exp.comp (continuous_const.mul (continuous_subtype_val.comp
      continuous_projIcc))).smul (z.continuous.comp continuous_projIcc)
  let uOf : X → ℝ → Fin m → ℝ := fun z t i ↦ y₀ i + ∫ s in (0 : ℝ)..t, G (vOf z s) i
  have huOf_deriv : ∀ (z : X) (t : ℝ) (i : Fin m),
      HasDerivAt (fun s ↦ uOf z s i) (G (vOf z t) i) t := fun z t i ↦ by
    have hg : Continuous (fun s ↦ G (vOf z s) i) := (hG_cont i).comp (hvOf_cont z)
    exact ((hasDerivAt_const t (y₀ i)).add (intervalIntegral.integral_hasDerivAt_right
      (hg.intervalIntegrable 0 t) (hg.stronglyMeasurableAtFilter volume (𝓝 t))
      hg.continuousAt)).congr_deriv (zero_add _)
  let mkX : ∀ (f : ℝ → Fin m → ℝ), ContinuousOn f (Icc 0 b) → X := fun f hf ↦
    BoundedContinuousFunction.mkOfCompact ⟨fun t i ↦ Real.exp (-lam * (t : ℝ)) * f (t : ℝ) i,
      continuous_pi fun i ↦ (Real.continuous_exp.comp (continuous_const.mul
        continuous_subtype_val)).mul (continuousOn_iff_continuous_domRestrict.mp
        (continuousOn_pi.mp hf i))⟩
  let Ψ : X → X := fun z ↦ mkX (uOf z) (continuousOn_pi.mpr fun i ↦
    (continuous_iff_continuousAt.mpr fun t ↦ (huOf_deriv z t i).continuousAt).continuousOn)
  have hΨ_contr : ContractingWith (1 / 4 : ℝ≥0) Ψ := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_⟩
    rw [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, dist_eq_norm, dist_eq_norm]
    refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun t ↦
      pi_norm_le_iff_of_nonneg (by positivity) |>.mpr fun i ↦ ?_
    change |Real.exp (-lam * (t : ℝ)) * uOf z₁ (t : ℝ) i -
      Real.exp (-lam * (t : ℝ)) * uOf z₂ (t : ℝ) i| ≤ (1 / 4 : ℝ) * ‖z₁ - z₂‖
    rw [← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hi : ∀ z : X, IntervalIntegrable (fun s ↦ G (vOf z s) i) volume 0 (t : ℝ) := fun z ↦
      ((hG_cont i).comp (hvOf_cont z)).intervalIntegrable 0 _
    have hbd : |uOf z₁ (t : ℝ) i - uOf z₂ (t : ℝ) i| ≤
        (L * (m : ℝ) * ‖z₁ - z₂‖) * ((Real.exp (lam * (t : ℝ)) - 1) / lam) := by
      have h1 : |uOf z₁ (t : ℝ) i - uOf z₂ (t : ℝ) i| ≤
          ∫ s in (0 : ℝ)..(t : ℝ), (L * (m : ℝ) * ‖z₁ - z₂‖) * Real.exp (lam * s) := by
        have hsub : uOf z₁ (t : ℝ) i - uOf z₂ (t : ℝ) i =
            ∫ s in (0 : ℝ)..(t : ℝ), (G (vOf z₁ s) i - G (vOf z₂ s) i) := by
          dsimp only [uOf]
          rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub (hi z₁) (hi z₂)]
        rw [hsub, ← Real.norm_eq_abs]
        refine intervalIntegral.norm_integral_le_of_norm_le t.2.1
          (Filter.Eventually.of_forall fun s hs ↦ ?_) ((continuous_const.mul
            (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable
            0 _)
        have hs_b : s ∈ Icc (0 : ℝ) b := ⟨hs.1.le, hs.2.trans t.2.2⟩
        rw [Real.norm_eq_abs]
        have hsum_bd : ∑ j : Fin m, |vOf z₁ s j - vOf z₂ s j| ≤
            Real.exp (lam * s) * (m : ℝ) * ‖z₁ - z₂‖ := by
          have hterm : ∀ j : Fin m, |vOf z₁ s j - vOf z₂ s j| ≤
              Real.exp (lam * s) * ‖z₁ - z₂‖ := fun j ↦ by
            dsimp only [vOf]
            rw [Set.projIcc_of_mem hb.le hs_b, Subtype.coe_mk, Pi.smul_apply, Pi.smul_apply,
              smul_eq_mul, smul_eq_mul, ← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
            exact mul_le_mul_of_nonneg_left ((Real.norm_eq_abs _ ▸
              norm_le_pi_norm ((z₁ - z₂) ⟨s, hs_b⟩) j).trans
              (BoundedContinuousFunction.norm_coe_le_norm (z₁ - z₂) ⟨s, hs_b⟩))
              (Real.exp_pos _).le
          calc ∑ j : Fin m, |vOf z₁ s j - vOf z₂ s j|
              ≤ ∑ _ : Fin m, (Real.exp (lam * s) * ‖z₁ - z₂‖) :=
                Finset.sum_le_sum fun j _ ↦ hterm j
            _ = (m : ℝ) * (Real.exp (lam * s) * ‖z₁ - z₂‖) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            _ = Real.exp (lam * s) * (m : ℝ) * ‖z₁ - z₂‖ := by ring
        exact ((hLip _ _ i).trans (mul_le_mul_of_nonneg_left hsum_bd hL)).trans_eq (by ring)
      rwa [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left Real.exp
        hlam_pos.ne', integral_exp, mul_zero, Real.exp_zero, smul_eq_mul, inv_mul_eq_div] at h1
    have hfrac : (L * (m : ℝ)) / lam ≤ 1 / 4 := by
      rw [div_le_iff₀ hlam_pos]; dsimp only [lam]; linarith
    have hexp_mul : Real.exp (-lam * (t : ℝ)) * Real.exp (lam * (t : ℝ)) = 1 := by
      rw [← Real.exp_add, show -lam * (t : ℝ) + lam * (t : ℝ) = 0 by ring, Real.exp_zero]
    calc Real.exp (-lam * (t : ℝ)) * |uOf z₁ (t : ℝ) i - uOf z₂ (t : ℝ) i|
        ≤ Real.exp (-lam * (t : ℝ)) *
            ((L * (m : ℝ) * ‖z₁ - z₂‖) * (Real.exp (lam * (t : ℝ)) / lam)) :=
          mul_le_mul_of_nonneg_left (hbd.trans (mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right (by linarith) hlam_pos.le) (by positivity)))
            (Real.exp_pos _).le
      _ = ((L * (m : ℝ)) / lam) * ‖z₁ - z₂‖ *
            (Real.exp (-lam * (t : ℝ)) * Real.exp (lam * (t : ℝ))) := by
          rw [div_eq_mul_inv, div_eq_mul_inv]; ring
      _ ≤ (1 / 4 : ℝ) * ‖z₁ - z₂‖ := by
          rw [hexp_mul, mul_one]; exact mul_le_mul_of_nonneg_right hfrac (norm_nonneg _)
  let zStar := hΨ_contr.fixedPoint Ψ
  have hzStar : Ψ zStar = zStar := hΨ_contr.fixedPoint_isFixedPt
  let y : ℝ → Fin m → ℝ := uOf zStar
  have hy0 : y 0 = y₀ := by funext i; simp [y, uOf]
  have hv_eq : ∀ s : ℝ, vOf zStar s = y (Set.projIcc 0 b hb.le s) := fun s ↦ by
    funext i
    let p := Set.projIcc 0 b hb.le s
    have happ : zStar p i = Real.exp (-lam * (p : ℝ)) * y (p : ℝ) i := by rw [← hzStar]; rfl
    dsimp only [vOf]
    rw [Pi.smul_apply, smul_eq_mul, happ, ← mul_assoc, ← Real.exp_add,
      show lam * (p : ℝ) + -lam * (p : ℝ) = 0 by ring, Real.exp_zero, one_mul]
  refine ⟨y, hy0, fun t ht i ↦ ?_, fun t i ↦ by rw [← hv_eq t]; exact huOf_deriv zStar t i,
    fun w hw0 hw_deriv ↦ ?_⟩
  · dsimp only [y, uOf]
    have hcongr : ∫ s in (0 : ℝ)..t, G (vOf zStar s) i = ∫ _ in (0 : ℝ)..t, G y₀ i :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_ge ht] at hs
        rw [hv_eq s, Set.projIcc_of_le_left hb.le hs.2, Subtype.coe_mk, hy0]
    rw [hcongr, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  · have hw_cont : ContinuousOn w (Icc 0 b) := continuousOn_pi.mpr fun i s hs ↦
      (hw_deriv s hs i).continuousAt.continuousWithinAt
    let zw : X := mkX w hw_cont
    have hzw_fix : Ψ zw = zw := by
      ext t i
      change Real.exp (-lam * (t : ℝ)) * (y₀ i + ∫ s in (0 : ℝ)..(t : ℝ), G (vOf zw s) i) =
        Real.exp (-lam * (t : ℝ)) * w (t : ℝ) i
      congr 1
      have hint_eq : ∫ s in (0 : ℝ)..(t : ℝ), G (vOf zw s) i =
          ∫ s in (0 : ℝ)..(t : ℝ), G (w s) i := by
        refine intervalIntegral.integral_congr (g := fun s ↦ G (w s) i) fun s hs ↦ ?_
        rw [uIcc_of_le t.2.1] at hs
        have hvw : vOf zw s = w s := by
          funext j
          have hp : Set.projIcc 0 b hb.le s = ⟨s, ⟨hs.1, hs.2.trans t.2.2⟩⟩ :=
            Set.projIcc_of_mem hb.le ⟨hs.1, hs.2.trans t.2.2⟩
          have hcoe : ((⟨s, ⟨hs.1, hs.2.trans t.2.2⟩⟩ : Icc 0 b) : ℝ) = s := rfl
          have hzw_app : zw ⟨s, ⟨hs.1, hs.2.trans t.2.2⟩⟩ j = Real.exp (-lam * s) * w s j := rfl
          dsimp only [vOf]
          rw [hp, Pi.smul_apply, smul_eq_mul, hzw_app, hcoe, ← mul_assoc, ← Real.exp_add,
            show lam * s + -lam * s = 0 by ring, Real.exp_zero, one_mul]
        rw [hvw]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s ↦ w s i)
        (fun s hs ↦ by rw [uIcc_of_le t.2.1] at hs; exact hw_deriv s ⟨hs.1, hs.2.trans t.2.2⟩ i)
        ((((hG_cont i).comp_continuousOn hw_cont).mono
          (Icc_subset_Icc_right t.2.2)).intervalIntegrable_of_Icc t.2.1)
      rw [hint_eq]
      change y₀ i + ∫ s in (0 : ℝ)..(t : ℝ), ((fun y ↦ G y i) ∘ w) s = w (t : ℝ) i
      rw [hftc, hw0, add_sub_cancel]
    intro t ht
    funext i
    have h2 := congrFun (DFunLike.congr_fun (hΨ_contr.fixedPoint_unique hzw_fix) ⟨t, ht⟩) i
    change Real.exp (-lam * t) * w t i = zStar ⟨t, ht⟩ i at h2
    have h3 : zStar ⟨t, ht⟩ i = Real.exp (-lam * t) * y t i := by rw [← hzStar]; rfl
    exact mul_left_cancel₀ (Real.exp_pos _).ne' (h2.trans h3)

private lemma exists_global_nonneg_ode {m : ℕ} (F : (Fin m → ℝ) → Fin m → ℝ)
    {Λ η_min : ℝ} (hΛ : 0 ≤ Λ) (hη : 0 < η_min)
    (hLocLip : ∀ K : ℝ, 0 ≤ K → ∃ L : ℝ, 0 ≤ L ∧
      ∀ u v : Fin m → ℝ, (∀ j, u j ∈ Icc 0 K) → (∀ j, v j ∈ Icc 0 K) →
        ∀ i : Fin m, |F u i - F v i| ≤ L * ∑ j : Fin m, |u j - v j|)
    (hQuasiPos : ∀ u : Fin m → ℝ, (∀ j, 0 ≤ u j) → ∀ i : Fin m, u i = 0 → 0 ≤ F u i)
    (hMass : ∀ u : Fin m → ℝ, (∀ j, 0 ≤ u j) → ∑ i : Fin m, F u i ≤ Λ - η_min * ∑ i : Fin m, u i)
    (y₀ : Fin m → ℝ) (hy₀ : ∀ i : Fin m, 0 ≤ y₀ i) :
    ∃ y : ℝ → Fin m → ℝ, y 0 = y₀ ∧ (∀ i : Fin m, Continuous (fun t ↦ y t i)) ∧
      (∀ i : Fin m, ContinuousOn (fun t ↦ F (y t) i) (Ici 0)) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ i : Fin m, 0 ≤ y t i) ∧
      ∀ t : ℝ, 0 ≤ t → ∀ i : Fin m, HasDerivAt (fun s ↦ y s i) (F (y t) i) t := by
  let M : ℝ := Λ / η_min + ∑ i : Fin m, y₀ i + 1 / 2
  let K : ℝ := M + 1 / 2
  have hsum_y₀ : 0 ≤ ∑ i : Fin m, y₀ i := Finset.sum_nonneg fun i _ ↦ hy₀ i
  have hK_pos : 0 < K := by dsimp only [K, M]; positivity
  obtain ⟨L, hL, hFLip⟩ := hLocLip K hK_pos.le
  let cl : (Fin m → ℝ) → Fin m → ℝ := fun z j ↦ max 0 (min K (z j))
  let G : (Fin m → ℝ) → Fin m → ℝ := fun z i ↦ F (cl z) i - η_min * max 0 (z i - K)
  have hGLip : ∀ (u v : Fin m → ℝ) (i : Fin m),
      |G u i - G v i| ≤ (L + η_min) * ∑ j : Fin m, |u j - v j| := fun u v i ↦ by
    have hcl_bd : ∀ z j, cl z j ∈ Icc 0 K := fun z j ↦
      ⟨le_max_left _ _, max_le hK_pos.le (min_le_left _ _)⟩
    have hcl_lip : ∀ j, |cl u j - cl v j| ≤ |u j - v j| := fun j ↦ by
      dsimp only [cl]
      rw [max_comm 0, max_comm 0]
      refine (abs_max_sub_max_le_abs _ _ 0).trans ?_
      rw [abs_sub_comm, show min K (v j) - min K (u j) = max (-u j) (-K) - max (-v j) (-K) by
        rw [max_comm (-u j), max_comm (-v j), max_neg_neg, max_neg_neg]; ring]
      simpa only [sub_neg_eq_add, neg_add_eq_sub, abs_sub_comm] using
        abs_max_sub_max_le_abs (-u j) (-v j) (-K)
    have h1 : |F (cl u) i - F (cl v) i| ≤ L * ∑ j : Fin m, |u j - v j| :=
      (hFLip (cl u) (cl v) (hcl_bd u) (hcl_bd v) i).trans
        (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hcl_lip j) hL)
    have h2_0 : |max (u i - K) 0 - max (v i - K) 0| ≤ |u i - v i| := by
      simpa only [sub_sub_sub_cancel_right] using abs_max_sub_max_le_abs (u i - K) (v i - K) 0
    have h2 : |max 0 (u i - K) - max 0 (v i - K)| ≤ ∑ j : Fin m, |u j - v j| := by
      rw [max_comm (0 : ℝ) (u i - K), max_comm (0 : ℝ) (v i - K)]
      exact h2_0.trans (Finset.single_le_sum (f := fun k ↦ |u k - v k|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i))
    have hdiff : G u i - G v i =
        (F (cl u) i - F (cl v) i) - η_min * (max 0 (u i - K) - max 0 (v i - K)) := by
      dsimp only [G]; ring
    rw [hdiff, add_mul]
    exact (abs_sub _ _).trans (by
      rw [abs_mul, abs_of_pos hη]
      exact add_le_add h1 (mul_le_mul_of_nonneg_left h2 hη.le))
  choose yn hyn0 hyn_neg hyn_deriv hyn_uniq using
    fun n : ℕ ↦ existsUnique_ode_Icc_of_lipschitz (b := (n : ℝ) + 1) (by positivity)
      (by positivity) G hGLip y₀
  have hcompat : ∀ {n k : ℕ}, n ≤ k → EqOn (yn k) (yn n) (Icc 0 ((n : ℝ) + 1)) :=
    fun {n k} hnk ↦ hyn_uniq n (yn k) (hyn0 k) fun t ht i ↦ by
      have hd := hyn_deriv k t i
      rwa [Set.projIcc_of_mem (by positivity)
        ⟨ht.1, ht.2.trans (by exact_mod_cast Nat.add_le_add_right hnk 1)⟩, Subtype.coe_mk] at hd
  let y : ℝ → Fin m → ℝ := fun t i ↦ if 0 ≤ t then yn ⌈t⌉₊ t i else yn 0 t i
  have hy_eq_yn : ∀ (N : ℕ) (s : ℝ), s ≤ (N : ℝ) + 1 → y s = yn N s := fun N s hs ↦ by
    funext i; dsimp only [y]
    split_ifs with hs0
    · rcases le_or_gt ⌈s⌉₊ N with hle | hgt
      · exact (congrFun (hcompat hle ⟨hs0, (Nat.le_ceil s).trans (by linarith)⟩) i).symm
      · exact congrFun (hcompat (le_of_lt hgt) ⟨hs0, hs⟩) i
    · push Not at hs0; rw [hyn_neg 0 s hs0.le i, hyn_neg N s hs0.le i]
  have hy0_eq : y 0 = y₀ := (hy_eq_yn 0 0 (by norm_num)).trans (hyn0 0)
  have hy_deriv_all : ∀ (t : ℝ) (i : Fin m), HasDerivAt (fun s ↦ y s i)
      (G (yn ⌈max 0 t⌉₊ (Set.projIcc 0 ((⌈max 0 t⌉₊ : ℝ) + 1) (by positivity) t)) i) t :=
    fun t i ↦ (hyn_deriv ⌈max 0 t⌉₊ t i).congr_of_eventuallyEq <| by
      filter_upwards [Iio_mem_nhds ((le_max_right 0 t).trans_lt
        ((Nat.le_ceil _).trans_lt (lt_add_one _)))] with s hs
      exact congrFun (hy_eq_yn ⌈max 0 t⌉₊ s (le_of_lt hs)) i
  have hy_cont : ∀ i : Fin m, Continuous (fun t ↦ y t i) := fun i ↦
    continuous_iff_continuousAt.mpr fun t ↦ (hy_deriv_all t i).continuousAt
  have hy_deriv_G : ∀ t : ℝ, 0 ≤ t → ∀ i : Fin m, HasDerivAt (fun s ↦ y s i) (G (y t) i) t :=
    fun t ht i ↦ by
      have ht_mem : t ∈ Icc (0 : ℝ) ((⌈max 0 t⌉₊ : ℝ) + 1) :=
        ⟨ht, (le_max_right 0 t).trans ((Nat.le_ceil _).trans (by linarith))⟩
      have hd := hy_deriv_all t i
      rwa [Set.projIcc_of_mem (by positivity) ht_mem, Subtype.coe_mk,
        ← hy_eq_yn ⌈max 0 t⌉₊ t ht_mem.2] at hd
  have hy_nn : ∀ t : ℝ, 0 ≤ t → ∀ i : Fin m, 0 ≤ y t i := fun t ht i ↦ by
    refine nonneg_of_hasDerivAt_nonneg_of_neg (hy_cont i) (by rw [hy0_eq]; exact hy₀ i)
      (fun s hs ↦ hy_deriv_G s hs.1 i) (fun s _ hneg ↦ ?_) t ⟨ht, le_rfl⟩
    dsimp only [G]
    rw [max_eq_left (by linarith : y s i - K ≤ 0), mul_zero, sub_zero]
    exact hQuasiPos (cl (y s)) (fun j ↦ le_max_left _ _) i (by
      dsimp only [cl]; rw [min_eq_right (hneg.le.trans hK_pos.le), max_eq_left hneg.le])
  have hy_sum_le : ∀ t : ℝ, 0 ≤ t → ∑ i : Fin m, y t i ≤ M := fun t ht ↦ by
    have hcont_sub : Continuous (fun s ↦ M - ∑ i : Fin m, y s i) :=
      continuous_const.sub ((continuous_list_sum (List.finRange m) fun i _ ↦ hy_cont i).congr
        fun s ↦ (Fin.sum_univ_def (y s)).symm)
    have h0_nn : 0 ≤ M - ∑ i : Fin m, y 0 i := by
      rw [hy0_eq]; dsimp only [M]; have : 0 ≤ Λ / η_min := div_nonneg hΛ hη.le; linarith
    have hsub := nonneg_of_hasDerivAt_nonneg_of_neg hcont_sub h0_nn (fun s hs ↦ by
        rw [show (fun s ↦ M - ∑ i : Fin m, y s i) =
            (fun _ : ℝ ↦ M) - ∑ i : Fin m, fun s ↦ y s i from
          funext fun _ ↦ by simp [Finset.sum_apply]]
        exact ((hasDerivAt_const s M).sub (HasDerivAt.sum (u := (Finset.univ : Finset (Fin m)))
          fun i _ ↦ hy_deriv_G s hs.1 i)).congr_deriv (zero_sub _))
      (fun s hs hneg ↦ ?_) t ⟨ht, le_rfl⟩
    · linarith
    · have hsum_gt : Λ / η_min < ∑ i : Fin m, y s i := by dsimp only [M] at hneg; linarith
      have hsplit : ∀ j : Fin m, cl (y s) j + max 0 (y s j - K) = y s j := fun j ↦ by
        dsimp only [cl]; rw [max_eq_right (le_min hK_pos.le (hy_nn s hs.1 j))]
        rcases le_or_gt (y s j) K with hle | hgt
        · rw [min_eq_right hle, max_eq_left (by linarith), add_zero]
        · rw [min_eq_left hgt.le, max_eq_right (by linarith)]; ring
      have hsum_G : ∑ i : Fin m, G (y s) i =
          ∑ i : Fin m, F (cl (y s)) i - η_min * ∑ i : Fin m, max 0 (y s i - K) := by
        dsimp only [G]; rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hsum_sp : ∑ i : Fin m, cl (y s) i + ∑ i : Fin m, max 0 (y s i - K) =
          ∑ i : Fin m, y s i := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ hsplit j
      have hΛ_lt : Λ < η_min * ∑ i : Fin m, y s i := by
        rw [mul_comm]; exact (div_lt_iff₀ hη).mp hsum_gt
      linarith [hMass (cl (y s)) (fun j ↦ le_max_left _ _), congrArg (η_min * ·) hsum_sp]
  have hG_eq_F : ∀ t : ℝ, 0 ≤ t → G (y t) = F (y t) := fun t ht ↦ by
    have hle_K : ∀ j : Fin m, y t j ≤ K := fun j ↦ by
      have hj := Finset.single_le_sum (fun k _ ↦ hy_nn t ht k) (Finset.mem_univ j)
      have hsum := hy_sum_le t ht; dsimp only [K]; linarith
    have hcl_eq : cl (y t) = y t := funext fun j ↦ by
      dsimp only [cl]; rw [min_eq_right (hle_K j), max_eq_right (hy_nn t ht j)]
    funext i; dsimp only [G]; rw [hcl_eq, max_eq_left (by linarith [hle_K i]), mul_zero, sub_zero]
  have hG_cont := continuous_of_lipschitz_sum (by positivity) hGLip
  exact ⟨y, hy0_eq, hy_cont, fun i ↦ (((hG_cont i).comp (continuous_pi hy_cont)).continuousOn).congr
    fun t ht ↦ congrFun (hG_eq_F t ht).symm i, hy_nn,
    fun t ht i ↦ by rw [← hG_eq_F t ht]; exact hy_deriv_G t ht i⟩

private lemma abs_mul_le_of_le {c x A S : ℝ} (hc : 0 ≤ c) (hx : |x| ≤ A * S) :
    |c * x| ≤ (c * A) * S := by
  rw [abs_mul, abs_of_nonneg hc, mul_assoc]; exact mul_le_mul_of_nonneg_left hx hc

private lemma abs_sub_le_mul {A₁ A₂ S C t₁ t₂ : ℝ} (h1 : |t₁| ≤ A₁ * S) (h2 : |t₂| ≤ A₂ * S)
    (hS : 0 ≤ S) (hC : A₁ + A₂ ≤ C) : |t₁ - t₂| ≤ C * S :=
  (abs_sub t₁ t₂).trans ((add_le_add h1 h2).trans (by
    rw [← add_mul]; exact mul_le_mul_of_nonneg_right hC hS))

private lemma abs_add_sub_le_mul {A₁ A₂ A₃ S C t₁ t₂ t₃ : ℝ}
    (h1 : |t₁| ≤ A₁ * S) (h2 : |t₂| ≤ A₂ * S) (h3 : |t₃| ≤ A₃ * S)
    (hS : 0 ≤ S) (hC : A₁ + A₂ + A₃ ≤ C) : |t₁ + t₂ - t₃| ≤ C * S :=
  ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
    ((add_le_add (add_le_add h1 h2) h3).trans (by
      rw [← add_mul, ← add_mul]; exact mul_le_mul_of_nonneg_right hC hS))

private lemma coord_abs_le_sum {m : ℕ} (u v : Fin m → ℝ) (j : Fin m) :
    |u j - v j| ≤ 1 * ∑ k : Fin m, |u k - v k| := by
  rw [one_mul]
  exact Finset.single_le_sum (f := fun k ↦ |u k - v k|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)

private lemma abs_prod_sub_le {m : ℕ} {K β : ℝ} (hK : 0 ≤ K) (hβ : 0 ≤ β) {u v : Fin m → ℝ}
    (hu : ∀ j, u j ∈ Icc 0 K) (hv : ∀ j, v j ∈ Icc 0 K) (i j : Fin m) :
    |β * (u i * u j - v i * v j)| ≤ (β * (2 * K)) * ∑ k : Fin m, |u k - v k| := by
  refine abs_mul_le_of_le hβ ?_
  calc |u i * u j - v i * v j| = |(u i - v i) * u j + v i * (u j - v j)| := by ring_nf
    _ ≤ |u j| * |u i - v i| + |v i| * |u j - v j| :=
        (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, mul_comm |u i - v i|])
    _ ≤ K * ∑ k, |u k - v k| + K * ∑ k, |u k - v k| := add_le_add
        (mul_le_mul ((abs_of_nonneg (hu j).1).trans_le (hu j).2)
          (by simpa using coord_abs_le_sum u v i) (abs_nonneg _) hK)
        (mul_le_mul ((abs_of_nonneg (hv i).1).trans_le (hv i).2)
          (by simpa using coord_abs_le_sum u v j) (abs_nonneg _) hK)
    _ = 2 * K * ∑ k, |u k - v k| := by ring

/-- Global non-negative `C¹` ODE solution on `[0, ∞)` for the 4-compartment SCHR reaction. -/
theorem exists_global_schr_ode (r : EpidemicRates) (y₀ : Fin 4 → ℝ)
    (hy₀ : ∀ i : Fin 4, 0 ≤ y₀ i) :
    ∃ y : ℝ → Fin 4 → ℝ, y 0 = y₀ ∧ (∀ i : Fin 4, Continuous (fun t ↦ y t i)) ∧
      (∀ i : Fin 4, ContinuousOn (fun t ↦ schrReaction r (y t) i) (Ici 0)) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ i : Fin 4, 0 ≤ y t i) ∧
      ∀ t : ℝ, 0 ≤ t → ∀ i : Fin 4, HasDerivAt (fun s ↦ y s i) (schrReaction r (y t) i) t := by
  let η_min : ℝ := Finset.univ.inf' Finset.univ_nonempty (schrDeathRate r)
  have hη_pos : 0 < η_min :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ schrDeathRate_pos r i
  refine exists_global_nonneg_ode (schrReaction r) r.Λ_pos.le hη_pos (fun K hK ↦ ?_)
    (fun u hu i hi0 ↦ ?_) (fun u hu ↦ ?_) y₀ hy₀
  · let C_lip : ℝ := 2 * r.β * K + r.η₁ + r.η₂ + r.σ + r.γ₁ + r.η₃ + r.γ₂ + r.η₄
    have hβ := r.β_pos; have hη₁ := r.η₁_pos; have hη₂ := r.η₂_pos; have hσ := r.σ_pos
    have hγ₁ := r.γ₁_pos; have hη₃ := r.η₃_pos; have hγ₂ := r.γ₂_pos; have hη₄ := r.η₄_pos
    have hβK : 0 ≤ 2 * r.β * K := by positivity
    have hC_pos : 0 ≤ C_lip := by dsimp only [C_lip]; positivity
    refine ⟨C_lip, hC_pos, fun u v hu hv i ↦ ?_⟩
    have hS : 0 ≤ ∑ j : Fin 4, |u j - v j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hj := coord_abs_le_sum u v
    have hβp := abs_prod_sub_le hK hβ.le hu hv 0 1
    fin_cases i <;> dsimp only
    · rw [Fin.zero_eta, show schrReaction r u 0 - schrReaction r v 0 =
          -(r.β * (u 0 * u 1 - v 0 * v 1) + r.η₁ * (u 0 - v 0)) by simp; ring, abs_neg]
      have hC_ge : r.β * (2 * K) + r.η₁ * 1 ≤ C_lip := by dsimp only [C_lip]; linarith
      refine (abs_add_le _ _).trans ((add_le_add hβp (abs_mul_le_of_le hη₁.le (hj 0))).trans ?_)
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right hC_ge hS
    · rw [Fin.mk_one, show schrReaction r u 1 - schrReaction r v 1 =
          r.β * (u 0 * u 1 - v 0 * v 1) - (r.η₂ + r.σ + r.γ₁) * (u 1 - v 1) by simp; ring]
      exact abs_sub_le_mul hβp (abs_mul_le_of_le (by positivity) (hj 1)) hS
        (by dsimp only [C_lip]; linarith)
    · change |schrReaction r u 2 - schrReaction r v 2| ≤ C_lip * ∑ j, |u j - v j|
      rw [show schrReaction r u 2 - schrReaction r v 2 =
          r.σ * (u 1 - v 1) - (r.η₃ + r.γ₂) * (u 2 - v 2) by simp; ring]
      exact abs_sub_le_mul (abs_mul_le_of_le hσ.le (hj 1))
        (abs_mul_le_of_le (by positivity) (hj 2)) hS (by dsimp only [C_lip]; linarith)
    · change |schrReaction r u 3 - schrReaction r v 3| ≤ C_lip * ∑ j, |u j - v j|
      rw [show schrReaction r u 3 - schrReaction r v 3 =
          r.γ₁ * (u 1 - v 1) + r.γ₂ * (u 2 - v 2) - r.η₄ * (u 3 - v 3) by simp; ring]
      exact abs_add_sub_le_mul (abs_mul_le_of_le hγ₁.le (hj 1))
        (abs_mul_le_of_le hγ₂.le (hj 2)) (abs_mul_le_of_le hη₄.le (hj 3)) hS
        (by dsimp only [C_lip]; linarith)
  · have hΛ := r.Λ_pos; have hσ := r.σ_pos; have hγ₁ := r.γ₁_pos; have hγ₂ := r.γ₂_pos
    fin_cases i <;> dsimp only at hi0 ⊢
    · rw [Fin.zero_eta, schrReaction_zero, show u 0 = 0 from hi0]; linarith
    · rw [Fin.mk_one, schrReaction_one, show u 1 = 0 from hi0]; simp
    · change 0 ≤ schrReaction r u 2
      rw [schrReaction_two, show u 2 = 0 from hi0]; nlinarith [hu 1]
    · change 0 ≤ schrReaction r u 3
      rw [schrReaction_three, show u 3 = 0 from hi0]; nlinarith [hu 1, hu 2]
  · rw [sum_schrReaction, Finset.mul_sum]
    linarith [Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ mul_le_mul_of_nonneg_right
      (Finset.inf'_le (schrDeathRate r) (Finset.mem_univ i)) (hu i)]

/-- Global non-negative `C¹` ODE solution on `[0, ∞)` for the extended 6-compartment reaction. -/
theorem exists_global_extSchr_ode (r : ExtEpidemicRates) (y₀ : Fin 6 → ℝ)
    (hy₀ : ∀ i : Fin 6, 0 ≤ y₀ i) :
    ∃ y : ℝ → Fin 6 → ℝ, y 0 = y₀ ∧ (∀ i : Fin 6, Continuous (fun t ↦ y t i)) ∧
      (∀ i : Fin 6, ContinuousOn (fun t ↦ extSchrReaction r (y t) i) (Ici 0)) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ i : Fin 6, 0 ≤ y t i) ∧
      ∀ t : ℝ, 0 ≤ t → ∀ i : Fin 6, HasDerivAt (fun s ↦ y s i) (extSchrReaction r (y t) i) t := by
  let η_min : ℝ := Finset.univ.inf' Finset.univ_nonempty (extSchrDeathRate r)
  have hη_pos : 0 < η_min :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ extSchrDeathRate_pos r i
  refine exists_global_nonneg_ode (extSchrReaction r) r.Λ_pos.le hη_pos (fun K hK ↦ ?_)
    (fun u hu i hi0 ↦ ?_) (fun u hu ↦ ?_) y₀ hy₀
  · let C_lip : ℝ := 2 * r.β * K + r.η₁ + r.η₂ + r.σ + r.γ₁ + r.μ₁ + r.μ₂ + r.η₅ + r.γ₃ +
      r.η₃ + r.γ₂ + r.κ₁ + r.κ₂ + r.η₆ + r.γ₄ + r.η₄
    have h1 := r.β_pos; have h2 := r.η₁_pos; have h3 := r.η₂_pos; have h4 := r.σ_pos
    have h5 := r.γ₁_pos; have h6 := r.μ₁_pos; have h7 := r.μ₂_pos; have h8 := r.η₅_pos
    have h9 := r.γ₃_pos; have h10 := r.η₃_pos; have h11 := r.γ₂_pos; have h12 := r.κ₁_pos
    have h13 := r.κ₂_pos; have h14 := r.η₆_pos; have h15 := r.γ₄_pos; have h16 := r.η₄_pos
    have hβK : 0 ≤ 2 * r.β * K := by positivity
    have hC_pos : 0 ≤ C_lip := by dsimp only [C_lip]; positivity
    refine ⟨C_lip, hC_pos, fun u v hu hv i ↦ ?_⟩
    have hS : 0 ≤ ∑ j : Fin 6, |u j - v j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hj := coord_abs_le_sum u v
    have hβp := abs_prod_sub_le hK h1.le hu hv 0 1
    fin_cases i <;> dsimp only
    · rw [Fin.zero_eta, show extSchrReaction r u 0 - extSchrReaction r v 0 =
          -(r.β * (u 0 * u 1 - v 0 * v 1) + r.η₁ * (u 0 - v 0)) by simp; ring, abs_neg]
      have hC_ge : r.β * (2 * K) + r.η₁ * 1 ≤ C_lip := by dsimp only [C_lip]; linarith
      refine (abs_add_le _ _).trans ((add_le_add hβp (abs_mul_le_of_le h2.le (hj 0))).trans ?_)
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right hC_ge hS
    · rw [Fin.mk_one, show extSchrReaction r u 1 - extSchrReaction r v 1 =
          r.β * (u 0 * u 1 - v 0 * v 1) + r.μ₂ * (u 2 - v 2) -
            (r.η₂ + r.σ + r.γ₁ + r.μ₁) * (u 1 - v 1) by simp; ring]
      exact abs_add_sub_le_mul hβp (abs_mul_le_of_le h7.le (hj 2))
        (abs_mul_le_of_le (by positivity) (hj 1)) hS (by dsimp only [C_lip]; linarith)
    · change |extSchrReaction r u 2 - extSchrReaction r v 2| ≤ C_lip * ∑ j, |u j - v j|
      rw [show extSchrReaction r u 2 - extSchrReaction r v 2 =
          r.μ₁ * (u 1 - v 1) - (r.η₅ + r.γ₃ + r.μ₂) * (u 2 - v 2) by simp; ring]
      exact abs_sub_le_mul (abs_mul_le_of_le h6.le (hj 1))
        (abs_mul_le_of_le (by positivity) (hj 2)) hS (by dsimp only [C_lip]; linarith)
    · change |extSchrReaction r u 3 - extSchrReaction r v 3| ≤ C_lip * ∑ j, |u j - v j|
      rw [show extSchrReaction r u 3 - extSchrReaction r v 3 =
          r.σ * (u 1 - v 1) + r.κ₂ * (u 4 - v 4) -
            (r.η₃ + r.γ₂ + r.κ₁) * (u 3 - v 3) by simp; ring]
      exact abs_add_sub_le_mul (abs_mul_le_of_le h4.le (hj 1)) (abs_mul_le_of_le h13.le (hj 4))
        (abs_mul_le_of_le (by positivity) (hj 3)) hS (by dsimp only [C_lip]; linarith)
    · change |extSchrReaction r u 4 - extSchrReaction r v 4| ≤ C_lip * ∑ j, |u j - v j|
      rw [show extSchrReaction r u 4 - extSchrReaction r v 4 =
          r.κ₁ * (u 3 - v 3) - (r.η₆ + r.γ₄ + r.κ₂) * (u 4 - v 4) by simp; ring]
      exact abs_sub_le_mul (abs_mul_le_of_le h12.le (hj 3))
        (abs_mul_le_of_le (by positivity) (hj 4)) hS (by dsimp only [C_lip]; linarith)
    · change |extSchrReaction r u 5 - extSchrReaction r v 5| ≤ C_lip * ∑ j, |u j - v j|
      rw [show extSchrReaction r u 5 - extSchrReaction r v 5 =
          (r.γ₁ * (u 1 - v 1) + r.γ₂ * (u 3 - v 3)) +
            (r.γ₃ * (u 2 - v 2) + r.γ₄ * (u 4 - v 4)) - r.η₄ * (u 5 - v 5) by simp; ring]
      have hA : |r.γ₁ * (u 1 - v 1) + r.γ₂ * (u 3 - v 3)| ≤
          (r.γ₁ * 1 + r.γ₂ * 1) * ∑ k : Fin 6, |u k - v k| := by
        rw [add_mul]; exact (abs_add_le _ _).trans
          (add_le_add (abs_mul_le_of_le h5.le (hj 1)) (abs_mul_le_of_le h11.le (hj 3)))
      have hB : |r.γ₃ * (u 2 - v 2) + r.γ₄ * (u 4 - v 4)| ≤
          (r.γ₃ * 1 + r.γ₄ * 1) * ∑ k : Fin 6, |u k - v k| := by
        rw [add_mul]; exact (abs_add_le _ _).trans
          (add_le_add (abs_mul_le_of_le h9.le (hj 2)) (abs_mul_le_of_le h15.le (hj 4)))
      exact abs_add_sub_le_mul hA hB (abs_mul_le_of_le h16.le (hj 5)) hS
        (by dsimp only [C_lip]; linarith)
  · have hΛ := r.Λ_pos; have hσ := r.σ_pos; have hγ₁ := r.γ₁_pos; have hγ₂ := r.γ₂_pos
    have hγ₃ := r.γ₃_pos; have hγ₄ := r.γ₄_pos; have hμ₁ := r.μ₁_pos; have hμ₂ := r.μ₂_pos
    have hκ₁ := r.κ₁_pos; have hκ₂ := r.κ₂_pos
    fin_cases i <;> dsimp only at hi0 ⊢
    · rw [Fin.zero_eta, extSchrReaction_zero, show u 0 = 0 from hi0]; linarith
    · rw [Fin.mk_one, extSchrReaction_one, show u 1 = 0 from hi0]; nlinarith [hu 2]
    · change 0 ≤ extSchrReaction r u 2
      rw [extSchrReaction_two, show u 2 = 0 from hi0]; nlinarith [hu 1]
    · change 0 ≤ extSchrReaction r u 3
      rw [extSchrReaction_three, show u 3 = 0 from hi0]; nlinarith [hu 1, hu 4]
    · change 0 ≤ extSchrReaction r u 4
      rw [extSchrReaction_four, show u 4 = 0 from hi0]; nlinarith [hu 3]
    · change 0 ≤ extSchrReaction r u 5
      rw [extSchrReaction_five, show u 5 = 0 from hi0]
      nlinarith [hu 1, hu 2, hu 3, hu 4]
  · rw [sum_extSchrReaction, Finset.mul_sum]
    linarith [Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ mul_le_mul_of_nonneg_right
      (Finset.inf'_le (extSchrDeathRate r) (Finset.mem_univ i)) (hu i)]

/-- Positive Lebesgue measure of a smooth connected bounded planar domain `𝒰 ⊂ ℝ²`. -/
theorem volume_real_pos_of_smoothConnected {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (h𝒰 : IsSmoothConnectedDomain (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))) :
    0 < volume.real (𝒰 : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [Measure.real]; exact ENNReal.toReal_pos h𝒰.measure_pos.ne' h𝒰.measure_lt_top.ne

private lemma norm_lpConst_two_eq {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (h𝒰 : IsSmoothConnectedDomain (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))) (c : ℝ) :
    let _ : IsFiniteMeasure (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))) :=
      isFiniteMeasure_restrict_of_isBounded h𝒰.isBounded
    ‖Lp.const 2 (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))) c‖ =
      Real.sqrt (volume.real (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))) * |c| := by
  let _ : IsFiniteMeasure (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))) :=
    isFiniteMeasure_restrict_of_isBounded h𝒰.isBounded
  let μ := volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))
  have : NeZero μ := ⟨fun h ↦ h𝒰.measure_pos.ne' (by simpa [μ, Measure.restrict_eq_zero] using h)⟩
  change ‖Lp.const 2 μ c‖ = Real.sqrt (volume.real (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))) * |c|
  rw [Lp.norm_const 2 μ c (by norm_num), ENNReal.toReal_ofNat, Real.norm_eq_abs,
    Measure.real, Measure.restrict_apply_univ, ← Measure.real, Real.sqrt_eq_rpow]
  ring

private lemma wkpConst_sub_eq {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (hBdd : Bornology.IsBounded (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))) (a b : ℝ) :
    wkpConst hBdd 2 a - wkpConst hBdd 2 b = wkpConst hBdd 2 (a - b) := by
  refine Wkp.ext 2 (Lp.ext ?_)
  rw [show Wkp.value 2 (wkpConst hBdd 2 a - wkpConst hBdd 2 b) =
      Wkp.value 2 (wkpConst hBdd 2 a) - Wkp.value 2 (wkpConst hBdd 2 b) by
    rw [← Wkp.valueL_apply, map_sub, Wkp.valueL_apply, Wkp.valueL_apply]]
  filter_upwards [Lp.coeFn_sub (Wkp.value 2 (wkpConst hBdd 2 a)) (Wkp.value 2 (wkpConst hBdd 2 b)),
    wkpConst_value_ae hBdd 2 a, wkpConst_value_ae hBdd 2 b, wkpConst_value_ae hBdd 2 (a - b)]
    with x hx ha hb hab
  rw [hx, Pi.sub_apply, ha, hb, hab]

private lemma exists_wkpConst_nonneg_l2_lt {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (h𝒰 : IsSmoothConnectedDomain (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
    {m : ℕ} (y₀ eqPt : Fin m → ℝ) {δ : ℝ} (hδ : 0 < δ) (hy₀_nn : ∀ i : Fin m, 0 ≤ y₀ i)
    (hsum : ∑ i : Fin m, |y₀ i - eqPt i| =
      δ / (2 * Real.sqrt (volume.real (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))))) :
    let ψ₀ : Fin m → Wkp volume 𝒰 2 2 := fun i ↦ wkpConst h𝒰.isBounded 2 (y₀ i)
    (∀ i : Fin m, 0 ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
      (Wkp.value 2 (ψ₀ i) : EuclideanSpace ℝ (Fin 2) → ℝ)) ∧
    l2EquilibriumDist 𝒰 h𝒰.isBounded m (fun i ↦ Wkp.value 2 (ψ₀ i)) eqPt < δ := by
  let _ : IsFiniteMeasure (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))) :=
    isFiniteMeasure_restrict_of_isBounded h𝒰.isBounded
  let μ := volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))
  have hsqrt_pos : 0 < Real.sqrt (volume.real (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))) :=
    Real.sqrt_pos.mpr (volume_real_pos_of_smoothConnected h𝒰)
  refine ⟨fun i ↦ (wkpConst_value_ae h𝒰.isBounded 2 (y₀ i)).mono fun _ hx ↦ by
      rw [hx]; exact hy₀_nn i, ?_⟩
  have hterm : ∀ i : Fin m,
      ‖Wkp.value 2 (wkpConst h𝒰.isBounded 2 (y₀ i)) - Lp.const 2 μ (eqPt i)‖ =
        Real.sqrt (volume.real (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))) * |y₀ i - eqPt i| := fun i ↦ by
    have hval : Wkp.value 2 (wkpConst h𝒰.isBounded 2 (y₀ i)) - Lp.const 2 μ (eqPt i) =
        Lp.const 2 μ (y₀ i - eqPt i) := by
      refine Lp.ext ?_
      filter_upwards [Lp.coeFn_sub (Wkp.value 2 (wkpConst h𝒰.isBounded 2 (y₀ i)))
          (Lp.const 2 μ (eqPt i)), wkpConst_value_ae h𝒰.isBounded 2 (y₀ i),
        Lp.coeFn_const 2 μ (eqPt i), Lp.coeFn_const 2 μ (y₀ i - eqPt i)]
        with x hsub hw he hye
      rw [hsub, Pi.sub_apply, hw, he, hye]; rfl
    rw [hval, norm_lpConst_two_eq h𝒰 (y₀ i - eqPt i)]
  have hle : l2EquilibriumDist 𝒰 h𝒰.isBounded m
        (fun i ↦ Wkp.value 2 (wkpConst h𝒰.isBounded 2 (y₀ i))) eqPt ≤
      Real.sqrt (volume.real (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))) *
        ∑ i : Fin m, |y₀ i - eqPt i| := by
    rw [l2EquilibriumDist_def,
      Real.sqrt_le_left (mul_nonneg hsqrt_pos.le (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)),
      Finset.mul_sum]
    exact (Finset.sum_congr rfl fun i _ ↦ by rw [hterm i]).trans_le
      (Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ mul_nonneg hsqrt_pos.le (abs_nonneg _))
  calc l2EquilibriumDist 𝒰 h𝒰.isBounded m
        (fun i ↦ Wkp.value 2 (wkpConst h𝒰.isBounded 2 (y₀ i))) eqPt
      ≤ Real.sqrt (volume.real (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))) *
          ∑ i : Fin m, |y₀ i - eqPt i| := hle
    _ = δ / 2 := by rw [hsum]; field_simp [hsqrt_pos.ne']
    _ < δ := half_lt_self hδ

private lemma mul_abs_sub_le_l2EquilibriumDist_const {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (h𝒰 : IsSmoothConnectedDomain (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
    (m : ℕ) (y eqPt : Fin m → ℝ) (idx : Fin m) :
    let _ : IsFiniteMeasure (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))) :=
      isFiniteMeasure_restrict_of_isBounded h𝒰.isBounded
    Real.sqrt (volume.real (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))) * |y idx - eqPt idx| ≤
      l2EquilibriumDist 𝒰 h𝒰.isBounded m
        (fun i ↦ W1p.value (W1p.const (y i) : W1p volume 𝒰 2)) eqPt := by
  let _ : IsFiniteMeasure (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))) :=
    isFiniteMeasure_restrict_of_isBounded h𝒰.isBounded
  let μ := volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))
  have hsub : W1p.value (W1p.const (y idx) : W1p volume 𝒰 2) - Lp.const 2 μ (eqPt idx) =
      Lp.const 2 μ (y idx - eqPt idx) := by
    rw [W1p.value_const]; refine Lp.ext ?_
    filter_upwards [Lp.coeFn_sub (Lp.const 2 μ (y idx)) (Lp.const 2 μ (eqPt idx)),
      Lp.coeFn_const 2 μ (y idx), Lp.coeFn_const 2 μ (eqPt idx),
      Lp.coeFn_const 2 μ (y idx - eqPt idx)] with x hx hy he hye
    rw [hx, Pi.sub_apply, hy, he, hye]; rfl
  have hle_sum : ‖Lp.const 2 μ (y idx - eqPt idx)‖ ^ 2 ≤ ∑ i : Fin m,
      ‖W1p.value (W1p.const (y i) : W1p volume 𝒰 2) - Lp.const 2 μ (eqPt i)‖ ^ 2 := by
    rw [← hsub]
    exact Finset.single_le_sum (f := fun i ↦ ‖W1p.value (W1p.const (y i) : W1p volume 𝒰 2) -
      Lp.const 2 μ (eqPt i)‖ ^ 2) (fun i _ ↦ sq_nonneg _) (Finset.mem_univ idx)
  change Real.sqrt (volume.real (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))) * |y idx - eqPt idx| ≤
    l2EquilibriumDist 𝒰 h𝒰.isBounded m
      (fun i ↦ W1p.value (W1p.const (y i) : W1p volume 𝒰 2)) eqPt
  rw [← norm_lpConst_two_eq h𝒰 (y idx - eqPt idx), l2EquilibriumDist_def]
  exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt hle_sum)

private lemma exists_gt_of_deriv_ge_mul {L L' : ℝ → ℝ} {g₀ : ℝ} (hg₀ : 0 < g₀)
    (hL0 : 0 < L 0) (B : ℝ) (hderiv : ∀ t : ℝ, 0 ≤ t → HasDerivAt L (L' t) t)
    (hge : ∀ t : ℝ, 0 ≤ t → g₀ * L t ≤ L' t) : ∃ t : ℝ, 0 ≤ t ∧ B < L t := by
  let φ : ℝ → ℝ := fun t ↦ Real.exp (-g₀ * t) * L t
  have hφ_deriv : ∀ t : ℝ, 0 ≤ t → HasDerivAt φ (Real.exp (-g₀ * t) * (L' t - g₀ * L t)) t :=
    fun t ht ↦ (((hasDerivAt_id' t).const_mul (-g₀)).congr_deriv (mul_one _).symm).exp.mul
      (hderiv t ht) |>.congr_deriv (by ring)
  have hφ_ge : ∀ t : ℝ, 0 ≤ t → L 0 ≤ φ t := fun t ht ↦ by
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simp [φ]
    · obtain ⟨c, hc_oo, hc_eq⟩ := exists_hasDerivAt_eq_slope φ
        (fun s ↦ Real.exp (-g₀ * s) * (L' s - g₀ * L s)) ht_pos
        (fun s hs ↦ (hφ_deriv s hs.1).continuousAt.continuousWithinAt)
        fun s hs ↦ hφ_deriv s hs.1.le
      have hderiv_nn : 0 ≤ Real.exp (-g₀ * c) * (L' c - g₀ * L c) :=
        mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (hge c hc_oo.1.le))
      have hsub_nn : 0 ≤ φ t - φ 0 :=
        ((div_nonneg_iff.mp (hc_eq ▸ hderiv_nn)).resolve_right fun h ↦ by linarith [h.2]).1
      have hφ0 : φ 0 = L 0 := by simp [φ]
      linarith
  let M : ℝ := max 1 (B / L 0 + 1)
  have hM_one : 1 ≤ M := le_max_left _ _
  let t : ℝ := Real.log M / g₀
  refine ⟨t, div_nonneg (Real.log_nonneg hM_one) hg₀.le, ?_⟩
  have hexp_t : Real.exp (g₀ * t) = M := by
    dsimp only [t]; rw [mul_div_cancel₀ _ hg₀.ne', Real.exp_log (zero_lt_one.trans_le hM_one)]
  have hmul := mul_le_mul_of_nonneg_left (hφ_ge t (div_nonneg (Real.log_nonneg hM_one) hg₀.le))
    (Real.exp_pos (g₀ * t)).le
  dsimp only [φ] at hmul
  rw [← mul_assoc, ← Real.exp_add, show g₀ * t + -g₀ * t = 0 by ring, Real.exp_zero, one_mul,
    mul_comm, hexp_t] at hmul
  have hgt : B / L 0 < M := (lt_add_one (B / L 0)).trans_le (le_max_right _ _)
  rw [div_lt_iff₀ hL0, mul_comm] at hgt
  exact hgt.trans_le hmul

/-- Refutes `L²(𝒰)` Lyapunov stability of `eqPt` when non-negative ODE solutions near `eqPt`
satisfy an exponential escape inequality `g₀ L ≤ L'` inside a `δ_S`-ball where `L ≤ B`. -/
theorem not_isLyapunovStableL2_of_escape
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (h𝒰 : IsSmoothConnectedDomain (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
    {m : ℕ} {d : ℝ} (hd : 0 < d) (F : (Fin m → ℝ) → Fin m → ℝ) (eqPt : Fin m → ℝ)
    (δ_S g₀ B : ℝ) (hδS : 0 < δ_S) (hg₀ : 0 < g₀) (y₀ : ℝ → Fin m → ℝ)
    (hy₀_nn : ∀ η > 0, ∀ i : Fin m, 0 ≤ y₀ η i)
    (hy₀_sum : ∀ η > 0, ∑ i : Fin m, |y₀ η i - eqPt i| = η)
    (hODE : ∀ z₀ : Fin m → ℝ, (∀ i, 0 ≤ z₀ i) →
      ∃ y : ℝ → Fin m → ℝ, y 0 = z₀ ∧ (∀ i, Continuous (fun t ↦ y t i)) ∧
        (∀ i, ContinuousOn (fun t ↦ F (y t) i) (Ici 0)) ∧
        (∀ t ≥ 0, ∀ i, 0 ≤ y t i) ∧
        ∀ t ≥ 0, ∀ i, HasDerivAt (fun s ↦ y s i) (F (y t) i) t)
    (L L' : (Fin m → ℝ) → ℝ) (hL0 : ∀ η > 0, 0 < L (y₀ η))
    (hL_deriv : ∀ y : ℝ → Fin m → ℝ,
      (∀ t ≥ 0, ∀ i, HasDerivAt (fun s ↦ y s i) (F (y t) i) t) →
      ∀ t ≥ 0, HasDerivAt (fun s ↦ L (y s)) (L' (y t)) t)
    (hL_bound : ∀ y : ℝ → Fin m → ℝ, (∀ t ≥ 0, ∀ i, 0 ≤ y t i) →
      (∀ t ≥ 0, ∀ i, |y t i - eqPt i| < δ_S) →
      ∀ t ≥ 0, g₀ * L (y t) ≤ L' (y t) ∧ L (y t) ≤ B) :
    ¬ IsLyapunovStableL2 𝒰 h𝒰.isBounded m d F eqPt := by
  intro hstab
  let _ : IsFiniteMeasure (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))) :=
    isFiniteMeasure_restrict_of_isBounded h𝒰.isBounded
  have hsqrt : 0 < Real.sqrt (volume.real (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))) :=
    Real.sqrt_pos.mpr (volume_real_pos_of_smoothConnected h𝒰)
  let ε₀ : ℝ := Real.sqrt (volume.real (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))) * δ_S
  obtain ⟨δ, hδ_pos, hδ_spec⟩ := isLyapunovStableL2_iff.mp hstab ε₀ (mul_pos hsqrt hδS)
  let η : ℝ := δ / (2 * Real.sqrt (volume.real (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))))
  have hη_pos : 0 < η := div_pos hδ_pos (by positivity)
  obtain ⟨hψ₀_nn, hψ₀_dist⟩ := exists_wkpConst_nonneg_l2_lt h𝒰 (y₀ η) eqPt hδ_pos
    (hy₀_nn η hη_pos) (hy₀_sum η hη_pos)
  obtain ⟨y, hy0, hy_cont, hF_cont, hy_nn, hy_deriv⟩ := hODE (y₀ η) (hy₀_nn η hη_pos)
  have hl2_lt := hδ_spec _ (fun i t ↦ W1p.const (y t i)) hψ₀_nn hψ₀_dist
    (isGlobalStrongReactionDiffusionSolution_of_hasDerivAt h𝒰.isSmoothBoundedDomain hd F (y₀ η)
      y hy0 hy_cont hF_cont hy_deriv)
  have hy_bd : ∀ t ≥ 0, ∀ i, |y t i - eqPt i| < δ_S := fun t ht i ↦
    (mul_lt_mul_iff_right₀ hsqrt).mp
      ((mul_abs_sub_le_l2EquilibriumDist_const h𝒰 m (y t) eqPt i).trans_lt (hl2_lt t ht))
  obtain ⟨t, ht_nn, ht_gt⟩ := exists_gt_of_deriv_ge_mul hg₀ (by rw [hy0]; exact hL0 η hη_pos) B
    (hL_deriv y hy_deriv) fun s hs ↦ (hL_bound y hy_nn hy_bd s hs).1
  linarith [(hL_bound y hy_nn hy_bd t ht_nn).2]

/-- Refutes unconditional `L²(𝒰)` global asymptotic stability of `eqPt` whenever a distinct
non-negative stationary equilibrium `st` (`F st = 0`, `st idx ≠ eqPt idx`) exists. -/
theorem not_isGloballyAsymptoticallyStableL2_of_stationary
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (h𝒰 : IsSmoothConnectedDomain (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
    {m : ℕ} {d : ℝ} (hd : 0 < d) {F : (Fin m → ℝ) → Fin m → ℝ}
    {st eqPt : Fin m → ℝ} (hst_eq : F st = 0) (hst_nn : ∀ i : Fin m, 0 ≤ st i)
    (idx : Fin m) (hne : st idx ≠ eqPt idx) :
    ¬ IsGloballyAsymptoticallyStableL2 𝒰 h𝒰.isBounded m d F eqPt := by
  intro hgas
  let _ : IsFiniteMeasure (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))) :=
    isFiniteMeasure_restrict_of_isBounded h𝒰.isBounded
  have hsqrt_pos : 0 < Real.sqrt (volume.real (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))) :=
    Real.sqrt_pos.mpr (volume_real_pos_of_smoothConnected h𝒰)
  have htend := (isGloballyAsymptoticallyStableL2_iff.mp hgas).2
    (fun i ↦ wkpConst h𝒰.isBounded 2 (st i)) (fun i _ ↦ W1p.const (st i))
    (fun i ↦ (wkpConst_value_ae h𝒰.isBounded 2 (st i)).mono fun _ hx ↦ by
      rw [hx]; exact hst_nn i)
    (isGlobalStrongReactionDiffusionSolution_const h𝒰.isSmoothBoundedDomain hd F st hst_eq)
  have hc_eq := tendsto_nhds_unique (tendsto_const_nhds (x := l2EquilibriumDist 𝒰 h𝒰.isBounded m
    (fun i ↦ W1p.value (W1p.const (st i) : W1p volume 𝒰 2)) eqPt)) htend
  have hlow := mul_abs_sub_le_l2EquilibriumDist_const h𝒰 m st eqPt idx
  have hpos : 0 < Real.sqrt (volume.real (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))) *
      |st idx - eqPt idx| := mul_pos hsqrt_pos (abs_pos.mpr (sub_ne_zero.mpr hne))
  linarith

end Papers.arxiv_2405_15532
