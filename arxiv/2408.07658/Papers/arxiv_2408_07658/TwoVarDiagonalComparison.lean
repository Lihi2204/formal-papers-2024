module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richárd Grünwald, Zsolt Páles, "Comparison
   of Gini means with fixed number of variables", arXiv:2408.07658,
   https://arxiv.org/abs/2408.07658v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_07658.TwoVarLevelCurveMonotonicity

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Strict Monotonicity of $\Psi$ Along $\Phi$-Level Curves

This module proves that the conjugate hyperbolic kernel $\Psi(x, y)$ decreases strictly as the
spread $x - y \ge 0$ increases along any positive level set $\Phi(x, y) = c > 0$, supporting
Section 2 of Richárd Grünwald and Zsolt Páles, *Comparison of Gini means with fixed number of
variables* (`arXiv:2408.07658v1`).

## Main declarations

* `Papers.arxiv_2408_07658.psi_lt_psi_of_phi_eq`: strict inequality $\Psi(u, v) < \Psi(x, y)$
  when $\Phi(x, y) = \Phi(u, v)$, $y < x < u$, and $x + y > 0$.
* `Papers.arxiv_2408_07658.psi_lt_psi_of_phi_eq_left_self`: diagonal limiting case
  $\Psi(u, v) < \Psi(m, m)$ when $\Phi(m, m) = \Phi(u, v)$ with $m > 0$ and $v < u$.

## Source correspondence

* Section 2, level-curve monotonicity of $\Psi$ supporting Theorem 2.

## Formalization Notes

None.
-/

public section

open scoped Pointwise

namespace Papers.arxiv_2408_07658

private theorem hasDerivAt_tanh (x : ℝ) :
    HasDerivAt Real.tanh (1 / Real.cosh x ^ 2) x := by
  have heq : Real.tanh = fun u ↦ Real.sinh u / Real.cosh u :=
    funext fun u ↦ Real.tanh_eq_sinh_div_cosh u
  rw [heq]
  have hd := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
  convert hd using 1
  have hsq := Real.cosh_sq_sub_sinh_sq x
  have hcne : Real.cosh x ^ 2 ≠ 0 := pow_ne_zero 2 (Real.cosh_pos x).ne'
  field_simp
  linarith

private theorem differentiable_tanh : Differentiable ℝ Real.tanh :=
  fun x ↦ (hasDerivAt_tanh x).differentiableAt

private theorem continuous_tanh : Continuous Real.tanh :=
  differentiable_tanh.continuous

private theorem strictMono_tanh : StrictMono Real.tanh := by
  refine strictMono_of_deriv_pos fun x ↦ ?_
  rw [(hasDerivAt_tanh x).deriv]
  exact div_pos zero_lt_one (pow_pos (Real.cosh_pos x) 2)

private theorem continuous_tanh_convexComb (a b : ℝ) :
    Continuous fun θ : ℝ ↦ Real.tanh ((1 - θ) * a + θ * b) :=
  continuous_tanh.comp
    (((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const))

private noncomputable def fLogCosh (t : ℝ) : ℝ :=
  Real.log (Real.cosh t)

private noncomputable def gXTanh (t : ℝ) : ℝ :=
  t * Real.tanh t

private theorem hasDerivAt_fLogCosh (t : ℝ) : HasDerivAt fLogCosh (Real.tanh t) t := by
  have hd := (Real.hasDerivAt_cosh t).log (Real.cosh_pos t).ne'
  refine hd.congr_deriv ?_
  exact (Real.tanh_eq_sinh_div_cosh t).symm

private theorem hasDerivAt_gXTanh (t : ℝ) :
    HasDerivAt gXTanh (Real.tanh t + t * sechSq t) t := by
  have hd := (hasDerivAt_id t).mul (hasDerivAt_tanh t)
  refine hd.congr_deriv ?_
  simp [sechSq_def]

private theorem hasDerivAt_tanh_eq_sechSq (t : ℝ) :
    HasDerivAt Real.tanh (sechSq t) t :=
  (hasDerivAt_tanh t).congr_deriv (sechSq_def t).symm

private theorem hasDerivAt_tanh_add_mul_sechSq (t : ℝ) :
    HasDerivAt (fun u ↦ Real.tanh u + u * sechSq u) (kKer t * sechSq t) t := by
  have hsech : HasDerivAt sechSq (-2 * Real.tanh t * sechSq t) t := by
    have hpow : HasDerivAt (fun u ↦ Real.cosh u ^ 2) (2 * Real.cosh t * Real.sinh t) t := by
      have hp := (hasDerivAt_pow 2 (Real.cosh t)).comp t (Real.hasDerivAt_cosh t)
      refine hp.congr_deriv ?_
      ring
    have hinv := hpow.inv (pow_ne_zero 2 (Real.cosh_pos t).ne')
    have heq : sechSq = fun u ↦ (Real.cosh u ^ 2)⁻¹ := by
      ext u; simp [sechSq_def, one_div]
    rw [heq]
    refine hinv.congr_deriv ?_
    have hcne : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
    rw [Real.tanh_eq_sinh_div_cosh t]
    field_simp
  have hmul := (hasDerivAt_id t).mul hsech
  have htot := (hasDerivAt_tanh_eq_sechSq t).add hmul
  refine htot.congr_deriv ?_
  simp only [id_eq, kKer_def, sechSq_def]
  ring

private theorem continuous_sechSq : Continuous sechSq := by
  have heq : sechSq = fun t ↦ 1 / Real.cosh t ^ 2 := funext sechSq_def
  rw [heq]
  exact continuous_const.div (Real.continuous_cosh.pow 2)
    fun t ↦ pow_ne_zero 2 (Real.cosh_pos t).ne'

private theorem sechSq_pos (t : ℝ) : 0 < sechSq t := by
  rw [sechSq_def]
  exact div_pos zero_lt_one (pow_pos (Real.cosh_pos t) 2)

/-- Strict monotonicity $\Psi(u, v) < \Psi(x, y)$ along a positive level set
$\Phi(x, y) = \Phi(u, v)$ whenever $y < x < u$ and $x + y > 0$. -/
theorem psi_lt_psi_of_phi_eq {x y u v : ℝ} (hxy : y < x)
    (hsum1 : 0 < x + y) (hphi : phi x y = phi u v) (hux : x < u) :
    psi u v < psi x y := by
  let c : ℝ := phi x y
  have hvy : v < y := by
    by_contra hy_le_v
    push Not at hy_le_v
    have h1 : phi x y < phi u y := phi_strictMono_left y hux
    have h2 : phi u y ≤ phi u v := by
      rw [phi_symm u y, phi_symm u v]
      exact (phi_strictMono_left u).monotone hy_le_v
    linarith
  have hphi_strictMono_right : ∀ z : ℝ, StrictMono (fun s : ℝ ↦ phi z s) := fun z s₁ s₂ hs ↦ by
    dsimp only
    rw [phi_symm z s₁, phi_symm z s₂]
    exact phi_strictMono_left z hs
  have hY_exists : ∀ X ∈ Set.Icc x u, ∃! Y ∈ Set.Icc v y, phi X Y = c := by
    intro X hX
    have hcontY : ContinuousOn (fun s : ℝ ↦ phi X s) (Set.Icc v y) :=
      (phi_continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
    have hlo : phi X v ≤ c := by
      change phi X v ≤ phi x y
      rw [hphi]
      exact (phi_strictMono_left v).monotone hX.2
    have hhi : c ≤ phi X y := (phi_strictMono_left y).monotone hX.1
    obtain ⟨Y, hY_mem, hY_eq⟩ := intermediate_value_Icc hvy.le hcontY ⟨hlo, hhi⟩
    refine ⟨Y, ⟨hY_mem, hY_eq⟩, ?_⟩
    intro Y' ⟨_, hY'_eq⟩
    exact (hphi_strictMono_right X).injective (hY'_eq.trans hY_eq.symm)
  choose Y hY_spec hY_uniq using hY_exists
  let Yfun : ℝ → ℝ := fun X ↦ if h : X ∈ Set.Icc x u then Y X h else 0
  have hY_mem : ∀ X ∈ Set.Icc x u, Yfun X ∈ Set.Icc v y := fun X hX ↦ by
    dsimp only [Yfun]
    rw [dite_eq_left hX]
    exact (hY_spec X hX).1
  have hY_phi : ∀ X ∈ Set.Icc x u, phi X (Yfun X) = c := fun X hX ↦ by
    dsimp only [Yfun]
    rw [dite_eq_left hX]
    exact (hY_spec X hX).2
  have hY_x : Yfun x = y := by
    have hx_mem : x ∈ Set.Icc x u := ⟨le_rfl, hux.le⟩
    have hy_mem : y ∈ Set.Icc v y := ⟨hvy.le, le_rfl⟩
    have h1 := hY_uniq x hx_mem y ⟨hy_mem, rfl⟩
    dsimp only [Yfun]
    rw [dite_eq_left hx_mem]
    exact h1.symm
  have hY_u : Yfun u = v := by
    have hu_mem : u ∈ Set.Icc x u := ⟨hux.le, le_rfl⟩
    have hv_mem : v ∈ Set.Icc v y := ⟨le_rfl, hvy.le⟩
    have h1 := hY_uniq u hu_mem v ⟨hv_mem, hphi.symm⟩
    dsimp only [Yfun]
    rw [dite_eq_left hu_mem]
    exact h1.symm
  have hY_lt : ∀ X ∈ Set.Icc x u, Yfun X < X := fun X hX ↦
    calc Yfun X ≤ y := (hY_mem X hX).2
      _ < x := hxy
      _ ≤ X := hX.1
  have hY_sum_pos : ∀ X ∈ Set.Icc x u, 0 < X + Yfun X := by
    intro X hX
    have hc_pos : 0 < c := phi_pos_of_add_pos x y hsum1
    have hphi_eq : phi X (Yfun X) = c := hY_phi X hX
    by_contra hle
    push Not at hle
    have hnonpos : phi X (Yfun X) ≤ 0 := by
      rw [phi_eq_integral_tanh]
      have hcont_rev : Continuous fun θ : ℝ ↦ Real.tanh ((1 - (1 - θ)) * Yfun X + (1 - θ) * X) :=
        continuous_tanh.comp
          (((continuous_const.sub (continuous_const.sub continuous_id)).mul continuous_const).add
            ((continuous_const.sub continuous_id).mul continuous_const))
      have hcont : Continuous fun θ : ℝ ↦ Real.tanh ((1 - θ) * Yfun X + θ * X) :=
        continuous_tanh_convexComb _ _
      have hsplit := (intervalIntegral.integral_add_adjacent_intervals
        (a := (0 : ℝ)) (b := 1 / 2) (c := 1) (μ := MeasureTheory.volume)
        (hcont.intervalIntegrable 0 (1 / 2)) (hcont.intervalIntegrable (1 / 2) 1)).symm
      have hcomp : ∫ θ in (1 / 2 : ℝ)..1, Real.tanh ((1 - θ) * Yfun X + θ * X) =
          ∫ θ in (0 : ℝ)..1 / 2, Real.tanh ((1 - (1 - θ)) * Yfun X + (1 - θ) * X) := by
        calc ∫ θ in (1 / 2 : ℝ)..1, Real.tanh ((1 - θ) * Yfun X + θ * X)
            = ∫ θ in (1 - 1 / 2 : ℝ)..1 - 0, Real.tanh ((1 - θ) * Yfun X + θ * X) := by
                norm_num
          _ = ∫ θ in (0 : ℝ)..1 / 2, Real.tanh ((1 - (1 - θ)) * Yfun X + (1 - θ) * X) :=
                (intervalIntegral.integral_comp_sub_left
                  (fun θ : ℝ ↦ Real.tanh ((1 - θ) * Yfun X + θ * X))
                  (a := (0 : ℝ)) (b := 1 / 2) 1).symm
      rw [hsplit, hcomp, add_comm, ← intervalIntegral.integral_add
        (hcont_rev.intervalIntegrable 0 (1 / 2)) (hcont.intervalIntegrable 0 (1 / 2))]
      rw [← neg_nonneg, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_nonneg (by norm_num) fun θ _ ↦ ?_
      have hsumθ : ((1 - (1 - θ)) * Yfun X + (1 - θ) * X) +
          ((1 - θ) * Yfun X + θ * X) = X + Yfun X := by ring
      have hle_neg : (1 - (1 - θ)) * Yfun X + (1 - θ) * X ≤ -((1 - θ) * Yfun X + θ * X) := by
        linarith
      have hth := strictMono_tanh.monotone hle_neg
      rw [Real.tanh_neg] at hth
      linarith
    linarith
  have hphi_x_pos : ∀ a b : ℝ, b < a → 0 < (Real.tanh a - phi a b) / (a - b) := fun a b hba ↦
    div_pos (sub_pos.mpr (phi_lt_tanh_left hba)) (sub_pos.mpr hba)
  have hphi_y_pos : ∀ a b : ℝ, b < a → 0 < (phi a b - Real.tanh b) / (a - b) := fun a b hba ↦
    div_pos (sub_pos.mpr (tanh_lt_phi_right hba)) (sub_pos.mpr hba)
  let dxPhi : ℝ → ℝ → ℝ := fun a b ↦ (Real.tanh a - phi a b) / (a - b)
  let dyPhi : ℝ → ℝ → ℝ := fun a b ↦ (phi a b - Real.tanh b) / (a - b)
  have hdx_cont : ContinuousOn (Function.uncurry dxPhi) { p : ℝ × ℝ | p.2 < p.1 } := by
    refine ContinuousOn.div ?_ (continuous_fst.sub continuous_snd).continuousOn
      (fun p hp ↦ sub_ne_zero.mpr (ne_of_gt hp))
    exact (continuous_tanh.comp continuous_fst).continuousOn.sub phi_continuous.continuousOn
  have hdy_cont : ContinuousOn (Function.uncurry dyPhi) { p : ℝ × ℝ | p.2 < p.1 } := by
    refine ContinuousOn.div ?_ (continuous_fst.sub continuous_snd).continuousOn
      (fun p hp ↦ sub_ne_zero.mpr (ne_of_gt hp))
    exact phi_continuous.continuousOn.sub (continuous_tanh.comp continuous_snd).continuousOn
  have hK_sub : Set.Icc x u ×ˢ Set.Icc v y ⊆ { p : ℝ × ℝ | p.2 < p.1 } := by
    intro ⟨a, b⟩ ⟨ha, hb⟩
    exact lt_of_le_of_lt hb.2 (lt_of_lt_of_le hxy ha.1)
  have hK_comp : IsCompact (Set.Icc x u ×ˢ Set.Icc v y) := isCompact_Icc.prod isCompact_Icc
  have hK_ne : (Set.Icc x u ×ˢ Set.Icc v y).Nonempty :=
    ⟨(x, y), ⟨⟨le_rfl, hux.le⟩, ⟨hvy.le, le_rfl⟩⟩⟩
  obtain ⟨p_max, _, hp_max⟩ :=
    hK_comp.exists_isMaxOn hK_ne (hdx_cont.mono hK_sub)
  obtain ⟨p_min, hp_min_mem, hp_min⟩ :=
    hK_comp.exists_isMinOn hK_ne (hdy_cont.mono hK_sub)
  let M_dx : ℝ := dxPhi p_max.1 p_max.2
  let m_dy : ℝ := dyPhi p_min.1 p_min.2
  have hm_dy_pos : 0 < m_dy := hphi_y_pos p_min.1 p_min.2 (hK_sub hp_min_mem)
  have hY_anti : AntitoneOn Yfun (Set.Icc x u) := by
    intro X₁ hX₁ X₂ hX₂ h12
    by_contra hlt
    push Not at hlt
    have h1 : phi X₁ (Yfun X₁) < phi X₂ (Yfun X₂) := by
      rcases eq_or_lt_of_le h12 with rfl | h12_lt
      · linarith
      · have ha : phi X₁ (Yfun X₁) < phi X₂ (Yfun X₁) := phi_strictMono_left (Yfun X₁) h12_lt
        have hb : phi X₂ (Yfun X₁) ≤ phi X₂ (Yfun X₂) :=
          (hphi_strictMono_right X₂).monotone hlt.le
        exact lt_of_lt_of_le ha hb
    have heq1 : phi X₁ (Yfun X₁) = c := hY_phi X₁ hX₁
    have heq2 : phi X₂ (Yfun X₂) = c := hY_phi X₂ hX₂
    linarith
  have hY_mvt : ∀ (X₁ X₂ : ℝ), X₁ ∈ Set.Icc x u → X₂ ∈ Set.Icc x u → X₁ < X₂ →
      ∃ ξ ∈ Set.Ioo X₁ X₂, ∃ η ∈ Set.Ioo (Yfun X₂) (Yfun X₁),
        dxPhi ξ (Yfun X₂) * (X₂ - X₁) + dyPhi X₁ η * (Yfun X₂ - Yfun X₁) = 0 := by
    intro X₁ X₂ hX₁ hX₂ h12
    have hY2_lt_Y1 : Yfun X₂ < Yfun X₁ := by
      by_contra hle
      have hge := hY_anti hX₁ hX₂ h12.le
      have heq : Yfun X₁ = Yfun X₂ := le_antisymm (not_lt.mp hle) hge
      have ha : phi X₁ (Yfun X₁) < phi X₂ (Yfun X₁) := phi_strictMono_left (Yfun X₁) h12
      rw [hY_phi X₁ hX₁, heq, hY_phi X₂ hX₂] at ha
      exact lt_irrefl c ha
    have hcont_X : ContinuousOn (fun t : ℝ ↦ phi t (Yfun X₂)) (Set.Icc X₁ X₂) :=
      (phi_continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
    have hdiff_X : ∀ t ∈ Set.Ioo X₁ X₂,
        HasDerivAt (fun s : ℝ ↦ phi s (Yfun X₂)) (dxPhi t (Yfun X₂)) t := by
      intro t ht
      have ht_mem : t ∈ Set.Icc x u := ⟨hX₁.1.trans ht.1.le, ht.2.le.trans hX₂.2⟩
      have hlt_t : Yfun X₂ < t :=
        lt_of_le_of_lt (hY_mem X₂ hX₂).2 (lt_of_lt_of_le hxy ht_mem.1)
      exact phi_partial_x_hasDerivAt hlt_t
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ phi t (Yfun X₂))
      (fun t ↦ dxPhi t (Yfun X₂)) h12 hcont_X hdiff_X
    have hcont_Y : ContinuousOn (fun s : ℝ ↦ phi X₁ s) (Set.Icc (Yfun X₂) (Yfun X₁)) :=
      (phi_continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
    have hdiff_Y : ∀ s ∈ Set.Ioo (Yfun X₂) (Yfun X₁),
        HasDerivAt (fun r : ℝ ↦ phi X₁ r) (dyPhi X₁ s) s := by
      intro s hs
      have hY1_lt : Yfun X₁ < X₁ :=
        lt_of_le_of_lt (hY_mem X₁ hX₁).2 (lt_of_lt_of_le hxy hX₁.1)
      exact phi_partial_y_hasDerivAt (hs.2.trans hY1_lt)
    obtain ⟨η, hη_mem, hη_eq⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ ↦ phi X₁ s)
      (fun s ↦ dyPhi X₁ s) hY2_lt_Y1 hcont_Y hdiff_Y
    have hsum_zero :
        (phi X₂ (Yfun X₂) - phi X₁ (Yfun X₂)) + (phi X₁ (Yfun X₂) - phi X₁ (Yfun X₁)) = 0 := by
      rw [hY_phi X₂ hX₂, hY_phi X₁ hX₁]
      ring
    have h1_mul : phi X₂ (Yfun X₂) - phi X₁ (Yfun X₂) = dxPhi ξ (Yfun X₂) * (X₂ - X₁) := by
      have hne : X₂ - X₁ ≠ 0 := sub_ne_zero.mpr h12.ne'
      rw [hξ_eq, div_mul_cancel₀ _ hne]
    have h2_mul : phi X₁ (Yfun X₂) - phi X₁ (Yfun X₁) = dyPhi X₁ η * (Yfun X₂ - Yfun X₁) := by
      have hne : Yfun X₁ - Yfun X₂ ≠ 0 := sub_ne_zero.mpr hY2_lt_Y1.ne'
      have heq := congrArg (· * (Yfun X₁ - Yfun X₂)) hη_eq.symm
      rw [div_mul_cancel₀ _ hne] at heq
      linarith
    refine ⟨ξ, hξ_mem, η, hη_mem, ?_⟩
    linarith
  have hY_cont : ContinuousOn Yfun (Set.Icc x u) := by
    have hLip : ∀ X₁ ∈ Set.Icc x u, ∀ X₂ ∈ Set.Icc x u,
        |Yfun X₂ - Yfun X₁| ≤ (M_dx / m_dy) * |X₂ - X₁| := by
      intro X₁ hX₁ X₂ hX₂
      rcases lt_trichotomy X₁ X₂ with h12 | rfl | h21
      · obtain ⟨ξ, hξ_mem, η, hη_mem, hlin⟩ := hY_mvt X₁ X₂ hX₁ hX₂ h12
        have hξ_K : (ξ, Yfun X₂) ∈ Set.Icc x u ×ˢ Set.Icc v y :=
          ⟨⟨hX₁.1.trans hξ_mem.1.le, hξ_mem.2.le.trans hX₂.2⟩, hY_mem X₂ hX₂⟩
        have hη_K : (X₁, η) ∈ Set.Icc x u ×ˢ Set.Icc v y :=
          ⟨hX₁, ⟨(hY_mem X₂ hX₂).1.trans hη_mem.1.le, hη_mem.2.le.trans (hY_mem X₁ hX₁).2⟩⟩
        have hdx_le : dxPhi ξ (Yfun X₂) ≤ M_dx := hp_max hξ_K
        have hdy_ge : m_dy ≤ dyPhi X₁ η := hp_min hη_K
        have hY_nonpos : Yfun X₂ - Yfun X₁ ≤ 0 := sub_nonpos.mpr (hY_anti hX₁ hX₂ h12.le)
        rw [abs_of_nonpos hY_nonpos, abs_of_pos (sub_pos.mpr h12)]
        have hmul : dyPhi X₁ η * -(Yfun X₂ - Yfun X₁) = dxPhi ξ (Yfun X₂) * (X₂ - X₁) := by
          linarith
        have h1 : m_dy * -(Yfun X₂ - Yfun X₁) ≤ dyPhi X₁ η * -(Yfun X₂ - Yfun X₁) :=
          mul_le_mul_of_nonneg_right hdy_ge (neg_nonneg.mpr hY_nonpos)
        have h2 : dxPhi ξ (Yfun X₂) * (X₂ - X₁) ≤ M_dx * (X₂ - X₁) :=
          mul_le_mul_of_nonneg_right hdx_le (sub_pos.mpr h12).le
        have h3 : m_dy * -(Yfun X₂ - Yfun X₁) ≤ M_dx * (X₂ - X₁) := by linarith only [h1, h2, hmul]
        have h4 : -(Yfun X₂ - Yfun X₁) ≤ (M_dx / m_dy) * (X₂ - X₁) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hm_dy_pos]
          linarith only [h3]
        exact h4
      · simp
      · obtain ⟨ξ, hξ_mem, η, hη_mem, hlin⟩ := hY_mvt X₂ X₁ hX₂ hX₁ h21
        have hξ_K : (ξ, Yfun X₁) ∈ Set.Icc x u ×ˢ Set.Icc v y :=
          ⟨⟨hX₂.1.trans hξ_mem.1.le, hξ_mem.2.le.trans hX₁.2⟩, hY_mem X₁ hX₁⟩
        have hη_K : (X₂, η) ∈ Set.Icc x u ×ˢ Set.Icc v y :=
          ⟨hX₂, ⟨(hY_mem X₁ hX₁).1.trans hη_mem.1.le, hη_mem.2.le.trans (hY_mem X₂ hX₂).2⟩⟩
        have hdx_le : dxPhi ξ (Yfun X₁) ≤ M_dx := hp_max hξ_K
        have hdy_ge : m_dy ≤ dyPhi X₂ η := hp_min hη_K
        have hY_nonneg : 0 ≤ Yfun X₂ - Yfun X₁ := sub_nonneg.mpr (hY_anti hX₂ hX₁ h21.le)
        rw [abs_of_nonneg hY_nonneg, abs_of_neg (sub_neg.mpr h21)]
        have hmul : dyPhi X₂ η * (Yfun X₂ - Yfun X₁) = dxPhi ξ (Yfun X₁) * -(X₂ - X₁) := by
          linarith
        have h1 : m_dy * (Yfun X₂ - Yfun X₁) ≤ dyPhi X₂ η * (Yfun X₂ - Yfun X₁) :=
          mul_le_mul_of_nonneg_right hdy_ge hY_nonneg
        have h2 : dxPhi ξ (Yfun X₁) * -(X₂ - X₁) ≤ M_dx * -(X₂ - X₁) :=
          mul_le_mul_of_nonneg_right hdx_le (neg_nonneg.mpr (sub_neg.mpr h21).le)
        have h3 : m_dy * (Yfun X₂ - Yfun X₁) ≤ M_dx * -(X₂ - X₁) := by linarith only [h1, h2, hmul]
        have h4 : Yfun X₂ - Yfun X₁ ≤ (M_dx / m_dy) * -(X₂ - X₁) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hm_dy_pos]
          linarith only [h3]
        exact h4
    rw [Metric.continuousOn_iff]
    intro X₀ hX₀ ε hε
    let L : ℝ := max (M_dx / m_dy) 1
    have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    refine ⟨ε / L, div_pos hε hL_pos, fun X hX hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    have h1 := hLip X₀ hX₀ X hX
    have h2 : M_dx / m_dy * |X - X₀| ≤ L * |X - X₀| :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
    have h3 : L * |X - X₀| < L * (ε / L) := mul_lt_mul_of_pos_left hdist hL_pos
    rw [mul_div_cancel₀ _ hL_pos.ne'] at h3
    linarith
  let dxPsi : ℝ → ℝ → ℝ := fun a b ↦ (Real.tanh a + a * sechSq a - psi a b) / (a - b)
  let dyPsi : ℝ → ℝ → ℝ := fun a b ↦ (psi a b - (Real.tanh b + b * sechSq b)) / (a - b)
  have hpsi_cont : Continuous (Function.uncurry psi) := by
    have heq : Function.uncurry psi =
        fun p : ℝ × ℝ ↦ ∫ θ in (0 : ℝ)..1,
          (Real.tanh ((1 - θ) * p.2 + θ * p.1) +
            ((1 - θ) * p.2 + θ * p.1) * sechSq ((1 - θ) * p.2 + θ * p.1)) := by
      ext ⟨a, b⟩; exact psi_eq_integral a b
    rw [heq]
    have hg : Continuous fun z : (ℝ × ℝ) × ℝ ↦ (1 - z.2) * z.1.2 + z.2 * z.1.1 :=
      ((continuous_const.sub continuous_snd).mul (continuous_snd.comp continuous_fst)).add
        (continuous_snd.mul (continuous_fst.comp continuous_fst))
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      ((continuous_tanh.comp hg).add (hg.mul (continuous_sechSq.comp hg))) 0 1
  have hdxPsi_cont : ContinuousOn (Function.uncurry dxPsi) { p : ℝ × ℝ | p.2 < p.1 } := by
    refine ContinuousOn.div ?_ (continuous_fst.sub continuous_snd).continuousOn
      (fun p hp ↦ sub_ne_zero.mpr (ne_of_gt hp))
    have hg : Continuous fun p : ℝ × ℝ ↦ Real.tanh p.1 + p.1 * sechSq p.1 :=
      (continuous_tanh.comp continuous_fst).add
        (continuous_fst.mul (continuous_sechSq.comp continuous_fst))
    exact hg.continuousOn.sub hpsi_cont.continuousOn
  have hdyPsi_cont : ContinuousOn (Function.uncurry dyPsi) { p : ℝ × ℝ | p.2 < p.1 } := by
    refine ContinuousOn.div ?_ (continuous_fst.sub continuous_snd).continuousOn
      (fun p hp ↦ sub_ne_zero.mpr (ne_of_gt hp))
    have hg : Continuous fun p : ℝ × ℝ ↦ Real.tanh p.2 + p.2 * sechSq p.2 :=
      (continuous_tanh.comp continuous_snd).add
        (continuous_snd.mul (continuous_sechSq.comp continuous_snd))
    exact hpsi_cont.continuousOn.sub hg.continuousOn
  let num : ℝ → ℝ := fun X ↦
    dxPsi X (Yfun X) * dyPhi X (Yfun X) - dyPsi X (Yfun X) * dxPhi X (Yfun X)
  have hnum_neg : ∀ X ∈ Set.Icc x u, num X < 0 := by
    intro X hX
    have hlt := hY_lt X hX
    have hsum := hY_sum_pos X hX
    have hint := double_integral_symm_neg_of_pos_sum hlt hsum
    rw [double_integral_identity hlt] at hint
    have hnum_eq :
        2 * (X - Yfun X) ^ 3 * num X =
          2 * (X - Yfun X) *
            ((Real.tanh X + X * sechSq X - psi X (Yfun X)) * (phi X (Yfun X) - Real.tanh (Yfun X)) -
             (psi X (Yfun X) - (Real.tanh (Yfun X) + Yfun X * sechSq (Yfun X))) *
               (Real.tanh X - phi X (Yfun X))) := by
      dsimp only [num, dxPsi, dyPsi, dxPhi, dyPhi]
      have hne : X - Yfun X ≠ 0 := sub_ne_zero.mpr hlt.ne'
      field_simp
    have hcub : 0 < 2 * (X - Yfun X) ^ 3 := by positivity
    nlinarith
  have hnum_cont : ContinuousOn num (Set.Icc x u) := by
    let pair : ℝ → ℝ × ℝ := fun X ↦ (X, Yfun X)
    have hpair : ContinuousOn pair (Set.Icc x u) := continuousOn_id.prodMk hY_cont
    have hmaps : Set.MapsTo pair (Set.Icc x u) { p : ℝ × ℝ | p.2 < p.1 } := fun X hX ↦ hY_lt X hX
    have h1 : ContinuousOn (fun X : ℝ ↦ dxPsi X (Yfun X)) (Set.Icc x u) := by
      change ContinuousOn (Function.uncurry dxPsi ∘ pair) (Set.Icc x u)
      exact hdxPsi_cont.comp hpair hmaps
    have h2 : ContinuousOn (fun X : ℝ ↦ dyPhi X (Yfun X)) (Set.Icc x u) := by
      change ContinuousOn (Function.uncurry dyPhi ∘ pair) (Set.Icc x u)
      exact hdy_cont.comp hpair hmaps
    have h3 : ContinuousOn (fun X : ℝ ↦ dyPsi X (Yfun X)) (Set.Icc x u) := by
      change ContinuousOn (Function.uncurry dyPsi ∘ pair) (Set.Icc x u)
      exact hdyPsi_cont.comp hpair hmaps
    have h4 : ContinuousOn (fun X : ℝ ↦ dxPhi X (Yfun X)) (Set.Icc x u) := by
      change ContinuousOn (Function.uncurry dxPhi ∘ pair) (Set.Icc x u)
      exact hdx_cont.comp hpair hmaps
    exact (h1.mul h2).sub (h3.mul h4)
  obtain ⟨X_max, hX_max_mem, hX_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨x, ⟨le_rfl, hux.le⟩⟩ hnum_cont
  let δ : ℝ := -num X_max
  have hδ_pos : 0 < δ := neg_pos.mpr (hnum_neg X_max hX_max_mem)
  have hnum_le : ∀ X ∈ Set.Icc x u, num X ≤ -δ := fun X hX ↦ by
    have hle : num X ≤ num X_max := hX_max hX
    dsimp only [δ]
    linarith only [hle]
  have hdx_uc : UniformContinuousOn (Function.uncurry dxPhi) (Set.Icc x u ×ˢ Set.Icc v y) :=
    hK_comp.uniformContinuousOn_of_continuous (hdx_cont.mono hK_sub)
  have hdy_uc : UniformContinuousOn (Function.uncurry dyPhi) (Set.Icc x u ×ˢ Set.Icc v y) :=
    hK_comp.uniformContinuousOn_of_continuous (hdy_cont.mono hK_sub)
  have hdxPsi_uc : UniformContinuousOn (Function.uncurry dxPsi) (Set.Icc x u ×ˢ Set.Icc v y) :=
    hK_comp.uniformContinuousOn_of_continuous (hdxPsi_cont.mono hK_sub)
  have hdyPsi_uc : UniformContinuousOn (Function.uncurry dyPsi) (Set.Icc x u ×ˢ Set.Icc v y) :=
    hK_comp.uniformContinuousOn_of_continuous (hdyPsi_cont.mono hK_sub)
  obtain ⟨M1, hM1_pos, hM1⟩ : ∃ M1 > 0, ∀ p ∈ Set.Icc x u ×ˢ Set.Icc v y, |dxPhi p.1 p.2| ≤ M1 := by
    obtain ⟨pm, _, hpm⟩ := hK_comp.exists_isMaxOn hK_ne (hdx_cont.mono hK_sub).abs
    exact ⟨max |dxPhi pm.1 pm.2| 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
      fun p hp ↦ (hpm hp).trans (le_max_left _ _)⟩
  obtain ⟨M2, hM2_pos, hM2⟩ : ∃ M2 > 0, ∀ p ∈ Set.Icc x u ×ˢ Set.Icc v y, |dyPhi p.1 p.2| ≤ M2 := by
    obtain ⟨pm, _, hpm⟩ := hK_comp.exists_isMaxOn hK_ne (hdy_cont.mono hK_sub).abs
    exact ⟨max |dyPhi pm.1 pm.2| 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
      fun p hp ↦ (hpm hp).trans (le_max_left _ _)⟩
  obtain ⟨M3, hM3_pos, hM3⟩ : ∃ M3 > 0, ∀ p ∈ Set.Icc x u ×ˢ Set.Icc v y, |dxPsi p.1 p.2| ≤ M3 := by
    obtain ⟨pm, _, hpm⟩ := hK_comp.exists_isMaxOn hK_ne (hdxPsi_cont.mono hK_sub).abs
    exact ⟨max |dxPsi pm.1 pm.2| 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
      fun p hp ↦ (hpm hp).trans (le_max_left _ _)⟩
  obtain ⟨M4, hM4_pos, hM4⟩ : ∃ M4 > 0, ∀ p ∈ Set.Icc x u ×ˢ Set.Icc v y, |dyPsi p.1 p.2| ≤ M4 := by
    obtain ⟨pm, _, hpm⟩ := hK_comp.exists_isMaxOn hK_ne (hdyPsi_cont.mono hK_sub).abs
    exact ⟨max |dyPsi pm.1 pm.2| 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
      fun p hp ↦ (hpm hp).trans (le_max_left _ _)⟩
  let M_tot : ℝ := max (max M1 M2) (max M3 M4)
  have hM_pos : 0 < M_tot := lt_of_lt_of_le hM1_pos
    ((le_max_left M1 M2).trans (le_max_left _ _))
  let ε : ℝ := δ / (8 * M_tot)
  have hε_pos : 0 < ε := by positivity
  rw [Metric.uniformContinuousOn_iff] at hdx_uc hdy_uc hdxPsi_uc hdyPsi_uc
  obtain ⟨r1, hr1_pos, hr1⟩ := hdx_uc ε hε_pos
  obtain ⟨r2, hr2_pos, hr2⟩ := hdy_uc ε hε_pos
  obtain ⟨r3, hr3_pos, hr3⟩ := hdxPsi_uc ε hε_pos
  obtain ⟨r4, hr4_pos, hr4⟩ := hdyPsi_uc ε hε_pos
  have hY_uc : UniformContinuousOn Yfun (Set.Icc x u) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hY_cont
  rw [Metric.uniformContinuousOn_iff] at hY_uc
  let r_p : ℝ := min (min r1 r2) (min r3 r4)
  have hr_p_pos : 0 < r_p := lt_min (lt_min hr1_pos hr2_pos) (lt_min hr3_pos hr4_pos)
  obtain ⟨rY, hrY_pos, hrY⟩ := hY_uc r_p hr_p_pos
  let r : ℝ := min r_p rY
  have hr_pos : 0 < r := lt_min hr_p_pos hrY_pos
  obtain ⟨N, hN_pos, hN_lt⟩ : ∃ N : ℕ, 0 < N ∧ (u - x) / (N : ℝ) < r := by
    obtain ⟨N, hN⟩ := exists_nat_gt ((u - x) / r)
    have hN0 : 0 < N := by
      by_contra hle
      have h0 : N = 0 := Nat.eq_zero_of_not_pos hle
      subst h0
      have : 0 < (u - x) / r := div_pos (sub_pos.mpr hux) hr_pos
      linarith
    refine ⟨N, hN0, ?_⟩
    have hN_real : (0 : ℝ) < N := Nat.cast_pos.mpr hN0
    rw [div_lt_iff₀ hN_real]
    rw [div_lt_iff₀ hr_pos] at hN
    linarith
  let hstep : ℝ := (u - x) / (N : ℝ)
  have hh_pos : 0 < hstep := div_pos (sub_pos.mpr hux) (Nat.cast_pos.mpr hN_pos)
  have hstep_dec : ∀ X₁ ∈ Set.Icc x u, ∀ X₂ ∈ Set.Icc x u, X₁ < X₂ → X₂ - X₁ < r →
      psi X₂ (Yfun X₂) < psi X₁ (Yfun X₁) := by
    intro X₁ hX₁ X₂ hX₂ h12 hdistX
    have hYdist : |Yfun X₂ - Yfun X₁| < r_p := by
      have htmp := hrY X₂ hX₂ X₁ hX₁ (by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr h12)]
        exact hdistX.trans_le (min_le_right _ _))
      rwa [Real.dist_eq] at htmp
    obtain ⟨ξ, hξ_mem, η, hη_mem, hPhi_mvt⟩ := hY_mvt X₁ X₂ hX₁ hX₂ h12
    have hY2_lt_Y1 : Yfun X₂ < Yfun X₁ := hη_mem.1.trans hη_mem.2
    have hcont_psi_X : ContinuousOn (fun t : ℝ ↦ psi t (Yfun X₂)) (Set.Icc X₁ X₂) :=
      (hpsi_cont.comp (continuous_id.prodMk continuous_const)).continuousOn
    have hdiff_psi_X : ∀ t ∈ Set.Ioo X₁ X₂,
        HasDerivAt (fun s : ℝ ↦ psi s (Yfun X₂)) (dxPsi t (Yfun X₂)) t := by
      intro t ht
      have ht_mem : t ∈ Set.Icc x u := ⟨hX₁.1.trans ht.1.le, ht.2.le.trans hX₂.2⟩
      exact psi_partial_x_hasDerivAt (lt_of_le_of_lt (hY_mem X₂ hX₂).2
        (lt_of_lt_of_le hxy ht_mem.1))
    obtain ⟨ξ', hξ'_mem, hξ'_eq⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ psi t (Yfun X₂))
      (fun t ↦ dxPsi t (Yfun X₂)) h12 hcont_psi_X hdiff_psi_X
    have hcont_psi_Y : ContinuousOn (fun s : ℝ ↦ psi X₁ s) (Set.Icc (Yfun X₂) (Yfun X₁)) :=
      (hpsi_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
    have hdiff_psi_Y : ∀ s ∈ Set.Ioo (Yfun X₂) (Yfun X₁),
        HasDerivAt (fun r : ℝ ↦ psi X₁ r) (dyPsi X₁ s) s := by
      intro s hs
      have hY1_lt : Yfun X₁ < X₁ := lt_of_le_of_lt (hY_mem X₁ hX₁).2 (lt_of_lt_of_le hxy hX₁.1)
      exact psi_partial_y_hasDerivAt (hs.2.trans hY1_lt)
    obtain ⟨η', hη'_mem, hη'_eq⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ ↦ psi X₁ s)
      (fun s ↦ dyPsi X₁ s) hY2_lt_Y1 hcont_psi_Y hdiff_psi_Y
    have hpsi_X_diff : psi X₂ (Yfun X₂) - psi X₁ (Yfun X₂) = dxPsi ξ' (Yfun X₂) * (X₂ - X₁) := by
      have hne : X₂ - X₁ ≠ 0 := sub_ne_zero.mpr h12.ne'
      rw [hξ'_eq, div_mul_cancel₀ _ hne]
    have hpsi_Y_diff :
        psi X₁ (Yfun X₂) - psi X₁ (Yfun X₁) = dyPsi X₁ η' * (Yfun X₂ - Yfun X₁) := by
      have hne : Yfun X₁ - Yfun X₂ ≠ 0 := sub_ne_zero.mpr hY2_lt_Y1.ne'
      have heq := congrArg (· * (Yfun X₁ - Yfun X₂)) hη'_eq.symm
      rw [div_mul_cancel₀ _ hne] at heq
      linarith
    have hp1_K : (X₁, Yfun X₁) ∈ Set.Icc x u ×ˢ Set.Icc v y := ⟨hX₁, hY_mem X₁ hX₁⟩
    have hξ_K : (ξ, Yfun X₂) ∈ Set.Icc x u ×ˢ Set.Icc v y :=
      ⟨⟨hX₁.1.trans hξ_mem.1.le, hξ_mem.2.le.trans hX₂.2⟩, hY_mem X₂ hX₂⟩
    have hξ'_K : (ξ', Yfun X₂) ∈ Set.Icc x u ×ˢ Set.Icc v y :=
      ⟨⟨hX₁.1.trans hξ'_mem.1.le, hξ'_mem.2.le.trans hX₂.2⟩, hY_mem X₂ hX₂⟩
    have hη_K : (X₁, η) ∈ Set.Icc x u ×ˢ Set.Icc v y :=
      ⟨hX₁, ⟨(hY_mem X₂ hX₂).1.trans hη_mem.1.le, hη_mem.2.le.trans (hY_mem X₁ hX₁).2⟩⟩
    have hη'_K : (X₁, η') ∈ Set.Icc x u ×ˢ Set.Icc v y :=
      ⟨hX₁, ⟨(hY_mem X₂ hX₂).1.trans hη'_mem.1.le, hη'_mem.2.le.trans (hY_mem X₁ hX₁).2⟩⟩
    have hd_X2 : dist (X₁, Yfun X₁) (ξ, Yfun X₂) < r_p := by
      rw [Prod.dist_eq, max_lt_iff]
      refine ⟨?_, ?_⟩
      · change |X₁ - ξ| < r_p
        rw [abs_of_neg (sub_neg.mpr hξ_mem.1)]
        have hlt : ξ - X₁ < X₂ - X₁ := sub_lt_sub_right hξ_mem.2 X₁
        linarith only [hlt, hdistX, min_le_left r_p rY]
      · rw [Real.dist_eq, abs_sub_comm]
        exact hYdist
    have hd'_X2 : dist (X₁, Yfun X₁) (ξ', Yfun X₂) < r_p := by
      rw [Prod.dist_eq, max_lt_iff]
      refine ⟨?_, ?_⟩
      · change |X₁ - ξ'| < r_p
        rw [abs_of_neg (sub_neg.mpr hξ'_mem.1)]
        have hlt : ξ' - X₁ < X₂ - X₁ := sub_lt_sub_right hξ'_mem.2 X₁
        linarith only [hlt, hdistX, min_le_left r_p rY]
      · rw [Real.dist_eq, abs_sub_comm]
        exact hYdist
    have hd_eta : dist (X₁, Yfun X₁) (X₁, η) < r_p := by
      rw [Prod.dist_eq, max_lt_iff]
      refine ⟨by simp [hr_p_pos], ?_⟩
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hη_mem.2)]
      have hlt : Yfun X₁ - η < Yfun X₁ - Yfun X₂ := sub_lt_sub_left hη_mem.1 (Yfun X₁)
      have habs : Yfun X₁ - Yfun X₂ = |Yfun X₂ - Yfun X₁| := by
        rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hY2_lt_Y1)]
      linarith
    have hd'_eta : dist (X₁, Yfun X₁) (X₁, η') < r_p := by
      rw [Prod.dist_eq, max_lt_iff]
      refine ⟨by simp [hr_p_pos], ?_⟩
      change |Yfun X₁ - η'| < r_p
      rw [abs_of_pos (sub_pos.mpr hη'_mem.2)]
      have hlt : Yfun X₁ - η' < Yfun X₁ - Yfun X₂ := sub_lt_sub_left hη'_mem.1 (Yfun X₁)
      have habs : Yfun X₁ - Yfun X₂ = |Yfun X₂ - Yfun X₁| := by
        rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hY2_lt_Y1)]
      linarith
    have he1 : |dxPhi ξ (Yfun X₂) - dxPhi X₁ (Yfun X₁)| < ε := by
      have h := hr1 (ξ, Yfun X₂) hξ_K (X₁, Yfun X₁) hp1_K
        (by rw [dist_comm]; exact hd_X2.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
      rwa [Real.dist_eq] at h
    have he2 : |dyPhi X₁ η - dyPhi X₁ (Yfun X₁)| < ε := by
      have h := hr2 (X₁, η) hη_K (X₁, Yfun X₁) hp1_K
        (by rw [dist_comm]; exact hd_eta.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
      rwa [Real.dist_eq] at h
    have he3 : |dxPsi ξ' (Yfun X₂) - dxPsi X₁ (Yfun X₁)| < ε := by
      have h := hr3 (ξ', Yfun X₂) hξ'_K (X₁, Yfun X₁) hp1_K
        (by rw [dist_comm]; exact hd'_X2.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
      rwa [Real.dist_eq] at h
    have he4 : |dyPsi X₁ η' - dyPsi X₁ (Yfun X₁)| < ε := by
      have h := hr4 (X₁, η') hη'_K (X₁, Yfun X₁) hp1_K
        (by rw [dist_comm]; exact hd'_eta.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
      rwa [Real.dist_eq] at h
    have hdiff_bound :
        |(dxPsi ξ' (Yfun X₂) * dyPhi X₁ η - dyPsi X₁ η' * dxPhi ξ (Yfun X₂)) - num X₁| < δ := by
      have hrew :
          (dxPsi ξ' (Yfun X₂) * dyPhi X₁ η - dyPsi X₁ η' * dxPhi ξ (Yfun X₂)) - num X₁ =
            (dxPsi ξ' (Yfun X₂) - dxPsi X₁ (Yfun X₁)) * dyPhi X₁ η +
            dxPsi X₁ (Yfun X₁) * (dyPhi X₁ η - dyPhi X₁ (Yfun X₁)) -
            (dyPsi X₁ η' - dyPsi X₁ (Yfun X₁)) * dxPhi ξ (Yfun X₂) -
            dyPsi X₁ (Yfun X₁) * (dxPhi ξ (Yfun X₂) - dxPhi X₁ (Yfun X₁)) := by
        dsimp only [num]; ring
      rw [hrew]
      have b1 : |(dxPsi ξ' (Yfun X₂) - dxPsi X₁ (Yfun X₁)) * dyPhi X₁ η| ≤ ε * M_tot := by
        rw [abs_mul]
        exact mul_le_mul he3.le ((hM2 (X₁, η) hη_K).trans ((le_max_right M1 M2).trans
          (le_max_left _ _))) (abs_nonneg _) hε_pos.le
      have b2 : |dxPsi X₁ (Yfun X₁) * (dyPhi X₁ η - dyPhi X₁ (Yfun X₁))| ≤ M_tot * ε := by
        rw [abs_mul]
        exact mul_le_mul ((hM3 (X₁, Yfun X₁) hp1_K).trans ((le_max_left M3 M4).trans
          (le_max_right _ _))) he2.le (abs_nonneg _) hM_pos.le
      have b3 : |(dyPsi X₁ η' - dyPsi X₁ (Yfun X₁)) * dxPhi ξ (Yfun X₂)| ≤ ε * M_tot := by
        rw [abs_mul]
        exact mul_le_mul he4.le ((hM1 (ξ, Yfun X₂) hξ_K).trans ((le_max_left M1 M2).trans
          (le_max_left _ _))) (abs_nonneg _) hε_pos.le
      have b4 : |dyPsi X₁ (Yfun X₁) * (dxPhi ξ (Yfun X₂) - dxPhi X₁ (Yfun X₁))| ≤ M_tot * ε := by
        rw [abs_mul]
        exact mul_le_mul ((hM4 (X₁, Yfun X₁) hp1_K).trans ((le_max_right M3 M4).trans
          (le_max_right _ _))) he1.le (abs_nonneg _) hM_pos.le
      have h4_eq : 4 * (ε * M_tot) = δ / 2 := by
        dsimp only [ε]
        have hMne : M_tot ≠ 0 := hM_pos.ne'
        field_simp
        ring
      have htri :
          |(dxPsi ξ' (Yfun X₂) - dxPsi X₁ (Yfun X₁)) * dyPhi X₁ η +
            dxPsi X₁ (Yfun X₁) * (dyPhi X₁ η - dyPhi X₁ (Yfun X₁)) -
            (dyPsi X₁ η' - dyPsi X₁ (Yfun X₁)) * dxPhi ξ (Yfun X₂) -
            dyPsi X₁ (Yfun X₁) * (dxPhi ξ (Yfun X₂) - dxPhi X₁ (Yfun X₁))| ≤
            4 * (ε * M_tot) := by
        calc _ ≤ |(dxPsi ξ' (Yfun X₂) - dxPsi X₁ (Yfun X₁)) * dyPhi X₁ η +
                dxPsi X₁ (Yfun X₁) * (dyPhi X₁ η - dyPhi X₁ (Yfun X₁)) -
                (dyPsi X₁ η' - dyPsi X₁ (Yfun X₁)) * dxPhi ξ (Yfun X₂)| +
                |dyPsi X₁ (Yfun X₁) * (dxPhi ξ (Yfun X₂) - dxPhi X₁ (Yfun X₁))| := abs_sub _ _
          _ ≤ |(dxPsi ξ' (Yfun X₂) - dxPsi X₁ (Yfun X₁)) * dyPhi X₁ η +
                dxPsi X₁ (Yfun X₁) * (dyPhi X₁ η - dyPhi X₁ (Yfun X₁))| +
                |(dyPsi X₁ η' - dyPsi X₁ (Yfun X₁)) * dxPhi ξ (Yfun X₂)| +
                |dyPsi X₁ (Yfun X₁) * (dxPhi ξ (Yfun X₂) - dxPhi X₁ (Yfun X₁))| := by
              gcongr; exact abs_sub _ _
          _ ≤ |(dxPsi ξ' (Yfun X₂) - dxPsi X₁ (Yfun X₁)) * dyPhi X₁ η| +
                |dxPsi X₁ (Yfun X₁) * (dyPhi X₁ η - dyPhi X₁ (Yfun X₁))| +
                |(dyPsi X₁ η' - dyPsi X₁ (Yfun X₁)) * dxPhi ξ (Yfun X₂)| +
                |dyPsi X₁ (Yfun X₁) * (dxPhi ξ (Yfun X₂) - dxPhi X₁ (Yfun X₁))| := by
              gcongr; exact abs_add_le _ _
          _ ≤ 4 * (ε * M_tot) := by linarith
      linarith
    have hnum_neg_mvt : dxPsi ξ' (Yfun X₂) * dyPhi X₁ η - dyPsi X₁ η' * dxPhi ξ (Yfun X₂) < 0 := by
      have h1 := (abs_lt.mp hdiff_bound).2
      have h2 := hnum_le X₁ hX₁
      linarith
    have hdy_pos : 0 < dyPhi X₁ η := hphi_y_pos X₁ η (hK_sub hη_K)
    have hF_mul : dyPhi X₁ η * (psi X₂ (Yfun X₂) - psi X₁ (Yfun X₁)) =
        (dxPsi ξ' (Yfun X₂) * dyPhi X₁ η - dyPsi X₁ η' * dxPhi ξ (Yfun X₂)) * (X₂ - X₁) := by
      have hF : psi X₂ (Yfun X₂) - psi X₁ (Yfun X₁) =
          dxPsi ξ' (Yfun X₂) * (X₂ - X₁) + dyPsi X₁ η' * (Yfun X₂ - Yfun X₁) := by
        linarith
      rw [hF]
      have hY_eq : dyPhi X₁ η * (Yfun X₂ - Yfun X₁) = -dxPhi ξ (Yfun X₂) * (X₂ - X₁) := by
        linarith
      calc dyPhi X₁ η * (dxPsi ξ' (Yfun X₂) * (X₂ - X₁) + dyPsi X₁ η' * (Yfun X₂ - Yfun X₁))
          = dxPsi ξ' (Yfun X₂) * dyPhi X₁ η * (X₂ - X₁) +
              dyPsi X₁ η' * (dyPhi X₁ η * (Yfun X₂ - Yfun X₁)) := by ring
        _ = dxPsi ξ' (Yfun X₂) * dyPhi X₁ η * (X₂ - X₁) +
              dyPsi X₁ η' * (-dxPhi ξ (Yfun X₂) * (X₂ - X₁)) := by rw [hY_eq]
        _ = (dxPsi ξ' (Yfun X₂) * dyPhi X₁ η - dyPsi X₁ η' * dxPhi ξ (Yfun X₂)) * (X₂ - X₁) := by
            ring
    have hrhs_neg :
        (dxPsi ξ' (Yfun X₂) * dyPhi X₁ η - dyPsi X₁ η' * dxPhi ξ (Yfun X₂)) * (X₂ - X₁) < 0 :=
      mul_neg_of_neg_of_pos hnum_neg_mvt (sub_pos.mpr h12)
    have hprod_neg : dyPhi X₁ η * (psi X₂ (Yfun X₂) - psi X₁ (Yfun X₁)) < 0 := by linarith
    have hdiff_neg : psi X₂ (Yfun X₂) - psi X₁ (Yfun X₁) < 0 :=
      ((mul_neg_iff.mp hprod_neg).resolve_right fun h ↦ absurd h.1 (not_lt.mpr hdy_pos.le)).2
    linarith
  have hchain : ∀ k : ℕ, k ≤ N →
      (k = 0 ∨ psi (x + (k : ℝ) * hstep) (Yfun (x + (k : ℝ) * hstep)) < psi x (Yfun x)) := by
    intro k
    induction k with
    | zero => intro _; exact Or.inl rfl
    | succ k ih =>
      intro hk
      have hk_le : k ≤ N := Nat.le_of_succ_le hk
      let X₁ : ℝ := x + (k : ℝ) * hstep
      let X₂ : ℝ := x + ((k + 1 : ℕ) : ℝ) * hstep
      have hX₁_mem : X₁ ∈ Set.Icc x u := by
        refine ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hh_pos.le), ?_⟩
        have h1 : (k : ℝ) * hstep ≤ (N : ℝ) * hstep :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk_le) hh_pos.le
        have h2 : (N : ℝ) * hstep = u - x := mul_div_cancel₀ _ (Nat.cast_pos.mpr hN_pos).ne'
        linarith
      have hX₂_mem : X₂ ∈ Set.Icc x u := by
        refine ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hh_pos.le), ?_⟩
        have h1 : ((k + 1 : ℕ) : ℝ) * hstep ≤ (N : ℝ) * hstep :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hh_pos.le
        have h2 : (N : ℝ) * hstep = u - x := mul_div_cancel₀ _ (Nat.cast_pos.mpr hN_pos).ne'
        linarith
      have h12 : X₁ < X₂ := by
        dsimp only [X₁, X₂]
        push_cast
        linarith
      have hdist : X₂ - X₁ < r := by
        have hsub : X₂ - X₁ = hstep := by dsimp only [X₁, X₂]; push_cast; ring
        rw [hsub]
        exact hN_lt
      have hstep_lt := hstep_dec X₁ hX₁_mem X₂ hX₂_mem h12 hdist
      refine Or.inr ?_
      rcases ih hk_le with rfl | hprev
      · have hX1_eq : X₁ = x := by simp [X₁]
        rw [hX1_eq] at hstep_lt
        exact hstep_lt
      · exact hstep_lt.trans hprev
  have hfin := (hchain N le_rfl).resolve_left (Nat.ne_of_gt hN_pos)
  have hNu : x + (N : ℝ) * hstep = u := by
    dsimp only [hstep]
    rw [mul_div_cancel₀ _ (Nat.cast_pos.mpr hN_pos).ne']
    ring
  rw [hNu, hY_u, hY_x] at hfin
  exact hfin

/-- Joint continuity of $(x, y) \mapsto \Psi(x, y)$ on $\mathbb{{R}}^2$. -/
theorem psi_continuous : Continuous (Function.uncurry psi) := by
  have heq : Function.uncurry psi =
      fun p : ℝ × ℝ ↦ ∫ θ in (0 : ℝ)..1,
        (Real.tanh ((1 - θ) * p.2 + θ * p.1) +
          ((1 - θ) * p.2 + θ * p.1) * sechSq ((1 - θ) * p.2 + θ * p.1)) := by
    ext ⟨a, b⟩; exact psi_eq_integral a b
  rw [heq]
  have hg : Continuous fun z : (ℝ × ℝ) × ℝ ↦ (1 - z.2) * z.1.2 + z.2 * z.1.1 :=
    ((continuous_const.sub continuous_snd).mul (continuous_snd.comp continuous_fst)).add
      (continuous_snd.mul (continuous_fst.comp continuous_fst))
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    ((continuous_tanh.comp hg).add (hg.mul (continuous_sechSq.comp hg))) 0 1

/-- Strict boundary inequality $\Psi(u, v) < \Psi(m, m)$ when $\Phi(m, m) = \Phi(u, v)$,
$m > 0$, and $v < u$. -/
theorem psi_lt_psi_of_phi_eq_left_self {m u v : ℝ} (hm : 0 < m) (huv : v < u)
    (hphi : phi m m = phi u v) : psi u v < psi m m := by
  have hmu : m < u := by
    by_contra hle
    push Not at hle
    have h1 := phi_lt_tanh_left huv
    rw [← hphi, phi_self] at h1
    linarith [strictMono_tanh.monotone hle]
  have hvm : v < m := by
    by_contra hle
    push Not at hle
    have h1 := tanh_lt_phi_right huv
    rw [← hphi, phi_self] at h1
    linarith [strictMono_tanh.monotone hle]
  let X₀ : ℝ := (m + u) / 2
  have hmX₀ : m < X₀ := by dsimp only [X₀]; linarith
  have hX₀u : X₀ < u := by dsimp only [X₀]; linarith
  have hphi_mono_r : ∀ z : ℝ, StrictMono (fun s : ℝ ↦ phi z s) := fun z s₁ s₂ hs ↦ by
    dsimp only
    rw [phi_symm z s₁, phi_symm z s₂]
    exact phi_strictMono_left z hs
  have hcont_Y : ∀ X ∈ Set.Icc m u, ContinuousOn (fun s : ℝ ↦ phi X s) (Set.Icc v m) := fun X _ ↦
    (phi_continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
  have hY_ex : ∀ X ∈ Set.Ioo m X₀, ∃ Y ∈ Set.Ioo v m, phi X Y = phi m m := by
    intro X hX
    have hlo : phi X v < phi m m := by
      rw [hphi]; exact phi_strictMono_left v (hX.2.trans hX₀u)
    have hhi : phi m m < phi X m := phi_strictMono_left m hX.1
    obtain ⟨Y, hY_mem, hY_eq⟩ :=
      intermediate_value_Ioo hvm.le (hcont_Y X ⟨hX.1.le, hX.2.le.trans hX₀u.le⟩) ⟨hlo, hhi⟩
    exact ⟨Y, hY_mem, hY_eq⟩
  obtain ⟨Y₀, hY₀_mem, hY₀_eq⟩ := hY_ex ((m + X₀) / 2) ⟨by linarith, by linarith⟩
  have hY₀_pos_sum : 0 < (m + X₀) / 2 + Y₀ := by
    by_contra hle
    push Not at hle
    have hnonpos : phi ((m + X₀) / 2) Y₀ ≤ 0 := by
      rw [phi_eq_integral_tanh]
      have hcont_rev : Continuous fun θ : ℝ ↦
          Real.tanh ((1 - (1 - θ)) * Y₀ + (1 - θ) * ((m + X₀) / 2)) :=
        continuous_tanh.comp
          (((continuous_const.sub (continuous_const.sub continuous_id)).mul continuous_const).add
            ((continuous_const.sub continuous_id).mul continuous_const))
      have hcont : Continuous fun θ : ℝ ↦ Real.tanh ((1 - θ) * Y₀ + θ * ((m + X₀) / 2)) :=
        continuous_tanh_convexComb _ _
      have hsplit := (intervalIntegral.integral_add_adjacent_intervals
        (a := (0 : ℝ)) (b := 1 / 2) (c := 1) (μ := MeasureTheory.volume)
        (hcont.intervalIntegrable 0 (1 / 2)) (hcont.intervalIntegrable (1 / 2) 1)).symm
      have hcomp : ∫ θ in (1 / 2 : ℝ)..1, Real.tanh ((1 - θ) * Y₀ + θ * ((m + X₀) / 2)) =
          ∫ θ in (0 : ℝ)..1 / 2, Real.tanh ((1 - (1 - θ)) * Y₀ + (1 - θ) * ((m + X₀) / 2)) := by
        calc ∫ θ in (1 / 2 : ℝ)..1, Real.tanh ((1 - θ) * Y₀ + θ * ((m + X₀) / 2))
            = ∫ θ in (1 - 1 / 2 : ℝ)..1 - 0, Real.tanh ((1 - θ) * Y₀ + θ * ((m + X₀) / 2)) := by
                norm_num
          _ = ∫ θ in (0 : ℝ)..1 / 2,
                Real.tanh ((1 - (1 - θ)) * Y₀ + (1 - θ) * ((m + X₀) / 2)) :=
                (intervalIntegral.integral_comp_sub_left
                  (fun θ : ℝ ↦ Real.tanh ((1 - θ) * Y₀ + θ * ((m + X₀) / 2)))
                  (a := (0 : ℝ)) (b := 1 / 2) 1).symm
      rw [hsplit, hcomp, add_comm, ← intervalIntegral.integral_add
        (hcont_rev.intervalIntegrable 0 (1 / 2)) (hcont.intervalIntegrable 0 (1 / 2))]
      rw [← neg_nonneg, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_nonneg (by norm_num) fun θ _ ↦ ?_
      have hsumθ : ((1 - (1 - θ)) * Y₀ + (1 - θ) * ((m + X₀) / 2)) +
          ((1 - θ) * Y₀ + θ * ((m + X₀) / 2)) = (m + X₀) / 2 + Y₀ := by ring
      have hle_neg : (1 - (1 - θ)) * Y₀ + (1 - θ) * ((m + X₀) / 2) ≤
          -((1 - θ) * Y₀ + θ * ((m + X₀) / 2)) := by linarith
      have hth := strictMono_tanh.monotone hle_neg
      rw [Real.tanh_neg] at hth
      linarith
    have hc_pos : 0 < phi m m := by
      rw [phi_self, ← Real.tanh_zero]
      exact strictMono_tanh hm
    linarith
  have hlt1 : psi u v < psi ((m + X₀) / 2) Y₀ :=
    psi_lt_psi_of_phi_eq (hY₀_mem.2.trans (by linarith)) hY₀_pos_sum
      (hY₀_eq.trans hphi) (by linarith)
  have hgap : 0 < psi ((m + X₀) / 2) Y₀ - psi u v := sub_pos.mpr hlt1
  have hcont_m : ContinuousAt (Function.uncurry psi) (m, m) := psi_continuous.continuousAt
  rw [Metric.continuousAt_iff] at hcont_m
  obtain ⟨δm, hδm_pos, hδm⟩ := hcont_m (psi ((m + X₀) / 2) Y₀ - psi u v) hgap
  let X₁ : ℝ := m + min ((X₀ - m) / 3) (δm / 3)
  have hmX₁ : m < X₁ := by
    dsimp only [X₁]
    have : 0 < min ((X₀ - m) / 3) (δm / 3) := lt_min (by linarith) (by linarith)
    linarith
  have hX₁_lt : X₁ < (m + X₀) / 2 := by
    dsimp only [X₁]
    have : min ((X₀ - m) / 3) (δm / 3) ≤ (X₀ - m) / 3 := min_le_left _ _
    linarith
  have hX₁_lo : phi X₁ (m - δm / 2) < phi m m := by
    have h1 : phi X₁ (m - δm / 2) < phi X₁ (2 * m - X₁) := by
      refine hphi_mono_r X₁ ?_
      dsimp only [X₁]
      have : min ((X₀ - m) / 3) (δm / 3) ≤ δm / 3 := min_le_right _ _
      linarith
    have h2 : phi X₁ (2 * m - X₁) < phi m m := by
      have heq1 : m + (X₁ - m) = X₁ := by ring
      have heq2 : m - (X₁ - m) = 2 * m - X₁ := by ring
      have hphi_sub : phi X₁ (2 * m - X₁) = phi (m + (X₁ - m)) (m - (X₁ - m)) := by
        rw [heq1, heq2]
      have h0 : phi m m = phi (m + 0) (m - 0) := by simp
      rw [hphi_sub, h0]
      exact phi_add_sub_strictAnti hm le_rfl (sub_nonneg.mpr hmX₁.le) (sub_pos.mpr hmX₁)
    exact h1.trans h2
  have hX₁_hi : phi m m < phi X₁ m := phi_strictMono_left m hmX₁
  have hcont_r1 : ContinuousOn (fun s : ℝ ↦ phi X₁ s) (Set.Icc (m - δm / 2) m) :=
    (phi_continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
  obtain ⟨Y₁, hY₁_mem, hY₁_eq⟩ := intermediate_value_Ioo (by linarith : m - δm / 2 ≤ m)
    hcont_r1 ⟨hX₁_lo, hX₁_hi⟩
  have hY₁_pos_sum : 0 < X₁ + Y₁ := by
    by_contra hle
    push Not at hle
    have hnonpos : phi X₁ Y₁ ≤ 0 := by
      rw [phi_eq_integral_tanh]
      have hcont_rev : Continuous fun θ : ℝ ↦ Real.tanh ((1 - (1 - θ)) * Y₁ + (1 - θ) * X₁) :=
        continuous_tanh.comp
          (((continuous_const.sub (continuous_const.sub continuous_id)).mul continuous_const).add
            ((continuous_const.sub continuous_id).mul continuous_const))
      have hcont : Continuous fun θ : ℝ ↦ Real.tanh ((1 - θ) * Y₁ + θ * X₁) :=
        continuous_tanh_convexComb _ _
      have hsplit := (intervalIntegral.integral_add_adjacent_intervals
        (a := (0 : ℝ)) (b := 1 / 2) (c := 1) (μ := MeasureTheory.volume)
        (hcont.intervalIntegrable 0 (1 / 2)) (hcont.intervalIntegrable (1 / 2) 1)).symm
      have hcomp : ∫ θ in (1 / 2 : ℝ)..1, Real.tanh ((1 - θ) * Y₁ + θ * X₁) =
          ∫ θ in (0 : ℝ)..1 / 2, Real.tanh ((1 - (1 - θ)) * Y₁ + (1 - θ) * X₁) := by
        calc ∫ θ in (1 / 2 : ℝ)..1, Real.tanh ((1 - θ) * Y₁ + θ * X₁)
            = ∫ θ in (1 - 1 / 2 : ℝ)..1 - 0, Real.tanh ((1 - θ) * Y₁ + θ * X₁) := by
                norm_num
          _ = ∫ θ in (0 : ℝ)..1 / 2, Real.tanh ((1 - (1 - θ)) * Y₁ + (1 - θ) * X₁) :=
                (intervalIntegral.integral_comp_sub_left
                  (fun θ : ℝ ↦ Real.tanh ((1 - θ) * Y₁ + θ * X₁))
                  (a := (0 : ℝ)) (b := 1 / 2) 1).symm
      rw [hsplit, hcomp, add_comm, ← intervalIntegral.integral_add
        (hcont_rev.intervalIntegrable 0 (1 / 2)) (hcont.intervalIntegrable 0 (1 / 2))]
      rw [← neg_nonneg, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_nonneg (by norm_num) fun θ _ ↦ ?_
      have hsumθ : ((1 - (1 - θ)) * Y₁ + (1 - θ) * X₁) +
          ((1 - θ) * Y₁ + θ * X₁) = X₁ + Y₁ := by ring
      have hle_neg : (1 - (1 - θ)) * Y₁ + (1 - θ) * X₁ ≤ -((1 - θ) * Y₁ + θ * X₁) := by
        linarith
      have hth := strictMono_tanh.monotone hle_neg
      rw [Real.tanh_neg] at hth
      linarith
    have hc_pos : 0 < phi m m := by
      rw [phi_self, ← Real.tanh_zero]
      exact strictMono_tanh hm
    linarith
  have hlt2 : psi ((m + X₀) / 2) Y₀ < psi X₁ Y₁ :=
    psi_lt_psi_of_phi_eq (hY₁_mem.2.trans hmX₁)
      hY₁_pos_sum (hY₁_eq.trans hY₀_eq.symm) hX₁_lt
  have hdist_m : dist (X₁, Y₁) (m, m) < δm := by
    rw [Prod.dist_eq, max_lt_iff]
    constructor
    · rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hmX₁)]
      dsimp only [X₁]
      have : min ((X₀ - m) / 3) (δm / 3) ≤ δm / 3 := min_le_right _ _
      linarith
    · rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hY₁_mem.2)]
      linarith [hY₁_mem.1]
  have hclose := hδm hdist_m
  rw [Real.dist_eq, abs_lt] at hclose
  dsimp only [Function.uncurry] at hclose
  linarith [hclose.1]


end Papers.arxiv_2408_07658
