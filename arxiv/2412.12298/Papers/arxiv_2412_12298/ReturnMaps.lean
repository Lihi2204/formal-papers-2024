module

/- Source paper attribution (adapted work):
Adapted from Kateryna Nechyporenko, Peter Ashwin, and Krasimira Tsaneva-Atanasova,
"A Novel Route to Oscillations via non-central SNICeroclinic Bifurcation: Unfolding the
Separatrix Loop Between a Saddle-Node and a Saddle", arXiv:2412.12298
(https://arxiv.org/abs/2412.12298; SIAM J. Appl. Dyn. Syst., DOI: 10.1137/24m1719438).
Copyright © 2024–2026 Kateryna Nechyporenko, Peter Ashwin, and Krasimira Tsaneva-Atanasova.
Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/;
legalcode: https://creativecommons.org/licenses/by/4.0/legalcode).
This Lean 4 formalization is an AI-generated adapted work, provided without warranties
(see Section 5 of CC BY 4.0), and does not imply endorsement by the original authors. -/

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2412_12298.LocalMaps

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Global Transition Maps, Poincaré Return Maps, and Loop Realizations

Formalization of the affine global transition maps (`T₂₃`, `T₄₁`, Section 3.5), the four
Poincaré return maps (`R₁`, `R₂`, `R₃`, `R₄`, Section 3.6), semi-conjugacy and fixed-point
transport, monotonicity/Lipschitz composition estimates, and explicit 4-stage continuous-time
planar trajectory realizations (periodic orbits, non-central SNIC, homoclinic loop to `p₂`,
and bidirectional heteroclinic loops) in `EuclideanSpace ℝ (Fin 2)` for Nechyporenko, Ashwin,
and Tsaneva-Atanasova, *A Novel Route to Oscillations via non-central SNICeroclinic Bifurcation:
Unfolding the Separatrix Loop Between a Saddle-Node and a Saddle* (arXiv:2412.12298).

## Main declarations

- **Global transition maps (Section 3.5)**: `t23`, `t41`, `t23_canon`, `t41_canon`,
  `strictAnti_t23`, `strictAnti_t41`, `lipschitzWith_t23`, `lipschitzWith_t41`.
- **Poincaré return maps (Section 3.6)**: `returnMap1`, `returnMap2`, `returnMap3`, `returnMap4`,
  `t23_comp_t12_comp_returnMap1`, `t41_comp_t34_comp_returnMap3`,
  `t12_comp_t41_comp_returnMap4`, `t34_comp_t23_comp_returnMap2`,
  `isFixedPt_returnMap3_of_isFixedPt_returnMap1`,
  `isFixedPt_returnMap1_of_isFixedPt_returnMap3`,
  `isFixedPt_returnMap2_of_isFixedPt_returnMap4`,
  `isFixedPt_returnMap4_of_isFixedPt_returnMap2`, `returnMap3_zero`,
  `returnMap1_zero_at_zero`, `returnMap1_sqrt_at_pos`.
- **Regularity, monotonicity, and contraction composition**: `continuous_returnMap1`,
  `continuous_returnMap3`, `continuousOn_returnMap1`, `continuousOn_returnMap3`,
  `returnMap1_strictMonoOn`, `returnMap3_strictMonoOn`, `lipschitzOnWith_returnMap1`,
  `lipschitzOnWith_returnMap3`, `lipschitzOnWith_returnMap1_of_t34_lipschitz`,
  `lipschitzOnWith_returnMap3_of_t12_lipschitz`,
  `exists_eta_lipschitzOnWith_returnMap3_of_mapsTo`,
  `exists_eta_lipschitzOnWith_returnMap3`.
- **4-stage planar loop realizations**: `toAmbientU2`, `isometry_toAmbientU2`,
  `toAmbientU2_sigma3`, `toAmbientU2_sigma4`, `toAmbientU2_saddle_ode`,
  `corridor23Trajectory`, `corridor23Trajectory_hasDerivAt`, `corridor23Trajectory_zero`,
  `corridor23Trajectory_one`, `corridor41Trajectory`, `continuous_corridor41Trajectory`,
  `corridor41Trajectory_hasDerivAt`, `corridor41Trajectory_zero`, `corridor41Trajectory_pi`,
  `tau12`, `snTrajectory`, `saddleTrajectory`, `planarLoopPeriod`, `planarLoopCycle`,
  `planarLoopCycle_spec`, `planarLoopOrbit`, `planarLoopOrbit_periodic_of_isFixedPt_returnMap1`,
  `planarLoopNonCentralSnic_of_returnMap1_zero`, `planarLoopHomoclinicP2_of_returnMap3_zero`,
  `planarLoopHeteroclinic_of_params`.

## Source correspondence

Corresponds to `main-rev.tex`:
- Section 3.5 (lines 405–416): `t23`, `t41`, `t23_canon`, `t41_canon`, `strictAnti_t23`,
  `strictAnti_t41`, `lipschitzWith_t23`, `lipschitzWith_t41`.
- Section 3.6 (lines 417–423): `returnMap1`, `returnMap2`, `returnMap3`, `returnMap4`,
  semi-conjugacies, and fixed-point transport.
- Section 4 (lines 444–530): separatrix evaluations `returnMap3_zero`,
  `returnMap1_zero_at_zero`, `returnMap1_sqrt_at_pos`, contraction composition
  `exists_eta_lipschitzOnWith_returnMap3`, and explicit continuous-time trajectory
  realizations (`planarLoopOrbit_periodic_of_isFixedPt_returnMap1`,
  `planarLoopNonCentralSnic_of_returnMap1_zero`, `planarLoopHomoclinicP2_of_returnMap3_zero`,
  `planarLoopHeteroclinic_of_params`).

-/

@[expose] public section

namespace Papers.arxiv_2412_12298

open Filter Function Metric Set Topology
open scoped Asymptotics InnerProductSpace NNReal Real

local notation "E₂" => EuclideanSpace ℝ (Fin 2)

/-! ### Private calculus, gluing, and asymptotic helpers -/
section Helpers

private noncomputable def coordProj (i : Fin 2) : E₂ →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toContinuousLinearEquiv.toContinuousLinearMap

private lemma coordProj_apply (i : Fin 2) (v : E₂) : coordProj i v = v i := rfl

private lemma hasDerivAt_vec2 {g₁ g₂ : ℝ → ℝ} {g₁' g₂' t : ℝ}
    (hg₁ : HasDerivAt g₁ g₁' t) (hg₂ : HasDerivAt g₂ g₂' t) :
    HasDerivAt (fun s ↦ vec2 (g₁ s) (g₂ s)) (vec2 g₁' g₂') t := by
  have hfn : (fun s ↦ vec2 (g₁ s) (g₂ s)) =
      (fun s ↦ g₁ s • vec2 1 0) + (fun s ↦ g₂ s • vec2 0 1) := by
    ext s i; fin_cases i <;> simp
  rw [hfn]; simpa using (hg₁.smul_const (vec2 1 0)).add (hg₂.smul_const (vec2 0 1))

private lemma hasDerivAt_const_mul_exp (c r t : ℝ) :
    HasDerivAt (fun s ↦ c * Real.exp (r * s)) (r * (c * Real.exp (r * t))) t :=
  ((((hasDerivAt_id' t).const_mul r).exp).const_mul c).congr_deriv (by ring)

private lemma hasDerivAt_recip_orbit {x₀ t : ℝ} (hden : 1 - x₀ * t ≠ 0) :
    HasDerivAt (fun s ↦ x₀ / (1 - x₀ * s)) ((x₀ / (1 - x₀ * t)) ^ 2) t := by
  have hlin : HasDerivAt (fun s ↦ 1 - x₀ * s) (-x₀) t :=
    (((hasDerivAt_id' t).const_mul x₀).const_sub (1 : ℝ)).congr_deriv (by ring)
  convert (hasDerivAt_const t x₀).fun_div hlin hden using 1; field_simp [hden]; ring

private lemma norm_vec2_zero (y : ℝ) : ‖vec2 0 y‖ = |y| := by
  have h1 : ‖vec2 0 1‖ = (1 : ℝ) := by
    rw [vec2_def, PiLp.norm_eq_of_L2]; simp [Fin.sum_univ_two]
  rw [show vec2 0 y = y • vec2 0 1 by simp, norm_smul, Real.norm_eq_abs, h1, mul_one]

private lemma norm_vec2_fst (x : ℝ) : ‖vec2 x 0‖ = |x| := by
  have h1 : ‖vec2 1 0‖ = (1 : ℝ) := by
    rw [vec2_def, PiLp.norm_eq_of_L2]; simp [Fin.sum_univ_two]
  rw [show vec2 x 0 = x • vec2 1 0 by simp, norm_smul, Real.norm_eq_abs, h1, mul_one]

private lemma continuousOn_shift_Icc {α : Type*} [TopologicalSpace α] {f : ℝ → α} {a d : ℝ}
    (hf : ContinuousOn f (Icc 0 d)) : ContinuousOn (fun t ↦ f (t - a)) (Icc a (a + d)) :=
  hf.comp (continuousOn_id.sub continuousOn_const) fun _ ht ↦
    ⟨sub_nonneg.mpr ht.1, by linarith [ht.2]⟩

private lemma continuousOn_ite_Icc {α : Type*} [TopologicalSpace α] {f₁ f₂ : ℝ → α}
    {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (hf₁ : ContinuousOn f₁ (Icc a b))
    (hf₂ : ContinuousOn f₂ (Icc b c)) (hglue : f₁ b = f₂ b) :
    ContinuousOn (fun t ↦ if t ≤ b then f₁ t else f₂ t) (Icc a c) := by
  let g : ℝ → α := fun t ↦ if t ≤ b then f₁ t else f₂ t
  have hg₁ : ContinuousOn g (Icc a b) := hf₁.congr fun t ht ↦ ite_eq_left ht.2
  have hg₂ : ContinuousOn g (Icc b c) := hf₂.congr fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | hlt
    · exact (ite_eq_left le_rfl).trans hglue
    · exact ite_eq_right (not_le_of_gt hlt)
  rw [← Icc_union_Icc_eq_Icc hab hbc]
  exact hg₁.union_of_isClosed hg₂ isClosed_Icc isClosed_Icc

private lemma continuousOn_ite3_Icc {α : Type*} [TopologicalSpace α] {f₁ f₂ f₃ : ℝ → α}
    {a b c d : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (hf₁ : ContinuousOn f₁ (Icc a b)) (hf₂ : ContinuousOn f₂ (Icc b c))
    (hf₃ : ContinuousOn f₃ (Icc c d)) (hg₁ : f₁ b = f₂ b) (hg₂ : f₂ c = f₃ c) :
    ContinuousOn (fun t ↦ if t ≤ b then f₁ t else if t ≤ c then f₂ t else f₃ t) (Icc a d) := by
  refine continuousOn_ite_Icc hab (hbc.trans hcd) hf₁ (continuousOn_ite_Icc hbc hcd hf₂ hf₃ hg₂) ?_
  rw [ite_eq_left hbc, hg₁]

private lemma continuous_ite_le {α : Type*} [TopologicalSpace α] {f₁ f₂ : ℝ → α} {b : ℝ}
    (hf₁ : ContinuousOn f₁ (Iic b)) (hf₂ : ContinuousOn f₂ (Ici b)) (hglue : f₁ b = f₂ b) :
    Continuous (fun t ↦ if t ≤ b then f₁ t else f₂ t) := by
  let g : ℝ → α := fun t ↦ if t ≤ b then f₁ t else f₂ t
  have hg₁ : ContinuousOn g (Iic b) := hf₁.congr fun t ht ↦ ite_eq_left ht
  have hg₂ : ContinuousOn g (Ici b) := hf₂.congr fun t ht ↦ by
    rcases eq_or_lt_of_le ht with rfl | hlt
    · exact (ite_eq_left le_rfl).trans hglue
    · exact ite_eq_right (not_le_of_gt hlt)
  rw [← continuousOn_univ, ← Iic_union_Ici (a := b)]
  exact hg₁.union_of_isClosed hg₂ isClosed_Iic isClosed_Ici

private lemma ite3_spec {α : Type*} [TopologicalSpace α] {γ γb γm γf : ℝ → α} {a b : ℝ}
    (hγ : γ = fun t ↦ if t ≤ a then γb t else if t ≤ b then γm t else γf t)
    (hab : a ≤ b) (hb : ContinuousOn γb (Iic a)) (hm : ContinuousOn γm (Icc a b))
    (hf : ContinuousOn γf (Ici b)) (h₁ : γb a = γm a) (h₂ : γm b = γf b) :
    Continuous γ ∧ (∀ t ≤ a, γ t = γb t) ∧ (∀ t ≥ b, γ t = γf t) ∧
    (∀ t₀ < a, γ =ᶠ[𝓝 t₀] γb) ∧ (∀ t₀ > b, γ =ᶠ[𝓝 t₀] γf) := by
  subst hγ
  have hright : ContinuousOn (fun t ↦ if t ≤ b then γm t else γf t) (Ici a) := by
    rw [← Icc_union_Ici_eq_Ici hab]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Ici
    · exact hm.congr fun t ht ↦ ite_eq_left ht.2
    · exact hf.congr fun t ht ↦ by
        rcases eq_or_lt_of_le ht with rfl | hlt
        · exact (ite_eq_left le_rfl).trans h₂
        · exact ite_eq_right (not_le_of_gt hlt)
  have hcont : Continuous (fun t ↦ if t ≤ a then γb t else if t ≤ b then γm t else γf t) :=
    continuous_ite_le hb hright (by rw [ite_eq_left hab, h₁])
  have hle : ∀ t ≤ a, (if t ≤ a then γb t else if t ≤ b then γm t else γf t) = γb t :=
    fun t ht ↦ ite_eq_left ht
  have hge : ∀ t ≥ b, (if t ≤ a then γb t else if t ≤ b then γm t else γf t) = γf t :=
    fun t ht ↦ by
      rcases eq_or_lt_of_le ht with rfl | hgt
      · split_ifs with h1
        · obtain rfl := le_antisymm h1 hab; exact h₁.trans h₂
        · exact h₂
      · split_ifs <;> first | linarith | rfl
  refine ⟨hcont, hle, hge,
    fun t₀ ht₀ ↦ Filter.eventually_of_mem (Iio_mem_nhds ht₀) fun t ht ↦ hle t (mem_Iio.mp ht).le,
    fun t₀ ht₀ ↦ Filter.eventually_of_mem (Ioi_mem_nhds ht₀) fun t ht ↦ hge t (mem_Ioi.mp ht).le⟩

private lemma continuous_periodicExtend {α : Type*} [TopologicalSpace α] {g : ℝ → α} {T : ℝ}
    (hT : 0 < T) (hg : ContinuousOn g (Icc 0 T)) (hper : g T = g 0) :
    Continuous (fun t ↦ g (t - (Int.floor (t / T) : ℝ) * T)) := by
  let F : ℝ → α := fun t ↦ g (t - (Int.floor (t / T) : ℝ) * T)
  have hmem : ∀ (k : ℤ) (t : ℝ), t ∈ Ioo ((k : ℝ) * T) (((k + 1 : ℤ) : ℝ) * T) →
      Int.floor (t / T) = k := fun k t ht ↦ by
    rw [Int.floor_eq_iff]; rw [Int.cast_add, Int.cast_one] at ht
    exact ⟨(le_div_iff₀ hT).mpr ht.1.le, (div_lt_iff₀ hT).mpr ht.2⟩
  rw [continuous_iff_continuousAt]; intro t₀
  set k : ℤ := Int.floor (t₀ / T)
  have hk_le : (k : ℝ) * T ≤ t₀ := (le_div_iff₀ hT).mp (Int.floor_le (t₀ / T))
  have hk_lt : t₀ < ((k + 1 : ℤ) : ℝ) * T := by
    rw [Int.cast_add, Int.cast_one, ← div_lt_iff₀ hT]; exact Int.lt_floor_add_one (t₀ / T)
  rcases eq_or_lt_of_le hk_le with h_eq | h_lt
  · have hF0 : F t₀ = g 0 := by
      dsimp only [F]; change g (t₀ - (k : ℝ) * T) = g 0; rw [← h_eq, sub_self]
    have hright : ContinuousWithinAt F (Ici t₀) t₀ := by
      have hIco : Ico t₀ (((k + 1 : ℤ) : ℝ) * T) ∈ 𝓝[Ici t₀] t₀ := Ico_mem_nhdsGE hk_lt
      have hmaps : MapsTo (fun t ↦ t - (k : ℝ) * T)
          (Ico t₀ (((k + 1 : ℤ) : ℝ) * T)) (Icc 0 T) := fun t ht ↦ by
        have ht2 := ht.2; rw [Int.cast_add, Int.cast_one] at ht2
        exact ⟨by linarith [ht.1, h_eq], by linarith⟩
      have hsub_c : ContinuousWithinAt (fun t : ℝ ↦ t - (k : ℝ) * T)
          (Ico t₀ (((k + 1 : ℤ) : ℝ) * T)) t₀ :=
        (continuous_id.sub continuous_const).continuousWithinAt
      have hsub := ((hg 0 (left_mem_Icc.mpr hT.le)).comp_of_eq hsub_c hmaps
        (by rw [← h_eq, sub_self])).mono_of_mem_nhdsWithin hIco
      refine hsub.congr_of_eventuallyEq (Filter.eventually_of_mem hIco fun t ht ↦ ?_) rfl
      rcases eq_or_lt_of_le ht.1 with rfl | hgt
      · rfl
      · dsimp only [Function.comp_def, F]; rw [hmem k t ⟨by linarith, ht.2⟩]
    have hleft : ContinuousWithinAt F (Iic t₀) t₀ := by
      have hk1_lt : ((k - 1 : ℤ) : ℝ) * T < t₀ := by
        rw [Int.cast_sub, Int.cast_one, ← h_eq]; nlinarith
      have hIoc : Ioc (((k - 1 : ℤ) : ℝ) * T) t₀ ∈ 𝓝[Iic t₀] t₀ := Ioc_mem_nhdsLE hk1_lt
      have hmaps : MapsTo (fun t ↦ t - ((k - 1 : ℤ) : ℝ) * T)
          (Ioc (((k - 1 : ℤ) : ℝ) * T) t₀) (Icc 0 T) := fun t ht ↦ by
        have ht1 := ht.1; have ht2 := ht.2; rw [Int.cast_sub, Int.cast_one] at ht1 ⊢
        exact ⟨by linarith, by linarith [h_eq]⟩
      have hTeq : t₀ - ((k - 1 : ℤ) : ℝ) * T = T := by rw [Int.cast_sub, Int.cast_one]; linarith
      have hsub_c : ContinuousWithinAt (fun t : ℝ ↦ t - ((k - 1 : ℤ) : ℝ) * T)
          (Ioc (((k - 1 : ℤ) : ℝ) * T) t₀) t₀ :=
        (continuous_id.sub continuous_const).continuousWithinAt
      have hsub := ((hg T (right_mem_Icc.mpr hT.le)).comp_of_eq hsub_c hmaps
        hTeq).mono_of_mem_nhdsWithin hIoc
      have hval : F t₀ = (g ∘ fun t ↦ t - ((k - 1 : ℤ) : ℝ) * T) t₀ := by
        dsimp only [Function.comp_def]; rw [hTeq, hper, hF0]
      refine hsub.congr_of_eventuallyEq (Filter.eventually_of_mem hIoc fun t ht ↦ ?_) hval
      rcases eq_or_lt_of_le ht.2 with rfl | hlt
      · exact hval
      · have hlt' : t < ((k - 1 + 1 : ℤ) : ℝ) * T := by
          rw [show (k - 1 + 1 : ℤ) = k by ring]; linarith
        dsimp only [Function.comp_def, F]; rw [hmem (k - 1) t ⟨ht.1, hlt'⟩]
    rw [← continuousWithinAt_univ, ← Iic_union_Ici (a := t₀)]; exact hleft.union hright
  · have hIoo : Ioo ((k : ℝ) * T) (((k + 1 : ℤ) : ℝ) * T) ∈ 𝓝 t₀ := Ioo_mem_nhds h_lt hk_lt
    have hev : F =ᶠ[𝓝 t₀] fun t ↦ g (t - (k : ℝ) * T) :=
      Filter.eventually_of_mem hIoo fun t ht ↦ by dsimp only [F]; rw [hmem k t ht]
    have hpt : t₀ - (k : ℝ) * T ∈ Ioo 0 T := by
      rw [Int.cast_add, Int.cast_one] at hk_lt; exact ⟨by linarith, by linarith⟩
    have hg_at : ContinuousAt g (t₀ - (k : ℝ) * T) :=
      (hg (t₀ - (k : ℝ) * T) (Ioo_subset_Icc_self hpt)).continuousAt
        (Filter.mem_of_superset (Ioo_mem_nhds hpt.1 hpt.2) Ioo_subset_Icc_self)
    have hsub_at : ContinuousAt (fun t : ℝ ↦ t - (k : ℝ) * T) t₀ :=
      (continuous_id.sub continuous_const).continuousAt
    exact (hg_at.comp_of_eq hsub_at rfl).congr hev.symm

private lemma periodic_periodicExtend {α : Type*} {g : ℝ → α} {T : ℝ} (hT : 0 < T) :
    Function.Periodic (fun t ↦ g (t - (Int.floor (t / T) : ℝ) * T)) T := by
  intro t; have hdiv : (t + T) / T = t / T + 1 := by field_simp [hT.ne']
  dsimp only; rw [hdiv, Int.floor_add_one, Int.cast_add, Int.cast_one]; congr 1; ring

private lemma isBigO_norm_exp_atTop {γ : ℝ → E₂} {p : E₂} {r C T₀ : ℝ}
    (hnorm : ∀ t ≥ T₀, ‖γ t - p‖ = C * Real.exp (r * t)) :
    (fun t : ℝ ↦ ‖γ t - p‖ * Real.exp (-r * t)) =O[atTop] (1 : ℝ → ℝ) := by
  refine Asymptotics.isBigO_iff.mpr ⟨|C|, eventually_atTop.mpr ⟨T₀, fun t ht ↦ ?_⟩⟩
  rw [hnorm t ht, mul_assoc, ← Real.exp_add, show r * t + -r * t = 0 by ring, Real.exp_zero,
    mul_one, Real.norm_eq_abs, Pi.one_apply, norm_one, mul_one]

private lemma isBigO_norm_exp_atBot {γ : ℝ → E₂} {p : E₂} {r C T₀ : ℝ}
    (hnorm : ∀ t ≤ T₀, ‖γ t - p‖ ≤ C * Real.exp (r * t)) :
    (fun t : ℝ ↦ ‖γ t - p‖ * Real.exp (-r * t)) =O[atBot] (1 : ℝ → ℝ) := by
  refine Asymptotics.isBigO_iff.mpr ⟨C, eventually_atBot.mpr ⟨T₀, fun t ht ↦ ?_⟩⟩
  rw [Real.norm_eq_abs, abs_mul, abs_norm, abs_of_pos (Real.exp_pos _),
    Pi.one_apply, norm_one, mul_one]
  calc ‖γ t - p‖ * Real.exp (-r * t)
      ≤ (C * Real.exp (r * t)) * Real.exp (-r * t) :=
        mul_le_mul_of_nonneg_right (hnorm t ht) (Real.exp_pos _).le
    _ = C := by
        rw [mul_assoc, ← Real.exp_add, show r * t + -r * t = 0 by ring, Real.exp_zero, mul_one]

end Helpers

/-! ### Section 3.5: Global affine transition maps `T₂₃` and `T₄₁` -/
section GlobalMaps

/-- Global affine transition map `T₂₃(y) = a₁ y + μ₂` from `Σ₂` to `Σ₃`. -/
def t23 (a₁ μ₂ y : ℝ) : ℝ := a₁ * y + μ₂
lemma t23_def (a₁ μ₂ y : ℝ) : t23 a₁ μ₂ y = a₁ * y + μ₂ := rfl
@[simp] theorem t23_apply (a₁ μ₂ y : ℝ) : t23 a₁ μ₂ y = a₁ * y + μ₂ := rfl
@[simp high] theorem t23_zero (a₁ μ₂ : ℝ) : t23 a₁ μ₂ 0 = μ₂ := by rw [t23_def]; ring

/-- Canonical orientation-reversing evaluation `t23 (-1) μ₂ y = μ₂ - y`. -/
theorem t23_canon (μ₂ y : ℝ) : t23 (-1) μ₂ y = μ₂ - y := by rw [t23_def]; ring

/-- When `a₁ < 0`, `t23 a₁ μ₂` is strictly antitone on `ℝ`. -/
theorem strictAnti_t23 {a₁ : ℝ} (ha₁ : a₁ < 0) (μ₂ : ℝ) : StrictAnti (t23 a₁ μ₂) :=
  fun _ _ hxy ↦ by simp only [t23_apply]; nlinarith

/-- Global Lipschitz bound `‖a₁‖₊` for `t23 a₁ μ₂`. -/
theorem lipschitzWith_t23 (a₁ μ₂ : ℝ) : LipschitzWith ‖a₁‖₊ (t23 a₁ μ₂) := by
  rw [lipschitzWith_iff_dist_le_mul]; intro x y
  simp only [t23_apply, Real.dist_eq, coe_nnNorm, Real.norm_eq_abs]
  rw [show a₁ * x + μ₂ - (a₁ * y + μ₂) = a₁ * (x - y) by ring, abs_mul]

/-- Global affine transition map `T₄₁(y) = a₂ y + μ₃` from `Σ₄` to `Σ₁`. -/
def t41 (a₂ μ₃ y : ℝ) : ℝ := a₂ * y + μ₃
lemma t41_def (a₂ μ₃ y : ℝ) : t41 a₂ μ₃ y = a₂ * y + μ₃ := rfl
@[simp] theorem t41_apply (a₂ μ₃ y : ℝ) : t41 a₂ μ₃ y = a₂ * y + μ₃ := rfl
@[simp high] theorem t41_zero (a₂ μ₃ : ℝ) : t41 a₂ μ₃ 0 = μ₃ := by rw [t41_def]; ring

/-- Canonical orientation-reversing evaluation `t41 (-1) μ₃ y = μ₃ - y`. -/
theorem t41_canon (μ₃ y : ℝ) : t41 (-1) μ₃ y = μ₃ - y := by rw [t41_def]; ring

/-- When `a₂ < 0`, `t41 a₂ μ₃` is strictly antitone on `ℝ`. -/
theorem strictAnti_t41 {a₂ : ℝ} (ha₂ : a₂ < 0) (μ₃ : ℝ) : StrictAnti (t41 a₂ μ₃) :=
  fun _ _ hxy ↦ by simp only [t41_apply]; nlinarith

/-- Global Lipschitz bound `‖a₂‖₊` for `t41 a₂ μ₃`. -/
theorem lipschitzWith_t41 (a₂ μ₃ : ℝ) : LipschitzWith ‖a₂‖₊ (t41 a₂ μ₃) := by
  rw [lipschitzWith_iff_dist_le_mul]; intro x y
  simp only [t41_apply, Real.dist_eq, coe_nnNorm, Real.norm_eq_abs]
  rw [show a₂ * x + μ₃ - (a₂ * y + μ₃) = a₂ * (x - y) by ring, abs_mul]

end GlobalMaps

/-! ### Section 3.6: Poincaré return maps `R₁`, `R₂`, `R₃`, `R₄` -/
section ReturnMaps

/-- Poincaré return map `R₁ = T₄₁ ∘ T₃₄ ∘ T₂₃ ∘ T₁₂` on cross-section `Σ₁`. -/
noncomputable def returnMap1 (μ₁ μ₂ μ₃ ρ δ ε lamU lamS a₁ a₂ x : ℝ) : ℝ :=
  t41 a₂ μ₃ (t34 ε lamU lamS (t23 a₁ μ₂ (t12 μ₁ ρ δ x)))
lemma returnMap1_def (μ₁ μ₂ μ₃ ρ δ ε lamU lamS a₁ a₂ x : ℝ) :
    returnMap1 μ₁ μ₂ μ₃ ρ δ ε lamU lamS a₁ a₂ x =
      t41 a₂ μ₃ (t34 ε lamU lamS (t23 a₁ μ₂ (t12 μ₁ ρ δ x))) := rfl
@[simp] theorem returnMap1_apply (μ₁ μ₂ μ₃ ρ δ ε lamU lamS a₁ a₂ x : ℝ) :
    returnMap1 μ₁ μ₂ μ₃ ρ δ ε lamU lamS a₁ a₂ x =
      t41 a₂ μ₃ (t34 ε lamU lamS (t23 a₁ μ₂ (t12 μ₁ ρ δ x))) := rfl
/-- Poincaré return map `R₂ = T₁₂ ∘ T₄₁ ∘ T₃₄ ∘ T₂₃` on cross-section `Σ₂`. -/
noncomputable def returnMap2 (μ₁ μ₂ μ₃ ρ δ ε lamU lamS a₁ a₂ y : ℝ) : ℝ :=
  t12 μ₁ ρ δ (t41 a₂ μ₃ (t34 ε lamU lamS (t23 a₁ μ₂ y)))
lemma returnMap2_def (μ₁ μ₂ μ₃ ρ δ ε lamU lamS a₁ a₂ y : ℝ) :
    returnMap2 μ₁ μ₂ μ₃ ρ δ ε lamU lamS a₁ a₂ y =
      t12 μ₁ ρ δ (t41 a₂ μ₃ (t34 ε lamU lamS (t23 a₁ μ₂ y))) := rfl
@[simp] theorem returnMap2_apply (μ₁ μ₂ μ₃ ρ δ ε lamU lamS a₁ a₂ y : ℝ) :
    returnMap2 μ₁ μ₂ μ₃ ρ δ ε lamU lamS a₁ a₂ y =
      t12 μ₁ ρ δ (t41 a₂ μ₃ (t34 ε lamU lamS (t23 a₁ μ₂ y))) := rfl
/-- Poincaré return map `R₃ = T₂₃ ∘ T₁₂ ∘ T₄₁ ∘ T₃₄` on cross-section `Σ₃`. -/
noncomputable def returnMap3 (μ₁ μ₂ μ₃ ρ δ ε lamU lamS a₁ a₂ x : ℝ) : ℝ :=
  t23 a₁ μ₂ (t12 μ₁ ρ δ (t41 a₂ μ₃ (t34 ε lamU lamS x)))
lemma returnMap3_def (μ₁ μ₂ μ₃ ρ δ ε lamU lamS a₁ a₂ x : ℝ) :
    returnMap3 μ₁ μ₂ μ₃ ρ δ ε lamU lamS a₁ a₂ x =
      t23 a₁ μ₂ (t12 μ₁ ρ δ (t41 a₂ μ₃ (t34 ε lamU lamS x))) := rfl
@[simp] theorem returnMap3_apply (μ₁ μ₂ μ₃ ρ δ ε lamU lamS a₁ a₂ x : ℝ) :
    returnMap3 μ₁ μ₂ μ₃ ρ δ ε lamU lamS a₁ a₂ x =
      t23 a₁ μ₂ (t12 μ₁ ρ δ (t41 a₂ μ₃ (t34 ε lamU lamS x))) := rfl
/-- Poincaré return map `R₄ = T₃₄ ∘ T₂₃ ∘ T₁₂ ∘ T₄₁` on cross-section `Σ₄`. -/
noncomputable def returnMap4 (μ₁ μ₂ μ₃ ρ δ ε lamU lamS a₁ a₂ y : ℝ) : ℝ :=
  t34 ε lamU lamS (t23 a₁ μ₂ (t12 μ₁ ρ δ (t41 a₂ μ₃ y)))
lemma returnMap4_def (μ₁ μ₂ μ₃ ρ δ ε lamU lamS a₁ a₂ y : ℝ) :
    returnMap4 μ₁ μ₂ μ₃ ρ δ ε lamU lamS a₁ a₂ y =
      t34 ε lamU lamS (t23 a₁ μ₂ (t12 μ₁ ρ δ (t41 a₂ μ₃ y))) := rfl
@[simp] theorem returnMap4_apply (μ₁ μ₂ μ₃ ρ δ ε lamU lamS a₁ a₂ y : ℝ) :
    returnMap4 μ₁ μ₂ μ₃ ρ δ ε lamU lamS a₁ a₂ y =
      t34 ε lamU lamS (t23 a₁ μ₂ (t12 μ₁ ρ δ (t41 a₂ μ₃ y))) := rfl
/-- Semi-conjugacy `(T₂₃ ∘ T₁₂) ∘ R₁ = R₃ ∘ (T₂₃ ∘ T₁₂)`. -/
theorem t23_comp_t12_comp_returnMap1 (μ₁ μ₂ μ₃ ρ δ ε lamU lamS a₁ a₂ x : ℝ) :
    t23 a₁ μ₂ (t12 μ₁ ρ δ (returnMap1 μ₁ μ₂ μ₃ ρ δ ε lamU lamS a₁ a₂ x)) =
      returnMap3 μ₁ μ₂ μ₃ ρ δ ε lamU lamS a₁ a₂ (t23 a₁ μ₂ (t12 μ₁ ρ δ x)) := rfl
/-- Semi-conjugacy `(T₄₁ ∘ T₃₄) ∘ R₃ = R₁ ∘ (T₄₁ ∘ T₃₄)`. -/
theorem t41_comp_t34_comp_returnMap3 (μ₁ μ₂ μ₃ ρ δ ε lamU lamS a₁ a₂ x : ℝ) :
    t41 a₂ μ₃ (t34 ε lamU lamS (returnMap3 μ₁ μ₂ μ₃ ρ δ ε lamU lamS a₁ a₂ x)) =
      returnMap1 μ₁ μ₂ μ₃ ρ δ ε lamU lamS a₁ a₂ (t41 a₂ μ₃ (t34 ε lamU lamS x)) := rfl
/-- Semi-conjugacy `(T₁₂ ∘ T₄₁) ∘ R₄ = R₂ ∘ (T₁₂ ∘ T₄₁)`. -/
theorem t12_comp_t41_comp_returnMap4 (μ₁ μ₂ μ₃ ρ δ ε lamU lamS a₁ a₂ y : ℝ) :
    t12 μ₁ ρ δ (t41 a₂ μ₃ (returnMap4 μ₁ μ₂ μ₃ ρ δ ε lamU lamS a₁ a₂ y)) =
      returnMap2 μ₁ μ₂ μ₃ ρ δ ε lamU lamS a₁ a₂ (t12 μ₁ ρ δ (t41 a₂ μ₃ y)) := rfl
/-- Semi-conjugacy `(T₃₄ ∘ T₂₃) ∘ R₂ = R₄ ∘ (T₃₄ ∘ T₂₃)`. -/
theorem t34_comp_t23_comp_returnMap2 (μ₁ μ₂ μ₃ ρ δ ε lamU lamS a₁ a₂ y : ℝ) :
    t34 ε lamU lamS (t23 a₁ μ₂ (returnMap2 μ₁ μ₂ μ₃ ρ δ ε lamU lamS a₁ a₂ y)) =
      returnMap4 μ₁ μ₂ μ₃ ρ δ ε lamU lamS a₁ a₂ (t34 ε lamU lamS (t23 a₁ μ₂ y)) := rfl
/-- Transport of a fixed point of `R₁` to a fixed point of `R₃` along `T₂₃ ∘ T₁₂`. -/
theorem isFixedPt_returnMap3_of_isFixedPt_returnMap1
    {μ₁ μ₂ μ₃ ρ δ ε lamU lamS a₁ a₂ x : ℝ}
    (hx : IsFixedPt (returnMap1 μ₁ μ₂ μ₃ ρ δ ε lamU lamS a₁ a₂) x) :
    IsFixedPt (returnMap3 μ₁ μ₂ μ₃ ρ δ ε lamU lamS a₁ a₂) (t23 a₁ μ₂ (t12 μ₁ ρ δ x)) := by
  rw [IsFixedPt, ← t23_comp_t12_comp_returnMap1, hx.eq]
/-- Transport of a fixed point of `R₃` to a fixed point of `R₁` along `T₄₁ ∘ T₃₄`. -/
theorem isFixedPt_returnMap1_of_isFixedPt_returnMap3
    {μ₁ μ₂ μ₃ ρ δ ε lamU lamS a₁ a₂ x : ℝ}
    (hx : IsFixedPt (returnMap3 μ₁ μ₂ μ₃ ρ δ ε lamU lamS a₁ a₂) x) :
    IsFixedPt (returnMap1 μ₁ μ₂ μ₃ ρ δ ε lamU lamS a₁ a₂) (t41 a₂ μ₃ (t34 ε lamU lamS x)) := by
  rw [IsFixedPt, ← t41_comp_t34_comp_returnMap3, hx.eq]
/-- Transport of a fixed point of `R₄` to a fixed point of `R₂` along `T₁₂ ∘ T₄₁`. -/
theorem isFixedPt_returnMap2_of_isFixedPt_returnMap4
    {μ₁ μ₂ μ₃ ρ δ ε lamU lamS a₁ a₂ y : ℝ}
    (hy : IsFixedPt (returnMap4 μ₁ μ₂ μ₃ ρ δ ε lamU lamS a₁ a₂) y) :
    IsFixedPt (returnMap2 μ₁ μ₂ μ₃ ρ δ ε lamU lamS a₁ a₂) (t12 μ₁ ρ δ (t41 a₂ μ₃ y)) := by
  rw [IsFixedPt, ← t12_comp_t41_comp_returnMap4, hy.eq]
/-- Transport of a fixed point of `R₂` to a fixed point of `R₄` along `T₃₄ ∘ T₂₃`. -/
theorem isFixedPt_returnMap4_of_isFixedPt_returnMap2
    {μ₁ μ₂ μ₃ ρ δ ε lamU lamS a₁ a₂ y : ℝ}
    (hy : IsFixedPt (returnMap2 μ₁ μ₂ μ₃ ρ δ ε lamU lamS a₁ a₂) y) :
    IsFixedPt (returnMap4 μ₁ μ₂ μ₃ ρ δ ε lamU lamS a₁ a₂) (t34 ε lamU lamS (t23 a₁ μ₂ y)) := by
  rw [IsFixedPt, ← t34_comp_t23_comp_returnMap2, hy.eq]
/-- Explicit evaluation of `R₃` at the saddle stable separatrix `x = 0`. -/
theorem returnMap3_zero {μ₁ μ₂ μ₃ ρ δ ε lamU lamS a₁ a₂ : ℝ} (hU : 0 < lamU) (hS : lamS < 0) :
    returnMap3 μ₁ μ₂ μ₃ ρ δ ε lamU lamS a₁ a₂ 0 = t23 a₁ μ₂ (t12 μ₁ ρ δ μ₃) := by
  rw [returnMap3_def, t34_zero hU hS, t41_zero]
/-- Explicit evaluation of `R₁` at the saddle-node center separatrix `x = 0` when `μ₁ = 0`. -/
theorem returnMap1_zero_at_zero (μ₂ μ₃ ρ δ ε lamU lamS a₁ a₂ : ℝ) :
    returnMap1 0 μ₂ μ₃ ρ δ ε lamU lamS a₁ a₂ 0 = t41 a₂ μ₃ (t34 ε lamU lamS μ₂) := by
  rw [returnMap1_def, t12_zero_at_zero, t23_zero]
/-- Explicit evaluation of `R₁` at `x = √μ₁` for `0 ≤ μ₁`. -/
theorem returnMap1_sqrt_at_pos {μ₁ : ℝ} (hμ₁ : 0 ≤ μ₁) (μ₂ μ₃ ρ δ ε lamU lamS a₁ a₂ : ℝ) :
    returnMap1 μ₁ μ₂ μ₃ ρ δ ε lamU lamS a₁ a₂ (Real.sqrt μ₁) =
      t41 a₂ μ₃ (t34 ε lamU lamS μ₂) := by
  rw [returnMap1_def, t12_pos_at_sqrt hμ₁, t23_zero]
end ReturnMaps

/-! ### Continuity, monotonicity, and Lipschitz composition lemmas -/
section ContinuityMonotonicityLipschitz

/-- Global continuity of `returnMap1` when `ρ < 0`, `0 < lamU`, and `lamS < 0`. -/
theorem continuous_returnMap1 {μ₁ μ₂ μ₃ ρ δ ε lamU lamS a₁ a₂ : ℝ}
    (hρ : ρ < 0) (hU : 0 < lamU) (hS : lamS < 0) :
    Continuous (returnMap1 μ₁ μ₂ μ₃ ρ δ ε lamU lamS a₁ a₂) :=
  (lipschitzWith_t41 a₂ μ₃).continuous.comp
    ((continuous_t34 hU hS).comp ((lipschitzWith_t23 a₁ μ₂).continuous.comp (continuous_t12 hρ)))

/-- Global continuity of `returnMap3` when `ρ < 0`, `0 < lamU`, and `lamS < 0`. -/
theorem continuous_returnMap3 {μ₁ μ₂ μ₃ ρ δ ε lamU lamS a₁ a₂ : ℝ}
    (hρ : ρ < 0) (hU : 0 < lamU) (hS : lamS < 0) :
    Continuous (returnMap3 μ₁ μ₂ μ₃ ρ δ ε lamU lamS a₁ a₂) :=
  (lipschitzWith_t23 a₁ μ₂).continuous.comp
    ((continuous_t12 hρ).comp ((lipschitzWith_t41 a₂ μ₃).continuous.comp (continuous_t34 hU hS)))

/-- Continuity of `returnMap1` on any subset `S ⊆ ℝ` when `ρ < 0`, `0 < lamU`, and `lamS < 0`. -/
theorem continuousOn_returnMap1 {μ₁ μ₂ μ₃ ρ δ ε lamU lamS a₁ a₂ : ℝ}
    (hρ : ρ < 0) (hU : 0 < lamU) (hS : lamS < 0) (S : Set ℝ) :
    ContinuousOn (returnMap1 μ₁ μ₂ μ₃ ρ δ ε lamU lamS a₁ a₂) S :=
  (continuous_returnMap1 hρ hU hS).continuousOn

/-- Continuity of `returnMap3` on any subset `S ⊆ ℝ` when `ρ < 0`, `0 < lamU`, and `lamS < 0`. -/
theorem continuousOn_returnMap3 {μ₁ μ₂ μ₃ ρ δ ε lamU lamS a₁ a₂ : ℝ}
    (hρ : ρ < 0) (hU : 0 < lamU) (hS : lamS < 0) (S : Set ℝ) :
    ContinuousOn (returnMap3 μ₁ μ₂ μ₃ ρ δ ε lamU lamS a₁ a₂) S :=
  (continuous_returnMap3 hρ hU hS).continuousOn

/-- `returnMap1` is strictly increasing on `S` when `a₁, a₂ < 0`, `S` lies in the monotonicity
domain of `t12`, and `t23 a₁ μ₂ ∘ t12 μ₁ ρ δ` maps `S` into `(-∞, 0]`. -/
theorem returnMap1_strictMonoOn {μ₁ μ₂ μ₃ ρ δ ε lamU lamS a₁ a₂ : ℝ} {S : Set ℝ}
    (hρ : ρ < 0) (hδ : 0 < δ) (hε : 0 < ε) (hU : 0 < lamU) (hS : lamS < 0)
    (ha₁ : a₁ < 0) (ha₂ : a₂ < 0)
    (hS_sub : S ⊆ if μ₁ < 0 then univ else Ici (Real.sqrt μ₁))
    (hS_le : ∀ x ∈ S, t23 a₁ μ₂ (t12 μ₁ ρ δ x) ≤ 0) :
    StrictMonoOn (returnMap1 μ₁ μ₂ μ₃ ρ δ ε lamU lamS a₁ a₂) S := fun _ hx _ hy hxy ↦
  strictAnti_t41 ha₂ μ₃ (t34_strictMonoOn hε hU hS (hS_le _ hy) (hS_le _ hx)
    (strictAnti_t23 ha₁ μ₂ (t12_strictMonoOn hρ hδ (hS_sub hx) (hS_sub hy) hxy)))

/-- `returnMap3` is strictly increasing on `S ⊆ (-∞, 0]` when `a₁, a₂ < 0` and
`t41 a₂ μ₃ ∘ t34 ε lamU lamS` maps `S` into the monotonicity domain of `t12`. -/
theorem returnMap3_strictMonoOn {μ₁ μ₂ μ₃ ρ δ ε lamU lamS a₁ a₂ : ℝ} {S : Set ℝ}
    (hρ : ρ < 0) (hδ : 0 < δ) (hε : 0 < ε) (hU : 0 < lamU) (hS : lamS < 0)
    (ha₁ : a₁ < 0) (ha₂ : a₂ < 0) (hS_sub : S ⊆ Iic 0)
    (hS_maps : ∀ x ∈ S, t41 a₂ μ₃ (t34 ε lamU lamS x) ∈
      if μ₁ < 0 then univ else Ici (Real.sqrt μ₁)) :
    StrictMonoOn (returnMap3 μ₁ μ₂ μ₃ ρ δ ε lamU lamS a₁ a₂) S := fun _ hx _ hy hxy ↦
  strictAnti_t23 ha₁ μ₂ (t12_strictMonoOn hρ hδ (hS_maps _ hy) (hS_maps _ hx)
    (strictAnti_t41 ha₂ μ₃ (t34_strictMonoOn hε hU hS (hS_sub hx) (hS_sub hy) hxy)))

/-- Sharp Lipschitz composition bound for `returnMap1` on `S₁` via local Lipschitz constants on
`S₁` and `S₃`. -/
theorem lipschitzOnWith_returnMap1 {μ₁ μ₂ μ₃ ρ δ ε lamU lamS a₁ a₂ : ℝ}
    {L₁₂ M₃₄ : ℝ≥0} {S₁ S₃ : Set ℝ}
    (hlip12 : LipschitzOnWith L₁₂ (t12 μ₁ ρ δ) S₁)
    (hlip34 : LipschitzOnWith M₃₄ (t34 ε lamU lamS) S₃)
    (hmaps : MapsTo (fun x ↦ t23 a₁ μ₂ (t12 μ₁ ρ δ x)) S₁ S₃) :
    LipschitzOnWith (‖a₂‖₊ * M₃₄ * ‖a₁‖₊ * L₁₂)
      (returnMap1 μ₁ μ₂ μ₃ ρ δ ε lamU lamS a₁ a₂) S₁ := by
  have hcomp := ((lipschitzWith_t41 a₂ μ₃).comp_lipschitzOnWith hlip34).comp
    ((lipschitzWith_t23 a₁ μ₂).comp_lipschitzOnWith hlip12) hmaps
  rwa [show (‖a₂‖₊ * M₃₄) * (‖a₁‖₊ * L₁₂) = ‖a₂‖₊ * M₃₄ * ‖a₁‖₊ * L₁₂ by ring] at hcomp

/-- Sharp Lipschitz composition bound for `returnMap3` on `S₃` via local Lipschitz constants on
`S₃` and `S₁`. -/
theorem lipschitzOnWith_returnMap3 {μ₁ μ₂ μ₃ ρ δ ε lamU lamS a₁ a₂ : ℝ}
    {L₁₂ M₃₄ : ℝ≥0} {S₃ S₁ : Set ℝ}
    (hlip34 : LipschitzOnWith M₃₄ (t34 ε lamU lamS) S₃)
    (hlip12 : LipschitzOnWith L₁₂ (t12 μ₁ ρ δ) S₁)
    (hmaps : MapsTo (fun x ↦ t41 a₂ μ₃ (t34 ε lamU lamS x)) S₃ S₁) :
    LipschitzOnWith (‖a₁‖₊ * L₁₂ * ‖a₂‖₊ * M₃₄)
      (returnMap3 μ₁ μ₂ μ₃ ρ δ ε lamU lamS a₁ a₂) S₃ := by
  have hcomp := ((lipschitzWith_t23 a₁ μ₂).comp_lipschitzOnWith hlip12).comp
    ((lipschitzWith_t41 a₂ μ₃).comp_lipschitzOnWith hlip34) hmaps
  rwa [show (‖a₁‖₊ * L₁₂) * (‖a₂‖₊ * M₃₄) = ‖a₁‖₊ * L₁₂ * ‖a₂‖₊ * M₃₄ by ring] at hcomp

/-- Lipschitz bound for `returnMap3` on `Icc (-η) 0` from a bound on `t12` on `S` and `MapsTo`.
-/
theorem lipschitzOnWith_returnMap3_of_t12_lipschitz {μ₁ μ₂ μ₃ ρ δ ε lamU lamS a₁ a₂ η : ℝ}
    {L₁₂ M₃₄ : ℝ≥0} {S : Set ℝ}
    (hlip34 : LipschitzOnWith M₃₄ (t34 ε lamU lamS) (Icc (-η) 0))
    (hlip12 : LipschitzOnWith L₁₂ (t12 μ₁ ρ δ) S)
    (hmaps : MapsTo (t41 a₂ μ₃ ∘ t34 ε lamU lamS) (Icc (-η) 0) S) :
    LipschitzOnWith (‖a₁‖₊ * L₁₂ * ‖a₂‖₊ * M₃₄)
      (returnMap3 μ₁ μ₂ μ₃ ρ δ ε lamU lamS a₁ a₂) (Icc (-η) 0) :=
  lipschitzOnWith_returnMap3 hlip34 hlip12 hmaps

/-- Lipschitz bound for `returnMap1` on `Icc a (a + η)` from a bound on `t34` on `S` and `MapsTo`.
-/
theorem lipschitzOnWith_returnMap1_of_t34_lipschitz {μ₁ μ₂ μ₃ ρ δ ε lamU lamS a₁ a₂ a η : ℝ}
    {L₁₂ M₃₄ : ℝ≥0} {S : Set ℝ}
    (hlip12 : LipschitzOnWith L₁₂ (t12 μ₁ ρ δ) (Icc a (a + η)))
    (hlip34 : LipschitzOnWith M₃₄ (t34 ε lamU lamS) S)
    (hmaps : MapsTo (t23 a₁ μ₂ ∘ t12 μ₁ ρ δ) (Icc a (a + η)) S) :
    LipschitzOnWith (‖a₂‖₊ * M₃₄ * ‖a₁‖₊ * L₁₂)
      (returnMap1 μ₁ μ₂ μ₃ ρ δ ε lamU lamS a₁ a₂) (Icc a (a + η)) :=
  lipschitzOnWith_returnMap1 hlip12 hlip34 hmaps

/-- Type I contraction on `[-η, 0]` for `returnMap3` given `MapsTo` on a neighborhood `[-η₀, 0]`
and a `LipschitzOnWith` bound for `t12` on `S`. -/
theorem exists_eta_lipschitzOnWith_returnMap3_of_mapsTo
    {μ₁ μ₂ μ₃ ρ δ ε lamU lamS a₁ a₂ η₀ : ℝ} {L₁₂ q : ℝ≥0} {S : Set ℝ}
    (hε : 0 < ε) (hU : 0 < lamU) (hS : lamS < 0) (hdom : |lamU| < |lamS|)
    (hq : 0 < q) (hη₀ : 0 < η₀) (hlip12 : LipschitzOnWith L₁₂ (t12 μ₁ ρ δ) S)
    (hmaps : MapsTo (t41 a₂ μ₃ ∘ t34 ε lamU lamS) (Icc (-η₀) 0) S) :
    ∃ η ∈ Ioo 0 ε, η ≤ η₀ ∧
      LipschitzOnWith q (returnMap3 μ₁ μ₂ μ₃ ρ δ ε lamU lamS a₁ a₂) (Icc (-η) 0) := by
  let K : ℝ≥0 := ‖a₁‖₊ * L₁₂ * ‖a₂‖₊; let M₃₄ : ℝ≥0 := q / (K + 1)
  have hM₃₄ : 0 < M₃₄ := div_pos hq (add_pos_of_nonneg_of_pos K.coe_nonneg one_pos)
  obtain ⟨η₂, hη₂_mem, hlip34⟩ := exists_eta_lipschitzOnWith_t34 hε hU hS hdom M₃₄ hM₃₄
  let η : ℝ := min η₀ η₂
  have hbound : K * M₃₄ ≤ q := by
    dsimp only [M₃₄]
    calc K * (q / (K + 1)) = (K / (K + 1)) * q := by ring
      _ ≤ 1 * q := mul_le_mul_of_nonneg_right
          (div_le_one_of_le₀ le_self_add (by positivity)) (by positivity)
      _ = q := one_mul q
  exact ⟨η, ⟨lt_min hη₀ hη₂_mem.1, (min_le_right _ _).trans_lt hη₂_mem.2⟩, min_le_left _ _,
    (lipschitzOnWith_returnMap3_of_t12_lipschitz
      (hlip34.mono (Icc_subset_Icc_left (neg_le_neg (min_le_right _ _)))) hlip12
      (hmaps.mono_left (Icc_subset_Icc_left (neg_le_neg (min_le_left _ _))))).weaken hbound⟩

/-- Type I contraction on `[-η, 0]` for `returnMap3`: when `|λ_u| < |λ_s|`, `t12` is Lipschitz
on `S`, and `t41 a₂ μ₃ 0 ∈ interior S`, any `q > 0` is realized on some `[-η, 0]` (`0 < η < ε`). -/
theorem exists_eta_lipschitzOnWith_returnMap3
    {μ₁ μ₂ μ₃ ρ δ ε lamU lamS a₁ a₂ : ℝ} {L₁₂ q : ℝ≥0} {S : Set ℝ}
    (hε : 0 < ε) (hU : 0 < lamU) (hS : lamS < 0) (hdom : |lamU| < |lamS|)
    (hq : 0 < q) (hlip12 : LipschitzOnWith L₁₂ (t12 μ₁ ρ δ) S)
    (hmem : t41 a₂ μ₃ 0 ∈ interior S) :
    ∃ η ∈ Ioo 0 ε,
      LipschitzOnWith q (returnMap3 μ₁ μ₂ μ₃ ρ δ ε lamU lamS a₁ a₂) (Icc (-η) 0) := by
  have hcont : Continuous (t41 a₂ μ₃ ∘ t34 ε lamU lamS) :=
    (lipschitzWith_t41 a₂ μ₃).continuous.comp (continuous_t34 hU hS)
  have hval : (t41 a₂ μ₃ ∘ t34 ε lamU lamS) 0 ∈ interior S := by
    simpa [Function.comp_def, t34_zero hU hS] using hmem
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp
    (hcont.continuousAt.preimage_mem_nhds (mem_interior_iff_mem_nhds.mp hval))
  let η₀ : ℝ := r / 2
  have hmaps : MapsTo (t41 a₂ μ₃ ∘ t34 ε lamU lamS) (Icc (-η₀) 0) S := fun x hx ↦
    hr_sub (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonpos hx.2]
      dsimp only [η₀] at hx; linarith [hx.1, hr_pos])
  obtain ⟨η, hη, _, hlip⟩ := exists_eta_lipschitzOnWith_returnMap3_of_mapsTo hε hU hS hdom hq
    (half_pos hr_pos) hlip12 hmaps
  exact ⟨η, hη, hlip⟩

end ContinuityMonotonicityLipschitz

/-! ### Explicit 4-Stage Continuous-Time Planar Loop Realizations -/
section PlanarLoopRealization

/-- Isometry embedding local saddle coordinates `U₂` near `p₂` into the ambient plane at `(D, 0)`:
`(v₀, v₁) ↦ (D + v₁, -v₀)`. -/
noncomputable def toAmbientU2 (D : ℝ) (v : E₂) : E₂ := vec2 (D + v 1) (-v 0)
lemma toAmbientU2_def (D : ℝ) (v : E₂) : toAmbientU2 D v = vec2 (D + v 1) (-v 0) := rfl
@[simp] theorem toAmbientU2_apply_zero (D : ℝ) (v : E₂) : toAmbientU2 D v 0 = D + v 1 := rfl
@[simp] theorem toAmbientU2_apply_one (D : ℝ) (v : E₂) : toAmbientU2 D v 1 = -v 0 := rfl

/-- `toAmbientU2 D` is an isometry of `EuclideanSpace ℝ (Fin 2)`. -/
theorem isometry_toAmbientU2 (D : ℝ) : Isometry (toAmbientU2 D) := by
  rw [isometry_iff_dist_eq]; intro u v
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_eq_norm, dist_eq_norm,
    PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  simp only [Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, sq_abs,
    toAmbientU2_apply_zero, toAmbientU2_apply_one]
  ring

/-- Image of `Σ₃` under `toAmbientU2 D`: vertical segment `{w | |w₁| < ε ∧ w₀ = D - ε}`. -/
theorem toAmbientU2_sigma3 (D ε : ℝ) :
    toAmbientU2 D '' sigma3 ε = {w : E₂ | |w 1| < ε ∧ w 0 = D - ε} := by
  ext w; constructor
  · rintro ⟨v, hv, rfl⟩; rw [mem_sigma3_iff] at hv; simp [hv.1, hv.2, sub_eq_add_neg]
  · rintro ⟨hw₁, hw₀⟩; refine ⟨vec2 (-w 1) (-ε), ?_, ?_⟩
    · rw [mem_sigma3_iff]; simpa using hw₁
    · rw [← vec2_eta w, toAmbientU2_def, vec2_ext_iff]; simp [hw₀, sub_eq_add_neg]

/-- Image of `Σ₄` under `toAmbientU2 D`: horizontal segment `{w | |w₀ - D| < ε ∧ w₁ = ε}`. -/
theorem toAmbientU2_sigma4 (D ε : ℝ) :
    toAmbientU2 D '' sigma4 ε = {w : E₂ | |w 0 - D| < ε ∧ w 1 = ε} := by
  ext w; constructor
  · rintro ⟨v, hv, rfl⟩; rw [mem_sigma4_iff] at hv; simp [hv.1, hv.2]
  · rintro ⟨hw₀, hw₁⟩; refine ⟨vec2 (-ε) (w 0 - D), ?_, ?_⟩
    · rw [mem_sigma4_iff]; simpa using hw₀
    · rw [← vec2_eta w, toAmbientU2_def, vec2_ext_iff]; simp [hw₁]

/-- Transport of the linearized saddle ODE along `toAmbientU2 D`: if `γ` solves
`saddleNormalFormField lamU lamS`, then `toAmbientU2 D ∘ γ` solves
`w ↦ vec2 (lamS * (w 0 - D)) (lamU * w 1)`. -/
theorem toAmbientU2_saddle_ode {D lamU lamS : ℝ} {γ : ℝ → E₂} {t : ℝ}
    (hγ : HasDerivAt γ (saddleNormalFormField lamU lamS (γ t)) t) :
    HasDerivAt (toAmbientU2 D ∘ γ)
      (vec2 (lamS * ((toAmbientU2 D ∘ γ) t 0 - D)) (lamU * (toAmbientU2 D ∘ γ) t 1)) t := by
  have h0 : HasDerivAt (fun s ↦ γ s 0) (lamU * γ t 0) t := by
    simpa [Function.comp_def, coordProj_apply, saddleNormalFormField_apply_zero] using
      (coordProj 0).hasFDerivAt.comp_hasDerivAt t hγ
  have h1 : HasDerivAt (fun s ↦ γ s 1) (lamS * γ t 1) t := by
    simpa [Function.comp_def, coordProj_apply, saddleNormalFormField_apply_one] using
      (coordProj 1).hasFDerivAt.comp_hasDerivAt t hγ
  have hx : HasDerivAt (fun s ↦ D + γ s 1) (lamS * ((toAmbientU2 D ∘ γ) t 0 - D)) t := by
    simpa [Function.comp_def] using h1.const_add D
  have hy : HasDerivAt (fun s ↦ -(γ s 0)) (lamU * (toAmbientU2 D ∘ γ) t 1) t := by
    simpa [Function.comp_def, mul_neg] using h0.fun_neg
  simpa only [Function.comp_def, toAmbientU2_def] using hasDerivAt_vec2 hx hy

/-- Explicit affine corridor trajectory `C₂₃` from `vec2 δ y₂ ∈ Σ₂` (`t = 0`) to
`toAmbientU2 D (vec2 (t23 (-1) μ₂ y₂) (-ε))` (`t = 1`). -/
noncomputable def corridor23Trajectory (δ ε μ₂ D y₂ t : ℝ) : E₂ :=
  vec2 (δ + t * (D - ε - δ)) (y₂ - t * μ₂)
lemma corridor23Trajectory_def (δ ε μ₂ D y₂ t : ℝ) :
    corridor23Trajectory δ ε μ₂ D y₂ t = vec2 (δ + t * (D - ε - δ)) (y₂ - t * μ₂) := rfl

/-- `corridor23Trajectory` solves the constant corridor field `vec2 (D - ε - δ) (-μ₂)`. -/
theorem corridor23Trajectory_hasDerivAt (δ ε μ₂ D y₂ t : ℝ) :
    HasDerivAt (corridor23Trajectory δ ε μ₂ D y₂) (vec2 (D - ε - δ) (-μ₂)) t := by
  have hx : HasDerivAt (fun s ↦ δ + s * (D - ε - δ)) (D - ε - δ) t := by
    simpa using (((hasDerivAt_id' t).mul_const (D - ε - δ)).const_add δ)
  have hy : HasDerivAt (fun s ↦ y₂ - s * μ₂) (-μ₂) t := by
    simpa using (((hasDerivAt_id' t).mul_const μ₂).const_sub y₂)
  change HasDerivAt (fun s ↦ vec2 (δ + s * (D - ε - δ)) (y₂ - s * μ₂))
    (vec2 (D - ε - δ) (-μ₂)) t
  exact hasDerivAt_vec2 hx hy

/-- Global continuity of `corridor23Trajectory`. -/
theorem continuous_corridor23Trajectory (δ ε μ₂ D y₂ : ℝ) :
    Continuous (corridor23Trajectory δ ε μ₂ D y₂) :=
  continuous_iff_continuousAt.mpr fun t ↦
    (corridor23Trajectory_hasDerivAt δ ε μ₂ D y₂ t).continuousAt

/-- At `t = 0`, `corridor23Trajectory` starts at `vec2 δ y₂`. -/
theorem corridor23Trajectory_zero (δ ε μ₂ D y₂ : ℝ) :
    corridor23Trajectory δ ε μ₂ D y₂ 0 = vec2 δ y₂ := by simp [corridor23Trajectory_def]

/-- At `t = 1`, `corridor23Trajectory` lands at `toAmbientU2 D (vec2 (t23 (-1) μ₂ y₂) (-ε))`. -/
theorem corridor23Trajectory_one (δ ε μ₂ D y₂ : ℝ) :
    corridor23Trajectory δ ε μ₂ D y₂ 1 = toAmbientU2 D (vec2 (t23 (-1) μ₂ y₂) (-ε)) := by
  rw [corridor23Trajectory_def, toAmbientU2_def, vec2_ext_iff]
  simp only [one_mul, vec2_apply_one, vec2_apply_zero, t23_canon]; constructor <;> ring

/-- Explicit smooth return corridor trajectory `C₄₁` from `toAmbientU2 D (vec2 (-ε) y₄)` (`t = 0`)
to `vec2 (t41 (-1) μ₃ y₄) δ` (`t = π`). -/
noncomputable def corridor41Trajectory (δ ε μ₃ D y₄ t : ℝ) : E₂ :=
  vec2 (D / 2 + (D / 2 + y₄ - (t / Real.pi) * μ₃) * Real.cos t)
    ((1 - t / Real.pi) * ε + (t / Real.pi) * δ +
      (D / 2 + y₄ - (t / Real.pi) * μ₃) * Real.sin t)

lemma corridor41Trajectory_def (δ ε μ₃ D y₄ t : ℝ) :
    corridor41Trajectory δ ε μ₃ D y₄ t =
      vec2 (D / 2 + (D / 2 + y₄ - (t / Real.pi) * μ₃) * Real.cos t)
        ((1 - t / Real.pi) * ε + (t / Real.pi) * δ +
          (D / 2 + y₄ - (t / Real.pi) * μ₃) * Real.sin t) := rfl

/-- Explicit derivative of `corridor41Trajectory`. -/
theorem corridor41Trajectory_hasDerivAt (δ ε μ₃ D y₄ t : ℝ) :
    HasDerivAt (corridor41Trajectory δ ε μ₃ D y₄)
      (vec2
        (-(μ₃ / Real.pi) * Real.cos t -
          (D / 2 + y₄ - (t / Real.pi) * μ₃) * Real.sin t)
        ((δ - ε) / Real.pi - (μ₃ / Real.pi) * Real.sin t +
          (D / 2 + y₄ - (t / Real.pi) * μ₃) * Real.cos t)) t := by
  have hr : HasDerivAt (fun s ↦ D / 2 + y₄ - (s / Real.pi) * μ₃) (-(μ₃ / Real.pi)) t := by
    have h1 : HasDerivAt (fun s ↦ (s / Real.pi) * μ₃) (1 / Real.pi * μ₃) t :=
      ((hasDerivAt_id' t).div_const Real.pi).mul_const μ₃
    simpa [div_eq_mul_inv, mul_comm, mul_assoc] using h1.const_sub (D / 2 + y₄)
  have hx : HasDerivAt (fun s ↦ D / 2 + (D / 2 + y₄ - (s / Real.pi) * μ₃) * Real.cos s)
      (-(μ₃ / Real.pi) * Real.cos t -
        (D / 2 + y₄ - (t / Real.pi) * μ₃) * Real.sin t) t := by
    simpa [sub_eq_add_neg, mul_neg] using (hr.mul (Real.hasDerivAt_cos t)).const_add (D / 2)
  have hlin : HasDerivAt (fun s ↦ (1 - s / Real.pi) * ε + (s / Real.pi) * δ)
      ((δ - ε) / Real.pi) t := by
    have ha := (((hasDerivAt_id' t).div_const Real.pi).const_sub (1 : ℝ)).mul_const ε
    have hb := ((hasDerivAt_id' t).div_const Real.pi).mul_const δ
    refine (ha.add hb).congr_deriv ?_; ring
  have hy : HasDerivAt
      (fun s ↦ (1 - s / Real.pi) * ε + (s / Real.pi) * δ +
        (D / 2 + y₄ - (s / Real.pi) * μ₃) * Real.sin s)
      ((δ - ε) / Real.pi - (μ₃ / Real.pi) * Real.sin t +
        (D / 2 + y₄ - (t / Real.pi) * μ₃) * Real.cos t) t := by
    refine (hlin.add (hr.mul (Real.hasDerivAt_sin t))).congr_deriv ?_; ring
  change HasDerivAt (fun s ↦ vec2 (D / 2 + (D / 2 + y₄ - (s / Real.pi) * μ₃) * Real.cos s)
      ((1 - s / Real.pi) * ε + (s / Real.pi) * δ +
        (D / 2 + y₄ - (s / Real.pi) * μ₃) * Real.sin s)) _ t
  exact hasDerivAt_vec2 hx hy

/-- Global continuity of `corridor41Trajectory`. -/
theorem continuous_corridor41Trajectory (δ ε μ₃ D y₄ : ℝ) :
    Continuous (corridor41Trajectory δ ε μ₃ D y₄) :=
  continuous_iff_continuousAt.mpr fun t ↦
    (corridor41Trajectory_hasDerivAt δ ε μ₃ D y₄ t).continuousAt

/-- At `t = 0`, `corridor41Trajectory` starts at `toAmbientU2 D (vec2 (-ε) y₄)`. -/
theorem corridor41Trajectory_zero (δ ε μ₃ D y₄ : ℝ) :
    corridor41Trajectory δ ε μ₃ D y₄ 0 = toAmbientU2 D (vec2 (-ε) y₄) := by
  rw [corridor41Trajectory_def, toAmbientU2_def, vec2_ext_iff]; simp; ring

/-- At `t = π`, `corridor41Trajectory` lands at `vec2 (t41 (-1) μ₃ y₄) δ`. -/
theorem corridor41Trajectory_pi (δ ε μ₃ D y₄ : ℝ) :
    corridor41Trajectory δ ε μ₃ D y₄ Real.pi = vec2 (t41 (-1) μ₃ y₄) δ := by
  rw [corridor41Trajectory_def, vec2_ext_iff, div_self Real.pi_ne_zero]; simp; ring

/-- Unified local transit time `τ₁₂` from `(x₀, δ) ∈ Σ₁` to `Σ₂`. -/
noncomputable def tau12 (μ₁ δ x₀ : ℝ) : ℝ :=
  if μ₁ < 0 then tau12Neg μ₁ δ x₀ else if μ₁ = 0 then tau12Zero δ x₀ else tau12Pos μ₁ δ x₀
lemma tau12_def (μ₁ δ x₀ : ℝ) : tau12 μ₁ δ x₀ =
    (if μ₁ < 0 then tau12Neg μ₁ δ x₀ else if μ₁ = 0 then tau12Zero δ x₀
     else tau12Pos μ₁ δ x₀) := rfl

/-- Unified exact local trajectory from `(x₀, δ) ∈ Σ₁` to `(δ, t12 μ₁ ρ δ x₀) ∈ Σ₂`. -/
noncomputable def snTrajectory (μ₁ ρ δ x₀ t : ℝ) : E₂ :=
  if μ₁ < 0 then
    let a := Real.sqrt (-μ₁)
    vec2 (a * Real.tan (Real.arctan (x₀ / a) + a * t)) (δ * Real.exp (ρ * t))
  else if μ₁ = 0 then vec2 (x₀ / (1 - x₀ * t)) (δ * Real.exp (ρ * t))
  else
    let s := Real.sqrt μ₁; let c := (x₀ - s) / (x₀ + s)
    vec2 (s * (1 + c * Real.exp (2 * s * t)) / (1 - c * Real.exp (2 * s * t)))
      (δ * Real.exp (ρ * t))

lemma snTrajectory_def (μ₁ ρ δ x₀ t : ℝ) :
    snTrajectory μ₁ ρ δ x₀ t =
      (if μ₁ < 0 then
        let a := Real.sqrt (-μ₁)
        vec2 (a * Real.tan (Real.arctan (x₀ / a) + a * t)) (δ * Real.exp (ρ * t))
      else if μ₁ = 0 then vec2 (x₀ / (1 - x₀ * t)) (δ * Real.exp (ρ * t))
      else
        let s := Real.sqrt μ₁; let c := (x₀ - s) / (x₀ + s)
        vec2 (s * (1 + c * Real.exp (2 * s * t)) / (1 - c * Real.exp (2 * s * t)))
          (δ * Real.exp (ρ * t))) := rfl

private lemma snTrajectory_hits_sigma2 {μ₁ ρ δ x₀ : ℝ}
    (hρ : ρ < 0) (hδ : 0 < δ) (hx₀ : x₀ ∈ Ioo (if μ₁ < 0 then -δ else Real.sqrt μ₁) δ) :
    0 < tau12 μ₁ δ x₀ ∧
    (∀ t ∈ Icc 0 (tau12 μ₁ δ x₀),
      HasDerivAt (snTrajectory μ₁ ρ δ x₀) (snNormalFormField μ₁ ρ (snTrajectory μ₁ ρ δ x₀ t)) t) ∧
    (∀ t ∈ Icc 0 (tau12 μ₁ δ x₀), snTrajectory μ₁ ρ δ x₀ t ∈ u1Box δ) ∧
    snTrajectory μ₁ ρ δ x₀ 0 = vec2 x₀ δ ∧ snTrajectory μ₁ ρ δ x₀ 0 ∈ sigma1 δ ∧
    snTrajectory μ₁ ρ δ x₀ (tau12 μ₁ δ x₀) = vec2 δ (t12 μ₁ ρ δ x₀) ∧
    snTrajectory μ₁ ρ δ x₀ (tau12 μ₁ δ x₀) ∈ sigma2 δ := by
  rcases lt_trichotomy μ₁ 0 with hμ | rfl | hμ
  · simp only [hμ, ↓reduceIte] at hx₀
    have heq_t : tau12 μ₁ δ x₀ = tau12Neg μ₁ δ x₀ := by rw [tau12_def]; simp only [hμ, ↓reduceIte]
    have heq_g : snTrajectory μ₁ ρ δ x₀ = fun t ↦ vec2 (Real.sqrt (-μ₁) *
        Real.tan (Real.arctan (x₀ / Real.sqrt (-μ₁)) + Real.sqrt (-μ₁) * t))
        (δ * Real.exp (ρ * t)) := by
      ext t; rw [snTrajectory_def]; simp only [hμ, ↓reduceIte]
    rw [heq_t, heq_g, t12_of_neg hμ]; exact snNormalForm_neg_hits_sigma2 hμ hρ hδ (abs_lt.mpr hx₀)
  · simp only [lt_irrefl, ↓reduceIte, Real.sqrt_zero] at hx₀
    have heq_t : tau12 0 δ x₀ = tau12Zero δ x₀ := by rw [tau12_def]; simp
    have heq_g : snTrajectory 0 ρ δ x₀ = fun t ↦ vec2 (x₀ / (1 - x₀ * t)) (δ * Real.exp (ρ * t)) :=
      by ext t; rw [snTrajectory_def]; simp
    rw [heq_t, heq_g, t12_of_zero]; exact snNormalForm_zero_hits_sigma2 hρ hx₀.1 hx₀.2
  · simp only [not_lt_of_gt hμ, ↓reduceIte] at hx₀
    have heq_t : tau12 μ₁ δ x₀ = tau12Pos μ₁ δ x₀ := by
      rw [tau12_def]; simp only [not_lt_of_gt hμ, ↓reduceIte, hμ.ne']
    have heq_g : snTrajectory μ₁ ρ δ x₀ = fun t ↦ let s := Real.sqrt μ₁
        let c := (x₀ - s) / (x₀ + s)
        vec2 (s * (1 + c * Real.exp (2 * s * t)) / (1 - c * Real.exp (2 * s * t)))
          (δ * Real.exp (ρ * t)) := by
      ext t; rw [snTrajectory_def]; simp only [not_lt_of_gt hμ, ↓reduceIte, hμ.ne']
    rw [heq_t, heq_g, t12_of_pos_of_gt hμ hx₀.1]
    exact snNormalForm_pos_hits_sigma2 hμ (hx₀.1.trans hx₀.2) hρ hx₀.1 hx₀.2

/-- Exact local trajectory from `(x₃, -ε) ∈ Σ₃` to `(-ε, t34 ε lamU lamS x₃) ∈ Σ₄` for
`saddleNormalFormField lamU lamS`. -/
noncomputable def saddleTrajectory (ε lamU lamS x₃ t : ℝ) : E₂ :=
  vec2 (x₃ * Real.exp (lamU * t)) (-ε * Real.exp (lamS * t))
lemma saddleTrajectory_def (ε lamU lamS x₃ t : ℝ) : saddleTrajectory ε lamU lamS x₃ t =
    vec2 (x₃ * Real.exp (lamU * t)) (-ε * Real.exp (lamS * t)) := rfl

/-- Total cycle period `T = τ₁₂ + 1 + τ₃₄ + π` of `planarLoopCycle`. -/
noncomputable def planarLoopPeriod (μ₁ μ₂ ρ δ ε lamU x₀ : ℝ) : ℝ :=
  tau12 μ₁ δ x₀ + 1 + tau34 ε lamU (t23 (-1) μ₂ (t12 μ₁ ρ δ x₀)) + Real.pi
lemma planarLoopPeriod_def (μ₁ μ₂ ρ δ ε lamU x₀ : ℝ) : planarLoopPeriod μ₁ μ₂ ρ δ ε lamU x₀ =
    tau12 μ₁ δ x₀ + 1 + tau34 ε lamU (t23 (-1) μ₂ (t12 μ₁ ρ δ x₀)) + Real.pi := rfl

/-- Explicit 4-stage continuous planar loop trajectory concatenating `U₁ → C₂₃ → U₂ → C₄₁`
on `[0, τ₁₂ + 1 + τ₃₄ + π]`. -/
noncomputable def planarLoopCycle (μ₁ μ₂ μ₃ ρ δ ε lamU lamS D x₀ t : ℝ) : E₂ :=
  let τ₁₂ := tau12 μ₁ δ x₀; let y₂ := t12 μ₁ ρ δ x₀; let x₃ := t23 (-1) μ₂ y₂
  let τ₃₄ := tau34 ε lamU x₃; let y₄ := t34 ε lamU lamS x₃
  if t ≤ τ₁₂ then snTrajectory μ₁ ρ δ x₀ t
  else if t ≤ τ₁₂ + 1 then corridor23Trajectory δ ε μ₂ D y₂ (t - τ₁₂)
  else if t ≤ τ₁₂ + 1 + τ₃₄ then toAmbientU2 D (saddleTrajectory ε lamU lamS x₃ (t - (τ₁₂ + 1)))
  else corridor41Trajectory δ ε μ₃ D y₄ (t - (τ₁₂ + 1 + τ₃₄))

lemma planarLoopCycle_def (μ₁ μ₂ μ₃ ρ δ ε lamU lamS D x₀ t : ℝ) :
    planarLoopCycle μ₁ μ₂ μ₃ ρ δ ε lamU lamS D x₀ t =
      (let τ₁₂ := tau12 μ₁ δ x₀; let y₂ := t12 μ₁ ρ δ x₀; let x₃ := t23 (-1) μ₂ y₂
       let τ₃₄ := tau34 ε lamU x₃; let y₄ := t34 ε lamU lamS x₃
       if t ≤ τ₁₂ then snTrajectory μ₁ ρ δ x₀ t
       else if t ≤ τ₁₂ + 1 then corridor23Trajectory δ ε μ₂ D y₂ (t - τ₁₂)
       else if t ≤ τ₁₂ + 1 + τ₃₄ then
         toAmbientU2 D (saddleTrajectory ε lamU lamS x₃ (t - (τ₁₂ + 1)))
       else corridor41Trajectory δ ε μ₃ D y₄ (t - (τ₁₂ + 1 + τ₃₄))) := rfl

/-- Verification of the 4-stage `planarLoopCycle`: `ContinuousOn` on `[0, T]`, exact Poincaré
section intersections (`Σ₁ → Σ₂ → Σ₃ → Σ₄ → Σ₁`), and `returnMap1` landing coordinate. -/
theorem planarLoopCycle_spec {μ₁ μ₂ μ₃ ρ δ ε lamU lamS D x₀ : ℝ}
    (hρ : ρ < 0) (hδ : 0 < δ) (hε : 0 < ε) (hU : 0 < lamU) (hS : lamS < 0)
    (hx₀ : x₀ ∈ Ioo (if μ₁ < 0 then -δ else Real.sqrt μ₁) δ)
    (hx₃ : t23 (-1) μ₂ (t12 μ₁ ρ δ x₀) ∈ Ioo (-ε) 0) :
    let τ₁₂ := tau12 μ₁ δ x₀; let y₂ := t12 μ₁ ρ δ x₀; let x₃ := t23 (-1) μ₂ y₂
    let τ₃₄ := tau34 ε lamU x₃; let y₄ := t34 ε lamU lamS x₃
    let T := planarLoopPeriod μ₁ μ₂ ρ δ ε lamU x₀
    let γ := planarLoopCycle μ₁ μ₂ μ₃ ρ δ ε lamU lamS D x₀
    0 < τ₁₂ ∧ 0 < τ₃₄ ∧ 0 < T ∧ ContinuousOn γ (Icc 0 T) ∧
    γ 0 = vec2 x₀ δ ∧ γ 0 ∈ sigma1 δ ∧ γ τ₁₂ = vec2 δ y₂ ∧ γ τ₁₂ ∈ sigma2 δ ∧
    γ (τ₁₂ + 1) = toAmbientU2 D (vec2 x₃ (-ε)) ∧ γ (τ₁₂ + 1) ∈ toAmbientU2 D '' sigma3 ε ∧
    γ (τ₁₂ + 1 + τ₃₄) = toAmbientU2 D (vec2 (-ε) y₄) ∧
    γ (τ₁₂ + 1 + τ₃₄) ∈ toAmbientU2 D '' sigma4 ε ∧
    γ T = vec2 (returnMap1 μ₁ μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) x₀) δ := by
  intro τ₁₂ y₂ x₃ τ₃₄ y₄ T γ
  obtain ⟨hτ₁₂, hd₁₂, _, h12_0, h12_s1, h12_τ, h12_s2⟩ := snTrajectory_hits_sigma2 hρ hδ hx₀
  obtain ⟨hτ₃₄, hd₃₄, _, h34_0, h34_s3, h34_τ, h34_s4⟩ :=
    saddleNormalForm_neg_hits_sigma4 hε hU hS hx₃.1 hx₃.2
  have h34_end : saddleTrajectory ε lamU lamS x₃ τ₃₄ = vec2 (-ε) y₄ := by
    simpa only [saddleTrajectory_def] using h34_τ
  have hT_pos : 0 < T := by dsimp only [T, planarLoopPeriod_def]; linarith [Real.pi_pos]
  have hc₁ : ContinuousOn (snTrajectory μ₁ ρ δ x₀) (Icc 0 τ₁₂) := fun t ht ↦
    (hd₁₂ t ht).continuousAt.continuousWithinAt
  have hc₂ := continuousOn_shift_Icc (a := τ₁₂) (d := 1)
    (continuous_corridor23Trajectory δ ε μ₂ D y₂).continuousOn
  have hc₃ : ContinuousOn (fun t ↦ toAmbientU2 D (saddleTrajectory ε lamU lamS x₃ (t - (τ₁₂ + 1))))
      (Icc (τ₁₂ + 1) (τ₁₂ + 1 + τ₃₄)) :=
    (isometry_toAmbientU2 D).continuous.comp_continuousOn
      (continuousOn_shift_Icc (a := τ₁₂ + 1) (d := τ₃₄)
        fun t ht ↦ (hd₃₄ t ht).continuousAt.continuousWithinAt)
  have hc₄ : ContinuousOn (fun t ↦ corridor41Trajectory δ ε μ₃ D y₄ (t - (τ₁₂ + 1 + τ₃₄)))
      (Icc (τ₁₂ + 1 + τ₃₄) T) := by
    change ContinuousOn _ (Icc (τ₁₂ + 1 + τ₃₄) ((τ₁₂ + 1 + τ₃₄) + Real.pi))
    exact continuousOn_shift_Icc (a := τ₁₂ + 1 + τ₃₄) (d := Real.pi)
      (continuous_corridor41Trajectory δ ε μ₃ D y₄).continuousOn
  have hglue234 := continuousOn_ite3_Icc (by linarith) (by linarith)
    (by dsimp only [T, planarLoopPeriod_def]; linarith [Real.pi_pos]) hc₂ hc₃ hc₄
    (by rw [add_sub_cancel_left, corridor23Trajectory_one, sub_self]
        simp only [saddleTrajectory_def, mul_zero, Real.exp_zero, mul_one]; rfl)
    (by rw [show τ₁₂ + 1 + τ₃₄ - (τ₁₂ + 1) = τ₃₄ by ring, sub_self, h34_end,
      corridor41Trajectory_zero])
  have hcont : ContinuousOn γ (Icc 0 T) := continuousOn_ite_Icc hτ₁₂.le
    (by dsimp only [T, planarLoopPeriod_def]; linarith [Real.pi_pos]) hc₁ hglue234
    (by rw [ite_eq_left (by linarith), sub_self, corridor23Trajectory_zero, h12_τ])
  have hγ0 : γ 0 = snTrajectory μ₁ ρ δ x₀ 0 := by
    dsimp only [γ]; rw [planarLoopCycle_def]; dsimp only; exact ite_eq_left hτ₁₂.le
  have hγt1 : γ τ₁₂ = snTrajectory μ₁ ρ δ x₀ τ₁₂ := by
    dsimp only [γ]; rw [planarLoopCycle_def]; dsimp only; exact ite_eq_left le_rfl
  have hγt2 : γ (τ₁₂ + 1) = toAmbientU2 D (vec2 x₃ (-ε)) := by
    dsimp only [γ]; rw [planarLoopCycle_def]; dsimp only
    split_ifs <;> first | (rw [add_sub_cancel_left, corridor23Trajectory_one]) | linarith
  have hγt3 : γ (τ₁₂ + 1 + τ₃₄) = toAmbientU2 D (vec2 (-ε) y₄) := by
    dsimp only [γ]; rw [planarLoopCycle_def]; dsimp only
    split_ifs <;> first
      | (rw [show τ₁₂ + 1 + τ₃₄ - (τ₁₂ + 1) = τ₃₄ by ring, h34_end]) | linarith
  have hγT : γ T = vec2 (returnMap1 μ₁ μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) x₀) δ := by
    have hpi := Real.pi_pos; dsimp only [γ]; rw [planarLoopCycle_def]; dsimp only
    split_ifs <;> try (dsimp only [T, planarLoopPeriod_def] at *; linarith)
    rw [show T - (τ₁₂ + 1 + τ₃₄) = Real.pi by dsimp only [T, planarLoopPeriod_def]; ring,
      corridor41Trajectory_pi]
    rfl
  have hs3 : vec2 x₃ (-ε) ∈ sigma3 ε := by simpa only [h34_0] using h34_s3
  have hs4 : vec2 (-ε) y₄ ∈ sigma4 ε := by simpa only [h34_τ] using h34_s4
  refine ⟨hτ₁₂, hτ₃₄, hT_pos, hcont, hγ0 ▸ h12_0, hγ0 ▸ h12_s1, hγt1 ▸ h12_τ, hγt1 ▸ h12_s2,
    hγt2, hγt2 ▸ mem_image_of_mem _ hs3, hγt3, hγt3 ▸ mem_image_of_mem _ hs4, hγT⟩

/-- Periodic extension of `planarLoopCycle` across `ℝ` with period `T = planarLoopPeriod`. -/
noncomputable def planarLoopOrbit (μ₁ μ₂ μ₃ ρ δ ε lamU lamS D x₀ t : ℝ) : E₂ :=
  let T := planarLoopPeriod μ₁ μ₂ ρ δ ε lamU x₀
  planarLoopCycle μ₁ μ₂ μ₃ ρ δ ε lamU lamS D x₀ (t - (Int.floor (t / T) : ℝ) * T)

lemma planarLoopOrbit_def (μ₁ μ₂ μ₃ ρ δ ε lamU lamS D x₀ t : ℝ) :
    planarLoopOrbit μ₁ μ₂ μ₃ ρ δ ε lamU lamS D x₀ t =
      (let T := planarLoopPeriod μ₁ μ₂ ρ δ ε lamU x₀
       planarLoopCycle μ₁ μ₂ μ₃ ρ δ ε lamU lamS D x₀ (t - (Int.floor (t / T) : ℝ) * T)) := rfl

/-- From any fixed point `xStar` of `returnMap1` in the transit domain with
`t23 (-1) μ₂ (t12 μ₁ ρ δ xStar) ∈ (-ε, 0)`, `planarLoopOrbit` realizes a globally continuous
periodic orbit on `ℝ` of positive period `T` visiting all four Poincaré sections. -/
theorem planarLoopOrbit_periodic_of_isFixedPt_returnMap1
    {μ₁ μ₂ μ₃ ρ δ ε lamU lamS D xStar : ℝ}
    (hρ : ρ < 0) (hδ : 0 < δ) (hε : 0 < ε) (hU : 0 < lamU) (hS : lamS < 0)
    (hxStar : xStar ∈ Ioo (if μ₁ < 0 then -δ else Real.sqrt μ₁) δ)
    (hx₃ : t23 (-1) μ₂ (t12 μ₁ ρ δ xStar) ∈ Ioo (-ε) 0)
    (hfix : IsFixedPt (returnMap1 μ₁ μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1)) xStar) :
    let T := planarLoopPeriod μ₁ μ₂ ρ δ ε lamU xStar
    let γ := planarLoopOrbit μ₁ μ₂ μ₃ ρ δ ε lamU lamS D xStar
    let t₁ := tau12 μ₁ δ xStar; let t₂ := t₁ + 1
    let t₃ := t₂ + tau34 ε lamU (t23 (-1) μ₂ (t12 μ₁ ρ δ xStar))
    0 < T ∧ Continuous γ ∧ Periodic γ T ∧ γ 0 = vec2 xStar δ ∧ γ 0 ∈ sigma1 δ ∧
    t₁ ∈ Ioo 0 T ∧ γ t₁ = vec2 δ (t12 μ₁ ρ δ xStar) ∧ γ t₁ ∈ sigma2 δ ∧
    t₂ ∈ Ioo 0 T ∧ γ t₂ = toAmbientU2 D (vec2 (t23 (-1) μ₂ (t12 μ₁ ρ δ xStar)) (-ε)) ∧
      γ t₂ ∈ toAmbientU2 D '' sigma3 ε ∧
    t₃ ∈ Ioo 0 T ∧
      γ t₃ = toAmbientU2 D (vec2 (-ε) (t34 ε lamU lamS (t23 (-1) μ₂ (t12 μ₁ ρ δ xStar)))) ∧
      γ t₃ ∈ toAmbientU2 D '' sigma4 ε := by
  intro T γ t₁ t₂ t₃
  obtain ⟨hτ₁₂, _, hT_pos, hcont, hc_0, hc_s1, hc_t₁, hc_s2, hc_t₂, hc_s3, hc_t₃, hc_s4, hc_T⟩ :=
    planarLoopCycle_spec (D := D) hρ hδ hε hU hS hxStar hx₃
  have hmatch : planarLoopCycle μ₁ μ₂ μ₃ ρ δ ε lamU lamS D xStar T =
      planarLoopCycle μ₁ μ₂ μ₃ ρ δ ε lamU lamS D xStar 0 := by rw [hc_T, hc_0, hfix.eq]
  have heq_Ico : ∀ t ∈ Ico 0 T,
      γ t = planarLoopCycle μ₁ μ₂ μ₃ ρ δ ε lamU lamS D xStar t := fun t ht ↦ by
    have hfl : Int.floor (t / T) = 0 := Int.floor_eq_iff.mpr
      ⟨by simpa using div_nonneg ht.1 hT_pos.le, by simpa using (div_lt_one hT_pos).mpr ht.2⟩
    dsimp only [γ]; rw [planarLoopOrbit_def]; dsimp only
    change planarLoopCycle μ₁ μ₂ μ₃ ρ δ ε lamU lamS D xStar (t - (Int.floor (t / T) : ℝ) * T) = _
    rw [hfl]; simp
  have ht₁_in : t₁ ∈ Ioo 0 T :=
    ⟨hτ₁₂, by dsimp only [T, t₁, planarLoopPeriod_def]; linarith [Real.pi_pos]⟩
  have ht₂_in : t₂ ∈ Ioo 0 T :=
    ⟨by dsimp only [t₂]; linarith,
      by dsimp only [T, t₂, t₁, planarLoopPeriod_def]; linarith [Real.pi_pos]⟩
  have ht₃_in : t₃ ∈ Ioo 0 T :=
    ⟨by dsimp only [t₃, t₂]; linarith,
      by dsimp only [T, t₃, t₂, t₁, planarLoopPeriod_def]; linarith [Real.pi_pos]⟩
  have hper : Periodic γ T := by
    change Periodic (fun t ↦ planarLoopCycle μ₁ μ₂ μ₃ ρ δ ε lamU lamS D xStar
      (t - (Int.floor (t / T) : ℝ) * T)) T
    exact periodic_periodicExtend hT_pos
  refine ⟨hT_pos, continuous_periodicExtend hT_pos hcont hmatch, hper,
    (heq_Ico 0 (left_mem_Ico.mpr hT_pos)) ▸ hc_0,
    (heq_Ico 0 (left_mem_Ico.mpr hT_pos)) ▸ hc_s1,
    ht₁_in, (heq_Ico t₁ (Ioo_subset_Ico_self ht₁_in)) ▸ hc_t₁,
    (heq_Ico t₁ (Ioo_subset_Ico_self ht₁_in)) ▸ hc_s2,
    ht₂_in, (heq_Ico t₂ (Ioo_subset_Ico_self ht₂_in)) ▸ hc_t₂,
    (heq_Ico t₂ (Ioo_subset_Ico_self ht₂_in)) ▸ hc_s3,
    ht₃_in, (heq_Ico t₃ (Ioo_subset_Ico_self ht₃_in)) ▸ hc_t₃,
    (heq_Ico t₃ (Ioo_subset_Ico_self ht₃_in)) ▸ hc_s4⟩

private lemma ambient_saddle_stable_orbit {D ε lamU lamS T₀ : ℝ}
    (hε : 0 < ε) (hS : lamS < 0) :
    let γ : ℝ → E₂ := fun t ↦ toAmbientU2 D (vec2 0 (-ε * Real.exp (lamS * (t - T₀))))
    let p₂ : E₂ := toAmbientU2 D 0
    ContinuousOn γ (Ici T₀) ∧
    (∀ t : ℝ, HasDerivAt γ (vec2 (lamS * (γ t 0 - D)) (lamU * γ t 1)) t) ∧
    (∀ t ≥ T₀, γ t ∈ toAmbientU2 D '' u2Box ε ∧
      ‖γ t - p₂‖ = ε * Real.exp (lamS * (t - T₀))) ∧
    Tendsto γ atTop (𝓝 p₂) ∧
    (fun t : ℝ ↦ ‖γ t - p₂‖ * Real.exp (-lamS * t)) =O[atTop] (1 : ℝ → ℝ) := by
  intro γ p₂
  obtain ⟨hd₀, _, _, hbox₀, htend₀⟩ := saddleNormalForm_zero_stable (lamU := lamU) hε hS
  have hode : ∀ t : ℝ, HasDerivAt γ (vec2 (lamS * (γ t 0 - D)) (lamU * γ t 1)) t := fun t ↦ by
    have hloc : HasDerivAt (fun s ↦ vec2 0 (-ε * Real.exp (lamS * (s - T₀))))
        (saddleNormalFormField lamU lamS (vec2 0 (-ε * Real.exp (lamS * (t - T₀))))) t := by
      simpa only [Function.comp_def, one_smul] using
        (hd₀ (t - T₀)).scomp t ((hasDerivAt_id' t).sub_const T₀)
    simpa [Function.comp_def, γ] using toAmbientU2_saddle_ode hloc
  have hnorm : ∀ t ≥ T₀, ‖γ t - p₂‖ = ε * Real.exp (lamS * (t - T₀)) := fun t _ ↦ by
    rw [show γ t - p₂ = toAmbientU2 D (vec2 0 (-ε * Real.exp (lamS * (t - T₀)))) - toAmbientU2 D 0
        by rfl, ← dist_eq_norm, (isometry_toAmbientU2 D).dist_eq, dist_zero_right, norm_vec2_zero,
      abs_mul, abs_neg, abs_of_pos hε, abs_of_pos (Real.exp_pos _)]
  have htend : Tendsto γ atTop (𝓝 p₂) := by
    have hloc : Tendsto (fun t ↦ vec2 0 (-ε * Real.exp (lamS * (t - T₀)))) atTop (𝓝 (0 : E₂)) := by
      simpa only [Function.comp_def, sub_eq_add_neg, id_eq] using
        htend₀.comp (tendsto_atTop_add_const_right atTop (-T₀) tendsto_id)
    simpa [γ, p₂, Function.comp_def] using ((isometry_toAmbientU2 D).continuous.tendsto 0).comp hloc
  refine ⟨fun t _ ↦ (hode t).continuousAt.continuousWithinAt, hode, fun t ht ↦
    ⟨mem_image_of_mem _ (hbox₀ (t - T₀) (sub_nonneg.mpr ht)), hnorm t ht⟩, htend, ?_⟩
  refine isBigO_norm_exp_atTop (p := p₂) (r := lamS) (C := ε * Real.exp (-lamS * T₀))
    (T₀ := T₀) fun t ht ↦ ?_
  rw [hnorm t ht, mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma ambient_saddle_unstable_orbit {D ε lamU lamS : ℝ}
    (hε : 0 < ε) (hU : 0 < lamU) :
    let γ : ℝ → E₂ := fun t ↦ toAmbientU2 D (vec2 (-ε * Real.exp (lamU * t)) 0)
    let p₂ : E₂ := toAmbientU2 D 0
    ContinuousOn γ (Iic 0) ∧
    (∀ t : ℝ, HasDerivAt γ (vec2 (lamS * (γ t 0 - D)) (lamU * γ t 1)) t) ∧
    (∀ t ≤ 0, γ t ∈ toAmbientU2 D '' u2Box ε) ∧
    γ 0 = toAmbientU2 D (vec2 (-ε) 0) ∧ γ 0 ∈ toAmbientU2 D '' sigma4 ε ∧
    Tendsto γ atBot (𝓝 p₂) ∧
    (fun t : ℝ ↦ ‖γ t - p₂‖ * Real.exp (-lamU * t)) =O[atBot] (1 : ℝ → ℝ) := by
  intro γ p₂
  have hode : ∀ t : ℝ, HasDerivAt γ (vec2 (lamS * (γ t 0 - D)) (lamU * γ t 1)) t := fun t ↦ by
    have hloc : HasDerivAt (fun s ↦ vec2 (-ε * Real.exp (lamU * s)) 0)
        (saddleNormalFormField lamU lamS (vec2 (-ε * Real.exp (lamU * t)) 0)) t := by
      simpa [saddleNormalFormField_def] using
        hasDerivAt_vec2 (hasDerivAt_const_mul_exp (-ε) lamU t) (hasDerivAt_const t (0 : ℝ))
    simpa [Function.comp_def, γ] using toAmbientU2_saddle_ode hloc
  have hnorm : ∀ t : ℝ, ‖γ t - p₂‖ = ε * Real.exp (lamU * t) := fun t ↦ by
    rw [show γ t - p₂ = toAmbientU2 D (vec2 (-ε * Real.exp (lamU * t)) 0) - toAmbientU2 D 0
        by rfl, ← dist_eq_norm, (isometry_toAmbientU2 D).dist_eq, dist_zero_right, norm_vec2_fst,
      abs_mul, abs_neg, abs_of_pos hε, abs_of_pos (Real.exp_pos _)]
  have htend : Tendsto γ atBot (𝓝 p₂) := by
    have hloc : Tendsto (fun t ↦ vec2 (-ε * Real.exp (lamU * t)) 0) atBot (𝓝 (0 : E₂)) := by
      have hfn : (fun t ↦ vec2 (-ε * Real.exp (lamU * t)) 0) =
          fun t ↦ (-ε * Real.exp (lamU * t)) • vec2 1 0 := by ext t i; fin_cases i <;> simp
      rw [hfn, show (0 : E₂) = (0 : ℝ) • vec2 1 0 by simp]
      simpa [Function.comp_def] using
        ((Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hU)).const_mul (-ε)).smul_const
          (vec2 1 0)
    simpa [γ, p₂, Function.comp_def] using ((isometry_toAmbientU2 D).continuous.tendsto 0).comp hloc
  refine ⟨fun t _ ↦ (hode t).continuousAt.continuousWithinAt, hode, fun t ht ↦ ?_,
    by simp [γ], ?_, htend, isBigO_norm_exp_atBot (T₀ := 0) fun t _ ↦ (hnorm t).le⟩
  · refine mem_image_of_mem _ ?_
    rw [mem_u2Box_iff]; simp only [vec2_apply_zero, vec2_apply_one, abs_zero]
    have hle : ε * Real.exp (lamU * t) ≤ ε := mul_le_of_le_one_right hε.le
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hU.le ht))
    exact ⟨by rw [abs_mul, abs_neg, abs_of_pos hε, abs_of_pos (Real.exp_pos _)]; exact hle, hε.le⟩
  · simp only [γ, mul_zero, Real.exp_zero, mul_one]
    exact mem_image_of_mem _ (by simp [mem_sigma4_iff, hε])

private lemma sn_stable_forward_orbit {μ₁ ρ δ T₀ : ℝ}
    (hμ₁ : 0 ≤ μ₁) (hδ : Real.sqrt μ₁ < δ) (hρ : ρ < 0) :
    let γ : ℝ → E₂ := fun t ↦ vec2 (Real.sqrt μ₁) (δ * Real.exp (ρ * (t - T₀)))
    let q₁ : E₂ := vec2 (Real.sqrt μ₁) 0
    ContinuousOn γ (Ici T₀) ∧
    (∀ t : ℝ, HasDerivAt γ (snNormalFormField μ₁ ρ (γ t)) t) ∧
    (∀ t ≥ T₀, γ t ∈ u1Box δ ∧ ‖γ t - q₁‖ = δ * Real.exp (ρ * (t - T₀))) ∧
    Tendsto γ atTop (𝓝 q₁) ∧
    (fun t : ℝ ↦ ‖γ t - q₁‖ * Real.exp (-ρ * t)) =O[atTop] (1 : ℝ → ℝ) := by
  intro γ q₁
  have hδ_pos : 0 < δ := (Real.sqrt_nonneg μ₁).trans_lt hδ
  have hode : ∀ t : ℝ, HasDerivAt γ (snNormalFormField μ₁ ρ (γ t)) t := fun t ↦ by
    have hx : HasDerivAt (fun _ : ℝ ↦ Real.sqrt μ₁) ((Real.sqrt μ₁) ^ 2 - μ₁) t := by
      rw [Real.sq_sqrt hμ₁, sub_self]; exact hasDerivAt_const t _
    have hy : HasDerivAt (fun s ↦ δ * Real.exp (ρ * (s - T₀)))
        (ρ * (δ * Real.exp (ρ * (t - T₀)))) t := by
      simpa only [Function.comp_def, mul_one] using
        ((hasDerivAt_const_mul_exp δ ρ (t - T₀)).comp t ((hasDerivAt_id' t).sub_const T₀))
    simpa [γ, snNormalFormField_def] using hasDerivAt_vec2 hx hy
  have hnorm : ∀ t ≥ T₀, ‖γ t - q₁‖ = δ * Real.exp (ρ * (t - T₀)) := fun t _ ↦ by
    rw [show γ t - q₁ = vec2 0 (δ * Real.exp (ρ * (t - T₀))) by simp [γ, q₁],
      norm_vec2_zero, abs_mul, abs_of_pos hδ_pos, abs_of_pos (Real.exp_pos _)]
  have htend : Tendsto γ atTop (𝓝 q₁) := by
    have hfn : γ = fun t ↦ vec2 (Real.sqrt μ₁) ((δ * Real.exp (-ρ * T₀)) * Real.exp (ρ * t)) := by
      funext t; dsimp only [γ]; apply vec2_ext
      · rfl
      · rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [hfn]
    have hconts : Continuous (fun y : ℝ ↦ vec2 (Real.sqrt μ₁) y) := by
      have : (fun y : ℝ ↦ vec2 (Real.sqrt μ₁) y) = fun y ↦ q₁ + y • vec2 0 1 := by
        ext y i; fin_cases i <;> simp [q₁]
      rw [this]; exact continuous_const.add (continuous_id.smul continuous_const)
    have he : Tendsto (fun t ↦ (δ * Real.exp (-ρ * T₀)) * Real.exp (ρ * t)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hρ)).const_mul
        (δ * Real.exp (-ρ * T₀))
    simpa [q₁, Function.comp_def] using (hconts.tendsto 0).comp he
  refine ⟨fun t _ ↦ (hode t).continuousAt.continuousWithinAt, hode, fun t ht ↦ ?_, htend, ?_⟩
  · have hexp_le : δ * Real.exp (ρ * (t - T₀)) ≤ δ := mul_le_of_le_one_right hδ_pos.le
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hρ.le (sub_nonneg.mpr ht)))
    refine ⟨?_, hnorm t ht⟩
    rw [mem_u1Box_iff]
    simp only [γ, vec2_apply_zero, vec2_apply_one, abs_of_nonneg (Real.sqrt_nonneg μ₁)]
    exact ⟨hδ.le, by rw [abs_of_nonneg (mul_nonneg hδ_pos.le (Real.exp_pos _).le)]; exact hexp_le⟩
  · refine isBigO_norm_exp_atTop (p := q₁) (r := ρ) (C := δ * Real.exp (-ρ * T₀))
      (T₀ := T₀) fun t ht ↦ ?_
    rw [hnorm t ht, mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma sn_unstable_backward_orbit {μ₁ ρ δ : ℝ}
    (hμ₁ : 0 ≤ μ₁) (hδ : Real.sqrt μ₁ < δ) :
    ∃ γ : ℝ → E₂, ContinuousOn γ (Iic 0) ∧
      (∀ t < 0, HasDerivAt γ (snNormalFormField μ₁ ρ (γ t)) t) ∧
      (∀ t ≤ 0, γ t ∈ u1Box δ) ∧ γ 0 = vec2 δ 0 ∧
      Tendsto γ atBot (𝓝 (vec2 (Real.sqrt μ₁) 0)) := by
  have hδ_pos : 0 < δ := (Real.sqrt_nonneg μ₁).trans_lt hδ
  rcases eq_or_lt_of_le hμ₁ with rfl | hpos
  · refine ⟨fun t ↦ vec2 (δ / (1 - δ * t)) 0, ?_, ?_, ?_, by simp, ?_⟩
    · intro t ht; have hden : 1 - δ * t ≠ 0 := by nlinarith [mem_Iic.mp ht]
      exact (hasDerivAt_vec2 (hasDerivAt_recip_orbit hden)
        (hasDerivAt_const t (0 : ℝ))).continuousAt.continuousWithinAt
    · intro t ht; have hden : 1 - δ * t ≠ 0 := by nlinarith
      simpa [snNormalFormField_def] using
        hasDerivAt_vec2 (hasDerivAt_recip_orbit hden) (hasDerivAt_const t (0 : ℝ))
    · intro t ht; have hge : 1 ≤ 1 - δ * t := by nlinarith
      rw [mem_u1Box_iff]; simp only [vec2_apply_zero, vec2_apply_one, abs_zero]
      exact ⟨abs_le.mpr ⟨by linarith [div_nonneg hδ_pos.le (by linarith : 0 ≤ 1 - δ * t)],
        div_le_self hδ_pos.le hge⟩, hδ_pos.le⟩
    · have hden_atBot : Tendsto (fun t ↦ 1 - δ * t) atBot atTop := by
        simpa [sub_eq_add_neg, mul_neg] using
          tendsto_const_nhds.add_atTop (tendsto_neg_atBot_atTop.const_mul_atTop hδ_pos)
      have hfn : (fun t ↦ vec2 (δ / (1 - δ * t)) 0) = fun t ↦ (δ / (1 - δ * t)) • vec2 1 0 := by
        ext t i; fin_cases i <;> simp
      rw [Real.sqrt_zero, hfn, show vec2 0 0 = (0 : ℝ) • vec2 1 0 by simp]
      exact (tendsto_const_nhds.div_atTop hden_atBot).smul_const (vec2 1 0)
  · set s := Real.sqrt μ₁; have hs : 0 < s := Real.sqrt_pos.mpr hpos
    have hs_sq : s ^ 2 = μ₁ := Real.sq_sqrt hμ₁
    set c := (δ - s) / (δ + s)
    have hc_pos : 0 < c := div_pos (sub_pos.mpr hδ) (by linarith)
    have hc_lt : c < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have hden_ge : ∀ t ≤ 0, 1 - c ≤ 1 - c * Real.exp (2 * s * t) := fun t ht ↦ by
      have hexp : Real.exp (2 * s * t) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (mul_pos two_pos hs).le ht)
      nlinarith
    have hx_0 : s * (1 + c) / (1 - c) = δ := by
      dsimp only [c]; field_simp [(by linarith : δ + s ≠ 0), hs.ne']; ring
    let γ : ℝ → E₂ := fun t ↦
      vec2 (s * (1 + c * Real.exp (2 * s * t)) / (1 - c * Real.exp (2 * s * t))) 0
    have hderiv : ∀ t ≤ 0, HasDerivAt γ (snNormalFormField μ₁ ρ (γ t)) t := fun t ht ↦ by
      have hden_ne : 1 - c * Real.exp (2 * s * t) ≠ 0 := by linarith [hden_ge t ht]
      have hu := hasDerivAt_const_mul_exp c (2 * s) t
      have hxd : HasDerivAt
          (fun r ↦ s * (1 + c * Real.exp (2 * s * r)) / (1 - c * Real.exp (2 * s * r)))
          ((s * (1 + c * Real.exp (2 * s * t)) / (1 - c * Real.exp (2 * s * t))) ^ 2 - μ₁) t := by
        refine (((hu.const_add (1 : ℝ)).const_mul s).fun_div (hu.const_sub (1 : ℝ))
          hden_ne).congr_deriv ?_
        set u := c * Real.exp (2 * s * t); rw [← hs_sq]; field_simp [hden_ne]; ring
      simpa [γ, snNormalFormField_def] using hasDerivAt_vec2 hxd (hasDerivAt_const t (0 : ℝ))
    refine ⟨γ, fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt,
      fun t ht ↦ hderiv t ht.le, fun t ht ↦ ?_, by simp [γ, hx_0], ?_⟩
    · rw [mem_u1Box_iff]; simp only [γ, vec2_apply_zero, vec2_apply_one, abs_zero]
      have hden_pos : 0 < 1 - c * Real.exp (2 * s * t) := by linarith [hden_ge t ht]
      have hexp_le : Real.exp (2 * s * t) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (mul_pos two_pos hs).le ht)
      have hlo : 0 < s * (1 + c * Real.exp (2 * s * t)) / (1 - c * Real.exp (2 * s * t)) :=
        div_pos (mul_pos hs (by positivity)) hden_pos
      have hhi : s * (1 + c * Real.exp (2 * s * t)) / (1 - c * Real.exp (2 * s * t)) ≤ δ := by
        rw [← hx_0, div_le_div_iff₀ hden_pos (by linarith : 0 < 1 - c)]
        nlinarith [mul_le_mul_of_nonneg_left hexp_le hc_pos.le]
      exact ⟨abs_le.mpr ⟨by linarith, hhi⟩, hδ_pos.le⟩
    · have hexp_bot : Tendsto (fun t ↦ Real.exp (2 * s * t)) atBot (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot (mul_pos two_pos hs))
      have hx_bot : Tendsto (fun t ↦ s * (1 + c * Real.exp (2 * s * t)) /
          (1 - c * Real.exp (2 * s * t))) atBot (𝓝 s) := by
        have h := ((tendsto_const_nhds (x := (1 : ℝ)).add (hexp_bot.const_mul c)).const_mul s).div
          (tendsto_const_nhds (x := (1 : ℝ)).sub (hexp_bot.const_mul c)) (by simp)
        convert h using 2; ring
      have hfn : γ = fun t ↦ (s * (1 + c * Real.exp (2 * s * t)) /
          (1 - c * Real.exp (2 * s * t))) • vec2 1 0 := by ext t i; fin_cases i <;> simp [γ]
      rw [hfn, show vec2 s 0 = s • vec2 1 0 by simp]
      exact hx_bot.smul_const (vec2 1 0)

/-- Non-central SNIC trajectory realization at `μ₁ = 0`: when `-ε < μ₂ < 0` and
`returnMap1 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) 0 = 0`, constructs a globally continuous
trajectory on `ℝ` converging to `pq₁ = vec2 0 0` in backward time, exiting `U₁` at `vec2 δ 0`,
traversing `C₂₃ → U₂ → C₄₁` to `vec2 0 δ ∈ Σ₁`, and then decaying exponentially as
`O(exp (ρ * t))` along `x = 0` back to `pq₁`. -/
theorem planarLoopNonCentralSnic_of_returnMap1_zero
    {μ₂ μ₃ ρ δ ε lamU lamS D : ℝ}
    (hρ : ρ < 0) (hδ : 0 < δ) (hε : 0 < ε) (hU : 0 < lamU) (hS : lamS < 0)
    (hμ₂ : μ₂ ∈ Ioo (-ε) 0)
    (hfix : returnMap1 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) 0 = 0) :
    let τ₃₄ := tau34 ε lamU μ₂; let T := 1 + τ₃₄ + Real.pi
    ∃ γ : ℝ → E₂, Continuous γ ∧ Tendsto γ atBot (𝓝 (vec2 0 0)) ∧
      (∀ t < 0, HasDerivAt γ (snNormalFormField 0 ρ (γ t)) t) ∧ (∀ t ≤ 0, γ t ∈ u1Box δ) ∧
      γ 0 = vec2 δ 0 ∧ γ 0 ∈ sigma2 δ ∧
      (∀ t ∈ Ioo 0 1, HasDerivAt γ (vec2 (D - ε - δ) (-μ₂)) t) ∧
      γ 1 = toAmbientU2 D (vec2 μ₂ (-ε)) ∧ γ 1 ∈ toAmbientU2 D '' sigma3 ε ∧
      (∀ t ∈ Ioo 1 (1 + τ₃₄),
        HasDerivAt γ (vec2 (lamS * (γ t 0 - D)) (lamU * γ t 1)) t ∧
        γ t ∈ toAmbientU2 D '' u2Box ε) ∧
      γ (1 + τ₃₄) = toAmbientU2 D (vec2 (-ε) (t34 ε lamU lamS μ₂)) ∧
      γ (1 + τ₃₄) ∈ toAmbientU2 D '' sigma4 ε ∧ γ T = vec2 0 δ ∧ γ T ∈ sigma1 δ ∧
      (∀ t ≥ T, γ t 0 = 0 ∧ γ t ∈ u1Box δ ∧ ‖γ t‖ = δ * Real.exp (ρ * (t - T))) ∧
      (∀ t > T, HasDerivAt γ (snNormalFormField 0 ρ (γ t)) t) ∧
      Tendsto γ atTop (𝓝 (vec2 0 0)) ∧
      (fun t : ℝ ↦ ‖γ t‖ * Real.exp (-ρ * t)) =O[atTop] (1 : ℝ → ℝ) := by
  intro τ₃₄ T
  obtain ⟨hτ₃₄, hd₃₄, hbox₃₄, h34_0, h34_s3, h34_τ, h34_s4⟩ :=
    saddleNormalForm_neg_hits_sigma4 hε hU hS hμ₂.1 hμ₂.2
  change ∀ t ∈ Icc 0 τ₃₄, HasDerivAt (saddleTrajectory ε lamU lamS μ₂)
    (saddleNormalFormField lamU lamS (saddleTrajectory ε lamU lamS μ₂ t)) t at hd₃₄
  have h34_end : saddleTrajectory ε lamU lamS μ₂ τ₃₄ = vec2 (-ε) (t34 ε lamU lamS μ₂) := by
    simpa only [saddleTrajectory_def] using h34_τ
  obtain ⟨γb, hγb_cont, hγb_ode, hγb_box, hγb_0, hγb_bot⟩ :=
    sn_unstable_backward_orbit (μ₁ := 0) (ρ := ρ) le_rfl (by simpa using hδ)
  obtain ⟨hγf_cont, hγf_ode, hγf_box, hγf_tend, hγf_O⟩ :=
    sn_stable_forward_orbit (μ₁ := 0) (T₀ := T) le_rfl (by simpa using hδ) hρ
  let y₄ : ℝ := t34 ε lamU lamS μ₂
  let γm : ℝ → E₂ := fun t ↦
    if t ≤ 1 then corridor23Trajectory δ ε μ₂ D 0 t
    else if t ≤ 1 + τ₃₄ then toAmbientU2 D (saddleTrajectory ε lamU lamS μ₂ (t - 1))
    else corridor41Trajectory δ ε μ₃ D y₄ (t - (1 + τ₃₄))
  let γf : ℝ → E₂ := fun t ↦ vec2 (Real.sqrt 0) (δ * Real.exp (ρ * (t - T)))
  let γ : ℝ → E₂ := fun t ↦ if t ≤ 0 then γb t else if t ≤ T then γm t else γf t
  have hT_pos : 0 < T := by dsimp only [T]; linarith [Real.pi_pos]
  have hγm_cont : ContinuousOn γm (Icc 0 T) := by
    have hc₂ := (continuous_corridor23Trajectory δ ε μ₂ D 0).continuousOn (s := Icc 0 1)
    have hc₃ : ContinuousOn (fun t ↦ toAmbientU2 D (saddleTrajectory ε lamU lamS μ₂ (t - 1)))
        (Icc 1 (1 + τ₃₄)) :=
      (isometry_toAmbientU2 D).continuous.comp_continuousOn
        (continuousOn_shift_Icc (a := 1) (d := τ₃₄)
          fun t ht ↦ (hd₃₄ t ht).continuousAt.continuousWithinAt)
    have hc₄ : ContinuousOn (fun t ↦ corridor41Trajectory δ ε μ₃ D y₄ (t - (1 + τ₃₄)))
        (Icc (1 + τ₃₄) T) := by
      change ContinuousOn _ (Icc (1 + τ₃₄) ((1 + τ₃₄) + Real.pi))
      exact continuousOn_shift_Icc (a := 1 + τ₃₄) (d := Real.pi)
        (continuous_corridor41Trajectory δ ε μ₃ D y₄).continuousOn
    exact continuousOn_ite3_Icc zero_le_one (by linarith)
      (by dsimp only [T]; linarith [Real.pi_pos]) hc₂ hc₃ hc₄
      (by rw [corridor23Trajectory_one, t23_zero, sub_self]
          simp only [saddleTrajectory_def, mul_zero, Real.exp_zero, mul_one])
      (by rw [add_sub_cancel_left, sub_self, h34_end, corridor41Trajectory_zero])
  have hret : t41 (-1) μ₃ y₄ = 0 := by simpa only [y₄, returnMap1_zero_at_zero] using hfix
  have hglue_m : γb 0 = γm 0 := by
    rw [hγb_0]; dsimp only [γm]; rw [ite_eq_left zero_le_one, corridor23Trajectory_zero]
  have hglue_f : γm T = γf T := by
    dsimp only [γm, γf]; split_ifs <;> try (dsimp only [T] at *; linarith [Real.pi_pos])
    rw [show T - (1 + τ₃₄) = Real.pi by dsimp only [T]; ring, corridor41Trajectory_pi, hret]; simp
  obtain ⟨hcont, hle, hge, hev_neg, hev_pos⟩ := ite3_spec (γ := γ) rfl hT_pos.le
    hγb_cont hγm_cont hγf_cont hglue_m hglue_f
  have hev_01 : ∀ t₀ ∈ Ioo 0 1, γ =ᶠ[𝓝 t₀] corridor23Trajectory δ ε μ₂ D 0 := fun t₀ ht₀ ↦
    Filter.eventually_of_mem (Ioo_mem_nhds ht₀.1 ht₀.2) fun t ht ↦ by
      have ht' := mem_Ioo.mp ht; dsimp only [γ, γm]
      split_ifs <;> first | rfl | (dsimp only [T] at *; linarith [Real.pi_pos])
  have hev_12 : ∀ t₀ ∈ Ioo 1 (1 + τ₃₄),
      γ =ᶠ[𝓝 t₀] (fun t ↦ toAmbientU2 D (saddleTrajectory ε lamU lamS μ₂ (t - 1))) :=
    fun t₀ ht₀ ↦ Filter.eventually_of_mem (Ioo_mem_nhds ht₀.1 ht₀.2) fun t ht ↦ by
      have ht' := mem_Ioo.mp ht; dsimp only [γ, γm]
      split_ifs <;> first | rfl | (dsimp only [T] at *; linarith [Real.pi_pos])
  have hγ0 : γ 0 = vec2 δ 0 := by rw [hle 0 le_rfl, hγb_0]
  have hγ1 : γ 1 = toAmbientU2 D (vec2 μ₂ (-ε)) := by
    dsimp only [γ, γm]; split_ifs <;> first
      | (rw [corridor23Trajectory_one, t23_zero])
      | (dsimp only [T] at *; linarith [Real.pi_pos])
  have hγτ : γ (1 + τ₃₄) = toAmbientU2 D (vec2 (-ε) (t34 ε lamU lamS μ₂)) := by
    dsimp only [γ, γm]; split_ifs <;> first
      | (rw [add_sub_cancel_left, h34_end]) | (dsimp only [T] at *; linarith [Real.pi_pos])
  have hγT : γ T = vec2 0 δ := by rw [hge T le_rfl]; simp [γf]
  refine ⟨γ, hcont, ?_, fun t ht ↦ ?_, fun t ht ↦ hle t ht ▸ hγb_box t ht, hγ0,
    by rw [hγ0, mem_sigma2_iff]; exact ⟨by simpa using hδ, rfl⟩,
    fun t ht ↦ (corridor23Trajectory_hasDerivAt δ ε μ₂ D 0 t).congr_of_eventuallyEq (hev_01 t ht),
    hγ1, by rw [hγ1]; exact mem_image_of_mem _ (by simpa only [h34_0] using h34_s3),
    fun t ht ↦ ?_, hγτ, by rw [hγτ]; exact mem_image_of_mem _ (by simpa only [h34_τ] using h34_s4),
    hγT, by rw [hγT, mem_sigma1_iff]; exact ⟨by simpa using hδ, rfl⟩,
    fun t ht ↦ ?_, fun t ht ↦ ?_, ?_, ?_⟩
  · simpa only [Real.sqrt_zero] using
      hγb_bot.congr' (eventually_atBot.mpr ⟨0, fun t ht ↦ (hle t ht).symm⟩)
  · have hev := hev_neg t ht
    simpa only [← hev.eq_of_nhds] using (hγb_ode t ht).congr_of_eventuallyEq hev
  · have hsub : t - 1 ∈ Icc 0 τ₃₄ := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hs : HasDerivAt (fun s ↦ saddleTrajectory ε lamU lamS μ₂ (s - 1))
        (saddleNormalFormField lamU lamS (saddleTrajectory ε lamU lamS μ₂ (t - 1))) t := by
      simpa only [Function.comp_def, one_smul] using
        (hd₃₄ (t - 1) hsub).scomp t ((hasDerivAt_id' t).sub_const 1)
    have hd := toAmbientU2_saddle_ode (D := D) hs
    have hev := hev_12 t ht
    have heq : γ t = toAmbientU2 D (saddleTrajectory ε lamU lamS μ₂ (t - 1)) := hev.eq_of_nhds
    exact ⟨by simpa only [Function.comp_def, heq] using hd.congr_of_eventuallyEq hev,
      by rw [heq]; exact mem_image_of_mem _ (hbox₃₄ (t - 1) hsub)⟩
  · rw [hge t ht]; obtain ⟨hbox, hnorm⟩ := hγf_box t ht
    exact ⟨by simp only [γf, Real.sqrt_zero, vec2_apply_zero], hbox,
      by simpa only [γf, Real.sqrt_zero, vec2_zero, sub_zero] using hnorm⟩
  · have hev := hev_pos t ht; dsimp only [γf] at hev
    simpa only [← hev.eq_of_nhds] using (hγf_ode t).congr_of_eventuallyEq hev
  · simpa only [Real.sqrt_zero] using hγf_tend.congr'
      (eventually_atTop.mpr ⟨T + 1, fun t ht ↦ (hev_pos t (by linarith)).eq_of_nhds.symm⟩)
  · refine hγf_O.congr' (eventually_atTop.mpr ⟨T, fun t ht ↦ ?_⟩) EventuallyEq.rfl
    dsimp only; rw [hge t ht]; dsimp only [γf]; simp only [Real.sqrt_zero, vec2_zero, sub_zero]

/-- Homoclinic loop realization at `p₂ = toAmbientU2 D 0`: when `μ₃` lies in the transit
domain of `t12` and `returnMap3 μ₁ μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) 0 = 0`, constructs a
globally continuous trajectory on `ℝ` leaving `p₂` in backward time (`O(exp (lamU * t))`),
passing through `Σ₄ → C₄₁ → Σ₁ → U₁ → Σ₂ → C₂₃` to land at `toAmbientU2 D (vec2 0 (-ε)) ∈ Σ₃`,
and returning exponentially (`O(exp (lamS * t))`) along `W^s(p₂)` to `p₂`. -/
theorem planarLoopHomoclinicP2_of_returnMap3_zero
    {μ₁ μ₂ μ₃ ρ δ ε lamU lamS D : ℝ}
    (hρ : ρ < 0) (hδ : 0 < δ) (hε : 0 < ε) (hU : 0 < lamU) (hS : lamS < 0)
    (hμ₃ : μ₃ ∈ Ioo (if μ₁ < 0 then -δ else Real.sqrt μ₁) δ)
    (hfix : returnMap3 μ₁ μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) 0 = 0) :
    let τ₁₂ := tau12 μ₁ δ μ₃; let T := Real.pi + τ₁₂ + 1; let p₂ := toAmbientU2 D 0
    ∃ γ : ℝ → E₂, Continuous γ ∧ Tendsto γ atBot (𝓝 p₂) ∧
      (fun t : ℝ ↦ ‖γ t - p₂‖ * Real.exp (-lamU * t)) =O[atBot] (1 : ℝ → ℝ) ∧
      (∀ t < 0, HasDerivAt γ (vec2 (lamS * (γ t 0 - D)) (lamU * γ t 1)) t) ∧
      (∀ t ≤ 0, γ t ∈ toAmbientU2 D '' u2Box ε) ∧
      γ 0 = toAmbientU2 D (vec2 (-ε) 0) ∧ γ 0 ∈ toAmbientU2 D '' sigma4 ε ∧
      γ Real.pi = vec2 μ₃ δ ∧ γ Real.pi ∈ sigma1 δ ∧
      (∀ t ∈ Ioo Real.pi (Real.pi + τ₁₂),
        HasDerivAt γ (snNormalFormField μ₁ ρ (γ t)) t ∧ γ t ∈ u1Box δ) ∧
      γ (Real.pi + τ₁₂) = vec2 δ (t12 μ₁ ρ δ μ₃) ∧ γ (Real.pi + τ₁₂) ∈ sigma2 δ ∧
      (∀ t ∈ Ioo (Real.pi + τ₁₂) T, HasDerivAt γ (vec2 (D - ε - δ) (-μ₂)) t) ∧
      γ T = toAmbientU2 D (vec2 0 (-ε)) ∧ γ T ∈ toAmbientU2 D '' sigma3 ε ∧
      (∀ t ≥ T, γ t ∈ toAmbientU2 D '' u2Box ε ∧ ‖γ t - p₂‖ = ε * Real.exp (lamS * (t - T))) ∧
      (∀ t > T, HasDerivAt γ (vec2 (lamS * (γ t 0 - D)) (lamU * γ t 1)) t) ∧
      Tendsto γ atTop (𝓝 p₂) ∧
      (fun t : ℝ ↦ ‖γ t - p₂‖ * Real.exp (-lamS * t)) =O[atTop] (1 : ℝ → ℝ) := by
  intro τ₁₂ T p₂
  obtain ⟨hτ₁₂, hd₁₂, hbox₁₂, h12_0, h12_s1, h12_τ, h12_s2⟩ := snTrajectory_hits_sigma2 hρ hδ hμ₃
  obtain ⟨hγb_cont, hγb_ode, hγb_box, hγb_0, hγb_s4, hγb_bot, hγb_O⟩ :=
    ambient_saddle_unstable_orbit (D := D) (lamS := lamS) hε hU
  obtain ⟨hγf_cont, hγf_ode, hγf_box, hγf_tend, hγf_O⟩ :=
    ambient_saddle_stable_orbit (D := D) (lamU := lamU) (T₀ := T) hε hS
  let y₂ : ℝ := t12 μ₁ ρ δ μ₃
  let γb : ℝ → E₂ := fun t ↦ toAmbientU2 D (vec2 (-ε * Real.exp (lamU * t)) 0)
  let γm : ℝ → E₂ := fun t ↦
    if t ≤ Real.pi then corridor41Trajectory δ ε μ₃ D 0 t
    else if t ≤ Real.pi + τ₁₂ then snTrajectory μ₁ ρ δ μ₃ (t - Real.pi)
    else corridor23Trajectory δ ε μ₂ D y₂ (t - (Real.pi + τ₁₂))
  let γf : ℝ → E₂ := fun t ↦ toAmbientU2 D (vec2 0 (-ε * Real.exp (lamS * (t - T))))
  let γ : ℝ → E₂ := fun t ↦ if t ≤ 0 then γb t else if t ≤ T then γm t else γf t
  have hT_pos : 0 < T := by dsimp only [T]; linarith [Real.pi_pos]
  have h23_zero : t23 (-1) μ₂ y₂ = 0 := by simpa only [y₂, returnMap3_zero hU hS] using hfix
  have hγm_cont : ContinuousOn γm (Icc 0 T) := by
    have hc₄ := (continuous_corridor41Trajectory δ ε μ₃ D 0).continuousOn (s := Icc 0 Real.pi)
    have hc₁ := continuousOn_shift_Icc (a := Real.pi) (d := τ₁₂)
      (fun t ht ↦ (hd₁₂ t ht).continuousAt.continuousWithinAt)
    have hc₂ : ContinuousOn (fun t ↦ corridor23Trajectory δ ε μ₂ D y₂ (t - (Real.pi + τ₁₂)))
        (Icc (Real.pi + τ₁₂) T) := by
      change ContinuousOn _ (Icc (Real.pi + τ₁₂) ((Real.pi + τ₁₂) + 1))
      exact continuousOn_shift_Icc (a := Real.pi + τ₁₂) (d := 1)
        (continuous_corridor23Trajectory δ ε μ₂ D y₂).continuousOn
    exact continuousOn_ite3_Icc Real.pi_pos.le (by linarith) (by dsimp only [T]; linarith)
      hc₄ hc₁ hc₂ (by rw [corridor41Trajectory_pi, t41_zero, sub_self, h12_0])
      (by rw [add_sub_cancel_left, sub_self, h12_τ, corridor23Trajectory_zero])
  have hglue_m : γb 0 = γm 0 := by
    rw [show γb 0 = toAmbientU2 D (vec2 (-ε) 0) from hγb_0]; dsimp only [γm]
    rw [ite_eq_left Real.pi_pos.le, corridor41Trajectory_zero]
  have hglue_f : γm T = γf T := by
    dsimp only [γm, γf]; split_ifs <;> try (dsimp only [T] at *; linarith)
    rw [show T - (Real.pi + τ₁₂) = 1 by dsimp only [T]; ring, corridor23Trajectory_one, h23_zero]
    simp
  obtain ⟨hcont, hle, hge, hev_neg, hev_pos⟩ := ite3_spec (γ := γ) rfl hT_pos.le
    hγb_cont hγm_cont hγf_cont hglue_m hglue_f
  have hev_12 : ∀ t₀ ∈ Ioo Real.pi (Real.pi + τ₁₂),
      γ =ᶠ[𝓝 t₀] (fun t ↦ snTrajectory μ₁ ρ δ μ₃ (t - Real.pi)) := fun t₀ ht₀ ↦
    Filter.eventually_of_mem (Ioo_mem_nhds ht₀.1 ht₀.2) fun t ht ↦ by
      have ht' := mem_Ioo.mp ht; dsimp only [γ, γm]
      split_ifs <;> first | rfl | (dsimp only [T] at *; linarith [Real.pi_pos])
  have hev_23 : ∀ t₀ ∈ Ioo (Real.pi + τ₁₂) T,
      γ =ᶠ[𝓝 t₀] (fun t ↦ corridor23Trajectory δ ε μ₂ D y₂ (t - (Real.pi + τ₁₂))) :=
    fun t₀ ht₀ ↦ Filter.eventually_of_mem (Ioo_mem_nhds ht₀.1 ht₀.2) fun t ht ↦ by
      have ht' := mem_Ioo.mp ht; dsimp only [γ, γm]
      split_ifs <;> first | rfl | (dsimp only [T] at *; linarith [Real.pi_pos])
  have hγ0 : γ 0 = toAmbientU2 D (vec2 (-ε) 0) := by rw [hle 0 le_rfl]; exact hγb_0
  have hγpi : γ Real.pi = vec2 μ₃ δ := by
    dsimp only [γ, γm]; split_ifs <;> first
      | (rw [corridor41Trajectory_pi, t41_zero]) | (dsimp only [T] at *; linarith [Real.pi_pos])
  have hγτ : γ (Real.pi + τ₁₂) = vec2 δ (t12 μ₁ ρ δ μ₃) := by
    dsimp only [γ, γm]; split_ifs <;> first
      | (rw [add_sub_cancel_left, h12_τ]) | (dsimp only [T] at *; linarith [Real.pi_pos])
  have hγT : γ T = toAmbientU2 D (vec2 0 (-ε)) := by rw [hge T le_rfl]; simp [γf]
  refine ⟨γ, hcont, hγb_bot.congr' (eventually_atBot.mpr ⟨0, fun t ht ↦ (hle t ht).symm⟩),
    hγb_O.congr' (eventually_atBot.mpr ⟨0, fun t ht ↦ by dsimp only; rw [hle t ht]⟩)
      EventuallyEq.rfl,
    fun t ht ↦ by
      have hev := hev_neg t ht; dsimp only [γb] at hev
      simpa only [← hev.eq_of_nhds] using (hγb_ode t).congr_of_eventuallyEq hev,
    fun t ht ↦ hle t ht ▸ hγb_box t ht, hγ0, by rw [hγ0]; simpa only [hγb_0] using hγb_s4,
    hγpi, by rw [hγpi]; simpa only [h12_0] using h12_s1,
    fun t ht ↦ ?_, hγτ, by rw [hγτ]; simpa only [h12_τ] using h12_s2,
    fun t ht ↦ ?_, hγT, by rw [hγT]; exact mem_image_of_mem _ (by simp [mem_sigma3_iff, hε]),
    fun t ht ↦ hge t ht ▸ hγf_box t ht,
    fun t ht ↦ by
      have hev := hev_pos t ht; dsimp only [γf] at hev
      simpa only [← hev.eq_of_nhds] using (hγf_ode t).congr_of_eventuallyEq hev,
    hγf_tend.congr' (eventually_atTop.mpr ⟨T + 1, fun t ht ↦
      (hev_pos t (by linarith)).eq_of_nhds.symm⟩),
    hγf_O.congr' (eventually_atTop.mpr ⟨T, fun t ht ↦ by dsimp only; rw [hge t ht]⟩)
      EventuallyEq.rfl⟩
  · have hsub : t - Real.pi ∈ Icc 0 τ₁₂ := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hs : HasDerivAt (fun s ↦ snTrajectory μ₁ ρ δ μ₃ (s - Real.pi))
        (snNormalFormField μ₁ ρ (snTrajectory μ₁ ρ δ μ₃ (t - Real.pi))) t := by
      simpa only [Function.comp_def, one_smul] using
        (hd₁₂ (t - Real.pi) hsub).scomp t ((hasDerivAt_id' t).sub_const Real.pi)
    have hev := hev_12 t ht
    have heq : γ t = snTrajectory μ₁ ρ δ μ₃ (t - Real.pi) := hev.eq_of_nhds
    exact ⟨by simpa only [heq] using hs.congr_of_eventuallyEq hev, by rw [heq]; exact hbox₁₂ _ hsub⟩
  · have hd : HasDerivAt (fun s ↦ corridor23Trajectory δ ε μ₂ D y₂ (s - (Real.pi + τ₁₂)))
        (vec2 (D - ε - δ) (-μ₂)) t := by
      simpa only [Function.comp_def, one_smul] using
        (corridor23Trajectory_hasDerivAt δ ε μ₂ D y₂ (t - (Real.pi + τ₁₂))).scomp t
          ((hasDerivAt_id' t).sub_const (Real.pi + τ₁₂))
    exact hd.congr_of_eventuallyEq (hev_23 t ht)

/-- Bidirectional heteroclinic realization at `(μ₂ = 0, μ₃ = √μ₁)` for `0 ≤ μ₁` and
`√μ₁ < δ` (covering both the codimension-3 non-central SNICeroclinic loop at `μ₁ = μ₂ = μ₃ = 0`
and the hyperbolic saddle heteroclinic loop for `0 < μ₁`). All four return maps have fixed points
at the heteroclinic intersections (`√μ₁, 0, 0, 0`), and explicit continuous trajectories `γ₁`
(`q₁ → p₂`) and `γ₂` (`p₂ → q₁`) realize both connecting orbits across all four Poincaré
sections. -/
theorem planarLoopHeteroclinic_of_params
    {μ₁ ρ δ ε lamU lamS D : ℝ}
    (hμ₁ : 0 ≤ μ₁) (hδ : Real.sqrt μ₁ < δ) (hρ : ρ < 0) (hε : 0 < ε) (hU : 0 < lamU)
    (hS : lamS < 0) :
    let q₁ := vec2 (Real.sqrt μ₁) 0; let p₂ := toAmbientU2 D 0
    returnMap1 μ₁ 0 (Real.sqrt μ₁) ρ δ ε lamU lamS (-1) (-1) (Real.sqrt μ₁) = Real.sqrt μ₁ ∧
    returnMap2 μ₁ 0 (Real.sqrt μ₁) ρ δ ε lamU lamS (-1) (-1) 0 = 0 ∧
    returnMap3 μ₁ 0 (Real.sqrt μ₁) ρ δ ε lamU lamS (-1) (-1) 0 = 0 ∧
    returnMap4 μ₁ 0 (Real.sqrt μ₁) ρ δ ε lamU lamS (-1) (-1) 0 = 0 ∧
    (∃ γ₁ : ℝ → E₂, Continuous γ₁ ∧ Tendsto γ₁ atBot (𝓝 q₁) ∧
      (∀ t < 0, HasDerivAt γ₁ (snNormalFormField μ₁ ρ (γ₁ t)) t) ∧ (∀ t ≤ 0, γ₁ t ∈ u1Box δ) ∧
      γ₁ 0 = vec2 δ 0 ∧ γ₁ 0 ∈ sigma2 δ ∧
      (∀ t ∈ Ioo 0 1, HasDerivAt γ₁ (vec2 (D - ε - δ) 0) t) ∧
      γ₁ 1 = toAmbientU2 D (vec2 0 (-ε)) ∧ γ₁ 1 ∈ toAmbientU2 D '' sigma3 ε ∧
      (∀ t ≥ 1, γ₁ t ∈ toAmbientU2 D '' u2Box ε ∧
        ‖γ₁ t - p₂‖ = ε * Real.exp (lamS * (t - 1))) ∧
      (∀ t > 1, HasDerivAt γ₁ (vec2 (lamS * (γ₁ t 0 - D)) (lamU * γ₁ t 1)) t) ∧
      Tendsto γ₁ atTop (𝓝 p₂) ∧
      (fun t : ℝ ↦ ‖γ₁ t - p₂‖ * Real.exp (-lamS * t)) =O[atTop] (1 : ℝ → ℝ)) ∧
    (∃ γ₂ : ℝ → E₂, Continuous γ₂ ∧ Tendsto γ₂ atBot (𝓝 p₂) ∧
      (fun t : ℝ ↦ ‖γ₂ t - p₂‖ * Real.exp (-lamU * t)) =O[atBot] (1 : ℝ → ℝ) ∧
      (∀ t < 0, HasDerivAt γ₂ (vec2 (lamS * (γ₂ t 0 - D)) (lamU * γ₂ t 1)) t) ∧
      (∀ t ≤ 0, γ₂ t ∈ toAmbientU2 D '' u2Box ε) ∧
      γ₂ 0 = toAmbientU2 D (vec2 (-ε) 0) ∧ γ₂ 0 ∈ toAmbientU2 D '' sigma4 ε ∧
      γ₂ Real.pi = vec2 (Real.sqrt μ₁) δ ∧ γ₂ Real.pi ∈ sigma1 δ ∧
      (∀ t ≥ Real.pi, γ₂ t ∈ u1Box δ ∧ ‖γ₂ t - q₁‖ = δ * Real.exp (ρ * (t - Real.pi))) ∧
      (∀ t > Real.pi, HasDerivAt γ₂ (snNormalFormField μ₁ ρ (γ₂ t)) t) ∧
      Tendsto γ₂ atTop (𝓝 q₁) ∧
      (fun t : ℝ ↦ ‖γ₂ t - q₁‖ * Real.exp (-ρ * t)) =O[atTop] (1 : ℝ → ℝ)) := by
  intro q₁ p₂
  have hδ_pos : 0 < δ := (Real.sqrt_nonneg μ₁).trans_lt hδ
  have hr1 : returnMap1 μ₁ 0 (Real.sqrt μ₁) ρ δ ε lamU lamS (-1) (-1) (Real.sqrt μ₁) =
      Real.sqrt μ₁ := by rw [returnMap1_sqrt_at_pos hμ₁, t34_zero hU hS, t41_zero]
  have hr2 : returnMap2 μ₁ 0 (Real.sqrt μ₁) ρ δ ε lamU lamS (-1) (-1) 0 = 0 := by
    rw [returnMap2_def, t23_zero, t34_zero hU hS, t41_zero, t12_pos_at_sqrt hμ₁]
  have hr3 : returnMap3 μ₁ 0 (Real.sqrt μ₁) ρ δ ε lamU lamS (-1) (-1) 0 = 0 := by
    rw [returnMap3_zero hU hS, t12_pos_at_sqrt hμ₁, t23_zero]
  have hr4 : returnMap4 μ₁ 0 (Real.sqrt μ₁) ρ δ ε lamU lamS (-1) (-1) 0 = 0 := by
    rw [returnMap4_def, t41_zero, t12_pos_at_sqrt hμ₁, t23_zero, t34_zero hU hS]
  obtain ⟨γ₁b, hγ₁b_cont, hγ₁b_ode, hγ₁b_box, hγ₁b_0, hγ₁b_bot⟩ :=
    sn_unstable_backward_orbit (ρ := ρ) hμ₁ hδ
  obtain ⟨hγ₁f_cont, hγ₁f_ode, hγ₁f_box, hγ₁f_tend, hγ₁f_O⟩ :=
    ambient_saddle_stable_orbit (D := D) (lamU := lamU) (T₀ := 1) hε hS
  let γ₁m := corridor23Trajectory δ ε 0 D 0
  let γ₁f : ℝ → E₂ := fun t ↦ toAmbientU2 D (vec2 0 (-ε * Real.exp (lamS * (t - 1))))
  let γ₁ : ℝ → E₂ := fun t ↦ if t ≤ 0 then γ₁b t else if t ≤ 1 then γ₁m t else γ₁f t
  obtain ⟨hγ₁_cont, h₁_le, h₁_ge, hev₁_neg, hev₁_pos⟩ := ite3_spec (γ := γ₁) rfl zero_le_one
    hγ₁b_cont (continuous_corridor23Trajectory δ ε 0 D 0).continuousOn hγ₁f_cont
    (by dsimp only [γ₁m]; rw [hγ₁b_0, corridor23Trajectory_zero])
    (by dsimp only [γ₁m, γ₁f]; rw [corridor23Trajectory_one, t23_zero]; simp)
  have hev₁_01 : ∀ t₀ ∈ Ioo 0 1, γ₁ =ᶠ[𝓝 t₀] γ₁m := fun t₀ ht₀ ↦
    Filter.eventually_of_mem (Ioo_mem_nhds ht₀.1 ht₀.2) fun t ht ↦ by
      have ht' := mem_Ioo.mp ht; dsimp only [γ₁]; split_ifs <;> first | rfl | linarith
  have hγ₁_0 : γ₁ 0 = vec2 δ 0 := by rw [h₁_le 0 le_rfl, hγ₁b_0]
  have hγ₁_1 : γ₁ 1 = toAmbientU2 D (vec2 0 (-ε)) := by rw [h₁_ge 1 le_rfl]; simp [γ₁f]
  obtain ⟨hγ₂b_cont, hγ₂b_ode, hγ₂b_box, hγ₂b_0, hγ₂b_s4, hγ₂b_bot, hγ₂b_O⟩ :=
    ambient_saddle_unstable_orbit (D := D) (lamS := lamS) hε hU
  obtain ⟨hγ₂f_cont, hγ₂f_ode, hγ₂f_box, hγ₂f_tend, hγ₂f_O⟩ :=
    sn_stable_forward_orbit (T₀ := Real.pi) hμ₁ hδ hρ
  let γ₂b : ℝ → E₂ := fun t ↦ toAmbientU2 D (vec2 (-ε * Real.exp (lamU * t)) 0)
  let γ₂m := corridor41Trajectory δ ε (Real.sqrt μ₁) D 0
  let γ₂f : ℝ → E₂ := fun t ↦ vec2 (Real.sqrt μ₁) (δ * Real.exp (ρ * (t - Real.pi)))
  let γ₂ : ℝ → E₂ := fun t ↦ if t ≤ 0 then γ₂b t else if t ≤ Real.pi then γ₂m t else γ₂f t
  obtain ⟨hγ₂_cont, h₂_le, h₂_ge, hev₂_neg, hev₂_pos⟩ := ite3_spec (γ := γ₂) rfl Real.pi_pos.le
    hγ₂b_cont (continuous_corridor41Trajectory δ ε (Real.sqrt μ₁) D 0).continuousOn hγ₂f_cont
    (by dsimp only [γ₂m]; rw [show γ₂b 0 = toAmbientU2 D (vec2 (-ε) 0) from hγ₂b_0,
          corridor41Trajectory_zero])
    (by dsimp only [γ₂m, γ₂f]; rw [corridor41Trajectory_pi, t41_zero]; simp)
  have hγ₂_0 : γ₂ 0 = toAmbientU2 D (vec2 (-ε) 0) := by rw [h₂_le 0 le_rfl]; exact hγ₂b_0
  have hγ₂_pi : γ₂ Real.pi = vec2 (Real.sqrt μ₁) δ := by rw [h₂_ge Real.pi le_rfl]; simp [γ₂f]
  refine ⟨hr1, hr2, hr3, hr4,
    ⟨γ₁, hγ₁_cont, hγ₁b_bot.congr' (eventually_atBot.mpr ⟨0, fun t ht ↦ (h₁_le t ht).symm⟩),
      fun t ht ↦ by
        have hev := hev₁_neg t ht
        simpa only [← hev.eq_of_nhds] using (hγ₁b_ode t ht).congr_of_eventuallyEq hev,
      fun t ht ↦ h₁_le t ht ▸ hγ₁b_box t ht, hγ₁_0,
      by rw [hγ₁_0, mem_sigma2_iff]; exact ⟨by simpa using hδ_pos, rfl⟩,
      fun t ht ↦ by
        simpa using (corridor23Trajectory_hasDerivAt δ ε 0 D 0 t).congr_of_eventuallyEq
          (hev₁_01 t ht),
      hγ₁_1, by rw [hγ₁_1]; exact mem_image_of_mem _ (by simp [mem_sigma3_iff, hε]),
      fun t ht ↦ h₁_ge t ht ▸ hγ₁f_box t ht,
      fun t ht ↦ by
        have hev := hev₁_pos t ht; dsimp only [γ₁f] at hev
        simpa only [← hev.eq_of_nhds] using (hγ₁f_ode t).congr_of_eventuallyEq hev,
      hγ₁f_tend.congr' (eventually_atTop.mpr ⟨2, fun t ht ↦
        (hev₁_pos t (by linarith)).eq_of_nhds.symm⟩),
      hγ₁f_O.congr' (eventually_atTop.mpr ⟨1, fun t ht ↦ by dsimp only; rw [h₁_ge t ht]⟩)
        EventuallyEq.rfl⟩,
    ⟨γ₂, hγ₂_cont, hγ₂b_bot.congr' (eventually_atBot.mpr ⟨0, fun t ht ↦ (h₂_le t ht).symm⟩),
      hγ₂b_O.congr' (eventually_atBot.mpr ⟨0, fun t ht ↦ by dsimp only; rw [h₂_le t ht]⟩)
        EventuallyEq.rfl,
      fun t ht ↦ by
        have hev := hev₂_neg t ht; dsimp only [γ₂b] at hev
        simpa only [← hev.eq_of_nhds] using (hγ₂b_ode t).congr_of_eventuallyEq hev,
      fun t ht ↦ h₂_le t ht ▸ hγ₂b_box t ht, hγ₂_0,
      by rw [hγ₂_0]; simpa only [hγ₂b_0] using hγ₂b_s4,
      hγ₂_pi, by rw [hγ₂_pi, mem_sigma1_iff]; exact
        ⟨by simpa [abs_of_nonneg (Real.sqrt_nonneg μ₁)] using hδ, rfl⟩,
      fun t ht ↦ h₂_ge t ht ▸ hγ₂f_box t ht,
      fun t ht ↦ by
        have hev := hev₂_pos t ht; dsimp only [γ₂f] at hev
        simpa only [← hev.eq_of_nhds] using (hγ₂f_ode t).congr_of_eventuallyEq hev,
      hγ₂f_tend.congr' (eventually_atTop.mpr ⟨Real.pi + 1, fun t ht ↦
        (hev₂_pos t (by linarith)).eq_of_nhds.symm⟩),
      hγ₂f_O.congr' (eventually_atTop.mpr ⟨Real.pi, fun t ht ↦ by dsimp only; rw [h₂_ge t ht]⟩)
        EventuallyEq.rfl⟩⟩

end PlanarLoopRealization

end Papers.arxiv_2412_12298
