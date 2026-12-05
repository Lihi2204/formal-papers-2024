module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Stańczy, Dorota Bors, "Dynamical
   system describing cloud of particles in relativistic and non-relativistic framework",
   arXiv:2412.20791 (v1), https://arxiv.org/abs/2412.20791. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Basic
public import Papers.arxiv_2412_20791.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Positivity, Nullcline Geometry, and Upper Bound for Heteroclinic Cloud Trajectories

First-quadrant positivity, asymptotic unstable slope, nullcline parameterizations, roof trapping,
and Lyapunov coordinate bounds for heteroclinic trajectories of `cloudField a b`.

## Main declarations

* `Papers.arxiv_2412_20791.heteroclinic_pos`,
  `Papers.arxiv_2412_20791.tendsto_heteroclinic_slope_atBot`: positivity and slope `a(0) + 1`.
* `Papers.arxiv_2412_20791.slope_le_on_unstable_tangent`,
  `Papers.arxiv_2412_20791.diagonal_field_nonneg`,
  `Papers.arxiv_2412_20791.existsUnique_nullcline_curve`,
  `Papers.arxiv_2412_20791.existsUnique_extended_nullcline_curve`: geometric and nullcline API.
* `Papers.arxiv_2412_20791.roofSet`, `Papers.arxiv_2412_20791.mem_roof_of_local_forward`,
  `Papers.arxiv_2412_20791.mem_roof_of_tendsto_atBot_Iic`,
  `Papers.arxiv_2412_20791.heteroclinic_mem_roof`,
  `Papers.arxiv_2412_20791.heteroclinic_lyapunovPotential_le`,
  `Papers.arxiv_2412_20791.heteroclinic_x_le_upperBound`: roof invariance and `x(t) ≤ H⁻¹(E)`.

## Source correspondence

* `pde04-arxiv.tex` (`arXiv:2412.20791v1`), Section 7 (lines
  130--165, 241--247) and Section 8 (lines 252--256).

## Formalization Notes

* Section 7 (lines 137, 147) uses `(a(0) + 1) x b(x) ≥ a(x) - a(0)` on `[0, w]` along
  `y = (a(0) + 1) x`, and `y' ≥ 0` on `0 ≤ y = x ≤ z` (line 148). Remark 2 (line 246) orders the
  antitone nullcline target interval `[w, x₀]` with `0 < w ≤ z ≤ x₀`. See
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2412_20791

open Filter Set Topology

/-! ## 1. Positivity and Asymptotic Slope of Heteroclinic Trajectories -/

private lemma hasDerivWithinAt_cloud_fst {a b : ℝ → ℝ} {γ : ℝ → ℝ × ℝ} {s : Set ℝ} {t : ℝ}
    (h : HasDerivWithinAt γ (cloudField a b (γ t)) s t) :
    HasDerivWithinAt (fun u ↦ (γ u).1) ((γ t).2 - (γ t).1) s t := by
  simpa only [ContinuousLinearMap.coe_fst', Function.comp_def, cloudField_fst] using
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t h

private lemma hasDerivWithinAt_cloud_snd {a b : ℝ → ℝ} {γ : ℝ → ℝ × ℝ} {s : Set ℝ} {t : ℝ}
    (h : HasDerivWithinAt γ (cloudField a b (γ t)) s t) :
    HasDerivWithinAt (fun u ↦ (γ u).2) (a (γ t).1 * (γ t).2 - b (γ t).1 * (γ t).2 ^ 2) s t := by
  simpa only [ContinuousLinearMap.coe_snd', Function.comp_def, cloudField_snd] using
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t h

private lemma hasDerivAt_cloud_fst {a b : ℝ → ℝ} {γ : ℝ → ℝ × ℝ} {t : ℝ}
    (h : HasDerivAt γ (cloudField a b (γ t)) t) :
    HasDerivAt (fun s ↦ (γ s).1) ((γ t).2 - (γ t).1) t :=
  hasDerivWithinAt_univ.mp (hasDerivWithinAt_cloud_fst h.hasDerivWithinAt)

private lemma hasDerivAt_cloud_snd {a b : ℝ → ℝ} {γ : ℝ → ℝ × ℝ} {t : ℝ}
    (h : HasDerivAt γ (cloudField a b (γ t)) t) :
    HasDerivAt (fun s ↦ (γ s).2) (a (γ t).1 * (γ t).2 - b (γ t).1 * (γ t).2 ^ 2) t :=
  hasDerivWithinAt_univ.mp (hasDerivWithinAt_cloud_snd h.hasDerivWithinAt)

private lemma eq_zero_of_linear_ode_zero_right {g y : ℝ → ℝ} (hg : Continuous g)
    (hy : ∀ t : ℝ, HasDerivAt y (g t * y t) t) {s₀ t : ℝ} (hst : s₀ ≤ t) (hy0 : y s₀ = 0) :
    y t = 0 := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc s₀ t) hg.continuousOn
  set K : ℝ := max C 0
  let φ : ℝ → ℝ := fun u ↦ (y u) ^ 2 * Real.exp (-2 * K * u)
  have hφ_d : ∀ u, HasDerivAt φ (2 * (g u - K) * (y u) ^ 2 * Real.exp (-2 * K * u)) u := fun u ↦
    ((((hy u).fun_pow 2).congr_deriv
      (by ring : (2 : ℕ) * y u ^ (2 - 1) * (g u * y u) = 2 * g u * (y u) ^ 2)).mul
      ((((hasDerivAt_id' u).const_mul (-2 * K)).exp).congr_deriv
        (by ring : Real.exp (-2 * K * u) * (-2 * K * 1) = -2 * K * Real.exp (-2 * K * u))))
      |>.congr_deriv (by ring)
  have hanti : AntitoneOn φ (Icc s₀ t) := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc s₀ t)
    (fun u _ ↦ (hφ_d u).continuousAt.continuousWithinAt) (fun u _ ↦ (hφ_d u).hasDerivWithinAt)
    fun u hu ↦ by
      have hgu : g u ≤ K := (le_abs_self (g u)).trans
        ((Real.norm_eq_abs (g u) ▸ hC u (interior_subset hu)).trans (le_max_left C 0))
      nlinarith [mul_nonneg (sq_nonneg (y u)) (Real.exp_pos (-2 * K * u)).le]
  have hφt : (y t) ^ 2 * Real.exp (-2 * K * t) = 0 := le_antisymm
    ((by simp [φ, hy0] : φ s₀ = 0) ▸ hanti (left_mem_Icc.mpr hst) (right_mem_Icc.mpr hst) hst)
    (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hφt).resolve_right (Real.exp_pos _).ne')

private lemma eq_zero_of_linear_ode_zero {g y : ℝ → ℝ} (hg : Continuous g)
    (hy : ∀ t : ℝ, HasDerivAt y (g t * y t) t) {s₀ : ℝ} (hy0 : y s₀ = 0) (t : ℝ) :
    y t = 0 := by
  rcases le_total s₀ t with hst | hts
  · exact eq_zero_of_linear_ode_zero_right hg hy hst hy0
  · simpa using eq_zero_of_linear_ode_zero_right (hg.comp continuous_neg).neg
      (fun u ↦ ((hy (-u)).comp u (hasDerivAt_id' u).neg).congr_deriv (by dsimp; ring))
      (neg_le_neg hts) (by simpa using hy0)

/-- Every heteroclinic trajectory `γ` of `cloudField a b` in `I` with continuous coefficients
`a, b` on `I` and `z > 0` lies strictly in `(0, ∞) × (0, ∞)` for all `t ∈ ℝ`. -/
theorem heteroclinic_pos {a b : ℝ → ℝ} {I : Set ℝ} {z : ℝ} {γ : ℝ → ℝ × ℝ}
    (ha : ContinuousOn a I) (hb : ContinuousOn b I) (hz : 0 < z)
    (hγ : IsHeteroclinicTrajectory a b I z γ) :
    ∀ t : ℝ, 0 < (γ t).1 ∧ 0 < (γ t).2 := by
  obtain ⟨hode, hmem, hbot, htop⟩ := isHeteroclinicTrajectory_iff.mp hγ
  have hx_cont : Continuous (fun t ↦ (γ t).1) := continuous_fst.comp hode.continuous
  have hy_cont : Continuous (fun t ↦ (γ t).2) := continuous_snd.comp hode.continuous
  let g : ℝ → ℝ := fun t ↦ a (γ t).1 - b (γ t).1 * (γ t).2
  have hg_cont : Continuous g :=
    (ha.comp_continuous hx_cont hmem).sub ((hb.comp_continuous hx_cont hmem).mul hy_cont)
  have hy_ode : ∀ t : ℝ, HasDerivAt (fun s ↦ (γ s).2) (g t * (γ t).2) t := fun t ↦
    (hasDerivAt_cloud_snd (hode t)).congr_deriv (by dsimp [g]; ring)
  obtain ⟨t₁, ht₁⟩ := (((continuous_snd.tendsto (z, z)).comp htop).eventually
    (Ioi_mem_nhds hz)).exists
  have hy_pos : ∀ t : ℝ, 0 < (γ t).2 := fun t ↦ by
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · linarith [eq_zero_of_linear_ode_zero hg_cont hy_ode heq t₁, show (0 : ℝ) < (γ t₁).2 from ht₁]
    · have hivt : Icc ((γ t).2) ((γ t₁).2) ⊆ (fun s ↦ (γ s).2) '' uIcc t t₁ := by
        rcases le_total t t₁ with htt₁ | ht₁t
        · exact uIcc_of_le htt₁ ▸ intermediate_value_Icc htt₁ hy_cont.continuousOn
        · exact uIcc_of_ge ht₁t ▸ intermediate_value_Icc' ht₁t hy_cont.continuousOn
      obtain ⟨s₀, _, hs₀⟩ := hivt ⟨hlt.le, le_of_lt ht₁⟩
      linarith [eq_zero_of_linear_ode_zero hg_cont hy_ode hs₀ t₁, show (0 : ℝ) < (γ t₁).2 from ht₁]
  let F : ℝ → ℝ := fun s ↦ Real.exp s * (γ s).1
  have hF_strict : StrictMono F := strictMono_of_hasDerivAt_pos
    (fun s ↦ ((Real.hasDerivAt_exp s).mul (hasDerivAt_cloud_fst (hode s))).congr_deriv (by ring))
    fun s ↦ mul_pos (Real.exp_pos s) (hy_pos s)
  have hF_bot : Tendsto F atBot (𝓝 0) := by
    simpa using Real.tendsto_exp_atBot.mul ((continuous_fst.tendsto (0, 0)).comp hbot)
  intro t
  have hnonneg_F : 0 ≤ F (t - 1) := le_of_tendsto hF_bot
    (by filter_upwards [Iic_mem_atBot (t - 1)] with u hu using hF_strict.monotone hu)
  exact ⟨(mul_pos_iff_of_pos_left (Real.exp_pos t)).mp
    (lt_of_le_of_lt hnonneg_F (hF_strict (by linarith))), hy_pos t⟩

/-- Along any heteroclinic trajectory `γ` of `cloudField a b` in `I` with `0 ∈ I`, continuous
coefficients `a, b` on `I`, and `z > 0`, `(γ t).2 / (γ t).1 → a 0 + 1` as `t → -∞`. -/
theorem tendsto_heteroclinic_slope_atBot {a b : ℝ → ℝ} {I : Set ℝ} {z : ℝ} {γ : ℝ → ℝ × ℝ}
    (h0 : 0 ∈ I) (ha : ContinuousOn a I) (hb : ContinuousOn b I) (hz : 0 < z)
    (hγ : IsHeteroclinicTrajectory a b I z γ) :
    Tendsto (fun t ↦ (γ t).2 / (γ t).1) atBot (𝓝 (a 0 + 1)) := by
  have hpos := heteroclinic_pos ha hb hz hγ
  obtain ⟨hode, hmem, hbot, _⟩ := isHeteroclinicTrajectory_iff.mp hγ
  have hx_bot : Tendsto (fun t ↦ (γ t).1) atBot (𝓝 0) := (continuous_fst.tendsto (0, 0)).comp hbot
  have hy_bot : Tendsto (fun t ↦ (γ t).2) atBot (𝓝 0) := (continuous_snd.tendsto (0, 0)).comp hbot
  have hx_in := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hx_bot
    (Eventually.of_forall hmem)
  let g : ℝ → ℝ := fun t ↦ a (γ t).1 - b (γ t).1 * (γ t).2
  have hg_bot : Tendsto g atBot (𝓝 (a 0)) := by
    simpa using ((ha 0 h0).tendsto.comp hx_in).sub (((hb 0 h0).tendsto.comp hx_in).mul hy_bot)
  let H : ℝ → ℝ → ℝ := fun c u ↦ Real.exp u * ((γ u).2 - c * (γ u).1)
  have hH_d : ∀ c s : ℝ, HasDerivAt (H c) (Real.exp s * (γ s).2 * (1 + g s - c)) s := fun c s ↦
    ((Real.hasDerivAt_exp s).mul ((hasDerivAt_cloud_snd (hode s)).sub
      ((hasDerivAt_cloud_fst (hode s)).const_mul c))).congr_deriv (by dsimp [g]; ring)
  have hH_bot : ∀ c : ℝ, Tendsto (H c) atBot (𝓝 0) := fun c ↦ by
    simpa [H] using Real.tendsto_exp_atBot.mul (hy_bot.sub (hx_bot.const_mul c))
  rw [Metric.tendsto_nhds]
  intro ε hε
  set δ : ℝ := ε / 2
  have hδ : 0 < δ := half_pos hε
  obtain ⟨T, hT⟩ := eventually_atBot.mp (hg_bot.eventually
    (Ioo_mem_nhds (by linarith : a 0 - δ < a 0) (by linarith : a 0 < a 0 + δ)))
  rw [eventually_atBot]
  refine ⟨T, fun t ht ↦ ?_⟩
  set c₁ : ℝ := a 0 + 1 - δ; set c₂ : ℝ := a 0 + 1 + δ
  have hlo_mono : MonotoneOn (H c₁) (Iic T) := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Iic T)
    (fun u _ ↦ (hH_d c₁ u).continuousAt.continuousWithinAt)
    (fun u _ ↦ (hH_d c₁ u).hasDerivWithinAt) fun u hu ↦
      mul_nonneg (mul_pos (Real.exp_pos u) (hpos u).2).le
        (by linarith [(hT u (interior_subset hu)).1])
  have hhi_anti : AntitoneOn (H c₂) (Iic T) := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Iic T)
    (fun u _ ↦ (hH_d c₂ u).continuousAt.continuousWithinAt)
    (fun u _ ↦ (hH_d c₂ u).hasDerivWithinAt) fun u hu ↦
      mul_nonpos_of_nonneg_of_nonpos (mul_pos (Real.exp_pos u) (hpos u).2).le
        (by linarith [(hT u (interior_subset hu)).2])
  have hlo : 0 ≤ H c₁ t := le_of_tendsto (hH_bot c₁)
    (by filter_upwards [Iic_mem_atBot t] with u hu using hlo_mono (hu.trans ht) ht hu)
  have hhi : H c₂ t ≤ 0 := ge_of_tendsto (hH_bot c₂)
    (by filter_upwards [Iic_mem_atBot t] with u hu using hhi_anti (hu.trans ht) ht hu)
  have hx_pos : 0 < (γ t).1 := (hpos t).1
  have hexp_pos : 0 < Real.exp t := Real.exp_pos t
  have hsub_lo : 0 ≤ (γ t).2 - c₁ * (γ t).1 := nonneg_of_mul_nonneg_right hlo hexp_pos
  have hsub_hi : (γ t).2 - c₂ * (γ t).1 ≤ 0 := by
    by_contra hgt; push Not at hgt; linarith [mul_pos hexp_pos hgt]
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [(le_div_iff₀ hx_pos).mpr (by linarith : c₁ * (γ t).1 ≤ (γ t).2),
    show c₁ = a 0 + 1 - ε / 2 from rfl],
    by linarith [(div_le_iff₀ hx_pos).mpr (by linarith : (γ t).2 ≤ c₂ * (γ t).1),
    show c₂ = a 0 + 1 + ε / 2 from rfl]⟩

/-! ## 2. Geometric Isocline and Nullcline Lemmas -/

/-- Along `y = (a 0 + 1) * x` with `0 < x ≤ w` and `0 < a 0`, if `a u - a 0 ≤ (a 0 + 1) * u * b u`
on `[0, w]`, then `x' > 0` and `y' / x' ≤ a 0 + 1`. -/
theorem slope_le_on_unstable_tangent {a b : ℝ → ℝ} {w x y : ℝ}
    (ha0 : 0 < a 0) (hx0 : 0 < x) (hxw : x ≤ w) (hy : y = (a 0 + 1) * x)
    (hbx : ∀ u ∈ Icc 0 w, a u - a 0 ≤ (a 0 + 1) * u * b u) :
    0 < (cloudField a b (x, y)).1 ∧
      (cloudField a b (x, y)).2 / (cloudField a b (x, y)).1 =
        (a x - (a 0 + 1) * x * b x) * (a 0 + 1) / a 0 ∧
      (cloudField a b (x, y)).2 / (cloudField a b (x, y)).1 ≤ a 0 + 1 ∧
      (cloudField a b (x, y)).2 - (a 0 + 1) * (cloudField a b (x, y)).1 ≤ 0 := by
  have hbx_at : a x - (a 0 + 1) * x * b x ≤ a 0 := by linarith [hbx x ⟨hx0.le, hxw⟩]
  have hfst : (cloudField a b (x, y)).1 = a 0 * x := by rw [cloudField_fst, hy]; ring
  have hsnd : (cloudField a b (x, y)).2 = (a 0 + 1) * x * (a x - (a 0 + 1) * x * b x) := by
    rw [cloudField_snd, hy]; ring
  have hquot : (cloudField a b (x, y)).2 / (cloudField a b (x, y)).1 =
      (a x - (a 0 + 1) * x * b x) * (a 0 + 1) / a 0 := by
    rw [hfst, hsnd]; field_simp [ha0.ne', hx0.ne']
  refine ⟨hfst ▸ mul_pos ha0 hx0, hquot, by rw [hquot, div_le_iff₀ ha0]; nlinarith, ?_⟩
  rw [hfst, hsnd]
  linarith [mul_le_mul_of_nonneg_left hbx_at (mul_pos (by linarith : 0 < a 0 + 1) hx0).le]

/-- On `0 ≤ y = x ≤ z`, under `0 ≤ b x`, `0 ≤ r x`, and `z * b x - a x = -r x * (z - x)`,
`(cloudField a b (x, x)).1 = 0` and `(cloudField a b (x, x)).2 ≥ 0`. -/
theorem diagonal_field_nonneg {a b r : ℝ → ℝ} {z x : ℝ}
    (hx0 : 0 ≤ x) (hxz : x ≤ z) (hbx : 0 ≤ b x) (hrx : 0 ≤ r x)
    (hrel : z * b x - a x = -r x * (z - x)) :
    (cloudField a b (x, x)).1 = 0 ∧
      (cloudField a b (x, x)).2 = x * (r x * (z - x) + b x * (z - x)) ∧
      0 ≤ (cloudField a b (x, x)).2 := by
  have hsnd : (cloudField a b (x, x)).2 = x * (r x * (z - x) + b x * (z - x)) := by
    rw [cloudField_snd, show a x = z * b x + r x * (z - x) by linarith]; ring
  have hzx : 0 ≤ z - x := sub_nonneg.mpr hxz
  exact ⟨by rw [cloudField_fst, sub_self], hsnd,
    hsnd ▸ mul_nonneg hx0 (add_nonneg (mul_nonneg hrx hzx) (mul_nonneg hbx hzx))⟩

private lemma strictAntiOn_nullcline_slice {a b : ℝ → ℝ} {I : Set ℝ} {x₁ x₂ y₁ y₂ y : ℝ}
    (hI : IsOpen I) (hsub : Icc x₁ x₂ ⊆ I) (ha : ContDiffOn ℝ 1 a I) (hb : ContDiffOn ℝ 1 b I)
    (hderiv : ∀ x ∈ Icc x₁ x₂, ∀ v ∈ Icc y₁ y₂, deriv a x - deriv b x * v < 0)
    (hy : y ∈ Icc y₁ y₂) :
    StrictAntiOn (fun x ↦ a x - b x * y) (Icc x₁ x₂) := by
  have hhas : ∀ x ∈ Icc x₁ x₂,
      HasDerivAt (fun u ↦ a u - b u * y) (deriv a x - deriv b x * y) x := fun x hx ↦
    (((ha.contDiffAt (hI.mem_nhds (hsub hx))).differentiableAt one_ne_zero).hasDerivAt).sub
      ((((hb.contDiffAt (hI.mem_nhds (hsub hx))).differentiableAt one_ne_zero).hasDerivAt).mul_const
        y)
  exact strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc x₁ x₂)
    (fun x hx ↦ (hhas x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hhas x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx ↦ hderiv x (interior_subset hx) y hy)

private lemma existsUnique_nullcline_on_Icc {n : WithTop ℕ∞} (hn : 1 ≤ n)
    {a b : ℝ → ℝ} {I : Set ℝ} {x₁ x₂ y₁ y₂ : ℝ}
    (hx : x₁ ≤ x₂) (hy : y₁ < y₂) (hI : IsOpen I) (hsub : Icc x₁ x₂ ⊆ I)
    (ha : ContDiffOn ℝ n a I) (hb : ContDiffOn ℝ n b I) (hb_nonneg : ∀ x ∈ Icc x₁ x₂, 0 ≤ b x)
    (hright : a x₂ = y₁ * b x₂) (hleft : a x₁ = y₂ * b x₁)
    (hderiv : ∀ x ∈ Icc x₁ x₂, ∀ y ∈ Icc y₁ y₂, deriv a x - deriv b x * y < 0) :
    (∀ y ∈ Icc y₁ y₂, ∃! x, x ∈ Icc x₁ x₂ ∧ a x - b x * y = 0) ∧
      ∃ x_curve : ℝ → ℝ,
        (∀ y ∈ Icc y₁ y₂, x_curve y ∈ Icc x₁ x₂ ∧ a (x_curve y) - b (x_curve y) * y = 0) ∧
        x_curve y₁ = x₂ ∧ x_curve y₂ = x₁ ∧
        AntitoneOn x_curve (Icc y₁ y₂) ∧ ContinuousOn x_curve (Icc y₁ y₂) ∧
        ContDiffOn ℝ n x_curve (Icc y₁ y₂) ∧ x_curve '' Icc y₁ y₂ = Icc x₁ x₂ := by
  rcases eq_or_lt_of_le hx with rfl | hlt
  · have hb0 : b x₁ = 0 := (mul_eq_zero.mp
      (by linarith [hright.symm.trans hleft] : (y₂ - y₁) * b x₁ = 0)).resolve_left
      (sub_ne_zero.mpr hy.ne')
    have ha0 : a x₁ = 0 := by rw [hright, hb0, mul_zero]
    exact ⟨fun y _ ↦ ⟨x₁, ⟨⟨le_rfl, le_rfl⟩, by simp [ha0, hb0]⟩,
      fun x ⟨hm, _⟩ ↦ le_antisymm hm.2 hm.1⟩, fun _ ↦ x₁,
      fun y _ ↦ ⟨⟨le_rfl, le_rfl⟩, by simp [ha0, hb0]⟩, rfl, rfl,
      antitoneOn_const, continuousOn_const, contDiffOn_const,
      Icc_self x₁ ▸ (nonempty_Icc.mpr hy.le).image_const x₁⟩
  · have ha1 : ContDiffOn ℝ 1 a I := ha.of_le hn
    have hb1 : ContDiffOn ℝ 1 b I := hb.of_le hn
    have hn_ne : n ≠ 0 := (zero_lt_one.trans_le hn).ne'
    have hanti₁ := strictAntiOn_nullcline_slice hI hsub ha1 hb1 hderiv (left_mem_Icc.mpr hy.le)
    have hanti₂ := strictAntiOn_nullcline_slice hI hsub ha1 hb1 hderiv (right_mem_Icc.mpr hy.le)
    have hx₁_mem : x₁ ∈ Icc x₁ x₂ := left_mem_Icc.mpr hlt.le
    have hx₂_mem : x₂ ∈ Icc x₁ x₂ := right_mem_Icc.mpr hlt.le
    have hb_pos : ∀ x ∈ Icc x₁ x₂, 0 < b x := fun x hx_mem ↦ by
      rcases eq_or_lt_of_le (hb_nonneg x hx_mem) with hb_zero | hb_gt
      · exfalso; have hzero : b x = 0 := hb_zero.symm
        rcases eq_or_lt_of_le hx_mem.2 with rfl | hxx₂
        · linarith [hanti₂ hx₁_mem hx₂_mem hlt, show a x - b x * y₂ = 0 by simp [hzero, hright]]
        · have hlt₁ := hanti₁ hx_mem hx₂_mem hxx₂
          have hle₂ := hanti₂.antitoneOn hx₁_mem hx_mem hx_mem.1
          simp only [hzero, zero_mul, sub_zero] at hlt₁ hle₂; linarith
      · exact hb_gt
    let q : ℝ → ℝ := fun x ↦ a x / b x
    have hq_cont : ContinuousOn q (Icc x₁ x₂) :=
      (ha1.continuousOn.mono hsub).div (hb1.continuousOn.mono hsub) fun x hm ↦ (hb_pos x hm).ne'
    have hq_x₁ : q x₁ = y₂ := by
      dsimp [q]; rw [hleft, mul_div_cancel_right₀ y₂ (hb_pos x₁ hx₁_mem).ne']
    have hq_x₂ : q x₂ = y₁ := by
      dsimp [q]; rw [hright, mul_div_cancel_right₀ y₁ (hb_pos x₂ hx₂_mem).ne']
    have hq_maps : MapsTo q (Icc x₁ x₂) (Icc y₁ y₂) := fun x hm ↦
      ⟨(le_div_iff₀ (hb_pos x hm)).mpr (by linarith [hanti₁.antitoneOn hm hx₂_mem hm.2]),
       (div_le_iff₀ (hb_pos x hm)).mpr (by linarith [hanti₂.antitoneOn hx₁_mem hm hm.1])⟩
    have hq_anti : StrictAntiOn q (Icc x₁ x₂) := fun u hu v hv huv ↦ by
      have hv_eq : a v - b v * q v = 0 := by
        dsimp [q]; rw [mul_div_cancel₀ _ (hb_pos v hv).ne', sub_self]
      exact (lt_div_iff₀ (hb_pos u hu)).mpr
        (by linarith [strictAntiOn_nullcline_slice hI hsub ha1 hb1 hderiv (hq_maps hv) hu hv huv])
    have hq_surj : SurjOn q (Icc x₁ x₂) (Icc y₁ y₂) :=
      hq_x₂ ▸ hq_x₁ ▸ intermediate_value_Icc' hlt.le hq_cont
    let x_curve : ℝ → ℝ := Function.invFunOn q (Icc x₁ x₂)
    have hx_spec : ∀ y ∈ Icc y₁ y₂, x_curve y ∈ Icc x₁ x₂ ∧ q (x_curve y) = y := fun y hm ↦
      ⟨Function.invFunOn_mem (hq_surj hm), Function.invFunOn_eq (hq_surj hm)⟩
    have hx_left_inv : ∀ x ∈ Icc x₁ x₂, x_curve (q x) = x := fun x hm ↦
      hq_anti.injOn (hx_spec (q x) (hq_maps hm)).1 hm (hx_spec (q x) (hq_maps hm)).2
    have hx_null : ∀ y ∈ Icc y₁ y₂,
        x_curve y ∈ Icc x₁ x₂ ∧ a (x_curve y) - b (x_curve y) * y = 0 := fun y hm ↦
      ⟨(hx_spec y hm).1,
        by linarith [(div_eq_iff (hb_pos _ (hx_spec y hm).1).ne').mp (hx_spec y hm).2]⟩
    have hexists : ∀ y ∈ Icc y₁ y₂, ∃! x, x ∈ Icc x₁ x₂ ∧ a x - b x * y = 0 := fun y hm ↦
      ⟨x_curve y, hx_null y hm, fun x' ⟨hm', heq'⟩ ↦ hq_anti.injOn hm' (hx_spec y hm).1
        (((div_eq_iff (hb_pos x' hm').ne').mpr (by linarith)).trans (hx_spec y hm).2.symm)⟩
    have hx_anti : AntitoneOn x_curve (Icc y₁ y₂) := fun u hu v hv huv ↦ by
      by_contra hgt; push Not at hgt
      linarith [hq_anti (hx_spec u hu).1 (hx_spec v hv).1 hgt, (hx_spec u hu).2, (hx_spec v hv).2]
    have hx_cont : ContinuousOn x_curve (Icc y₁ y₂) := by
      rw [continuousOn_iff_isClosed]; intro F hF
      refine ⟨q '' (Icc x₁ x₂ ∩ F), ((isCompact_Icc.inter_right hF).image_of_continuousOn
        (hq_cont.mono inter_subset_left)).isClosed, Set.ext fun y ↦ ?_⟩
      simp only [mem_inter_iff, mem_preimage, mem_image]
      exact ⟨fun ⟨hyF, hm⟩ ↦ ⟨⟨x_curve y, ⟨(hx_spec y hm).1, hyF⟩, (hx_spec y hm).2⟩, hm⟩,
        fun ⟨⟨x, ⟨hm, hxF⟩, hqx⟩, _⟩ ↦ by rw [← hqx, hx_left_inv x hm]; exact ⟨hxF, hq_maps hm⟩⟩
    have hx_cd : ContDiffOn ℝ n x_curve (Icc y₁ y₂) := fun y hy ↦ by
      set x : ℝ := x_curve y
      have hx_mem : x ∈ Icc x₁ x₂ := (hx_spec y hy).1
      have hqx : q x = y := (hx_spec y hy).2
      have hb_x : 0 < b x := hb_pos x hx_mem
      have ha_at : ContDiffAt ℝ n a x := ha.contDiffAt (hI.mem_nhds (hsub hx_mem))
      have hb_at : ContDiffAt ℝ n b x := hb.contDiffAt (hI.mem_nhds (hsub hx_mem))
      have hq_at : ContDiffAt ℝ n q x := ha_at.div hb_at hb_x.ne'
      have hda : HasDerivAt a (deriv a x) x :=
        ((ha1.contDiffAt (hI.mem_nhds (hsub hx_mem))).differentiableAt one_ne_zero).hasDerivAt
      have hdb : HasDerivAt b (deriv b x) x :=
        ((hb1.contDiffAt (hI.mem_nhds (hsub hx_mem))).differentiableAt one_ne_zero).hasDerivAt
      have hqd : HasDerivAt q ((deriv a x - deriv b x * y) / b x) x := by
        have hax : a x = b x * y := by linarith [(hx_null y hy).2]
        refine (hda.fun_div hdb hb_x.ne').congr_deriv ?_
        rw [hax]; field_simp [hb_x.ne']
      have hq'_ne : (deriv a x - deriv b x * y) / b x ≠ 0 :=
        (div_neg_of_neg_of_pos (hderiv x hx_mem y hy) hb_x).ne
      let g : ℝ → ℝ := hq_at.localInverse (hqd.hasFDerivAt_equiv hq'_ne) hn_ne
      have hg_cd : ContDiffAt ℝ n g y :=
        hqx ▸ hq_at.to_localInverse (hqd.hasFDerivAt_equiv hq'_ne) hn_ne
      have hg_left : ∀ᶠ z in 𝓝 x, g (q z) = z :=
        (hq_at.hasStrictFDerivAt (hqd.hasFDerivAt_equiv hq'_ne) hn_ne).eventually_left_inverse
      have hx_at : g y = x :=
        hqx ▸ hq_at.localInverse_apply_image (hqd.hasFDerivAt_equiv hq'_ne) hn_ne
      have h_eq : x_curve =ᶠ[𝓝[Icc y₁ y₂] y] g := by
        filter_upwards [(hx_cont y hy).eventually hg_left, self_mem_nhdsWithin] with y' hy' hy'_mem
        rw [← hy', (hx_spec y' hy'_mem).2]
      exact hg_cd.contDiffWithinAt.congr_of_eventuallyEq h_eq hx_at.symm
    exact ⟨hexists, x_curve, hx_null, hq_x₂ ▸ hx_left_inv x₂ hx₂_mem,
      hq_x₁ ▸ hx_left_inv x₁ hx₁_mem, hx_anti, hx_cont, hx_cd, Set.ext fun x ↦
        ⟨fun ⟨y, hm, hxy⟩ ↦ hxy ▸ (hx_spec y hm).1, fun hm ↦ ⟨q x, hq_maps hm, hx_left_inv x hm⟩⟩⟩

/-- Under `deriv a x - deriv b x * y < 0` on `[w, z] × [z, (a 0 + 1) * w]` (`w ≤ z < (a 0 + 1) * w`)
with `z * b z = a z` and `(a 0 + 1) * w * b w = a w`, every `y ∈ [z, (a 0 + 1) * w]` has a unique
`x ∈ [w, z]` with `a x - b x * y = 0`, forming a `C^n` antitone bijection onto `[w, z]`. -/
theorem existsUnique_nullcline_curve {n : WithTop ℕ∞} (hn : 1 ≤ n)
    {a b : ℝ → ℝ} {I : Set ℝ} {w z : ℝ}
    (hwz : w ≤ z) (hzw : z < (a 0 + 1) * w) (hI : IsOpen I) (hsub : Icc w z ⊆ I)
    (ha : ContDiffOn ℝ n a I) (hb : ContDiffOn ℝ n b I) (hb_nonneg : ∀ x ∈ I, 0 ≤ b x)
    (hz_eq : z * b z = a z) (hw_eq : (a 0 + 1) * w * b w = a w)
    (hderiv : ∀ x ∈ Icc w z, ∀ y ∈ Icc z ((a 0 + 1) * w), deriv a x - deriv b x * y < 0) :
    (∀ y ∈ Icc z ((a 0 + 1) * w), ∃! x, x ∈ Icc w z ∧ a x - b x * y = 0) ∧
      ∃ x_curve : ℝ → ℝ,
        (∀ y ∈ Icc z ((a 0 + 1) * w),
          x_curve y ∈ Icc w z ∧ a (x_curve y) - b (x_curve y) * y = 0) ∧
        x_curve z = z ∧ x_curve ((a 0 + 1) * w) = w ∧
        AntitoneOn x_curve (Icc z ((a 0 + 1) * w)) ∧
        ContinuousOn x_curve (Icc z ((a 0 + 1) * w)) ∧
        ContDiffOn ℝ n x_curve (Icc z ((a 0 + 1) * w)) ∧
        x_curve '' Icc z ((a 0 + 1) * w) = Icc w z :=
  existsUnique_nullcline_on_Icc hn hwz hzw hI hsub ha hb (fun x hx ↦ hb_nonneg x (hsub hx))
    hz_eq.symm hw_eq.symm hderiv

/-- Extended nullcline parameterization on `[0, (a 0 + 1) * w]` onto `[w, x₀]` (`0 < w ≤ z ≤ x₀`):
when `a x₀ = 0`, `z * b z = a z`, `(a 0 + 1) * w * b w = a w`, and `deriv a x - deriv b x * y < 0`
on `[w, x₀] × [0, (a 0 + 1) * w]`, there exists a `C^n` antitone curve `x_curve` onto `[w, x₀]`
with `x_curve 0 = x₀`, `x_curve z = z`, `x_curve ((a 0 + 1) * w) = w`, and unique values in
`[w, x₀]` solving `a x = y * b x`. -/
theorem existsUnique_extended_nullcline_curve {n : WithTop ℕ∞} (hn : 1 ≤ n)
    {a b : ℝ → ℝ} {I : Set ℝ} {w z x₀ : ℝ}
    (hw : 0 < w) (hwz : w ≤ z) (hzx₀ : z ≤ x₀) (hzw : z < (a 0 + 1) * w)
    (hI : IsOpen I) (hsub : Icc w x₀ ⊆ I)
    (ha : ContDiffOn ℝ n a I) (hb : ContDiffOn ℝ n b I) (hb_nonneg : ∀ x ∈ Icc w x₀, 0 ≤ b x)
    (hx₀_eq : a x₀ = 0) (hz_eq : z * b z = a z) (hw_eq : (a 0 + 1) * w * b w = a w)
    (hderiv : ∀ x ∈ Icc w x₀, ∀ y ∈ Icc 0 ((a 0 + 1) * w), deriv a x - deriv b x * y < 0) :
    (∀ y ∈ Icc 0 ((a 0 + 1) * w), ∃! x, x ∈ Icc w x₀ ∧ a x = y * b x) ∧
      ∃ x_curve : ℝ → ℝ,
        (∀ y ∈ Icc 0 ((a 0 + 1) * w), x_curve y ∈ Icc w x₀ ∧ a (x_curve y) = y * b (x_curve y)) ∧
        x_curve 0 = x₀ ∧ x_curve z = z ∧ x_curve ((a 0 + 1) * w) = w ∧
        AntitoneOn x_curve (Icc 0 ((a 0 + 1) * w)) ∧
        ContinuousOn x_curve (Icc 0 ((a 0 + 1) * w)) ∧
        ContDiffOn ℝ n x_curve (Icc 0 ((a 0 + 1) * w)) ∧
        x_curve '' Icc 0 ((a 0 + 1) * w) = Icc w x₀ := by
  have hz_pos : 0 < z := hw.trans_le hwz
  obtain ⟨huniq_sub, x_curve, hc_spec, hc0, hcY, hc_anti, hc_cont, hc_cd, hc_img⟩ :=
    existsUnique_nullcline_on_Icc hn (hwz.trans hzx₀) (hz_pos.trans hzw) hI hsub ha hb hb_nonneg
      (by rw [hx₀_eq, zero_mul]) hw_eq.symm hderiv
  have huniq : ∀ y ∈ Icc 0 ((a 0 + 1) * w), ∃! x, x ∈ Icc w x₀ ∧ a x = y * b x := fun y hy ↦ by
    obtain ⟨x, ⟨hx_mem, hx_sub⟩, hx_u⟩ := huniq_sub y hy
    exact ⟨x, ⟨hx_mem, by linarith⟩, fun x' ⟨hm', heq'⟩ ↦ hx_u x' ⟨hm', by linarith⟩⟩
  have hz_in : z ∈ Icc 0 ((a 0 + 1) * w) := ⟨hz_pos.le, hzw.le⟩
  exact ⟨huniq, x_curve, fun y hy ↦ ⟨(hc_spec y hy).1, by linarith [(hc_spec y hy).2]⟩, hc0,
    (huniq_sub z hz_in).unique (hc_spec z hz_in) ⟨⟨hwz, hzx₀⟩, by linarith⟩,
    hcY, hc_anti, hc_cont, hc_cd, hc_img⟩

/-! ## 3. Roof Trapping Region and Upper Bound on Heteroclinic Trajectories -/

/-- Closed planar roof region `{(x, y) | 0 ≤ x ∧ 0 ≤ y ∧ y ≤ (a₀ + 1) * x ∧ y ≤ (a₀ + 1) * w}`. -/
def roofSet (a₀ w : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.2 ≤ (a₀ + 1) * p.1 ∧ p.2 ≤ (a₀ + 1) * w}

/-- Set-builder unfolding equality for `roofSet`. -/
theorem roofSet_def (a₀ w : ℝ) :
    roofSet a₀ w = {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.2 ≤ (a₀ + 1) * p.1 ∧ p.2 ≤ (a₀ + 1) * w} := by rfl

@[simp]
theorem mem_roofSet_iff {a₀ w : ℝ} {p : ℝ × ℝ} :
    p ∈ roofSet a₀ w ↔ 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.2 ≤ (a₀ + 1) * p.1 ∧ p.2 ≤ (a₀ + 1) * w := by rfl

private lemma deriv_nonneg_of_max_on_left {F : ℝ → ℝ} {t₀ t_star t₁ d : ℝ}
    (ht₀ : t₀ < t_star) (ht₁ : t_star ≤ t₁) (hderiv : HasDerivWithinAt F d (Icc t₀ t₁) t_star)
    (hmax : ∀ s ∈ Icc t₀ t_star, F s ≤ F t_star) : 0 ≤ d := by
  have hmem_lt : Ioo t₀ t_star ∈ 𝓝[<] t_star :=
    Filter.mem_of_superset (inter_mem_nhdsWithin (Iio t_star) (Ioi_mem_nhds ht₀))
      fun s hs ↦ ⟨hs.2, hs.1⟩
  have hle_nhds : 𝓝[<] t_star ≤ 𝓝[Icc t₀ t₁ \ {t_star}] t_star := nhdsWithin_le_iff.mpr
    (Filter.mem_of_superset hmem_lt fun s hs ↦ ⟨⟨hs.1.le, hs.2.le.trans ht₁⟩, hs.2.ne⟩)
  refine ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope.mp hderiv).mono_left hle_nhds) ?_
  filter_upwards [hmem_lt] with s hs
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (hmax s ⟨hs.1.le, hs.2.le⟩)) (sub_nonpos.mpr hs.2.le)

private lemma false_of_exp_neg_max_nonpos_deriv {g : ℝ → ℝ} {t₀ t_star t₁ g' : ℝ}
    (ht₀ : t₀ < t_star) (ht₁ : t_star ≤ t₁) (hg_pos : 0 < g t_star) (hg' : g' ≤ 0)
    (hderiv : HasDerivWithinAt g g' (Icc t₀ t₁) t_star)
    (hmax : ∀ s ∈ Icc t₀ t_star, Real.exp (-s) * g s ≤ Real.exp (-t_star) * g t_star) : False := by
  have hexp : HasDerivWithinAt (fun s ↦ Real.exp (-s)) (-Real.exp (-t_star)) (Icc t₀ t₁) t_star :=
    by simpa using (hasDerivAt_id' t_star).neg.exp.hasDerivWithinAt
  nlinarith [deriv_nonneg_of_max_on_left ht₀ ht₁ (hexp.mul hderiv) hmax, Real.exp_pos (-t_star)]

private lemma unstable_gap_deriv_le_neg {a b : ℝ → ℝ} {I : Set ℝ} {w x y : ℝ}
    (hb_nonneg : ∀ u ∈ I, 0 ≤ b u) (hbx : ∀ u ∈ Icc 0 w, a u - a 0 ≤ (a 0 + 1) * u * b u)
    (hxI : x ∈ I) (hx_pos : 0 < x) (hxw : x ≤ w) (hy_pos : 0 < y) (hgap : 0 < y - (a 0 + 1) * x) :
    (a x * y - b x * y ^ 2) - (a 0 + 1) * (y - x) ≤ -(y - (a 0 + 1) * x) := by
  have hbx_at : a x - (a 0 + 1) * x * b x ≤ a 0 := by linarith [hbx x ⟨hx_pos.le, hxw⟩]
  have hmul : (a 0 + 1) * x * y ≤ y * y := mul_le_mul_of_nonneg_right (by linarith) hy_pos.le
  nlinarith [mul_le_mul_of_nonneg_left hmul (hb_nonneg x hxI),
    mul_le_mul_of_nonneg_right hbx_at hy_pos.le]

/-- Forward invariance of `roofSet (a 0) w` along any positive local integral curve `γ` of
`cloudField a b` on `[t₀, t₁]` inside an open convex domain `I` containing `0` and `z`. -/
theorem mem_roof_of_local_forward {a b r : ℝ → ℝ} {I : Set ℝ} {w z t₀ t₁ : ℝ} {γ : ℝ → ℝ × ℝ}
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I) (h0I : 0 ∈ I) (hzI : z ∈ I)
    (ha : ContDiffOn ℝ 1 a I) (hb : ContDiffOn ℝ 1 b I)
    (hb_nonneg : ∀ x ∈ I, 0 ≤ b x) (hr_nonneg : ∀ x ∈ I, 0 ≤ r x)
    (hw : 0 < w) (hwz : w ≤ z) (hzw : z < (a 0 + 1) * w) (ha0 : 0 < a 0)
    (hrel : ∀ x ∈ I, z * b x - a x = -r x * (z - x)) (hw_eq : (a 0 + 1) * w * b w = a w)
    (hbx : ∀ x ∈ Icc 0 w, a x - a 0 ≤ (a 0 + 1) * x * b x)
    (hderiv : ∀ x ∈ Icc w z, ∀ y ∈ Icc z ((a 0 + 1) * w), deriv a x - deriv b x * y < 0)
    (ht : t₀ ≤ t₁) (hγ_ode : IsIntegralCurveOn γ (fun _ ↦ cloudField a b) (Icc t₀ t₁))
    (hγ_dom : ∀ t ∈ Icc t₀ t₁, (γ t).1 ∈ I ∧ 0 < (γ t).1 ∧ 0 < (γ t).2)
    (hγ_init : γ t₀ ∈ roofSet (a 0) w) :
    ∀ t ∈ Icc t₀ t₁, γ t ∈ roofSet (a 0) w := by
  have hsub_wz : Icc w z ⊆ I :=
    (Icc_subset_Icc_left hw.le).trans (hI_conv.ordConnected.out h0I hzI)
  let h₁ : ℝ → ℝ := fun s ↦ (γ s).2 - (a 0 + 1) * (γ s).1
  let h₂ : ℝ → ℝ := fun s ↦ (γ s).2 - (a 0 + 1) * w
  let ψ : ℝ → ℝ := fun s ↦ Real.exp (-s) * max (h₁ s) (h₂ s)
  have hcγ := hγ_ode.continuousOn
  have hcont_ψ : ContinuousOn ψ (Icc t₀ t₁) :=
    (Real.continuous_exp.comp continuous_neg).continuousOn.mul
      (((continuous_snd.comp_continuousOn hcγ).sub
        (continuousOn_const.mul (continuous_fst.comp_continuousOn hcγ))).sup
        ((continuous_snd.comp_continuousOn hcγ).sub continuousOn_const))
  have hinit_iff := mem_roofSet_iff.mp hγ_init
  have hψ_init : ψ t₀ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
    (max_le (by dsimp [h₁]; linarith) (by dsimp [h₂]; linarith))
  intro t ht_mem
  obtain ⟨_, hx_pos_t, hy_pos_t⟩ := hγ_dom t ht_mem
  rw [mem_roofSet_iff]
  refine ⟨hx_pos_t.le, hy_pos_t.le, ?_⟩
  suffices hφ_nonpos : max (h₁ t) (h₂ t) ≤ 0 from
    ⟨by linarith [(le_max_left _ _).trans hφ_nonpos],
      by linarith [(le_max_right _ _).trans hφ_nonpos]⟩
  by_contra hφ_pos; push Not at hφ_pos
  obtain ⟨t_star, ht_star_mem, ht_star_max⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht) hcont_ψ
  have hψ_star_pos : 0 < ψ t_star := (mul_pos (Real.exp_pos _) hφ_pos).trans_le (ht_star_max ht_mem)
  have ht₀_lt : t₀ < t_star := lt_of_le_of_ne ht_star_mem.1 fun heq ↦ by linarith [heq ▸ hψ_init]
  have hφ_star_pos : 0 < max (h₁ t_star) (h₂ t_star) :=
    (mul_pos_iff_of_pos_left (Real.exp_pos (-t_star))).mp hψ_star_pos
  obtain ⟨hxI_s, hx_pos_s, hy_pos_s⟩ := hγ_dom t_star ht_star_mem
  have hγ_deriv := hγ_ode t_star ht_star_mem
  have ha01_pos : 0 < a 0 + 1 := by linarith
  rcases le_total (h₂ t_star) (h₁ t_star) with hh21 | hh12
  · have hφ_eq : max (h₁ t_star) (h₂ t_star) = h₁ t_star := max_eq_left hh21
    have hh1_pos : 0 < h₁ t_star := hφ_eq ▸ hφ_star_pos
    have hxw : (γ t_star).1 ≤ w :=
      le_of_mul_le_mul_left (by dsimp [h₁, h₂] at hh21; linarith) ha01_pos
    have hh1_deriv : HasDerivWithinAt h₁
        ((a (γ t_star).1 * (γ t_star).2 - b (γ t_star).1 * (γ t_star).2 ^ 2) -
          (a 0 + 1) * ((γ t_star).2 - (γ t_star).1)) (Icc t₀ t₁) t_star :=
      (hasDerivWithinAt_cloud_snd hγ_deriv).sub
        ((hasDerivWithinAt_cloud_fst hγ_deriv).const_mul (a 0 + 1))
    have hh1'_le := unstable_gap_deriv_le_neg hb_nonneg hbx hxI_s hx_pos_s hxw hy_pos_s hh1_pos
    exact false_of_exp_neg_max_nonpos_deriv ht₀_lt ht_star_mem.2 hh1_pos
      (by dsimp [h₁] at hh1_pos; linarith) hh1_deriv fun s hs ↦
        (mul_le_mul_of_nonneg_left (le_max_left _ _) (Real.exp_pos _).le).trans
          ((ht_star_max ⟨hs.1, hs.2.trans ht_star_mem.2⟩).trans_eq (by simp [ψ, hφ_eq]))
  · have hφ_eq : max (h₁ t_star) (h₂ t_star) = h₂ t_star := max_eq_right hh12
    have hh2_pos : 0 < h₂ t_star := hφ_eq ▸ hφ_star_pos
    have hwx : w ≤ (γ t_star).1 :=
      le_of_mul_le_mul_left (by dsimp [h₁, h₂] at hh12; linarith) ha01_pos
    have hnull_nonpos : a (γ t_star).1 - b (γ t_star).1 * (γ t_star).2 ≤ 0 := by
      have hy_gt_cap : (a 0 + 1) * w < (γ t_star).2 := by dsimp [h₂] at hh2_pos; linarith
      have hb_s : 0 ≤ b (γ t_star).1 := hb_nonneg (γ t_star).1 hxI_s
      rcases le_or_gt (γ t_star).1 z with hxz | hzx
      · have hanti_cap := strictAntiOn_nullcline_slice hI_open hsub_wz ha hb hderiv
          (right_mem_Icc.mpr hzw.le)
        linarith [hanti_cap.antitoneOn (left_mem_Icc.mpr hwz) ⟨hwx, hxz⟩ hwx,
          mul_le_mul_of_nonneg_left hy_gt_cap.le hb_s]
      · nlinarith [hrel (γ t_star).1 hxI_s, hr_nonneg (γ t_star).1 hxI_s, hb_s, hzw.trans hy_gt_cap]
    have hh2_deriv : HasDerivWithinAt h₂
        (a (γ t_star).1 * (γ t_star).2 - b (γ t_star).1 * (γ t_star).2 ^ 2)
        (Icc t₀ t₁) t_star := by
      simpa [h₂] using (hasDerivWithinAt_cloud_snd hγ_deriv).sub_const ((a 0 + 1) * w)
    exact false_of_exp_neg_max_nonpos_deriv ht₀_lt ht_star_mem.2 hh2_pos (by nlinarith) hh2_deriv
      fun s hs ↦ (mul_le_mul_of_nonneg_left (le_max_right _ _) (Real.exp_pos _).le).trans
        ((ht_star_max ⟨hs.1, hs.2.trans ht_star_mem.2⟩).trans_eq (by simp [ψ, hφ_eq]))

/-- Any positive backward integral curve `γ` of `cloudField a b` on `(-∞, T₀]` converging to
`(0, 0)` at `-∞` with `(γ t).1 ≤ w` for `t ≤ T₀` lies in `roofSet (a 0) w` for all `t ≤ T₀`. -/
theorem mem_roof_of_tendsto_atBot_Iic {a b : ℝ → ℝ} {I : Set ℝ} {w T₀ : ℝ} {γ : ℝ → ℝ × ℝ}
    (ha0 : 0 < a 0) (hb_nonneg : ∀ x ∈ I, 0 ≤ b x)
    (hbx : ∀ x ∈ Icc 0 w, a x - a 0 ≤ (a 0 + 1) * x * b x)
    (hγ_ode : IsIntegralCurveOn γ (fun _ ↦ cloudField a b) (Iic T₀))
    (hbot : Tendsto γ atBot (𝓝 (0, 0)))
    (hγ_dom : ∀ t ≤ T₀, (γ t).1 ∈ I ∧ 0 < (γ t).1 ∧ (γ t).1 ≤ w ∧ 0 < (γ t).2) :
    ∀ t ≤ T₀, γ t ∈ roofSet (a 0) w := by
  let h₁ : ℝ → ℝ := fun s ↦ (γ s).2 - (a 0 + 1) * (γ s).1
  have hh1_bot : Tendsto h₁ atBot (𝓝 0) := by
    simpa [h₁] using ((continuous_snd.tendsto (0, 0)).comp hbot).sub
      (((continuous_fst.tendsto (0, 0)).comp hbot).const_mul (a 0 + 1))
  intro t₁ ht₁
  obtain ⟨_, hx_pos, hxw, hy_pos⟩ := hγ_dom t₁ ht₁
  rw [mem_roofSet_iff]
  suffices hh1_nonpos : h₁ t₁ ≤ 0 by
    have hy_line : (γ t₁).2 ≤ (a 0 + 1) * (γ t₁).1 := by dsimp [h₁] at hh1_nonpos; linarith
    exact ⟨hx_pos.le, hy_pos.le, hy_line,
      hy_line.trans (mul_le_mul_of_nonneg_left hxw (by linarith))⟩
  by_contra hh1_pos; push Not at hh1_pos
  obtain ⟨t₀, ht₀_lt_t₁, ht₀_val⟩ := (Eventually.and (Iio_mem_atBot t₁)
    (hh1_bot.eventually (Iio_mem_nhds (half_pos hh1_pos)))).exists
  have hsub_Iic : Icc t₀ t₁ ⊆ Iic T₀ := fun s hs ↦ hs.2.trans ht₁
  have hcγ := (hγ_ode.mono hsub_Iic).continuousOn
  obtain ⟨t_star, ht_star_mem, ht_star_max⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht₀_lt_t₁.le)
      ((continuous_snd.comp_continuousOn hcγ).sub
        (continuousOn_const.mul (continuous_fst.comp_continuousOn hcγ)) :
          ContinuousOn h₁ (Icc t₀ t₁))
  have hh1_star_ge : h₁ t₁ ≤ h₁ t_star := ht_star_max (right_mem_Icc.mpr ht₀_lt_t₁.le)
  have hh1_star_pos : 0 < h₁ t_star := hh1_pos.trans_le hh1_star_ge
  have ht₀_lt_star : t₀ < t_star := lt_of_le_of_ne ht_star_mem.1 fun heq ↦ by
    linarith [heq ▸ hh1_star_ge]
  have hγ_deriv := (hγ_ode t_star (hsub_Iic ht_star_mem)).mono hsub_Iic
  have hh1_deriv : HasDerivWithinAt h₁
      ((a (γ t_star).1 * (γ t_star).2 - b (γ t_star).1 * (γ t_star).2 ^ 2) -
        (a 0 + 1) * ((γ t_star).2 - (γ t_star).1)) (Icc t₀ t₁) t_star :=
    (hasDerivWithinAt_cloud_snd hγ_deriv).sub
      ((hasDerivWithinAt_cloud_fst hγ_deriv).const_mul (a 0 + 1))
  have hd_nonneg := deriv_nonneg_of_max_on_left ht₀_lt_star ht_star_mem.2 hh1_deriv
    fun s hs ↦ ht_star_max ⟨hs.1, hs.2.trans ht_star_mem.2⟩
  obtain ⟨hxI_s, hx_pos_s, hxw_s, hy_pos_s⟩ := hγ_dom t_star (hsub_Iic ht_star_mem)
  have hh1'_le := unstable_gap_deriv_le_neg hb_nonneg hbx hxI_s hx_pos_s hxw_s hy_pos_s hh1_star_pos
  dsimp [h₁] at hh1_star_pos; linarith

/-- Every heteroclinic trajectory `γ` of `cloudField a b` in `I` satisfying the structural and
nullcline hypotheses stays inside `roofSet (a 0) w` for all `t ∈ ℝ`. -/
theorem heteroclinic_mem_roof {a b r : ℝ → ℝ} {I : Set ℝ} {w z : ℝ} {γ : ℝ → ℝ × ℝ}
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I) (h0I : 0 ∈ I) (hzI : z ∈ I)
    (ha : ContDiffOn ℝ 1 a I) (hb : ContDiffOn ℝ 1 b I)
    (hb_nonneg : ∀ x ∈ I, 0 ≤ b x) (hr_nonneg : ∀ x ∈ I, 0 ≤ r x)
    (hw : 0 < w) (hwz : w ≤ z) (hzw : z < (a 0 + 1) * w) (ha0 : 0 < a 0)
    (hrel : ∀ x ∈ I, z * b x - a x = -r x * (z - x)) (hw_eq : (a 0 + 1) * w * b w = a w)
    (hbx : ∀ x ∈ Icc 0 w, a x - a 0 ≤ (a 0 + 1) * x * b x)
    (hderiv : ∀ x ∈ Icc w z, ∀ y ∈ Icc z ((a 0 + 1) * w), deriv a x - deriv b x * y < 0)
    (hγ : IsHeteroclinicTrajectory a b I z γ) :
    ∀ t : ℝ, γ t ∈ roofSet (a 0) w := by
  have hpos := heteroclinic_pos ha.continuousOn hb.continuousOn (hw.trans_le hwz) hγ
  obtain ⟨hode, hmem, hbot, _⟩ := isHeteroclinicTrajectory_iff.mp hγ
  obtain ⟨T₀, hT₀⟩ := eventually_atBot.mp
    (((continuous_fst.tendsto (0, 0)).comp hbot).eventually (Iio_mem_nhds hw))
  have hback := mem_roof_of_tendsto_atBot_Iic ha0 hb_nonneg hbx (hode.isIntegralCurveOn (Iic T₀))
    hbot fun s hs ↦ ⟨hmem s, (hpos s).1, (hT₀ s hs).le, (hpos s).2⟩
  intro t
  rcases le_or_gt t T₀ with ht | ht
  · exact hback t ht
  · exact mem_roof_of_local_forward hI_open hI_conv h0I hzI ha hb hb_nonneg hr_nonneg hw hwz hzw
      ha0 hrel hw_eq hbx hderiv ht.le (hode.isIntegralCurveOn (Icc T₀ t))
      (fun s _ ↦ ⟨hmem s, (hpos s).1, (hpos s).2⟩) (hback T₀ le_rfl) t (right_mem_Icc.mpr ht.le)

private lemma log_penalty_nonneg {z y : ℝ} (hz : 0 < z) (hy : 0 < y) :
    0 ≤ y - z - z * Real.log (y / z) := by
  have hmul := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hy hz)) hz.le
  have hdiv : z * (y / z - 1) = y - z := by field_simp [hz.ne']
  linarith

private lemma log_penalty_mono_Ici {z y₁ y₂ : ℝ} (hz : 0 < z) (hy₁ : z ≤ y₁) (hy₁₂ : y₁ ≤ y₂) :
    y₁ - z - z * Real.log (y₁ / z) ≤ y₂ - z - z * Real.log (y₂ / z) := by
  have hy₁_pos : 0 < y₁ := hz.trans_le hy₁
  have hy₂_pos : 0 < y₂ := hy₁_pos.trans_le hy₁₂
  have hmul_z := mul_le_mul_of_nonneg_right hy₁ (Real.log_nonneg ((one_le_div hy₁_pos).mpr hy₁₂))
  have hmul_y₁ := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos hy₂_pos hy₁_pos)) hy₁_pos.le
  have hdiv : y₁ * (y₂ / y₁ - 1) = y₂ - y₁ := by field_simp [hy₁_pos.ne']
  have hlog_diff : Real.log (y₂ / z) - Real.log (y₁ / z) = Real.log (y₂ / y₁) := by
    rw [← Real.log_div (div_pos hy₂_pos hz).ne' (div_pos hy₁_pos hz).ne']
    congr 1; field_simp [hz.ne', hy₁_pos.ne']
  nlinarith

private lemma antitoneOn_lyapunovFun_along_curve {a b r A B : ℝ → ℝ} {I : Set ℝ} {z t₀ t₁ : ℝ}
    {γ : ℝ → ℝ × ℝ} (hz : 0 < z) (hAB : ∀ x ∈ I, HasDerivAt A (a x) x ∧ HasDerivAt B (b x) x)
    (hb_nonneg : ∀ x ∈ I, 0 ≤ b x) (hr_nonneg : ∀ x ∈ I, 0 ≤ r x)
    (hrel : ∀ x ∈ I, z * b x - a x = -r x * (z - x))
    (hγ_ode : IsIntegralCurve γ (fun _ ↦ cloudField a b))
    (hγ_mem : ∀ t : ℝ, (γ t).1 ∈ I) (hγ_ypos : ∀ t : ℝ, 0 < (γ t).2) :
    AntitoneOn (fun s ↦ lyapunovFun A B z (γ s)) (Icc t₀ t₁) := by
  have hV_d : ∀ s : ℝ, HasDerivAt (fun u ↦ lyapunovFun A B z (γ u))
      (-b (γ s).1 * ((γ s).2 - z) ^ 2 - r (γ s).1 * (z - (γ s).1) ^ 2) s := fun s ↦ by
    obtain ⟨hA_s, hB_s⟩ := hAB (γ s).1 (hγ_mem s)
    have hx_d := hasDerivAt_cloud_fst (hγ_ode s)
    have hy_d := hasDerivAt_cloud_snd (hγ_ode s)
    have hy_pos := hγ_ypos s
    have hfull := ((((hB_s.comp s hx_d).const_mul z).sub (hA_s.comp s hx_d)).add hy_d |>.sub_const
      z).sub (((hy_d.div_const z).log (div_pos hy_pos hz).ne').const_mul z)
    rw [show (fun u ↦ lyapunovFun A B z (γ u)) = fun u ↦
        z * B (γ u).1 - A (γ u).1 + (γ u).2 - z - z * Real.log ((γ u).2 / z) from
      funext fun u ↦ lyapunovFun_apply A B z (γ u)]
    refine hfull.congr_deriv ?_
    have ha_eq : a (γ s).1 = z * b (γ s).1 + r (γ s).1 * (z - (γ s).1) := by
      linarith [hrel (γ s).1 (hγ_mem s)]
    field_simp [hz.ne', hy_pos.ne']; rw [ha_eq]; ring
  exact antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t₀ t₁)
    (fun s _ ↦ (hV_d s).continuousAt.continuousWithinAt)
    (fun s _ ↦ (hV_d s).hasDerivWithinAt) fun s _ ↦ by
      nlinarith [hb_nonneg (γ s).1 (hγ_mem s), hr_nonneg (γ s).1 (hγ_mem s),
        sq_nonneg ((γ s).2 - z), sq_nonneg (z - (γ s).1)]

/-- At every time `t` along a heteroclinic trajectory `γ` of `cloudField a b` where `z ≤ (γ t).1`,
the spatial Lyapunov potential `lyapunovPotential A B z (γ t).1` does not exceed the critical level
`heteroclinicEnergy (a 0) w z`. -/
theorem heteroclinic_lyapunovPotential_le {a b r A B : ℝ → ℝ} {I : Set ℝ} {w z : ℝ}
    {γ : ℝ → ℝ × ℝ}
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I) (h0I : 0 ∈ I) (hzI : z ∈ I)
    (ha : ContDiffOn ℝ 1 a I) (hb : ContDiffOn ℝ 1 b I)
    (hb_nonneg : ∀ x ∈ I, 0 ≤ b x) (hr_nonneg : ∀ x ∈ I, 0 ≤ r x)
    (hw : 0 < w) (hwz : w ≤ z) (hzw : z < (a 0 + 1) * w) (ha0 : 0 < a 0)
    (hrel : ∀ x ∈ I, z * b x - a x = -r x * (z - x)) (hw_eq : (a 0 + 1) * w * b w = a w)
    (hbx : ∀ x ∈ Icc 0 w, a x - a 0 ≤ (a 0 + 1) * x * b x)
    (hderiv : ∀ x ∈ Icc w z, ∀ y ∈ Icc z ((a 0 + 1) * w), deriv a x - deriv b x * y < 0)
    (hAz : A z = 0) (hBz : B z = 0) (hAB : ∀ x ∈ I, HasDerivAt A (a x) x ∧ HasDerivAt B (b x) x)
    (hγ : IsHeteroclinicTrajectory a b I z γ) {t : ℝ} (hzt : z ≤ (γ t).1) :
    lyapunovPotential A B z (γ t).1 ≤ heteroclinicEnergy (a 0) w z := by
  have hz : 0 < z := hw.trans_le hwz
  rcases eq_or_lt_of_le hzt with heq | hlt
  · rw [← heq, lyapunovPotential_apply, hAz, hBz, mul_zero, sub_zero, heteroclinicEnergy_apply]
    exact log_penalty_nonneg hz (hz.trans hzw)
  · have hpos := heteroclinic_pos ha.continuousOn hb.continuousOn hz hγ
    have hroof := heteroclinic_mem_roof hI_open hI_conv h0I hzI ha hb hb_nonneg hr_nonneg
      hw hwz hzw ha0 hrel hw_eq hbx hderiv hγ
    obtain ⟨hode, hmem, hbot, _⟩ := isHeteroclinicTrajectory_iff.mp hγ
    have hx_cont : Continuous (fun s ↦ (γ s).1) := continuous_fst.comp hode.continuous
    obtain ⟨s₀, hs₀_lt, hs₀_val⟩ := (Eventually.and (Iio_mem_atBot t)
      (((continuous_fst.tendsto (0, 0)).comp hbot).eventually (Iio_mem_nhds hz))).exists
    let S : Set ℝ := Icc s₀ t ∩ {s | (γ s).1 ≤ z}
    have hS_bdd : BddAbove S := ⟨t, fun s hs ↦ hs.1.2⟩
    set t_z : ℝ := sSup S
    have htz_mem : t_z ∈ S := (isClosed_Icc.inter (isClosed_Iic.preimage hx_cont)).csSup_mem
      ⟨s₀, left_mem_Icc.mpr hs₀_lt.le, hs₀_val.le⟩ hS_bdd
    have htz_lt_t : t_z < t := lt_of_le_of_ne htz_mem.1.2 fun heq ↦ by
      have hle_z : (γ t_z).1 ≤ z := htz_mem.2; linarith [heq ▸ hle_z]
    have hgt_after : ∀ u ∈ Ioc t_z t, z < (γ u).1 := fun u hu ↦ by
      by_contra hle; push Not at hle
      exact hu.1.not_ge (le_csSup hS_bdd ⟨⟨htz_mem.1.1.trans hu.1.le, hu.2⟩, hle⟩)
    have hmem_gt : Ioc t_z t ∈ 𝓝[>] t_z := Ioc_mem_nhdsGT htz_lt_t
    have hxz_ge : z ≤ (γ t_z).1 := ge_of_tendsto
      (hx_cont.continuousWithinAt.tendsto (s := Ioi t_z))
      (by filter_upwards [hmem_gt] with u hu using (hgt_after u hu).le)
    have hxz_eq : (γ t_z).1 = z := le_antisymm htz_mem.2 hxz_ge
    have hyz_ge : z ≤ (γ t_z).2 := by
      have hslope_gt := (hasDerivAt_iff_tendsto_slope.mp
        (hasDerivAt_cloud_fst (hode t_z))).mono_left
        (nhdsWithin_mono t_z fun u (hu : u ∈ Ioi t_z) ↦ ne_of_gt hu)
      have hsub_nonneg : 0 ≤ (γ t_z).2 - (γ t_z).1 := ge_of_tendsto hslope_gt (by
        filter_upwards [hmem_gt] with u hu
        rw [slope_def_field, hxz_eq]
        exact div_nonneg (sub_nonneg.mpr (hgt_after u hu).le) (sub_nonneg.mpr hu.1.le))
      linarith
    have hV_tz_le : lyapunovFun A B z (γ t_z) ≤ heteroclinicEnergy (a 0) w z := by
      rw [lyapunovFun_apply, hxz_eq, hAz, hBz, mul_zero, sub_zero, zero_add,
        heteroclinicEnergy_apply]
      exact log_penalty_mono_Ici hz hyz_ge (mem_roofSet_iff.mp (hroof t_z)).2.2.2
    have hV_t_le := antitoneOn_lyapunovFun_along_curve hz hAB hb_nonneg hr_nonneg hrel hode hmem
      (fun s ↦ (hpos s).2) (left_mem_Icc.mpr htz_lt_t.le) (right_mem_Icc.mpr htz_lt_t.le)
      htz_lt_t.le
    have hpot_le_V : lyapunovPotential A B z (γ t).1 ≤ lyapunovFun A B z (γ t) := by
      rw [lyapunovPotential_apply, lyapunovFun_apply]
      linarith [log_penalty_nonneg hz (hpos t).2]
    exact hpot_le_V.trans (hV_t_le.trans hV_tz_le)

/-- Global first-coordinate upper bound for heteroclinic trajectories of `cloudField a b`: when
`0 < r x` for `x ∈ I` with `z < x` and `heteroclinicEnergy (a 0) w z` lies in the image of
`lyapunovPotential A B z` on `I ∩ [z, ∞)`, the inverse value
`X = heteroclinicUpperBound A B I (a 0) w z` belongs to `I ∩ [z, ∞)`, satisfies
`lyapunovPotential A B z X = heteroclinicEnergy (a 0) w z`, and bounds `(γ t).1 ≤ X` for every
heteroclinic trajectory `γ` and all `t ∈ ℝ`. -/
theorem heteroclinic_x_le_upperBound {a b r A B : ℝ → ℝ} {I : Set ℝ} {w z : ℝ}
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I) (h0I : 0 ∈ I) (hzI : z ∈ I)
    (ha : ContDiffOn ℝ 1 a I) (hb : ContDiffOn ℝ 1 b I)
    (hb_nonneg : ∀ x ∈ I, 0 ≤ b x) (hr_nonneg : ∀ x ∈ I, 0 ≤ r x)
    (hr_pos : ∀ x ∈ I, z < x → 0 < r x)
    (hw : 0 < w) (hwz : w ≤ z) (hzw : z < (a 0 + 1) * w) (ha0 : 0 < a 0)
    (hrel : ∀ x ∈ I, z * b x - a x = -r x * (z - x)) (hw_eq : (a 0 + 1) * w * b w = a w)
    (hbx : ∀ x ∈ Icc 0 w, a x - a 0 ≤ (a 0 + 1) * x * b x)
    (hderiv : ∀ x ∈ Icc w z, ∀ y ∈ Icc z ((a 0 + 1) * w), deriv a x - deriv b x * y < 0)
    (hAz : A z = 0) (hBz : B z = 0) (hAB : ∀ x ∈ I, HasDerivAt A (a x) x ∧ HasDerivAt B (b x) x)
    (hX_exists : ∃ X ∈ I ∩ Ici z, lyapunovPotential A B z X = heteroclinicEnergy (a 0) w z) :
    heteroclinicUpperBound A B I (a 0) w z ∈ I ∩ Ici z ∧
      lyapunovPotential A B z (heteroclinicUpperBound A B I (a 0) w z) =
        heteroclinicEnergy (a 0) w z ∧
      ∀ {γ : ℝ → ℝ × ℝ}, IsHeteroclinicTrajectory a b I z γ →
        ∀ t : ℝ, (γ t).1 ≤ heteroclinicUpperBound A B I (a 0) w z := by
  have hH_deriv : ∀ x ∈ I, HasDerivAt (lyapunovPotential A B z) (z * b x - a x) x := fun x hx ↦ by
    rw [lyapunovPotential_def]
    exact ((hAB x hx).2.const_mul z).sub (hAB x hx).1
  have hH_strict : StrictMonoOn (lyapunovPotential A B z) (I ∩ Ici z) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (hI_conv.inter (convex_Ici z))
      (fun x hx ↦ (hH_deriv x hx.1).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hH_deriv x (interior_subset hx).1).hasDerivWithinAt) fun x hx ↦ ?_
    have hxI : x ∈ I := (interior_subset hx).1
    have hx_gt : z < x := by simpa [interior_Ici] using interior_mono inter_subset_right hx
    nlinarith [hr_pos x hxI hx_gt, hrel x hxI]
  set U : ℝ := heteroclinicUpperBound A B I (a 0) w z with hU_def
  have hU_mem : U ∈ I ∩ Ici z := by
    rw [hU_def, heteroclinicUpperBound_def]; exact Function.invFunOn_mem hX_exists
  have hU_eq : lyapunovPotential A B z U = heteroclinicEnergy (a 0) w z := by
    rw [hU_def, heteroclinicUpperBound_def]; exact Function.invFunOn_eq hX_exists
  refine ⟨hU_mem, hU_eq, fun {γ} hγ t ↦ ?_⟩
  rcases lt_or_ge (γ t).1 z with hlt | hge
  · exact hlt.le.trans hU_mem.2
  · have hle_E := heteroclinic_lyapunovPotential_le hI_open hI_conv h0I hzI ha hb
      hb_nonneg hr_nonneg hw hwz hzw ha0 hrel hw_eq hbx hderiv hAz hBz hAB hγ hge
    obtain ⟨_, hmem, _, _⟩ := isHeteroclinicTrajectory_iff.mp hγ
    by_contra hgt_U; push Not at hgt_U
    linarith [hH_strict hU_mem ⟨hmem t, hge⟩ hgt_U]

end Papers.arxiv_2412_20791
