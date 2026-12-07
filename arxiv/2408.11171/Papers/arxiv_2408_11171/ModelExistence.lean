module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deeksha Tomer, Bankim Chandra Mandal,
   "Dirichlet-Neumann and Neumann-Neumann Waveform Relaxation Methods for PDEs with Time Delay",
   arXiv:2408.11171 (v2), https://arxiv.org/abs/2408.11171v2. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_11171.Parabolic
public import Papers.arxiv_2408_11171.Hyperbolic
public import Papers.arxiv_2408_11171.HyperbolicExistence
public import Papers.arxiv_2408_11171.Neutral
public import PaperLib.Analysis.LaplaceTransform.BromwichDelay

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Inhomogeneous Full-Domain Delay PDE Existence and Error-Reduction Witnesses

Explicit `sorry`-free non-vacuity witnesses for the inhomogeneous full-domain parabolic,
hyperbolic, and neutral delay PDE model problems and their DNWR/NNWR error-reduction convergence
theorems in `arXiv:2408.11171v2` under standard Lean axioms.

## Main declarations

* `exists_nontrivial_parabolicDelayModelSol`, `exists_nontrivial_parabolic_dnwr_inhomogeneous`,
  `exists_nontrivial_parabolic_nnwr_inhomogeneous`
* `exists_nontrivial_hyperbolicDelayModelSol`, `exists_nontrivial_hyperbolic_dnwr_model_error`,
  `exists_nontrivial_hyperbolic_nnwr_model_error`
* `exists_nontrivial_neutralDelayModelSol`, `exists_nontrivial_neutral_dnwr_error_reduction`,
  `exists_nontrivial_neutral_nnwr_error_reduction`

## Source correspondence

* `templateArxiv.tex`: inhomogeneous model problems and error
  reductions in Sections 2, 3, and 4.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2408_11171

open Filter MeasureTheory Set Topology
open scoped ContDiff

/-! ### 1. Causal Order-7 Profile Helpers -/

private lemma neg_half_lt_one : -((0 : ℝ) + 1 / 2) < (1 : ℝ) := by norm_num

private lemma deriv_bromwichOrder7Waveform_eq_zero_of_nonpos {s : ℝ} (hs : s ≤ 0) :
    deriv (bromwichOrder7Waveform 0 1) s = 0 := by
  let w : ℝ → ℝ := bromwichOrder7Waveform 0 1
  have hlt : ∀ r < (0 : ℝ), deriv w r = 0 := fun r hr ↦ by
    have hev : w =ᶠ[𝓝 r] 0 := Eventually.mono (Iio_mem_nhds hr) fun y hy ↦
      bromwichOrder7Waveform_eq_zero_of_nonpos neg_half_lt_one (le_of_lt hy)
    exact hev.deriv_eq.trans (by simp)
  rcases lt_or_eq_of_le hs with hs_lt | rfl
  · exact hlt s hs_lt
  · have hcont : Continuous (deriv w) :=
      ((contDiff_bromwichOrder7Waveform neg_half_lt_one).of_le
        (by norm_num : (1 : ℕ∞ω) ≤ 5)).continuous_deriv (by norm_num)
    have hlim0 : Tendsto (deriv w) (𝓝[<] (0 : ℝ)) (𝓝 0) :=
      tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun r hr ↦ (hlt r hr).symm)
    exact tendsto_nhds_unique (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hlim0

private lemma derivWithin_Ico_const_mul_bromwich_eq_zero (α τ T t : ℝ) (ht : t ∈ Icc (-τ) 0) :
    derivWithin (fun s ↦ α * bromwichOrder7Waveform 0 1 s) (Ico (-τ) T) t = 0 := by
  let w : ℝ → ℝ := bromwichOrder7Waveform 0 1
  rcases lt_trichotomy t T with htT | rfl | htT
  · have ht_mem : t ∈ Ico (-τ) T := ⟨ht.1, htT⟩
    have hdiff : DifferentiableAt ℝ w t :=
      ((contDiff_bromwichOrder7Waveform neg_half_lt_one).differentiable
        (by norm_num)).differentiableAt
    rw [(hdiff.const_mul α).hasDerivAt.hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Ico (-τ) T t ht_mem),
      deriv_const_mul α hdiff, deriv_bromwichOrder7Waveform_eq_zero_of_nonpos ht.2, mul_zero]
  · have h_eq : EqOn (fun s ↦ α * w s) 0 (Ico (-τ) t) := fun s hs ↦ by
      simp [w, bromwichOrder7Waveform_eq_zero_of_nonpos neg_half_lt_one (hs.2.le.trans ht.2)]
    rw [derivWithin_congr h_eq
      (by simp [w, bromwichOrder7Waveform_eq_zero_of_nonpos neg_half_lt_one ht.2])]
    simp
  · have hnot : ¬UniqueDiffWithinAt ℝ (Ico (-τ) T) t := by
      intro hu
      have hsub : closure (Ico (-τ) T) ⊆ Iic T :=
        closure_minimal (fun _ h ↦ h.2.le) isClosed_Iic
      exact absurd (hsub hu.mem_closure) (not_le.mpr htT)
    exact derivWithin_zero_of_not_uniqueDiffWithinAt hnot

private lemma tendstoUniformlyOn_exp_neg_sq_mul {w : ℝ → ℝ} (hw : Continuous w) (t₁ : ℝ) :
    TendstoUniformlyOn (fun x t ↦ Real.exp (-x ^ 2) * w t) 0 atBot (Icc 0 t₁) ∧
    TendstoUniformlyOn (fun x t ↦ Real.exp (-x ^ 2) * w t) 0 atTop (Icc 0 t₁) := by
  have hbdd : ∃ M > 0, ∀ t ∈ Icc 0 t₁, |w t| ≤ M := by
    by_cases hne : (Icc 0 t₁).Nonempty
    · obtain ⟨t₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hw.norm.continuousOn
      exact ⟨|w t₀| + 1, by positivity, fun t ht ↦ by
        have hm : ‖w t‖ ≤ ‖w t₀‖ := isMaxOn_iff.mp hmax t ht
        rw [Real.norm_eq_abs, Real.norm_eq_abs] at hm
        linarith⟩
    · exact ⟨1, zero_lt_one, fun t ht ↦ False.elim (hne ⟨t, ht⟩)⟩
  obtain ⟨M, hM_pos, hM⟩ := hbdd
  have htop_exp : Tendsto (fun x : ℝ ↦ Real.exp (-x ^ 2)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))
  have hbot_exp : Tendsto (fun x : ℝ ↦ Real.exp (-x ^ 2)) atBot (𝓝 0) := by
    have heq : (fun x : ℝ ↦ Real.exp (-x ^ 2)) = fun x : ℝ ↦ Real.exp (-(-x) ^ 2) := by
      ext x; ring_nf
    rw [heq]; exact htop_exp.comp tendsto_neg_atBot_atTop
  have hmake : ∀ {p : Filter ℝ}, Tendsto (fun x : ℝ ↦ Real.exp (-x ^ 2)) p (𝓝 0) →
      TendstoUniformlyOn (fun x t ↦ Real.exp (-x ^ 2) * w t) 0 p (Icc 0 t₁) := by
    intro p hp
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    have hev : ∀ᶠ x in p, Real.exp (-x ^ 2) < ε / M := by
      filter_upwards [hp.eventually (Metric.ball_mem_nhds 0 (div_pos hε hM_pos))] with x hx
      simpa [Real.dist_eq, abs_of_pos (Real.exp_pos _)] using hx
    filter_upwards [hev] with x hx t ht
    rw [Pi.zero_apply, Real.dist_eq, zero_sub, abs_neg, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-x ^ 2) * |w t|
        ≤ Real.exp (-x ^ 2) * M := mul_le_mul_of_nonneg_left (hM t ht) (Real.exp_pos _).le
      _ < (ε / M) * M := mul_lt_mul_of_pos_right hx hM_pos
      _ = ε := div_mul_cancel₀ ε hM_pos.ne'
  exact ⟨hmake hbot_exp, hmake htop_exp⟩

private lemma contDiff_quadBromwich (a b : ℝ) :
    ContDiff ℝ 5 (Function.uncurry fun x t ↦ (x + a) * (b - x) * bromwichOrder7Waveform 0 1 t) := by
  have hw_cd : ContDiff ℝ 5 (bromwichOrder7Waveform 0 1) :=
    contDiff_bromwichOrder7Waveform neg_half_lt_one
  change ContDiff ℝ 5 (fun p : ℝ × ℝ ↦ (p.1 + a) * (b - p.1) * bromwichOrder7Waveform 0 1 p.2)
  fun_prop

private lemma tendsto_add_const_of_sub_zero {u : ℕ → ℝ} {c : ℝ}
    (h : Tendsto (fun k ↦ u k - c) atTop (𝓝 0)) : Tendsto u atTop (𝓝 c) := by
  simpa [sub_add_cancel] using h.add_const c

/-! ### 2. Parabolic Full-Domain Model and Inhomogeneous Error-Reduction Witnesses -/

/-- Non-vacuous classical existence for the inhomogeneous full-line parabolic delay model problem
`IsParabolicDelayModelSol` with `u x t = exp (-x ^ 2) * bromwichOrder7Waveform 0 1 t` and
`0 < u 0 (T / 2)`. -/
theorem exists_nontrivial_parabolicDelayModelSol {υ a₁ a₂ τ T : ℝ} (hT : 0 < T) :
    ∃ f u : ℝ → ℝ → ℝ,
      IsParabolicDelayModelSol υ a₁ a₂ τ T f 0 u ∧ 0 < u 0 (T / 2) := by
  let w : ℝ → ℝ := bromwichOrder7Waveform 0 1
  let u : ℝ → ℝ → ℝ := fun x t ↦ Real.exp (-x ^ 2) * w t
  let f : ℝ → ℝ → ℝ := parabolicDelayOp υ a₁ a₂ τ u
  have hw_cd : ContDiff ℝ 5 w := contDiff_bromwichOrder7Waveform neg_half_lt_one
  have hw_cont : Continuous w := hw_cd.continuous
  refine ⟨f, u, ?_, ?_⟩
  · rw [isParabolicDelayModelSol_iff]
    refine ⟨?_, ?_, ?_, ?_, fun _ _ _ ↦ rfl, ?_, ?_, ?_⟩
    · have hc : Continuous (fun p : ℝ × ℝ ↦ Real.exp (-p.1 ^ 2) * w p.2) := by fun_prop
      exact hc.continuousOn
    · exact fun x t _ ↦ ((hw_cd.differentiable (by norm_num)).differentiableAt).const_mul _
    · exact fun _ t _ ↦
        (by fun_prop : Differentiable ℝ (fun y : ℝ ↦ Real.exp (-y ^ 2) * w t)).differentiableAt
    · intro x t _
      have hderiv_eq : (fun y : ℝ ↦ deriv (fun z ↦ u z t) y) =
          fun y : ℝ ↦ (-(2 * y ^ 1) * Real.exp (-y ^ 2)) * w t := by
        ext y
        have hd : HasDerivAt (fun z : ℝ ↦ Real.exp (-z ^ 2) * w t)
            ((-(2 * y ^ 1) * Real.exp (-y ^ 2)) * w t) y := by
          simpa [mul_comm, mul_assoc] using
            (((hasDerivAt_id' y).pow 2).neg.exp.mul_const (w t))
        exact hd.deriv
      change DifferentiableAt ℝ (fun y : ℝ ↦ deriv (fun z ↦ u z t) y) x
      rw [hderiv_eq]
      exact (by fun_prop :
        Differentiable ℝ (fun y : ℝ ↦ (-(2 * y ^ 1) * Real.exp (-y ^ 2)) * w t)).differentiableAt
    · exact fun x t ht ↦ by
        change Real.exp (-x ^ 2) * w t = 0
        dsimp [w]
        rw [bromwichOrder7Waveform_eq_zero_of_nonpos neg_half_lt_one ht.2, mul_zero]
    · exact fun t₁ _ ↦ (tendstoUniformlyOn_exp_neg_sq_mul hw_cont t₁).1
    · exact fun t₁ _ ↦ (tendstoUniformlyOn_exp_neg_sq_mul hw_cont t₁).2
  · change Real.exp (-(0 : ℝ) ^ 2) * w (T / 2) > 0
    rw [sq, mul_zero, neg_zero, Real.exp_zero, one_mul]
    exact bromwichOrder7Waveform_pos neg_half_lt_one (half_pos hT)

/-- Non-vacuity witness for `parabolic_dnwr_inhomogeneous_error` and
`parabolic_dnwr_subdomain_linear_convergence` with `0 < u 0 (T / 2)` and
`u L (T / 2) < h_u 0 (T / 2)`. -/
theorem exists_nontrivial_parabolic_dnwr_inhomogeneous {υ a₁ a₂ τ L T θ : ℝ}
    (hυ : 0 < υ) (hτ : 0 < τ) (hT : 0 < T) :
    ∃ (f u : ℝ → ℝ → ℝ) (h_u : ℕ → ℝ → ℝ) (u₁ u₂ : ℕ → ℝ → ℝ → ℝ),
      IsParabolicDelayModelSol υ a₁ a₂ τ T f 0 u ∧
      IsParabolicDNWRSeq υ a₁ a₂ τ L T θ (fun k t ↦ h_u k t - u L t)
        (fun k x t ↦ u₁ k x t - u x t) (fun k x t ↦ u₂ k x t - u x t) ∧
      0 < u 0 (T / 2) ∧ u L (T / 2) < h_u 0 (T / 2) ∧
      (0 < θ → θ < 1 → θ ≠ 1 / 2 →
        (∀ t ∈ Ioo 0 T, Tendsto (fun k ↦ h_u k t) atTop (𝓝 (u L t))) ∧
        (∀ x ≤ L, ∀ t ∈ Ico (-τ) T, Tendsto (fun k ↦ u₁ k x t) atTop (𝓝 (u x t))) ∧
        (∀ x ≥ L, ∀ t ∈ Ico (-τ) T, Tendsto (fun k ↦ u₂ k x t) atTop (𝓝 (u x t)))) ∧
      (θ = 1 / 2 →
        (∀ k ≥ 2, ∀ x ≤ L, ∀ t ∈ Ico (-τ) T, u₁ k x t = u x t) ∧
        (∀ k ≥ 2, ∀ x ≥ L, ∀ t ∈ Ico (-τ) T, u₂ k x t = u x t)) := by
  obtain ⟨f, u, hu, hu_pos⟩ :=
    exists_nontrivial_parabolicDelayModelSol (υ := υ) (a₁ := a₁) (a₂ := a₂) (τ := τ) hT
  obtain ⟨h, e₁, e₂, hseq, hh_pos⟩ :=
    exists_nontrivial_parabolic_dnwr_seq (υ := υ) (a₁ := a₁) (a₂ := a₂) (L := L) (θ := θ)
      hυ hτ hT
  let h_u : ℕ → ℝ → ℝ := fun k t ↦ u L t + h k t
  let u₁ : ℕ → ℝ → ℝ → ℝ := fun k x t ↦ u x t + e₁ k x t
  let u₂ : ℕ → ℝ → ℝ → ℝ := fun k x t ↦ u x t + e₂ k x t
  have herr : IsParabolicDNWRSeq υ a₁ a₂ τ L T θ (fun k t ↦ h_u k t - u L t)
      (fun k x t ↦ u₁ k x t - u x t) (fun k x t ↦ u₂ k x t - u x t) := by
    simpa [h_u, u₁, u₂] using hseq
  obtain ⟨_, hlin_h, htwo⟩ := parabolic_dnwr_inhomogeneous_error hτ hu herr
  refine ⟨f, u, h_u, u₁, u₂, hu, herr, hu_pos, by dsimp [h_u]; linarith,
    fun hθ₀ hθ₁ hθ_ne ↦ ?_, htwo⟩
  obtain ⟨he₁_lim, he₂_lim⟩ := parabolic_dnwr_subdomain_linear_convergence hτ hθ₀ hθ₁ herr
  exact ⟨hlin_h hθ₀ hθ₁ hθ_ne,
    fun x hx t ht ↦ tendsto_add_const_of_sub_zero (he₁_lim x hx t ht),
    fun x hx t ht ↦ tendsto_add_const_of_sub_zero (he₂_lim x hx t ht)⟩

/-- Non-vacuity witness for `parabolic_nnwr_inhomogeneous_error` and
`parabolic_nnwr_subdomain_linear_convergence` with `0 < u 0 (T / 2)` and
`u L (T / 2) < g_u 0 (T / 2)`. -/
theorem exists_nontrivial_parabolic_nnwr_inhomogeneous {υ a₁ a₂ τ L T θ : ℝ}
    (hυ : 0 < υ) (hτ : 0 < τ) (hT : 0 < T) :
    ∃ (f u : ℝ → ℝ → ℝ) (g_u : ℕ → ℝ → ℝ) (u₁ u₂ ψ₁ ψ₂ : ℕ → ℝ → ℝ → ℝ),
      IsParabolicDelayModelSol υ a₁ a₂ τ T f 0 u ∧
      IsParabolicNNWRSeq υ a₁ a₂ τ L T θ (fun k t ↦ g_u k t - u L t)
        (fun k x t ↦ u₁ k x t - u x t) (fun k x t ↦ u₂ k x t - u x t) ψ₁ ψ₂ ∧
      0 < u 0 (T / 2) ∧ u L (T / 2) < g_u 0 (T / 2) ∧
      (0 < θ → θ < 1 / 2 → θ ≠ 1 / 4 →
        (∀ t ∈ Ioo 0 T, Tendsto (fun k ↦ g_u k t) atTop (𝓝 (u L t))) ∧
        (∀ x ≤ L, ∀ t ∈ Ico (-τ) T, Tendsto (fun k ↦ u₁ k x t) atTop (𝓝 (u x t))) ∧
        (∀ x ≥ L, ∀ t ∈ Ico (-τ) T, Tendsto (fun k ↦ u₂ k x t) atTop (𝓝 (u x t)))) ∧
      (θ = 1 / 4 →
        (∀ k ≥ 2, ∀ x ≤ L, ∀ t ∈ Ico (-τ) T, u₁ k x t = u x t) ∧
        (∀ k ≥ 2, ∀ x ≥ L, ∀ t ∈ Ico (-τ) T, u₂ k x t = u x t)) := by
  obtain ⟨f, u, hu, hu_pos⟩ :=
    exists_nontrivial_parabolicDelayModelSol (υ := υ) (a₁ := a₁) (a₂ := a₂) (τ := τ) hT
  obtain ⟨g, e₁, e₂, ψ₁, ψ₂, hseq, hg_pos⟩ :=
    exists_nontrivial_parabolic_nnwr_seq (υ := υ) (a₁ := a₁) (a₂ := a₂) (L := L) (θ := θ)
      hυ hτ hT
  let g_u : ℕ → ℝ → ℝ := fun k t ↦ u L t + g k t
  let u₁ : ℕ → ℝ → ℝ → ℝ := fun k x t ↦ u x t + e₁ k x t
  let u₂ : ℕ → ℝ → ℝ → ℝ := fun k x t ↦ u x t + e₂ k x t
  have herr : IsParabolicNNWRSeq υ a₁ a₂ τ L T θ (fun k t ↦ g_u k t - u L t)
      (fun k x t ↦ u₁ k x t - u x t) (fun k x t ↦ u₂ k x t - u x t) ψ₁ ψ₂ := by
    simpa [g_u, u₁, u₂] using hseq
  obtain ⟨_, hlin_g, htwo⟩ := parabolic_nnwr_inhomogeneous_error hτ hu herr
  refine ⟨f, u, g_u, u₁, u₂, ψ₁, ψ₂, hu, herr, hu_pos, by dsimp [g_u]; linarith,
    fun hθ₀ hθ₁ hθ_ne ↦ ?_, htwo⟩
  obtain ⟨he₁_lim, he₂_lim, _, _⟩ := parabolic_nnwr_subdomain_linear_convergence hτ hθ₀ hθ₁ herr
  exact ⟨hlin_g hθ₀ hθ₁ hθ_ne,
    fun x hx t ht ↦ tendsto_add_const_of_sub_zero (he₁_lim x hx t ht),
    fun x hx t ht ↦ tendsto_add_const_of_sub_zero (he₂_lim x hx t ht)⟩

/-! ### 3. Hyperbolic Full-Domain Model and Error-Reduction Witnesses -/

/-- Non-vacuous classical existence for the inhomogeneous hyperbolic delay model problem
`IsHyperbolicDelayModelSol` with `u x t = (x + a) * (b - x) * bromwichOrder7Waveform 0 1 t` and
`0 < u 0 (T / 2)`. -/
theorem exists_nontrivial_hyperbolicDelayModelSol {a b c lam τ T : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hT : 0 < T) :
    ∃ f u : ℝ → ℝ → ℝ,
      IsHyperbolicDelayModelSol a b c lam τ T f 0 0 0 0 u ∧ 0 < u 0 (T / 2) := by
  let w : ℝ → ℝ := bromwichOrder7Waveform 0 1
  let u : ℝ → ℝ → ℝ := fun x t ↦ (x + a) * (b - x) * w t
  let f : ℝ → ℝ → ℝ := hyperbolicDelayOp c lam τ u
  have hcd := contDiff_quadBromwich a b
  refine ⟨f, u, (isHyperbolicDelayModelSol_iff a b c lam τ T f 0 0 0 0 u).mpr
    ⟨(hcd.of_le (by norm_num)).contDiffOn, (hcd.of_le (by norm_num)).contDiffOn,
      fun _ _ _ _ ↦ rfl, ?_, ?_, fun t _ ↦ by simp [u],
      fun t _ ↦ by simp [u]⟩, ?_⟩
  · intro x _ t ht
    change (x + a) * (b - x) * w t = 0
    have hw0 : w t = 0 := bromwichOrder7Waveform_eq_zero_of_nonpos neg_half_lt_one ht.2
    rw [hw0, mul_zero]
  · exact fun x _ t ht ↦ derivWithin_Ico_const_mul_bromwich_eq_zero ((x + a) * (b - x)) τ T t ht
  · change (0 + a) * (b - 0) * w (T / 2) > 0
    have hw_pos : 0 < w (T / 2) := bromwichOrder7Waveform_pos neg_half_lt_one (half_pos hT)
    positivity

/-- Non-vacuity witness for `hyperbolic_dnwr_model_error_convergence` and
`hyperbolic_dnwr_subdomain_linear_convergence` with `0 < u 0 (T / 2)` and `0 < h 0 (T / 2)`. -/
theorem exists_nontrivial_hyperbolic_dnwr_model_error {a b c lam τ T θ : ℝ}
    (ha : 0 < a) (hab : a = b) (hc : 0 < c) (hτ : 0 < τ) (hT : 0 < T) :
    ∃ (f u : ℝ → ℝ → ℝ) (h : ℕ → ℝ → ℝ) (u₁ u₂ : ℕ → ℝ → ℝ → ℝ),
      IsHyperbolicDelayModelSol a b c lam τ T f 0 0 0 0 u ∧
      IsHyperbolicDNWRSeq a b c lam τ T θ h
        (fun k x t ↦ u₁ k x t - u x t) (fun k x t ↦ u₂ k x t - u x t) ∧
      0 < u 0 (T / 2) ∧ 0 < h 0 (T / 2) ∧
      (0 < θ → θ < 1 → θ ≠ 1 / 2 →
        (∀ k : ℕ, ∀ t ∈ Ioo 0 T, h k t = (1 - 2 * θ) ^ k * h 0 t) ∧
        (∀ x ∈ Icc (-a) 0, ∀ t ∈ Ico (-τ) T, Tendsto (fun k ↦ u₁ k x t) atTop (𝓝 (u x t))) ∧
        (∀ x ∈ Icc 0 b, ∀ t ∈ Ico (-τ) T, Tendsto (fun k ↦ u₂ k x t) atTop (𝓝 (u x t)))) ∧
      (θ = 1 / 2 →
        (∀ k ≥ 2, ∀ x ∈ Icc (-a) 0, ∀ t ∈ Ico (-τ) T, u₁ k x t = u x t) ∧
        (∀ k ≥ 2, ∀ x ∈ Icc 0 b, ∀ t ∈ Ico (-τ) T, u₂ k x t = u x t)) := by
  have hb : 0 < b := hab ▸ ha
  obtain ⟨f, u, hu, hu_pos⟩ :=
    exists_nontrivial_hyperbolicDelayModelSol (c := c) (lam := lam) (τ := τ) ha hb hT
  obtain ⟨h, e₁, e₂, hseq, _, hh_pos⟩ := exists_nontrivial_hyperbolic_dnwr_seq ha hab hc hτ hT
  let u₁ : ℕ → ℝ → ℝ → ℝ := fun k x t ↦ u x t + e₁ k x t
  let u₂ : ℕ → ℝ → ℝ → ℝ := fun k x t ↦ u x t + e₂ k x t
  have herr : IsHyperbolicDNWRSeq a b c lam τ T θ h
      (fun k x t ↦ u₁ k x t - u x t) (fun k x t ↦ u₂ k x t - u x t) := by
    simpa [u₁, u₂] using hseq
  have hu_err := (isHyperbolicDNWRSeq_iff a b c lam τ T θ h _ _).mp herr
  have hmod := (hyperbolic_dnwr_model_error_convergence ha hab hτ hT hu
    (fun k ↦ (hu_err k).1) (fun k ↦ (hu_err k).2.1) (fun k ↦ (hu_err k).2.2)).1
  refine ⟨f, u, h, u₁, u₂, hu, herr, hu_pos, hh_pos, fun hθ₀ hθ₁ _ ↦ ?_, fun hθ ↦ ?_⟩
  · obtain ⟨he₁_lim, he₂_lim⟩ :=
      hyperbolic_dnwr_subdomain_linear_convergence ha hab hτ hθ₀ hθ₁ herr
    exact ⟨hmod, fun x hx t ht ↦ tendsto_add_const_of_sub_zero (he₁_lim x hx t ht),
      fun x hx t ht ↦ tendsto_add_const_of_sub_zero (he₂_lim x hx t ht)⟩
  · subst hθ
    obtain ⟨_, he₁_z, he₂_z⟩ := hyperbolic_dnwr_two_iter_convergence ha hab hτ herr
    exact ⟨fun k hk x hx t ht ↦ sub_eq_zero.mp (he₁_z k hk x hx t ht),
      fun k hk x hx t ht ↦ sub_eq_zero.mp (he₂_z k hk x hx t ht)⟩

/-- Non-vacuity witness for `hyperbolic_nnwr_model_error_convergence` and
`hyperbolic_nnwr_subdomain_linear_convergence` with `0 < u 0 (T / 2)` and `0 < h 0 (T / 2)`. -/
theorem exists_nontrivial_hyperbolic_nnwr_model_error {a b c lam τ T θ : ℝ}
    (ha : 0 < a) (hab : a = b) (hc : 0 < c) (hτ : 0 < τ) (hT : 0 < T) :
    ∃ (f u : ℝ → ℝ → ℝ) (h : ℕ → ℝ → ℝ) (u₁ u₂ v₁ v₂ : ℕ → ℝ → ℝ → ℝ),
      IsHyperbolicDelayModelSol a b c lam τ T f 0 0 0 0 u ∧
      IsHyperbolicNNWRSeq a b c lam τ T θ h
        (fun k x t ↦ u₁ k x t - u x t) (fun k x t ↦ u₂ k x t - u x t) v₁ v₂ ∧
      0 < u 0 (T / 2) ∧ 0 < h 0 (T / 2) ∧
      (0 < θ → θ < 1 / 2 → θ ≠ 1 / 4 →
        (∀ k : ℕ, ∀ t ∈ Ioo 0 T, h k t = (1 - 4 * θ) ^ k * h 0 t) ∧
        (∀ x ∈ Icc (-a) 0, ∀ t ∈ Ico (-τ) T, Tendsto (fun k ↦ u₁ k x t) atTop (𝓝 (u x t))) ∧
        (∀ x ∈ Icc 0 b, ∀ t ∈ Ico (-τ) T, Tendsto (fun k ↦ u₂ k x t) atTop (𝓝 (u x t)))) ∧
      (θ = 1 / 4 →
        (∀ k ≥ 2, ∀ x ∈ Icc (-a) 0, ∀ t ∈ Ico (-τ) T, u₁ k x t = u x t) ∧
        (∀ k ≥ 2, ∀ x ∈ Icc 0 b, ∀ t ∈ Ico (-τ) T, u₂ k x t = u x t)) := by
  have hb : 0 < b := hab ▸ ha
  obtain ⟨f, u, hu, hu_pos⟩ :=
    exists_nontrivial_hyperbolicDelayModelSol (c := c) (lam := lam) (τ := τ) ha hb hT
  obtain ⟨h, e₁, e₂, v₁, v₂, hseq, _, hh_pos⟩ :=
    exists_nontrivial_hyperbolic_nnwr_seq ha hab hc hτ hT
  let u₁ : ℕ → ℝ → ℝ → ℝ := fun k x t ↦ u x t + e₁ k x t
  let u₂ : ℕ → ℝ → ℝ → ℝ := fun k x t ↦ u x t + e₂ k x t
  have herr : IsHyperbolicNNWRSeq a b c lam τ T θ h
      (fun k x t ↦ u₁ k x t - u x t) (fun k x t ↦ u₂ k x t - u x t) v₁ v₂ := by
    simpa [u₁, u₂] using hseq
  have hu_err := (isHyperbolicNNWRSeq_iff a b c lam τ T θ h _ _ v₁ v₂).mp herr
  have hmod := (hyperbolic_nnwr_model_error_convergence ha hab hτ hT hu
    (fun k ↦ (hu_err k).1) (fun k ↦ (hu_err k).2.1) (fun k ↦ (hu_err k).2.2.1)
    (fun k ↦ (hu_err k).2.2.2.1) (fun k ↦ (hu_err k).2.2.2.2)).1
  refine ⟨f, u, h, u₁, u₂, v₁, v₂, hu, herr, hu_pos, hh_pos, fun hθ₀ hθ₁ _ ↦ ?_, fun hθ ↦ ?_⟩
  · obtain ⟨he₁_lim, he₂_lim, _, _⟩ :=
      hyperbolic_nnwr_subdomain_linear_convergence ha hab hτ hθ₀ hθ₁ herr
    exact ⟨hmod, fun x hx t ht ↦ tendsto_add_const_of_sub_zero (he₁_lim x hx t ht),
      fun x hx t ht ↦ tendsto_add_const_of_sub_zero (he₂_lim x hx t ht)⟩
  · subst hθ
    obtain ⟨_, he₁_z, he₂_z, _, _⟩ := hyperbolic_nnwr_two_iter_convergence ha hab hτ herr
    exact ⟨fun k hk x hx t ht ↦ sub_eq_zero.mp (he₁_z k hk x hx t ht),
      fun k hk x hx t ht ↦ sub_eq_zero.mp (he₂_z k hk x hx t ht)⟩

/-! ### 4. Neutral Full-Domain Model and Error-Reduction Witnesses -/

/-- Non-vacuous classical existence for the inhomogeneous neutral delay model problem
`IsNeutralDelayModelSol` with `u x t = (x + a) * (b - x) * bromwichOrder7Waveform 0 1 t` and
`0 < u 0 (T / 2)`. -/
theorem exists_nontrivial_neutralDelayModelSol {a b μ c r d τ T : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hT : 0 < T) :
    ∃ f u : ℝ → ℝ → ℝ,
      IsNeutralDelayModelSol a b μ c r d τ T f 0 0 0 u ∧ 0 < u 0 (T / 2) := by
  let w : ℝ → ℝ := bromwichOrder7Waveform 0 1
  let u : ℝ → ℝ → ℝ := fun x t ↦ (x + a) * (b - x) * w t
  let f : ℝ → ℝ → ℝ := neutralDelayOp μ c r d τ u
  have hw_cd : ContDiff ℝ 5 w := contDiff_bromwichOrder7Waveform neg_half_lt_one
  refine ⟨f, u, (isNeutralDelayModelSol_iff a b μ c r d τ T f 0 0 0 u).mpr
    ⟨(contDiff_quadBromwich a b).continuous.continuousOn,
      fun _ _ _ _ ↦ ((hw_cd.differentiable (by norm_num)).differentiableAt).const_mul _,
      ?_, ?_, fun _ _ _ _ ↦ rfl, ?_, fun t _ ↦ by simp [u],
      fun t _ ↦ by simp [u]⟩, ?_⟩
  · exact fun t _ ↦
      (by fun_prop : DifferentiableOn ℝ (fun y : ℝ ↦ (y + a) * (b - y) * w t) (Ioo (-a) b))
  · intro x _ t _
    have hderiv_eq : (fun y : ℝ ↦ deriv (fun z ↦ u z t) y) =
        fun y : ℝ ↦ (1 * (b - y) + (y + a) * (-1)) * w t := by
      ext y
      have hd : HasDerivAt (fun z : ℝ ↦ (z + a) * (b - z) * w t)
          ((1 * (b - y) + (y + a) * (-1)) * w t) y := by
        simpa using ((((hasDerivAt_id' y).add_const a).mul
          ((hasDerivAt_const y b).sub (hasDerivAt_id' y))).mul_const (w t))
      exact hd.deriv
    change DifferentiableAt ℝ (fun y : ℝ ↦ deriv (fun z ↦ u z t) y) x
    rw [hderiv_eq]
    exact (by fun_prop :
      Differentiable ℝ (fun y : ℝ ↦ (1 * (b - y) + (y + a) * (-1)) * w t)).differentiableAt
  · intro x _ t ht
    change (x + a) * (b - x) * w t = 0
    have hw0 : w t = 0 := bromwichOrder7Waveform_eq_zero_of_nonpos neg_half_lt_one ht.2
    rw [hw0, mul_zero]
  · change (0 + a) * (b - 0) * w (T / 2) > 0
    have hw_pos : 0 < w (T / 2) := bromwichOrder7Waveform_pos neg_half_lt_one (half_pos hT)
    positivity

/-- Non-vacuity witness for `neutral_dnwr_error_reduction` with `0 < u 0 (T / 2)` and
`0 < h 0 (T / 2)`. -/
theorem exists_nontrivial_neutral_dnwr_error_reduction {a b μ c r d τ T θ : ℝ}
    (ha : 0 < a) (hab : a = b) (hμ : 0 < μ) (hτ : 0 < τ) (hT : 0 < T) :
    ∃ (f u : ℝ → ℝ → ℝ) (h : ℕ → ℝ → ℝ) (u₁ u₂ : ℕ → ℝ → ℝ → ℝ),
      IsNeutralDelayModelSol a b μ c r d τ T f 0 0 0 u ∧
      IsNeutralDNWRSeq a b μ c r d τ T θ h
        (fun k x t ↦ u₁ k x t - u x t) (fun k x t ↦ u₂ k x t - u x t) ∧
      0 < u 0 (T / 2) ∧ 0 < h 0 (T / 2) ∧
      (0 < θ → θ < 1 → θ ≠ 1 / 2 →
        (∀ x ∈ Icc (-a) 0, ∀ t ∈ Ico (-τ) T, Tendsto (fun k ↦ u₁ k x t) atTop (𝓝 (u x t))) ∧
        (∀ x ∈ Icc 0 b, ∀ t ∈ Ico (-τ) T, Tendsto (fun k ↦ u₂ k x t) atTop (𝓝 (u x t)))) ∧
      (θ = 1 / 2 →
        (∀ k ≥ 2, ∀ x ∈ Icc (-a) 0, ∀ t ∈ Ico (-τ) T, u₁ k x t = u x t) ∧
        (∀ k ≥ 2, ∀ x ∈ Icc 0 b, ∀ t ∈ Ico (-τ) T, u₂ k x t = u x t)) := by
  have hb : 0 < b := hab ▸ ha
  obtain ⟨f, u, hu, hu_pos⟩ :=
    exists_nontrivial_neutralDelayModelSol (μ := μ) (c := c) (r := r) (d := d) (τ := τ) ha hb hT
  obtain ⟨h, e₁, e₂, hseq, _, hh_pos⟩ := exists_nontrivial_neutral_dnwr_seq θ ha hab hμ hτ hT
  let u₁ : ℕ → ℝ → ℝ → ℝ := fun k x t ↦ u x t + e₁ k x t
  let u₂ : ℕ → ℝ → ℝ → ℝ := fun k x t ↦ u x t + e₂ k x t
  have herr : IsNeutralDNWRSeq a b μ c r d τ T θ h
      (fun k x t ↦ u₁ k x t - u x t) (fun k x t ↦ u₂ k x t - u x t) := by
    simpa [u₁, u₂] using hseq
  obtain ⟨_, hlin, htwo⟩ := neutral_dnwr_error_reduction ha hab hτ hu hu herr
  exact ⟨f, u, h, u₁, u₂, hu, herr, hu_pos, hh_pos, hlin, htwo⟩

/-- Non-vacuity witness for `neutral_nnwr_error_reduction` with `0 < u 0 (T / 2)` and
`0 < h 0 (T / 2)`. -/
theorem exists_nontrivial_neutral_nnwr_error_reduction {a b μ c r d τ T θ : ℝ}
    (ha : 0 < a) (hab : a = b) (hμ : 0 < μ) (hτ : 0 < τ) (hT : 0 < T) :
    ∃ (f u : ℝ → ℝ → ℝ) (h : ℕ → ℝ → ℝ) (u₁ u₂ φ₁ φ₂ : ℕ → ℝ → ℝ → ℝ),
      IsNeutralDelayModelSol a b μ c r d τ T f 0 0 0 u ∧
      IsNeutralNNWRSeq a b μ c r d τ T θ h
        (fun k x t ↦ u₁ k x t - u x t) (fun k x t ↦ u₂ k x t - u x t) φ₁ φ₂ ∧
      0 < u 0 (T / 2) ∧ 0 < h 0 (T / 2) ∧
      (0 < θ → θ < 1 / 2 → θ ≠ 1 / 4 →
        (∀ x ∈ Icc (-a) 0, ∀ t ∈ Ico (-τ) T, Tendsto (fun k ↦ u₁ k x t) atTop (𝓝 (u x t))) ∧
        (∀ x ∈ Icc 0 b, ∀ t ∈ Ico (-τ) T, Tendsto (fun k ↦ u₂ k x t) atTop (𝓝 (u x t)))) ∧
      (θ = 1 / 4 →
        (∀ k ≥ 2, ∀ x ∈ Icc (-a) 0, ∀ t ∈ Ico (-τ) T, u₁ k x t = u x t) ∧
        (∀ k ≥ 2, ∀ x ∈ Icc 0 b, ∀ t ∈ Ico (-τ) T, u₂ k x t = u x t)) := by
  have hb : 0 < b := hab ▸ ha
  obtain ⟨f, u, hu, hu_pos⟩ :=
    exists_nontrivial_neutralDelayModelSol (μ := μ) (c := c) (r := r) (d := d) (τ := τ) ha hb hT
  obtain ⟨h, e₁, e₂, φ₁, φ₂, hseq, _, hh_pos⟩ :=
    exists_nontrivial_neutral_nnwr_seq θ ha hab hμ hτ hT
  let u₁ : ℕ → ℝ → ℝ → ℝ := fun k x t ↦ u x t + e₁ k x t
  let u₂ : ℕ → ℝ → ℝ → ℝ := fun k x t ↦ u x t + e₂ k x t
  have herr : IsNeutralNNWRSeq a b μ c r d τ T θ h
      (fun k x t ↦ u₁ k x t - u x t) (fun k x t ↦ u₂ k x t - u x t) φ₁ φ₂ := by
    simpa [u₁, u₂] using hseq
  obtain ⟨_, hlin, htwo⟩ := neutral_nnwr_error_reduction ha hab hτ hu hu herr
  exact ⟨f, u, h, u₁, u₂, φ₁, φ₂, hu, herr, hu_pos, hh_pos, hlin, htwo⟩

end Papers.arxiv_2408_11171
