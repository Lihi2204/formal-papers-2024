module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengmeng Gao, Dun Zhou, "Dynamics of a
   class of time-period strongly 2-cooperative system: Integer-valued Lyapunov function and
   embedding property of limit sets", arXiv:2401.08137, https://arxiv.org/abs/2401.08137, DOI:
   https://doi.org/10.1016/j.jde.2025.01.004. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08137.GlobalSignVariation
public import Papers.arxiv_2401_08137.NonautPeriodicFlow

import Mathlib.Topology.Algebra.Order.Floor

/-!
# Limit-Set Orbit-Closure Constancy and Separation Neighborhoods

This module formalizes Propositions `\ref{prop1}` and `\ref{prop2}` together with the separation
preparation Lemma `\ref{large-x,y}` from Section 4 of Gao–Zhou (`arXiv:2401.08137`, `main.tex`
L893–907, L925–1138) under standard Lean axioms, in both sign-parameterized (`simpleSign Δ`,
`Δ ∈ {1, -1}`) and reduced negative cyclic feedback (`Δ = -1`) forms:

1. **Interval and forward-ray difference monotonicity**:
   `sigmaMinWith_sub_antitoneOn_Ioo`, `cor3_2_forward_Ioi`, and
   `const_sigmaWith_of_asymptotic_eq` extend Corollary 3.2 to open intervals `(a, b)`, forward
   rays `(a, ∞)`, and asymptotic endpoint equality.
2. **Discrete limit-set and cutoff-flow helpers**:
   `closure_fullOrbit_subset_omegaLimit`, `omegaLimit_subset_omegaLimit`,
   `alphaLimit_subset_omegaLimit`, `eventually_zpow_neg_mem_of_alphaLimit_subset_open`, and
   `nonautFlow_iterate_sol_on_Ioi`.
3. **Orbit-closure sign-variation constancy**
   (`prop4_3_orbitClosure_with`, `prop4_3_orbitClosure`):
   for `xTilde ∈ ω^P(x₀)` and distinct `x, y ∈ closure (fullOrbit P xTilde)`, the difference
   trajectory stays in `lambdaSetWith (simpleSign Δ)` with constant `sigmaWith` on all of `ℝ`.
4. **Non-`α`-recurrent constancy**
   (`prop4_4_nonAlphaRecurrent_with`, `prop4_4_nonAlphaRecurrent`):
   for distinct `x, y ∈ ω^P(x₀)` with `x ∉ alphaLimit P x ∨ y ∉ alphaLimit P y`, the difference
   trajectory stays in `lambdaSetWith (simpleSign Δ)` with constant `sigmaWith` on all of `ℝ`
   (the proof holds for arbitrary `x₀` without assuming `x₀ ∉ ω^P(x₀)`).
5. **Uniform separation neighborhoods (`lemma4_6_large_xy_with`, `lemma4_6_large_xy`)**:
   for `x, y ∈ ω^P(x₀)` with `x ∉ ω^P(y)`, `y ∉ ω^P(x)`, and
   `x - y ∈ lambdaSetWith (simpleSign Δ)`, open neighborhoods `U ∋ x` and `V ∋ y` and `N : ℕ`
   control `sigmaMinWith` across `U × ω^P(y)`, `ω^P(x) × V`, and `U × V` (without requiring
   `x ∈ ω^P(x)` or `y ∈ ω^P(y)`).

## Source correspondence

Corresponds to `main.tex` (Section 4.1, L893–907, L925–1138):
`\label{prop1}`, `\label{prop2}`, and `\label{large-x,y}`.
-/

public section

namespace Papers.arxiv_2401_08137

open Filter Function Metric Set Topology
open scoped NNReal

/-! ### Part 1: Negation Symmetry and Difference Monotonicity on Intervals and Forward Rays -/

section DifferenceMonotonicity

private lemma continuousOn_avgJacobian_Ioo {n : ℕ} {Ω : Set (Fin n → ℝ)}
    {f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)} (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω)
    (hf_c1 : ContDiffOn ℝ 1 (Function.uncurry f) (Set.univ ×ˢ Ω))
    {a b : ℝ} {u v : ℝ → Fin n → ℝ}
    (hu_cont : ContinuousOn u (Set.Ioo a b)) (hv_cont : ContinuousOn v (Set.Ioo a b))
    (hu_mem : ∀ t ∈ Set.Ioo a b, u t ∈ Ω) (hv_mem : ∀ t ∈ Set.Ioo a b, v t ∈ Ω) :
    ContinuousOn (avgJacobian f u v) (Set.Ioo a b) := by
  intro t₀ ht₀
  let d : ℝ := min (t₀ - a) (b - t₀) / 2
  have hd_pos : 0 < d := half_pos (lt_min (sub_pos.mpr ht₀.1) (sub_pos.mpr ht₀.2))
  have hd_left : 2 * d ≤ t₀ - a := by dsimp [d]; linarith [min_le_left (t₀ - a) (b - t₀)]
  have hd_right : 2 * d ≤ b - t₀ := by dsimp [d]; linarith [min_le_right (t₀ - a) (b - t₀)]
  have hIcc_sub : Set.Icc (t₀ - d) (t₀ + d) ⊆ Set.Ioo a b := fun s hs ↦
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  let clamp : ℝ → ℝ := fun s ↦ max (t₀ - d) (min (t₀ + d) s)
  have hclamp_cont : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
  have hclamp_mem : ∀ s : ℝ, clamp s ∈ Set.Ioo a b := fun s ↦
    hIcc_sub ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  let u' : ℝ → Fin n → ℝ := fun s ↦ u (clamp s)
  let v' : ℝ → Fin n → ℝ := fun s ↦ v (clamp s)
  have hA'_cont : Continuous (avgJacobian f u' v') :=
    continuous_avgJacobian hΩ_open hΩ_conv hf_c1
      (hu_cont.comp_continuous hclamp_cont hclamp_mem)
      (hv_cont.comp_continuous hclamp_cont hclamp_mem)
      (fun s ↦ hu_mem (clamp s) (hclamp_mem s)) (fun s ↦ hv_mem (clamp s) (hclamp_mem s))
  have hev : avgJacobian f u' v' =ᶠ[𝓝 t₀] avgJacobian f u v := by
    filter_upwards [Ioo_mem_nhds (by linarith : t₀ - d < t₀) (by linarith : t₀ < t₀ + d)]
      with s hs
    have hcs : clamp s = s := by dsimp [clamp]; rw [min_eq_right hs.2.le, max_eq_right hs.1.le]
    ext i j; simp only [avgJacobian_apply, u', v', hcs]
  exact (hA'_cont.continuousAt.congr hev).continuousWithinAt

variable {n : ℕ} [NeZero n]

/-- Negation invariance of `sigmaMinWith`. -/
theorem sigmaMinWith_neg (δ : Fin n → ℝ) (x : Fin n → ℝ) :
    sigmaMinWith δ (-x) = sigmaMinWith δ x := by
  rw [sigmaMinWith_def, sigmaMinWith_def]
  congr 1; ext m
  refine exists_congr fun r ↦ and_congr_right fun _ ↦ ⟨fun h y hy ↦ ?_, fun h y hy ↦ ?_⟩
  · have hny : -y ∈ Metric.ball (-x) r ∩ lambdaSetWith δ :=
      ⟨by rw [Metric.mem_ball, dist_neg_neg]; exact hy.1, (mem_lambdaSetWith_neg_iff δ).mpr hy.2⟩
    simpa only [sigmaWith_neg] using h (-y) hny
  · have hny : -y ∈ Metric.ball x r ∩ lambdaSetWith δ :=
      ⟨by rw [Metric.mem_ball, ← dist_neg_neg (-y) x, neg_neg]; exact hy.1,
       (mem_lambdaSetWith_neg_iff δ).mpr hy.2⟩
    simpa only [sigmaWith_neg] using h (-y) hny

/-- Negation invariance of `sigmaMaxWith`. -/
theorem sigmaMaxWith_neg (δ : Fin n → ℝ) (x : Fin n → ℝ) :
    sigmaMaxWith δ (-x) = sigmaMaxWith δ x := by
  rw [sigmaMaxWith_def, sigmaMaxWith_def]
  congr 1; ext M
  refine exists_congr fun r ↦ and_congr_right fun _ ↦ ⟨fun h y hy ↦ ?_, fun h y hy ↦ ?_⟩
  · have hny : -y ∈ Metric.ball (-x) r ∩ lambdaSetWith δ :=
      ⟨by rw [Metric.mem_ball, dist_neg_neg]; exact hy.1, (mem_lambdaSetWith_neg_iff δ).mpr hy.2⟩
    simpa only [sigmaWith_neg] using h (-y) hny
  · have hny : -y ∈ Metric.ball x r ∩ lambdaSetWith δ :=
      ⟨by rw [Metric.mem_ball, ← dist_neg_neg (-y) x, neg_neg]; exact hy.1,
       (mem_lambdaSetWith_neg_iff δ).mpr hy.2⟩
    simpa only [sigmaWith_neg] using h (-y) hny

/-- Finite-interval nonlinear difference sign-variation monotonicity on `Set.Ioo a b` for any
reduced cyclic feedback field `IsSimpleCyclicFeedbackField Ω T Δ f`. -/
theorem sigmaMinWith_sub_antitoneOn_Ioo {Ω : Set (Fin n → ℝ)} {T Δ : ℝ}
    {f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)} (hf : IsSimpleCyclicFeedbackField Ω T Δ f)
    {a b : ℝ} {u v : ℝ → Fin n → ℝ}
    (hu_mem : ∀ t ∈ Set.Ioo a b, u t ∈ Ω) (hv_mem : ∀ t ∈ Set.Ioo a b, v t ∈ Ω)
    (hu_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt u (f t (u t)) t)
    (hv_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt v (f t (v t)) t)
    (huv_ne : ∃ s ∈ Set.Ioo a b, u s ≠ v s) :
    let δ := simpleSign Δ
    {t ∈ Set.Ioo a b | u t - v t ∉ lambdaSetWith δ}.Finite ∧
    (∀ ⦃t₁ t₂ : ℝ⦄, t₁ ∈ Set.Ioo a b → t₂ ∈ Set.Ioo a b → t₁ ≤ t₂ →
      sigmaMinWith δ (u t₂ - v t₂) ≤ sigmaMinWith δ (u t₁ - v t₁) ∧
      sigmaMaxWith δ (u t₂ - v t₂) ≤ sigmaMaxWith δ (u t₁ - v t₁)) ∧
    ∀ t₀ ∈ Set.Ioo a b, ∃ r > 0, Set.Ioo (t₀ - r) (t₀ + r) ⊆ Set.Ioo a b ∧
      (∀ t ∈ Set.Ioo t₀ (t₀ + r),
        u t - v t ∈ lambdaSetWith δ ∧
        sigmaWith δ (u t - v t) = sigmaMinWith δ (u t₀ - v t₀)) ∧
      (∀ t ∈ Set.Ioo (t₀ - r) t₀,
        u t - v t ∈ lambdaSetWith δ ∧
        sigmaWith δ (u t - v t) = sigmaMaxWith δ (u t₀ - v t₀)) ∧
      (u t₀ - v t₀ ∉ lambdaSetWith δ →
        sigmaMinWith δ (u t₀ - v t₀) < sigmaMaxWith δ (u t₀ - v t₀)) := by
  intro δ
  rcases isCyclicFeedbackField_iff.mp (isSimpleCyclicFeedbackField_iff.mp hf).2 with
    ⟨_, hΩ_open, hΩ_conv, _, hδ, hf_c1, _, _, _, _⟩
  have hu_cont : ContinuousOn u (Set.Ioo a b) :=
    fun t ht ↦ (hu_deriv t ht).continuousAt.continuousWithinAt
  have hv_cont : ContinuousOn v (Set.Ioo a b) :=
    fun t ht ↦ (hv_deriv t ht).continuousAt.continuousWithinAt
  let z : ℝ → Fin n → ℝ := fun t ↦ u t - v t
  let A : ℝ → Matrix (Fin n) (Fin n) ℝ := avgJacobian f u v
  have hA_cont : ContinuousOn A (Set.Ioo a b) :=
    continuousOn_avgJacobian_Ioo hΩ_open hΩ_conv hf_c1 hu_cont hv_cont hu_mem hv_mem
  have hA_strong : ∀ t ∈ Set.Ioo a b, IsStronglyTwoPositiveWith δ (A t) := fun t ht ↦ by
    refine (isStronglyTwoPositiveWith_def δ (A t)).mpr (Or.inl ?_)
    refine isStrictPrevTwoPositiveWith_iff.mpr ⟨isTwoPositiveWith_iff.mpr ⟨?_, ?_, ?_⟩, ?_⟩
    · exact fun i j hij hp hnx ↦
        avgJacobian_zero_of_nonadj hf t (hu_mem t ht) (hv_mem t ht) hij hp hnx
    · exact fun i ↦ (avgJacobian_prev_sign_pos hf t (hu_mem t ht) (hv_mem t ht) i).le
    · exact fun i ↦ avgJacobian_next_sign_nonneg hf t (hu_mem t ht) (hv_mem t ht) i
    · exact fun i ↦ avgJacobian_prev_sign_pos hf t (hu_mem t ht) (hv_mem t ht) i
  have hz_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt z ((A t).mulVec (z t)) t := fun t ht ↦
    hasDerivAt_sub_eq_avgJacobian_mulVec hΩ_open hΩ_conv hf_c1 t (hu_mem t ht) (hv_mem t ht)
      (hu_deriv t ht) (hv_deriv t ht)
  obtain ⟨s₀, hs₀, huvs₀⟩ := huv_ne
  exact prop3_3_forward_Ioo hδ hA_cont isOpen_Ioo subset_closure hA_strong
    (hu_cont.sub hv_cont) hz_deriv ⟨s₀, hs₀, sub_ne_zero.mpr huvs₀⟩

/-- Forward-ray nonlinear difference sign-variation monotonicity and stabilization on `Set.Ioi a`
for two distinct solutions of `IsSimpleCyclicFeedbackField Ω T Δ f` staying in `Ω`. -/
theorem cor3_2_forward_Ioi {Ω : Set (Fin n → ℝ)} {T Δ : ℝ}
    {f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)} (hf : IsSimpleCyclicFeedbackField Ω T Δ f)
    {a : ℝ} {u v : ℝ → Fin n → ℝ}
    (hu_mem : ∀ t ∈ Set.Ioi a, u t ∈ Ω) (hv_mem : ∀ t ∈ Set.Ioi a, v t ∈ Ω)
    (hu_deriv : ∀ t ∈ Set.Ioi a, HasDerivAt u (f t (u t)) t)
    (hv_deriv : ∀ t ∈ Set.Ioi a, HasDerivAt v (f t (v t)) t)
    (huv_ne : ∃ s ∈ Set.Ioi a, u s ≠ v s) :
    let δ := simpleSign Δ
    {t ∈ Set.Ioi a | u t - v t ∉ lambdaSetWith δ}.Finite ∧
    (∀ ⦃t₁ t₂ : ℝ⦄, t₁ ∈ Set.Ioi a → t₂ ∈ Set.Ioi a → t₁ ≤ t₂ →
      sigmaMinWith δ (u t₂ - v t₂) ≤ sigmaMinWith δ (u t₁ - v t₁) ∧
      sigmaMaxWith δ (u t₂ - v t₂) ≤ sigmaMaxWith δ (u t₁ - v t₁)) ∧
    ∃ S > a, ∃ C : ℕ, ∀ t ≥ S,
      u t - v t ∈ lambdaSetWith δ ∧ sigmaWith δ (u t - v t) = C := by
  intro δ
  obtain ⟨s₀, hs₀, huvs₀⟩ := huv_ne
  let z : ℝ → Fin n → ℝ := fun t ↦ u t - v t
  have hz_cont : ContinuousOn z (Set.Ioi a) := fun t ht ↦
    ((hu_deriv t ht).sub (hv_deriv t ht)).continuousAt.continuousWithinAt
  have hIoo : ∀ b : ℝ, s₀ < b →
      {t ∈ Set.Ioo a b | z t ∉ lambdaSetWith δ}.Finite ∧
      (∀ ⦃t₁ t₂ : ℝ⦄, t₁ ∈ Set.Ioo a b → t₂ ∈ Set.Ioo a b → t₁ ≤ t₂ →
        sigmaMinWith δ (z t₂) ≤ sigmaMinWith δ (z t₁) ∧
        sigmaMaxWith δ (z t₂) ≤ sigmaMaxWith δ (z t₁)) ∧
      ∀ t₀ ∈ Set.Ioo a b, ∃ r > 0, Set.Ioo (t₀ - r) (t₀ + r) ⊆ Set.Ioo a b ∧
        (∀ t ∈ Set.Ioo t₀ (t₀ + r),
          z t ∈ lambdaSetWith δ ∧ sigmaWith δ (z t) = sigmaMinWith δ (z t₀)) ∧
        (∀ t ∈ Set.Ioo (t₀ - r) t₀,
          z t ∈ lambdaSetWith δ ∧ sigmaWith δ (z t) = sigmaMaxWith δ (z t₀)) ∧
        (z t₀ ∉ lambdaSetWith δ → sigmaMinWith δ (z t₀) < sigmaMaxWith δ (z t₀)) := fun b hb ↦
    sigmaMinWith_sub_antitoneOn_Ioo hf (fun t ht ↦ hu_mem t ht.1) (fun t ht ↦ hv_mem t ht.1)
      (fun t ht ↦ hu_deriv t ht.1) (fun t ht ↦ hv_deriv t ht.1) ⟨s₀, ⟨hs₀, hb⟩, huvs₀⟩
  have hanti : ∀ ⦃t₁ t₂ : ℝ⦄, t₁ ∈ Set.Ioi a → t₂ ∈ Set.Ioi a → t₁ ≤ t₂ →
      sigmaMinWith δ (z t₂) ≤ sigmaMinWith δ (z t₁) ∧
      sigmaMaxWith δ (z t₂) ≤ sigmaMaxWith δ (z t₁) := fun t₁ t₂ ht₁ ht₂ hle ↦ by
    let b := max t₂ s₀ + 1
    exact (hIoo b (by dsimp [b]; linarith [le_max_right t₂ s₀])).2.1
      ⟨ht₁, by dsimp [b]; linarith [le_max_left t₂ s₀]⟩
      ⟨ht₂, by dsimp [b]; linarith [le_max_left t₂ s₀]⟩ hle
  let B : Set ℝ := {t ∈ Set.Ioi a | z t ∉ lambdaSetWith δ}
  have hB_fin : B.Finite := by
    have hstrict : ∀ ⦃u₁ u₂ : ℝ⦄, u₁ ∈ B → u₂ ∈ B → u₁ < u₂ →
        sigmaMaxWith δ (z u₂) < sigmaMaxWith δ (z u₁) := fun u₁ u₂ hu₁ _ hlt ↦ by
      let b := max u₂ s₀ + 1
      have hb : s₀ < b := by dsimp [b]; linarith [le_max_right u₂ s₀]
      have hu₁_b : u₁ ∈ Set.Ioo a b := ⟨hu₁.1, by dsimp [b]; linarith [le_max_left u₂ s₀]⟩
      obtain ⟨r₁, hr₁, _, hright₁, _, hlt₁⟩ := (hIoo b hb).2.2 u₁ hu₁_b
      let u_mid := min ((u₁ + u₂) / 2) (u₁ + r₁ / 2)
      have hu_mid_r₁ : u_mid ∈ Set.Ioo u₁ (u₁ + r₁) :=
        ⟨lt_min (by linarith) (by linarith), (min_le_right _ _).trans_lt (by linarith)⟩
      have hu_mid_Ioi : u_mid ∈ Set.Ioi a := hu₁.1.trans hu_mid_r₁.1
      have hu₂_Ioi : u₂ ∈ Set.Ioi a := hu₁.1.trans hlt
      have hu_mid_lam : z u_mid ∈ lambdaSetWith δ := (hright₁ u_mid hu_mid_r₁).1
      have h1 : sigmaMaxWith δ (z u₂) ≤ sigmaMaxWith δ (z u_mid) :=
        (hanti hu_mid_Ioi hu₂_Ioi ((min_le_left _ _).trans (by linarith))).2
      have h2 : sigmaMaxWith δ (z u_mid) = sigmaMinWith δ (z u_mid) := by
        rw [sigmaMaxWith_eq_sigmaWith_of_mem_lambdaSetWith hu_mid_lam,
          sigmaMinWith_eq_sigmaWith_of_mem_lambdaSetWith hu_mid_lam]
      have h3 : sigmaMinWith δ (z u_mid) ≤ sigmaMinWith δ (z u₁) :=
        (hanti hu₁.1 hu_mid_Ioi hu_mid_r₁.1.le).1
      have h4 : sigmaMinWith δ (z u₁) < sigmaMaxWith δ (z u₁) := hlt₁ hu₁.2
      omega
    have hinj : InjOn (fun t ↦ sigmaMaxWith δ (z t)) B := fun u₁ hu₁ u₂ hu₂ heq ↦ by
      rcases lt_trichotomy u₁ u₂ with h | rfl | h
      · exact absurd heq (hstrict hu₁ hu₂ h).ne'
      · rfl
      · exact absurd heq.symm (hstrict hu₂ hu₁ h).ne'
    have himg : ((fun t ↦ sigmaMaxWith δ (z t)) '' B).Finite :=
      (Set.finite_le_nat n).subset (by rintro _ ⟨t, _, rfl⟩; exact sigmaMaxWith_le_n δ (z t))
    exact himg.of_finite_image hinj
  obtain ⟨M, hM⟩ := hB_fin.bddAbove
  let M₀ := max a M
  let S := M₀ + 1
  have hS_gt : a < S := by dsimp [S, M₀]; linarith [le_max_left a M]
  have hlam : ∀ s > M₀, z s ∈ lambdaSetWith δ := fun s hs ↦ by
    have hs_a : a < s := (le_max_left a M).trans_lt hs
    by_contra hnot
    have hle : s ≤ M := hM ⟨hs_a, hnot⟩
    linarith [le_max_right a M]
  refine ⟨hB_fin, hanti, S, hS_gt, sigmaWith δ (z S),
    fun t ht ↦ ⟨hlam t (by dsimp [S] at ht; linarith), ?_⟩⟩
  exact locally_constant_sigmaWith_Ioo (a := M₀) (b := t + 1)
    (hz_cont.mono fun s hs ↦ (le_max_left a M).trans_lt hs.1) Subset.rfl
    (fun s hs ↦ hlam s hs.1) ⟨by dsimp [S] at ht; linarith, by linarith⟩
    ⟨by dsimp [S]; linarith, by linarith⟩

/-- If two distinct global solutions `u, v` in `Ω` stabilize to the same value `C` at `+∞` and
`-∞`, then `u t - v t ∈ lambdaSetWith (simpleSign Δ)` and
`sigmaWith (simpleSign Δ) (u t - v t) = C` for all `t : ℝ`. -/
theorem const_sigmaWith_of_asymptotic_eq {Ω : Set (Fin n → ℝ)} {T Δ : ℝ}
    {f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)} (hf : IsSimpleCyclicFeedbackField Ω T Δ f)
    {u v : ℝ → Fin n → ℝ} (hu_mem : ∀ t : ℝ, u t ∈ Ω) (hv_mem : ∀ t : ℝ, v t ∈ Ω)
    (hu_deriv : ∀ t : ℝ, HasDerivAt u (f t (u t)) t)
    (hv_deriv : ∀ t : ℝ, HasDerivAt v (f t (v t)) t)
    (huv_ne : u ≠ v) {t₀ : ℝ} {C : ℕ}
    (hpos : ∀ t ≥ t₀, u t - v t ∈ lambdaSetWith (simpleSign Δ) ∧
      sigmaWith (simpleSign Δ) (u t - v t) = C)
    (hneg : ∀ t ≤ -t₀, u t - v t ∈ lambdaSetWith (simpleSign Δ) ∧
      sigmaWith (simpleSign Δ) (u t - v t) = C) :
    ∀ t : ℝ, u t - v t ∈ lambdaSetWith (simpleSign Δ) ∧
      sigmaWith (simpleSign Δ) (u t - v t) = C := by
  let δ : Fin n → ℝ := simpleSign Δ
  obtain ⟨s₀, hs₀⟩ := Function.ne_iff.mp huv_ne
  intro t
  let R := max (max |t| |t₀|) |s₀| + 1
  have ht_le : |t| < R := by
    dsimp [R]; linarith [le_max_left |t| |t₀|, le_max_left (max |t| |t₀|) |s₀|]
  have ht₀_le : |t₀| < R := by
    dsimp [R]; linarith [le_max_right |t| |t₀|, le_max_left (max |t| |t₀|) |s₀|]
  have hs₀_le : |s₀| < R := by dsimp [R]; linarith [le_max_right (max |t| |t₀|) |s₀|]
  have hIoo := sigmaMinWith_sub_antitoneOn_Ioo hf (a := -(R + 1)) (b := R + 1)
    (fun s _ ↦ hu_mem s) (fun s _ ↦ hv_mem s) (fun s _ ↦ hu_deriv s) (fun s _ ↦ hv_deriv s)
    ⟨s₀, ⟨by linarith [(abs_lt.mp hs₀_le).1], by linarith [(abs_lt.mp hs₀_le).2]⟩, hs₀⟩
  obtain ⟨hR_lam, hR_eq⟩ := hpos R (by linarith [le_abs_self t₀])
  obtain ⟨hnR_lam, hnR_eq⟩ := hneg (-R) (by linarith [le_abs_self t₀])
  have ht_in : t ∈ Set.Ioo (-(R + 1)) (R + 1) :=
    ⟨by linarith [(abs_lt.mp ht_le).1], by linarith [(abs_lt.mp ht_le).2]⟩
  have hR_in : R ∈ Set.Ioo (-(R + 1)) (R + 1) := ⟨by linarith [abs_nonneg s₀], by linarith⟩
  have hnR_in : -R ∈ Set.Ioo (-(R + 1)) (R + 1) := ⟨by linarith, by linarith [abs_nonneg s₀]⟩
  have hmin_ge : C ≤ sigmaMinWith δ (u t - v t) := by
    have h1 := (hIoo.2.1 ht_in hR_in (abs_lt.mp ht_le).2.le).1
    rwa [sigmaMinWith_eq_sigmaWith_of_mem_lambdaSetWith hR_lam, hR_eq] at h1
  have hmax_le : sigmaMaxWith δ (u t - v t) ≤ C := by
    have h2 := (hIoo.2.1 hnR_in ht_in (abs_lt.mp ht_le).1.le).2
    rwa [sigmaMaxWith_eq_sigmaWith_of_mem_lambdaSetWith hnR_lam, hnR_eq] at h2
  have hlam_t : u t - v t ∈ lambdaSetWith δ := by
    by_contra hnot
    have hlt' := (hIoo.2.2 t ht_in).choose_spec.2.2.2.2 hnot
    dsimp only [δ] at hmin_ge hmax_le hlt'
    omega
  have hmin_eq := sigmaMinWith_eq_sigmaWith_of_mem_lambdaSetWith hlam_t
  have hle_mm := sigmaMinWith_le_sigmaMaxWith δ (u t - v t)
  dsimp only [δ] at hmin_ge hmax_le hmin_eq hle_mm
  exact ⟨hlam_t, by omega⟩

end DifferenceMonotonicity

/-! ### Part 2: Discrete Limit-Set and Cutoff Poincaré Helpers -/

section LimitSetHelpers

/-- Every integer power `(P ^ m) y` of a point `y ∈ ω^P(x₀)` remains in `ω^P(x₀)`. -/
theorem zpow_mem_discreteOmegaLimit {X : Type*} [TopologicalSpace X]
    {P : X ≃ₜ X} {x₀ y : X} (hy : y ∈ Dynamics.discreteOmegaLimit ⇑P x₀) (m : ℤ) :
    (P ^ m) y ∈ Dynamics.discreteOmegaLimit ⇑P x₀ := by
  induction m using Int.induction_on with
  | zero => simpa only [homeomorph_zpow_zero_apply] using hy
  | succ k ih =>
    rw [add_comm (k : ℤ) 1, Dynamics.homeomorph_zpow_add_apply, zpow_one,
      ← image_discreteOmegaLimit_eq P x₀]
    exact ⟨(P ^ (k : ℤ)) y, ih, rfl⟩
  | pred k ih =>
    rw [show (-(k : ℤ) - 1) = (-1 : ℤ) + -(k : ℤ) by omega, Dynamics.homeomorph_zpow_add_apply,
      ← Dynamics.homeomorph_symm_zpow_apply P 1, zpow_one,
      ← symm_image_discreteOmegaLimit_eq P x₀]
    exact ⟨(P ^ (-(k : ℤ))) y, ih, rfl⟩

/-- If `xTilde ∈ ω^P(x₀)`, then `closure (fullOrbit P xTilde) ⊆ ω^P(x₀)`. -/
theorem closure_fullOrbit_subset_omegaLimit {X : Type*} [TopologicalSpace X]
    {P : X ≃ₜ X} {x₀ xTilde : X} (hx : xTilde ∈ Dynamics.discreteOmegaLimit ⇑P x₀) :
    closure (fullOrbit P xTilde) ⊆ Dynamics.discreteOmegaLimit ⇑P x₀ := by
  refine closure_minimal ?_ (Dynamics.isClosed_discreteOmegaLimit ⇑P x₀)
  intro y hy
  obtain ⟨m, rfl⟩ := mem_fullOrbit_iff.mp hy
  exact zpow_mem_discreteOmegaLimit hx m

/-- If `ω^P(x₀)` is compact and `x ∈ ω^P(x₀)`, then `ω^P(x) ⊆ ω^P(x₀)` is compact and nonempty. -/
theorem omegaLimit_subset_omegaLimit {X : Type*} [TopologicalSpace X]
    {P : X ≃ₜ X} {x₀ x : X}
    (hcomp : IsCompact (Dynamics.discreteOmegaLimit ⇑P x₀))
    (hx : x ∈ Dynamics.discreteOmegaLimit ⇑P x₀) :
    Dynamics.discreteOmegaLimit ⇑P x ⊆ Dynamics.discreteOmegaLimit ⇑P x₀ ∧
    IsCompact (Dynamics.discreteOmegaLimit ⇑P x) ∧
    (Dynamics.discreteOmegaLimit ⇑P x).Nonempty := by
  have hcl_sub : closure (Dynamics.forwardOrbit ⇑P x) ⊆ Dynamics.discreteOmegaLimit ⇑P x₀ := by
    refine (closure_mono ?_).trans (closure_fullOrbit_subset_omegaLimit hx)
    rw [fullOrbit_eq_forwardOrbit_union_backwardOrbit]; exact subset_union_left
  have hcl_comp : IsCompact (closure (Dynamics.forwardOrbit ⇑P x)) :=
    hcomp.of_isClosed_subset isClosed_closure hcl_sub
  exact ⟨(discreteOmegaLimit_subset_closure_forwardOrbit ⇑P x).trans hcl_sub,
    isCompact_discreteOmegaLimit_of_isCompact_closure hcl_comp,
    nonempty_discreteOmegaLimit_of_isCompact_closure hcl_comp⟩

/-- If `ω^P(x₀)` is compact and `x ∈ ω^P(x₀)`, then `alphaLimit P x ⊆ ω^P(x₀)` is compact and
nonempty. -/
theorem alphaLimit_subset_omegaLimit {X : Type*} [TopologicalSpace X]
    {P : X ≃ₜ X} {x₀ x : X}
    (hcomp : IsCompact (Dynamics.discreteOmegaLimit ⇑P x₀))
    (hx : x ∈ Dynamics.discreteOmegaLimit ⇑P x₀) :
    alphaLimit P x ⊆ Dynamics.discreteOmegaLimit ⇑P x₀ ∧
    IsCompact (alphaLimit P x) ∧
    (alphaLimit P x).Nonempty := by
  have hcl_sub : closure (backwardOrbit P x) ⊆ Dynamics.discreteOmegaLimit ⇑P x₀ := by
    refine (closure_mono ?_).trans (closure_fullOrbit_subset_omegaLimit hx)
    rw [fullOrbit_eq_forwardOrbit_union_backwardOrbit]; exact subset_union_right
  have hcl_comp : IsCompact (closure (backwardOrbit P x)) :=
    hcomp.of_isClosed_subset isClosed_closure hcl_sub
  exact ⟨(alphaLimit_subset_closure_backwardOrbit P x).trans hcl_sub,
    isCompact_alphaLimit_of_isCompact_closure hcl_comp,
    nonempty_alphaLimit_of_isCompact_closure hcl_comp⟩

/-- If `ω^P(x₀)` is compact, `x ∈ ω^P(x₀)`, and `W` is an open neighborhood of `alphaLimit P x`,
then `(P ^ (-(m : ℤ))) x ∈ W` for all sufficiently large `m : ℕ`. -/
theorem eventually_zpow_neg_mem_of_alphaLimit_subset_open {X : Type*} [TopologicalSpace X]
    {P : X ≃ₜ X} {x₀ x : X} {W : Set X}
    (hcomp : IsCompact (Dynamics.discreteOmegaLimit ⇑P x₀))
    (hx : x ∈ Dynamics.discreteOmegaLimit ⇑P x₀)
    (hW_open : IsOpen W) (hsub : alphaLimit P x ⊆ W) :
    ∀ᶠ m : ℕ in Filter.atTop, (P ^ (-(m : ℤ))) x ∈ W := by
  by_contra hnot
  rw [Filter.eventually_atTop] at hnot; push Not at hnot
  have hcl_sub : closure (backwardOrbit P x) ⊆ Dynamics.discreteOmegaLimit ⇑P x₀ := by
    refine (closure_mono ?_).trans (closure_fullOrbit_subset_omegaLimit hx)
    rw [fullOrbit_eq_forwardOrbit_union_backwardOrbit]; exact subset_union_right
  have hcl_comp : IsCompact (closure (backwardOrbit P x)) :=
    hcomp.of_isClosed_subset isClosed_closure hcl_sub
  let tail : ℕ → Set X := fun N ↦ (fun m : ℕ ↦ (P ^ (-(m : ℤ))) x) '' Set.Ici N
  let F : ℕ → Set X := fun N ↦ closure (tail N) ∩ Wᶜ
  have htail_sub : ∀ N, closure (tail N) ⊆ closure (backwardOrbit P x) := fun N ↦ by
    refine closure_mono ?_; rintro _ ⟨m, -, rfl⟩; exact mem_backwardOrbit_iff_zpow.mpr ⟨m, rfl⟩
  have hF_closed : ∀ N, IsClosed (F N) := fun N ↦ isClosed_closure.inter hW_open.isClosed_compl
  have hF_comp : ∀ N, IsCompact (F N) := fun N ↦
    hcl_comp.of_isClosed_subset (hF_closed N) (inter_subset_left.trans (htail_sub N))
  have hF_ne : ∀ N, (F N).Nonempty := fun N ↦ by
    obtain ⟨m, hmN, hmW⟩ := hnot N
    exact ⟨(P ^ (-(m : ℤ))) x, subset_closure ⟨m, hmN, rfl⟩, hmW⟩
  have hF_dir : Directed (· ⊇ ·) F := fun N₁ N₂ ↦
    ⟨max N₁ N₂,
      inter_subset_inter_left _
        (closure_mono (image_mono (Ici_subset_Ici.mpr (le_max_left _ _)))),
      inter_subset_inter_left _
        (closure_mono (image_mono (Ici_subset_Ici.mpr (le_max_right _ _))))⟩
  obtain ⟨z, hz⟩ :=
    IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed F hF_dir hF_ne hF_comp
      hF_closed
  rw [Set.mem_iInter] at hz
  have hz_alpha : z ∈ alphaLimit P x := by
    rw [alphaLimit_eq_iInter_closure]; exact Set.mem_iInter.mpr fun N ↦ (hz N).1
  exact (hz 0).2 (hsub hz_alpha)

private lemma symm_iterate_iterate {X : Type*} [TopologicalSpace X] (P : X ≃ₜ X) (k : ℕ) (z : X) :
    (⇑P.symm)^[k] ((⇑P)^[k] z) = z := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih, P.symm_apply_apply]

private lemma not_periodic_of_notMem_alphaLimit {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] {P : X ≃ₜ X} {x : X} (hx : x ∉ alphaLimit P x)
    {k : ℕ} (hk : 1 ≤ k) : (⇑P)^[k] x ≠ x := by
  intro hfix
  have hsymm_fix : (⇑P.symm)^[k] x = x := by
    calc (⇑P.symm)^[k] x = (⇑P.symm)^[k] ((⇑P)^[k] x) := by rw [hfix]
      _ = x := symm_iterate_iterate P k x
  have hmul : ∀ j : ℕ, (⇑P.symm)^[k * j] x = x := fun j ↦ by
    induction j with
    | zero => rfl
    | succ j ih => rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ih, hsymm_fix]
  have hmono : StrictMono (fun j : ℕ ↦ k * j) := fun a b hab ↦
    Nat.mul_lt_mul_of_pos_left hab (by omega)
  have hmem : x ∈ Dynamics.discreteOmegaLimit ⇑P.symm x :=
    mem_discreteOmegaLimit_iff_exists_strictMono_tendsto.mpr
      ⟨fun j ↦ k * j, hmono, by simp_rw [hmul]; exact tendsto_const_nhds⟩
  rw [← alphaLimit_def] at hmem
  exact hx hmem

private lemma exists_open_nhds_sub_sigmaWith_eq {n : ℕ} [NeZero n] {δ : Fin n → ℝ}
    {Φ Ψ : (Fin n → ℝ) → (Fin n → ℝ)} (hΦ : Continuous Φ) (hΨ : Continuous Ψ)
    {x y : Fin n → ℝ} (hlam : Φ x - Ψ y ∈ lambdaSetWith δ) :
    ∃ U V : Set (Fin n → ℝ), IsOpen U ∧ x ∈ U ∧ IsOpen V ∧ y ∈ V ∧
      ∀ u ∈ U, ∀ v ∈ V,
        Φ u - Ψ v ∈ lambdaSetWith δ ∧ sigmaWith δ (Φ u - Ψ v) = sigmaWith δ (Φ x - Ψ y) := by
  obtain ⟨W, hW_open, hxyW, hW_sub, hW_const⟩ := locally_constant_sigmaWith_on_lambdaSetWith hlam
  have hcont : Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ Φ p.1 - Ψ p.2) :=
    (hΦ.comp continuous_fst).sub (hΨ.comp continuous_snd)
  obtain ⟨U, V, hU_open, hV_open, hxU, hyV, hprod⟩ :=
    isOpen_prod_iff.mp (hW_open.preimage hcont) x y hxyW
  refine ⟨U, V, hU_open, hxU, hV_open, hyV, fun u hu v hv ↦ ?_⟩
  have hmem : Φ u - Ψ v ∈ W := hprod (Set.mk_mem_prod hu hv)
  exact ⟨hW_sub hmem, hW_const _ hmem⟩

end LimitSetHelpers

/-! ### Parts 3–5: Cutoff Poincaré Flow, Propositions 4.3 & 4.4, and Lemma 4.6 -/

section CutoffSection4

variable {n : ℕ} {Ω : Set (Fin n → ℝ)} {T Δ ε : ℝ}
  {f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)} {L : ℝ≥0} {φ₀ : ℝ → Fin n → ℝ} {x₀ : Fin n → ℝ}

local notation "cutoffK" => closure (φ₀ '' Set.Ici (0 : ℝ))
local notation "cutoffG" => cutoffField Ω cutoffK ε f

/-- For any positive iterate `1 ≤ m₀` of `x₀` under the cutoff Poincaré homeomorphism `P`, the
trajectory `t ↦ nonautFlow g 0 t ((P^[m₀]) x₀)` equals `φ₀ (t + m₀ * T)`, stays in
`closure (φ₀ '' Ici 0) ⊆ Ω`, and solves `x'(t) = f t (x t)` on `Set.Ioi (-T)`. -/
theorem nonautFlow_iterate_sol_on_Ioi
    (hε : 0 < ε) (hT : 0 < T) (hcthick : Metric.cthickening ε cutoffK ⊆ Ω)
    (hg_per : ∀ t z, cutoffG (t + T) z = cutoffG t z)
    (hg_cont : ∀ z, Continuous (fun t ↦ cutoffG t z))
    (hg_lip : ∀ t, LipschitzWith L (cutoffG t))
    (hφ₀_init : φ₀ 0 = x₀) (hφ₀_cont : ContinuousOn φ₀ (Set.Ici 0))
    (hφ₀_deriv : ∀ t ∈ Set.Ioi 0, HasDerivAt φ₀ (f t (φ₀ t)) t)
    {m₀ : ℕ} (hm₀ : 1 ≤ m₀) {t : ℝ} (ht : t ∈ Set.Ioi (-T)) :
    let P := poincareHomeomorph cutoffG T hT hg_per hg_cont hg_lip
    nonautFlow cutoffG 0 t ((P^[m₀]) x₀) = φ₀ (t + (m₀ : ℝ) * T) ∧
    nonautFlow cutoffG 0 t ((P^[m₀]) x₀) ∈ cutoffK ∧
    nonautFlow cutoffG 0 t ((P^[m₀]) x₀) ∈ Ω ∧
    HasDerivAt (fun τ ↦ nonautFlow cutoffG 0 τ ((P^[m₀]) x₀))
      (f t (nonautFlow cutoffG 0 t ((P^[m₀]) x₀))) t := by
  intro P
  have hm₀_T : T ≤ (m₀ : ℝ) * T := by
    calc T = (1 : ℝ) * T := (one_mul T).symm
      _ ≤ (m₀ : ℝ) * T := mul_le_mul_of_nonneg_right (by exact_mod_cast hm₀) hT.le
  have hpos : 0 < t + (m₀ : ℝ) * T := by linarith [Set.mem_Ioi.mp ht]
  have heq : nonautFlow cutoffG 0 t ((P^[m₀]) x₀) = φ₀ (t + (m₀ : ℝ) * T) := by
    rw [nonautFlow_poincareHomeomorph_iterate]
    exact (sol_eq_nonautFlow_cutoffField hε hcthick hg_cont hg_lip hφ₀_init hφ₀_cont hφ₀_deriv
      (t + (m₀ : ℝ) * T) hpos.le).symm
  have hmem_K : nonautFlow cutoffG 0 t ((P^[m₀]) x₀) ∈ cutoffK := by
    rw [heq]; exact subset_closure ⟨t + (m₀ : ℝ) * T, hpos.le, rfl⟩
  have hderiv := hasDerivAt_nonautFlow hg_cont hg_lip 0 t ((P^[m₀]) x₀)
  rw [cutoffField_eq_of_mem hε hcthick f t hmem_K] at hderiv
  exact ⟨heq, hmem_K, hcthick (Metric.self_subset_cthickening cutoffK hmem_K), hderiv⟩

variable [NeZero n]

section WithDelta

private lemma prop4_3_fullOrbit_case
    (hf : IsSimpleCyclicFeedbackField Ω T Δ f)
    (hε : 0 < ε) (hT : 0 < T) (hcthick : Metric.cthickening ε cutoffK ⊆ Ω)
    (hg_per : ∀ t z, cutoffG (t + T) z = cutoffG t z)
    (hg_cont : ∀ z, Continuous (fun t ↦ cutoffG t z))
    (hg_lip : ∀ t, LipschitzWith L (cutoffG t))
    (hφ₀_init : φ₀ 0 = x₀) (hφ₀_cont : ContinuousOn φ₀ (Set.Ici 0))
    (hφ₀_deriv : ∀ t ∈ Set.Ioi 0, HasDerivAt φ₀ (f t (φ₀ t)) t)
    {xTilde x y : Fin n → ℝ}
    (hxTilde : xTilde ∈
      Dynamics.discreteOmegaLimit ⇑(poincareHomeomorph cutoffG T hT hg_per hg_cont hg_lip) x₀)
    (hx_orb : x ∈ fullOrbit (poincareHomeomorph cutoffG T hT hg_per hg_cont hg_lip) xTilde)
    (hy_orb : y ∈ fullOrbit (poincareHomeomorph cutoffG T hT hg_per hg_cont hg_lip) xTilde)
    (hxy : x ≠ y) :
    ∃ C : ℕ, ∀ t : ℝ,
      nonautFlow cutoffG 0 t x - nonautFlow cutoffG 0 t y ∈ lambdaSetWith (simpleSign Δ) ∧
      sigmaWith (simpleSign Δ) (nonautFlow cutoffG 0 t x - nonautFlow cutoffG 0 t y) = C := by
  let cutoffP := poincareHomeomorph cutoffG T hT hg_per hg_cont hg_lip
  let δ : Fin n → ℝ := simpleSign Δ
  obtain ⟨m, rfl⟩ := mem_fullOrbit_iff.mp hx_orb
  obtain ⟨r, rfl⟩ := mem_fullOrbit_iff.mp hy_orb
  have hx_sol := nonautFlow_mem_orbitClosure_of_mem_omegaLimit hε hT hcthick hg_per hg_cont
    hg_lip hφ₀_init hφ₀_cont hφ₀_deriv (zpow_mem_discreteOmegaLimit hxTilde m)
  have hy_sol := nonautFlow_mem_orbitClosure_of_mem_omegaLimit hε hT hcthick hg_per hg_cont
    hg_lip hφ₀_init hφ₀_cont hφ₀_deriv (zpow_mem_discreteOmegaLimit hxTilde r)
  have hflow_ne : (fun t ↦ nonautFlow cutoffG 0 t ((cutoffP ^ m) xTilde)) ≠
      (fun t ↦ nonautFlow cutoffG 0 t ((cutoffP ^ r) xTilde)) := fun h ↦
    hxy (by simpa only [nonautFlow_self] using congrFun h 0)
  obtain ⟨_, _, _, _, t₀, _, C₁, C₂, _, _, _, _, hpos, hneg⟩ :=
    cor3_2_with hf (fun t ↦ (hx_sol t).2.1) (fun t ↦ (hy_sol t).2.1)
      (fun t ↦ (hx_sol t).2.2) (fun t ↦ (hy_sol t).2.2) hflow_ne
  let n₀ : ℕ := Nat.ceil (t₀ / T) + 1
  have hn₀_ge : t₀ ≤ (n₀ : ℝ) * T := (div_le_iff₀ hT).mp <|
    (Nat.le_ceil (t₀ / T)).trans (by dsimp [n₀]; push_cast; linarith)
  let tPos : ℝ := (n₀ : ℝ) * T
  let tNeg : ℝ := -(n₀ : ℝ) * T
  have hPos_C₁ := hpos tPos hn₀_ge
  have hNeg_C₂ := hneg tNeg (by dsimp [tNeg]; linarith)
  obtain ⟨l, hl_mono, hl_tend⟩ := mem_discreteOmegaLimit_iff_exists_strictMono_tendsto.mp hxTilde
  let M₀ : ℕ := (max (-m) (-r)).toNat + 1
  have hm_pos : 1 ≤ (M₀ : ℤ) + m := by have := le_max_left (-m) (-r); dsimp [M₀]; omega
  have hr_pos : 1 ≤ (M₀ : ℤ) + r := by have := le_max_right (-m) (-r); dsimp [M₀]; omega
  let m' : ℕ := ((M₀ : ℤ) + m).toNat
  let r' : ℕ := ((M₀ : ℤ) + r).toNat
  have hm'_eq : (m' : ℤ) = (M₀ : ℤ) + m := Int.toNat_of_nonneg (by omega)
  have hr'_eq : (r' : ℤ) = (M₀ : ℤ) + r := Int.toNat_of_nonneg (by omega)
  let U : ℝ → Fin n → ℝ := fun s ↦ nonautFlow cutoffG 0 s ((cutoffP^[m']) x₀)
  let V : ℝ → Fin n → ℝ := fun s ↦ nonautFlow cutoffG 0 s ((cutoffP^[r']) x₀)
  have hU_sol := fun {s : ℝ} (hs : s ∈ Set.Ioi (-T)) ↦ nonautFlow_iterate_sol_on_Ioi
    hε hT hcthick hg_per hg_cont hg_lip hφ₀_init hφ₀_cont hφ₀_deriv (m₀ := m') (by omega) hs
  have hV_sol := fun {s : ℝ} (hs : s ∈ Set.Ioi (-T)) ↦ nonautFlow_iterate_sol_on_Ioi
    hε hT hcthick hg_per hg_cont hg_lip hφ₀_init hφ₀_cont hφ₀_deriv (m₀ := r') (by omega) hs
  have hshift_eq : ∀ (p : ℤ) (p' : ℕ), (p' : ℤ) = (M₀ : ℤ) + p → ∀ (k : ℕ) (t : ℝ),
      nonautFlow cutoffG 0 (t + ((l k : ℝ) - (M₀ : ℝ)) * T) ((cutoffP^[p']) x₀) =
        nonautFlow cutoffG 0 t ((cutoffP ^ p) ((cutoffP^[l k]) x₀)) := by
    intro p p' hp' k t
    dsimp only [cutoffP]
    rw [nonautFlow_poincareHomeomorph_iterate,
      ← Dynamics.homeomorph_zpow_natCast_eq_iterate
        (poincareHomeomorph cutoffG T hT hg_per hg_cont hg_lip) (l k),
      ← Dynamics.homeomorph_zpow_add_apply, nonautFlow_poincareHomeomorph_zpow]
    congr 1; have hp'_real : (p' : ℝ) = (M₀ : ℝ) + (p : ℝ) := by exact_mod_cast hp'
    rw [hp'_real]; push_cast; ring
  have hUV_ne : ∃ s ∈ Set.Ioi (-T), U s ≠ V s := by
    by_contra hall; push Not at hall
    have heq_seq : ∀ k ≥ M₀,
        (cutoffP ^ m) ((cutoffP^[l k]) x₀) = (cutoffP ^ r) ((cutoffP^[l k]) x₀) := fun k hk ↦ by
      have hlk : (M₀ : ℝ) ≤ (l k : ℝ) := by exact_mod_cast hk.trans (hl_mono.id_le k)
      let s_k : ℝ := 0 + ((l k : ℝ) - (M₀ : ℝ)) * T
      have hUV := hall s_k (Set.mem_Ioi.mpr (by dsimp [s_k]; nlinarith))
      dsimp [U, V, s_k, cutoffP] at hUV
      rw [hshift_eq m m' hm'_eq k 0, hshift_eq r r' hr'_eq k 0, nonautFlow_self,
        nonautFlow_self] at hUV
      exact hUV
    have htend_m := (cutoffP ^ m).continuous.continuousAt.tendsto.comp hl_tend
    have htend_r := (cutoffP ^ r).continuous.continuousAt.tendsto.comp hl_tend
    exact hxy (tendsto_nhds_unique
      (htend_m.congr' (Filter.eventually_atTop.mpr ⟨M₀, heq_seq⟩)) htend_r)
  obtain ⟨_, _, S, _, C, hS_const⟩ := cor3_2_forward_Ioi hf
    (fun s hs ↦ (hU_sol hs).2.2.1) (fun s hs ↦ (hV_sol hs).2.2.1)
    (fun s hs ↦ (hU_sol hs).2.2.2) (fun s hs ↦ (hV_sol hs).2.2.2) hUV_ne
  let Φ (t : ℝ) (w : Fin n → ℝ) : Fin n → ℝ :=
    nonautFlow cutoffG 0 t ((cutoffP ^ m) w) - nonautFlow cutoffG 0 t ((cutoffP ^ r) w)
  have hΦ_cont : ∀ t : ℝ, Continuous (Φ t) := fun t ↦
    ((continuous_nonautFlow_space hg_cont hg_lip 0 t).comp (cutoffP ^ m).continuous).sub
      ((continuous_nonautFlow_space hg_cont hg_lip 0 t).comp (cutoffP ^ r).continuous)
  obtain ⟨W₁, hW₁_open, hz₁W₁, _, hW₁_const⟩ :=
    locally_constant_sigmaWith_on_lambdaSetWith hPos_C₁.1
  obtain ⟨W₂, hW₂_open, hz₂W₂, _, hW₂_const⟩ :=
    locally_constant_sigmaWith_on_lambdaSetWith hNeg_C₂.1
  have hev₁ := ((hΦ_cont tPos).continuousAt.tendsto.comp hl_tend).eventually
    (hW₁_open.mem_nhds hz₁W₁)
  have hev₂ := ((hΦ_cont tNeg).continuousAt.tendsto.comp hl_tend).eventually
    (hW₂_open.mem_nhds hz₂W₂)
  have hev₃ : ∀ᶠ k in Filter.atTop, S ≤ tNeg + ((l k : ℝ) - (M₀ : ℝ)) * T := by
    rw [Filter.eventually_atTop]
    let K₀ : ℕ := M₀ + n₀ + Nat.ceil (max 0 (S / T))
    refine ⟨K₀, fun k hk ↦ ?_⟩
    have hlk : (K₀ : ℝ) ≤ (l k : ℝ) := by exact_mod_cast hk.trans (hl_mono.id_le k)
    have hS_le : S ≤ (Nat.ceil (max 0 (S / T)) : ℝ) * T :=
      (div_le_iff₀ hT).mp ((le_max_right 0 (S / T)).trans (Nat.le_ceil _))
    have hK₀ : (K₀ : ℝ) = (M₀ : ℝ) + (n₀ : ℝ) + (Nat.ceil (max 0 (S / T)) : ℝ) := by
      dsimp [K₀]; push_cast; ring
    have h2 : (Nat.ceil (max 0 (S / T)) : ℝ) * T ≤ (-(n₀ : ℝ) + ((l k : ℝ) - (M₀ : ℝ))) * T :=
      mul_le_mul_of_nonneg_right (by linarith) hT.le
    dsimp [tNeg]; linarith
  obtain ⟨k, hk₁, hk₂, hk₃⟩ := (hev₁.and (hev₂.and hev₃)).exists
  have hsPos_ge : S ≤ tPos + ((l k : ℝ) - (M₀ : ℝ)) * T := by
    dsimp [tPos, tNeg] at hk₃ ⊢; nlinarith
  have hC₁_C : C₁ = C := by
    calc C₁ = sigmaWith δ (Φ tPos xTilde) := hPos_C₁.2.symm
      _ = sigmaWith δ (Φ tPos ((cutoffP^[l k]) x₀)) := (hW₁_const _ hk₁).symm
      _ = C := by
          dsimp [Φ, cutoffP]; rw [← hshift_eq m m' hm'_eq k tPos, ← hshift_eq r r' hr'_eq k tPos]
          exact (hS_const _ hsPos_ge).2
  have hC₂_C : C₂ = C := by
    calc C₂ = sigmaWith δ (Φ tNeg xTilde) := hNeg_C₂.2.symm
      _ = sigmaWith δ (Φ tNeg ((cutoffP^[l k]) x₀)) := (hW₂_const _ hk₂).symm
      _ = C := by
          dsimp [Φ, cutoffP]; rw [← hshift_eq m m' hm'_eq k tNeg, ← hshift_eq r r' hr'_eq k tNeg]
          exact (hS_const _ hk₃).2
  exact ⟨C, const_sigmaWith_of_asymptotic_eq hf
    (fun t ↦ (hx_sol t).2.1) (fun t ↦ (hy_sol t).2.1)
    (fun t ↦ (hx_sol t).2.2) (fun t ↦ (hy_sol t).2.2) hflow_ne
    (hC₁_C ▸ hpos) (hC₂_C ▸ hneg)⟩

/-- **Proposition 4.3 (`prop1`, sign-parameterized form)**: if `xTilde ∈ ω^P(x₀)` and `x, y` are
distinct points in `closure (fullOrbit P xTilde)`, then `nonautFlow g 0 t x - nonautFlow g 0 t y`
belongs to `lambdaSetWith (simpleSign Δ)` with constant `sigmaWith (simpleSign Δ)` on `ℝ`. -/
theorem prop4_3_orbitClosure_with
    (hf : IsSimpleCyclicFeedbackField Ω T Δ f)
    (hε : 0 < ε) (hT : 0 < T) (hcthick : Metric.cthickening ε cutoffK ⊆ Ω)
    (hg_per : ∀ t z, cutoffG (t + T) z = cutoffG t z)
    (hg_cont : ∀ z, Continuous (fun t ↦ cutoffG t z))
    (hg_lip : ∀ t, LipschitzWith L (cutoffG t))
    (hφ₀_init : φ₀ 0 = x₀) (hφ₀_cont : ContinuousOn φ₀ (Set.Ici 0))
    (hφ₀_deriv : ∀ t ∈ Set.Ioi 0, HasDerivAt φ₀ (f t (φ₀ t)) t)
    {xTilde x y : Fin n → ℝ}
    (hxTilde : xTilde ∈
      Dynamics.discreteOmegaLimit ⇑(poincareHomeomorph cutoffG T hT hg_per hg_cont hg_lip) x₀)
    (hx : x ∈ closure (fullOrbit (poincareHomeomorph cutoffG T hT hg_per hg_cont hg_lip) xTilde))
    (hy : y ∈ closure (fullOrbit (poincareHomeomorph cutoffG T hT hg_per hg_cont hg_lip) xTilde))
    (hxy : x ≠ y) :
    ∃ C : ℕ, ∀ t : ℝ,
      nonautFlow cutoffG 0 t x - nonautFlow cutoffG 0 t y ∈ lambdaSetWith (simpleSign Δ) ∧
      sigmaWith (simpleSign Δ) (nonautFlow cutoffG 0 t x - nonautFlow cutoffG 0 t y) = C := by
  let δ : Fin n → ℝ := simpleSign Δ
  have hsub := closure_fullOrbit_subset_omegaLimit hxTilde
  have hx_sol := nonautFlow_mem_orbitClosure_of_mem_omegaLimit hε hT hcthick hg_per hg_cont
    hg_lip hφ₀_init hφ₀_cont hφ₀_deriv (hsub hx)
  have hy_sol := nonautFlow_mem_orbitClosure_of_mem_omegaLimit hε hT hcthick hg_per hg_cont
    hg_lip hφ₀_init hφ₀_cont hφ₀_deriv (hsub hy)
  have hflow_ne : (fun t ↦ nonautFlow cutoffG 0 t x) ≠ (fun t ↦ nonautFlow cutoffG 0 t y) :=
    fun h ↦ hxy (by simpa only [nonautFlow_self] using congrFun h 0)
  obtain ⟨_, _, _, _, t₀, _, C₁, C₂, _, _, _, _, hpos, hneg⟩ :=
    cor3_2_with hf (fun t ↦ (hx_sol t).2.1) (fun t ↦ (hy_sol t).2.1)
      (fun t ↦ (hx_sol t).2.2) (fun t ↦ (hy_sol t).2.2) hflow_ne
  obtain ⟨U₁, V₁, hU₁_o, hxU₁, hV₁_o, hyV₁, hUV₁⟩ :=
    exists_open_nhds_sub_sigmaWith_eq (continuous_nonautFlow_space hg_cont hg_lip 0 t₀)
      (continuous_nonautFlow_space hg_cont hg_lip 0 t₀) (hpos t₀ le_rfl).1
  obtain ⟨U₂, V₂, hU₂_o, hxU₂, hV₂_o, hyV₂, hUV₂⟩ :=
    exists_open_nhds_sub_sigmaWith_eq (continuous_nonautFlow_space hg_cont hg_lip 0 (-t₀))
      (continuous_nonautFlow_space hg_cont hg_lip 0 (-t₀)) (hneg (-t₀) le_rfl).1
  let d : ℝ := dist x y / 2
  have hd : 0 < d := half_pos (dist_pos.mpr hxy)
  obtain ⟨xStar, ⟨⟨hxS₁, hxS₂⟩, hxS_b⟩, hxS_orb⟩ := mem_closure_iff_nhds.mp hx _
    (((hU₁_o.inter hU₂_o).inter Metric.isOpen_ball).mem_nhds
      ⟨⟨hxU₁, hxU₂⟩, Metric.mem_ball_self hd⟩)
  obtain ⟨yStar, ⟨⟨hyS₁, hyS₂⟩, hyS_b⟩, hyS_orb⟩ := mem_closure_iff_nhds.mp hy _
    (((hV₁_o.inter hV₂_o).inter Metric.isOpen_ball).mem_nhds
      ⟨⟨hyV₁, hyV₂⟩, Metric.mem_ball_self hd⟩)
  have hxyStar : xStar ≠ yStar := fun heq ↦ by
    rw [heq] at hxS_b
    have hlt1 : dist yStar x < d := Metric.mem_ball.mp hxS_b
    have hlt2 : dist yStar y < d := Metric.mem_ball.mp hyS_b
    have htri := dist_triangle x yStar y
    rw [dist_comm x yStar] at htri; dsimp [d] at hlt1 hlt2; linarith
  obtain ⟨C, hC⟩ := prop4_3_fullOrbit_case hf hε hT hcthick hg_per hg_cont hg_lip
    hφ₀_init hφ₀_cont hφ₀_deriv hxTilde hxS_orb hyS_orb hxyStar
  have hC₁_eq : C₁ = C :=
    (hpos t₀ le_rfl).2.symm.trans ((hUV₁ xStar hxS₁ yStar hyS₁).2.symm.trans (hC t₀).2)
  have hC₂_eq : C₂ = C :=
    (hneg (-t₀) le_rfl).2.symm.trans ((hUV₂ xStar hxS₂ yStar hyS₂).2.symm.trans (hC (-t₀)).2)
  exact ⟨C, const_sigmaWith_of_asymptotic_eq hf
    (fun t ↦ (hx_sol t).2.1) (fun t ↦ (hy_sol t).2.1)
    (fun t ↦ (hx_sol t).2.2) (fun t ↦ (hy_sol t).2.2) hflow_ne
    (hC₁_eq ▸ hpos) (hC₂_eq ▸ hneg)⟩

section WithCompact

private lemma prop4_4_left
    (hf : IsSimpleCyclicFeedbackField Ω T Δ f)
    (hε : 0 < ε) (hT : 0 < T) (hcthick : Metric.cthickening ε cutoffK ⊆ Ω)
    (hg_per : ∀ t z, cutoffG (t + T) z = cutoffG t z)
    (hg_cont : ∀ z, Continuous (fun t ↦ cutoffG t z))
    (hg_lip : ∀ t, LipschitzWith L (cutoffG t))
    (hφ₀_init : φ₀ 0 = x₀) (hφ₀_cont : ContinuousOn φ₀ (Set.Ici 0))
    (hφ₀_deriv : ∀ t ∈ Set.Ioi 0, HasDerivAt φ₀ (f t (φ₀ t)) t)
    (hK_comp : IsCompact cutoffK)
    {x' y' : Fin n → ℝ}
    (hx' : x' ∈
      Dynamics.discreteOmegaLimit ⇑(poincareHomeomorph cutoffG T hT hg_per hg_cont hg_lip) x₀)
    (hy' : y' ∈
      Dynamics.discreteOmegaLimit ⇑(poincareHomeomorph cutoffG T hT hg_per hg_cont hg_lip) x₀)
    (hxy' : x' ≠ y')
    (hx'_nrec : x' ∉ alphaLimit (poincareHomeomorph cutoffG T hT hg_per hg_cont hg_lip) x') :
    ∃ C : ℕ, ∀ t : ℝ,
      nonautFlow cutoffG 0 t x' - nonautFlow cutoffG 0 t y' ∈ lambdaSetWith (simpleSign Δ) ∧
      sigmaWith (simpleSign Δ) (nonautFlow cutoffG 0 t x' - nonautFlow cutoffG 0 t y') = C := by
  let cutoffP := poincareHomeomorph cutoffG T hT hg_per hg_cont hg_lip
  let δ : Fin n → ℝ := simpleSign Δ
  have hcomp_om := isCompact_omegaLimit hε hT hcthick hg_per hg_cont hg_lip
    hφ₀_init hφ₀_cont hφ₀_deriv hK_comp
  have hx'_sol := nonautFlow_mem_orbitClosure_of_mem_omegaLimit hε hT hcthick hg_per hg_cont
    hg_lip hφ₀_init hφ₀_cont hφ₀_deriv hx'
  have hy'_sol := nonautFlow_mem_orbitClosure_of_mem_omegaLimit hε hT hcthick hg_per hg_cont
    hg_lip hφ₀_init hφ₀_cont hφ₀_deriv hy'
  have hflow_ne : (fun t ↦ nonautFlow cutoffG 0 t x') ≠ (fun t ↦ nonautFlow cutoffG 0 t y') :=
    fun h ↦ hxy' (by simpa only [nonautFlow_self] using congrFun h 0)
  obtain ⟨_, _, _, _, t₀, _, C₁, C₂, hC₁₂, _, _, _, hpos, hneg⟩ :=
    cor3_2_with hf (fun t ↦ (hx'_sol t).2.1) (fun t ↦ (hy'_sol t).2.1)
      (fun t ↦ (hx'_sol t).2.2) (fun t ↦ (hy'_sol t).2.2) hflow_ne
  rcases hC₁₂.eq_or_lt with rfl | hC₁_lt_C₂
  · exact ⟨C₁, const_sigmaWith_of_asymptotic_eq hf
      (fun t ↦ (hx'_sol t).2.1) (fun t ↦ (hy'_sol t).2.1)
      (fun t ↦ (hx'_sol t).2.2) (fun t ↦ (hy'_sol t).2.2) hflow_ne hpos hneg⟩
  exfalso
  let n₀ : ℕ := Nat.ceil (t₀ / T) + 1
  have hn₀_pos : 1 ≤ n₀ := by dsimp [n₀]; omega
  have hn₀_ge : t₀ ≤ (n₀ : ℝ) * T := (div_le_iff₀ hT).mp <|
    (Nat.le_ceil (t₀ / T)).trans (by dsimp [n₀]; push_cast; linarith)
  let x : Fin n → ℝ := (cutoffP ^ (-(n₀ : ℤ))) x'
  let y : Fin n → ℝ := (cutoffP ^ (-(n₀ : ℤ))) y'
  have hx_om : x ∈ Dynamics.discreteOmegaLimit ⇑cutoffP x₀ := zpow_mem_discreteOmegaLimit hx' _
  have hy_om : y ∈ Dynamics.discreteOmegaLimit ⇑cutoffP x₀ := zpow_mem_discreteOmegaLimit hy' _
  have hx_nrec : x ∉ alphaLimit cutoffP x := by
    intro hmem; rw [alphaLimit_zpow_eq] at hmem
    have hinv : (cutoffP ^ (n₀ : ℤ)) x ∈ alphaLimit cutoffP x' := by
      have heq : (cutoffP ^ (n₀ : ℤ)) x = (cutoffP.symm ^ (-(n₀ : ℤ))) x := by
        rw [Dynamics.homeomorph_symm_zpow_apply, neg_neg]
      rw [alphaLimit_def] at hmem ⊢; rw [heq]; exact zpow_mem_discreteOmegaLimit hmem _
    have hx'_back : (cutoffP ^ (n₀ : ℤ)) x = x' := by
      dsimp [x]
      rw [← Dynamics.homeomorph_zpow_add_apply, add_neg_cancel, homeomorph_zpow_zero_apply]
    exact hx'_nrec (hx'_back ▸ hinv)
  have hxmy_eq : x - y =
      nonautFlow cutoffG 0 (-(n₀ : ℝ) * T) x' - nonautFlow cutoffG 0 (-(n₀ : ℝ) * T) y' := by
    dsimp [x, y]
    rw [poincareHomeomorph_zpow_apply, poincareHomeomorph_zpow_apply]
    push_cast; ring_nf
  have hxmy_C₂ : x - y ∈ lambdaSetWith δ ∧ sigmaWith δ (x - y) = C₂ := by
    rw [hxmy_eq]; exact hneg (-(n₀ : ℝ) * T) (by linarith)
  let T₂ : ℝ := ((2 * n₀ : ℕ) : ℝ) * T
  have hT₂_x : nonautFlow cutoffG 0 T₂ x = nonautFlow cutoffG 0 ((n₀ : ℝ) * T) x' := by
    dsimp [x, T₂]; rw [nonautFlow_poincareHomeomorph_zpow]; congr 1; push_cast; ring
  have hT₂_y : nonautFlow cutoffG 0 T₂ y = nonautFlow cutoffG 0 ((n₀ : ℝ) * T) y' := by
    dsimp [y, T₂]; rw [nonautFlow_poincareHomeomorph_zpow]; congr 1; push_cast; ring
  have hT₂_C₁ : nonautFlow cutoffG 0 T₂ x - nonautFlow cutoffG 0 T₂ y ∈ lambdaSetWith δ ∧
      sigmaWith δ (nonautFlow cutoffG 0 T₂ x - nonautFlow cutoffG 0 T₂ y) = C₁ := by
    rw [hT₂_x, hT₂_y]; exact hpos ((n₀ : ℝ) * T) hn₀_ge
  have hα_comp : IsCompact (alphaLimit cutoffP x) :=
    (alphaLimit_subset_omegaLimit hcomp_om hx_om).2.1
  have hα_nhds : ∀ a : alphaLimit cutoffP x, ∃ Ua Wx : Set (Fin n → ℝ),
      IsOpen Ua ∧ a.1 ∈ Ua ∧ IsOpen Wx ∧ x ∈ Wx ∧
      ∀ u ∈ Ua, ∀ w ∈ Wx,
        u - x ∈ lambdaSetWith δ ∧ u - w ∈ lambdaSetWith δ ∧
        sigmaWith δ (u - x) = sigmaWith δ (u - w) := by
    intro ⟨a, ha⟩
    have hax : a ≠ x := fun h ↦ hx_nrec (h ▸ ha)
    obtain ⟨_, hCa⟩ := prop4_3_orbitClosure_with hf hε hT hcthick hg_per hg_cont hg_lip
      hφ₀_init hφ₀_cont hφ₀_deriv hx_om
      (alphaLimit_subset_closure_fullOrbit cutoffP x ha)
      (subset_closure (mem_fullOrbit_self cutoffP x)) hax
    have hax_lam : a - x ∈ lambdaSetWith δ := by simpa only [nonautFlow_self] using (hCa 0).1
    obtain ⟨Ua, Wx, hUa_o, haUa, hWx_o, hxWx, hpair⟩ :=
      exists_open_nhds_sub_sigmaWith_eq continuous_id continuous_id hax_lam
    exact ⟨Ua, Wx, hUa_o, haUa, hWx_o, hxWx, fun u hu w hw ↦
      ⟨(hpair u hu x hxWx).1, (hpair u hu w hw).1,
       (hpair u hu x hxWx).2.trans (hpair u hu w hw).2.symm⟩⟩
  choose Ua Wx hUa_spec using hα_nhds
  obtain ⟨F, hF_cover⟩ := hα_comp.elim_finite_subcover Ua (fun a ↦ (hUa_spec a).1)
    (fun z hz ↦ Set.mem_iUnion.mpr ⟨⟨z, hz⟩, (hUa_spec ⟨z, hz⟩).2.1⟩)
  let W_α : Set (Fin n → ℝ) := ⋃ a ∈ F, Ua a
  let U_α : Set (Fin n → ℝ) := ⋂ a ∈ F, Wx a
  have hW_α_open : IsOpen W_α := isOpen_biUnion fun a _ ↦ (hUa_spec a).1
  have hU_α_open : IsOpen U_α := isOpen_biInter_finset fun a _ ↦ (hUa_spec a).2.2.1
  have hxU_α : x ∈ U_α := Set.mem_iInter₂.mpr fun a _ ↦ (hUa_spec a).2.2.2.1
  obtain ⟨U₀, V₀, hU₀_o, hxU₀, hV₀_o, hyV₀, hUV₀⟩ :=
    exists_open_nhds_sub_sigmaWith_eq continuous_id continuous_id hxmy_C₂.1
  obtain ⟨U₂, V₂, hU₂_o, hxU₂, hV₂_o, hyV₂, hUV₂⟩ :=
    exists_open_nhds_sub_sigmaWith_eq (continuous_nonautFlow_space hg_cont hg_lip 0 T₂)
      (continuous_nonautFlow_space hg_cont hg_lip 0 T₂) hT₂_C₁.1
  let U : Set (Fin n → ℝ) := U_α ∩ U₀ ∩ U₂
  let V : Set (Fin n → ℝ) := V₀ ∩ V₂
  have hU_open : IsOpen U := (hU_α_open.inter hU₀_o).inter hU₂_o
  have hV_open : IsOpen V := hV₀_o.inter hV₂_o
  obtain ⟨m₀, hm₀_ge1, hxStar_U⟩ :=
    Filter.frequently_atTop.mp
      (mapClusterPt_iff_frequently.mp (Dynamics.mem_discreteOmegaLimit_iff_mapClusterPt.mp hx_om)
        U (hU_open.mem_nhds ⟨⟨hxU_α, hxU₀⟩, hxU₂⟩)) 1
  let xStar : Fin n → ℝ := (cutoffP^[m₀]) x₀
  have hxStar_U' : xStar ∈ U := hxStar_U
  obtain ⟨N_α, hN_α⟩ := Filter.eventually_atTop.mp
    (eventually_zpow_neg_mem_of_alphaLimit_subset_open hcomp_om hx_om hW_α_open hF_cover)
  have hy_om_xStar : y ∈ Dynamics.discreteOmegaLimit ⇑cutoffP xStar := by
    dsimp [xStar]; rwa [discreteOmegaLimit_iterate_eq]
  obtain ⟨n₁, hn₁_max, hn₁_V⟩ :=
    Filter.frequently_atTop.mp
      (mapClusterPt_iff_frequently.mp
        (Dynamics.mem_discreteOmegaLimit_iff_mapClusterPt.mp hy_om_xStar)
        V (hV_open.mem_nhds ⟨hyV₀, hyV₂⟩)) (max (n₀ + 1) N_α)
  have hn₁_gt_n₀ : n₀ < n₁ :=
    lt_of_lt_of_le (Nat.lt_succ_self n₀) ((le_max_left _ _).trans hn₁_max)
  have hn₁_ge1 : 1 ≤ n₁ := by omega
  obtain ⟨a₀, ha₀_F, hn₁_Ua₀⟩ :=
    Set.mem_iUnion₂.mp (hN_α n₁ ((le_max_right _ _).trans hn₁_max))
  obtain ⟨_, hu_xs_lam, hsig_ux_uxs⟩ :=
    (hUa_spec a₀).2.2.2.2 _ hn₁_Ua₀ _ (Set.mem_iInter₂.mp hxStar_U'.1.1 a₀ ha₀_F)
  have hsig_x_n₁xs : x - (cutoffP^[n₁]) xStar ∈ lambdaSetWith δ ∧
      sigmaWith δ (x - (cutoffP^[n₁]) xStar) = C₂ :=
    ⟨(hUV₀ x hxU₀ _ hn₁_V.1).1, (hUV₀ x hxU₀ _ hn₁_V.1).2.trans hxmy_C₂.2⟩
  let u₁ : ℝ → Fin n → ℝ := fun t ↦ nonautFlow cutoffG 0 t ((cutoffP ^ (-(n₁ : ℤ))) x)
  let v₁ : ℝ → Fin n → ℝ := fun t ↦ nonautFlow cutoffG 0 t xStar
  have hu₁_sol := nonautFlow_mem_orbitClosure_of_mem_omegaLimit hε hT hcthick hg_per hg_cont
    hg_lip hφ₀_init hφ₀_cont hφ₀_deriv (zpow_mem_discreteOmegaLimit hx_om (-(n₁ : ℤ)))
  have hv₁_sol := fun {t : ℝ} (ht : t ∈ Set.Ioi (-T)) ↦ nonautFlow_iterate_sol_on_Ioi
    hε hT hcthick hg_per hg_cont hg_lip hφ₀_init hφ₀_cont hφ₀_deriv hm₀_ge1 ht
  have huv₁_ne : ∃ s ∈ Set.Ioi (-T), u₁ s ≠ v₁ s :=
    ⟨0, Set.mem_Ioi.mpr (by linarith), fun h ↦ ne_zero_of_mem_lambdaSetWith hu_xs_lam
      (sub_eq_zero.mpr (by simpa only [u₁, v₁, nonautFlow_self] using h))⟩
  have hanti₁ := (cor3_2_forward_Ioi hf (u := u₁) (v := v₁)
    (fun t _ ↦ (hu₁_sol t).2.1) (fun t ht ↦ (hv₁_sol ht).2.2.1)
    (fun t _ ↦ (hu₁_sol t).2.2) (fun t ht ↦ (hv₁_sol ht).2.2.2) huv₁_ne).2.1
  have hu₁_n₁T : u₁ ((n₁ : ℝ) * T) = x := by
    dsimp [u₁]; rw [nonautFlow_poincareHomeomorph_zpow]
    have hz : (n₁ : ℝ) * T + ((-(n₁ : ℤ) : ℤ) : ℝ) * T = 0 := by push_cast; ring
    rw [hz, nonautFlow_self]
  have hv₁_n₁T : v₁ ((n₁ : ℝ) * T) = (cutoffP^[n₁]) xStar :=
    (poincareHomeomorph_iterate_apply cutoffG T hT hg_per hg_cont hg_lip n₁ xStar).symm
  have hC₂_le_ux : C₂ ≤ sigmaWith δ ((cutoffP ^ (-(n₁ : ℤ))) x - x) := by
    have hle := (hanti₁ (Set.mem_Ioi.mpr (by linarith : -T < 0))
      (Set.mem_Ioi.mpr (by nlinarith : -T < (n₁ : ℝ) * T)) (by positivity)).1
    rw [hu₁_n₁T, hv₁_n₁T, sigmaMinWith_eq_sigmaWith_of_mem_lambdaSetWith hsig_x_n₁xs.1,
      hsig_x_n₁xs.2] at hle
    change C₂ ≤ sigmaMinWith δ (u₁ 0 - v₁ 0) at hle
    dsimp [u₁, v₁] at hle
    rwa [nonautFlow_self, nonautFlow_self,
      sigmaMinWith_eq_sigmaWith_of_mem_lambdaSetWith hu_xs_lam, ← hsig_ux_uxs] at hle
  let w₂ : ℝ → Fin n → ℝ := fun t ↦ nonautFlow cutoffG 0 t ((cutoffP^[n₁]) xStar)
  have hw₂_sol : ∀ {t : ℝ}, t ∈ Set.Ioi (-T) →
      w₂ t ∈ Ω ∧ HasDerivAt w₂ (f t (w₂ t)) t := fun {t} ht ↦ by
    have hsol := nonautFlow_iterate_sol_on_Ioi hε hT hcthick hg_per hg_cont hg_lip
      hφ₀_init hφ₀_cont hφ₀_deriv (m₀ := n₁ + m₀) (by omega) ht
    have hw₂_eq : (cutoffP^[n₁]) xStar = (cutoffP^[n₁ + m₀]) x₀ := by
      dsimp [xStar]; rw [Function.iterate_add_apply]
    dsimp [w₂]; rw [hw₂_eq]; exact ⟨hsol.2.2.1, hsol.2.2.2⟩
  have hw₁₂_0 : xStar - (cutoffP^[n₁]) xStar ∈ lambdaSetWith δ :=
    (hUV₀ xStar hxStar_U'.1.2 _ hn₁_V.1).1
  have hw₁₂_ne : ∃ s ∈ Set.Ioi (-T), v₁ s ≠ w₂ s :=
    ⟨0, Set.mem_Ioi.mpr (by linarith), fun h ↦ ne_zero_of_mem_lambdaSetWith hw₁₂_0
      (sub_eq_zero.mpr (by simpa only [v₁, w₂, nonautFlow_self] using h))⟩
  have hanti₂ := (cor3_2_forward_Ioi hf (u := v₁) (v := w₂)
    (fun t ht ↦ (hv₁_sol ht).2.2.1) (fun t ht ↦ (hw₂_sol ht).1)
    (fun t ht ↦ (hv₁_sol ht).2.2.2) (fun t ht ↦ (hw₂_sol ht).2) hw₁₂_ne).2.1
  have hw₁₂_T₂ : v₁ T₂ - w₂ T₂ ∈ lambdaSetWith δ ∧ sigmaWith δ (v₁ T₂ - w₂ T₂) = C₁ :=
    ⟨(hUV₂ xStar hxStar_U'.2 _ hn₁_V.2).1, (hUV₂ xStar hxStar_U'.2 _ hn₁_V.2).2.trans hT₂_C₁.2⟩
  have hxn₁x_ne : x ≠ (cutoffP^[n₁]) x := (not_periodic_of_notMem_alphaLimit hx_nrec hn₁_ge1).symm
  have hn₁x_orb : (cutoffP^[n₁]) x ∈ closure (fullOrbit cutoffP x) := by
    rw [← Dynamics.homeomorph_zpow_natCast_eq_iterate]
    exact subset_closure (zpow_mem_fullOrbit cutoffP x n₁)
  obtain ⟨_, hCx⟩ := prop4_3_orbitClosure_with hf hε hT hcthick hg_per hg_cont hg_lip
    hφ₀_init hφ₀_cont hφ₀_deriv hx_om
    (subset_closure (mem_fullOrbit_self cutoffP x)) hn₁x_orb hxn₁x_ne
  have hxn₁x_lam : x - (cutoffP^[n₁]) x ∈ lambdaSetWith δ := by
    simpa only [nonautFlow_self] using (hCx 0).1
  have hx_om_xStar : x ∈ Dynamics.discreteOmegaLimit ⇑cutoffP xStar := by
    dsimp [xStar]; rwa [discreteOmegaLimit_iterate_eq]
  obtain ⟨l, hl_mono, hl_tend⟩ :=
    mem_discreteOmegaLimit_iff_exists_strictMono_tendsto.mp hx_om_xStar
  have hl_diff_tend : Filter.Tendsto
      (fun k ↦ (cutoffP^[l k]) xStar - (cutoffP^[l k]) ((cutoffP^[n₁]) xStar))
      Filter.atTop (𝓝 (x - (cutoffP^[n₁]) x)) := by
    have hcomm : ∀ k,
        (cutoffP^[l k]) ((cutoffP^[n₁]) xStar) = (cutoffP^[n₁]) ((cutoffP^[l k]) xStar) :=
      fun k ↦ by rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply]
    simp_rw [hcomm]
    exact hl_tend.sub ((cutoffP.continuous.iterate n₁).continuousAt.tendsto.comp hl_tend)
  obtain ⟨Wx_n₁, hWx_n₁_o, hxn₁_mem, hWx_n₁_sub, hWx_n₁_const⟩ :=
    locally_constant_sigmaWith_on_lambdaSetWith hxn₁x_lam
  obtain ⟨k₀, hk₀_mem, hk₀_ge⟩ :=
    ((hl_diff_tend.eventually (hWx_n₁_o.mem_nhds hxn₁_mem)).and
      (Filter.eventually_atTop.mpr ⟨2 * n₀, fun k hk ↦ hk.trans (hl_mono.id_le k)⟩)).exists
  let TL : ℝ := (l k₀ : ℝ) * T
  have hTL_ge : T₂ ≤ TL := mul_le_mul_of_nonneg_right (by exact_mod_cast hk₀_ge) hT.le
  have hv₁_TL : v₁ TL = (cutoffP^[l k₀]) xStar :=
    (poincareHomeomorph_iterate_apply cutoffG T hT hg_per hg_cont hg_lip (l k₀) xStar).symm
  have hw₂_TL : w₂ TL = (cutoffP^[l k₀]) ((cutoffP^[n₁]) xStar) :=
    (poincareHomeomorph_iterate_apply cutoffG T hT hg_per hg_cont hg_lip
      (l k₀) ((cutoffP^[n₁]) xStar)).symm
  have hxn₁x_le_C₁ : sigmaWith δ (x - (cutoffP^[n₁]) x) ≤ C₁ := by
    have hle := (hanti₂ (Set.mem_Ioi.mpr (by dsimp [T₂]; nlinarith))
      (Set.mem_Ioi.mpr (by dsimp [TL]; nlinarith)) hTL_ge).1
    change sigmaMinWith δ (v₁ TL - w₂ TL) ≤ sigmaMinWith δ (v₁ T₂ - w₂ T₂) at hle
    rwa [hv₁_TL, hw₂_TL, sigmaMinWith_eq_sigmaWith_of_mem_lambdaSetWith (hWx_n₁_sub hk₀_mem),
      hWx_n₁_const _ hk₀_mem,
      sigmaMinWith_eq_sigmaWith_of_mem_lambdaSetWith hw₁₂_T₂.1, hw₁₂_T₂.2] at hle
  have hback_ne_x : (cutoffP ^ (-(n₁ : ℤ))) x ≠ x := fun h ↦ by
    have h1 := congrArg (⇑cutoffP)^[n₁] h
    rw [← Dynamics.homeomorph_zpow_natCast_eq_iterate cutoffP n₁,
      ← Dynamics.homeomorph_zpow_add_apply, add_neg_cancel, homeomorph_zpow_zero_apply] at h1
    exact hxn₁x_ne h1
  obtain ⟨Cback, hCback⟩ := prop4_3_orbitClosure_with hf hε hT hcthick hg_per hg_cont hg_lip
    hφ₀_init hφ₀_cont hφ₀_deriv hx_om
    (subset_closure (zpow_mem_fullOrbit cutoffP x (-(n₁ : ℤ))))
    (subset_closure (mem_fullOrbit_self cutoffP x)) hback_ne_x
  have h0_eq : sigmaWith δ ((cutoffP ^ (-(n₁ : ℤ))) x - x) = Cback := by
    simpa only [nonautFlow_self] using (hCback 0).2
  have hn₁_eq : sigmaWith δ (x - (cutoffP^[n₁]) x) = Cback := by
    have ht := (hCback ((n₁ : ℝ) * T)).2
    have h2 : nonautFlow cutoffG 0 ((n₁ : ℝ) * T) x = (cutoffP^[n₁]) x :=
      (poincareHomeomorph_iterate_apply cutoffG T hT hg_per hg_cont hg_lip n₁ x).symm
    rwa [show nonautFlow cutoffG 0 ((n₁ : ℝ) * T) ((cutoffP ^ (-(n₁ : ℤ))) x) = x from hu₁_n₁T,
      h2] at ht
  omega

/-- **Proposition 4.4 (`prop2`, sign-parameterized form)**: if `x, y ∈ ω^P(x₀)` are distinct and
`x ∉ alphaLimit P x ∨ y ∉ alphaLimit P y`, then `nonautFlow g 0 t x - nonautFlow g 0 t y` stays
in `lambdaSetWith (simpleSign Δ)` with constant `sigmaWith (simpleSign Δ)` for all `t : ℝ`. -/
theorem prop4_4_nonAlphaRecurrent_with
    (hf : IsSimpleCyclicFeedbackField Ω T Δ f)
    (hε : 0 < ε) (hT : 0 < T) (hcthick : Metric.cthickening ε cutoffK ⊆ Ω)
    (hg_per : ∀ t z, cutoffG (t + T) z = cutoffG t z)
    (hg_cont : ∀ z, Continuous (fun t ↦ cutoffG t z))
    (hg_lip : ∀ t, LipschitzWith L (cutoffG t))
    (hφ₀_init : φ₀ 0 = x₀) (hφ₀_cont : ContinuousOn φ₀ (Set.Ici 0))
    (hφ₀_deriv : ∀ t ∈ Set.Ioi 0, HasDerivAt φ₀ (f t (φ₀ t)) t)
    (hK_comp : IsCompact cutoffK)
    {x y : Fin n → ℝ}
    (hx : x ∈
      Dynamics.discreteOmegaLimit ⇑(poincareHomeomorph cutoffG T hT hg_per hg_cont hg_lip) x₀)
    (hy : y ∈
      Dynamics.discreteOmegaLimit ⇑(poincareHomeomorph cutoffG T hT hg_per hg_cont hg_lip) x₀)
    (hxy : x ≠ y)
    (hrec : x ∉ alphaLimit (poincareHomeomorph cutoffG T hT hg_per hg_cont hg_lip) x ∨
      y ∉ alphaLimit (poincareHomeomorph cutoffG T hT hg_per hg_cont hg_lip) y) :
    ∃ C : ℕ, ∀ t : ℝ,
      nonautFlow cutoffG 0 t x - nonautFlow cutoffG 0 t y ∈ lambdaSetWith (simpleSign Δ) ∧
      sigmaWith (simpleSign Δ) (nonautFlow cutoffG 0 t x - nonautFlow cutoffG 0 t y) = C := by
  rcases hrec with hx_nrec | hy_nrec
  · exact prop4_4_left hf hε hT hcthick hg_per hg_cont hg_lip hφ₀_init hφ₀_cont hφ₀_deriv
      hK_comp hx hy hxy hx_nrec
  · obtain ⟨C, hC⟩ := prop4_4_left hf hε hT hcthick hg_per hg_cont hg_lip hφ₀_init hφ₀_cont
      hφ₀_deriv hK_comp hy hx hxy.symm hy_nrec
    refine ⟨C, fun t ↦ ?_⟩
    have hneg_eq : -(nonautFlow cutoffG 0 t y - nonautFlow cutoffG 0 t x) =
        nonautFlow cutoffG 0 t x - nonautFlow cutoffG 0 t y := neg_sub _ _
    exact ⟨hneg_eq ▸ (mem_lambdaSetWith_neg_iff (simpleSign Δ)).mpr (hC t).1,
      hneg_eq ▸ (sigmaWith_neg (simpleSign Δ) _).trans (hC t).2⟩

private lemma lemma4_6_half
    (hf : IsSimpleCyclicFeedbackField Ω T Δ f)
    (hε : 0 < ε) (hT : 0 < T) (hcthick : Metric.cthickening ε cutoffK ⊆ Ω)
    (hg_per : ∀ t z, cutoffG (t + T) z = cutoffG t z)
    (hg_cont : ∀ z, Continuous (fun t ↦ cutoffG t z))
    (hg_lip : ∀ t, LipschitzWith L (cutoffG t))
    (hφ₀_init : φ₀ 0 = x₀) (hφ₀_cont : ContinuousOn φ₀ (Set.Ici 0))
    (hφ₀_deriv : ∀ t ∈ Set.Ioi 0, HasDerivAt φ₀ (f t (φ₀ t)) t)
    (hK_comp : IsCompact cutoffK)
    {x y : Fin n → ℝ}
    (hx : x ∈
      Dynamics.discreteOmegaLimit ⇑(poincareHomeomorph cutoffG T hT hg_per hg_cont hg_lip) x₀)
    (hy : y ∈
      Dynamics.discreteOmegaLimit ⇑(poincareHomeomorph cutoffG T hT hg_per hg_cont hg_lip) x₀)
    (hx_not : x ∉
      Dynamics.discreteOmegaLimit ⇑(poincareHomeomorph cutoffG T hT hg_per hg_cont hg_lip) y) :
    let P := poincareHomeomorph cutoffG T hT hg_per hg_cont hg_lip
    ∃ (U₁ : Set (Fin n → ℝ)) (N₁ : ℕ), IsOpen U₁ ∧ x ∈ U₁ ∧
      ∀ xStar ∈ U₁, ∀ yStar ∈ Dynamics.discreteOmegaLimit ⇑P y, ∀ m ≥ N₁,
        sigmaMinWith (simpleSign Δ) ((P^[m]) x - (P^[m]) yStar) ≤
          sigmaMinWith (simpleSign Δ) (xStar - yStar) := by
  intro cutoffP
  let δ : Fin n → ℝ := simpleSign Δ
  have hcomp_om := isCompact_omegaLimit hε hT hcthick hg_per hg_cont hg_lip
    hφ₀_init hφ₀_cont hφ₀_deriv hK_comp
  obtain ⟨hy_om_sub, hy_om_comp, _⟩ := omegaLimit_subset_omegaLimit hcomp_om hy
  have hx_sol := nonautFlow_mem_orbitClosure_of_mem_omegaLimit hε hT hcthick hg_per hg_cont
    hg_lip hφ₀_init hφ₀_cont hφ₀_deriv hx
  have hy_cover : ∀ y₀ : Dynamics.discreteOmegaLimit ⇑cutoffP y,
      ∃ (ny : ℕ) (Uy Vy : Set (Fin n → ℝ)),
        IsOpen Uy ∧ x ∈ Uy ∧ IsOpen Vy ∧ y₀.1 ∈ Vy ∧
        ∀ u ∈ Uy, ∀ v ∈ Vy,
          nonautFlow cutoffG 0 ((ny : ℝ) * T) u - nonautFlow cutoffG 0 ((ny : ℝ) * T) v ∈
            lambdaSetWith δ ∧
          sigmaWith δ
            (nonautFlow cutoffG 0 ((ny : ℝ) * T) u -
              nonautFlow cutoffG 0 ((ny : ℝ) * T) v) =
          sigmaWith δ
            (nonautFlow cutoffG 0 ((ny : ℝ) * T) x -
              nonautFlow cutoffG 0 ((ny : ℝ) * T) y₀.1) := by
    intro ⟨y₀, hy₀⟩
    have hxy₀ : x ≠ y₀ := fun h ↦ hx_not (h ▸ hy₀)
    have hy₀_sol := nonautFlow_mem_orbitClosure_of_mem_omegaLimit hε hT hcthick hg_per hg_cont
      hg_lip hφ₀_init hφ₀_cont hφ₀_deriv (hy_om_sub hy₀)
    have hflow_ne : (fun t ↦ nonautFlow cutoffG 0 t x) ≠ (fun t ↦ nonautFlow cutoffG 0 t y₀) :=
      fun h ↦ hxy₀ (by simpa only [nonautFlow_self] using congrFun h 0)
    obtain ⟨_, _, _, _, t₀, _, _, _, _, _, _, _, hpos, _⟩ :=
      cor3_2_with hf (fun t ↦ (hx_sol t).2.1) (fun t ↦ (hy₀_sol t).2.1)
        (fun t ↦ (hx_sol t).2.2) (fun t ↦ (hy₀_sol t).2.2) hflow_ne
    let ny : ℕ := Nat.ceil (t₀ / T) + 1
    have hny_ge : t₀ ≤ (ny : ℝ) * T := (div_le_iff₀ hT).mp <|
      (Nat.le_ceil (t₀ / T)).trans (by dsimp [ny]; push_cast; linarith)
    obtain ⟨Uy, Vy, hUy_o, hxUy, hVy_o, hyVy, hUVy⟩ :=
      exists_open_nhds_sub_sigmaWith_eq
        (continuous_nonautFlow_space hg_cont hg_lip 0 ((ny : ℝ) * T))
        (continuous_nonautFlow_space hg_cont hg_lip 0 ((ny : ℝ) * T))
        (hpos ((ny : ℝ) * T) hny_ge).1
    exact ⟨ny, Uy, Vy, hUy_o, hxUy, hVy_o, hyVy, hUVy⟩
  choose ny Uy Vy hny_spec using hy_cover
  obtain ⟨F, hF_cover⟩ := hy_om_comp.elim_finite_subcover Vy (fun i ↦ (hny_spec i).2.2.1)
    (fun z hz ↦ Set.mem_iUnion.mpr ⟨⟨z, hz⟩, (hny_spec ⟨z, hz⟩).2.2.2.1⟩)
  let N₁ : ℕ := F.sup ny
  obtain ⟨rx, hrx, hrx_trap⟩ := eventually_nonautFlow_mem_open_of_mem_omegaLimit
    hε hcthick hg_cont hg_lip (a := -T) (b := ((N₁ + 1 : ℕ) : ℝ) * T) (fun t _ ↦ (hx_sol t).1)
  let U₁ : Set (Fin n → ℝ) :=
    (⋂ i ∈ F, Uy i) ∩ Metric.ball x rx ∩ (Dynamics.discreteOmegaLimit ⇑cutoffP y)ᶜ
  have hU₁_open : IsOpen U₁ :=
    ((isOpen_biInter_finset fun i _ ↦ (hny_spec i).1).inter Metric.isOpen_ball).inter
      (Dynamics.isClosed_discreteOmegaLimit ⇑cutoffP y).isOpen_compl
  have hxU₁ : x ∈ U₁ :=
    ⟨⟨Set.mem_iInter₂.mpr fun i _ ↦ (hny_spec i).2.1, Metric.mem_ball_self hrx⟩, hx_not⟩
  refine ⟨U₁, N₁, hU₁_open, hxU₁, fun xStar hxStar yStar hyStar m hm ↦ ?_⟩
  obtain ⟨i, hiF, hyStar_Vy⟩ := Set.mem_iUnion₂.mp (hF_cover hyStar)
  have hni_le : ny i ≤ N₁ := Finset.le_sup hiF
  let Ti : ℝ := (ny i : ℝ) * T
  have hxStar_Uy : xStar ∈ Uy i := Set.mem_iInter₂.mp hxStar.1.1 i hiF
  obtain ⟨hxs_ys_lam, hsig_xs⟩ := (hny_spec i).2.2.2.2 xStar hxStar_Uy yStar hyStar_Vy
  obtain ⟨hx_ys_lam, hsig_x⟩ := (hny_spec i).2.2.2.2 x (hny_spec i).2.1 yStar hyStar_Vy
  have hyStar_sol := nonautFlow_mem_orbitClosure_of_mem_omegaLimit hε hT hcthick hg_per hg_cont
    hg_lip hφ₀_init hφ₀_cont hφ₀_deriv (hy_om_sub hyStar)
  have hxStar_trap := hrx_trap xStar hxStar.1.2
  have h0_in₁ : (0 : ℝ) ∈ Set.Ioo (-T) (((N₁ + 1 : ℕ) : ℝ) * T) :=
    ⟨by linarith, by positivity⟩
  have hTi_in₁ : Ti ∈ Set.Ioo (-T) (((N₁ + 1 : ℕ) : ℝ) * T) := by
    refine ⟨by dsimp [Ti]; nlinarith, ?_⟩
    dsimp [Ti]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast Nat.lt_succ_of_le hni_le) hT
  have hxs_ne_ys : xStar ≠ yStar := fun h ↦ hxStar.2 (h ▸ hyStar)
  have hIoo₁ := sigmaMinWith_sub_antitoneOn_Ioo hf
    (a := -T) (b := ((N₁ + 1 : ℕ) : ℝ) * T)
    (fun t ht ↦ (hxStar_trap.1 t (Set.Ioo_subset_Icc_self ht)).2)
    (fun t _ ↦ (hyStar_sol t).2.1)
    (fun t ht ↦ hxStar_trap.2 t ht) (fun t _ ↦ (hyStar_sol t).2.2)
    ⟨0, h0_in₁, by simpa only [nonautFlow_self] using hxs_ne_ys⟩
  have hstep₁ : sigmaWith δ (nonautFlow cutoffG 0 Ti xStar - nonautFlow cutoffG 0 Ti yStar) ≤
      sigmaMinWith δ (xStar - yStar) := by
    have hle := (hIoo₁.2.1 h0_in₁ hTi_in₁ (by dsimp [Ti]; positivity)).1
    rwa [nonautFlow_self, nonautFlow_self,
      sigmaMinWith_eq_sigmaWith_of_mem_lambdaSetWith hxs_ys_lam] at hle
  have hm_ge_ni : ny i ≤ m := hni_le.trans hm
  let Tm : ℝ := (m : ℝ) * T
  have h0_in₂ : (0 : ℝ) ∈ Set.Ioo (-T) (((m + 1 : ℕ) : ℝ) * T) := ⟨by linarith, by positivity⟩
  have hTi_in₂ : Ti ∈ Set.Ioo (-T) (((m + 1 : ℕ) : ℝ) * T) :=
    ⟨by dsimp [Ti]; nlinarith,
     mul_lt_mul_of_pos_right (by exact_mod_cast Nat.lt_succ_of_le hm_ge_ni) hT⟩
  have hTm_in₂ : Tm ∈ Set.Ioo (-T) (((m + 1 : ℕ) : ℝ) * T) :=
    ⟨by dsimp [Tm]; nlinarith,
     mul_lt_mul_of_pos_right (by exact_mod_cast Nat.lt_succ_self m) hT⟩
  have hx_ne_ys : x ≠ yStar := fun h ↦ hx_not (h ▸ hyStar)
  have hIoo₂ := sigmaMinWith_sub_antitoneOn_Ioo hf
    (a := -T) (b := ((m + 1 : ℕ) : ℝ) * T)
    (fun t _ ↦ (hx_sol t).2.1) (fun t _ ↦ (hyStar_sol t).2.1)
    (fun t _ ↦ (hx_sol t).2.2) (fun t _ ↦ (hyStar_sol t).2.2)
    ⟨0, h0_in₂, by simpa only [nonautFlow_self] using hx_ne_ys⟩
  have hstep₂ : sigmaMinWith δ ((cutoffP^[m]) x - (cutoffP^[m]) yStar) ≤
      sigmaWith δ (nonautFlow cutoffG 0 Ti x - nonautFlow cutoffG 0 Ti yStar) := by
    have hle := (hIoo₂.2.1 hTi_in₂ hTm_in₂
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hm_ge_ni) hT.le)).1
    dsimp only [cutoffP]
    rwa [← poincareHomeomorph_iterate_apply cutoffG T hT hg_per hg_cont hg_lip m x,
      ← poincareHomeomorph_iterate_apply cutoffG T hT hg_per hg_cont hg_lip m yStar,
      sigmaMinWith_eq_sigmaWith_of_mem_lambdaSetWith hx_ys_lam] at hle
  have hmid : sigmaWith δ (nonautFlow cutoffG 0 Ti x - nonautFlow cutoffG 0 Ti yStar) =
      sigmaWith δ (nonautFlow cutoffG 0 Ti xStar - nonautFlow cutoffG 0 Ti yStar) :=
    hsig_x.trans hsig_xs.symm
  exact (hstep₂.trans_eq hmid).trans hstep₁

/-- **Lemma 4.6 (`large-x,y`, sign-parameterized form)**: given `x, y ∈ ω^P(x₀)` with
`x ∉ ω^P(y)`, `y ∉ ω^P(x)`, and `x - y ∈ lambdaSetWith (simpleSign Δ)`, there exist open
neighborhoods `U ∋ x` and `V ∋ y` and `N : ℕ` controlling `sigmaWith` on `U × V` and
`sigmaMinWith` across `U × ω^P(y)` and `ω^P(x) × V` for all `m ≥ N`. -/
theorem lemma4_6_large_xy_with
    (hf : IsSimpleCyclicFeedbackField Ω T Δ f)
    (hε : 0 < ε) (hT : 0 < T) (hcthick : Metric.cthickening ε cutoffK ⊆ Ω)
    (hg_per : ∀ t z, cutoffG (t + T) z = cutoffG t z)
    (hg_cont : ∀ z, Continuous (fun t ↦ cutoffG t z))
    (hg_lip : ∀ t, LipschitzWith L (cutoffG t))
    (hφ₀_init : φ₀ 0 = x₀) (hφ₀_cont : ContinuousOn φ₀ (Set.Ici 0))
    (hφ₀_deriv : ∀ t ∈ Set.Ioi 0, HasDerivAt φ₀ (f t (φ₀ t)) t)
    (hK_comp : IsCompact cutoffK)
    {x y : Fin n → ℝ}
    (hx : x ∈
      Dynamics.discreteOmegaLimit ⇑(poincareHomeomorph cutoffG T hT hg_per hg_cont hg_lip) x₀)
    (hy : y ∈
      Dynamics.discreteOmegaLimit ⇑(poincareHomeomorph cutoffG T hT hg_per hg_cont hg_lip) x₀)
    (hx_not : x ∉
      Dynamics.discreteOmegaLimit ⇑(poincareHomeomorph cutoffG T hT hg_per hg_cont hg_lip) y)
    (hy_not : y ∉
      Dynamics.discreteOmegaLimit ⇑(poincareHomeomorph cutoffG T hT hg_per hg_cont hg_lip) x)
    (hxy_lam : x - y ∈ lambdaSetWith (simpleSign Δ)) :
    let P := poincareHomeomorph cutoffG T hT hg_per hg_cont hg_lip
    let δ := simpleSign Δ
    ∃ (U V : Set (Fin n → ℝ)) (N : ℕ),
      IsOpen U ∧ x ∈ U ∧ IsOpen V ∧ y ∈ V ∧
      (∀ xBar ∈ U, ∀ yBar ∈ V,
        xBar - yBar ∈ lambdaSetWith δ ∧ sigmaWith δ (xBar - yBar) = sigmaWith δ (x - y)) ∧
      (∀ xStar ∈ U, ∀ yStar ∈ Dynamics.discreteOmegaLimit ⇑P y, ∀ m ≥ N,
        sigmaMinWith δ ((P^[m]) x - (P^[m]) yStar) ≤
          sigmaMinWith δ (xStar - yStar)) ∧
      (∀ xPrime ∈ Dynamics.discreteOmegaLimit ⇑P x, ∀ yPrime ∈ V, ∀ m ≥ N,
        sigmaMinWith δ ((P^[m]) xPrime - (P^[m]) y) ≤
          sigmaMinWith δ (xPrime - yPrime)) := by
  intro cutoffP δ
  obtain ⟨U₀, V₀, hU₀_o, hxU₀, hV₀_o, hyV₀, hUV₀⟩ :=
    exists_open_nhds_sub_sigmaWith_eq continuous_id continuous_id hxy_lam
  obtain ⟨U₁, N₁, hU₁_o, hxU₁, hU₁_spec⟩ := lemma4_6_half hf hε hT hcthick hg_per hg_cont hg_lip
    hφ₀_init hφ₀_cont hφ₀_deriv hK_comp hx hy hx_not
  obtain ⟨V₁, N₂, hV₁_o, hyV₁, hV₁_spec⟩ := lemma4_6_half hf hε hT hcthick hg_per hg_cont hg_lip
    hφ₀_init hφ₀_cont hφ₀_deriv hK_comp hy hx hy_not
  refine ⟨U₀ ∩ U₁, V₀ ∩ V₁, max N₁ N₂, hU₀_o.inter hU₁_o, ⟨hxU₀, hxU₁⟩,
    hV₀_o.inter hV₁_o, ⟨hyV₀, hyV₁⟩,
    fun xBar hxB yBar hyB ↦ hUV₀ xBar hxB.1 yBar hyB.1,
    fun xStar hxS yStar hyS m hm ↦
      hU₁_spec xStar hxS.2 yStar hyS m ((le_max_left _ _).trans hm),
    fun xPrime hxP yPrime hyP m hm ↦ ?_⟩
  have hsym := hV₁_spec yPrime hyP.2 xPrime hxP m ((le_max_right _ _).trans hm)
  rwa [← sigmaMinWith_neg δ ((cutoffP^[m]) y - (cutoffP^[m]) xPrime), neg_sub,
    ← sigmaMinWith_neg δ (yPrime - xPrime), neg_sub] at hsym

end WithCompact

end WithDelta

/-! ### Specializations to Reduced Negative Cyclic Feedback (`Δ = -1`) -/

section NegativeFeedback

local notation "cutoffNegG" => cutoffField Ω cutoffK ε f

/-- **Proposition 4.3 (`prop1`, negative cyclic feedback `Δ = -1`)**: orbit-closure sign-variation
constancy in `lambdaSet` with respect to `sigma`. -/
theorem prop4_3_orbitClosure
    (hf : IsSimpleCyclicFeedbackField Ω T (-1) f)
    (hε : 0 < ε) (hT : 0 < T) (hcthick : Metric.cthickening ε cutoffK ⊆ Ω)
    (hg_per : ∀ t z, cutoffNegG (t + T) z = cutoffNegG t z)
    (hg_cont : ∀ z, Continuous (fun t ↦ cutoffNegG t z))
    (hg_lip : ∀ t, LipschitzWith L (cutoffNegG t))
    (hφ₀_init : φ₀ 0 = x₀) (hφ₀_cont : ContinuousOn φ₀ (Set.Ici 0))
    (hφ₀_deriv : ∀ t ∈ Set.Ioi 0, HasDerivAt φ₀ (f t (φ₀ t)) t)
    {xTilde x y : Fin n → ℝ}
    (hxTilde : xTilde ∈
      Dynamics.discreteOmegaLimit ⇑(poincareHomeomorph cutoffNegG T hT hg_per hg_cont hg_lip) x₀)
    (hx : x ∈
      closure (fullOrbit (poincareHomeomorph cutoffNegG T hT hg_per hg_cont hg_lip) xTilde))
    (hy : y ∈
      closure (fullOrbit (poincareHomeomorph cutoffNegG T hT hg_per hg_cont hg_lip) xTilde))
    (hxy : x ≠ y) :
    ∃ C : ℕ, ∀ t : ℝ,
      nonautFlow cutoffNegG 0 t x - nonautFlow cutoffNegG 0 t y ∈ lambdaSet ∧
      sigma (nonautFlow cutoffNegG 0 t x - nonautFlow cutoffNegG 0 t y) = C := by
  have hsim : simpleSign (-1 : ℝ) = (feedbackSign : Fin n → ℝ) :=
    funext simpleSign_neg_one_eq_feedbackSign
  obtain ⟨C, hC⟩ := prop4_3_orbitClosure_with hf hε hT hcthick hg_per hg_cont hg_lip
    hφ₀_init hφ₀_cont hφ₀_deriv hxTilde hx hy hxy
  exact ⟨C, fun t ↦ by
    simpa only [hsim, lambdaSetWith_feedbackSign, sigmaWith_feedbackSign] using hC t⟩

/-- **Proposition 4.4 (`prop2`, negative cyclic feedback `Δ = -1`)**: non-`α`-recurrent
sign-variation constancy in `lambdaSet` with respect to `sigma`. -/
theorem prop4_4_nonAlphaRecurrent
    (hf : IsSimpleCyclicFeedbackField Ω T (-1) f)
    (hε : 0 < ε) (hT : 0 < T) (hcthick : Metric.cthickening ε cutoffK ⊆ Ω)
    (hg_per : ∀ t z, cutoffNegG (t + T) z = cutoffNegG t z)
    (hg_cont : ∀ z, Continuous (fun t ↦ cutoffNegG t z))
    (hg_lip : ∀ t, LipschitzWith L (cutoffNegG t))
    (hφ₀_init : φ₀ 0 = x₀) (hφ₀_cont : ContinuousOn φ₀ (Set.Ici 0))
    (hφ₀_deriv : ∀ t ∈ Set.Ioi 0, HasDerivAt φ₀ (f t (φ₀ t)) t)
    (hK_comp : IsCompact cutoffK)
    {x y : Fin n → ℝ}
    (hx : x ∈
      Dynamics.discreteOmegaLimit ⇑(poincareHomeomorph cutoffNegG T hT hg_per hg_cont hg_lip) x₀)
    (hy : y ∈
      Dynamics.discreteOmegaLimit ⇑(poincareHomeomorph cutoffNegG T hT hg_per hg_cont hg_lip) x₀)
    (hxy : x ≠ y)
    (hrec : x ∉ alphaLimit (poincareHomeomorph cutoffNegG T hT hg_per hg_cont hg_lip) x ∨
      y ∉ alphaLimit (poincareHomeomorph cutoffNegG T hT hg_per hg_cont hg_lip) y) :
    ∃ C : ℕ, ∀ t : ℝ,
      nonautFlow cutoffNegG 0 t x - nonautFlow cutoffNegG 0 t y ∈ lambdaSet ∧
      sigma (nonautFlow cutoffNegG 0 t x - nonautFlow cutoffNegG 0 t y) = C := by
  have hsim : simpleSign (-1 : ℝ) = (feedbackSign : Fin n → ℝ) :=
    funext simpleSign_neg_one_eq_feedbackSign
  obtain ⟨C, hC⟩ := prop4_4_nonAlphaRecurrent_with hf hε hT hcthick hg_per hg_cont hg_lip
    hφ₀_init hφ₀_cont hφ₀_deriv hK_comp hx hy hxy hrec
  exact ⟨C, fun t ↦ by
    simpa only [hsim, lambdaSetWith_feedbackSign, sigmaWith_feedbackSign] using hC t⟩

/-- **Lemma 4.6 (`large-x,y`, negative cyclic feedback `Δ = -1`)**: uniform open separation
neighborhoods controlling `sigma` on `U × V` and `sigmaMin` on `U × ω^P(y)` and `ω^P(x) × V`. -/
theorem lemma4_6_large_xy
    (hf : IsSimpleCyclicFeedbackField Ω T (-1) f)
    (hε : 0 < ε) (hT : 0 < T) (hcthick : Metric.cthickening ε cutoffK ⊆ Ω)
    (hg_per : ∀ t z, cutoffNegG (t + T) z = cutoffNegG t z)
    (hg_cont : ∀ z, Continuous (fun t ↦ cutoffNegG t z))
    (hg_lip : ∀ t, LipschitzWith L (cutoffNegG t))
    (hφ₀_init : φ₀ 0 = x₀) (hφ₀_cont : ContinuousOn φ₀ (Set.Ici 0))
    (hφ₀_deriv : ∀ t ∈ Set.Ioi 0, HasDerivAt φ₀ (f t (φ₀ t)) t)
    (hK_comp : IsCompact cutoffK)
    {x y : Fin n → ℝ}
    (hx : x ∈
      Dynamics.discreteOmegaLimit ⇑(poincareHomeomorph cutoffNegG T hT hg_per hg_cont hg_lip) x₀)
    (hy : y ∈
      Dynamics.discreteOmegaLimit ⇑(poincareHomeomorph cutoffNegG T hT hg_per hg_cont hg_lip) x₀)
    (hx_not : x ∉
      Dynamics.discreteOmegaLimit ⇑(poincareHomeomorph cutoffNegG T hT hg_per hg_cont hg_lip) y)
    (hy_not : y ∉
      Dynamics.discreteOmegaLimit ⇑(poincareHomeomorph cutoffNegG T hT hg_per hg_cont hg_lip) x)
    (hxy_lam : x - y ∈ lambdaSet) :
    let P := poincareHomeomorph cutoffNegG T hT hg_per hg_cont hg_lip
    ∃ (U V : Set (Fin n → ℝ)) (N : ℕ),
      IsOpen U ∧ x ∈ U ∧ IsOpen V ∧ y ∈ V ∧
      (∀ xBar ∈ U, ∀ yBar ∈ V,
        xBar - yBar ∈ lambdaSet ∧ sigma (xBar - yBar) = sigma (x - y)) ∧
      (∀ xStar ∈ U, ∀ yStar ∈ Dynamics.discreteOmegaLimit ⇑P y, ∀ m ≥ N,
        sigmaMin ((P^[m]) x - (P^[m]) yStar) ≤ sigmaMin (xStar - yStar)) ∧
      (∀ xPrime ∈ Dynamics.discreteOmegaLimit ⇑P x, ∀ yPrime ∈ V, ∀ m ≥ N,
        sigmaMin ((P^[m]) xPrime - (P^[m]) y) ≤ sigmaMin (xPrime - yPrime)) := by
  intro P
  have hsim : simpleSign (-1 : ℝ) = (feedbackSign : Fin n → ℝ) :=
    funext simpleSign_neg_one_eq_feedbackSign
  have hxy_lam' : x - y ∈ lambdaSetWith (simpleSign (-1)) := by
    rwa [hsim, lambdaSetWith_feedbackSign]
  obtain ⟨U, V, N, hUo, hxU, hVo, hyV, hUV, hU_om, hV_om⟩ :=
    lemma4_6_large_xy_with hf hε hT hcthick hg_per hg_cont hg_lip
      hφ₀_init hφ₀_cont hφ₀_deriv hK_comp hx hy hx_not hy_not hxy_lam'
  refine ⟨U, V, N, hUo, hxU, hVo, hyV, ?_, ?_, ?_⟩
  · simpa only [hsim, lambdaSetWith_feedbackSign, sigmaWith_feedbackSign] using hUV
  · simpa only [hsim, sigmaMinWith_feedbackSign] using hU_om
  · simpa only [hsim, sigmaMinWith_feedbackSign] using hV_om

end NegativeFeedback

end CutoffSection4

end Papers.arxiv_2401_08137
