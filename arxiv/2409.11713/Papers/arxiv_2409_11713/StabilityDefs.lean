module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ibrahim K. Ozaslan, Mihailo R. Jovanović,
   "From exponential to finite/fixed-time stability: Applications to optimization",
   arXiv:2409.11713, https://arxiv.org/abs/2409.11713. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.ConverseQuadraticLyapunov
public import PaperLib.Analysis.ODE.PredefinedTimeStability.Basic
public import PaperLib.Optimization.Control.FixedTimeControl.Comparison
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Stability Notions and Lyapunov Comparison Lemmas (Section 2)

Formalization of Section 2 of Ozaslan and Jovanović (`arXiv:2409.11713`):

1. **Global exponential stability and quadratic Lyapunov characterization** (`IsGloballyExpStable`,
   `IsQuadraticLyapunov`, `lemma_exp` corresponding to equations `(2)`–`(4)` and Lemma 1).
2. **Global finite-time stability and Lyapunov upper bound** (`IsGloballyFiniteTimeStable`,
   `lemma_fin` corresponding to equations `(5)`–`(6)` and Lemma 2).
3. **Global fixed-time stability and strict uniform settling-time upper bound**
   (`IsGloballyFixedTimeStable`, `lemma_fxd` corresponding to equations `(7)`–`(8)` and Lemma 3).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped NNReal

namespace Papers.arxiv_2409_11713

/-- Real-valued settling time wrapper around `PaperLib.ODE.settlingTime`. -/
@[expose] noncomputable def settlingTime {E : Type*} [Zero E] (x : ℝ → E) (t₀ : ℝ) : ℝ :=
  (PaperLib.ODE.settlingTime x t₀).toReal

/-! ### 1. Exponential Stability (Section 2.1, Lemma 1) -/

section ExponentialStability

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Global exponential stability** of the origin for $\dot{x} = F(x)$ (equation `(3)`): there
exist $M > 0$ and $\rho > 0$ independent of $x(0)$ such that every global
forward trajectory $x$ satisfies $\|x(t)\| \le M \mathrm{e}^{-\rho t}\|x(0)\|$ for all $t \ge 0$. -/
@[expose] def IsGloballyExpStable (F : H → H) : Prop :=
  ∃ (M ρ : ℝ), 0 < M ∧ 0 < ρ ∧
    ∀ x : ℝ → H, ODE.IsGlobalForwardODESol F Set.univ (x 0) x →
      ∀ t ≥ (0 : ℝ), ‖x t‖ ≤ M * Real.exp (-ρ * t) * ‖x 0‖

omit [CompleteSpace H] in
theorem isGloballyExpStable_iff (F : H → H) :
    IsGloballyExpStable F ↔
      ∃ (M ρ : ℝ), 0 < M ∧ 0 < ρ ∧
        ∀ x : ℝ → H, ODE.IsGlobalForwardODESol F Set.univ (x 0) x →
          ∀ t ≥ (0 : ℝ), ‖x t‖ ≤ M * Real.exp (-ρ * t) * ‖x 0‖ :=
  Iff.rfl

/-- **Quadratic Lyapunov certificate** $(k_1, k_2, k_3)$ for global exponential stability of
$\dot{x} = F(x)$ (equation `(4)`). -/
@[expose] def IsQuadraticLyapunov (F : H → H) (V : H → ℝ) (k₁ k₂ k₃ : ℝ) : Prop :=
  ContDiff ℝ 1 V ∧ 0 < k₁ ∧ 0 < k₂ ∧ 0 < k₃ ∧ V 0 = 0 ∧
    (∀ x : H, k₁ * ‖x‖ ^ 2 ≤ V x ∧ V x ≤ k₂ * ‖x‖ ^ 2) ∧
    (∀ x : H, fderiv ℝ V x (F x) ≤ -k₃ * ‖x‖ ^ 2)

omit [CompleteSpace H] in
theorem isQuadraticLyapunov_iff (F : H → H) (V : H → ℝ) (k₁ k₂ k₃ : ℝ) :
    IsQuadraticLyapunov F V k₁ k₂ k₃ ↔
      ContDiff ℝ 1 V ∧ 0 < k₁ ∧ 0 < k₂ ∧ 0 < k₃ ∧ V 0 = 0 ∧
        (∀ x : H, k₁ * ‖x‖ ^ 2 ≤ V x ∧ V x ≤ k₂ * ‖x‖ ^ 2) ∧
        (∀ x : H, fderiv ℝ V x (F x) ≤ -k₃ * ‖x‖ ^ 2) :=
  Iff.rfl

/-- **Lemma 1** (Section 2.1, Thm. 3.11 of Haddad–Chellaboina 2008): for a globally
Lipschitz $C^1$ vector field $F$ with $F(0) = 0$, the origin is globally exponentially stable if and
only if there exist a $C^1$ Lyapunov function $V$ and constants $k_1, k_2, k_3 > 0$ satisfying
`IsQuadraticLyapunov F V k₁ k₂ k₃`. -/
theorem lemma_exp {F : H → H} {K : ℝ≥0} (hLip : LipschitzWith K F) (hF1 : ContDiff ℝ 1 F)
    (hF0 : F 0 = 0) :
    IsGloballyExpStable F ↔
      ∃ (V : H → ℝ) (k₁ k₂ k₃ : ℝ), IsQuadraticLyapunov F V k₁ k₂ k₃ := by
  have h := PaperLib.ODE.isExpStableOn_iff_exists_quadraticLyapunov hLip hF1 hF0
  constructor
  · rintro ⟨M, ρ, hM, hρ, hbound⟩
    exact h.mp ⟨M, hM, ρ, hρ, hbound⟩
  · rintro ⟨V, k₁, k₂, k₃, hlyap⟩
    obtain ⟨M, hM, ρ, hρ, hbound⟩ := h.mpr ⟨V, k₁, k₂, k₃, hlyap⟩
    exact ⟨M, ρ, hM, hρ, hbound⟩

omit [CompleteSpace H] in
/-- **Sufficient quadratic Lyapunov condition for global exponential stability**: any vector field
$F$ (without requiring $C^1$ regularity or Lipschitz continuity) admitting a quadratic Lyapunov
certificate `IsQuadraticLyapunov F V k₁ k₂ k₃` is globally exponentially stable. -/
theorem isGloballyExpStable_of_quadraticLyapunov {F : H → H} {V : H → ℝ} {k₁ k₂ k₃ : ℝ}
    (hlyap : IsQuadraticLyapunov F V k₁ k₂ k₃) :
    IsGloballyExpStable F := by
  rw [isQuadraticLyapunov_iff] at hlyap
  obtain ⟨hV_cd, hk₁, hk₂, hk₃, _, hquad, hdec⟩ := hlyap
  refine ⟨Real.sqrt (k₂ / k₁), k₃ / (2 * k₂), by positivity, by positivity, fun x hx t ht ↦ ?_⟩
  have hV_exp : V (x t) ≤ V (x 0) * Real.exp (-(k₃ / k₂) * (t - 0)) := by
    refine ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul
      (hV_cd.continuous.comp_continuousOn hx.continuousOn)
      (fun s hs ↦ ((hV_cd.differentiable one_ne_zero (x s)).hasFDerivAt.comp_hasDerivWithinAt s
        (hx.hasDerivWithinAt hs)).mono (Ici_subset_Ici.mpr hs))
      (fun s hs ↦ ?_) ht
    have h1 := hdec (x s)
    have h2 : V (x s) ≤ k₂ * ‖x s‖ ^ 2 := (hquad (x s)).2
    have h3 : -k₃ * ‖x s‖ ^ 2 ≤ -(k₃ / k₂) * V (x s) := by
      have hk : k₃ * V (x s) ≤ k₃ * (k₂ * ‖x s‖ ^ 2) := mul_le_mul_of_nonneg_left h2 hk₃.le
      rw [neg_mul, neg_mul, neg_le_neg_iff, div_mul_eq_mul_div, div_le_iff₀ hk₂]
      linarith
    exact h1.trans h3
  rw [sub_zero] at hV_exp
  have hsq : ‖x t‖ ^ 2 ≤ (k₂ / k₁) * Real.exp (-(k₃ / k₂) * t) * ‖x 0‖ ^ 2 := by
    have hlo : k₁ * ‖x t‖ ^ 2 ≤ V (x t) := (hquad (x t)).1
    have hhi : V (x 0) ≤ k₂ * ‖x 0‖ ^ 2 := (hquad (x 0)).2
    have hchain : k₁ * ‖x t‖ ^ 2 ≤ k₂ * Real.exp (-(k₃ / k₂) * t) * ‖x 0‖ ^ 2 := by
      have he := mul_le_mul_of_nonneg_right hhi (Real.exp_pos (-(k₃ / k₂) * t)).le
      nlinarith
    calc ‖x t‖ ^ 2 = (k₁ * ‖x t‖ ^ 2) / k₁ := by field_simp [hk₁.ne']
      _ ≤ (k₂ * Real.exp (-(k₃ / k₂) * t) * ‖x 0‖ ^ 2) / k₁ :=
          div_le_div_of_nonneg_right hchain hk₁.le
      _ = (k₂ / k₁) * Real.exp (-(k₃ / k₂) * t) * ‖x 0‖ ^ 2 := by ring
  have hsqrt := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by positivity),
    Real.sqrt_mul (div_nonneg hk₂.le hk₁.le), Real.sqrt_sq (norm_nonneg _)] at hsqrt
  have hexp_half : Real.sqrt (Real.exp (-(k₃ / k₂) * t)) = Real.exp (-(k₃ / (2 * k₂)) * t) := by
    rw [Real.sqrt_eq_iff_eq_sq (Real.exp_pos _).le (Real.exp_pos _).le, ← Real.exp_nat_mul]
    congr 1
    ring
  rwa [hexp_half] at hsqrt

end ExponentialStability

/-! ### 2. Finite-Time Stability (Section 2.2, Lemma 2) -/

section FiniteTimeStability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

/-- **Global finite-time stability** of the origin for $\dot{x} = F(x)$ (Section 2.2): the origin
is Lyapunov stable and every global forward trajectory $x$ reaches $0$ in finite time. -/
@[expose] def IsGloballyFiniteTimeStable (F : E → E) : Prop :=
  ODE.IsLyapunovStableOn F Set.univ 0 ∧
    ∀ x : ℝ → E, ODE.IsGlobalForwardODESol F Set.univ (x 0) x → ∃ T ≥ (0 : ℝ), x T = 0

omit [ProperSpace E] in
theorem isGloballyFiniteTimeStable_iff (F : E → E) :
    IsGloballyFiniteTimeStable F ↔
      ODE.IsLyapunovStableOn F Set.univ 0 ∧
        ∀ x : ℝ → E, ODE.IsGlobalForwardODESol F Set.univ (x 0) x → ∃ T ≥ (0 : ℝ), x T = 0 :=
  Iff.rfl

private lemma settlingTime_le_of_forall_ge_eq_zero {F_E : Type*} [Zero F_E]
    {x : ℝ → F_E} {T₀ : ℝ} (hT₀ : 0 ≤ T₀) (hzero : ∀ t ≥ T₀, x t = 0) :
    settlingTime x 0 ≤ T₀ := by
  have hle : PaperLib.ODE.settlingTime x 0 ≤ ENNReal.ofReal T₀ := by
    simpa only [sub_zero] using
      PaperLib.ODE.settlingTime_le_of_forall_ge_eq_zero (x := x) (t₀ := 0) (ξ := T₀) hT₀ hzero
  exact ENNReal.toReal_le_of_le_ofReal hT₀ hle

/-- **Lemma 2** (Section 2.2, Thm. 4.2 of Bhat–Bernstein 2000): if $V$ is continuous,
globally positive definite, radially unbounded, and satisfies $\dot{V}(t) \le -c V(x(t))^\alpha$
along trajectories of $\dot{x} = F(x)$ for some $c > 0$ and $\alpha \in (0, 1)$, then the origin is
globally finite-time stable and the settling time satisfies
$T(x(0)) \le \frac{V(x(0))^{1 - \alpha}}{c(1 - \alpha)}$ (equation `(6)`). -/
theorem lemma_fin {F : E → E} {V : E → ℝ} {c α : ℝ}
    (hc : 0 < c) (hα₀ : 0 < α) (hα₁ : α < 1)
    (hV_cont : Continuous V)
    (hV_pos : V 0 = 0 ∧ ∀ z : E, z ≠ 0 → 0 < V z)
    (hV_rad : ∀ R : ℝ, ∃ r > (0 : ℝ), ∀ z : E, r ≤ ‖z‖ → R ≤ V z)
    (hV_deriv : ∀ z : E, z ≠ 0 → ∃ V' : E →L[ℝ] ℝ, HasFDerivAt V V' z ∧
      V' (F z) ≤ -c * (V z) ^ α) :
    IsGloballyFiniteTimeStable F ∧
      ∀ x : ℝ → E, ODE.IsGlobalForwardODESol F Set.univ (x 0) x →
        (∀ t ≥ V (x 0) ^ (1 - α) / (c * (1 - α)), x t = 0) ∧
        settlingTime x 0 ≤ V (x 0) ^ (1 - α) / (c * (1 - α)) := by
  obtain ⟨hstab, hvan⟩ :=
    PaperLib.ODE.finiteTime_lyapunov hc hα₀ hα₁ hV_cont hV_pos hV_rad hV_deriv
  have hV_nn : ∀ z : E, 0 ≤ V z := fun z ↦
    (eq_or_ne z 0).elim (fun h ↦ by rw [h]; exact hV_pos.1.ge) fun hz ↦ (hV_pos.2 z hz).le
  refine ⟨⟨hstab, fun x hx ↦ ?_⟩, fun x hx ↦ ?_⟩
  · let T₀ : ℝ := V (x 0) ^ (1 - α) / (c * (1 - α))
    have hT₀ : 0 ≤ T₀ :=
      div_nonneg (Real.rpow_nonneg (hV_nn (x 0)) _) (mul_pos hc (sub_pos.mpr hα₁)).le
    exact ⟨T₀, hT₀, hvan x hx T₀ le_rfl⟩
  · let T₀ : ℝ := V (x 0) ^ (1 - α) / (c * (1 - α))
    have hT₀ : 0 ≤ T₀ :=
      div_nonneg (Real.rpow_nonneg (hV_nn (x 0)) _) (mul_pos hc (sub_pos.mpr hα₁)).le
    exact ⟨hvan x hx, settlingTime_le_of_forall_ge_eq_zero hT₀ (hvan x hx)⟩

end FiniteTimeStability

/-! ### 3. Fixed-Time Stability (Section 2.3, Lemma 3) -/

section FixedTimeStability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

/-- **Global fixed-time stability** of the origin for $\dot{x} = F(x)$ (Section 2.3): the origin
is globally finite-time stable and there exists a uniform upper bound $\bar{T} \ge 0$ on the
settling time for all initial conditions. -/
@[expose] def IsGloballyFixedTimeStable (F : E → E) : Prop :=
  IsGloballyFiniteTimeStable F ∧
    ∃ Tbar ≥ (0 : ℝ), ∀ x : ℝ → E, ODE.IsGlobalForwardODESol F Set.univ (x 0) x →
      ∀ t ≥ Tbar, x t = 0

omit [ProperSpace E] in
theorem isGloballyFixedTimeStable_iff (F : E → E) :
    IsGloballyFixedTimeStable F ↔
      IsGloballyFiniteTimeStable F ∧
        ∃ Tbar ≥ (0 : ℝ), ∀ x : ℝ → E, ODE.IsGlobalForwardODESol F Set.univ (x 0) x →
          ∀ t ≥ Tbar, x t = 0 :=
  Iff.rfl

omit [ProperSpace E] in
private lemma antitoneOn_comp_of_lyapunov {F : E → E} {V : E → ℝ} {c₁ c₂ α₁ α₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hV_cont : Continuous V) (hV_pos : V 0 = 0 ∧ ∀ z : E, z ≠ 0 → 0 < V z)
    (hV_deriv : ∀ z : E, z ≠ 0 → ∃ V' : E →L[ℝ] ℝ, HasFDerivAt V V' z ∧
      V' (F z) ≤ -c₁ * (V z) ^ α₁ - c₂ * (V z) ^ α₂)
    {x : ℝ → E} (hx : ODE.IsGlobalForwardODESol F Set.univ (x 0) x) :
    AntitoneOn (V ∘ x) (Ici 0) := by
  have hV_nn : ∀ z : E, 0 ≤ V z := fun z ↦
    (eq_or_ne z 0).elim (fun h ↦ by rw [h]; exact hV_pos.1.ge) fun hz ↦ (hV_pos.2 z hz).le
  refine Real.antitoneOn_of_lowerRightDini_nonpos_off_countable (convex_Ici 0)
    (hV_cont.comp_continuousOn hx.continuousOn) (countable_singleton 0) fun s hs ↦ ?_
  have hs0 : 0 ≤ s := hs.1
  by_cases hxs : x s = 0
  · have hzero : ∀ r ≥ s, x r = 0 := fun r hr ↦ by
      by_contra hxr
      let Z : Set ℝ := {u ∈ Icc s r | V (x u) = 0}
      have hZ_closed : IsClosed Z :=
        (hV_cont.comp_continuousOn
          (hx.continuousOn.mono
            (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hs0)))).preimage_isClosed_of_isClosed
          isClosed_Icc isClosed_singleton
      have hZ_ne : Z.Nonempty := ⟨s, ⟨le_rfl, hr⟩, by rw [hxs, hV_pos.1]⟩
      have hZ_bdd : BddAbove Z := ⟨r, fun _ hu ↦ hu.1.2⟩
      let u₀ : ℝ := sSup Z
      have hu₀ : u₀ ∈ Z := hZ_closed.csSup_mem hZ_ne hZ_bdd
      have hu₀_lt : u₀ < r := lt_of_le_of_ne hu₀.1.2 fun h ↦ by
        have hpos : 0 < V (x r) := hV_pos.2 (x r) hxr
        linarith [h ▸ hu₀.2]
      have hpos_ioc : ∀ u ∈ Ioc u₀ r, x u ≠ 0 := fun u hu hxu ↦
        not_le_of_gt hu.1
          (le_csSup hZ_bdd ⟨⟨hu₀.1.1.trans hu.1.le, hu.2⟩, by rw [hxu, hV_pos.1]⟩)
      have hanti_sub : AntitoneOn (V ∘ x) (Icc u₀ r) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc u₀ r)
          (hV_cont.comp_continuousOn
            (hx.continuousOn.mono fun u hu ↦ hs0.trans (hu₀.1.1.trans hu.1)))
          (fun u hu ↦ ?_) (fun u hu ↦ ?_)
        · rw [interior_Icc] at hu
          obtain ⟨V', hV', _⟩ := hV_deriv (x u) (hpos_ioc u ⟨hu.1, hu.2.le⟩)
          exact (hV'.comp_hasDerivAt u
            (hx.hasDerivAt
              (hs0.trans_lt (hu₀.1.1.trans_lt hu.1)))).differentiableAt.differentiableWithinAt
        · rw [interior_Icc] at hu
          obtain ⟨V', hV', hle'⟩ := hV_deriv (x u) (hpos_ioc u ⟨hu.1, hu.2.le⟩)
          have hd := hV'.comp_hasDerivAt u
            (hx.hasDerivAt (hs0.trans_lt (hu₀.1.1.trans_lt hu.1)))
          rw [hd.deriv]
          have h1 : 0 ≤ c₁ * V (x u) ^ α₁ := mul_nonneg hc₁.le (Real.rpow_nonneg (hV_nn _) _)
          have h2 : 0 ≤ c₂ * V (x u) ^ α₂ := mul_nonneg hc₂.le (Real.rpow_nonneg (hV_nn _) _)
          linarith
      have hle0 : V (x r) ≤ V (x u₀) :=
        hanti_sub ⟨le_rfl, hu₀_lt.le⟩ ⟨hu₀_lt.le, le_rfl⟩ hu₀_lt.le
      have hpos : 0 < V (x r) := hV_pos.2 (x r) hxr
      linarith [hu₀.2]
    have hev : (V ∘ x) =ᶠ[𝓝[Ici s] s] fun _ ↦ (0 : ℝ) :=
      eventually_nhdsWithin_of_forall fun r hr ↦ by simp [hzero r hr, hV_pos.1]
    have hd : HasDerivWithinAt (V ∘ x) 0 (Ici s) s :=
      (hasDerivWithinAt_const s (Ici s) (0 : ℝ)).congr_of_eventuallyEq hev
        (by simp [hxs, hV_pos.1])
    rw [(Real.hasDerivWithinAt_Ioi_iff_dini.mp (hd.mono Ioi_subset_Ici_self)).2]
    exact EReal.coe_nonpos.mpr le_rfl
  · obtain ⟨V', hV', hle'⟩ := hV_deriv (x s) hxs
    have hxd : HasDerivWithinAt x (F (x s)) (Ici s) s :=
      (hx.2.2 s hs0).mono (Ici_subset_Ici.mpr hs0)
    have hd := hV'.comp_hasDerivWithinAt s hxd
    have h1 : 0 ≤ c₁ * V (x s) ^ α₁ := mul_nonneg hc₁.le (Real.rpow_nonneg (hV_nn _) _)
    have h2 : 0 ≤ c₂ * V (x s) ^ α₂ := mul_nonneg hc₂.le (Real.rpow_nonneg (hV_nn _) _)
    rw [(Real.hasDerivWithinAt_Ioi_iff_dini.mp (hd.mono Ioi_subset_Ici_self)).2]
    exact EReal.coe_nonpos.mpr (by linarith)

private lemma add_mul_le_of_le_right_deriv {f : ℝ → ℝ} {a b m : ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hfd : ∀ s ∈ Ico a b, ∃ d : ℝ, HasDerivWithinAt f d (Ici s) s ∧ m ≤ d) :
    f a + m * (b - a) ≤ f b := by
  choose f' hf'_spec using hfd
  have hlin : ∀ s, HasDerivWithinAt (fun r : ℝ ↦ (-m) * r) (-m) (Ici s) s := fun s ↦ by
    simpa only [id_def, mul_one] using ((hasDerivAt_id s).const_mul (-m)).hasDerivWithinAt
  have hbound := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc
    (V := fun s ↦ -f s - (-m) * s)
    (V' := fun s ↦ -(if hs : s ∈ Ico a b then f' s hs else m) - (-m))
    (a := a) (b := b) (lam := 0)
    (hf.neg.sub (continuousOn_const.mul continuousOn_id))
    (fun s hs ↦ by
      simp only [hs, ↓reduceDIte]
      exact (hf'_spec s hs).1.neg.sub (hlin s))
    (fun s hs ↦ by
      simp only [hs, ↓reduceDIte]
      have hge := (hf'_spec s hs).2
      linarith)
    ⟨hab, le_rfl⟩
  simp only [zero_mul, neg_zero, Real.exp_zero, mul_one] at hbound
  linarith

/-- **Lemma 3** (Section 2.3, Lemma 1 of Polyakov 2012): if $V$ is continuous, globally
positive definite, radially unbounded, and satisfies
$\dot{V}(t) \le -c_1 V(x(t))^{\alpha_1} - c_2 V(x(t))^{\alpha_2}$ along trajectories of
$\dot{x} = F(x)$ with $c_1, c_2 > 0$, $\alpha_1 \in (0, 1)$, and $\alpha_2 > 1$, then the origin is
globally fixed-time stable and the uniform settling time $\bar{T} := \sup_{x \in E} T(x)$
satisfies the strict upper bound (equation `(8)`)
$$\bar{T} < \frac{1}{c_1(1 - \alpha_1)} + \frac{1}{c_2(\alpha_2 - 1)}.$$ -/
theorem lemma_fxd {F : E → E} {V : E → ℝ} {c₁ c₂ α₁ α₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hα₁₀ : 0 < α₁) (hα₁₁ : α₁ < 1) (hα₂ : 1 < α₂)
    (hV_cont : Continuous V)
    (hV_pos : V 0 = 0 ∧ ∀ z : E, z ≠ 0 → 0 < V z)
    (hV_rad : ∀ R : ℝ, ∃ r > (0 : ℝ), ∀ z : E, r ≤ ‖z‖ → R ≤ V z)
    (hV_deriv : ∀ z : E, z ≠ 0 → ∃ V' : E →L[ℝ] ℝ, HasFDerivAt V V' z ∧
      V' (F z) ≤ -c₁ * (V z) ^ α₁ - c₂ * (V z) ^ α₂) :
    IsGloballyFixedTimeStable F ∧
      ∃ Tbar ≥ (0 : ℝ),
        Tbar < 1 / (c₁ * (1 - α₁)) + 1 / (c₂ * (α₂ - 1)) ∧
        (∀ x : ℝ → E, ODE.IsGlobalForwardODESol F Set.univ (x 0) x →
          (∀ t ≥ Tbar, x t = 0) ∧ settlingTime x 0 ≤ Tbar) ∧
        (∀ sol : E → ℝ → E,
          (∀ x₀ : E, ODE.IsGlobalForwardODESol F Set.univ x₀ (sol x₀)) →
          sSup (Set.range fun x₀ : E ↦ settlingTime (sol x₀) 0) <
            1 / (c₁ * (1 - α₁)) + 1 / (c₂ * (α₂ - 1))) := by
  have hV_nn : ∀ z : E, 0 ≤ V z := fun z ↦
    (eq_or_ne z 0).elim (fun h ↦ by rw [h]; exact hV_pos.1.ge) fun hz ↦ (hV_pos.2 z hz).le
  have hfin_res := lemma_fin hc₁ hα₁₀ hα₁₁ hV_cont hV_pos hV_rad fun z hz ↦ by
    obtain ⟨V', hV', hle'⟩ := hV_deriv z hz
    have h2 : 0 ≤ c₂ * (V z) ^ α₂ := mul_nonneg hc₂.le (Real.rpow_nonneg (hV_nn z) _)
    exact ⟨V', hV', by linarith⟩
  let c₁' : ℝ := c₁ + c₂ * (1 / 2 : ℝ) ^ α₂
  have hc₁'_gt : c₁ < c₁' := by
    dsimp [c₁']
    have : 0 < c₂ * (1 / 2 : ℝ) ^ α₂ := mul_pos hc₂ (Real.rpow_pos_of_pos (by norm_num) _)
    linarith
  let p₁ : ℝ := (1 / 2 : ℝ) ^ (1 - α₁)
  have hp₁_pos : 0 < p₁ := Real.rpow_pos_of_pos (by norm_num) _
  have hp₁_lt : p₁ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (sub_pos.mpr hα₁₁)
  let T_high : ℝ := 1 / (c₂ * (α₂ - 1))
  let T_mid : ℝ := (1 - p₁) / (c₁' * (1 - α₁))
  let T_low : ℝ := p₁ / (c₁ * (1 - α₁))
  let Tbar : ℝ := T_high + T_mid + T_low
  have hT_high_pos : 0 < T_high := div_pos zero_lt_one (mul_pos hc₂ (sub_pos.mpr hα₂))
  have hT_mid_pos : 0 < T_mid :=
    div_pos (sub_pos.mpr hp₁_lt) (mul_pos (hc₁.trans hc₁'_gt) (sub_pos.mpr hα₁₁))
  have hT_low_pos : 0 < T_low := div_pos hp₁_pos (mul_pos hc₁ (sub_pos.mpr hα₁₁))
  have hTbar_pos : 0 < Tbar := by dsimp [Tbar]; linarith
  have hTbar_lt : Tbar < 1 / (c₁ * (1 - α₁)) + 1 / (c₂ * (α₂ - 1)) := by
    have hmid_lt : T_mid < (1 - p₁) / (c₁ * (1 - α₁)) :=
      div_lt_div_of_pos_left (sub_pos.mpr hp₁_lt) (mul_pos hc₁ (sub_pos.mpr hα₁₁))
        (mul_lt_mul_of_pos_right hc₁'_gt (sub_pos.mpr hα₁₁))
    have hsum : (1 - p₁) / (c₁ * (1 - α₁)) + T_low = 1 / (c₁ * (1 - α₁)) := by
      dsimp [T_low]; rw [← add_div, sub_add_cancel]
    dsimp [Tbar]
    linarith
  have htraj : ∀ x : ℝ → E, ODE.IsGlobalForwardODESol F Set.univ (x 0) x →
      ∀ t ≥ Tbar, x t = 0 := fun x hx t ht ↦ by
    have hanti := antitoneOn_comp_of_lyapunov hc₁ hc₂ hV_cont hV_pos hV_deriv hx
    -- Phase 1: V (x T_high) ≤ 1
    have hV_high : V (x T_high) ≤ 1 := by
      by_cases h0 : V (x 0) ≤ 1
      · exact (hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr hT_high_pos.le) hT_high_pos.le).trans h0
      · push Not at h0
        by_contra hgt1
        push Not at hgt1
        have hpos_icc : ∀ r ∈ Icc (0 : ℝ) T_high, 1 < V (x r) := fun r hr ↦
          hgt1.trans_le (hanti (mem_Ici.mpr hr.1) (mem_Ici.mpr hT_high_pos.le) hr.2)
        have hne_icc : ∀ r ∈ Icc (0 : ℝ) T_high, x r ≠ 0 := fun r hr hxr ↦ by
          have := hpos_icc r hr
          rw [hxr, hV_pos.1] at this
          linarith
        have hw_cont : ContinuousOn (fun r ↦ V (x r) ^ (1 - α₂)) (Icc 0 T_high) :=
          (hV_cont.comp_continuousOn
            (hx.continuousOn.mono Icc_subset_Ici_self)).rpow_const fun r hr ↦
              Or.inl (zero_lt_one.trans (hpos_icc r hr)).ne'
        have hbound := add_mul_le_of_le_right_deriv hT_high_pos.le hw_cont fun r hr ↦ by
          have hVr : 1 < V (x r) := hpos_icc r (Ico_subset_Icc_self hr)
          have hVr_pos : 0 < V (x r) := zero_lt_one.trans hVr
          obtain ⟨V', hV', hle'⟩ := hV_deriv (x r) (hne_icc r (Ico_subset_Icc_self hr))
          have hxd : HasDerivWithinAt x (F (x r)) (Ici r) r :=
            (hx.2.2 r hr.1).mono (Ici_subset_Ici.mpr hr.1)
          have hvd : HasDerivWithinAt (V ∘ x) (V' (F (x r))) (Ici r) r :=
            hV'.comp_hasDerivWithinAt r hxd
          refine ⟨(1 - α₂) * V (x r) ^ ((1 - α₂) - 1) * V' (F (x r)), ?_, ?_⟩
          · exact (hvd.rpow_const (Or.inl hVr_pos.ne')).congr_deriv (by dsimp; ring)
          · have h1 : 0 ≤ c₁ * V (x r) ^ α₁ := mul_nonneg hc₁.le (Real.rpow_nonneg hVr_pos.le _)
            have hv_le : V' (F (x r)) ≤ -c₂ * V (x r) ^ α₂ := by linarith
            have hneg_coef : (1 - α₂) * V (x r) ^ ((1 - α₂) - 1) ≤ 0 :=
              mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.rpow_pos_of_pos hVr_pos _).le
            have hmul := mul_le_mul_of_nonpos_left hv_le hneg_coef
            have hpow : V (x r) ^ ((1 - α₂) - 1) * V (x r) ^ α₂ = 1 := by
              rw [← Real.rpow_add hVr_pos, show ((1 - α₂) - 1) + α₂ = 0 by ring, Real.rpow_zero]
            calc c₂ * (α₂ - 1)
                = (1 - α₂) * (-c₂) * 1 := by ring
              _ = (1 - α₂) * (-c₂) * (V (x r) ^ ((1 - α₂) - 1) * V (x r) ^ α₂) := by rw [hpow]
              _ = (1 - α₂) * V (x r) ^ ((1 - α₂) - 1) * (-c₂ * V (x r) ^ α₂) := by ring
              _ ≤ (1 - α₂) * V (x r) ^ ((1 - α₂) - 1) * V' (F (x r)) := hmul
        have hprod : c₂ * (α₂ - 1) * (T_high - 0) = 1 := by
          dsimp [T_high]; rw [sub_zero]; field_simp [(mul_pos hc₂ (sub_pos.mpr hα₂)).ne']
        have hw0_pos : 0 < V (x 0) ^ (1 - α₂) := Real.rpow_pos_of_pos (zero_lt_one.trans h0) _
        have hwT_lt : V (x T_high) ^ (1 - α₂) < 1 :=
          Real.rpow_lt_one_of_one_lt_of_neg hgt1 (by linarith)
        linarith
    -- Phase 2: V (x (T_high + T_mid)) ≤ 1 / 2
    let t₁ : ℝ := T_high + T_mid
    have hV_mid : V (x t₁) ≤ 1 / 2 := by
      by_cases h1 : V (x T_high) ≤ 1 / 2
      · exact (hanti (mem_Ici.mpr hT_high_pos.le) (mem_Ici.mpr (by dsimp [t₁]; linarith))
          (by dsimp [t₁]; linarith)).trans h1
      · push Not at h1
        by_contra hgt_half
        push Not at hgt_half
        have hpos_icc : ∀ r ∈ Icc T_high t₁, 1 / 2 < V (x r) := fun r hr ↦
          hgt_half.trans_le (hanti (mem_Ici.mpr (hT_high_pos.le.trans hr.1))
            (mem_Ici.mpr (by dsimp [t₁]; linarith)) hr.2)
        have hle1_icc : ∀ r ∈ Icc T_high t₁, V (x r) ≤ 1 := fun r hr ↦
          (hanti (mem_Ici.mpr hT_high_pos.le)
            (mem_Ici.mpr (hT_high_pos.le.trans hr.1)) hr.1).trans hV_high
        have hne_icc : ∀ r ∈ Icc T_high t₁, x r ≠ 0 := fun r hr hxr ↦ by
          have := hpos_icc r hr
          rw [hxr, hV_pos.1] at this
          linarith
        have hw_cont : ContinuousOn (fun r ↦ -(V (x r) ^ (1 - α₁))) (Icc T_high t₁) :=
          ((hV_cont.comp_continuousOn
            (hx.continuousOn.mono
              (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hT_high_pos.le)))).rpow_const
            fun r hr ↦ Or.inl (lt_trans (by norm_num) (hpos_icc r hr)).ne').neg
        have hbound := add_mul_le_of_le_right_deriv (by dsimp [t₁]; linarith) hw_cont fun r hr ↦ by
          have hr_icc := Ico_subset_Icc_self hr
          have hVr_half : 1 / 2 < V (x r) := hpos_icc r hr_icc
          have hVr_pos : 0 < V (x r) := lt_trans (by norm_num) hVr_half
          have hVr_le1 : V (x r) ≤ 1 := hle1_icc r hr_icc
          obtain ⟨V', hV', hle'⟩ := hV_deriv (x r) (hne_icc r hr_icc)
          have hxd : HasDerivWithinAt x (F (x r)) (Ici r) r :=
            (hx.2.2 r (hT_high_pos.le.trans hr.1)).mono
              (Ici_subset_Ici.mpr (hT_high_pos.le.trans hr.1))
          have hvd : HasDerivWithinAt (V ∘ x) (V' (F (x r))) (Ici r) r :=
            hV'.comp_hasDerivWithinAt r hxd
          have hpow1 : V (x r) ^ α₁ ≤ 1 := Real.rpow_le_one hVr_pos.le hVr_le1 hα₁₀.le
          have hpow2 : (1 / 2 : ℝ) ^ α₂ ≤ V (x r) ^ α₂ :=
            Real.rpow_le_rpow (by norm_num) hVr_half.le (by linarith)
          have hv_le : V' (F (x r)) ≤ -c₁' * V (x r) ^ α₁ := by
            dsimp [c₁']
            nlinarith [mul_nonneg hc₂.le (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) α₂)]
          refine ⟨-((1 - α₁) * V (x r) ^ ((1 - α₁) - 1) * V' (F (x r))), ?_, ?_⟩
          · exact ((hvd.rpow_const (Or.inl hVr_pos.ne')).congr_deriv (by dsimp; ring)).neg
          · have hpos_coef : 0 ≤ (1 - α₁) * V (x r) ^ ((1 - α₁) - 1) :=
              mul_nonneg (sub_pos.mpr hα₁₁).le (Real.rpow_pos_of_pos hVr_pos _).le
            have hmul := mul_le_mul_of_nonneg_left hv_le hpos_coef
            have hpow : V (x r) ^ ((1 - α₁) - 1) * V (x r) ^ α₁ = 1 := by
              rw [← Real.rpow_add hVr_pos, show ((1 - α₁) - 1) + α₁ = 0 by ring, Real.rpow_zero]
            have hstep : (1 - α₁) * V (x r) ^ ((1 - α₁) - 1) * V' (F (x r)) ≤
                -(c₁' * (1 - α₁)) := by
              calc (1 - α₁) * V (x r) ^ ((1 - α₁) - 1) * V' (F (x r))
                  ≤ (1 - α₁) * V (x r) ^ ((1 - α₁) - 1) * (-c₁' * V (x r) ^ α₁) := hmul
                _ = -(c₁' * (1 - α₁)) * (V (x r) ^ ((1 - α₁) - 1) * V (x r) ^ α₁) := by ring
                _ = -(c₁' * (1 - α₁)) := by rw [hpow, mul_one]
            exact le_neg.mpr (by simpa using hstep)
        have hprod : c₁' * (1 - α₁) * (t₁ - T_high) = 1 - p₁ := by
          dsimp [t₁, T_mid]
          rw [add_sub_cancel_left]
          have hc₁'_ne : c₁' ≠ 0 := (hc₁.trans hc₁'_gt).ne'
          have hα₁_ne : 1 - α₁ ≠ 0 := (sub_pos.mpr hα₁₁).ne'
          field_simp [hc₁'_ne, hα₁_ne]
        have hw_high_le : V (x T_high) ^ (1 - α₁) ≤ 1 :=
          Real.rpow_le_one (hV_nn _) hV_high (sub_pos.mpr hα₁₁).le
        have hw_mid_gt : p₁ < V (x t₁) ^ (1 - α₁) :=
          Real.rpow_lt_rpow (by norm_num) hgt_half (sub_pos.mpr hα₁₁)
        linarith
    -- Phase 3: shift trajectory by t₁ and apply finite-time extinction from V (x t₁) ≤ 1 / 2
    let y : ℝ → E := fun s ↦ x (t₁ + s)
    have ht₁_nn : 0 ≤ t₁ := by dsimp [t₁]; linarith
    have hy_sol : ODE.IsGlobalForwardODESol F Set.univ (y 0) y := by
      refine ⟨rfl, fun _ _ ↦ mem_univ _, fun s hs ↦ ?_⟩
      simp only [mem_Ici] at hs
      have hd1 : HasDerivWithinAt (fun r : ℝ ↦ t₁ + r) 1 (Ici 0) s :=
        ((hasDerivAt_id s).const_add t₁).hasDerivWithinAt
      have hd2 : HasDerivWithinAt x (F (x (t₁ + s))) (Ici 0) (t₁ + s) :=
        hx.2.2 (t₁ + s) (mem_Ici.mpr (by linarith))
      have hmaps : MapsTo (fun r : ℝ ↦ t₁ + r) (Ici 0) (Ici 0) := fun r hr ↦ by
        simp only [mem_Ici] at hr ⊢; linarith
      simpa [Function.comp_def, y] using hd2.scomp s hd1 hmaps
    have hV_y0 : V (y 0) ^ (1 - α₁) / (c₁ * (1 - α₁)) ≤ T_low := by
      have hy0_eq : y 0 = x t₁ := by simp [y]
      rw [hy0_eq]
      exact div_le_div_of_nonneg_right
        (Real.rpow_le_rpow (hV_nn _) hV_mid (sub_pos.mpr hα₁₁).le)
        (mul_pos hc₁ (sub_pos.mpr hα₁₁)).le
    have htsub : V (y 0) ^ (1 - α₁) / (c₁ * (1 - α₁)) ≤ t - t₁ := by
      dsimp [Tbar, t₁] at ht hV_y0 ⊢; linarith
    have hy_zero := (hfin_res.2 y hy_sol).1 (t - t₁) htsub
    simpa [y, add_sub_cancel] using hy_zero
  refine ⟨⟨hfin_res.1, Tbar, hTbar_pos.le, htraj⟩, Tbar, hTbar_pos.le, hTbar_lt,
    fun x hx ↦ ⟨htraj x hx, settlingTime_le_of_forall_ge_eq_zero hTbar_pos.le (htraj x hx)⟩,
    fun sol hsol ↦ ?_⟩
  rcases isEmpty_or_nonempty E with hEmp | hNE
  · have hemp_set : (Set.range fun x₀ : E ↦ settlingTime (sol x₀) 0) = ∅ :=
      Set.range_eq_empty _
    rw [hemp_set, Real.sSup_empty]
    exact hTbar_pos.trans hTbar_lt
  · have hbdd : BddAbove (Set.range fun x₀ : E ↦ settlingTime (sol x₀) 0) :=
      ⟨Tbar, by
        rintro _ ⟨x₀, rfl⟩
        have hx₀ : ODE.IsGlobalForwardODESol F Set.univ ((sol x₀) 0) (sol x₀) := by
          simpa [(hsol x₀).apply_zero] using hsol x₀
        exact settlingTime_le_of_forall_ge_eq_zero hTbar_pos.le (htraj (sol x₀) hx₀)⟩
    have hsup_le : sSup (Set.range fun x₀ : E ↦ settlingTime (sol x₀) 0) ≤ Tbar :=
      csSup_le (Set.range_nonempty _) (by
        rintro _ ⟨x₀, rfl⟩
        have hx₀ : ODE.IsGlobalForwardODESol F Set.univ ((sol x₀) 0) (sol x₀) := by
          simpa [(hsol x₀).apply_zero] using hsol x₀
        exact settlingTime_le_of_forall_ge_eq_zero hTbar_pos.le (htraj (sol x₀) hx₀))
    exact hsup_le.trans_lt hTbar_lt

end FixedTimeStability

/-! ### 4. Non-Vacuity and Nonzero Evaluation Witnesses -/

section Witnesses

/-- Nonzero evaluation witness showing `settlingTime` does not collapse via `ENNReal.toReal`. -/
theorem settlingTime_pos_witness :
    0 < settlingTime (fun t : ℝ ↦ if t < 1 then (1 : ℝ) else 0) 0 ∧
      settlingTime (fun t : ℝ ↦ if t < 1 then (1 : ℝ) else 0) 0 = 1 := by
  have hst : PaperLib.ODE.settlingTime (fun t : ℝ ↦ if t < 1 then (1 : ℝ) else 0) 0 =
      ENNReal.ofReal (1 - 0) :=
    PaperLib.ODE.settlingTime_eq_of_first_zero zero_le_one
      (fun t ht ↦ by simp [ht.2]) (fun t ht ↦ by simp [not_lt.mpr ht])
  simp [settlingTime, hst]

/-- Non-degenerate (`EuclideanSpace ℝ (Fin 2)`) unconditional joint-hypothesis witness for
`IsQuadraticLyapunov`, `IsGloballyExpStable`, `isGloballyExpStable_of_quadraticLyapunov`, and
`lemma_exp`. -/
theorem stabilityDefs_fin2_witness :
    let E2 := EuclideanSpace ℝ (Fin 2)
    IsQuadraticLyapunov (fun x : E2 ↦ -x) (fun x : E2 ↦ ‖x‖ ^ 2) 1 1 2 ∧
      IsGloballyExpStable (fun x : E2 ↦ -x) ∧
      (∃ (V : E2 → ℝ) (k₁ k₂ k₃ : ℝ), IsQuadraticLyapunov (fun x : E2 ↦ -x) V k₁ k₂ k₃) := by
  dsimp only
  have hlyap : IsQuadraticLyapunov (fun x : EuclideanSpace ℝ (Fin 2) ↦ -x)
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) 1 1 2 := by
    rw [isQuadraticLyapunov_iff]
    refine ⟨contDiff_id.norm_sq ℝ, zero_lt_one, zero_lt_one, by norm_num, by simp,
      fun x ↦ ⟨by simp, by simp⟩, fun x ↦ ?_⟩
    have hfd : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) x =
        (2 : ℕ) • innerSL ℝ x ∘SL ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) :=
      ((hasFDerivAt_id x).norm_sq).fderiv
    rw [hfd]
    simp [inner_neg_right]
  have hexp : IsGloballyExpStable (fun x : EuclideanSpace ℝ (Fin 2) ↦ -x) :=
    isGloballyExpStable_of_quadraticLyapunov hlyap
  have hLip : LipschitzWith 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ -x) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, neg_sub_neg, norm_sub_rev]
  exact ⟨hlyap, hexp, (lemma_exp hLip contDiff_neg neg_zero).mp hexp⟩

end Witnesses

end Papers.arxiv_2409_11713
