module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alviu Rey Nasir, José Luís Da Silva, Jingle
   Magallanes, Herry Pribawanto Suryawan, Roshin Marielle Nasir-Britos, "A Kuramoto Model for
   the Bound State Aharonov-Bohm Effect", arXiv:2408.06162 (v1),
   https://arxiv.org/abs/2408.06162v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_06162.Model

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Critical Coupling, Generalizations, and Half-Phase Model Analysis

Formalization of Subsections 2.1--2.2 and Section 3 of Nasir et al., *A Kuramoto Model for the
Bound State Aharonov-Bohm Effect* (`arXiv:2408.06162v1`), proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) on the canonical `Dynamics.IsKuramotoSolution` and
`Dynamics.kuramotoFlow` carriers from `PaperLib.Dynamics.CoupledOscillator.Kuramoto`.

## Main declarations
- `Papers.arxiv_2408_06162.criticalCoupling`,
  `Papers.arxiv_2408_06162.criticalCoupling_ab_eq`,
  `Papers.arxiv_2408_06162.abs_alpha_le_half_iff_criticalCoupling`,
  `Papers.arxiv_2408_06162.abs_electronFluxParameter_le_half_iff`:
  critical coupling coefficient and flux-parameter inequality.
- `Papers.arxiv_2408_06162.kuramoto2_phaseLock_exists_iff`,
  `Papers.arxiv_2408_06162.erratum_criticalCoupling_half_not_synchronizing`,
  `Papers.arxiv_2408_06162.erratum_criticalCoupling_at_threshold_not_synchronizing`,
  `Papers.arxiv_2408_06162.erratum_criticalCoupling_refutes_phaseLock`,
  `Papers.arxiv_2408_06162.erratum_kuramoto2_couplingAB_true_bound`,
  `Papers.arxiv_2408_06162.erratum_abKuramoto_no_alpha_half_threshold`,
  `Papers.arxiv_2408_06162.erratum_abKuramoto_refutes_sync`,
  `Papers.arxiv_2408_06162.standing_hypotheses_nonvacuous_subsec2_1`:
  exact phase-locking threshold `|ω₂ - ω₁| ≤ |K|`, synchronization/phase-locking refutations on
  bounded semicircular trajectories, and joint non-vacuity witness on `Dynamics.kuramotoFlow`.
- `Papers.arxiv_2408_06162.IsGeneralABKuramoto2`,
  `Papers.arxiv_2408_06162.criticalCouplingGen`,
  `Papers.arxiv_2408_06162.IsGeneralABKuramotoN`,
  `Papers.arxiv_2408_06162.general_abKuramoto2_coupling_factor_mismatch`,
  `Papers.arxiv_2408_06162.erratum_general_criticalCoupling_not_synchronizing`,
  `Papers.arxiv_2408_06162.erratum_general_criticalCoupling_refutes_sync`,
  `Papers.arxiv_2408_06162.standing_hypotheses_nonvacuous_subsec2_2`:
  unequal-angle and $N$-oscillator generalizations, bounded-angle refutation of generalized
  critical-coupling phase-locking, and joint non-vacuity witness.
- `Papers.arxiv_2408_06162.IsReducedProbKuramotoN`,
  `Papers.arxiv_2408_06162.IsHalfPhaseABKuramotoN`,
  `Papers.arxiv_2408_06162.halfPhaseABKuramotoN_iff_sin_half`,
  `Papers.arxiv_2408_06162.erratum_halfPhase_not_equivalent_generalABKuramotoN`,
  `Papers.arxiv_2408_06162.erratum_halfPhase_refutes_equiv_generalABKuramotoN`,
  `Papers.arxiv_2408_06162.omegaInc_eq_potential_factor`:
  reduced-probability and half-phase formulations, bounded-angle non-equivalence refutation, and
  potential energy factorization.

## Source correspondence (`Nasir_et_al_...tex`, `arXiv:2408.06162v1`)
- Subsection 2.1 (L339--353, Eqs. 21--23): `criticalCoupling`, `criticalCoupling_ab_eq`,
  `abs_alpha_le_half_iff_criticalCoupling`, `abs_electronFluxParameter_le_half_iff`,
  `kuramoto2_phaseLock_exists_iff`, `erratum_criticalCoupling_half_not_synchronizing`,
  `erratum_criticalCoupling_refutes_phaseLock`, `erratum_kuramoto2_couplingAB_true_bound`,
  `erratum_abKuramoto_no_alpha_half_threshold`, `erratum_abKuramoto_refutes_sync`,
  `standing_hypotheses_nonvacuous_subsec2_1`.
- Subsection 2.2 (L355--379, Eqs. 24--28): `IsGeneralABKuramoto2`, `criticalCouplingGen`,
  `criticalCouplingGen_eq`, `IsGeneralABKuramotoN`,
  `general_abKuramoto2_coupling_factor_mismatch`,
  `erratum_general_criticalCoupling_not_synchronizing`,
  `erratum_general_criticalCoupling_refutes_sync`,
  `standing_hypotheses_nonvacuous_subsec2_2`.
- Section 3 (L402--415, Eqs. 30--31, L414): `IsReducedProbKuramotoN`,
  `IsHalfPhaseABKuramotoN`, `halfPhaseABKuramotoN_iff_sin_half`,
  `erratum_halfPhase_not_equivalent_generalABKuramotoN`,
  `erratum_halfPhase_refutes_equiv_generalABKuramotoN`, `omegaInc_eq_potential_factor`.
-/

public section

namespace Papers.arxiv_2408_06162

open Real MeasureTheory PaperLib

/-! ### Auxiliary monotonicity and divergence lemmas -/

private lemma strictMono_and_tendsto_abs_of_deriv_ge {φ φ' : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hderiv : ∀ t : ℝ, HasDerivAt φ (φ' t) t) (hbound : ∀ t : ℝ, c ≤ φ' t) :
    StrictMono φ ∧ Filter.Tendsto (fun t ↦ |φ t|) Filter.atTop Filter.atTop := by
  have hstep : ∀ a b : ℝ, a ≤ b → φ a + c * (b - a) ≤ φ b := by
    intro a b hab
    refine image_le_of_deriv_right_le_deriv_boundary
      (f := fun x ↦ φ a + c * (x - a)) (f' := fun _ ↦ c) (a := a) (b := b)
      (continuousOn_const.add (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)))
      (fun x _ ↦ by
        have hx : HasDerivAt (fun y : ℝ ↦ φ a + c * (y - a)) c x := by
          simpa using (((hasDerivAt_id x).sub_const a).const_mul c).const_add (φ a)
        exact hx.hasDerivWithinAt)
      (by simp)
      (fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hderiv x).hasDerivWithinAt)
      (fun x _ ↦ hbound x)
      ⟨hab, le_rfl⟩
  refine ⟨fun a b hab ↦ ?_, ?_⟩
  · have hmul : 0 < c * (b - a) := mul_pos hc (sub_pos.mpr hab)
    linarith [hstep a b hab.le]
  · have hlin : Filter.Tendsto (fun t : ℝ ↦ φ 0 + c * t) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_left Filter.atTop (φ 0)
        (Filter.tendsto_id.const_mul_atTop hc)
    refine Filter.tendsto_atTop_mono' Filter.atTop ?_ hlin
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
    have h0 := hstep 0 t ht
    rw [sub_zero] at h0
    exact h0.trans (le_abs_self (φ t))

private lemma strictAnti_and_tendsto_abs_of_deriv_le {φ φ' : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hderiv : ∀ t : ℝ, HasDerivAt φ (φ' t) t) (hbound : ∀ t : ℝ, φ' t ≤ -c) :
    StrictAnti φ ∧ Filter.Tendsto (fun t ↦ |φ t|) Filter.atTop Filter.atTop := by
  have hres := strictMono_and_tendsto_abs_of_deriv_ge hc
    (fun t ↦ (hderiv t).fun_neg) (fun t ↦ le_neg.mp (hbound t))
  refine ⟨fun a b hab ↦ neg_lt_neg_iff.mp (hres.1 hab), ?_⟩
  simpa only [abs_neg] using hres.2

private lemma strictMono_or_anti_and_tendsto_abs_of_deriv {φ φ' : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hderiv : ∀ t : ℝ, HasDerivAt φ (φ' t) t)
    (hbound : (∀ t : ℝ, c ≤ φ' t) ∨ (∀ t : ℝ, φ' t ≤ -c)) :
    (StrictMono φ ∨ StrictAnti φ) ∧
      Filter.Tendsto (fun t ↦ |φ t|) Filter.atTop Filter.atTop := by
  rcases hbound with hpos | hneg
  · obtain ⟨hm, ht⟩ := strictMono_and_tendsto_abs_of_deriv_ge hc hderiv hpos
    exact ⟨Or.inl hm, ht⟩
  · obtain ⟨ha, ht⟩ := strictAnti_and_tendsto_abs_of_deriv_le hc hderiv hneg
    exact ⟨Or.inr ha, ht⟩

/-! ### Subsection 2.1: Critical coupling and synchronization refutations -/

section CriticalCoupling

/-- Critical coupling coefficient $K_{\mathrm{critical}} = |\omega_2 - \omega_1| / 2$
posited for two coupled phase oscillators. -/
noncomputable def criticalCoupling (ω₁ ω₂ : ℝ) : ℝ :=
  |ω₂ - ω₁| / 2

/-- Definitional unfolding of `criticalCoupling`. -/
theorem criticalCoupling_def (ω₁ ω₂ : ℝ) :
    criticalCoupling ω₁ ω₂ = |ω₂ - ω₁| / 2 := by
  rfl

/-- Algebraic evaluation of `criticalCoupling` on the opposite-path incident frequencies
$\omega_{\mathrm{inc}}$ yields $|\alpha \dot{\theta}|$, with the $R k \sin(\theta)$ terms
canceling identically. -/
theorem criticalCoupling_ab_eq (α R k : ℝ) (θ θ' : ℝ → ℝ) (t : ℝ) :
    criticalCoupling (omegaInc α R k θ θ' t) (omegaInc α R k (-θ) (-θ') t) = |α * θ' t| := by
  rw [criticalCoupling_def, omegaInc_def, omegaInc_def, Pi.neg_apply, Pi.neg_apply,
    Real.sin_neg]
  have hdiff :
      (α - R * k * -Real.sin (θ t)) * -θ' t - (α - R * k * Real.sin (θ t)) * θ' t =
        -(2 * (α * θ' t)) := by
    ring
  rw [hdiff, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  ring

/-- For nonzero angular speed $\dot{\theta}(t) \neq 0$, the inequality
$|\alpha \dot{\theta}(t)| \le |\mathrm{couplingAB}\,\theta'\,t|$ holds if and only if
$|\alpha| \le 1 / 2$. -/
theorem abs_alpha_le_half_iff_criticalCoupling (α : ℝ) {θ' : ℝ → ℝ} {t : ℝ}
    (hθ' : θ' t ≠ 0) :
    |α * θ' t| ≤ |couplingAB θ' t| ↔ |α| ≤ 1 / 2 := by
  rw [couplingAB_def, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hpos : 0 < |θ' t| := abs_pos.mpr hθ'
  have hmul : |θ' t| / 2 = (1 / 2 : ℝ) * |θ' t| := by ring
  rw [hmul, mul_le_mul_iff_left₀ hpos]

/-- For an electron with flux parameter $\alpha = -1 / n$ ($n \in \mathbb{Z} \setminus \{0\}$),
$|\alpha| \le 1 / 2$ holds if and only if $|n| \ge 2$. -/
theorem abs_electronFluxParameter_le_half_iff {n : ℤ} (hn : n ≠ 0) :
    |(-1 : ℝ) / (n : ℝ)| ≤ 1 / 2 ↔ (2 : ℤ) ≤ |n| := by
  rw [abs_div, abs_neg, abs_one, ← Int.cast_abs]
  have hn_pos : (0 : ℝ) < ((|n| : ℤ) : ℝ) := by exact_mod_cast abs_pos.mpr hn
  rw [div_le_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 2), one_mul, one_mul]
  exact_mod_cast Iff.rfl

/-- Exact two-oscillator Kuramoto phase-locking criterion: for constant frequencies $\omega_0,
\omega_1$ and coupling `K / 2` on the complete graph $K_2$, a phase-locked solution of
`Dynamics.IsKuramotoSolution` exists if and only if $|\omega_1 - \omega_0| \le |K|$. -/
theorem kuramoto2_phaseLock_exists_iff (K : ℝ) (ω : Fin 2 → ℝ) :
    (∃ Θ : ℝ → Fin 2 → ℝ,
      Dynamics.IsKuramotoSolution (⊤ : SimpleGraph (Fin 2)) (K / 2) ω Θ ∧
      ∀ t : ℝ, HasDerivAt (fun s ↦ Θ s 1 - Θ s 0) 0 t) ↔
      |ω 1 - ω 0| ≤ |K| := by
  constructor
  · rintro ⟨Θ, hsol, hlock⟩
    rw [isKuramotoSolution_two_iff] at hsol
    have hdiff := (hsol.2 0).fun_sub (hsol.1 0)
    have heq := hdiff.unique (hlock 0)
    have hKsin : ω 1 - ω 0 = K * Real.sin (Θ 0 1 - Θ 0 0) := by linarith
    rw [hKsin, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg K) (Real.abs_sin_le_one _)
  · intro hle
    by_cases hK : K = 0
    · subst hK
      have hω : ω 1 = ω 0 := by
        rw [abs_zero] at hle
        exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)
      refine ⟨fun t _ ↦ ω 0 * t, ?_, fun t ↦ ?_⟩
      · rw [isKuramotoSolution_two_iff]
        refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
        · simpa [hω] using (hasDerivAt_id t).const_mul (ω 0)
        · simpa [hω] using (hasDerivAt_id t).const_mul (ω 0)
      · simp [hasDerivAt_const]
    · have hKabs : 0 < |K| := abs_pos.mpr hK
      have hdiv : |(ω 1 - ω 0) / K| ≤ 1 := by
        rw [abs_div, div_le_one hKabs]
        exact hle
      obtain ⟨hlow, hhigh⟩ := abs_le.mp hdiv
      let δ : ℝ := Real.arcsin ((ω 1 - ω 0) / K)
      have hsin : K * Real.sin δ = ω 1 - ω 0 := by
        dsimp [δ]
        rw [Real.sin_arcsin hlow hhigh, mul_div_cancel₀ _ hK]
      let Ω : ℝ := (ω 0 + ω 1) / 2
      let Θ : ℝ → Fin 2 → ℝ := fun t i ↦ Ω * t + if i = 0 then 0 else δ
      refine ⟨Θ, ?_, fun t ↦ ?_⟩
      · rw [isKuramotoSolution_two_iff]
        refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
        · have hd : HasDerivAt (fun s ↦ Θ s 0) Ω t := by
            simpa [Θ] using ((hasDerivAt_id t).const_mul Ω).add_const (0 : ℝ)
          refine hd.congr_deriv ?_
          have hsub : Θ t 1 - Θ t 0 = δ := by simp [Θ]
          rw [hsub]
          dsimp [Ω]
          linarith
        · have hd : HasDerivAt (fun s ↦ Θ s 1) Ω t := by
            simpa [Θ] using ((hasDerivAt_id t).const_mul Ω).add_const δ
          refine hd.congr_deriv ?_
          have hsub : Θ t 1 - Θ t 0 = δ := by simp [Θ]
          rw [hsub]
          dsimp [Ω]
          linarith
      · have hconst : (fun s ↦ Θ s 1 - Θ s 0) = fun _ ↦ δ := by
          ext s
          simp [Θ]
        rw [hconst]
        exact hasDerivAt_const t δ

/-- Refutation of the halved critical-coupling synchronization claim: whenever $\omega_0 \neq
\omega_1$ and $|K| < |\omega_1 - \omega_0|$, every solution of the two-oscillator complete-graph
Kuramoto ODE with coupling `K / 2` has strictly monotone, unbounded phase difference
$|\Theta_2(t) - \Theta_1(t)| \to \infty$. -/
theorem erratum_criticalCoupling_half_not_synchronizing {K : ℝ} {ω : Fin 2 → ℝ}
    (hω : ω 0 ≠ ω 1) (hK : |K| < |ω 1 - ω 0|) {Θ : ℝ → Fin 2 → ℝ}
    (hΘ : Dynamics.IsKuramotoSolution (⊤ : SimpleGraph (Fin 2)) (K / 2) ω Θ) :
    (StrictMono (fun t ↦ Θ t 1 - Θ t 0) ∨ StrictAnti (fun t ↦ Θ t 1 - Θ t 0)) ∧
      Filter.Tendsto (fun t ↦ |Θ t 1 - Θ t 0|) Filter.atTop Filter.atTop := by
  rw [isKuramotoSolution_two_iff] at hΘ
  let φ : ℝ → ℝ := fun t ↦ Θ t 1 - Θ t 0
  let φ' : ℝ → ℝ := fun t ↦ (ω 1 - ω 0) - K * Real.sin (φ t)
  have hderiv : ∀ t : ℝ, HasDerivAt φ (φ' t) t := fun t ↦ by
    have h := (hΘ.2 t).fun_sub (hΘ.1 t)
    refine h.congr_deriv ?_
    dsimp [φ, φ']
    ring
  let c : ℝ := |ω 1 - ω 0| - |K|
  have hc : 0 < c := sub_pos.mpr hK
  have hsin_le : ∀ t : ℝ, |K * Real.sin (φ t)| ≤ |K| := fun t ↦ by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg K) (Real.abs_sin_le_one _)
  refine strictMono_or_anti_and_tendsto_abs_of_deriv hc hderiv ?_
  rcases lt_or_gt_of_ne (sub_ne_zero.mpr hω.symm) with hneg | hpos
  · right
    intro t
    have h1 : -|K| ≤ K * Real.sin (φ t) := (abs_le.mp (hsin_le t)).1
    have h2 : ω 1 - ω 0 = -|ω 1 - ω 0| := (abs_of_neg hneg).symm ▸ (neg_neg _).symm
    dsimp [φ', c]
    linarith
  · left
    intro t
    have h1 : K * Real.sin (φ t) ≤ |K| := (abs_le.mp (hsin_le t)).2
    have h2 : ω 1 - ω 0 = |ω 1 - ω 0| := (abs_of_pos hpos).symm
    dsimp [φ', c]
    linarith

/-- Specialization of `erratum_criticalCoupling_half_not_synchronizing` to the posited critical
coupling $K = K_{\mathrm{critical}} = |\omega_1 - \omega_0| / 2$: whenever $\omega_0 \neq
\omega_1$, every Kuramoto solution diverges rather than phase-locking. -/
theorem erratum_criticalCoupling_at_threshold_not_synchronizing {ω : Fin 2 → ℝ}
    (hω : ω 0 ≠ ω 1) {Θ : ℝ → Fin 2 → ℝ}
    (hΘ : Dynamics.IsKuramotoSolution (⊤ : SimpleGraph (Fin 2))
      (criticalCoupling (ω 0) (ω 1) / 2) ω Θ) :
    (StrictMono (fun t ↦ Θ t 1 - Θ t 0) ∨ StrictAnti (fun t ↦ Θ t 1 - Θ t 0)) ∧
      Filter.Tendsto (fun t ↦ |Θ t 1 - Θ t 0|) Filter.atTop Filter.atTop := by
  have hpos : 0 < |ω 1 - ω 0| := abs_pos.mpr (sub_ne_zero.mpr hω.symm)
  have hK : |criticalCoupling (ω 0) (ω 1)| < |ω 1 - ω 0| := by
    rw [criticalCoupling_def, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_abs]
    linarith
  exact erratum_criticalCoupling_half_not_synchronizing hω hK hΘ

/-- Literal refutation of phase-locking at the halved critical coupling: for any two-oscillator
system with distinct natural frequencies $\omega_0 \neq \omega_1$, no phase-locked solution of
`Dynamics.IsKuramotoSolution` exists at coupling $K_{\mathrm{critical}}(\omega_0, \omega_1) / 2$. -/
theorem erratum_criticalCoupling_refutes_phaseLock {ω : Fin 2 → ℝ} (hω : ω 0 ≠ ω 1) :
    ¬ ∃ Θ : ℝ → Fin 2 → ℝ,
      Dynamics.IsKuramotoSolution (⊤ : SimpleGraph (Fin 2))
        (criticalCoupling (ω 0) (ω 1) / 2) ω Θ ∧
      ∀ t : ℝ, HasDerivAt (fun s ↦ Θ s 1 - Θ s 0) 0 t := by
  rw [kuramoto2_phaseLock_exists_iff, criticalCoupling_def, abs_div,
    abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_abs]
  have hpos : 0 < |ω 1 - ω 0| := abs_pos.mpr (sub_ne_zero.mpr hω.symm)
  linarith

/-- True synchronization bound for the two-oscillator Kuramoto ODE with $K = \dot{\theta}(t) / 2$
and $\omega_1, \omega_2 = \omega_{\mathrm{inc}}$: since $|\omega_2 - \omega_1| =
2 |\alpha \dot{\theta}(t)|$ and $|K| = |\dot{\theta}(t)| / 2$, the phase-locking threshold
$|\omega_2 - \omega_1| \le |K|$ holds if and only if $|\alpha| \le 1 / 4$, not
$|\alpha| \le 1 / 2$. -/
theorem erratum_kuramoto2_couplingAB_true_bound (α R k : ℝ) (θ θ' : ℝ → ℝ) (t : ℝ)
    (hθ' : θ' t ≠ 0) :
    |omegaInc α R k (-θ) (-θ') t - omegaInc α R k θ θ' t| = 2 * |α * θ' t| ∧
      (|omegaInc α R k (-θ) (-θ') t - omegaInc α R k θ θ' t| ≤ |couplingAB θ' t| ↔
        |α| ≤ 1 / 4) ∧
      ((∃ Θ : ℝ → Fin 2 → ℝ,
        Dynamics.IsKuramotoSolution (⊤ : SimpleGraph (Fin 2)) (couplingAB θ' t / 2)
          (fun i : Fin 2 ↦
            if i = 0 then omegaInc α R k θ θ' t else omegaInc α R k (-θ) (-θ') t) Θ ∧
        ∀ s : ℝ, HasDerivAt (fun u ↦ Θ u 1 - Θ u 0) 0 s) ↔ |α| ≤ 1 / 4) := by
  have hdiff : |omegaInc α R k (-θ) (-θ') t - omegaInc α R k θ θ' t| = 2 * |α * θ' t| := by
    have hc := criticalCoupling_ab_eq α R k θ θ' t
    rw [criticalCoupling_def] at hc
    linarith
  have hle : |omegaInc α R k (-θ) (-θ') t - omegaInc α R k θ θ' t| ≤ |couplingAB θ' t| ↔
      |α| ≤ 1 / 4 := by
    rw [hdiff, couplingAB_def, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hpos : 0 < |θ' t| := abs_pos.mpr hθ'
    have h1 : 2 * (|α| * |θ' t|) = (2 * |α|) * |θ' t| := by ring
    have h2 : |θ' t| / 2 = (1 / 2 : ℝ) * |θ' t| := by ring
    rw [h1, h2, mul_le_mul_iff_left₀ hpos]
    constructor <;> intro h <;> linarith
  refine ⟨hdiff, hle, ?_⟩
  rw [kuramoto2_phaseLock_exists_iff]
  simpa using hle

/-- In the posited AB-Kuramoto system `IsABKuramotoModel`, the coupling terms cancel identically
so $\dot{\Theta}_2 - \dot{\Theta}_1 = -2 \alpha \dot{\theta}$. Consequently, for any trajectory with
$\alpha \neq 0$ and $\dot{\theta}(t) \neq 0$, there is no phase-locking at time $t$ (even when
$|\alpha| \le 1 / 2$); for strictly monotone $\theta$ on $[0, \infty)$, $|\Theta_2 - \Theta_1|$ is
strictly increasing on $[0, \infty)$ whenever $\Theta_1(0) = \Theta_2(0)$ and $\theta(0) = 0$. -/
theorem erratum_abKuramoto_no_alpha_half_threshold {α R k : ℝ} {θ θ' Θ₁ Θ₂ : ℝ → ℝ}
    (hm : IsABKuramotoModel α R k θ θ' Θ₁ Θ₂)
    (hθ : ∀ t : ℝ, HasDerivAt θ (θ' t) t) (hθ0 : θ 0 = 0) (hΘ0 : Θ₁ 0 = Θ₂ 0) :
    (∀ t : ℝ, HasDerivAt (fun s ↦ Θ₂ s - Θ₁ s) (-2 * α * θ' t) t) ∧
      (∀ t : ℝ, θ t = 0 → Θ₂ t - Θ₁ t = 0) ∧
      (α ≠ 0 → ∀ t : ℝ, θ' t ≠ 0 → ¬ HasDerivAt (fun s ↦ Θ₂ s - Θ₁ s) 0 t) ∧
      (α ≠ 0 → StrictMonoOn θ (Set.Ici 0) →
        StrictMonoOn (fun t ↦ |Θ₂ t - Θ₁ t|) (Set.Ici 0)) := by
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s ↦ Θ₂ s - Θ₁ s) (-2 * α * θ' t) t := fun t ↦ by
    rw [isABKuramotoModel_iff] at hm
    refine ((hm.2 t).fun_sub (hm.1 t)).congr_deriv ?_
    rw [Real.sin_neg]
    ring
  have hconst : ∀ t : ℝ, Θ₂ t - Θ₁ t + 2 * α * θ t = Θ₂ 0 - Θ₁ 0 + 2 * α * θ 0 := fun t ↦ by
    have hz : ∀ s : ℝ, HasDerivAt (fun u ↦ Θ₂ u - Θ₁ u + 2 * α * θ u) 0 s := fun s ↦ by
      refine ((hderiv s).fun_add ((hθ s).const_mul (2 * α))).congr_deriv ?_
      ring
    exact is_const_of_deriv_eq_zero (fun s ↦ (hz s).differentiableAt)
      (fun s ↦ (hz s).deriv) t 0
  have hdiff : ∀ t : ℝ, Θ₂ t - Θ₁ t = -2 * α * θ t := fun t ↦ by
    have h0 := hconst t
    rw [hΘ0, sub_self, hθ0, mul_zero, add_zero] at h0
    linarith
  refine ⟨hderiv, fun t ht ↦ by rw [hdiff t, ht, mul_zero], ?_, ?_⟩
  · intro hα t hθ' hlock
    have heq := (hderiv t).unique hlock
    have hprod : α * θ' t = 0 := by linarith
    rcases mul_eq_zero.mp hprod with h0 | h0
    · exact hα h0
    · exact hθ' h0
  · intro hα hmono a ha b hb hab
    have hθa_nn : 0 ≤ θ a := by
      rw [← hθ0]
      exact hmono.monotoneOn (Set.mem_Ici.mpr le_rfl) ha ha
    have hθ_lt : θ a < θ b := hmono ha hb hab
    change |Θ₂ a - Θ₁ a| < |Θ₂ b - Θ₁ b|
    rw [hdiff a, hdiff b,
      show -2 * α * θ a = -(2 * α) * θ a by ring,
      show -2 * α * θ b = -(2 * α) * θ b by ring,
      abs_mul, abs_mul, abs_of_nonneg hθa_nn, abs_of_nonneg (hθa_nn.trans hθ_lt.le)]
    have hpos : 0 < |-(2 * α)| := abs_pos.mpr (by simp [hα])
    exact mul_lt_mul_of_pos_left hθ_lt hpos

/-- Bounded-angle non-vacuity witness showing that `IsABKuramotoModel` with $\alpha = -1 / 3$
(satisfying $|\alpha| \le 1 / 2$), $R = 1$, $k = 1$, $\theta(0) = 0$,
$\Theta_1(0) = \Theta_2(0) = 0$, $0 \le \theta(t) < \pi$ and $\dot{\theta}(t) > 0$ for all
$t \ge 0$ is genuinely inhabited and fails to phase-lock at every time $t \ge 0$ with strictly
increasing $|\Theta_2 - \Theta_1|$. -/
theorem erratum_abKuramoto_diverges_at_minus_third :
    ∃ (θ θ' Θ₁ Θ₂ : ℝ → ℝ),
      (∀ t : ℝ, HasDerivAt θ (θ' t) t) ∧
      θ 0 = 0 ∧ Θ₁ 0 = 0 ∧ Θ₂ 0 = 0 ∧
      (∀ t : ℝ, θ' t ≠ 0) ∧
      (∀ t ≥ 0, 0 ≤ θ t ∧ θ t < Real.pi) ∧
      IsABKuramotoModel (-1 / 3) 1 1 θ θ' Θ₁ Θ₂ ∧
      |(-1 / 3 : ℝ)| ≤ 1 / 2 ∧
      (∀ t : ℝ, ¬ HasDerivAt (fun s ↦ Θ₂ s - Θ₁ s) 0 t) ∧
      StrictMonoOn (fun t ↦ |Θ₂ t - Θ₁ t|) (Set.Ici 0) := by
  let θ : ℝ → ℝ := fun t ↦ 2 * Real.arctan t
  let θ' : ℝ → ℝ := fun t ↦ 2 / (1 + t ^ 2)
  let Θ₁ : ℝ → ℝ := fun t ↦
    -(1 / 3 : ℝ) * θ t + (Real.cos (θ t) - 1) -
      (3 / 4 : ℝ) * (Real.cos ((2 / 3 : ℝ) * θ t) - 1)
  let Θ₂ : ℝ → ℝ := fun t ↦ Θ₁ t + (2 / 3 : ℝ) * θ t
  have hθ : ∀ t : ℝ, HasDerivAt θ (θ' t) t := fun t ↦
    ((Real.hasDerivAt_arctan t).const_mul (2 : ℝ)).congr_deriv (by dsimp [θ']; ring)
  have hm : IsABKuramotoModel (-1 / 3) 1 1 θ θ' Θ₁ Θ₂ := by
    rw [isABKuramotoModel_iff]
    have hderiv1 : ∀ t : ℝ, HasDerivAt Θ₁
        ((-(1 / 3 : ℝ) - Real.sin (θ t) + (1 / 2 : ℝ) * Real.sin ((2 / 3 : ℝ) * θ t)) *
          θ' t) t := fun t ↦ by
      have ha : HasDerivAt (fun s : ℝ ↦ -(1 / 3 : ℝ) * θ s) (-(1 / 3 : ℝ) * θ' t) t :=
        (hθ t).const_mul (-(1 / 3 : ℝ))
      have hb : HasDerivAt (fun s : ℝ ↦ Real.cos (θ s) - 1) (-Real.sin (θ t) * θ' t) t := by
        simpa using ((Real.hasDerivAt_cos (θ t)).comp t (hθ t)).sub_const (1 : ℝ)
      have hc : HasDerivAt (fun s : ℝ ↦ (3 / 4 : ℝ) * (Real.cos ((2 / 3 : ℝ) * θ s) - 1))
          (-((1 / 2 : ℝ) * Real.sin ((2 / 3 : ℝ) * θ t) * θ' t)) t := by
        have h23 : HasDerivAt (fun s : ℝ ↦ (2 / 3 : ℝ) * θ s) ((2 / 3 : ℝ) * θ' t) t :=
          (hθ t).const_mul (2 / 3 : ℝ)
        have hcos := ((h23.cos).sub_const (1 : ℝ)).const_mul (3 / 4 : ℝ)
        refine hcos.congr_deriv ?_
        ring
      exact ((ha.fun_add hb).fun_sub hc).congr_deriv (by ring)
    refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
    · refine (hderiv1 t).congr_deriv ?_
      have hsub : Θ₂ t - Θ₁ t = (2 / 3 : ℝ) * θ t := by dsimp [Θ₂]; ring
      rw [hsub]
      ring
    · have hderiv2 : HasDerivAt Θ₂
          ((-(1 / 3 : ℝ) - Real.sin (θ t) + (1 / 2 : ℝ) * Real.sin ((2 / 3 : ℝ) * θ t) +
            2 / 3) * θ' t) t := by
        have hlin : HasDerivAt (fun s : ℝ ↦ (2 / 3 : ℝ) * θ s) ((2 / 3 : ℝ) * θ' t) t :=
          (hθ t).const_mul (2 / 3 : ℝ)
        exact ((hderiv1 t).fun_add hlin).congr_deriv (by ring)
      refine hderiv2.congr_deriv ?_
      have hsub : Θ₂ t - Θ₁ t = (2 / 3 : ℝ) * θ t := by dsimp [Θ₂]; ring
      rw [hsub, Real.sin_neg]
      ring
  have hmono_θ : StrictMonoOn θ (Set.Ici 0) := fun a _ b _ hab ↦
    mul_lt_mul_of_pos_left (Real.arctan_strictMono hab) two_pos
  have hθ'_ne : ∀ t : ℝ, θ' t ≠ 0 := fun t ↦ div_ne_zero two_ne_zero (by positivity)
  obtain ⟨_, _, hnolock, hmono_abs⟩ :=
    erratum_abKuramoto_no_alpha_half_threshold hm hθ (by simp [θ]) (by simp [Θ₁, Θ₂, θ])
  refine ⟨θ, θ', Θ₁, Θ₂, hθ, by simp [θ], by simp [Θ₁, θ], by simp [Θ₁, Θ₂, θ], hθ'_ne,
    fun t ht ↦ ⟨mul_nonneg two_pos.le (Real.arctan_nonneg.mpr ht),
      by linarith [Real.arctan_lt_pi_div_two t]⟩,
    hm, by norm_num, fun t ↦ hnolock (by norm_num) t (hθ'_ne t),
    hmono_abs (by norm_num) hmono_θ⟩

/-- Literal refutation of phase-locking in `IsABKuramotoModel` under $|\alpha| \le 1 / 2$:
even under all standing hypotheses ($R > 0$, $k > 0$, $\theta(0) = 0$, $\Theta_1(0) = \Theta_2(0)$,
$0 \le \theta(t) < \pi$ and $\dot{\theta}(t) \neq 0$ for all $t \ge 0$) and $|\alpha| \le 1 / 2$,
`IsABKuramotoModel` exhibits no phase-locking at any time $t \ge 0$. -/
theorem erratum_abKuramoto_refutes_sync :
    ¬ (∀ (α R k : ℝ) (θ θ' Θ₁ Θ₂ : ℝ → ℝ),
      0 < R → 0 < k → α ≠ 0 → |α| ≤ 1 / 2 →
      (∀ t : ℝ, HasDerivAt θ (θ' t) t) → θ 0 = 0 → Θ₁ 0 = Θ₂ 0 →
      (∀ t : ℝ, θ' t ≠ 0) → (∀ t ≥ 0, 0 ≤ θ t ∧ θ t < Real.pi) →
      IsABKuramotoModel α R k θ θ' Θ₁ Θ₂ →
      ∃ t ≥ 0, HasDerivAt (fun s ↦ Θ₂ s - Θ₁ s) 0 t) := by
  intro hall
  obtain ⟨θ, θ', Θ₁, Θ₂, hθ, hθ0, hΘ10, hΘ20, hθ', hbd, hm, hα, hnolock, _⟩ :=
    erratum_abKuramoto_diverges_at_minus_third
  obtain ⟨t, _, ht⟩ := hall (-1 / 3) 1 1 θ θ' Θ₁ Θ₂ zero_lt_one zero_lt_one (by norm_num)
    hα hθ hθ0 (hΘ10.trans hΘ20.symm) hθ' hbd hm
  exact hnolock t ht

/-- Joint non-vacuity witness on `Dynamics.kuramotoFlow` with a bounded semicircular trajectory:
with $\alpha = -1 / 3$, $R = 1$, $k = 1$, $\theta(t) = 2 \arctan(t)$ (so $\theta(0) = 0$,
$0 \le \theta(t) < \pi$ for all $t \ge 0$, and $\dot{\theta}(0) = 2$), and
$K = K_{\mathrm{critical}} = 2 / 3$, all standing hypotheses hold jointly, yet the canonical
Kuramoto flow trajectory fails to phase-lock and diverges monotonically. -/
theorem standing_hypotheses_nonvacuous_subsec2_1 :
    ∃ (α R k K : ℝ) (θ θ' : ℝ → ℝ) (ω : Fin 2 → ℝ) (Θ : ℝ → Fin 2 → ℝ),
      α = -1 / 3 ∧ R = 1 ∧ k = 1 ∧ 0 < R ∧ 0 < k ∧
      (∀ t : ℝ, HasDerivAt θ (θ' t) t) ∧ θ 0 = 0 ∧ (∀ t : ℝ, θ' t ≠ 0) ∧
      (∀ t ≥ 0, 0 ≤ θ t ∧ θ t < Real.pi) ∧
      |α| ≤ 1 / 2 ∧
      ω 0 = omegaInc α R k θ θ' 0 ∧
      ω 1 = omegaInc α R k (-θ) (-θ') 0 ∧
      ω 0 ≠ ω 1 ∧
      K = criticalCoupling (ω 0) (ω 1) ∧
      K = 2 / 3 ∧
      K ≤ |couplingAB θ' 0| ∧
      Θ = (fun t ↦ Dynamics.kuramotoFlow (⊤ : SimpleGraph (Fin 2)) (K / 2) ω t 0) ∧
      Dynamics.IsKuramotoSolution (⊤ : SimpleGraph (Fin 2)) (K / 2) ω Θ ∧
      StrictMono (fun t ↦ Θ t 1 - Θ t 0) ∧
      Filter.Tendsto (fun t ↦ |Θ t 1 - Θ t 0|) Filter.atTop Filter.atTop := by
  let α : ℝ := -1 / 3
  let R : ℝ := 1
  let k : ℝ := 1
  let θ : ℝ → ℝ := fun t ↦ 2 * Real.arctan t
  let θ' : ℝ → ℝ := fun t ↦ 2 / (1 + t ^ 2)
  let ω : Fin 2 → ℝ := fun i ↦
    if i = 0 then omegaInc α R k θ θ' 0 else omegaInc α R k (-θ) (-θ') 0
  let K : ℝ := criticalCoupling (ω 0) (ω 1)
  let Θ : ℝ → Fin 2 → ℝ :=
    fun t ↦ Dynamics.kuramotoFlow (⊤ : SimpleGraph (Fin 2)) (K / 2) ω t 0
  have hθ'0 : θ' 0 = 2 := by norm_num [θ']
  have hω0 : ω 0 = -2 / 3 := by
    simp [ω, omegaInc_def, α, R, k, θ, hθ'0]
    norm_num
  have hω1 : ω 1 = 2 / 3 := by
    simp [ω, omegaInc_def, α, R, k, θ, hθ'0]
    norm_num
  have hK : K = 2 / 3 := by
    dsimp [K]
    rw [criticalCoupling_def, hω0, hω1]
    norm_num
  have hsol : Dynamics.IsKuramotoSolution (⊤ : SimpleGraph (Fin 2)) (K / 2) ω Θ :=
    Dynamics.kuramotoFlow_isKuramotoSolution (⊤ : SimpleGraph (Fin 2)) (K / 2) ω 0
  have hsol' := hsol
  rw [isKuramotoSolution_two_iff] at hsol'
  have hmono_tend : StrictMono (fun t ↦ Θ t 1 - Θ t 0) ∧
      Filter.Tendsto (fun t ↦ |Θ t 1 - Θ t 0|) Filter.atTop Filter.atTop := by
    refine strictMono_and_tendsto_abs_of_deriv_ge
      (φ' := fun t ↦ (ω 1 - ω 0) - K * Real.sin (Θ t 1 - Θ t 0))
      (c := 2 / 3) (by norm_num) (fun t ↦ ?_) (fun t ↦ ?_)
    · exact (hsol'.2 t).fun_sub (hsol'.1 t) |>.congr_deriv (by ring)
    · have hsin : K * Real.sin (Θ t 1 - Θ t 0) ≤ K :=
        mul_le_of_le_one_right (by linarith) (Real.sin_le_one _)
      linarith
  refine ⟨α, R, k, K, θ, θ', ω, Θ, rfl, rfl, rfl, zero_lt_one, zero_lt_one,
    fun t ↦ ((Real.hasDerivAt_arctan t).const_mul (2 : ℝ)).congr_deriv (by dsimp [θ']; ring),
    by simp [θ], fun t ↦ div_ne_zero two_ne_zero (by positivity),
    fun t ht ↦ ⟨mul_nonneg two_pos.le (Real.arctan_nonneg.mpr ht),
      by linarith [Real.arctan_lt_pi_div_two t]⟩,
    by dsimp [α]; norm_num, rfl, rfl, by rw [hω0, hω1]; norm_num, rfl, hK, ?_,
    rfl, hsol, hmono_tend.1, hmono_tend.2⟩
  rw [hK, couplingAB_def, hθ'0]
  norm_num

end CriticalCoupling

/-! ### Subsection 2.2: Unequal-angle and $N$-oscillator generalizations -/

section Generalizations

/-- Unequal-angle two-oscillator AB-Kuramoto ODE system with independent angular coordinates
$\theta_1, \theta_2$. -/
def IsGeneralABKuramoto2 (α R k : ℝ) (θ₁ θ₁' θ₂ θ₂' Θ₁ Θ₂ : ℝ → ℝ) : Prop :=
  (∀ t : ℝ, HasDerivAt Θ₁
    ((α - R * k * Real.sin (θ₁ t) + (1 / 2 : ℝ) * Real.sin (Θ₂ t - Θ₁ t)) * θ₁' t) t) ∧
  (∀ t : ℝ, HasDerivAt Θ₂
    ((α - R * k * Real.sin (θ₂ t) - (1 / 2 : ℝ) * Real.sin (Θ₂ t - Θ₁ t)) * θ₂' t) t)

/-- Definitional unfolding of `IsGeneralABKuramoto2`. -/
theorem isGeneralABKuramoto2_iff (α R k : ℝ) (θ₁ θ₁' θ₂ θ₂' Θ₁ Θ₂ : ℝ → ℝ) :
    IsGeneralABKuramoto2 α R k θ₁ θ₁' θ₂ θ₂' Θ₁ Θ₂ ↔
      (∀ t : ℝ, HasDerivAt Θ₁
        ((α - R * k * Real.sin (θ₁ t) + (1 / 2 : ℝ) * Real.sin (Θ₂ t - Θ₁ t)) * θ₁' t) t) ∧
      (∀ t : ℝ, HasDerivAt Θ₂
        ((α - R * k * Real.sin (θ₂ t) - (1 / 2 : ℝ) * Real.sin (Θ₂ t - Θ₁ t)) * θ₂' t) t) := by
  rfl

/-- Symmetric opposite-path specialization reduces `IsGeneralABKuramoto2` to
`IsABKuramotoModel`. -/
theorem isGeneralABKuramoto2_symm_iff (α R k : ℝ) (θ θ' Θ₁ Θ₂ : ℝ → ℝ) :
    IsGeneralABKuramoto2 α R k θ θ' (-θ) (-θ') Θ₁ Θ₂ ↔
      IsABKuramotoModel α R k θ θ' Θ₁ Θ₂ := by
  rw [isGeneralABKuramoto2_iff, isABKuramotoModel_iff]
  rfl

/-- Generalized critical coupling coefficient $K_{\mathrm{critical,gen}}(t)$ for unequal path
angles $\theta_1, \theta_2$. -/
noncomputable def criticalCouplingGen (α R k : ℝ) (θ₁ θ₁' θ₂ θ₂' : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * |α * (θ₂' t - θ₁' t) - R * k * θ₂' t * Real.sin (θ₂ t) +
    R * k * θ₁' t * Real.sin (θ₁ t)|

/-- Definitional unfolding of `criticalCouplingGen`. -/
theorem criticalCouplingGen_def (α R k : ℝ) (θ₁ θ₁' θ₂ θ₂' : ℝ → ℝ) (t : ℝ) :
    criticalCouplingGen α R k θ₁ θ₁' θ₂ θ₂' t =
      (1 / 2 : ℝ) * |α * (θ₂' t - θ₁' t) - R * k * θ₂' t * Real.sin (θ₂ t) +
        R * k * θ₁' t * Real.sin (θ₁ t)| := by
  rfl

/-- Identification of `criticalCouplingGen` with `criticalCoupling` evaluated on the two
incident phase frequencies $\omega_{\mathrm{inc}, 1}$ and $\omega_{\mathrm{inc}, 2}$. -/
theorem criticalCouplingGen_eq (α R k : ℝ) (θ₁ θ₁' θ₂ θ₂' : ℝ → ℝ) (t : ℝ) :
    criticalCouplingGen α R k θ₁ θ₁' θ₂ θ₂' t =
      criticalCoupling (omegaInc α R k θ₁ θ₁' t) (omegaInc α R k θ₂ θ₂' t) := by
  rw [criticalCouplingGen_def, criticalCoupling_def, omegaInc_def, omegaInc_def]
  have h :
      α * (θ₂' t - θ₁' t) - R * k * θ₂' t * Real.sin (θ₂ t) +
          R * k * θ₁' t * Real.sin (θ₁ t) =
        (α - R * k * Real.sin (θ₂ t)) * θ₂' t -
          (α - R * k * Real.sin (θ₁ t)) * θ₁' t := by
    ring
  rw [h]
  ring

/-- General $N$-oscillator AB-Kuramoto ODE system. -/
def IsGeneralABKuramotoN (N : ℕ) (α R k : ℝ) (θ θ' Θ : ℝ → Fin N → ℝ) : Prop :=
  ∀ (t : ℝ) (i : Fin N),
    HasDerivAt (fun s ↦ Θ s i)
      ((α - R * k * Real.sin (θ t i) +
        (1 / (N : ℝ)) * ∑ j : Fin N, Real.sin (Θ t j - Θ t i)) * θ' t i) t

/-- Definitional unfolding of `IsGeneralABKuramotoN`. -/
theorem isGeneralABKuramotoN_iff (N : ℕ) (α R k : ℝ) (θ θ' Θ : ℝ → Fin N → ℝ) :
    IsGeneralABKuramotoN N α R k θ θ' Θ ↔
      ∀ (t : ℝ) (i : Fin N),
        HasDerivAt (fun s ↦ Θ s i)
          ((α - R * k * Real.sin (θ t i) +
            (1 / (N : ℝ)) * ∑ j : Fin N, Real.sin (Θ t j - Θ t i)) * θ' t i) t := by
  rfl

/-- Exact phase-difference derivative identity for `IsGeneralABKuramoto2`: whenever
$\dot{\theta}_1(t) = -\dot{\theta}_2(t)$, the coupling coefficients $K_1 = \dot{\theta}_1 / 2$
and $K_2 = -\dot{\theta}_2 / 2$ coincide, so the coupling term vanishes identically in
$\dot{\Theta}_2 - \dot{\Theta}_1$. Conversely, in the two-oscillator Kuramoto ODE with uniform
coupling $K$ and incident frequencies $\omega_{\mathrm{inc}}$, any unequal-speed coupling
substitution $K_1 = \dot{\theta}_1 / 2$, $K_2 = -\dot{\theta}_2 / 2$ yields effective coupling
$((K_2 - K_1) / 2)\sin(\Theta_2 - \Theta_1)$ in $\dot{\Theta}_2 - \dot{\Theta}_1$, which vanishes
when $\dot{\theta}_1 = -\dot{\theta}_2$. -/
theorem general_abKuramoto2_phaseDiff_deriv {α R k : ℝ} {θ₁ θ₁' θ₂ θ₂' Θ₁ Θ₂ : ℝ → ℝ}
    {t : ℝ} (hm : IsGeneralABKuramoto2 α R k θ₁ θ₁' θ₂ θ₂' Θ₁ Θ₂)
    (hvel : θ₁' t = -θ₂' t) :
    HasDerivAt (fun s ↦ Θ₂ s - Θ₁ s)
      (omegaInc α R k θ₂ θ₂' t - omegaInc α R k θ₁ θ₁' t) t := by
  rw [isGeneralABKuramoto2_iff] at hm
  refine ((hm.2 t).fun_sub (hm.1 t)).congr_deriv ?_
  rw [omegaInc_def, omegaInc_def, hvel]
  ring

/-- In the standard two-oscillator Kuramoto ODE with asymmetric couplings $K_1 / 2$ and
$K_2 / 2$, the phase difference satisfies
$\dot{\Theta}_2 - \dot{\Theta}_1 = \omega_2 - \omega_1 - ((K_1 + K_2)/2)\sin(\Theta_2 - \Theta_1)$,
whereas substituting $K_1 = \dot{\theta}_1 / 2$ and $K_2 = -\dot{\theta}_2 / 2$ into
`IsGeneralABKuramoto2` yields effective coupling $(\dot{\theta}_1 + \dot{\theta}_2) / 2$ instead
of $(K_1 + K_2) / 2$, which differs by a factor of two (and vanishes when
$\dot{\theta}_1 = -\dot{\theta}_2$). -/
theorem general_abKuramoto2_coupling_factor_mismatch (θ₁' θ₂' : ℝ → ℝ) (t : ℝ)
    (hsum : θ₁' t - θ₂' t ≠ 0) :
    (θ₁' t / 2 + (-θ₂' t) / 2) / 2 ≠ (θ₁' t - θ₂' t) / 2 := by
  intro h
  have hdiff : (θ₁' t - θ₂' t) / 4 = 0 := by linarith
  exact hsum (by linarith)

section
open scoped NNReal

private lemma global_ode_exists_of_lipschitz_bounded {v : ℝ → ℝ → ℝ} {L K : ℝ≥0}
    (hlip : ∀ t : ℝ, LipschitzWith K (v t))
    (hcont : ∀ y : ℝ, Continuous (fun t ↦ v t y))
    (hbound : ∀ t y : ℝ, ‖v t y‖ ≤ (L : ℝ)) :
    ∃ y : ℝ → ℝ, y 0 = 0 ∧ ∀ t : ℝ, HasDerivAt y (v t (y t)) t := by
  have hpl : ∀ n : ℕ, IsPicardLindelof v (tmin := -((n : ℝ) + 1)) (tmax := (n : ℝ) + 1)
      ⟨0, by linarith, by linarith⟩ (0 : ℝ) (L * ((n : ℝ≥0) + 1)) 0 L K := by
    intro n
    refine ⟨fun t _ ↦ (hlip t).lipschitzOnWith, fun x _ ↦ (hcont x).continuousOn,
      fun t _ x _ ↦ hbound t x, ?_⟩
    simp
  have hex : ∀ n : ℕ, ∃ yₙ : ℝ → ℝ, yₙ 0 = 0 ∧
      ∀ t ∈ Set.Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1),
        HasDerivWithinAt yₙ (v t (yₙ t)) (Set.Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1)) t :=
    fun n ↦ (hpl n).exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  choose sol hsol0 hsold using hex
  have hcompat : ∀ m n : ℕ, m ≤ n →
      ∀ t ∈ Set.Icc (-((m : ℝ) + 1)) ((m : ℝ) + 1), sol m t = sol n t := by
    intro m n hmn t ht
    have hmnR : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
    have hsub : Set.Icc (-((m : ℝ) + 1)) ((m : ℝ) + 1) ⊆
        Set.Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1) :=
      Set.Icc_subset_Icc (neg_le_neg hmnR) hmnR
    have ht₀ : (0 : ℝ) ∈ Set.Ioo (-((m : ℝ) + 1)) ((m : ℝ) + 1) := by
      constructor <;> linarith
    have hm_oo : ∀ s ∈ Set.Ioo (-((m : ℝ) + 1)) ((m : ℝ) + 1),
        HasDerivAt (sol m) (v s (sol m s)) s := fun s hs ↦
      (hsold m s (Set.Ioo_subset_Icc_self hs)).hasDerivAt
        (Icc_mem_nhds (by linarith [hs.1]) (by linarith [hs.2]))
    have hn_oo : ∀ s ∈ Set.Ioo (-((m : ℝ) + 1)) ((m : ℝ) + 1),
        HasDerivAt (sol n) (v s (sol n s)) s := fun s hs ↦
      ((hsold n s (hsub (Set.Ioo_subset_Icc_self hs))).mono hsub).hasDerivAt
        (Icc_mem_nhds (by linarith [hs.1]) (by linarith [hs.2]))
    exact ODE_solution_unique_of_mem_Icc (s := fun _ ↦ Set.univ)
      (fun s _ ↦ (hlip s).lipschitzOnWith) ht₀
      (HasDerivWithinAt.continuousOn fun s hs ↦ hsold m s hs) hm_oo (fun _ _ ↦ trivial)
      ((HasDerivWithinAt.continuousOn fun s hs ↦ hsold n s hs).mono hsub) hn_oo
      (fun _ _ ↦ trivial) ((hsol0 m).trans (hsol0 n).symm) ht
  let y : ℝ → ℝ := fun t ↦ sol (Nat.ceil |t|) t
  refine ⟨y, ?_, fun t ↦ ?_⟩
  · simp [y, hsol0 0]
  · let n : ℕ := Nat.ceil |t| + 1
    have ht_lt : |t| < (n : ℝ) := by
      have h1 : |t| ≤ (Nat.ceil |t| : ℝ) := Nat.le_ceil |t|
      have h2 : (Nat.ceil |t| : ℝ) < (n : ℝ) := by
        dsimp [n]
        push_cast
        linarith
      exact lt_of_le_of_lt h1 h2
    have ht_mem : t ∈ Set.Ioo (-((n : ℝ) + 1)) ((n : ℝ) + 1) := by
      obtain ⟨h1, h2⟩ := abs_lt.mp ht_lt
      constructor <;> linarith
    have hev : sol n =ᶠ[nhds t] y := by
      rw [Filter.EventuallyEq, Filter.eventually_iff_exists_mem]
      refine ⟨Set.Ioo (-(n : ℝ)) (n : ℝ), Ioo_mem_nhds (abs_lt.mp ht_lt).1 (abs_lt.mp ht_lt).2,
        fun s hs ↦ ?_⟩
      have hs_abs : |s| ≤ (n : ℝ) := abs_le.mpr ⟨le_of_lt hs.1, le_of_lt hs.2⟩
      have hceil : Nat.ceil |s| ≤ n := Nat.ceil_le.mpr hs_abs
      have hs_sub : s ∈ Set.Icc (-((Nat.ceil |s| : ℝ) + 1)) ((Nat.ceil |s| : ℝ) + 1) := by
        have hcs : |s| ≤ (Nat.ceil |s| : ℝ) := Nat.le_ceil |s|
        obtain ⟨h1, h2⟩ := abs_le.mp hcs
        exact ⟨by linarith, by linarith⟩
      exact (hcompat (Nat.ceil |s|) n hceil s hs_sub).symm
    have hder : HasDerivAt (sol n) (v t (sol n t)) t :=
      (hsold n t (Set.Ioo_subset_Icc_self ht_mem)).hasDerivAt
        (Icc_mem_nhds ht_mem.1 ht_mem.2)
    have hyn : y t = sol n t := (hev.eq_of_nhds).symm
    rw [hyn]
    exact hder.congr_of_eventuallyEq hev.symm

end

/-- Bounded-angle refutation of the generalized critical-coupling threshold: on genuine
semicircular trajectories satisfying $\theta_1(0) = \theta_2(0) = 0$,
$0 \le \theta_1(t) < \pi$ and $-\pi < \theta_2(t) \le 0$ for all $t \ge 0$, unequal angles
$|\theta_1(t)| \neq |\theta_2(t)|$ for all $t > 0$, $\dot{\theta}_1 > 0 > \dot{\theta}_2$,
$\omega_1 \neq \omega_2$, and both $K_1 = \dot{\theta}_1 / 2 \ge K_{\mathrm{critical,gen}}$ and
$K_2 = -\dot{\theta}_2 / 2 \ge K_{\mathrm{critical,gen}}$ for all $t \ge 0$, the constructed
solution of `IsGeneralABKuramoto2` fails to phase-lock at every $t \ge 0$ (having strictly
increasing phase difference on $[0, \infty)$), and moreover at every $t \ge 0$ the frozen
two-oscillator Kuramoto ODE with frequencies $(\omega_{\mathrm{inc}, 1}, \omega_{\mathrm{inc}, 2})$
and coupling $K = K_{\mathrm{critical,gen}}$ has no phase-locked solution. -/
theorem erratum_general_criticalCoupling_not_synchronizing :
    ∃ (α R k : ℝ) (θ₁ θ₁' θ₂ θ₂' Θ₁ Θ₂ : ℝ → ℝ),
      0 < R ∧ 0 < k ∧ α ≠ 0 ∧ |α| ≤ 1 / 2 ∧
      θ₁ 0 = 0 ∧ θ₂ 0 = 0 ∧
      (∀ t ≥ 0, 0 ≤ θ₁ t ∧ θ₁ t < Real.pi) ∧
      (∀ t ≥ 0, -Real.pi < θ₂ t ∧ θ₂ t ≤ 0) ∧
      (∀ t > 0, |θ₁ t| ≠ |θ₂ t|) ∧
      (∀ t : ℝ, HasDerivAt θ₁ (θ₁' t) t) ∧
      (∀ t : ℝ, HasDerivAt θ₂ (θ₂' t) t) ∧
      (∀ t ≥ 0, 0 < θ₁' t ∧ 0 < -θ₂' t) ∧
      (∀ t ≥ 0, omegaInc α R k θ₁ θ₁' t ≠ omegaInc α R k θ₂ θ₂' t) ∧
      (∀ t ≥ 0, criticalCouplingGen α R k θ₁ θ₁' θ₂ θ₂' t ≤ θ₁' t / 2) ∧
      (∀ t ≥ 0, criticalCouplingGen α R k θ₁ θ₁' θ₂ θ₂' t ≤ -θ₂' t / 2) ∧
      IsGeneralABKuramoto2 α R k θ₁ θ₁' θ₂ θ₂' Θ₁ Θ₂ ∧
      StrictMonoOn (fun t ↦ Θ₂ t - Θ₁ t) (Set.Ici 0) ∧
      (∀ t ≥ 0, ¬ HasDerivAt (fun s ↦ Θ₂ s - Θ₁ s) 0 t) ∧
      (∀ t ≥ 0, ¬ ∃ Ψ : ℝ → Fin 2 → ℝ,
        Dynamics.IsKuramotoSolution (⊤ : SimpleGraph (Fin 2))
          (criticalCouplingGen α R k θ₁ θ₁' θ₂ θ₂' t / 2)
          (fun i : Fin 2 ↦
            if i = 0 then omegaInc α R k θ₁ θ₁' t else omegaInc α R k θ₂ θ₂' t) Ψ ∧
        ∀ s : ℝ, HasDerivAt (fun u ↦ Ψ u 1 - Ψ u 0) 0 s) := by
  let α : ℝ := -1 / 3
  let R : ℝ := 1 / 24
  let k : ℝ := 1
  let c : ℝ → ℝ := fun t ↦ Real.arctan t
  let c' : ℝ → ℝ := fun t ↦ 1 / (1 + t ^ 2)
  let θ₁ : ℝ → ℝ := fun t ↦ (3 / 2 : ℝ) * c t
  let θ₁' : ℝ → ℝ := fun t ↦ (3 / 2 : ℝ) * c' t
  let θ₂ : ℝ → ℝ := fun t ↦ -c t
  let θ₂' : ℝ → ℝ := fun t ↦ -c' t
  let A : ℝ → ℝ := fun t ↦
    ((5 / 6 : ℝ) + (1 / 16 : ℝ) * Real.sin (θ₁ t) + (1 / 24 : ℝ) * Real.sin (θ₂ t)) * c' t
  let v : ℝ → ℝ → ℝ := fun t y ↦ A t - (1 / 4 : ℝ) * c' t * Real.sin y
  have hc : ∀ t : ℝ, HasDerivAt c (c' t) t := fun t ↦
    (Real.hasDerivAt_arctan t).congr_deriv (by dsimp [c'])
  have hθ₁ : ∀ t : ℝ, HasDerivAt θ₁ (θ₁' t) t := fun t ↦ (hc t).const_mul (3 / 2 : ℝ)
  have hθ₂ : ∀ t : ℝ, HasDerivAt θ₂ (θ₂' t) t := fun t ↦ (hc t).fun_neg
  have hc'_pos : ∀ t : ℝ, 0 < c' t := fun t ↦ div_pos one_pos (by positivity)
  have hc'_le_one : ∀ t : ℝ, c' t ≤ 1 := fun t ↦ by
    dsimp [c']
    rw [div_le_one (by positivity)]
    nlinarith [sq_nonneg t]
  have hc'_cont : Continuous c' :=
    continuous_const.div (continuous_const.add (continuous_id.pow 2)) fun t ↦ by positivity
  have hlip : ∀ t : ℝ, LipschitzWith 1 (v t) := fun t ↦ by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Real.dist_eq, Real.dist_eq]
    have hvdiff : v t x - v t y = -((1 / 4 : ℝ) * c' t) * (Real.sin x - Real.sin y) := by
      dsimp [v]
      ring
    rw [hvdiff, abs_mul, abs_neg, abs_of_pos (mul_pos (by norm_num) (hc'_pos t))]
    have hsin : |Real.sin x - Real.sin y| ≤ |x - y| := Real.abs_sin_sub_sin_le x y
    have hc1 : (1 / 4 : ℝ) * c' t ≤ 1 := by linarith [hc'_le_one t]
    have hc0 : 0 ≤ (1 / 4 : ℝ) * c' t := mul_nonneg (by norm_num) (hc'_pos t).le
    calc (1 / 4 : ℝ) * c' t * |Real.sin x - Real.sin y|
        ≤ (1 / 4 : ℝ) * c' t * |x - y| := mul_le_mul_of_nonneg_left hsin hc0
      _ ≤ 1 * |x - y| := mul_le_mul_of_nonneg_right hc1 (abs_nonneg (x - y))
  have hcont_v : ∀ y : ℝ, Continuous (fun t ↦ v t y) := fun y ↦ by
    have hθ₁_cont : Continuous θ₁ :=
      continuous_const.mul (continuous_iff_continuousAt.mpr fun t ↦ (hc t).continuousAt)
    have hθ₂_cont : Continuous θ₂ :=
      (continuous_iff_continuousAt.mpr fun t ↦ (hc t).continuousAt).neg
    have hA_cont : Continuous A :=
      ((continuous_const.add (continuous_const.mul (Real.continuous_sin.comp hθ₁_cont))).add
        (continuous_const.mul (Real.continuous_sin.comp hθ₂_cont))).mul hc'_cont
    exact hA_cont.sub ((continuous_const.mul hc'_cont).mul continuous_const)
  have hbound_v : ∀ t y : ℝ, ‖v t y‖ ≤ ((2 : NNReal) : ℝ) := fun t y ↦ by
    rw [Real.norm_eq_abs]
    have h1 : -1 ≤ Real.sin (θ₁ t) := Real.neg_one_le_sin _
    have h2 : Real.sin (θ₁ t) ≤ 1 := Real.sin_le_one _
    have h3 : -1 ≤ Real.sin (θ₂ t) := Real.neg_one_le_sin _
    have h4 : Real.sin (θ₂ t) ≤ 1 := Real.sin_le_one _
    have hc0 : 0 ≤ c' t := (hc'_pos t).le
    have hc1 : c' t ≤ 1 := hc'_le_one t
    have hA_le : |A t| ≤ (15 / 16 : ℝ) * c' t := by
      dsimp [A]
      rw [abs_mul, abs_of_nonneg hc0]
      refine mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) hc0
    have hv_abs : |v t y| ≤ |A t| + (1 / 4 : ℝ) * c' t := by
      dsimp [v]
      have hterm : |(1 / 4 : ℝ) * c' t * Real.sin y| ≤ (1 / 4 : ℝ) * c' t := by
        calc |(1 / 4 : ℝ) * c' t * Real.sin y|
            = |(1 / 4 : ℝ) * c' t| * |Real.sin y| := abs_mul _ _
          _ = (1 / 4 : ℝ) * c' t * |Real.sin y| := by
              rw [abs_of_nonneg (mul_nonneg (by norm_num) hc0)]
          _ ≤ (1 / 4 : ℝ) * c' t * 1 := by
              gcongr
              exact Real.abs_sin_le_one _
          _ = (1 / 4 : ℝ) * c' t := by ring
      exact (abs_sub (A t) ((1 / 4 : ℝ) * c' t * Real.sin y)).trans (by linarith)
    have hsum : |A t| + (1 / 4 : ℝ) * c' t ≤ (2 : ℝ) := by nlinarith
    exact le_trans hv_abs (by exact_mod_cast hsum)
  obtain ⟨Δ, _, hΔ_ode⟩ :=
    global_ode_exists_of_lipschitz_bounded (L := (2 : NNReal)) (K := (1 : NNReal))
      hlip hcont_v hbound_v
  let g : ℝ → ℝ := fun s ↦
    (α - R * k * Real.sin (θ₁ s) + (1 / 2 : ℝ) * Real.sin (Δ s)) * θ₁' s
  let Θ₁ : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, g s
  let Θ₂ : ℝ → ℝ := fun t ↦ Θ₁ t + Δ t
  have hg_cont : Continuous g := by
    have hθ₁_cont : Continuous θ₁ :=
      continuous_const.mul (continuous_iff_continuousAt.mpr fun t ↦ (hc t).continuousAt)
    have hΔ_cont : Continuous Δ :=
      continuous_iff_continuousAt.mpr fun t ↦ (hΔ_ode t).continuousAt
    exact ((continuous_const.sub (continuous_const.mul (Real.continuous_sin.comp hθ₁_cont))).add
      (continuous_const.mul (Real.continuous_sin.comp hΔ_cont))).mul
      (continuous_const.mul hc'_cont)
  have hΘ₁_deriv : ∀ t : ℝ, HasDerivAt Θ₁ (g t) t := fun t ↦
    (hg_cont.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hm : IsGeneralABKuramoto2 α R k θ₁ θ₁' θ₂ θ₂' Θ₁ Θ₂ := by
    rw [isGeneralABKuramoto2_iff]
    refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
    · refine (hΘ₁_deriv t).congr_deriv ?_
      have hsub : Θ₂ t - Θ₁ t = Δ t := by dsimp [Θ₂]; ring
      rw [hsub]
    · refine ((hΘ₁_deriv t).fun_add (hΔ_ode t)).congr_deriv ?_
      have hsub : Θ₂ t - Θ₁ t = Δ t := by dsimp [Θ₂]; ring
      rw [hsub]
      dsimp [g, v, A, α, R, k, θ₁', θ₂']
      ring
  have hΔ_pos_deriv : ∀ t : ℝ, HasDerivAt (fun s ↦ Θ₂ s - Θ₁ s) (v t (Δ t)) t := fun t ↦ by
    have hsub : (fun s ↦ Θ₂ s - Θ₁ s) = Δ := funext fun s ↦ by dsimp [Θ₂]; ring
    rw [hsub]
    exact hΔ_ode t
  have hv_lower : ∀ t : ℝ, (23 / 48 : ℝ) * c' t ≤ v t (Δ t) := fun t ↦ by
    have h1 : -1 ≤ Real.sin (θ₁ t) := Real.neg_one_le_sin _
    have h2 : Real.sin (θ₁ t) ≤ 1 := Real.sin_le_one _
    have h3 : -1 ≤ Real.sin (θ₂ t) := Real.neg_one_le_sin _
    have h4 : Real.sin (θ₂ t) ≤ 1 := Real.sin_le_one _
    have h5 : -1 ≤ Real.sin (Δ t) := Real.neg_one_le_sin _
    have h6 : Real.sin (Δ t) ≤ 1 := Real.sin_le_one _
    have hc0 : 0 ≤ c' t := (hc'_pos t).le
    dsimp [v, A]
    nlinarith
  have hω_diff : ∀ t : ℝ, omegaInc α R k θ₂ θ₂' t - omegaInc α R k θ₁ θ₁' t =
      ((5 / 6 : ℝ) + (1 / 24 : ℝ) * Real.sin (θ₂ t) + (1 / 16 : ℝ) * Real.sin (θ₁ t)) * c' t :=
    fun t ↦ by
      rw [omegaInc_def, omegaInc_def]
      dsimp [α, R, k, θ₁', θ₂']
      ring
  have hdiff_bounds : ∀ t : ℝ, (35 / 48 : ℝ) * c' t ≤
      omegaInc α R k θ₂ θ₂' t - omegaInc α R k θ₁ θ₁' t ∧
      omegaInc α R k θ₂ θ₂' t - omegaInc α R k θ₁ θ₁' t ≤ (15 / 16 : ℝ) * c' t := fun t ↦ by
    rw [hω_diff t]
    have h1 : -1 ≤ Real.sin (θ₁ t) := Real.neg_one_le_sin _
    have h2 : Real.sin (θ₁ t) ≤ 1 := Real.sin_le_one _
    have h3 : -1 ≤ Real.sin (θ₂ t) := Real.neg_one_le_sin _
    have h4 : Real.sin (θ₂ t) ≤ 1 := Real.sin_le_one _
    have hc0 : 0 ≤ c' t := (hc'_pos t).le
    constructor <;> nlinarith
  have hcrit : ∀ t : ℝ, criticalCouplingGen α R k θ₁ θ₁' θ₂ θ₂' t ≤ (15 / 32 : ℝ) * c' t :=
    fun t ↦ by
      rw [criticalCouplingGen_eq, criticalCoupling_def]
      obtain ⟨hl, hu⟩ := hdiff_bounds t
      have hc0 : 0 ≤ c' t := (hc'_pos t).le
      have habs : |omegaInc α R k θ₂ θ₂' t - omegaInc α R k θ₁ θ₁' t| ≤ (15 / 16 : ℝ) * c' t :=
        abs_le.mpr ⟨by linarith, hu⟩
      linarith
  have hmono_Δ : StrictMonoOn (fun t ↦ Θ₂ t - Θ₁ t) (Set.Ici 0) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0)
      (fun t _ ↦ (hΔ_pos_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hΔ_pos_deriv t).hasDerivWithinAt) (fun t _ ↦ ?_)
    have hc0 := hc'_pos t
    have hge := hv_lower t
    linarith
  have hnolock : ∀ t ≥ 0, ¬ HasDerivAt (fun s ↦ Θ₂ s - Θ₁ s) 0 t := fun t _ h0 ↦ by
    have heq := (hΔ_pos_deriv t).unique h0
    have hc0 := hc'_pos t
    have hge := hv_lower t
    linarith
  refine ⟨α, R, k, θ₁, θ₁', θ₂, θ₂', Θ₁, Θ₂, by norm_num, by norm_num, by norm_num, by norm_num,
    by simp [θ₁, c], by simp [θ₂, c], ?_, ?_, ?_, hθ₁, hθ₂, ?_, ?_, ?_, ?_, hm, hmono_Δ,
    hnolock, ?_⟩
  · intro t ht
    refine ⟨mul_nonneg (by norm_num) (Real.arctan_nonneg.mpr ht), ?_⟩
    have hpi : Real.arctan t < Real.pi / 2 := Real.arctan_lt_pi_div_two t
    have hpipos : 0 < Real.pi := Real.pi_pos
    dsimp [θ₁, c]
    linarith
  · intro t ht
    have hpi : Real.arctan t < Real.pi / 2 := Real.arctan_lt_pi_div_two t
    have hpipos : 0 < Real.pi := Real.pi_pos
    have hnn : 0 ≤ Real.arctan t := Real.arctan_nonneg.mpr ht
    dsimp [θ₂, c]
    exact ⟨by linarith, by linarith⟩
  · intro t ht
    have hpos : 0 < c t := Real.arctan_pos.mpr ht
    dsimp [θ₁, θ₂]
    rw [abs_of_pos (by positivity), abs_neg, abs_of_pos hpos]
    linarith
  · intro t _
    have hc0 := hc'_pos t
    dsimp [θ₁', θ₂']
    exact ⟨by positivity, by linarith⟩
  · intro t _ h
    have hl := (hdiff_bounds t).1
    have hc0 := hc'_pos t
    rw [h, sub_self] at hl
    linarith
  · intro t _
    calc criticalCouplingGen α R k θ₁ θ₁' θ₂ θ₂' t ≤ (15 / 32 : ℝ) * c' t := hcrit t
      _ ≤ (3 / 2 : ℝ) * c' t / 2 := by linarith [hc'_pos t]
  · intro t _
    have hc0 := hc'_pos t
    calc criticalCouplingGen α R k θ₁ θ₁' θ₂ θ₂' t ≤ (15 / 32 : ℝ) * c' t := hcrit t
      _ ≤ -(-c' t) / 2 := by linarith
  · intro t _ ⟨Ψ, hΨ, hΨ_lock⟩
    have hkur := kuramoto2_phaseLock_exists_iff (criticalCouplingGen α R k θ₁ θ₁' θ₂ θ₂' t)
      (fun i : Fin 2 ↦
        if i = 0 then omegaInc α R k θ₁ θ₁' t else omegaInc α R k θ₂ θ₂' t)
    have hle := hkur.mp ⟨Ψ, hΨ, hΨ_lock⟩
    change |(if (1 : Fin 2) = 0 then omegaInc α R k θ₁ θ₁' t else omegaInc α R k θ₂ θ₂' t) -
        (if (0 : Fin 2) = 0 then omegaInc α R k θ₁ θ₁' t else omegaInc α R k θ₂ θ₂' t)| ≤
      |criticalCouplingGen α R k θ₁ θ₁' θ₂ θ₂' t| at hle
    simp only [Fin.isValue, one_ne_zero, ↓reduceIte] at hle
    have hl := (hdiff_bounds t).1
    have hc0 := hc'_pos t
    have hpos : 0 < omegaInc α R k θ₂ θ₂' t - omegaInc α R k θ₁ θ₁' t := by
      have h1 : 0 < (35 / 48 : ℝ) * c' t := mul_pos (by norm_num) hc0
      exact lt_of_lt_of_le h1 hl
    have hcrit_nn : 0 ≤ criticalCouplingGen α R k θ₁ θ₁' θ₂ θ₂' t := by
      rw [criticalCouplingGen_eq, criticalCoupling_def]
      positivity
    rw [abs_of_pos hpos, abs_of_nonneg hcrit_nn, criticalCouplingGen_eq, criticalCoupling_def,
      abs_of_pos hpos] at hle
    linarith

/-- Literal refutation of the generalized critical-coupling synchronization threshold on the
standing bounded semicircular domain ($0 \le \theta_1(t) < \pi$, $-\pi < \theta_2(t) \le 0$ for
all $t \ge 0$, $\theta_1(0) = \theta_2(0) = 0$): even with $K_1, K_2 \ge K_{\mathrm{critical,gen}}$
and $\omega_1 \neq \omega_2$ everywhere on $t \ge 0$, neither `IsGeneralABKuramoto2` nor the
frozen-coefficient two-oscillator Kuramoto ODE at $K = K_{\mathrm{critical,gen}}$ is guaranteed
to phase-lock. -/
theorem erratum_general_criticalCoupling_refutes_sync :
    ¬ (∀ (α R k : ℝ) (θ₁ θ₁' θ₂ θ₂' Θ₁ Θ₂ : ℝ → ℝ),
      0 < R → 0 < k → α ≠ 0 → |α| ≤ 1 / 2 →
      θ₁ 0 = 0 → θ₂ 0 = 0 →
      (∀ t ≥ 0, 0 ≤ θ₁ t ∧ θ₁ t < Real.pi) →
      (∀ t ≥ 0, -Real.pi < θ₂ t ∧ θ₂ t ≤ 0) →
      (∀ t > 0, |θ₁ t| ≠ |θ₂ t|) →
      (∀ t : ℝ, HasDerivAt θ₁ (θ₁' t) t) →
      (∀ t : ℝ, HasDerivAt θ₂ (θ₂' t) t) →
      (∀ t ≥ 0, 0 < θ₁' t ∧ 0 < -θ₂' t) →
      (∀ t ≥ 0, omegaInc α R k θ₁ θ₁' t ≠ omegaInc α R k θ₂ θ₂' t) →
      (∀ t ≥ 0, criticalCouplingGen α R k θ₁ θ₁' θ₂ θ₂' t ≤ θ₁' t / 2) →
      (∀ t ≥ 0, criticalCouplingGen α R k θ₁ θ₁' θ₂ θ₂' t ≤ -θ₂' t / 2) →
      IsGeneralABKuramoto2 α R k θ₁ θ₁' θ₂ θ₂' Θ₁ Θ₂ →
      ∃ t ≥ 0, HasDerivAt (fun s ↦ Θ₂ s - Θ₁ s) 0 t) := by
  intro hall
  obtain ⟨α, R, k, θ₁, θ₁', θ₂, θ₂', Θ₁, Θ₂, hR, hk, hα0, hα, h01, h02, hbd1, hbd2, hne,
    hθ₁, hθ₂, hvel, hω, hK1, hK2, hm, _, hnolock, _⟩ :=
    erratum_general_criticalCoupling_not_synchronizing
  obtain ⟨t, ht, hlock⟩ := hall α R k θ₁ θ₁' θ₂ θ₂' Θ₁ Θ₂ hR hk hα0 hα h01 h02 hbd1 hbd2 hne
    hθ₁ hθ₂ hvel hω hK1 hK2 hm
  exact hnolock t ht hlock

/-- Standing-hypothesis non-vacuity witness for Subsection 2.2: `IsGeneralABKuramoto2` is
jointly inhabited on genuine unequal semicircular trajectories with $\theta_1(0) = \theta_2(0) = 0$,
$0 \le \theta_1(t) < \pi$, $-\pi < \theta_2(t) \le 0$, $|\theta_1(t)| \neq |\theta_2(t)|$ for
all $t > 0$, $\dot{\theta}_1(t) > 0 > \dot{\theta}_2(t)$, and
$K_1, K_2 \ge K_{\mathrm{critical,gen}}$ for all $t \ge 0$. -/
theorem standing_hypotheses_nonvacuous_subsec2_2 :
    ∃ (α R k : ℝ) (θ₁ θ₁' θ₂ θ₂' Θ₁ Θ₂ : ℝ → ℝ),
      0 < R ∧ 0 < k ∧ α ≠ 0 ∧ |α| ≤ 1 / 2 ∧
      θ₁ 0 = 0 ∧ θ₂ 0 = 0 ∧
      (∀ t ≥ 0, 0 ≤ θ₁ t ∧ θ₁ t < Real.pi) ∧
      (∀ t ≥ 0, -Real.pi < θ₂ t ∧ θ₂ t ≤ 0) ∧
      (∀ t > 0, |θ₁ t| ≠ |θ₂ t|) ∧
      (∀ t : ℝ, HasDerivAt θ₁ (θ₁' t) t) ∧
      (∀ t : ℝ, HasDerivAt θ₂ (θ₂' t) t) ∧
      (∀ t ≥ 0, 0 < θ₁' t ∧ 0 < -θ₂' t) ∧
      (∀ t ≥ 0, criticalCouplingGen α R k θ₁ θ₁' θ₂ θ₂' t ≤ θ₁' t / 2) ∧
      (∀ t ≥ 0, criticalCouplingGen α R k θ₁ θ₁' θ₂ θ₂' t ≤ -θ₂' t / 2) ∧
      IsGeneralABKuramoto2 α R k θ₁ θ₁' θ₂ θ₂' Θ₁ Θ₂ := by
  obtain ⟨α, R, k, θ₁, θ₁', θ₂, θ₂', Θ₁, Θ₂, hR, hk, hα0, hα, h01, h02, hbd1, hbd2, hne,
    hθ₁, hθ₂, hvel, _, hK1, hK2, hm, _, _, _⟩ :=
    erratum_general_criticalCoupling_not_synchronizing
  exact ⟨α, R, k, θ₁, θ₁', θ₂, θ₂', Θ₁, Θ₂, hR, hk, hα0, hα, h01, h02, hbd1, hbd2, hne,
    hθ₁, hθ₂, hvel, hK1, hK2, hm⟩

end Generalizations

/-! ### Section 3: Reduced-probability and half-phase formulations -/

section HalfPhaseDiscussion

/-- Reduced-probability $N$-oscillator Kuramoto ODE with pathway probability $P$ and phase-shift
kernel $f$. -/
def IsReducedProbKuramotoN (N : ℕ) (P : ℝ) (f : ℝ → ℝ)
    (ωIncN ωScattN Θ : ℝ → Fin N → ℝ) : Prop :=
  ∀ (t : ℝ) (i : Fin N),
    HasDerivAt (fun s ↦ P * Θ s i)
      (P * ωIncN t i +
        (P / (N : ℝ)) * ωScattN t i * ∑ j : Fin N, f (P * Θ t j - P * Θ t i)) t

/-- Definitional unfolding of `IsReducedProbKuramotoN`. -/
theorem isReducedProbKuramotoN_iff (N : ℕ) (P : ℝ) (f : ℝ → ℝ)
    (ωIncN ωScattN Θ : ℝ → Fin N → ℝ) :
    IsReducedProbKuramotoN N P f ωIncN ωScattN Θ ↔
      ∀ (t : ℝ) (i : Fin N),
        HasDerivAt (fun s ↦ P * Θ s i)
          (P * ωIncN t i +
            (P / (N : ℝ)) * ωScattN t i * ∑ j : Fin N, f (P * Θ t j - P * Θ t i)) t := by
  rfl

/-- Half-phase $N$-oscillator AB-Kuramoto ODE for $\vartheta_i = \Theta_i / 2$. -/
def IsHalfPhaseABKuramotoN (N : ℕ) (α R k : ℝ) (θ θ' ϑ : ℝ → Fin N → ℝ) : Prop :=
  ∀ (t : ℝ) (i : Fin N),
    HasDerivAt (fun s ↦ ϑ s i)
      ((1 / 2 : ℝ) * (α - R * k * Real.sin (θ t i) +
        (1 / (N : ℝ)) * ∑ j : Fin N, Real.sin (ϑ t j - ϑ t i)) * θ' t i) t

/-- Definitional unfolding of `IsHalfPhaseABKuramotoN`. -/
theorem isHalfPhaseABKuramotoN_iff (N : ℕ) (α R k : ℝ) (θ θ' ϑ : ℝ → Fin N → ℝ) :
    IsHalfPhaseABKuramotoN N α R k θ θ' ϑ ↔
      ∀ (t : ℝ) (i : Fin N),
        HasDerivAt (fun s ↦ ϑ s i)
          ((1 / 2 : ℝ) * (α - R * k * Real.sin (θ t i) +
            (1 / (N : ℝ)) * ∑ j : Fin N, Real.sin (ϑ t j - ϑ t i)) * θ' t i) t := by
  rfl

/-- Specialization of `IsReducedProbKuramotoN` at $P = 1 / 2$, $f = \sin$,
$\omega_{\mathrm{inc}, i} = (\alpha - R k \sin \theta_i)\dot{\theta}_i$, and
$\omega_{\mathrm{scatt}, i} = \dot{\theta}_i$ recovers `IsHalfPhaseABKuramotoN` for
$\vartheta_i = \Theta_i / 2$. -/
theorem isReducedProbKuramotoN_half_sin_iff (N : ℕ) (α R k : ℝ)
    (θ θ' Θ : ℝ → Fin N → ℝ) :
    IsReducedProbKuramotoN N (1 / 2) Real.sin
        (fun t i ↦ omegaInc α R k (fun s ↦ θ s i) (fun s ↦ θ' s i) t) θ' Θ ↔
      IsHalfPhaseABKuramotoN N α R k θ θ' (fun s i ↦ Θ s i / 2) := by
  rw [isReducedProbKuramotoN_iff, isHalfPhaseABKuramotoN_iff]
  refine forall₂_congr fun t i ↦ ?_
  have hfun : (fun s ↦ (1 / 2 : ℝ) * Θ s i) = (fun s ↦ Θ s i / 2) := by
    ext s
    ring
  have hrhs :
      (1 / 2 : ℝ) * omegaInc α R k (fun s ↦ θ s i) (fun s ↦ θ' s i) t +
          ((1 / 2 : ℝ) / (N : ℝ)) * θ' t i *
            ∑ j : Fin N, Real.sin ((1 / 2 : ℝ) * Θ t j - (1 / 2 : ℝ) * Θ t i) =
        (1 / 2 : ℝ) * (α - R * k * Real.sin (θ t i) +
          (1 / (N : ℝ)) * ∑ j : Fin N, Real.sin (Θ t j / 2 - Θ t i / 2)) * θ' t i := by
    rw [omegaInc_def]
    simp_rw [show ∀ j : Fin N, (1 / 2 : ℝ) * Θ t j - (1 / 2 : ℝ) * Θ t i =
      Θ t j / 2 - Θ t i / 2 from fun j ↦ by ring]
    ring
  rw [hfun, hrhs]

/-- Doubling the half-phase ODE for $\vartheta_i = \Theta_i / 2$ yields coupling
$\sin((\Theta_j - \Theta_i) / 2)$ rather than $\sin(\Theta_j - \Theta_i)$. -/
theorem halfPhaseABKuramotoN_iff_sin_half (N : ℕ) (α R k : ℝ) (θ θ' Θ : ℝ → Fin N → ℝ) :
    IsHalfPhaseABKuramotoN N α R k θ θ' (fun s i ↦ Θ s i / 2) ↔
      ∀ (t : ℝ) (i : Fin N),
        HasDerivAt (fun s ↦ Θ s i)
          ((α - R * k * Real.sin (θ t i) +
            (1 / (N : ℝ)) * ∑ j : Fin N, Real.sin ((Θ t j - Θ t i) / 2)) * θ' t i) t := by
  rw [isHalfPhaseABKuramotoN_iff]
  refine forall₂_congr fun t i ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hfun : (fun s ↦ Θ s i) = fun s ↦ 2 * (Θ s i / 2) := by
      ext s
      ring
    rw [hfun]
    refine (h.const_mul 2).congr_deriv ?_
    simp_rw [show ∀ j : Fin N, Θ t j / 2 - Θ t i / 2 = (Θ t j - Θ t i) / 2 from
      fun j ↦ by ring]
    ring
  · refine (h.div_const 2).congr_deriv ?_
    simp_rw [show ∀ j : Fin N, Θ t j / 2 - Θ t i / 2 = (Θ t j - Θ t i) / 2 from
      fun j ↦ by ring]
    ring

/-- Refutation of equivalence between the half-phase AB-Kuramoto system and the full-phase
general $N$-oscillator AB-Kuramoto system on the bounded angular domain $|\theta_i(t)| < \pi$:
for every $N \ge 2$, explicit $C^1$ trajectories with $|\theta_i(t)| < \pi$ everywhere
satisfying `IsHalfPhaseABKuramotoN` fail `IsGeneralABKuramotoN` at $t = 0$ where
$\Theta_1(0) - \Theta_0(0) = \pi / 2$, because $\sin(\pi / 4) \neq \sin(\pi / 2)$. -/
theorem erratum_halfPhase_not_equivalent_generalABKuramotoN {N : ℕ} (hN : 2 ≤ N) :
    ∃ (α R k : ℝ) (θ θ' ϑ Θ : ℝ → Fin N → ℝ),
      0 < R ∧ 0 < k ∧ α ≠ 0 ∧
      (∀ t : ℝ, ∀ i : Fin N, HasDerivAt (fun s ↦ θ s i) (θ' t i) t) ∧
      (∀ i : Fin N, θ 0 i = 0) ∧
      (∀ t : ℝ, ∀ i : Fin N, θ' t i ≠ 0) ∧
      (∀ t : ℝ, ∀ i : Fin N, |θ t i| < Real.pi) ∧
      (∀ s : ℝ, ∀ i : Fin N, Θ s i = 2 * ϑ s i) ∧
      IsHalfPhaseABKuramotoN N α R k θ θ' ϑ ∧
      ¬ IsGeneralABKuramotoN N α R k θ θ' Θ := by
  let i₀ : Fin N := ⟨0, by omega⟩
  let α : ℝ := -1 / 2
  let R : ℝ := 1
  let k : ℝ := 1
  let u : ℝ → ℝ := fun s ↦ Real.arctan s / (N : ℝ)
  let u' : ℝ → ℝ := fun s ↦ (1 / (N : ℝ)) / (1 + s ^ 2)
  let θ : ℝ → Fin N → ℝ := fun s i ↦ if i = i₀ then u s else -(((N : ℝ) - 1) * u s)
  let θ' : ℝ → Fin N → ℝ := fun s i ↦ if i = i₀ then u' s else -((N : ℝ) - 1) * u' s
  let Δ : ℝ → ℝ := fun s ↦
    Real.pi / 4 + ((N : ℝ) / 4) * u s +
      (1 / 2 : ℝ) * (Real.cos (((N : ℝ) - 1) * u s) - Real.cos (u s))
  let g : ℝ → ℝ := fun s ↦
    (1 / 2 : ℝ) * (-1 / 2 - Real.sin (u s) + (((N : ℝ) - 1) / (N : ℝ)) * Real.sin (Δ s)) * u' s
  let ϑ₀ : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, g s
  let ϑ : ℝ → Fin N → ℝ := fun t i ↦ if i = i₀ then ϑ₀ t else ϑ₀ t + Δ t
  let Θ : ℝ → Fin N → ℝ := fun t i ↦ 2 * ϑ t i
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hu : ∀ s : ℝ, HasDerivAt u (u' s) s := fun s ↦
    ((Real.hasDerivAt_arctan s).div_const (N : ℝ)).congr_deriv (by dsimp [u']; ring)
  have hu'_cont : Continuous u' :=
    continuous_const.div (continuous_const.add (continuous_id.pow 2)) fun s ↦ by positivity
  have hθ_deriv : ∀ t : ℝ, ∀ i : Fin N, HasDerivAt (fun s ↦ θ s i) (θ' t i) t := fun t i ↦ by
    dsimp [θ, θ']
    split_ifs
    · exact hu t
    · exact ((hu t).const_mul ((N : ℝ) - 1)).fun_neg.congr_deriv (by ring)
  have hθ'_ne : ∀ t : ℝ, ∀ i : Fin N, θ' t i ≠ 0 := fun t i ↦ by
    have hu'_pos : 0 < u' t := div_pos (one_div_pos.mpr hN_pos) (by positivity)
    dsimp [θ']
    split_ifs
    · exact hu'_pos.ne'
    · have hN1 : (1 : ℝ) ≤ (N : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        linarith
      nlinarith
  have hθ_bound : ∀ t : ℝ, ∀ i : Fin N, |θ t i| < Real.pi := fun t i ↦ by
    have harctan : |Real.arctan t| < Real.pi / 2 := abs_lt.mpr
      ⟨Real.neg_pi_div_two_lt_arctan t, Real.arctan_lt_pi_div_two t⟩
    have hu_abs : |u t| < Real.pi / (2 * (N : ℝ)) := by
      have hdiv : |Real.arctan t| / (N : ℝ) < (Real.pi / 2) / (N : ℝ) :=
        div_lt_div_of_pos_right harctan hN_pos
      rw [show u t = Real.arctan t / (N : ℝ) by rfl, abs_div, abs_of_pos hN_pos]
      rwa [show (Real.pi / 2) / (N : ℝ) = Real.pi / (2 * (N : ℝ)) by ring] at hdiv
    dsimp [θ]
    split_ifs
    · have : Real.pi / (2 * (N : ℝ)) ≤ Real.pi := by
        rw [div_le_iff₀ (by positivity)]
        have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        nlinarith [Real.pi_pos]
      linarith
    · have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
      rw [abs_neg, abs_mul, abs_of_nonneg hN1_pos.le]
      have hmul_lt : ((N : ℝ) - 1) * |u t| < ((N : ℝ) - 1) * (Real.pi / (2 * (N : ℝ))) :=
        mul_lt_mul_of_pos_left hu_abs hN1_pos
      have hbound : ((N : ℝ) - 1) * (Real.pi / (2 * (N : ℝ))) ≤ Real.pi / 2 := by
        rw [show ((N : ℝ) - 1) * (Real.pi / (2 * (N : ℝ))) =
          (((N : ℝ) - 1) / (N : ℝ)) * (Real.pi / 2) by ring]
        have hdiv : ((N : ℝ) - 1) / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr (by linarith)
        nlinarith [Real.pi_pos]
      linarith [Real.pi_pos]
  have hΔ_deriv : ∀ t : ℝ, HasDerivAt Δ
      (((N : ℝ) / 4 + (1 / 2 : ℝ) * Real.sin (u t) -
        ((N : ℝ) - 1) / 2 * Real.sin (((N : ℝ) - 1) * u t)) * u' t) t := fun t ↦ by
    have ha : HasDerivAt (fun s : ℝ ↦ Real.pi / 4 + ((N : ℝ) / 4) * u s)
        (((N : ℝ) / 4) * u' t) t :=
      ((hu t).const_mul ((N : ℝ) / 4)).const_add (Real.pi / 4)
    have hb : HasDerivAt (fun s : ℝ ↦ Real.cos (((N : ℝ) - 1) * u s))
        (-Real.sin (((N : ℝ) - 1) * u t) * (((N : ℝ) - 1) * u' t)) t :=
      ((hu t).const_mul ((N : ℝ) - 1)).cos
    have hc : HasDerivAt (fun s : ℝ ↦ Real.cos (u s)) (-Real.sin (u t) * u' t) t := (hu t).cos
    refine (ha.fun_add ((hb.fun_sub hc).const_mul (1 / 2 : ℝ))).congr_deriv ?_
    ring
  have hg_cont : Continuous g := by
    have hu_cont : Continuous u := continuous_iff_continuousAt.mpr fun t ↦ (hu t).continuousAt
    have hΔ_cont : Continuous Δ :=
      continuous_iff_continuousAt.mpr fun t ↦ (hΔ_deriv t).continuousAt
    exact (continuous_const.mul ((continuous_const.sub (Real.continuous_sin.comp hu_cont)).add
      (continuous_const.mul (Real.continuous_sin.comp hΔ_cont)))).mul hu'_cont
  have hϑ₀_deriv : ∀ t : ℝ, HasDerivAt ϑ₀ (g t) t := fun t ↦
    (hg_cont.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hsum_other : ∀ (a : ℝ),
      ∑ j : Fin N, (if j = i₀ then (0 : ℝ) else a) = ((N : ℝ) - 1) * a := fun a ↦ by
    have hsplit : ∑ j : Fin N, (if j = i₀ then (0 : ℝ) else a) =
        ∑ j : Fin N, (a - if j = i₀ then a else 0) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> ring
    rw [hsplit, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    ring
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  have hhalf : IsHalfPhaseABKuramotoN N α R k θ θ' ϑ := by
    rw [isHalfPhaseABKuramotoN_iff]
    intro t i
    by_cases hi : i = i₀
    · subst hi
      have hfun : (fun s ↦ ϑ s i₀) = ϑ₀ := by
        ext s
        simp [ϑ]
      rw [hfun]
      refine (hϑ₀_deriv t).congr_deriv ?_
      have hsin_sum : ∑ j : Fin N, Real.sin (ϑ t j - ϑ t i₀) =
          ((N : ℝ) - 1) * Real.sin (Δ t) := by
        calc
          ∑ j : Fin N, Real.sin (ϑ t j - ϑ t i₀)
              = ∑ j : Fin N, if j = i₀ then (0 : ℝ) else Real.sin (Δ t) := by
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                by_cases hj : j = i₀
                · simp [hj]
                · simp [ϑ, hj]
          _ = ((N : ℝ) - 1) * Real.sin (Δ t) := hsum_other (Real.sin (Δ t))
      rw [hsin_sum]
      dsimp [g, α, R, k, θ, θ']
      ring
    · have hfun : (fun s ↦ ϑ s i) = fun s ↦ ϑ₀ s + Δ s := by
        ext s
        simp [ϑ, hi]
      rw [hfun]
      refine ((hϑ₀_deriv t).fun_add (hΔ_deriv t)).congr_deriv ?_
      have hsin_sum : ∑ j : Fin N, Real.sin (ϑ t j - ϑ t i) = -Real.sin (Δ t) := by
        have hcongr : ∑ j : Fin N, Real.sin (ϑ t j - ϑ t i) =
            ∑ j : Fin N, if j = i₀ then -Real.sin (Δ t) else 0 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hj : j = i₀
          · subst hj
            simp [ϑ, hi, Real.sin_neg]
          · simp [ϑ, hj, hi]
        rw [hcongr, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]
      rw [hsin_sum]
      dsimp [g, α, R, k, θ, θ']
      simp only [hi, ↓reduceIte, Real.sin_neg]
      field_simp [hN_ne]
      ring
  refine ⟨α, R, k, θ, θ', ϑ, Θ, zero_lt_one, zero_lt_one, by norm_num, hθ_deriv,
    fun i ↦ by dsimp [θ, u]; split_ifs <;> simp, hθ'_ne, hθ_bound, fun s i ↦ rfl, hhalf,
    fun hgen ↦ ?_⟩
  rw [isGeneralABKuramotoN_iff] at hgen
  have h1 : HasDerivAt (fun s ↦ Θ s i₀) (2 * g 0) 0 := by
    have hfun : (fun s ↦ Θ s i₀) = fun s ↦ 2 * ϑ₀ s := by
      ext s
      simp [Θ, ϑ]
    rw [hfun]
    exact (hϑ₀_deriv 0).const_mul 2
  have h2 := hgen 0 i₀
  have heq := h1.unique h2
  have hu0 : u 0 = 0 := by simp [u]
  have hΔ0 : Δ 0 = Real.pi / 4 := by simp [Δ, hu0]
  have hsin_sum0 : ∑ j : Fin N, Real.sin (Θ 0 j - Θ 0 i₀) = ((N : ℝ) - 1) := by
    calc
      ∑ j : Fin N, Real.sin (Θ 0 j - Θ 0 i₀)
          = ∑ j : Fin N, if j = i₀ then (0 : ℝ) else (1 : ℝ) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            by_cases hj : j = i₀
            · simp [hj]
            · simp only [Θ, ϑ, hj, ↓reduceIte, hΔ0]
              rw [show 2 * (ϑ₀ 0 + Real.pi / 4) - 2 * ϑ₀ 0 = Real.pi / 2 by ring,
                Real.sin_pi_div_two]
      _ = ((N : ℝ) - 1) * 1 := hsum_other 1
      _ = (N : ℝ) - 1 := mul_one _
  rw [hsin_sum0] at heq
  dsimp [g, α, R, k, θ, θ'] at heq
  simp only [hu0, Real.sin_zero, hΔ0] at heq
  have hu'0 : u' 0 ≠ 0 := div_ne_zero (one_div_ne_zero hN_ne) (by norm_num)
  have heq' :
      2 * ((1 / 2 : ℝ) * (-1 / 2 - 0 + ((N : ℝ) - 1) / (N : ℝ) * Real.sin (Real.pi / 4))) =
        (-1 / 2 - 0 + (1 / (N : ℝ)) * ((N : ℝ) - 1)) := by
    exact mul_right_cancel₀ hu'0 (by linarith)
  have hN1_ne : (N : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hratio : (((N : ℝ) - 1) / (N : ℝ)) * Real.sin (Real.pi / 4) =
      (((N : ℝ) - 1) / (N : ℝ)) * 1 := by
    linear_combination heq'
  have hsin4 : Real.sin (Real.pi / 4) = 1 :=
    mul_left_cancel₀ (div_ne_zero hN1_ne hN_ne) hratio
  rw [Real.sin_pi_div_four] at hsin4
  have hsq : Real.sqrt 2 = 2 := by linarith
  have h24 : (2 : ℝ) = 4 := by
    have := congrArg (fun x : ℝ ↦ x ^ 2) hsq
    norm_num [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at this
  norm_num at h24

/-- Literal refutation of equivalence between the half-phase $N$-oscillator equation and the
general $N$-oscillator equation on the bounded angular domain $|\theta_i(t)| < \pi$ for every
$N \ge 2$. -/
theorem erratum_halfPhase_refutes_equiv_generalABKuramotoN {N : ℕ} (hN : 2 ≤ N) :
    ¬ (∀ (α R k : ℝ) (θ θ' ϑ Θ : ℝ → Fin N → ℝ),
      0 < R → 0 < k → α ≠ 0 →
      (∀ t : ℝ, ∀ i : Fin N, HasDerivAt (fun s ↦ θ s i) (θ' t i) t) →
      (∀ i : Fin N, θ 0 i = 0) →
      (∀ t : ℝ, ∀ i : Fin N, θ' t i ≠ 0) →
      (∀ t : ℝ, ∀ i : Fin N, |θ t i| < Real.pi) →
      (∀ s : ℝ, ∀ i : Fin N, Θ s i = 2 * ϑ s i) →
      IsHalfPhaseABKuramotoN N α R k θ θ' ϑ →
      IsGeneralABKuramotoN N α R k θ θ' Θ) := by
  intro hall
  obtain ⟨α, R, k, θ, θ', ϑ, Θ, hR, hk, hα, hθ, hθ0, hθ', hθ_bd, hΘ, hhalf, hnot⟩ :=
    erratum_halfPhase_not_equivalent_generalABKuramotoN hN
  exact hnot (hall α R k θ θ' ϑ Θ hR hk hα hθ hθ0 hθ' hθ_bd hΘ hhalf)

/-- Potential-energy factorization of the incident phase frequency: for $\alpha \neq 0$,
$(1 - k y / \alpha) (\alpha \dot{\theta}) = (\alpha - R k \sin \theta)\dot{\theta}$ with
$y = R \sin \theta$. -/
theorem omegaInc_eq_potential_factor {α : ℝ} (hα : α ≠ 0) (R k θ θ' : ℝ) :
    (1 - k * (R * Real.sin θ) / α) * (α * θ') = (α - R * k * Real.sin θ) * θ' := by
  field_simp [hα]

/-- Evaluation form of `omegaInc_eq_potential_factor` for `omegaInc`. -/
theorem omegaInc_eq_potential_factor_eval {α : ℝ} (hα : α ≠ 0) (R k : ℝ)
    (θ θ' : ℝ → ℝ) (t : ℝ) :
    omegaInc α R k θ θ' t = (1 - k * (R * Real.sin (θ t)) / α) * (α * θ' t) := by
  rw [omegaInc_def, omegaInc_eq_potential_factor hα]

end HalfPhaseDiscussion

end Papers.arxiv_2408_06162
