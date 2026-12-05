module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernhard Aigner, Marcus Waurick, "A simple
   way to well-posedness in H1 of a delay differential equation from cell biology",
   arXiv:2406.06630, https://arxiv.org/abs/2406.06630, DOI:
   https://doi.org/10.1016/j.jde.2025.113241. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.SobolevDelay.Basic
public import Papers.arxiv_2406_06630.Assumptions
public import Papers.arxiv_2406_06630.Characteristics
public import Papers.arxiv_2406_06630.MaturationDelay

import TauCeti.MeasureTheory.Function.Jacobian.OneDim

/-!
# Inverse Characteristic Time and Change of Variables

Given `IsBasicAssumptions I J x₁ x₂ b ε K q β d g` with backward time horizon $h = b / K$,
this module defines the inverse characteristic time $s_\varphi : [x_1, x_2] \to [0, \tau(\varphi)]$
solving $y_\varphi(s_\varphi(u)) = u$ for $u \in [x_1, x_2]$, proves its endpoint identities, strict
monotonicity, Lipschitz continuity in $u$ and in $\varphi$, establishes the exact
change-of-variables equivalence and integral identity relating
$\int_0^{\tau(\varphi)} f(y_\varphi(s), \varphi(-s))\,ds$ to
$\int_{x_1}^{x_2} \frac{f(u, \varphi(-s_\varphi(u)))}{g(u, \varphi(-s_\varphi(u)))}\,du$, and
verifies `charTime` explicitly on `bioMaturationSpeed`.

## Main declarations

* `Papers.arxiv_2406_06630.existsUnique_charFlow_eq_of_mem_Icc`,
  `Papers.arxiv_2406_06630.charTime`,
  `Papers.arxiv_2406_06630.charTime_def`,
  `Papers.arxiv_2406_06630.charTime_mem_Icc`,
  `Papers.arxiv_2406_06630.charTime_mem_Icc_horizon`,
  `Papers.arxiv_2406_06630.charFlow_charTime`,
  `Papers.arxiv_2406_06630.eq_charTime_of_charFlow_eq`,
  `Papers.arxiv_2406_06630.charTime_charFlow`,
  `Papers.arxiv_2406_06630.charTime_x₂`,
  `Papers.arxiv_2406_06630.charTime_x₁`,
  `Papers.arxiv_2406_06630.charFlow_image_Icc`: inverse characteristic time $s_\varphi$ and
  bijection properties between $[0, \tau(\varphi)]$ and $[x_1, x_2]$.
* `Papers.arxiv_2406_06630.strictAntiOn_charTime`,
  `Papers.arxiv_2406_06630.continuousOn_charTime`,
  `Papers.arxiv_2406_06630.abs_charTime_sub_le`: monotonicity, `(1 / ε)`-Lipschitz continuity
  in maturity, and continuous dependence on $\varphi$.
* `Papers.arxiv_2406_06630.integrableOn_charFlow_iff_charTime`,
  `Papers.arxiv_2406_06630.intervalIntegrable_charFlow_iff_charTime`,
  `Papers.arxiv_2406_06630.integral_charFlow_eq_integral_charTime`,
  `Papers.arxiv_2406_06630.intervalIntegrable_comp_charFlow_iff_charTime`,
  `Papers.arxiv_2406_06630.integral_comp_charFlow_eq_integral_charTime`: one-dimensional
  change-of-variables formulas along `charFlow` and `charTime`.
* `Papers.arxiv_2406_06630.charTime_bio_zero`: explicit inverse characteristic time
  $s_0(u) = (1 - u) / 2$ for `bioMaturationSpeed`.

## Source correspondence

* Source: Bernhard Aigner and Marcus Waurick, *A simple way to well-posedness in $H^1$ of a delay
  differential equation from cell biology*, `arXiv:2406.06630`.
* Supports `\label{DefG}` (line 188) and the repaired proof of `\label{GLip}` (lines 458–521) via
  change of variables from characteristic time $s \in [0, \tau(\varphi)]$ to maturity
  $u \in [x_1, x_2]$.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2406_06630

/-! ### 1. Inverse Characteristic Time `charTime` ($s_\varphi : [x_1, x_2] \to [0, \tau]$) -/

section CharacteristicTime

variable {I J : Set ℝ} {x₁ x₂ b ε K : ℝ} {q β : ℝ → ℝ} {d g : ℝ × ℝ → ℝ}
  (h_basic : IsBasicAssumptions I J x₁ x₂ b ε K q β d g)

/-- Existence and uniqueness of the inverse characteristic time
$s_\varphi(u) \in [0, \tau(\varphi)]$ for $u \in [x_1, x_2]$. -/
theorem existsUnique_charFlow_eq_of_mem_Icc (φ : C(Icc (-maturationHorizon b K) 0, ℝ))
    (hφI : ∀ s : Icc (-maturationHorizon b K) 0, φ s ∈ I) {u : ℝ} (hu : u ∈ Icc x₁ x₂) :
    ∃! s ∈ Icc 0 (maturationDelay h_basic φ hφI), charFlow h_basic φ hφI s = u := by
  have hsub : Icc 0 (maturationDelay h_basic φ hφI) ⊆ Icc 0 (maturationHorizon b K) :=
    Icc_subset_Icc_right (maturationDelay_lt_horizon h_basic φ hφI).le
  have hu_mem : u ∈ Icc (charFlow h_basic φ hφI (maturationDelay h_basic φ hφI))
      (charFlow h_basic φ hφI 0) := by
    rw [charFlow_maturationDelay_eq, charFlow_zero]; exact hu
  obtain ⟨s, hs_Icc, hs_eq⟩ := intermediate_value_Icc' (maturationDelay_pos h_basic φ hφI).le
    ((continuousOn_charFlow h_basic φ hφI).mono hsub) hu_mem
  exact ⟨s, ⟨hs_Icc, hs_eq⟩, fun t ⟨ht_Icc, ht_eq⟩ ↦
    ((strictAntiOn_charFlow h_basic φ hφI).mono hsub).injOn ht_Icc hs_Icc (ht_eq.trans hs_eq.symm)⟩

/-- Inverse characteristic time $s_\varphi(u) \in [0, \tau(\varphi)]$ solving
`charFlow h_basic φ hφI (charTime h_basic φ hφI u) = u` for $u \in [x_1, x_2]$ (extended by
clamping `u` to `[x₁, x₂]`). -/
def charTime (φ : C(Icc (-maturationHorizon b K) 0, ℝ))
    (hφI : ∀ s : Icc (-maturationHorizon b K) 0, φ s ∈ I) (u : ℝ) : ℝ :=
  (existsUnique_charFlow_eq_of_mem_Icc h_basic φ hφI
    (projIcc x₁ x₂ h_basic.lt_x.le u).2).choose

variable (φ : C(Icc (-maturationHorizon b K) 0, ℝ))
  (hφI : ∀ s : Icc (-maturationHorizon b K) 0, φ s ∈ I)

/-- Definitional unfolding lemma for `charTime`. -/
theorem charTime_def (u : ℝ) :
    charTime h_basic φ hφI u = (existsUnique_charFlow_eq_of_mem_Icc h_basic φ hφI
      (projIcc x₁ x₂ h_basic.lt_x.le u).2).choose := by rfl

/-- `charTime` takes values in `[0, maturationDelay h_basic φ hφI]`. -/
theorem charTime_mem_Icc (u : ℝ) :
    charTime h_basic φ hφI u ∈ Icc 0 (maturationDelay h_basic φ hφI) :=
  (existsUnique_charFlow_eq_of_mem_Icc h_basic φ hφI
    (projIcc x₁ x₂ h_basic.lt_x.le u).2).choose_spec.1.1

/-- `charTime` takes values in `[0, maturationHorizon b K]`. -/
theorem charTime_mem_Icc_horizon (u : ℝ) :
    charTime h_basic φ hφI u ∈ Icc 0 (maturationHorizon b K) :=
  Icc_subset_Icc_right (maturationDelay_lt_horizon h_basic φ hφI).le
    (charTime_mem_Icc h_basic φ hφI u)

/-- Right-inverse identity `charFlow (charTime u) = u` on `[x₁, x₂]`. -/
@[simp, grind =]
theorem charFlow_charTime {u : ℝ} (hu : u ∈ Icc x₁ x₂) :
    charFlow h_basic φ hφI (charTime h_basic φ hφI u) = u := by
  exact ((existsUnique_charFlow_eq_of_mem_Icc h_basic φ hφI
    (projIcc x₁ x₂ h_basic.lt_x.le u).2).choose_spec.1.2).trans
    (congrArg Subtype.val (projIcc_of_mem h_basic.lt_x.le hu))

/-- Uniqueness characterization of `charTime h_basic φ hφI u` on `[0, τ(φ)]`. -/
theorem eq_charTime_of_charFlow_eq {u s : ℝ} (hu : u ∈ Icc x₁ x₂)
    (hs : s ∈ Icc 0 (maturationDelay h_basic φ hφI))
    (hseq : charFlow h_basic φ hφI s = u) :
    s = charTime h_basic φ hφI u :=
  ((strictAntiOn_charFlow h_basic φ hφI).mono
    (Icc_subset_Icc_right (maturationDelay_lt_horizon h_basic φ hφI).le)).injOn hs
    (charTime_mem_Icc h_basic φ hφI u) (hseq.trans (charFlow_charTime h_basic φ hφI hu).symm)

/-- Left-inverse identity `charTime (charFlow s) = s` on `[0, τ(φ)]`. -/
@[simp, grind =]
theorem charTime_charFlow {s : ℝ} (hs : s ∈ Icc 0 (maturationDelay h_basic φ hφI)) :
    charTime h_basic φ hφI (charFlow h_basic φ hφI s) = s := by
  have hsub : Icc 0 (maturationDelay h_basic φ hφI) ⊆ Icc 0 (maturationHorizon b K) :=
    Icc_subset_Icc_right (maturationDelay_lt_horizon h_basic φ hφI).le
  have hanti := (strictAntiOn_charFlow h_basic φ hφI).antitoneOn
  have hlow := hanti (hsub hs) (maturationDelay_mem_Icc h_basic φ hφI) hs.2
  have hhigh := hanti (left_mem_Icc.mpr h_basic.pos_horizon.le) (hsub hs) hs.1
  rw [charFlow_maturationDelay_eq] at hlow; rw [charFlow_zero] at hhigh
  exact (eq_charTime_of_charFlow_eq h_basic φ hφI ⟨hlow, hhigh⟩ hs rfl).symm

/-- Endpoint value `charTime h_basic φ hφI x₂ = 0`. -/
@[simp, grind =]
theorem charTime_x₂ : charTime h_basic φ hφI x₂ = 0 := by
  simpa only [charFlow_zero] using charTime_charFlow h_basic φ hφI
    (left_mem_Icc.mpr (maturationDelay_pos h_basic φ hφI).le)

/-- Endpoint value `charTime h_basic φ hφI x₁ = maturationDelay h_basic φ hφI`. -/
@[simp, grind =]
theorem charTime_x₁ : charTime h_basic φ hφI x₁ = maturationDelay h_basic φ hφI := by
  simpa only [charFlow_maturationDelay_eq] using charTime_charFlow h_basic φ hφI
    (right_mem_Icc.mpr (maturationDelay_pos h_basic φ hφI).le)

/-- Image identity `charFlow '' Icc 0 (τ(φ)) = Icc x₁ x₂`. -/
@[simp, grind =]
theorem charFlow_image_Icc :
    charFlow h_basic φ hφI '' Icc 0 (maturationDelay h_basic φ hφI) = Icc x₁ x₂ := by
  refine subset_antisymm ?_ ?_
  · rintro u ⟨s, hs, rfl⟩
    have hsub : Icc 0 (maturationDelay h_basic φ hφI) ⊆ Icc 0 (maturationHorizon b K) :=
      Icc_subset_Icc_right (maturationDelay_lt_horizon h_basic φ hφI).le
    have hanti := (strictAntiOn_charFlow h_basic φ hφI).antitoneOn
    have hlow := hanti (hsub hs) (maturationDelay_mem_Icc h_basic φ hφI) hs.2
    have hhigh := hanti (left_mem_Icc.mpr h_basic.pos_horizon.le) (hsub hs) hs.1
    rw [charFlow_maturationDelay_eq] at hlow
    rw [charFlow_zero] at hhigh
    exact ⟨hlow, hhigh⟩
  · intro u hu
    exact ⟨charTime h_basic φ hφI u, charTime_mem_Icc h_basic φ hφI u,
      charFlow_charTime h_basic φ hφI hu⟩

/-- `charTime` is strictly decreasing on `[x₁, x₂]`. -/
theorem strictAntiOn_charTime : StrictAntiOn (charTime h_basic φ hφI) (Icc x₁ x₂) := by
  intro u₁ hu₁ u₂ hu₂ hlt
  by_contra hle
  have hcmp := (strictAntiOn_charFlow h_basic φ hφI).antitoneOn
    (charTime_mem_Icc_horizon h_basic φ hφI u₁) (charTime_mem_Icc_horizon h_basic φ hφI u₂)
    (le_of_not_gt hle)
  rw [charFlow_charTime h_basic φ hφI hu₁, charFlow_charTime h_basic φ hφI hu₂] at hcmp
  linarith

/-- Continuity of `charTime` on `[x₁, x₂]` (in fact `(1 / ε)`-Lipschitz). -/
theorem continuousOn_charTime : ContinuousOn (charTime h_basic φ hφI) (Icc x₁ x₂) := by
  have hlip : LipschitzOnWith (⟨1 / ε, div_nonneg zero_le_one h_basic.pos_eps.le⟩ : ℝ≥0)
      (charTime h_basic φ hφI) (Icc x₁ x₂) := by
    refine LipschitzOnWith.of_dist_le_mul fun u₁ hu₁ u₂ hu₂ ↦ ?_
    have hcoer := eps_mul_abs_sub_le_abs_charFlow_sub h_basic φ hφI
      (charTime_mem_Icc_horizon h_basic φ hφI u₁) (charTime_mem_Icc_horizon h_basic φ hφI u₂)
    rw [charFlow_charTime h_basic φ hφI hu₁, charFlow_charTime h_basic φ hφI hu₂] at hcoer
    change |charTime h_basic φ hφI u₁ - charTime h_basic φ hφI u₂| ≤ (1 / ε) * |u₁ - u₂|
    rw [one_div_mul_eq_div, le_div_iff₀ h_basic.pos_eps, mul_comm]
    exact hcoer
  exact hlip.continuousOn

/-- Lipschitz dependence of `charTime` on the history `φ` in `C([-h, 0], ℝ)`. -/
theorem abs_charTime_sub_le (φ ψ : C(Icc (-maturationHorizon b K) 0, ℝ))
    (hφI : ∀ s : Icc (-maturationHorizon b K) 0, φ s ∈ I)
    (hψI : ∀ s : Icc (-maturationHorizon b K) 0, ψ s ∈ I) {L_g : ℝ≥0}
    (hg_lip : LipschitzOnWith L_g g (J ×ˢ I)) {u : ℝ} (hu : u ∈ Icc x₁ x₂) :
    |charTime h_basic φ hφI u - charTime h_basic ψ hψI u| ≤
      ((L_g : ℝ) * maturationHorizon b K * Real.exp ((L_g : ℝ) * maturationHorizon b K) / ε) *
        ‖φ - ψ‖ := by
  set s₁ := charTime h_basic φ hφI u
  set s₂ := charTime h_basic ψ hψI u
  have hs₁ := charTime_mem_Icc_horizon h_basic φ hφI u
  have hs₂ := charTime_mem_Icc_horizon h_basic ψ hψI u
  have hcoer := eps_mul_abs_sub_le_abs_charFlow_sub h_basic ψ hψI hs₁ hs₂
  have heq_u : charFlow h_basic ψ hψI s₂ = charFlow h_basic φ hφI s₁ := by
    rw [charFlow_charTime h_basic ψ hψI hu, charFlow_charTime h_basic φ hφI hu]
  rw [heq_u, abs_sub_comm (charFlow h_basic ψ hψI s₁)] at hcoer
  have hflow := abs_charFlow_sub_le h_basic φ ψ hφI hψI hg_lip hs₁
  have hs₁_exp : (L_g : ℝ) * ‖φ - ψ‖ * s₁ * Real.exp ((L_g : ℝ) * s₁) ≤
      (L_g : ℝ) * ‖φ - ψ‖ * maturationHorizon b K *
        Real.exp ((L_g : ℝ) * maturationHorizon b K) := by
    have hnn : 0 ≤ (L_g : ℝ) * ‖φ - ψ‖ := by positivity
    exact mul_le_mul (mul_le_mul_of_nonneg_left hs₁.2 hnn)
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs₁.2 L_g.coe_nonneg))
      (Real.exp_pos _).le (mul_nonneg hnn h_basic.pos_horizon.le)
  rw [div_mul_eq_mul_div, le_div_iff₀ h_basic.pos_eps, mul_comm]
  linarith [hcoer, hflow, hs₁_exp]

end CharacteristicTime

/-! ### 2. Change-of-Variables Formula Along `charFlow` and `charTime` -/

section ChangeOfVariables

variable {I J : Set ℝ} {x₁ x₂ b ε K : ℝ} {q β : ℝ → ℝ} {d g : ℝ × ℝ → ℝ}
  (h_basic : IsBasicAssumptions I J x₁ x₂ b ε K q β d g)
  (φ : C(Icc (-maturationHorizon b K) 0, ℝ))
  (hφI : ∀ s : Icc (-maturationHorizon b K) 0, φ s ∈ I)

private lemma hasDerivWithinAt_charFlow_Icc_tau {s : ℝ}
    (hs : s ∈ Icc 0 (maturationDelay h_basic φ hφI)) :
    HasDerivWithinAt (charFlow h_basic φ hφI)
      (-g (charFlow h_basic φ hφI s, φ (backTime h_basic.pos_horizon.le s)))
      (Icc 0 (maturationDelay h_basic φ hφI)) s := by
  have hsub : Icc 0 (maturationDelay h_basic φ hφI) ⊆ Icc 0 (maturationHorizon b K) :=
    Icc_subset_Icc_right (maturationDelay_lt_horizon h_basic φ hφI).le
  have hs_h := hsub hs
  have hd := (hasDerivWithinAt_charFlow h_basic φ hφI hs_h).mono hsub
  have hback := backTime_of_mem h_basic.pos_horizon.le ⟨neg_le_neg hs_h.2, neg_nonpos.mpr hs_h.1⟩
  simpa only [hback] using hd

private lemma g_charFlow_ne_zero {s : ℝ}
    (hs : s ∈ Icc 0 (maturationDelay h_basic φ hφI)) :
    -g (charFlow h_basic φ hφI s, φ (backTime h_basic.pos_horizon.le s)) ≠ 0 := by
  have hsub : Icc 0 (maturationDelay h_basic φ hφI) ⊆ Icc 0 (maturationHorizon b K) :=
    Icc_subset_Icc_right (maturationDelay_lt_horizon h_basic φ hφI).le
  have hpos := h_basic.pos_eps.trans_le
    (h_basic.eps_le_g (charFlow_mem_closedBall h_basic φ hφI (hsub hs))
      (hφI (backTime h_basic.pos_horizon.le s)))
  linarith

private lemma abs_neg_g_mul_div_charTime (F : ℝ → ℝ) {s : ℝ}
    (hs : s ∈ Icc 0 (maturationDelay h_basic φ hφI)) :
    |-g (charFlow h_basic φ hφI s, φ (backTime h_basic.pos_horizon.le s))| •
        (F (charFlow h_basic φ hφI s) /
          g (charFlow h_basic φ hφI s,
            φ (backTime h_basic.pos_horizon.le
              (charTime h_basic φ hφI (charFlow h_basic φ hφI s))))) =
      F (charFlow h_basic φ hφI s) := by
  have hsub : Icc 0 (maturationDelay h_basic φ hφI) ⊆ Icc 0 (maturationHorizon b K) :=
    Icc_subset_Icc_right (maturationDelay_lt_horizon h_basic φ hφI).le
  have hg_pos : 0 < g (charFlow h_basic φ hφI s, φ (backTime h_basic.pos_horizon.le s)) :=
    h_basic.pos_eps.trans_le
      (h_basic.eps_le_g (charFlow_mem_closedBall h_basic φ hφI (hsub hs))
        (hφI (backTime h_basic.pos_horizon.le s)))
  rw [charTime_charFlow h_basic φ hφI hs, abs_neg, abs_of_pos hg_pos, smul_eq_mul,
    mul_div_cancel₀ _ hg_pos.ne']

/-- Change-of-variables integrability equivalence between `[x₁, x₂]` and `[0, τ(φ)]`. -/
theorem integrableOn_charFlow_iff_charTime (F : ℝ → ℝ) :
    IntegrableOn
        (fun u ↦ F u / g (u, φ (backTime h_basic.pos_horizon.le (charTime h_basic φ hφI u))))
        (Icc x₁ x₂) volume ↔
      IntegrableOn (fun s ↦ F (charFlow h_basic φ hφI s))
        (Icc 0 (maturationDelay h_basic φ hφI)) volume := by
  have hsub : Icc 0 (maturationDelay h_basic φ hφI) ⊆ Icc 0 (maturationHorizon b K) :=
    Icc_subset_Icc_right (maturationDelay_lt_horizon h_basic φ hφI).le
  have hiff := MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
    (f := charFlow h_basic φ hφI)
    (f' := fun s ↦ -g (charFlow h_basic φ hφI s, φ (backTime h_basic.pos_horizon.le s)))
    measurableSet_Icc (fun s hs ↦ hasDerivWithinAt_charFlow_Icc_tau h_basic φ hφI hs)
    ((strictAntiOn_charFlow h_basic φ hφI).mono hsub).injOn
    (fun u ↦ F u / g (u, φ (backTime h_basic.pos_horizon.le (charTime h_basic φ hφI u))))
  rw [charFlow_image_Icc] at hiff
  refine hiff.trans (integrableOn_congr_fun (fun s hs ↦ ?_) measurableSet_Icc)
  exact abs_neg_g_mul_div_charTime h_basic φ hφI F hs

/-- Change-of-variables interval-integrability equivalence between `x₁..x₂` and `0..τ(φ)`. -/
theorem intervalIntegrable_charFlow_iff_charTime (F : ℝ → ℝ) :
    IntervalIntegrable
        (fun u ↦ F u / g (u, φ (backTime h_basic.pos_horizon.le (charTime h_basic φ hφI u))))
        volume x₁ x₂ ↔
      IntervalIntegrable (fun s ↦ F (charFlow h_basic φ hφI s))
        volume 0 (maturationDelay h_basic φ hφI) := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h_basic.lt_x.le,
    intervalIntegrable_iff_integrableOn_Ioc_of_le (maturationDelay_pos h_basic φ hφI).le,
    ← integrableOn_Icc_iff_integrableOn_Ioc, ← integrableOn_Icc_iff_integrableOn_Ioc]
  exact integrableOn_charFlow_iff_charTime h_basic φ hφI F

/-- One-dimensional change-of-variables formula along `charFlow`:
`∫ s in 0..τ(φ), F (y_φ s) = ∫ u in x₁..x₂, F u / g (u, φ (backTime h (charTime u)))`. -/
theorem integral_charFlow_eq_integral_charTime (F : ℝ → ℝ) :
    ∫ s in (0 : ℝ)..maturationDelay h_basic φ hφI, F (charFlow h_basic φ hφI s) =
      ∫ u in x₁..x₂,
        F u / g (u, φ (backTime h_basic.pos_horizon.le (charTime h_basic φ hφI u))) := by
  have hcov := MeasureTheory.integral_image_eq_integral_abs_deriv_smul_of_ne_zero
    (f := charFlow h_basic φ hφI)
    (f' := fun s ↦ -g (charFlow h_basic φ hφI s, φ (backTime h_basic.pos_horizon.le s)))
    (convex_Icc 0 (maturationDelay h_basic φ hφI))
    (fun s hs ↦ hasDerivWithinAt_charFlow_Icc_tau h_basic φ hφI hs)
    (fun s hs ↦ g_charFlow_ne_zero h_basic φ hφI hs)
    (fun u ↦ F u / g (u, φ (backTime h_basic.pos_horizon.le (charTime h_basic φ hφI u))))
  rw [charFlow_image_Icc] at hcov
  have hrhs : ∫ u in Icc x₁ x₂,
        F u / g (u, φ (backTime h_basic.pos_horizon.le (charTime h_basic φ hφI u))) =
      ∫ u in x₁..x₂,
        F u / g (u, φ (backTime h_basic.pos_horizon.le (charTime h_basic φ hφI u))) := by
    rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le h_basic.lt_x.le]
  have hlhs_congr : ∫ s in Icc 0 (maturationDelay h_basic φ hφI),
        |-g (charFlow h_basic φ hφI s, φ (backTime h_basic.pos_horizon.le s))| •
          (F (charFlow h_basic φ hφI s) /
            g (charFlow h_basic φ hφI s,
              φ (backTime h_basic.pos_horizon.le
                (charTime h_basic φ hφI (charFlow h_basic φ hφI s))))) =
      ∫ s in Icc 0 (maturationDelay h_basic φ hφI), F (charFlow h_basic φ hφI s) :=
    setIntegral_congr_fun measurableSet_Icc
      fun s hs ↦ abs_neg_g_mul_div_charTime h_basic φ hφI F hs
  have hlhs_int : ∫ s in Icc 0 (maturationDelay h_basic φ hφI), F (charFlow h_basic φ hφI s) =
      ∫ s in (0 : ℝ)..maturationDelay h_basic φ hφI, F (charFlow h_basic φ hφI s) := by
    rw [integral_Icc_eq_integral_Ioc,
      intervalIntegral.integral_of_le (maturationDelay_pos h_basic φ hφI).le]
  rw [← hlhs_int, ← hlhs_congr, ← hcov, hrhs]

/-- Two-variable interval-integrability equivalence between `(u, φ (backTime h (charTime u)))` on
`x₁..x₂` and `(y_φ s, φ (backTime h s))` on `0..τ(φ)`. -/
theorem intervalIntegrable_comp_charFlow_iff_charTime (f : ℝ × ℝ → ℝ) :
    IntervalIntegrable (fun u ↦
        f (u, φ (backTime h_basic.pos_horizon.le (charTime h_basic φ hφI u))) /
          g (u, φ (backTime h_basic.pos_horizon.le (charTime h_basic φ hφI u)))) volume x₁ x₂ ↔
      IntervalIntegrable (fun s ↦
        f (charFlow h_basic φ hφI s, φ (backTime h_basic.pos_horizon.le s)))
        volume 0 (maturationDelay h_basic φ hφI) := by
  let F : ℝ → ℝ := fun u ↦
    f (u, φ (backTime h_basic.pos_horizon.le (charTime h_basic φ hφI u)))
  refine (intervalIntegrable_charFlow_iff_charTime h_basic φ hφI F).trans ?_
  exact intervalIntegrable_congr fun s hs ↦ by
    rw [uIoc_of_le (maturationDelay_pos h_basic φ hφI).le] at hs
    simp only [F, charTime_charFlow h_basic φ hφI (Ioc_subset_Icc_self hs)]

/-- Two-variable change-of-variables identity along `charFlow` and `charTime`:
`∫ s in 0..τ(φ), f (y_φ s, φ (backTime h s))` equals
`∫ u in x₁..x₂, f (u, φ (backTime h (charTime u))) / g (u, φ (backTime h (charTime u)))`. -/
theorem integral_comp_charFlow_eq_integral_charTime (f : ℝ × ℝ → ℝ) :
    ∫ s in (0 : ℝ)..maturationDelay h_basic φ hφI,
        f (charFlow h_basic φ hφI s, φ (backTime h_basic.pos_horizon.le s)) =
      ∫ u in x₁..x₂,
        f (u, φ (backTime h_basic.pos_horizon.le (charTime h_basic φ hφI u))) /
          g (u, φ (backTime h_basic.pos_horizon.le (charTime h_basic φ hφI u))) := by
  let F : ℝ → ℝ := fun u ↦
    f (u, φ (backTime h_basic.pos_horizon.le (charTime h_basic φ hφI u)))
  have heq := integral_charFlow_eq_integral_charTime h_basic φ hφI F
  have hcongr : ∫ s in (0 : ℝ)..maturationDelay h_basic φ hφI, F (charFlow h_basic φ hφI s) =
      ∫ s in (0 : ℝ)..maturationDelay h_basic φ hφI,
        f (charFlow h_basic φ hφI s, φ (backTime h_basic.pos_horizon.le s)) :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le (maturationDelay_pos h_basic φ hφI).le] at hs
      simp only [F, charTime_charFlow h_basic φ hφI hs]
  exact hcongr.symm.trans heq

end ChangeOfVariables

/-! ### 3. Concrete Hill-Type Inverse Characteristic Time (`bioMaturationSpeed`) -/

section BiologicalWitness

/-- Explicit inverse characteristic time `s_0(u) = (1 - u) / 2` on `[0, 1]` for `φ = 0`. -/
theorem charTime_bio_zero {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    charTime isGlobalBasicAssumptions_bio.isBasicAssumptions
      (0 : C(Icc (-maturationHorizon 4 2) 0, ℝ)) (fun _ ↦ mem_univ _) u = (1 - u) / 2 := by
  refine (eq_charTime_of_charFlow_eq isGlobalBasicAssumptions_bio.isBasicAssumptions
    (0 : C(Icc (-maturationHorizon 4 2) 0, ℝ)) (fun _ ↦ mem_univ _) hu ?_ ?_).symm
  · rw [maturationDelay_bio_zero]; exact ⟨by linarith [hu.2], by linarith [hu.1]⟩
  · rw [charFlow_bio_zero ⟨by linarith [hu.2], by linarith [hu.1]⟩]; ring

end BiologicalWitness

end Papers.arxiv_2406_06630
