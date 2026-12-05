module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mustafa S. Abbas, Zahra Mobini, Hien Quoc
   Ngo, Michail Matthaiou, "Unicast-Multicast Cell-Free Massive MIMO: Gradient-Based Resource
   Allocation", arXiv:2410.03506 (v1), https://arxiv.org/abs/2410.03506v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_03506.ProjectionAPG

/-!
# Coupled Algorithm 1 Trajectory Guarantees

This module proves the coupled invariant, momentum, relaxation-average, and objective descent
properties of `apgTrajectory` (`OptDefs.lean`, Algorithm 1 of `arXiv:2410.03506v1`), bridging
every step $o \in \mathbb{N}$ to `feasibleSetC`, `TauCeti.nesterovWeight`, `apgRelaxWeightSeq`,
and `apgRelaxAvgClosed`.

## Main declarations

- Step projection lemmas: `apgStep_varthetaPrev`, `apgStep_varthetaCurr`,
  `apgStep_varthetaTilde`, `apgStep_qPrev`, `apgStep_qCurr`, `apgStep_b`, `apgStep_c`.
- Feasibility invariant: `apgTrajectory_mem_feasibleSetC`.
- Momentum & `TauCeti.nesterovWeight` trajectory bridges: `apgTrajectory_qPrev_eq`,
  `apgTrajectory_qCurr_eq`, `apgTrajectory_qCurr_eq_nesterovWeight`, `apgTrajectory_one_le_qCurr`,
  `apgTrajectory_qCurr_lower_bound`.
- Relaxation weights & average trajectory bridges: `apgTrajectory_b_eq`,
  `apgTrajectory_b_eq_geom_sum`, `apgTrajectory_b_pos`, `apgTrajectory_c_eq_apgRelaxAvgClosed`,
  `apgTrajectory_c_mem_Icc`, `apgTrajectory_c_succ_le_of_step_le`.
- Per-step objective bounds: `apgTrajectory_objective_le`, `apgTrajectory_objective_le_tilde`,
  `apgTrajectory_objective_le_max`, `apgTrajectory_objective_fallback`.

## Source correspondence

- `Globecom.tex`, lines 736–809 (`arXiv:2410.03506v1`): Equations (43)–(50) and Algorithm 1.
-/

public section

namespace Papers.arxiv_2410_03506

open scoped BigOperators

section StepAccessors

variable {N U M : Type*} {K : M → Type*}
  [Fintype N] [Fintype U] [Fintype M] [∀ m, Fintype (K m)] [DecidableEq U] [DecidableEq M]

private lemma apgStep_varthetaPrev
    (w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS K_max X μ₁ μ₂ μ₃ : ℝ)
    (β : N → U → ℝ) (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ)
    (γ : N → U → ℝ) (ξ : ∀ _n : N, ∀ m : M, K m → ℝ) (ζ_mc : N → M → ℝ)
    (ζ_relax α_bar α_v : ℝ) (st : APGState N U M) :
    (apgStep w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS K_max X μ₁ μ₂ μ₃ β lam_mc γ ξ ζ_mc
      ζ_relax α_bar α_v st).varthetaPrev = st.varthetaCurr := by
  rw [apgStep_def]

private lemma apgStep_varthetaTilde
    (w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS K_max X μ₁ μ₂ μ₃ : ℝ)
    (β : N → U → ℝ) (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ)
    (γ : N → U → ℝ) (ξ : ∀ _n : N, ∀ m : M, K m → ℝ) (ζ_mc : N → M → ℝ)
    (ζ_relax α_bar α_v : ℝ) (st : APGState N U M) :
    (apgStep w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS K_max X μ₁ μ₂ μ₃ β lam_mc γ ξ ζ_mc
        ζ_relax α_bar α_v st).varthetaTilde =
      let grad := gradApgObjective w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃ β lam_mc γ ξ ζ_mc
      let x_bar : APGPoint N U M := WithLp.toLp 2
        (apgExtrapolate st.qPrev st.qCurr st.varthetaPrev st.varthetaCurr st.varthetaTilde)
      projAPGPoint L K_max (x_bar - α_bar • grad x_bar) := by
  rw [apgStep_def]

private lemma apgStep_varthetaCurr
    (w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS K_max X μ₁ μ₂ μ₃ : ℝ)
    (β : N → U → ℝ) (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ)
    (γ : N → U → ℝ) (ξ : ∀ _n : N, ∀ m : M, K m → ℝ) (ζ_mc : N → M → ℝ)
    (ζ_relax α_bar α_v : ℝ) (st : APGState N U M) :
    (apgStep w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS K_max X μ₁ μ₂ μ₃ β lam_mc γ ξ ζ_mc
        ζ_relax α_bar α_v st).varthetaCurr =
      let g := apgObjEuclidean w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃ β lam_mc γ ξ ζ_mc
      let grad := gradApgObjective w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃ β lam_mc γ ξ ζ_mc
      let x_bar : APGPoint N U M := WithLp.toLp 2
        (apgExtrapolate st.qPrev st.qCurr st.varthetaPrev st.varthetaCurr st.varthetaTilde)
      let x_tilde : APGPoint N U M := projAPGPoint L K_max (x_bar - α_bar • grad x_bar)
      let x_hat : APGPoint N U M :=
        projAPGPoint L K_max (st.varthetaCurr - α_v • grad st.varthetaCurr)
      WithLp.toLp 2
        (apgNextIterate (fun v ↦ g (WithLp.toLp 2 v)) st.c ζ_relax x_bar x_tilde x_hat) := by
  rw [apgStep_def]

private lemma apgStep_qPrev
    (w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS K_max X μ₁ μ₂ μ₃ : ℝ)
    (β : N → U → ℝ) (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ)
    (γ : N → U → ℝ) (ξ : ∀ _n : N, ∀ m : M, K m → ℝ) (ζ_mc : N → M → ℝ)
    (ζ_relax α_bar α_v : ℝ) (st : APGState N U M) :
    (apgStep w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS K_max X μ₁ μ₂ μ₃ β lam_mc γ ξ ζ_mc
      ζ_relax α_bar α_v st).qPrev = st.qCurr := by
  rw [apgStep_def]

private lemma apgStep_qCurr
    (w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS K_max X μ₁ μ₂ μ₃ : ℝ)
    (β : N → U → ℝ) (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ)
    (γ : N → U → ℝ) (ξ : ∀ _n : N, ∀ m : M, K m → ℝ) (ζ_mc : N → M → ℝ)
    (ζ_relax α_bar α_v : ℝ) (st : APGState N U M) :
    (apgStep w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS K_max X μ₁ μ₂ μ₃ β lam_mc γ ξ ζ_mc
      ζ_relax α_bar α_v st).qCurr = nesterovMomentumNext st.qCurr := by
  rw [apgStep_def]

private lemma apgStep_b
    (w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS K_max X μ₁ μ₂ μ₃ : ℝ)
    (β : N → U → ℝ) (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ)
    (γ : N → U → ℝ) (ξ : ∀ _n : N, ∀ m : M, K m → ℝ) (ζ_mc : N → M → ℝ)
    (ζ_relax α_bar α_v : ℝ) (st : APGState N U M) :
    (apgStep w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS K_max X μ₁ μ₂ μ₃ β lam_mc γ ξ ζ_mc
      ζ_relax α_bar α_v st).b = apgRelaxWeightNext ζ_relax st.b := by
  rw [apgStep_def]

private lemma apgStep_c
    {w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS K_max X μ₁ μ₂ μ₃ : ℝ}
    {β : N → U → ℝ} {lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ}
    {γ : N → U → ℝ} {ξ : ∀ _n : N, ∀ m : M, K m → ℝ} {ζ_mc : N → M → ℝ}
    {ζ_relax α_bar α_v : ℝ} (st : APGState N U M) :
    let st' := apgStep w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS K_max X μ₁ μ₂ μ₃ β lam_mc γ ξ ζ_mc
      ζ_relax α_bar α_v st
    let g := apgObjEuclidean w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃ β lam_mc γ ξ ζ_mc
    st'.c = apgRelaxAvgExactNext ζ_relax st.b st'.b st.c (g st'.varthetaCurr) := by
  rw [apgStep_def]

end StepAccessors

section CoupledTrajectory

variable {N U M : Type*} {K : M → Type*}
  [Fintype N] [Fintype U] [Fintype M] [∀ m, Fintype (K m)] [DecidableEq U] [DecidableEq M]

/-- Feasibility invariant along `apgTrajectory`: if $\boldsymbol{\vartheta}^{(0)} \in
\widehat{\mathcal{C}}$, $L > 0$, and $K_{\max} \ge 0$, then every previous, current, and trial
iterate stays in `feasibleSetC L K_max`. -/
theorem apgTrajectory_mem_feasibleSetC
    (w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS K_max X μ₁ μ₂ μ₃ : ℝ)
    (β : N → U → ℝ) (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ)
    (γ : N → U → ℝ) (ξ : ∀ _n : N, ∀ m : M, K m → ℝ) (ζ_mc : N → M → ℝ)
    (ζ_relax α_bar α_v : ℝ) {ϑ₀ : APGPoint N U M}
    (hL : 0 < L) (hK : 0 ≤ K_max) (hϑ₀ : ϑ₀ ∈ feasibleSetC L K_max) (o : ℕ) :
    let st := apgTrajectory w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS K_max X μ₁ μ₂ μ₃
      β lam_mc γ ξ ζ_mc ζ_relax α_bar α_v ϑ₀
    (st o).varthetaPrev ∈ feasibleSetC L K_max ∧
    (st o).varthetaCurr ∈ feasibleSetC L K_max ∧
    (st o).varthetaTilde ∈ feasibleSetC L K_max := by
  dsimp only
  induction o with
  | zero =>
    simp only [apgTrajectory_zero, apgInitState_varthetaPrev, apgInitState_varthetaCurr,
      apgInitState_varthetaTilde]
    exact ⟨hϑ₀, hϑ₀, hϑ₀⟩
  | succ k ih =>
    rw [apgTrajectory_succ]
    refine ⟨?_, ?_, ?_⟩
    · rw [apgStep_varthetaPrev]; exact ih.2.1
    · rw [apgStep_varthetaCurr]; dsimp only
      let C₀ : Set (APGIndex N U M → ℝ) := {v | WithLp.toLp 2 v ∈ feasibleSetC L K_max}
      change apgNextIterate _ _ _ _ _ _ ∈ C₀
      refine apgNextIterate_mem_feasible _ _ _ _ _ _ ?_ ?_
      · change WithLp.toLp 2 _ ∈ feasibleSetC L K_max
        rw [WithLp.toLp_ofLp]
        exact projAPGPoint_mem_feasibleSetC hL hK _
      · change WithLp.toLp 2 _ ∈ feasibleSetC L K_max
        rw [WithLp.toLp_ofLp]
        exact projAPGPoint_mem_feasibleSetC hL hK _
    · rw [apgStep_varthetaTilde]; dsimp only
      exact projAPGPoint_mem_feasibleSetC hL hK _

/-- Current Nesterov momentum along `apgTrajectory` equals `nesterovMomentumSeq (o + 1)`. -/
theorem apgTrajectory_qCurr_eq
    (w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS K_max X μ₁ μ₂ μ₃ : ℝ)
    (β : N → U → ℝ) (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ)
    (γ : N → U → ℝ) (ξ : ∀ _n : N, ∀ m : M, K m → ℝ) (ζ_mc : N → M → ℝ)
    (ζ_relax α_bar α_v : ℝ) (ϑ₀ : APGPoint N U M) (o : ℕ) :
    (apgTrajectory w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS K_max X μ₁ μ₂ μ₃
      β lam_mc γ ξ ζ_mc ζ_relax α_bar α_v ϑ₀ o).qCurr = nesterovMomentumSeq (o + 1) := by
  induction o with
  | zero => simp [apgTrajectory_zero, apgInitState_qCurr, nesterovMomentumSeq_one]
  | succ k ih => rw [apgTrajectory_succ, apgStep_qCurr, ih, nesterovMomentumSeq_succ_succ]

/-- Previous Nesterov momentum along `apgTrajectory` equals `nesterovMomentumSeq o`. -/
theorem apgTrajectory_qPrev_eq
    (w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS K_max X μ₁ μ₂ μ₃ : ℝ)
    (β : N → U → ℝ) (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ)
    (γ : N → U → ℝ) (ξ : ∀ _n : N, ∀ m : M, K m → ℝ) (ζ_mc : N → M → ℝ)
    (ζ_relax α_bar α_v : ℝ) (ϑ₀ : APGPoint N U M) (o : ℕ) :
    (apgTrajectory w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS K_max X μ₁ μ₂ μ₃
      β lam_mc γ ξ ζ_mc ζ_relax α_bar α_v ϑ₀ o).qPrev = nesterovMomentumSeq o := by
  cases o with
  | zero => simp [apgTrajectory_zero, apgInitState_qPrev, nesterovMomentumSeq_zero]
  | succ k =>
    rw [apgTrajectory_succ, apgStep_qPrev]
    exact apgTrajectory_qCurr_eq w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS K_max X μ₁ μ₂ μ₃
      β lam_mc γ ξ ζ_mc ζ_relax α_bar α_v ϑ₀ k

/-- Bridge to `TauCeti.nesterovWeight`: at step $o$, `(st o).qCurr = TauCeti.nesterovWeight o`. -/
theorem apgTrajectory_qCurr_eq_nesterovWeight
    (w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS K_max X μ₁ μ₂ μ₃ : ℝ)
    (β : N → U → ℝ) (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ)
    (γ : N → U → ℝ) (ξ : ∀ _n : N, ∀ m : M, K m → ℝ) (ζ_mc : N → M → ℝ)
    (ζ_relax α_bar α_v : ℝ) (ϑ₀ : APGPoint N U M) (o : ℕ) :
    (apgTrajectory w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS K_max X μ₁ μ₂ μ₃
      β lam_mc γ ξ ζ_mc ζ_relax α_bar α_v ϑ₀ o).qCurr = TauCeti.nesterovWeight o := by
  rw [apgTrajectory_qCurr_eq, nesterovMomentumSeq_succ_eq_nesterovWeight]

/-- Positivity lower bound `1 ≤ (st o).qCurr` at every step of `apgTrajectory`. -/
theorem apgTrajectory_one_le_qCurr
    (w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS K_max X μ₁ μ₂ μ₃ : ℝ)
    (β : N → U → ℝ) (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ)
    (γ : N → U → ℝ) (ξ : ∀ _n : N, ∀ m : M, K m → ℝ) (ζ_mc : N → M → ℝ)
    (ζ_relax α_bar α_v : ℝ) (ϑ₀ : APGPoint N U M) (o : ℕ) :
    1 ≤ (apgTrajectory w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS K_max X μ₁ μ₂ μ₃
      β lam_mc γ ξ ζ_mc ζ_relax α_bar α_v ϑ₀ o).qCurr := by
  rw [apgTrajectory_qCurr_eq]; exact nesterovMomentumSeq_pos (Nat.succ_pos o)

/-- Linear growth lower bound `((o : ℝ) + 2) / 2 ≤ (st o).qCurr` along `apgTrajectory`. -/
theorem apgTrajectory_qCurr_lower_bound
    (w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS K_max X μ₁ μ₂ μ₃ : ℝ)
    (β : N → U → ℝ) (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ)
    (γ : N → U → ℝ) (ξ : ∀ _n : N, ∀ m : M, K m → ℝ) (ζ_mc : N → M → ℝ)
    (ζ_relax α_bar α_v : ℝ) (ϑ₀ : APGPoint N U M) (o : ℕ) :
    ((o : ℝ) + 2) / 2 ≤ (apgTrajectory w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS K_max X μ₁ μ₂ μ₃
      β lam_mc γ ξ ζ_mc ζ_relax α_bar α_v ϑ₀ o).qCurr := by
  rw [apgTrajectory_qCurr_eq]; exact half_add_two_le_nesterovMomentumSeq_succ o

/-- Relaxation weight along `apgTrajectory`: `(st o).b = apgRelaxWeightSeq ζ_relax (o + 1)`. -/
theorem apgTrajectory_b_eq
    (w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS K_max X μ₁ μ₂ μ₃ : ℝ)
    (β : N → U → ℝ) (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ)
    (γ : N → U → ℝ) (ξ : ∀ _n : N, ∀ m : M, K m → ℝ) (ζ_mc : N → M → ℝ)
    (ζ_relax α_bar α_v : ℝ) (ϑ₀ : APGPoint N U M) (o : ℕ) :
    (apgTrajectory w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS K_max X μ₁ μ₂ μ₃
      β lam_mc γ ξ ζ_mc ζ_relax α_bar α_v ϑ₀ o).b = apgRelaxWeightSeq ζ_relax (o + 1) := by
  induction o with
  | zero => simp [apgTrajectory_zero, apgInitState_b, apgRelaxWeightSeq_one]
  | succ k ih => rw [apgTrajectory_succ, apgStep_b, ih, apgRelaxWeightSeq_succ_succ]

/-- Geometric-sum formula `(st o).b = ∑ j ∈ Finset.range (o + 1), ζ_relax ^ (o - j)`. -/
theorem apgTrajectory_b_eq_geom_sum
    (w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS K_max X μ₁ μ₂ μ₃ : ℝ)
    (β : N → U → ℝ) (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ)
    (γ : N → U → ℝ) (ξ : ∀ _n : N, ∀ m : M, K m → ℝ) (ζ_mc : N → M → ℝ)
    (ζ_relax α_bar α_v : ℝ) (ϑ₀ : APGPoint N U M) (o : ℕ) :
    (apgTrajectory w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS K_max X μ₁ μ₂ μ₃
      β lam_mc γ ξ ζ_mc ζ_relax α_bar α_v ϑ₀ o).b =
      ∑ j ∈ Finset.range (o + 1), ζ_relax ^ (o - j) := by
  rw [apgTrajectory_b_eq, apgRelaxWeightSeq_eq_geom_sum ζ_relax (by omega : 1 ≤ o + 1)]
  simp only [Nat.add_sub_cancel]

/-- Positivity `0 < (st o).b` along `apgTrajectory` whenever `0 ≤ ζ_relax`. -/
theorem apgTrajectory_b_pos
    (w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS K_max X μ₁ μ₂ μ₃ : ℝ)
    (β : N → U → ℝ) (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ)
    (γ : N → U → ℝ) (ξ : ∀ _n : N, ∀ m : M, K m → ℝ) (ζ_mc : N → M → ℝ)
    {ζ_relax : ℝ} (hζ : 0 ≤ ζ_relax) (α_bar α_v : ℝ) (ϑ₀ : APGPoint N U M) (o : ℕ) :
    0 < (apgTrajectory w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS K_max X μ₁ μ₂ μ₃
      β lam_mc γ ξ ζ_mc ζ_relax α_bar α_v ϑ₀ o).b := by
  rw [apgTrajectory_b_eq]; exact apgRelaxWeightSeq_pos hζ (Nat.succ_pos o)

/-- Exact closed-form representation (Equation (46)) of the non-monotone threshold `(st o).c`
along `apgTrajectory` whenever `0 ≤ ζ_relax`. -/
theorem apgTrajectory_c_eq_apgRelaxAvgClosed
    (w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS K_max X μ₁ μ₂ μ₃ : ℝ)
    (β : N → U → ℝ) (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ)
    (γ : N → U → ℝ) (ξ : ∀ _n : N, ∀ m : M, K m → ℝ) (ζ_mc : N → M → ℝ)
    {ζ_relax : ℝ} (hζ : 0 ≤ ζ_relax) (α_bar α_v : ℝ) (ϑ₀ : APGPoint N U M) (o : ℕ) :
    let st := apgTrajectory w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS K_max X μ₁ μ₂ μ₃
      β lam_mc γ ξ ζ_mc ζ_relax α_bar α_v ϑ₀
    let g := apgObjEuclidean w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃ β lam_mc γ ξ ζ_mc
    (st o).c = apgRelaxAvgClosed ζ_relax
      (fun k ↦ match k with | 0 => 0 | k' + 1 => g ((st k').varthetaCurr)) (o + 1) := by
  dsimp only
  set st := apgTrajectory w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS K_max X μ₁ μ₂ μ₃
    β lam_mc γ ξ ζ_mc ζ_relax α_bar α_v ϑ₀
  set g := apgObjEuclidean w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃ β lam_mc γ ξ ζ_mc
  set g_seq : ℕ → ℝ := fun k ↦ match k with | 0 => 0 | k' + 1 => g ((st k').varthetaCurr)
  induction o with
  | zero =>
    rw [apgRelaxAvgClosed_def]
    simp [st, g, g_seq, apgTrajectory_zero, apgInitState_c, apgInitState_varthetaCurr]
  | succ k ih =>
    have hb_succ : (st (k + 1)).b = apgRelaxWeightSeq ζ_relax (k + 2) :=
      apgTrajectory_b_eq w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS K_max X μ₁ μ₂ μ₃
        β lam_mc γ ξ ζ_mc ζ_relax α_bar α_v ϑ₀ (k + 1)
    have hb_curr : (st k).b = apgRelaxWeightSeq ζ_relax (k + 1) :=
      apgTrajectory_b_eq w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS K_max X μ₁ μ₂ μ₃
        β lam_mc γ ξ ζ_mc ζ_relax α_bar α_v ϑ₀ k
    have hc_step : (st (k + 1)).c =
        apgRelaxAvgExactNext ζ_relax (st k).b (st (k + 1)).b (st k).c
          (g ((st (k + 1)).varthetaCurr)) := by
      dsimp [st]; rw [apgTrajectory_succ]; exact apgStep_c _
    rw [hc_step, hb_curr, hb_succ, ih]
    exact (apgRelaxAvgClosed_succ hζ g_seq (Nat.succ_pos k)).symm

/-- Running interval enclosure `m ≤ (st o).c ∧ (st o).c ≤ M_bound` from bounds on visited
objective values `g ((st j).varthetaCurr)` for `j ≤ o`. -/
theorem apgTrajectory_c_mem_Icc
    (w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS K_max X μ₁ μ₂ μ₃ : ℝ)
    (β : N → U → ℝ) (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ)
    (γ : N → U → ℝ) (ξ : ∀ _n : N, ∀ m : M, K m → ℝ) (ζ_mc : N → M → ℝ)
    {ζ_relax : ℝ} (hζ : 0 ≤ ζ_relax) (α_bar α_v : ℝ) (ϑ₀ : APGPoint N U M)
    {m M_bound : ℝ} (o : ℕ)
    (h_bounds : ∀ j ≤ o,
      let st := apgTrajectory w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS K_max X μ₁ μ₂ μ₃
        β lam_mc γ ξ ζ_mc ζ_relax α_bar α_v ϑ₀
      let g := apgObjEuclidean w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃ β lam_mc γ ξ ζ_mc
      m ≤ g ((st j).varthetaCurr) ∧ g ((st j).varthetaCurr) ≤ M_bound) :
    let st := apgTrajectory w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS K_max X μ₁ μ₂ μ₃
      β lam_mc γ ξ ζ_mc ζ_relax α_bar α_v ϑ₀
    m ≤ (st o).c ∧ (st o).c ≤ M_bound := by
  dsimp only
  rw [apgTrajectory_c_eq_apgRelaxAvgClosed w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS K_max X μ₁ μ₂ μ₃
    β lam_mc γ ξ ζ_mc hζ α_bar α_v ϑ₀ o]
  refine apgRelaxAvgClosed_bounds hζ _ (Nat.succ_pos o) fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  exact h_bounds j (Nat.lt_succ_iff.mp hj)

/-- Monotonicity criterion for the threshold sequence: if `0 ≤ ζ_relax` and
`g ((st (o + 1)).varthetaCurr) ≤ (st o).c`, then `(st (o + 1)).c ≤ (st o).c`. -/
theorem apgTrajectory_c_succ_le_of_step_le
    (w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS K_max X μ₁ μ₂ μ₃ : ℝ)
    (β : N → U → ℝ) (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ)
    (γ : N → U → ℝ) (ξ : ∀ _n : N, ∀ m : M, K m → ℝ) (ζ_mc : N → M → ℝ)
    {ζ_relax : ℝ} (hζ : 0 ≤ ζ_relax) (α_bar α_v : ℝ) (ϑ₀ : APGPoint N U M) (o : ℕ)
    (h_step :
      let st := apgTrajectory w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS K_max X μ₁ μ₂ μ₃
        β lam_mc γ ξ ζ_mc ζ_relax α_bar α_v ϑ₀
      let g := apgObjEuclidean w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃ β lam_mc γ ξ ζ_mc
      g ((st (o + 1)).varthetaCurr) ≤ (st o).c) :
    let st := apgTrajectory w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS K_max X μ₁ μ₂ μ₃
      β lam_mc γ ξ ζ_mc ζ_relax α_bar α_v ϑ₀
    (st (o + 1)).c ≤ (st o).c := by
  dsimp only
  set st := apgTrajectory w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS K_max X μ₁ μ₂ μ₃
    β lam_mc γ ξ ζ_mc ζ_relax α_bar α_v ϑ₀
  set g := apgObjEuclidean w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃ β lam_mc γ ξ ζ_mc
  have hc_step : (st (o + 1)).c =
      apgRelaxAvgExactNext ζ_relax (st o).b (st (o + 1)).b (st o).c
        (g ((st (o + 1)).varthetaCurr)) := by
    dsimp [st]; rw [apgTrajectory_succ]; exact apgStep_c _
  have hb_next : (st (o + 1)).b = ζ_relax * (st o).b + 1 := by
    dsimp [st]; rw [apgTrajectory_succ, apgStep_b, apgRelaxWeightNext_def]
  have hb_pos : 0 < (st o).b := apgTrajectory_b_pos w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS K_max X
    μ₁ μ₂ μ₃ β lam_mc γ ξ ζ_mc hζ α_bar α_v ϑ₀ o
  have hb1_pos : 0 < (st (o + 1)).b := by rw [hb_next]; positivity
  rw [hc_step, apgRelaxAvgExactNext_def, div_le_iff₀ hb1_pos, hb_next]
  nlinarith

private lemma apgTrajectory_objective_ite
    {w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS K_max X μ₁ μ₂ μ₃ : ℝ}
    {β : N → U → ℝ} {lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ}
    {γ : N → U → ℝ} {ξ : ∀ _n : N, ∀ m : M, K m → ℝ} {ζ_mc : N → M → ℝ}
    {ζ_relax α_bar α_v : ℝ} {ϑ₀ : APGPoint N U M} (o : ℕ) :
    apgObjEuclidean w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃ β lam_mc γ ξ ζ_mc
      ((apgTrajectory w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS K_max X μ₁ μ₂ μ₃
        β lam_mc γ ξ ζ_mc ζ_relax α_bar α_v ϑ₀ (o + 1)).varthetaCurr) =
      let st := apgTrajectory w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS K_max X μ₁ μ₂ μ₃
        β lam_mc γ ξ ζ_mc ζ_relax α_bar α_v ϑ₀
      let g := apgObjEuclidean w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃ β lam_mc γ ξ ζ_mc
      let grad := gradApgObjective w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃ β lam_mc γ ξ ζ_mc
      let x_bar : APGPoint N U M := WithLp.toLp 2 (apgExtrapolate
        (st o).qPrev (st o).qCurr (st o).varthetaPrev (st o).varthetaCurr (st o).varthetaTilde)
      let x_hat : APGPoint N U M :=
        projAPGPoint L K_max ((st o).varthetaCurr - α_v • grad (st o).varthetaCurr)
      if g ((st (o + 1)).varthetaTilde) ≤
          (st o).c - ζ_relax * vecNormSq (fun i ↦ (st (o + 1)).varthetaTilde i - x_bar i)
      then g ((st (o + 1)).varthetaTilde)
      else min (g ((st (o + 1)).varthetaTilde)) (g x_hat) := by
  dsimp only
  set st := apgTrajectory w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS K_max X μ₁ μ₂ μ₃
    β lam_mc γ ξ ζ_mc ζ_relax α_bar α_v ϑ₀
  set g := apgObjEuclidean w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃ β lam_mc γ ξ ζ_mc
  set grad := gradApgObjective w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃ β lam_mc γ ξ ζ_mc
  have h_curr : (st (o + 1)).varthetaCurr = WithLp.toLp 2 (apgNextIterate
      (fun v ↦ g (WithLp.toLp 2 v)) (st o).c ζ_relax
      (WithLp.toLp 2 (apgExtrapolate (st o).qPrev (st o).qCurr
        (st o).varthetaPrev (st o).varthetaCurr (st o).varthetaTilde))
      (st (o + 1)).varthetaTilde
      (projAPGPoint L K_max ((st o).varthetaCurr - α_v • grad (st o).varthetaCurr))) := by
    dsimp [st]; rw [apgTrajectory_succ, apgStep_varthetaCurr, apgStep_varthetaTilde]
  rw [h_curr, show g (WithLp.toLp 2 (apgNextIterate _ _ _ _ _ _)) =
    (fun v ↦ g (WithLp.toLp 2 v)) (apgNextIterate _ _ _ _ _ _) by rfl, apgNextIterate_def]
  by_cases h_mon : g ((st (o + 1)).varthetaTilde) ≤
      (st o).c - ζ_relax * vecNormSq (fun i ↦ (st (o + 1)).varthetaTilde i -
        (WithLp.toLp 2 (apgExtrapolate (st o).qPrev (st o).qCurr
          (st o).varthetaPrev (st o).varthetaCurr (st o).varthetaTilde)) i)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h_mon),
      ite_eq_left_of_eq_true _ _ (eq_true h_mon)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h_mon),
      ite_eq_right_of_eq_false _ _ (eq_false h_mon)]
    exact apgFallbackSelect_objective_eq_min (fun v ↦ g (WithLp.toLp 2 v)) _ _

/-- Per-step objective bound along `apgTrajectory` matching `apgNextIterate_objective_bound`
(Algorithm 1, lines 798–802). -/
theorem apgTrajectory_objective_le
    (w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS K_max X μ₁ μ₂ μ₃ : ℝ)
    (β : N → U → ℝ) (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ)
    (γ : N → U → ℝ) (ξ : ∀ _n : N, ∀ m : M, K m → ℝ) (ζ_mc : N → M → ℝ)
    (ζ_relax α_bar α_v : ℝ) (ϑ₀ : APGPoint N U M) (o : ℕ) :
    let st := apgTrajectory w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS K_max X μ₁ μ₂ μ₃
      β lam_mc γ ξ ζ_mc ζ_relax α_bar α_v ϑ₀
    let g := apgObjEuclidean w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃ β lam_mc γ ξ ζ_mc
    let grad := gradApgObjective w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃ β lam_mc γ ξ ζ_mc
    let x_bar : APGPoint N U M := WithLp.toLp 2 (apgExtrapolate
      (st o).qPrev (st o).qCurr (st o).varthetaPrev (st o).varthetaCurr (st o).varthetaTilde)
    let x_hat : APGPoint N U M :=
      projAPGPoint L K_max ((st o).varthetaCurr - α_v • grad (st o).varthetaCurr)
    g ((st (o + 1)).varthetaCurr) ≤
      max ((st o).c - ζ_relax * vecNormSq (fun i ↦ (st (o + 1)).varthetaTilde i - x_bar i))
        (min (g ((st (o + 1)).varthetaTilde)) (g x_hat)) := by
  dsimp only
  rw [apgTrajectory_objective_ite o]; dsimp only
  split_ifs with h_mon
  · exact le_trans h_mon (le_max_left _ _)
  · exact le_max_right _ _

/-- At every step of `apgTrajectory`, the accepted iterate objective is never worse than the
extrapolated trial iterate objective `g ((st (o + 1)).varthetaTilde)`. -/
theorem apgTrajectory_objective_le_tilde
    (w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS K_max X μ₁ μ₂ μ₃ : ℝ)
    (β : N → U → ℝ) (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ)
    (γ : N → U → ℝ) (ξ : ∀ _n : N, ∀ m : M, K m → ℝ) (ζ_mc : N → M → ℝ)
    (ζ_relax α_bar α_v : ℝ) (ϑ₀ : APGPoint N U M) (o : ℕ) :
    let st := apgTrajectory w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS K_max X μ₁ μ₂ μ₃
      β lam_mc γ ξ ζ_mc ζ_relax α_bar α_v ϑ₀
    let g := apgObjEuclidean w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃ β lam_mc γ ξ ζ_mc
    g ((st (o + 1)).varthetaCurr) ≤ g ((st (o + 1)).varthetaTilde) := by
  dsimp only
  rw [apgTrajectory_objective_ite o]; dsimp only
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

/-- When `0 ≤ ζ_relax`,
`g ((st (o + 1)).varthetaCurr) ≤ max (st o).c (g ((st (o + 1)).varthetaTilde))` holds at every
step of `apgTrajectory`. -/
theorem apgTrajectory_objective_le_max
    (w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS K_max X μ₁ μ₂ μ₃ : ℝ)
    (β : N → U → ℝ) (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ)
    (γ : N → U → ℝ) (ξ : ∀ _n : N, ∀ m : M, K m → ℝ) (ζ_mc : N → M → ℝ)
    {ζ_relax : ℝ} (hζ : 0 ≤ ζ_relax) (α_bar α_v : ℝ) (ϑ₀ : APGPoint N U M) (o : ℕ) :
    let st := apgTrajectory w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS K_max X μ₁ μ₂ μ₃
      β lam_mc γ ξ ζ_mc ζ_relax α_bar α_v ϑ₀
    let g := apgObjEuclidean w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃ β lam_mc γ ξ ζ_mc
    g ((st (o + 1)).varthetaCurr) ≤ max (st o).c (g ((st (o + 1)).varthetaTilde)) := by
  dsimp only
  have h1 := apgTrajectory_objective_le w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS K_max X μ₁ μ₂ μ₃
    β lam_mc γ ξ ζ_mc ζ_relax α_bar α_v ϑ₀ o
  dsimp only at h1
  exact le_trans h1 (max_le
    (le_trans (sub_le_self _ (mul_nonneg hζ (vecNormSq_nonneg _))) (le_max_left _ _))
    (le_trans (min_le_left _ _) (le_max_right _ _)))

/-- When the non-monotone monitor fails at step $o$, Algorithm 1 selects the exact minimum between
the extrapolated trial iterate and the fallback projected-gradient step `x_hat`. -/
theorem apgTrajectory_objective_fallback
    (w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS K_max X μ₁ μ₂ μ₃ : ℝ)
    (β : N → U → ℝ) (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ)
    (γ : N → U → ℝ) (ξ : ∀ _n : N, ∀ m : M, K m → ℝ) (ζ_mc : N → M → ℝ)
    (ζ_relax α_bar α_v : ℝ) (ϑ₀ : APGPoint N U M) (o : ℕ)
    (h_fail :
      let st := apgTrajectory w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS K_max X μ₁ μ₂ μ₃
        β lam_mc γ ξ ζ_mc ζ_relax α_bar α_v ϑ₀
      let g := apgObjEuclidean w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃ β lam_mc γ ξ ζ_mc
      let x_bar : APGPoint N U M := WithLp.toLp 2 (apgExtrapolate
        (st o).qPrev (st o).qCurr (st o).varthetaPrev (st o).varthetaCurr (st o).varthetaTilde)
      ¬ g ((st (o + 1)).varthetaTilde) ≤
          (st o).c - ζ_relax * vecNormSq (fun i ↦ (st (o + 1)).varthetaTilde i - x_bar i)) :
    let st := apgTrajectory w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS K_max X μ₁ μ₂ μ₃
      β lam_mc γ ξ ζ_mc ζ_relax α_bar α_v ϑ₀
    let g := apgObjEuclidean w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃ β lam_mc γ ξ ζ_mc
    let grad := gradApgObjective w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃ β lam_mc γ ξ ζ_mc
    let x_hat : APGPoint N U M :=
      projAPGPoint L K_max ((st o).varthetaCurr - α_v • grad (st o).varthetaCurr)
    g ((st (o + 1)).varthetaCurr) = min (g ((st (o + 1)).varthetaTilde)) (g x_hat) := by
  dsimp only
  rw [apgTrajectory_objective_ite o]; dsimp only
  split_ifs with h_ok
  · exact absurd h_ok h_fail
  · rfl

end CoupledTrajectory

end Papers.arxiv_2410_03506

end
