module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Changbing Hu, Junyuan Yang, James D. Johnson, and Jiaxu Li, "Modeling the distribution of insulin
in pancreas", arXiv:2406.00458 (v1), https://arxiv.org/abs/2406.00458v1. Original paper copyright
(c) 2024 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2406_00458.Defs
public import PaperLib.Analysis.ODE.Observability
public import Mathlib.Analysis.Normed.Algebra.Exponential

import PaperLib.Analysis.ODE.RouthHurwitz
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.ODE.ExponentialDichotomy.Hyperbolic

/-!
# Spatially Homogeneous ODE Equilibrium and Stability

Formalizes Section 3.1 and Appendix A.1
of Hu, Yang, Johnson, and Li (`arXiv:2406.00458v1`), establishing existence, uniqueness, sharp
a priori bounds, local Hurwitz stability with exponential matrix decay, and global asymptotic
stability in the positive quadrant `ℝ²₊` for the spatially homogeneous glucose--insulin ODE
system:
`G' = G_in - a G I`, `I' = σ G² / (b² + G²) - d_i I`.

## Main declarations

* `Papers.arxiv_2406_00458.IsHomogeneousEquilibrium`: predicate `reactionVec p u = 0`.
* `Papers.arxiv_2406_00458.equilibriumCubic`: cubic polynomial
  `a σ G³ - d_i G_in G² - d_i G_in b²` whose unique positive root is `G⋆`.
* `Papers.arxiv_2406_00458.existsUnique_homogeneousEquilibrium`: existence and uniqueness of the
  positive equilibrium `u⋆ = (G⋆, I⋆)` among all real solutions of `f(u) = 0`.
* `Papers.arxiv_2406_00458.eqState`, `Papers.arxiv_2406_00458.eqG`,
  `Papers.arxiv_2406_00458.eqI`: canonical equilibrium state vector `u⋆` and its coordinates.
* `Papers.arxiv_2406_00458.eqG_and_eqI_bounds`, `Papers.arxiv_2406_00458.eqG_lt_upper_of_ne`:
  sharp a priori bounds `G_in d_i / (a σ) < G⋆ ≤ max(2 G_in d_i / (a σ), b)` and
  `0 < I⋆ < σ / d_i`, plus the strict inequality `G⋆ < max(2 G_in d_i / (a σ), b)` whenever
  `b ≠ 2 G_in d_i / (a σ)`.
* `Papers.arxiv_2406_00458.eqG_upper_equality_counterexample`: concrete parameter witness
  `(a = 1, σ = 2, d_i = 1, G_in = 1, b = 1)` where `G⋆ = 1 = max(2 G_in d_i / (a σ), b)`,
  documenting that equality is attained when `b = 2 G_in d_i / (a σ)`.
* `Papers.arxiv_2406_00458.eqJacobian`: the linearized Jacobian matrix
  `B = jacobianMatrix p G⋆ I⋆`.
* `Papers.arxiv_2406_00458.eqJacobian_charpoly_eval`: exact characteristic polynomial evaluation
  `(λ + a I⋆)(λ + d_i) + 2 a d_i² b² I⋆² / (σ G⋆²)`.
* `Papers.arxiv_2406_00458.isHurwitzStable_eqJacobian`: Hurwitz stability of `B = eqJacobian p`.
* `Papers.arxiv_2406_00458.eqJacobian_exp_decay`: existence of `M > 0, ρ > 0` such that
  `‖exp(x • eqJacobianCLM p)‖ ≤ M e^{-ρ x}` for all `x ≥ 0`.
* `Papers.arxiv_2406_00458.eqJacobian_complex_eigenvalues_witness`: concrete parameter witness
  showing that `B` can have non-real complex conjugate eigenvalues.
* `Papers.arxiv_2406_00458.eqJacobian_discriminant_eq`,
  `Papers.arxiv_2406_00458.appendixA1_discriminant_factor_counterexample`: exact discriminant
  formula `(tr B)² - 4 det B = (a I⋆ - d_i)² - 8 a d_i² b² I⋆² / (σ G⋆²)` and explicit parameter
  witness showing the factor-of-4 discrepancy with `-2 a d_i² b² I⋆² / (σ G⋆²)`.
* `Papers.arxiv_2406_00458.IsHomogeneousODESol`,
  `Papers.arxiv_2406_00458.homogeneousODE_pos_invariant`: ODE solution predicate on `[0, ∞)` and
  positive invariance of the open first quadrant `(0, ∞)²`.
* `Papers.arxiv_2406_00458.lyapunovV`, `Papers.arxiv_2406_00458.hasDerivAt_lyapunovV_along_sol`,
  `Papers.arxiv_2406_00458.homogeneousODE_global_stability`: Volterra--Hill Lyapunov function,
  exact dissipation identity along positive trajectories, and global asymptotic stability of `u⋆`
  in `(0, ∞)²`.

## Source correspondence

* `PancModel_v04-2019.tex` (`arXiv:2406.00458v1`):
  - Section 3.1 and
    Appendix A.1:
    `Papers.arxiv_2406_00458.existsUnique_homogeneousEquilibrium`,
    `Papers.arxiv_2406_00458.eqG_and_eqI_bounds`, `Papers.arxiv_2406_00458.eqG_lt_upper_of_ne`,
    `Papers.arxiv_2406_00458.eqG_upper_equality_counterexample`,
    `Papers.arxiv_2406_00458.eqJacobian_charpoly_eval`,
    `Papers.arxiv_2406_00458.isHurwitzStable_eqJacobian`,
    `Papers.arxiv_2406_00458.eqJacobian_exp_decay`,
    `Papers.arxiv_2406_00458.eqJacobian_discriminant_eq`,
    `Papers.arxiv_2406_00458.appendixA1_discriminant_factor_counterexample`,
    `Papers.arxiv_2406_00458.homogeneousODE_pos_invariant`,
    `Papers.arxiv_2406_00458.homogeneousODE_global_stability`.
  - Appendix A.4:
    `Papers.arxiv_2406_00458.eqJacobian_complex_eigenvalues_witness`.

## Formalization notes

* Lemma 3.1: the strict upper bound
  `G⋆ < max(2 G_in d_i / (a σ), b)` attains equality when `b = 2 G_in d_i / (a σ)`; see
  `Papers.arxiv_2406_00458.eqG_upper_equality_counterexample` and
  `Papers/arxiv_2406_00458/README.md` (`## Formalization Notes`).
* Appendix A.1: the quadratic discriminant formula for the
  eigenvalues of `B` omits a factor of `4` on the second term (`-8 a d_i² b² I⋆² / (σ G⋆²)`
  rather than `-2 a d_i² b² I⋆² / (σ G⋆²)`), though `Re(λ₁,₂) < 0` still holds; see
  `Papers.arxiv_2406_00458.eqJacobian_charpoly_eval`,
  `Papers.arxiv_2406_00458.eqJacobian_discriminant_eq`, and
  `Papers.arxiv_2406_00458.appendixA1_discriminant_factor_counterexample`.
* Appendix A.4: the assumption that `B` has two negative real
  eigenvalues does not hold across all positive parameters, as `B` can have non-real complex
  conjugate eigenvalues; see `Papers.arxiv_2406_00458.eqJacobian_complex_eigenvalues_witness`.
-/

@[expose] public section

open Filter Set Matrix Polynomial
open scoped Topology

namespace Papers.arxiv_2406_00458

/-! ### Equilibrium existence, uniqueness, and sharp bounds -/

/-- Predicate asserting that `u : State` is a real equilibrium of the spatially homogeneous ODE
`reactionVec p u = 0`. -/
def IsHomogeneousEquilibrium (p : Params) (u : State) : Prop :=
  reactionVec p u = 0

lemma isHomogeneousEquilibrium_def (p : Params) (u : State) :
    IsHomogeneousEquilibrium p u = (reactionVec p u = 0) := rfl

@[simp, grind =]
lemma isHomogeneousEquilibrium_iff {p : Params} {u : State} :
    IsHomogeneousEquilibrium p u ↔
      p.gIn - p.a * u 0 * u 1 = 0 ∧ hillSecretion p (u 0) - p.dI * u 1 = 0 := by
  constructor
  · intro h
    exact ⟨by simpa using congrArg (fun v : State ↦ v 0) h,
           by simpa using congrArg (fun v : State ↦ v 1) h⟩
  · rintro ⟨h0, h1⟩
    ext i
    fin_cases i
    · simpa using h0
    · simpa using h1

/-- The cubic equilibrium function `q(G) = a σ G³ - d_i G_in G² - d_i G_in b²` obtained by
eliminating `I = G_in / (a G)` from the steady-state equations. -/
def equilibriumCubic (p : Params) (G : ℝ) : ℝ :=
  p.a * p.σ * G ^ 3 - p.dI * p.gIn * G ^ 2 - p.dI * p.gIn * p.b ^ 2

lemma equilibriumCubic_def (p : Params) (G : ℝ) :
    equilibriumCubic p G =
      p.a * p.σ * G ^ 3 - p.dI * p.gIn * G ^ 2 - p.dI * p.gIn * p.b ^ 2 :=
  rfl

lemma continuous_equilibriumCubic (p : Params) : Continuous (equilibriumCubic p) := by
  unfold equilibriumCubic
  fun_prop

/-- Characterization of equilibria in terms of `equilibriumCubic p G = 0` and `I = G_in / (a G)`. -/
lemma isHomogeneousEquilibrium_iff_cubic {p : Params} {u : State} :
    IsHomogeneousEquilibrium p u ↔
      0 < u 0 ∧ equilibriumCubic p (u 0) = 0 ∧ u 1 = p.gIn / (p.a * u 0) := by
  rw [isHomogeneousEquilibrium_iff]
  constructor
  · rintro ⟨h0, h1⟩
    have hGne : u 0 ≠ 0 := by
      intro hzero
      rw [hzero, mul_zero, zero_mul, sub_zero] at h0
      linarith [p.hgIn]
    have hIeq : u 1 = p.gIn / (p.a * u 0) := by
      have haG : p.a * u 0 ≠ 0 := mul_ne_zero p.ha.ne' hGne
      rw [eq_div_iff haG]
      linarith
    have hGpos : 0 < u 0 := by
      have hI_nn : 0 ≤ u 1 := by
        have : p.dI * u 1 = hillSecretion p (u 0) := by linarith
        have hhill : 0 ≤ hillSecretion p (u 0) := hillSecretion_nonneg p (u 0)
        nlinarith [p.hdI]
      have hprod : p.a * u 0 * u 1 = p.gIn := by linarith
      have hIpos : 0 < u 1 := by
        rcases eq_or_lt_of_le hI_nn with hI0 | hIpos
        · rw [← hI0, mul_zero] at hprod; linarith [p.hgIn]
        · exact hIpos
      by_contra hle
      push Not at hle
      have : p.a * u 0 * u 1 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos p.ha.le hle) hIpos.le
      linarith [p.hgIn]
    refine ⟨hGpos, ?_, hIeq⟩
    rw [hIeq, hillSecretion_def] at h1
    have hden : p.b ^ 2 + u 0 ^ 2 ≠ 0 := (denom_hill_pos p (u 0)).ne'
    have haG : p.a * u 0 ≠ 0 := mul_ne_zero p.ha.ne' hGpos.ne'
    have ha : p.a ≠ 0 := p.ha.ne'
    have hGne' : u 0 ≠ 0 := hGpos.ne'
    have hcleared : p.σ * u 0 ^ 2 * (p.a * u 0) - p.dI * p.gIn * (p.b ^ 2 + u 0 ^ 2) = 0 := by
      have hm := congrArg (fun x ↦ x * ((p.b ^ 2 + u 0 ^ 2) * (p.a * u 0))) h1
      simp only [zero_mul] at hm
      have hrewrite : (p.σ * u 0 ^ 2 / (p.b ^ 2 + u 0 ^ 2) - p.dI * (p.gIn / (p.a * u 0))) *
          ((p.b ^ 2 + u 0 ^ 2) * (p.a * u 0)) =
          p.σ * u 0 ^ 2 * (p.a * u 0) - p.dI * p.gIn * (p.b ^ 2 + u 0 ^ 2) := by
        field_simp [hden, ha, hGne']
      linarith
    unfold equilibriumCubic
    linarith
  · rintro ⟨hGpos, hcub, hIeq⟩
    have ha : p.a ≠ 0 := p.ha.ne'
    have hGne' : u 0 ≠ 0 := hGpos.ne'
    have haG : p.a * u 0 ≠ 0 := mul_ne_zero ha hGne'
    have hden : p.b ^ 2 + u 0 ^ 2 ≠ 0 := (denom_hill_pos p (u 0)).ne'
    constructor
    · rw [hIeq, mul_div_cancel₀ _ haG, sub_self]
    · rw [hIeq, hillSecretion_def]
      unfold equilibriumCubic at hcub
      field_simp [hden, ha, hGne']
      linear_combination hcub

/-- Lower endpoint value: `equilibriumCubic p (G_in * d_i / (a * σ)) < 0`. -/
lemma equilibriumCubic_lower_neg (p : Params) :
    equilibriumCubic p (p.gIn * p.dI / (p.a * p.σ)) < 0 := by
  unfold equilibriumCubic
  have haσ : p.a * p.σ ≠ 0 := mul_ne_zero p.ha.ne' p.hσ.ne'
  have hcancel : p.a * p.σ * (p.gIn * p.dI / (p.a * p.σ)) ^ 3 -
      p.dI * p.gIn * (p.gIn * p.dI / (p.a * p.σ)) ^ 2 = 0 := by
    field_simp [haσ]
    ring
  have hpos : 0 < p.dI * p.gIn * p.b ^ 2 := mul_pos (mul_pos p.hdI p.hgIn) (sq_pos_of_pos p.hb)
  linarith

/-- Upper endpoint value: `0 ≤ equilibriumCubic p (max (2 * G_in * d_i / (a * σ)) b)`. -/
lemma equilibriumCubic_upper_nonneg (p : Params) :
    0 ≤ equilibriumCubic p (max (2 * p.gIn * p.dI / (p.a * p.σ)) p.b) := by
  set M := max (2 * p.gIn * p.dI / (p.a * p.σ)) p.b
  have hM1 : 2 * p.gIn * p.dI / (p.a * p.σ) ≤ M := le_max_left _ _
  have hM2 : p.b ≤ M := le_max_right _ _
  have haσ : 0 < p.a * p.σ := mul_pos p.ha p.hσ
  have h1 : 2 * p.gIn * p.dI ≤ p.a * p.σ * M := by
    have := (div_le_iff₀ haσ).mp hM1
    linarith
  have hMpos : 0 < M := lt_of_lt_of_le p.hb hM2
  have hM2sq : p.b ^ 2 ≤ M ^ 2 := sq_le_sq' (by linarith [p.hb]) hM2
  unfold equilibriumCubic
  have step1 : 2 * p.dI * p.gIn * M ^ 2 ≤ p.a * p.σ * M ^ 3 := by
    have hsq : 0 ≤ M ^ 2 := sq_nonneg M
    nlinarith
  have step2 : p.dI * p.gIn * p.b ^ 2 ≤ p.dI * p.gIn * M ^ 2 :=
    mul_le_mul_of_nonneg_left hM2sq (mul_nonneg p.hdI.le p.hgIn.le)
  linarith

/-- Strict positivity of `equilibriumCubic` at `max (2 * G_in * d_i / (a * σ)) b` whenever
`b ≠ 2 * G_in * d_i / (a * σ)`. -/
lemma equilibriumCubic_upper_pos_of_ne (p : Params)
    (hne : p.b ≠ 2 * p.gIn * p.dI / (p.a * p.σ)) :
    0 < equilibriumCubic p (max (2 * p.gIn * p.dI / (p.a * p.σ)) p.b) := by
  set M := max (2 * p.gIn * p.dI / (p.a * p.σ)) p.b
  have haσ : 0 < p.a * p.σ := mul_pos p.ha p.hσ
  have hM2 : p.b ≤ M := le_max_right _ _
  have hMpos : 0 < M := lt_of_lt_of_le p.hb hM2
  unfold equilibriumCubic
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hMeq : M = 2 * p.gIn * p.dI / (p.a * p.σ) := max_eq_left hlt.le
    have h1 : 2 * p.dI * p.gIn * M ^ 2 = p.a * p.σ * M ^ 3 := by
      rw [hMeq]; field_simp [haσ.ne']
    have h2 : p.b ^ 2 < M ^ 2 := by
      rw [hMeq]; nlinarith [p.hb]
    have h3 : p.dI * p.gIn * p.b ^ 2 < p.dI * p.gIn * M ^ 2 :=
      mul_lt_mul_of_pos_left h2 (mul_pos p.hdI p.hgIn)
    linarith
  · have hMeq : M = p.b := max_eq_right hgt.le
    have h1 : 2 * p.gIn * p.dI < p.a * p.σ * M := by
      rw [hMeq]; have := (div_lt_iff₀ haσ).mp hgt; linarith
    have hMsq : 0 < M ^ 2 := sq_pos_of_pos hMpos
    have h2 : 2 * p.dI * p.gIn * M ^ 2 < p.a * p.σ * M ^ 3 := by nlinarith
    rw [hMeq] at h2 ⊢
    linarith

/-- Strict monotonicity of the quotient `G ↦ a σ G - d_i G_in - d_i G_in b² / G²` on `(0, ∞)`,
yielding uniqueness of the positive root of `equilibriumCubic p`. -/
lemma equilibriumCubic_pos_root_unique (p : Params) {G₁ G₂ : ℝ}
    (hG₁ : 0 < G₁) (hG₂ : 0 < G₂)
    (hr₁ : equilibriumCubic p G₁ = 0) (hr₂ : equilibriumCubic p G₂ = 0) :
    G₁ = G₂ := by
  have haux : ∀ G : ℝ, 0 < G → equilibriumCubic p G = 0 →
      p.a * p.σ * G - p.dI * p.gIn * p.b ^ 2 / G ^ 2 = p.dI * p.gIn := by
    intro G hG hr
    unfold equilibriumCubic at hr
    have hG2 : G ^ 2 ≠ 0 := pow_ne_zero 2 hG.ne'
    field_simp [hG2]
    linarith
  have e1 := haux G₁ hG₁ hr₁
  have e2 := haux G₂ hG₂ hr₂
  have hnum : 0 < p.dI * p.gIn * p.b ^ 2 :=
    mul_pos (mul_pos p.hdI p.hgIn) (sq_pos_of_pos p.hb)
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 : p.a * p.σ * G₁ < p.a * p.σ * G₂ := mul_lt_mul_of_pos_left hlt (mul_pos p.ha p.hσ)
    have h2 : p.dI * p.gIn * p.b ^ 2 / G₂ ^ 2 < p.dI * p.gIn * p.b ^ 2 / G₁ ^ 2 :=
      div_lt_div_of_pos_left hnum (sq_pos_of_pos hG₁) (by nlinarith)
    linarith
  · have h1 : p.a * p.σ * G₂ < p.a * p.σ * G₁ := mul_lt_mul_of_pos_left hgt (mul_pos p.ha p.hσ)
    have h2 : p.dI * p.gIn * p.b ^ 2 / G₁ ^ 2 < p.dI * p.gIn * p.b ^ 2 / G₂ ^ 2 :=
      div_lt_div_of_pos_left hnum (sq_pos_of_pos hG₂) (by nlinarith)
    linarith

/-- **Existence and uniqueness of the spatially homogeneous equilibrium**: the homogeneous ODE
system `G' = G_in - a G I`, `I' = σ G² / (b² + G²) - d_i I` has a unique equilibrium
`u⋆ = (G⋆, I⋆)` in `ℝ²`, which lies strictly in the positive quadrant `G⋆ > 0, I⋆ > 0`. -/
theorem existsUnique_homogeneousEquilibrium (p : Params) :
    ∃! u : State, IsHomogeneousEquilibrium p u := by
  set L₀ := p.gIn * p.dI / (p.a * p.σ)
  set U₀ := max (2 * p.gIn * p.dI / (p.a * p.σ)) p.b
  have hL₀_pos : 0 < L₀ := div_pos (mul_pos p.hgIn p.hdI) (mul_pos p.ha p.hσ)
  have hLU : L₀ ≤ U₀ := by
    have h1 : L₀ ≤ 2 * p.gIn * p.dI / (p.a * p.σ) := by
      dsimp only [L₀]
      have haσ : 0 < p.a * p.σ := mul_pos p.ha p.hσ
      rw [div_le_div_iff_of_pos_right haσ]
      nlinarith [p.hgIn, p.hdI]
    exact h1.trans (le_max_left _ _)
  have hneg : equilibriumCubic p L₀ < 0 := equilibriumCubic_lower_neg p
  have hnonneg : 0 ≤ equilibriumCubic p U₀ := equilibriumCubic_upper_nonneg p
  have hmem : (0 : ℝ) ∈ Set.Icc (equilibriumCubic p L₀) (equilibriumCubic p U₀) :=
    ⟨hneg.le, hnonneg⟩
  obtain ⟨G, hGmem, hGroot⟩ := intermediate_value_Icc hLU
    (continuous_equilibriumCubic p).continuousOn hmem
  have hGpos : 0 < G := lt_of_lt_of_le hL₀_pos hGmem.1
  refine ⟨mkState G (p.gIn / (p.a * G)), ?_, ?_⟩
  · dsimp only
    rw [isHomogeneousEquilibrium_iff_cubic]
    exact ⟨hGpos, hGroot, rfl⟩
  · intro u hu
    rw [isHomogeneousEquilibrium_iff_cubic] at hu
    rcases hu with ⟨huGpos, huRoot, huI⟩
    have hGeq : u 0 = G := equilibriumCubic_pos_root_unique p huGpos hGpos huRoot hGroot
    ext i
    fin_cases i
    · simpa using hGeq
    · simp only [Fin.mk_one, mkState_apply_one, huI, hGeq]

/-- The unique spatially homogeneous equilibrium state `u⋆ = (G⋆, I⋆)`. -/
noncomputable def eqState (p : Params) : State :=
  (existsUnique_homogeneousEquilibrium p).choose

/-- Equilibrium glucose concentration `G⋆`. -/
noncomputable def eqG (p : Params) : ℝ :=
  eqState p 0

/-- Equilibrium insulin concentration `I⋆`. -/
noncomputable def eqI (p : Params) : ℝ :=
  eqState p 1

lemma eqState_spec (p : Params) : IsHomogeneousEquilibrium p (eqState p) :=
  (existsUnique_homogeneousEquilibrium p).choose_spec.1

lemma eqState_unique (p : Params) {u : State} (hu : IsHomogeneousEquilibrium p u) :
    u = eqState p :=
  (existsUnique_homogeneousEquilibrium p).choose_spec.2 u hu

lemma eqG_pos (p : Params) : 0 < eqG p :=
  ((isHomogeneousEquilibrium_iff_cubic).mp (eqState_spec p)).1

lemma eqG_cubic (p : Params) : equilibriumCubic p (eqG p) = 0 :=
  ((isHomogeneousEquilibrium_iff_cubic).mp (eqState_spec p)).2.1

lemma eqI_eq (p : Params) : eqI p = p.gIn / (p.a * eqG p) :=
  ((isHomogeneousEquilibrium_iff_cubic).mp (eqState_spec p)).2.2

lemma eqI_pos (p : Params) : 0 < eqI p := by
  rw [eqI_eq]; exact div_pos p.hgIn (mul_pos p.ha (eqG_pos p))

lemma eq_G_mul_I (p : Params) : p.a * eqG p * eqI p = p.gIn := by
  have h := (isHomogeneousEquilibrium_iff.mp (eqState_spec p)).1
  change p.gIn - p.a * eqG p * eqI p = 0 at h
  linarith

lemma eq_hill_eq (p : Params) : hillSecretion p (eqG p) = p.dI * eqI p := by
  have h := (isHomogeneousEquilibrium_iff.mp (eqState_spec p)).2
  change hillSecretion p (eqG p) - p.dI * eqI p = 0 at h
  linarith

private lemma eqG_eq_of_isHomogeneousEquilibrium {p : Params} {g i : ℝ}
    (h : IsHomogeneousEquilibrium p (mkState g i)) : eqG p = g := by
  have heq : mkState g i = eqState p := eqState_unique p h
  change eqState p 0 = g
  rw [← heq, mkState_apply_zero]

private lemma eqI_eq_of_isHomogeneousEquilibrium {p : Params} {g i : ℝ}
    (h : IsHomogeneousEquilibrium p (mkState g i)) : eqI p = i := by
  have heq : mkState g i = eqState p := eqState_unique p h
  change eqState p 1 = i
  rw [← heq, mkState_apply_one]

/-- **A priori bounds on `G⋆` and `I⋆`**:
`G_in d_i / (a σ) < G⋆ ≤ max(2 G_in d_i / (a σ), b)` and `0 < I⋆ < σ / d_i`. -/
theorem eqG_and_eqI_bounds (p : Params) :
    p.gIn * p.dI / (p.a * p.σ) < eqG p ∧
    eqG p ≤ max (2 * p.gIn * p.dI / (p.a * p.σ)) p.b ∧
    0 < eqI p ∧ eqI p < p.σ / p.dI := by
  have hI_pos : 0 < eqI p := eqI_pos p
  have hI_lt : eqI p < p.σ / p.dI := by
    rw [lt_div_iff₀ p.hdI, mul_comm, ← eq_hill_eq p]
    exact hillSecretion_lt_sigma p (eqG p)
  have hG_gt : p.gIn * p.dI / (p.a * p.σ) < eqG p := by
    have hmul : p.a * eqG p * eqI p = p.gIn := eq_G_mul_I p
    have haσ : 0 < p.a * p.σ := mul_pos p.ha p.hσ
    rw [div_lt_iff₀ haσ]
    have h2 : eqI p * p.dI < p.σ := (lt_div_iff₀ p.hdI).mp hI_lt
    have h1 : p.a * eqG p * (eqI p * p.dI) < p.a * eqG p * p.σ :=
      mul_lt_mul_of_pos_left h2 (mul_pos p.ha (eqG_pos p))
    have hLhs : p.a * eqG p * (eqI p * p.dI) = p.gIn * p.dI := by
      calc p.a * eqG p * (eqI p * p.dI) = (p.a * eqG p * eqI p) * p.dI := by ring
        _ = p.gIn * p.dI := by rw [hmul]
    have hRhs : p.a * eqG p * p.σ = eqG p * (p.a * p.σ) := by ring
    linarith
  have hG_le : eqG p ≤ max (2 * p.gIn * p.dI / (p.a * p.σ)) p.b := by
    by_contra hgt
    push Not at hgt
    set M := max (2 * p.gIn * p.dI / (p.a * p.σ)) p.b
    have hM1 : 2 * p.gIn * p.dI / (p.a * p.σ) ≤ M := le_max_left _ _
    have hM2 : p.b ≤ M := le_max_right _ _
    have hG_gt1 : 2 * p.gIn * p.dI / (p.a * p.σ) < eqG p := lt_of_le_of_lt hM1 hgt
    have hG_gt2 : p.b < eqG p := lt_of_le_of_lt hM2 hgt
    have haσ : 0 < p.a * p.σ := mul_pos p.ha p.hσ
    have h1 : 2 * p.gIn * p.dI < p.a * p.σ * eqG p := by
      have := (div_lt_iff₀ haσ).mp hG_gt1
      linarith
    have h2 : p.b ^ 2 < eqG p ^ 2 := by nlinarith [p.hb]
    have hcub := eqG_cubic p
    unfold equilibriumCubic at hcub
    have h3 : 2 * p.dI * p.gIn * eqG p ^ 2 < p.a * p.σ * eqG p ^ 3 := by
      have hsq : 0 < eqG p ^ 2 := sq_pos_of_pos (eqG_pos p)
      nlinarith
    have h4 : p.dI * p.gIn * p.b ^ 2 < p.dI * p.gIn * eqG p ^ 2 :=
      mul_lt_mul_of_pos_left h2 (mul_pos p.hdI p.hgIn)
    linarith
  exact ⟨hG_gt, hG_le, hI_pos, hI_lt⟩

/-- Sharp strict upper bound on `G⋆` whenever `b ≠ 2 G_in d_i / (a σ)`. -/
theorem eqG_lt_upper_of_ne (p : Params) (hne : p.b ≠ 2 * p.gIn * p.dI / (p.a * p.σ)) :
    eqG p < max (2 * p.gIn * p.dI / (p.a * p.σ)) p.b := by
  have hle := (eqG_and_eqI_bounds p).2.1
  rcases eq_or_lt_of_le hle with heq | hlt
  · exfalso
    have hpos := equilibriumCubic_upper_pos_of_ne p hne
    rw [← heq] at hpos
    linarith [eqG_cubic p]
  · exact hlt

/-- **Upper-bound equality witness**: when `a = 1, σ = 2, d_i = 1, G_in = 1, b = 1`
(satisfying all standing parameter positivity assumptions), we have `b = 2 G_in d_i / (a σ) = 1`
and the unique equilibrium satisfies `G⋆ = 1 = max(2 G_in d_i / (a σ), b)`, demonstrating that
equality is attained on the boundary `b = 2 G_in d_i / (a σ)`. -/
theorem eqG_upper_equality_counterexample :
    ∃ p : Params, eqG p = max (2 * p.gIn * p.dI / (p.a * p.σ)) p.b := by
  let p : Params :=
    { L := 1, c := 1, gIn := 1, a := 1, b := 1, dI := 1, σ := 2, α₁ := 1, α₂ := 2,
      hL := by norm_num, hc := by norm_num, hgIn := by norm_num, ha := by norm_num,
      hb := by norm_num, hdI := by norm_num, hσ := by norm_num,
      hα₁ := by norm_num, hα₂ := by norm_num }
  refine ⟨p, ?_⟩
  have h1 : IsHomogeneousEquilibrium p (mkState 1 1) := by
    rw [isHomogeneousEquilibrium_iff_cubic]
    refine ⟨by norm_num, ?_, by norm_num [p]⟩
    norm_num [equilibriumCubic, p]
  have hG : eqG p = 1 := eqG_eq_of_isHomogeneousEquilibrium h1
  rw [hG]
  norm_num [p]

/-! ### Linearization `B`, Hurwitz stability, and exponential matrix decay -/

/-- The linearized `2 × 2` Jacobian matrix `B = jacobianMatrix p G⋆ I⋆` at the unique
equilibrium `u⋆ = (G⋆, I⋆)`. -/
noncomputable def eqJacobian (p : Params) : Matrix (Fin 2) (Fin 2) ℝ :=
  jacobianMatrix p (eqG p) (eqI p)

lemma eqJacobian_def (p : Params) :
    eqJacobian p = jacobianMatrix p (eqG p) (eqI p) := rfl

/-- Continuous linear map `B : State →L[ℝ] State` at the unique equilibrium `u⋆`. -/
noncomputable def eqJacobianCLM (p : Params) : State →L[ℝ] State :=
  jacobianCLM p (eqG p) (eqI p)

lemma eqJacobianCLM_def (p : Params) :
    eqJacobianCLM p = jacobianCLM p (eqG p) (eqI p) := rfl

lemma trace_eqJacobian_neg (p : Params) : (eqJacobian p).trace < 0 := by
  rw [Matrix.trace_fin_two]
  simp only [eqJacobian, jacobianMatrix_00, jacobianMatrix_11]
  have haI : 0 < p.a * eqI p := mul_pos p.ha (eqI_pos p)
  linarith [p.hdI]

lemma det_eqJacobian_pos (p : Params) : 0 < (eqJacobian p).det := by
  rw [Matrix.det_fin_two]
  simp only [eqJacobian, jacobianMatrix_00, jacobianMatrix_01, jacobianMatrix_10, jacobianMatrix_11]
  have h1 : 0 < p.a * eqI p * p.dI := mul_pos (mul_pos p.ha (eqI_pos p)) p.hdI
  have hnum : 0 < 2 * p.σ * p.b ^ 2 * eqG p :=
    mul_pos (mul_pos (mul_pos (by norm_num) p.hσ) (sq_pos_of_pos p.hb)) (eqG_pos p)
  have h2 : 0 < p.a * eqG p * (2 * p.σ * p.b ^ 2 * eqG p / (p.b ^ 2 + eqG p ^ 2) ^ 2) :=
    mul_pos (mul_pos p.ha (eqG_pos p)) (div_pos hnum (sq_pos_of_pos (denom_hill_pos p (eqG p))))
  linarith

private lemma trace_eqJacobian_eq (p : Params) :
    (eqJacobian p).trace = -(p.a * eqI p + p.dI) := by
  rw [Matrix.trace_fin_two]
  simp only [eqJacobian, jacobianMatrix_00, jacobianMatrix_11]
  ring

private lemma det_eqJacobian_eq (p : Params) :
    (eqJacobian p).det =
      p.a * eqI p * p.dI + 2 * p.a * p.dI ^ 2 * p.b ^ 2 * eqI p ^ 2 / (p.σ * eqG p ^ 2) := by
  rw [Matrix.det_fin_two]
  simp only [eqJacobian, jacobianMatrix_00, jacobianMatrix_01, jacobianMatrix_10, jacobianMatrix_11]
  have hhill : p.σ * eqG p ^ 2 / (p.b ^ 2 + eqG p ^ 2) = p.dI * eqI p := by
    rw [← hillSecretion_def]; exact eq_hill_eq p
  have hden : p.b ^ 2 + eqG p ^ 2 ≠ 0 := (denom_hill_pos p (eqG p)).ne'
  have hσG2 : p.σ * eqG p ^ 2 ≠ 0 := mul_ne_zero p.hσ.ne' (pow_ne_zero 2 (eqG_pos p).ne')
  have hdI : p.dI * eqI p ≠ 0 := mul_ne_zero p.hdI.ne' (eqI_pos p).ne'
  have hsub : p.b ^ 2 + eqG p ^ 2 = p.σ * eqG p ^ 2 / (p.dI * eqI p) := by
    rw [eq_div_iff hdI]
    have := (div_eq_iff hden).mp hhill
    linarith
  have hterm : p.a * eqG p * (2 * p.σ * p.b ^ 2 * eqG p / (p.b ^ 2 + eqG p ^ 2) ^ 2) =
      2 * p.a * p.dI ^ 2 * p.b ^ 2 * eqI p ^ 2 / (p.σ * eqG p ^ 2) := by
    rw [hsub]
    field_simp [hσG2, hdI]
  linarith

/-- Exact characteristic polynomial evaluation `(λ + a I⋆)(λ + d_i) +
2 a d_i² b² I⋆² / (σ G⋆²)` of the equilibrium Jacobian `B = eqJacobian p`, showing the exact
positive coupling term. -/
theorem eqJacobian_charpoly_eval (p : Params) (z : ℂ) :
    aeval z (eqJacobian p).charpoly =
      (z + (p.a * eqI p : ℝ)) * (z + (p.dI : ℝ)) +
        ((2 * p.a * p.dI ^ 2 * p.b ^ 2 * eqI p ^ 2 / (p.σ * eqG p ^ 2) : ℝ) : ℂ) := by
  have hchar : (eqJacobian p).charpoly =
      X ^ 2 - C (eqJacobian p).trace * X + C (eqJacobian p).det := by
    simp [Matrix.charpoly_fin_two]
  rw [hchar]
  simp only [map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C]
  rw [trace_eqJacobian_eq p, det_eqJacobian_eq p]
  simp only [Complex.coe_algebraMap, Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_mul]
  ring

/-- Exact algebraic identity for the quadratic discriminant `(tr B)² - 4 det B` of the
equilibrium Jacobian `B = eqJacobian p`:
`(tr B)² - 4 det B = (a I⋆ - d_i)² - 8 a d_i² b² I⋆² / (σ G⋆²)`. -/
theorem eqJacobian_discriminant_eq (p : Params) :
    (eqJacobian p).trace ^ 2 - 4 * (eqJacobian p).det =
      (p.a * eqI p - p.dI) ^ 2 -
        8 * p.a * p.dI ^ 2 * p.b ^ 2 * eqI p ^ 2 / (p.σ * eqG p ^ 2) := by
  rw [trace_eqJacobian_eq p, det_eqJacobian_eq p]
  ring

/-- **Discriminant factor-of-4 discrepancy witness**: for `a = 1, b = 1, d_i = 1, G_in = 1, σ = 2`,
the unique equilibrium is `G⋆ = 1, I⋆ = 1`. The expression
`(a I⋆ - d_i)² - 2 a d_i² b² I⋆² / (σ G⋆²) = -1` differs from the true characteristic-polynomial
discriminant `(tr B)² - 4 det B = -4`, and plugging it into the quadratic eigenvalue formula
`(-(a I⋆ + d_i) + i √(-disc)) / 2` yields `-1 + (1/2) i`, which is not a root of
`(eqJacobian p).charpoly`. -/
theorem appendixA1_discriminant_factor_counterexample :
    ∃ p : Params,
      (p.a * eqI p - p.dI) ^ 2 -
        2 * p.a * p.dI ^ 2 * p.b ^ 2 * eqI p ^ 2 / (p.σ * eqG p ^ 2) = -1 ∧
      (eqJacobian p).trace ^ 2 - 4 * (eqJacobian p).det = -4 ∧
      (p.a * eqI p - p.dI) ^ 2 -
        2 * p.a * p.dI ^ 2 * p.b ^ 2 * eqI p ^ 2 / (p.σ * eqG p ^ 2) ≠
        (eqJacobian p).trace ^ 2 - 4 * (eqJacobian p).det ∧
      aeval (⟨-(p.a * eqI p + p.dI) / 2,
        Real.sqrt (-((p.a * eqI p - p.dI) ^ 2 -
          2 * p.a * p.dI ^ 2 * p.b ^ 2 * eqI p ^ 2 / (p.σ * eqG p ^ 2))) / 2⟩ : ℂ)
        (eqJacobian p).charpoly ≠ 0 := by
  let p : Params :=
    { L := 1, c := 1, gIn := 1, a := 1, b := 1, dI := 1, σ := 2, α₁ := 1, α₂ := 2,
      hL := by norm_num, hc := by norm_num, hgIn := by norm_num, ha := by norm_num,
      hb := by norm_num, hdI := by norm_num, hσ := by norm_num,
      hα₁ := by norm_num, hα₂ := by norm_num }
  refine ⟨p, ?_⟩
  have h1 : IsHomogeneousEquilibrium p (mkState 1 1) := by
    rw [isHomogeneousEquilibrium_iff_cubic]
    refine ⟨by norm_num, ?_, by norm_num [p]⟩
    norm_num [equilibriumCubic, p]
  have hG : eqG p = 1 := eqG_eq_of_isHomogeneousEquilibrium h1
  have hI : eqI p = 1 := eqI_eq_of_isHomogeneousEquilibrium h1
  have hdiscApp : (p.a * eqI p - p.dI) ^ 2 -
      2 * p.a * p.dI ^ 2 * p.b ^ 2 * eqI p ^ 2 / (p.σ * eqG p ^ 2) = -1 := by
    simp only [hG, hI, p]
    norm_num
  have hdiscTrue : (eqJacobian p).trace ^ 2 - 4 * (eqJacobian p).det = -4 := by
    rw [eqJacobian_discriminant_eq p]
    simp only [hG, hI, p]
    norm_num
  refine ⟨hdiscApp, hdiscTrue, by rw [hdiscApp, hdiscTrue]; norm_num, ?_⟩
  rw [hdiscApp, eqJacobian_charpoly_eval]
  simp only [hG, hI, p, neg_neg, Real.sqrt_one]
  intro hzero
  have hre := congrArg Complex.re hzero
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.add_im] at hre
  norm_num at hre

/-- **Hurwitz stability of the equilibrium Jacobian `B`**: every complex eigenvalue of
`eqJacobian p` has strictly negative real part. -/
theorem isHurwitzStable_eqJacobian (p : Params) : (eqJacobian p).IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_fin_two_iff]
  exact ⟨trace_eqJacobian_neg p, det_eqJacobian_pos p⟩

/-- **Exponential decay of `e^{Bx}`**: there exist `M > 0` and `ρ > 0` such that
`‖NormedSpace.exp (x • eqJacobianCLM p)‖ ≤ M * Real.exp (-ρ * x)` for all `x ≥ 0` (in the standard
Euclidean operator norm on `State = EuclideanSpace ℝ (Fin 2)`). -/
theorem eqJacobian_exp_decay (p : Params) :
    ∃ M ρ : ℝ, 0 < M ∧ 0 < ρ ∧ ∀ x : ℝ, 0 ≤ x →
      ‖NormedSpace.exp (x • eqJacobianCLM p)‖ ≤ M * Real.exp (-ρ * x) := by
  have hchar : aeval (eqJacobianCLM p) (eqJacobian p).charpoly = 0 := by
    have hφ : eqJacobianCLM p = matrixToCLMAlgHom (eqJacobian p) := by
      rw [matrixToCLMAlgHom_apply, eqJacobian_def, ← jacobianCLM_def, eqJacobianCLM_def]
    have heval : matrixToCLMAlgHom (aeval (eqJacobian p) (eqJacobian p).charpoly) =
        aeval (matrixToCLMAlgHom (eqJacobian p)) (eqJacobian p).charpoly :=
      (Polynomial.aeval_algHom_apply matrixToCLMAlgHom (eqJacobian p)
        (eqJacobian p).charpoly).symm
    rw [hφ, ← heval, Matrix.aeval_self_charpoly, map_zero]
  exact (eqJacobianCLM p).exists_norm_exp_smul_le_of_aeval_eq_zero hchar
    (Matrix.isHurwitzStable_iff.mp (isHurwitzStable_eqJacobian p))

/-- **Witness that `B` can have non-real complex conjugate eigenvalues**: for `a = 1, σ = 10,
b = 1, d_i = 1, G_in = 1`, the unique equilibrium is `G⋆ = 1/2, I⋆ = 2`, and the discriminant
`(tr B)² - 4 det B = -11.8 < 0`, so `eqJacobian p` has non-real complex conjugate eigenvalues. -/
theorem eqJacobian_complex_eigenvalues_witness :
    ∃ p : Params, (eqJacobian p).trace ^ 2 - 4 * (eqJacobian p).det < 0 := by
  let p : Params :=
    { L := 1, c := 1, gIn := 1, a := 1, b := 1, dI := 1, σ := 10, α₁ := 1, α₂ := 2,
      hL := by norm_num, hc := by norm_num, hgIn := by norm_num, ha := by norm_num,
      hb := by norm_num, hdI := by norm_num, hσ := by norm_num,
      hα₁ := by norm_num, hα₂ := by norm_num }
  refine ⟨p, ?_⟩
  have h1 : IsHomogeneousEquilibrium p (mkState (1 / 2) 2) := by
    rw [isHomogeneousEquilibrium_iff_cubic]
    refine ⟨by norm_num, ?_, by norm_num [p]⟩
    norm_num [equilibriumCubic, p]
  have hG : eqG p = 1 / 2 := eqG_eq_of_isHomogeneousEquilibrium h1
  have hI : eqI p = 2 := eqI_eq_of_isHomogeneousEquilibrium h1
  rw [Matrix.trace_fin_two, Matrix.det_fin_two]
  simp only [eqJacobian, jacobianMatrix_00, jacobianMatrix_01, jacobianMatrix_10, jacobianMatrix_11,
    hG, hI, p]
  norm_num

/-! ### Global asymptotic stability of `u⋆` in the positive quadrant `ℝ²₊` -/

/-- A differentiable trajectory `t ↦ (G t, I t)` solves the spatially homogeneous ODE system on
`[0, ∞)` if it satisfies `G' = G_in - a G I` and `I' = σ G² / (b² + G²) - d_i I` for all
`t ≥ 0`. -/
def IsHomogeneousODESol (p : Params) (G I : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t →
    HasDerivAt G (reactionG p (G t) (I t)) t ∧ HasDerivAt I (reactionI p (G t) (I t)) t

lemma isHomogeneousODESol_def (p : Params) (G I : ℝ → ℝ) :
    IsHomogeneousODESol p G I =
      (∀ t : ℝ, 0 ≤ t →
        HasDerivAt G (reactionG p (G t) (I t)) t ∧
        HasDerivAt I (reactionI p (G t) (I t)) t) := rfl

@[simp, grind =]
lemma isHomogeneousODESol_iff {p : Params} {G I : ℝ → ℝ} :
    IsHomogeneousODESol p G I ↔
      ∀ t : ℝ, 0 ≤ t →
        HasDerivAt G (p.gIn - p.a * G t * I t) t ∧
        HasDerivAt I (hillSecretion p (G t) - p.dI * I t) t := Iff.rfl

/-- Positive invariance of the open first quadrant `(0, ∞)²` for the spatially homogeneous ODE: if
`G 0 > 0` and `I 0 > 0`, then `G t > 0` and `I t > 0` for all `t ≥ 0`. -/
theorem homogeneousODE_pos_invariant (p : Params) {G I : ℝ → ℝ}
    (hsol : IsHomogeneousODESol p G I) (hG0 : 0 < G 0) (hI0 : 0 < I 0) :
    ∀ t : ℝ, 0 ≤ t → 0 < G t ∧ 0 < I t := by
  have hIpos : ∀ t : ℝ, 0 ≤ t → 0 < I t := by
    intro t ht
    let ψ : ℝ → ℝ := fun s ↦ Real.exp (p.dI * s) * I s
    have hψ_deriv : ∀ s ∈ Icc 0 t,
        HasDerivAt ψ (Real.exp (p.dI * s) * hillSecretion p (G s)) s := by
      intro s hs
      have h1 : HasDerivAt (fun r ↦ Real.exp (p.dI * r))
          (Real.exp (p.dI * s) * p.dI) s := by
        simpa [mul_comm] using ((hasDerivAt_id s).const_mul p.dI).exp
      have h2 := (hsol s hs.1).2
      have hprod := h1.mul h2
      convert hprod using 1
      rw [reactionI_def]
      ring
    have hmono : MonotoneOn ψ (Icc 0 t) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t) ?_ ?_ ?_
      · exact fun s hs ↦ (hψ_deriv s hs).continuousAt.continuousWithinAt
      · exact fun s hs ↦ (hψ_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [(hψ_deriv s (interior_subset hs)).deriv]
        exact mul_nonneg (Real.exp_nonneg _) (hillSecretion_nonneg p (G s))
    have hle : ψ 0 ≤ ψ t := hmono (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
    have h0 : 0 < ψ 0 := by simpa [ψ] using hI0
    have hpos : 0 < Real.exp (p.dI * t) * I t := lt_of_lt_of_le h0 hle
    exact (mul_pos_iff_of_pos_left (Real.exp_pos _)).mp hpos
  have hGpos : ∀ t : ℝ, 0 ≤ t → 0 < G t := by
    intro t ht
    by_contra hle
    push Not at hle
    have hG_cont : ContinuousOn G (Icc 0 t) :=
      fun s hs ↦ (hsol s hs.1).1.continuousAt.continuousWithinAt
    set S : Set ℝ := {s ∈ Icc 0 t | G s ≤ 0}
    have hS_closed : IsClosed S :=
      hG_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hS_ne : S.Nonempty := ⟨t, right_mem_Icc.mpr ht, hle⟩
    have hS_bdd : BddBelow S := ⟨0, fun s hs ↦ hs.1.1⟩
    set t₀ := sInf S
    have ht₀_mem : t₀ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have ht₀_pos : 0 < t₀ := by
      rcases eq_or_lt_of_le ht₀_mem.1.1 with h0 | hpos
      · exfalso; have := ht₀_mem.2; rw [← h0] at this; linarith
      · exact hpos
    have hGt₀_zero : G t₀ = 0 := by
      apply le_antisymm ht₀_mem.2
      by_contra hneg
      push Not at hneg
      have hcont := (hsol t₀ ht₀_mem.1.1).1.continuousAt
      have hev : ∀ᶠ s in 𝓝 t₀, G s < 0 := hcont.eventually (gt_mem_nhds hneg)
      rw [Metric.eventually_nhds_iff] at hev
      obtain ⟨δ, hδ, hball⟩ := hev
      set s₁ := max 0 (t₀ - δ / 2)
      have hs₁_lt : s₁ < t₀ := max_lt ht₀_pos (by linarith)
      have hs₁_dist : dist s₁ t₀ < δ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs₁_lt)]
        have : t₀ - δ / 2 ≤ s₁ := le_max_right _ _
        linarith
      have hs₁_mem : s₁ ∈ S :=
        ⟨⟨le_max_left _ _, hs₁_lt.le.trans ht₀_mem.1.2⟩, (hball hs₁_dist).le⟩
      exact not_lt_of_ge (csInf_le hS_bdd hs₁_mem) hs₁_lt
    have hderiv := (hsol t₀ ht₀_mem.1.1).1
    have hslope := hderiv.tendsto_slope_zero_left
    have hpos_ev : ∀ᶠ h in 𝓝[<] (0 : ℝ), 0 < h⁻¹ * (G (t₀ + h) - G t₀) :=
      hslope.eventually (lt_mem_nhds (by
        rw [reactionG_def, hGt₀_zero]; simpa using p.hgIn))
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hpos_ev
    obtain ⟨δ, hδ, hball⟩ := hpos_ev
    set h := -min (δ / 2) (t₀ / 2)
    have hh_neg : h < 0 := by
      dsimp only [h]
      have : 0 < min (δ / 2) (t₀ / 2) := lt_min (half_pos hδ) (half_pos ht₀_pos)
      linarith
    have hh_dist : dist h 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_neg hh_neg]
      dsimp only [h]
      linarith [min_le_left (δ / 2) (t₀ / 2)]
    have hquot_pos : 0 < h⁻¹ * (G (t₀ + h) - G t₀) := hball hh_dist hh_neg
    have hG_neg : G (t₀ + h) < 0 := by
      rw [hGt₀_zero, sub_zero] at hquot_pos
      have hhinv : h⁻¹ < 0 := inv_lt_zero.mpr hh_neg
      nlinarith
    have hs_mem : t₀ + h ∈ S := by
      refine ⟨⟨?_, ?_⟩, hG_neg.le⟩
      · dsimp only [h]
        linarith [min_le_right (δ / 2) (t₀ / 2)]
      · linarith [ht₀_mem.1.2]
    have hle_inf : t₀ ≤ t₀ + h := csInf_le hS_bdd hs_mem
    linarith
  exact fun t ht ↦ ⟨hGpos t ht, hIpos t ht⟩

/-- The Hill secretion function `hillSecretion p` is strictly increasing on `(0, ∞)`. -/
lemma hillSecretion_strictMonoOn_Ioi (p : Params) :
    StrictMonoOn (hillSecretion p) (Ioi 0) := by
  intro x hx y hy hxy
  rw [hillSecretion_def, hillSecretion_def,
    div_lt_div_iff₀ (denom_hill_pos p x) (denom_hill_pos p y)]
  have hx0 : 0 < x := hx
  have hy0 : 0 < y := hy
  have hsq : x ^ 2 < y ^ 2 := by nlinarith
  have hb2 : 0 < p.b ^ 2 := sq_pos_of_pos p.hb
  have hpos : 0 < p.σ * p.b ^ 2 * (y ^ 2 - x ^ 2) :=
    mul_pos (mul_pos p.hσ hb2) (sub_pos.mpr hsq)
  linarith

private noncomputable def lyapunovG (p : Params) (G : ℝ) : ℝ :=
  (p.σ / (2 * p.a)) * Real.log ((p.b ^ 2 + G ^ 2) / (p.b ^ 2 + eqG p ^ 2))
    - (hillSecretion p (eqG p) / p.a) * Real.log (G / eqG p)

private lemma lyapunovG_def (p : Params) (G : ℝ) :
    lyapunovG p G =
      (p.σ / (2 * p.a)) * Real.log ((p.b ^ 2 + G ^ 2) / (p.b ^ 2 + eqG p ^ 2))
        - (hillSecretion p (eqG p) / p.a) * Real.log (G / eqG p) := rfl

private lemma lyapunovG_eqG (p : Params) : lyapunovG p (eqG p) = 0 := by
  rw [lyapunovG_def, div_self (denom_hill_pos p (eqG p)).ne', div_self (eqG_pos p).ne',
    Real.log_one]
  ring

private lemma hasDerivAt_lyapunovG (p : Params) {G : ℝ} (hG : 0 < G) :
    HasDerivAt (lyapunovG p) ((hillSecretion p G - hillSecretion p (eqG p)) / (p.a * G)) G := by
  have h1 : HasDerivAt (fun x : ℝ ↦ (p.b ^ 2 + x ^ 2) / (p.b ^ 2 + eqG p ^ 2))
      ((2 * G) / (p.b ^ 2 + eqG p ^ 2)) G := by
    have hpow : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * G) G := by
      simpa using hasDerivAt_pow 2 G
    simpa using (hpow.const_add (p.b ^ 2)).div_const (p.b ^ 2 + eqG p ^ 2)
  have h1_pos : (p.b ^ 2 + G ^ 2) / (p.b ^ 2 + eqG p ^ 2) ≠ 0 :=
    div_ne_zero (denom_hill_pos p G).ne' (denom_hill_pos p (eqG p)).ne'
  have hlog1 : HasDerivAt (fun x : ℝ ↦ Real.log ((p.b ^ 2 + x ^ 2) / (p.b ^ 2 + eqG p ^ 2)))
      (((2 * G) / (p.b ^ 2 + eqG p ^ 2)) / ((p.b ^ 2 + G ^ 2) / (p.b ^ 2 + eqG p ^ 2))) G :=
    h1.log h1_pos
  have h2 : HasDerivAt (fun x : ℝ ↦ x / eqG p) (1 / eqG p) G :=
    (hasDerivAt_id G).div_const (eqG p)
  have h2_pos : G / eqG p ≠ 0 := div_ne_zero hG.ne' (eqG_pos p).ne'
  have hlog2 : HasDerivAt (fun x : ℝ ↦ Real.log (x / eqG p))
      ((1 / eqG p) / (G / eqG p)) G := h2.log h2_pos
  have hcomb := (hlog1.const_mul (p.σ / (2 * p.a))).sub
    (hlog2.const_mul (hillSecretion p (eqG p) / p.a))
  refine hcomb.congr_deriv ?_
  rw [hillSecretion_def, hillSecretion_def]
  have hden : p.b ^ 2 + G ^ 2 ≠ 0 := (denom_hill_pos p G).ne'
  have hdenStar : p.b ^ 2 + eqG p ^ 2 ≠ 0 := (denom_hill_pos p (eqG p)).ne'
  have ha : p.a ≠ 0 := p.ha.ne'
  have hGne : G ≠ 0 := hG.ne'
  have hGStar : eqG p ≠ 0 := (eqG_pos p).ne'
  field_simp [hden, hdenStar, ha, hGne, hGStar]

private lemma lyapunovG_nonneg (p : Params) {G : ℝ} (hG : 0 < G) :
    0 ≤ lyapunovG p G := by
  rcases lt_trichotomy G (eqG p) with hlt | heq | hgt
  · have hanti : AntitoneOn (lyapunovG p) (Icc G (eqG p)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc G (eqG p)) ?_ ?_ ?_
      · exact fun x hx ↦
          (hasDerivAt_lyapunovG p (lt_of_lt_of_le hG hx.1)).continuousAt.continuousWithinAt
      · exact fun x hx ↦
          (hasDerivAt_lyapunovG p
            (lt_of_lt_of_le hG (interior_subset hx).1)).differentiableAt.differentiableWithinAt
      · intro x hx
        have hxIcc := interior_subset hx
        have hxpos : 0 < x := lt_of_lt_of_le hG hxIcc.1
        rw [(hasDerivAt_lyapunovG p hxpos).deriv]
        have hxlt : x < eqG p := by rw [interior_Icc] at hx; exact hx.2
        have hhill : hillSecretion p x < hillSecretion p (eqG p) :=
          hillSecretion_strictMonoOn_Ioi p hxpos (eqG_pos p) hxlt
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) (mul_nonneg p.ha.le hxpos.le)
    rw [← lyapunovG_eqG p]
    exact hanti (left_mem_Icc.mpr hlt.le) (right_mem_Icc.mpr hlt.le) hlt.le
  · rw [heq, lyapunovG_eqG p]
  · have hmono : MonotoneOn (lyapunovG p) (Icc (eqG p) G) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc (eqG p) G) ?_ ?_ ?_
      · exact fun x hx ↦
          (hasDerivAt_lyapunovG p (lt_of_lt_of_le (eqG_pos p) hx.1)).continuousAt.continuousWithinAt
      · exact fun x hx ↦
          (hasDerivAt_lyapunovG p
            (lt_of_lt_of_le (eqG_pos p)
              (interior_subset hx).1)).differentiableAt.differentiableWithinAt
      · intro x hx
        have hxIcc := interior_subset hx
        have hxpos : 0 < x := lt_of_lt_of_le (eqG_pos p) hxIcc.1
        rw [(hasDerivAt_lyapunovG p hxpos).deriv]
        have hxgt : eqG p < x := by rw [interior_Icc] at hx; exact hx.1
        have hhill : hillSecretion p (eqG p) < hillSecretion p x :=
          hillSecretion_strictMonoOn_Ioi p (eqG_pos p) hxpos hxgt
        exact div_nonneg (by linarith) (mul_nonneg p.ha.le hxpos.le)
    rw [← lyapunovG_eqG p]
    exact hmono (left_mem_Icc.mpr hgt.le) (right_mem_Icc.mpr hgt.le) hgt.le

/-- **Strict Volterra--Hill Lyapunov function on `(0, ∞)²`**:
`V(G, I) = (σ / (2 a)) log((b² + G²) / (b² + G⋆²)) - (h(G⋆) / a) log(G / G⋆) + (I - I⋆)² / 2`,
where the first two terms form the exact primitive `∫_{G⋆}^G (h(s) - h(G⋆)) / (a s) ds`. -/
noncomputable def lyapunovV (p : Params) (G I : ℝ) : ℝ :=
  (p.σ / (2 * p.a)) * Real.log ((p.b ^ 2 + G ^ 2) / (p.b ^ 2 + eqG p ^ 2))
    - (hillSecretion p (eqG p) / p.a) * Real.log (G / eqG p)
    + (1 / 2) * (I - eqI p) ^ 2

lemma lyapunovV_def (p : Params) (G I : ℝ) :
    lyapunovV p G I =
      (p.σ / (2 * p.a)) * Real.log ((p.b ^ 2 + G ^ 2) / (p.b ^ 2 + eqG p ^ 2))
        - (hillSecretion p (eqG p) / p.a) * Real.log (G / eqG p)
        + (1 / 2) * (I - eqI p) ^ 2 := rfl

private lemma lyapunovV_eq_lyapunovG (p : Params) (G I : ℝ) :
    lyapunovV p G I = lyapunovG p G + (1 / 2) * (I - eqI p) ^ 2 := rfl

@[simp]
lemma lyapunovV_eqState (p : Params) : lyapunovV p (eqG p) (eqI p) = 0 := by
  rw [lyapunovV_eq_lyapunovG, lyapunovG_eqG, sub_self]
  ring

/-- Nonnegativity of `lyapunovV p G I` for all `G > 0` and `I : ℝ`. -/
lemma lyapunovV_nonneg (p : Params) {G I : ℝ} (hG : 0 < G) :
    0 ≤ lyapunovV p G I := by
  rw [lyapunovV_eq_lyapunovG]
  exact add_nonneg (lyapunovG_nonneg p hG) (mul_nonneg (by norm_num) (sq_nonneg _))

/-- Exact Lyapunov dissipation identity along any positive trajectory:
`d/dt V(G(t), I(t)) = -d_i (I(t) - I⋆)² - (I⋆ / G(t)) (h(G(t)) - h(G⋆)) (G(t) - G⋆)`. -/
theorem hasDerivAt_lyapunovV_along_sol (p : Params) {G I : ℝ → ℝ}
    (hsol : IsHomogeneousODESol p G I) {t : ℝ} (ht : 0 ≤ t) (hGt : 0 < G t) :
    HasDerivAt (fun s ↦ lyapunovV p (G s) (I s))
      (-(p.dI * (I t - eqI p) ^ 2 +
        (eqI p / G t) * (hillSecretion p (G t) - hillSecretion p (eqG p)) * (G t - eqG p))) t := by
  have hG_deriv := (hsol t ht).1
  have hI_deriv := (hsol t ht).2
  have hφ_deriv := (hasDerivAt_lyapunovG p hGt).comp t hG_deriv
  have hIpart : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * (I s - eqI p) ^ 2)
      ((I t - eqI p) * reactionI p (G t) (I t)) t := by
    have hsub : HasDerivAt (fun s ↦ I s - eqI p) (reactionI p (G t) (I t)) t :=
      hI_deriv.sub_const (eqI p)
    have hsq := (hsub.pow 2).const_mul (1 / 2 : ℝ)
    convert hsq using 1
    ring
  have hsum := hφ_deriv.add hIpart
  refine hsum.congr_deriv ?_
  have hgIn : p.gIn = p.a * eqG p * eqI p := (eq_G_mul_I p).symm
  have hhillStar : hillSecretion p (eqG p) = p.dI * eqI p := eq_hill_eq p
  rw [reactionG_def, reactionI_def, hgIn]
  have ha : p.a ≠ 0 := p.ha.ne'
  have hGtne : G t ≠ 0 := hGt.ne'
  field_simp [ha, hGtne]
  rw [hhillStar]
  ring

/-- Coercivity of `lyapunovV` on `(0, ∞) × ℝ`: for every sublevel set `lyapunovV p G I ≤ C` with
`G > 0`, `G` is bounded away from `0` and `+∞` and `|I - I⋆|` is bounded. -/
lemma lyapunovV_sublevel_compact_bounds (p : Params) (C : ℝ) :
    ∃ Gmin Gmax Imax : ℝ, 0 < Gmin ∧ Gmin ≤ Gmax ∧ 0 ≤ Imax ∧
      ∀ G I : ℝ, 0 < G → lyapunovV p G I ≤ C →
        Gmin ≤ G ∧ G ≤ Gmax ∧ |I - eqI p| ≤ Imax := by
  set gStar := hillSecretion p (eqG p)
  have hgStar_pos : 0 < gStar := by
    dsimp only [gStar]
    rw [hillSecretion_def]
    exact div_pos (mul_pos p.hσ (sq_pos_of_pos (eqG_pos p))) (denom_hill_pos p (eqG p))
  have hgStar_lt : gStar < p.σ := hillSecretion_lt_sigma p (eqG p)
  have hgap : 0 < (p.σ - gStar) / p.a := div_pos (by linarith) p.ha
  set K₀ := (p.σ / (2 * p.a)) * Real.log (p.b ^ 2 / (p.b ^ 2 + eqG p ^ 2))
  set K₁ := (p.σ / (2 * p.a)) * Real.log (eqG p ^ 2 / (p.b ^ 2 + eqG p ^ 2))
  set Gmin := eqG p * Real.exp (-((max C 0 - K₀) * p.a / gStar + 1))
  set Gmax := max Gmin (eqG p * Real.exp ((max C 0 - K₁) / ((p.σ - gStar) / p.a) + 1))
  set Imax := Real.sqrt (2 * max C 0) + 1
  refine ⟨Gmin, Gmax, Imax, mul_pos (eqG_pos p) (Real.exp_pos _), le_max_left _ _,
    add_nonneg (Real.sqrt_nonneg _) zero_le_one, ?_⟩
  intro G I hG hV
  have hV' : lyapunovV p G I ≤ max C 0 := hV.trans (le_max_left C 0)
  have hI_nonneg : 0 ≤ (1 / 2 : ℝ) * (I - eqI p) ^ 2 := by positivity
  have hφ_le_G : lyapunovG p G ≤ max C 0 := by
    rw [lyapunovV_eq_lyapunovG] at hV'
    linarith
  have hφ_le : (p.σ / (2 * p.a)) * Real.log ((p.b ^ 2 + G ^ 2) / (p.b ^ 2 + eqG p ^ 2)) -
      (gStar / p.a) * Real.log (G / eqG p) ≤ max C 0 := by
    rwa [← lyapunovG_def]
  have hσ2a_nn : 0 ≤ p.σ / (2 * p.a) := div_nonneg p.hσ.le (mul_pos (by norm_num) p.ha).le
  have hG_ge : Gmin ≤ G := by
    have hlog_ge : Real.log (p.b ^ 2 / (p.b ^ 2 + eqG p ^ 2)) ≤
        Real.log ((p.b ^ 2 + G ^ 2) / (p.b ^ 2 + eqG p ^ 2)) := by
      apply Real.log_le_log (div_pos (sq_pos_of_pos p.hb) (denom_hill_pos p (eqG p)))
      exact div_le_div_of_nonneg_right (by linarith [sq_nonneg G]) (denom_hill_pos p (eqG p)).le
    have hK0_le : K₀ ≤ (p.σ / (2 * p.a)) * Real.log ((p.b ^ 2 + G ^ 2) / (p.b ^ 2 + eqG p ^ 2)) :=
      mul_le_mul_of_nonneg_left hlog_ge hσ2a_nn
    have hlogG_ge : -((max C 0 - K₀) * p.a / gStar) ≤ Real.log (G / eqG p) := by
      have h1 : -(gStar / p.a) * Real.log (G / eqG p) ≤ max C 0 - K₀ := by linarith
      have hga : 0 < gStar / p.a := div_pos hgStar_pos p.ha
      have h2 : -Real.log (G / eqG p) ≤ (max C 0 - K₀) / (gStar / p.a) := by
        rw [le_div_iff₀ hga]; linarith
      have h3 : (max C 0 - K₀) / (gStar / p.a) = (max C 0 - K₀) * p.a / gStar := by
        field_simp [p.ha.ne', hgStar_pos.ne']
      linarith
    have hexp := Real.exp_le_exp.mpr (show -((max C 0 - K₀) * p.a / gStar + 1) ≤
        Real.log (G / eqG p) by linarith)
    rw [Real.exp_log (div_pos hG (eqG_pos p))] at hexp
    have := (le_div_iff₀ (eqG_pos p)).mp hexp
    dsimp only [Gmin]; linarith
  have hG_le : G ≤ Gmax := by
    have hlog_ge2 : Real.log (G ^ 2 / (p.b ^ 2 + eqG p ^ 2)) ≤
        Real.log ((p.b ^ 2 + G ^ 2) / (p.b ^ 2 + eqG p ^ 2)) := by
      apply Real.log_le_log (div_pos (sq_pos_of_pos hG) (denom_hill_pos p (eqG p)))
      exact div_le_div_of_nonneg_right (by linarith [sq_nonneg p.b]) (denom_hill_pos p (eqG p)).le
    have hsplit : Real.log (G ^ 2 / (p.b ^ 2 + eqG p ^ 2)) =
        2 * Real.log (G / eqG p) + Real.log (eqG p ^ 2 / (p.b ^ 2 + eqG p ^ 2)) := by
      have hmul : G ^ 2 / (p.b ^ 2 + eqG p ^ 2) =
          (G / eqG p) ^ 2 * (eqG p ^ 2 / (p.b ^ 2 + eqG p ^ 2)) := by
        field_simp [(eqG_pos p).ne', (denom_hill_pos p (eqG p)).ne']
      rw [hmul, Real.log_mul (pow_ne_zero 2 (div_pos hG (eqG_pos p)).ne')
        (div_pos (sq_pos_of_pos (eqG_pos p)) (denom_hill_pos p (eqG p))).ne', Real.log_pow]
      push_cast; ring
    have hlin : ((p.σ - gStar) / p.a) * Real.log (G / eqG p) + K₁ ≤ max C 0 := by
      have hstep : (p.σ / (2 * p.a)) * (2 * Real.log (G / eqG p) +
          Real.log (eqG p ^ 2 / (p.b ^ 2 + eqG p ^ 2))) ≤
          (p.σ / (2 * p.a)) * Real.log ((p.b ^ 2 + G ^ 2) / (p.b ^ 2 + eqG p ^ 2)) := by
        rw [← hsplit]
        exact mul_le_mul_of_nonneg_left hlog_ge2 hσ2a_nn
      have halg : (p.σ / (2 * p.a)) * (2 * Real.log (G / eqG p) +
          Real.log (eqG p ^ 2 / (p.b ^ 2 + eqG p ^ 2))) - (gStar / p.a) * Real.log (G / eqG p) =
          ((p.σ - gStar) / p.a) * Real.log (G / eqG p) + K₁ := by
        dsimp only [K₁]; field_simp [p.ha.ne']; ring
      linarith
    have hlogG_le : Real.log (G / eqG p) ≤ (max C 0 - K₁) / ((p.σ - gStar) / p.a) := by
      rw [le_div_iff₀ hgap]; linarith
    have hexp := Real.exp_le_exp.mpr (show Real.log (G / eqG p) ≤
        (max C 0 - K₁) / ((p.σ - gStar) / p.a) + 1 by linarith)
    rw [Real.exp_log (div_pos hG (eqG_pos p))] at hexp
    have hle1 : G ≤ eqG p * Real.exp ((max C 0 - K₁) / ((p.σ - gStar) / p.a) + 1) := by
      have := (div_le_iff₀ (eqG_pos p)).mp hexp
      linarith
    exact hle1.trans (le_max_right _ _)
  have hI_le : |I - eqI p| ≤ Imax := by
    have hφ_nn : 0 ≤ lyapunovG p G := lyapunovG_nonneg p hG
    have hsq : (I - eqI p) ^ 2 ≤ 2 * max C 0 := by
      rw [lyapunovV_eq_lyapunovG] at hV'
      linarith
    have habs : |I - eqI p| ≤ Real.sqrt (2 * max C 0) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hsq
    dsimp only [Imax]; linarith
  exact ⟨hG_ge, hG_le, hI_le⟩

private lemma hillSecretion_sub_eqG_mul_nonneg (p : Params) {x : ℝ} (hx : 0 < x) :
    0 ≤ (hillSecretion p x - hillSecretion p (eqG p)) * (x - eqG p) := by
  rcases lt_trichotomy x (eqG p) with hlt | heq | hgt
  · have hh := hillSecretion_strictMonoOn_Ioi p hx (eqG_pos p) hlt
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  · rw [heq, sub_self, zero_mul]
  · have hh := hillSecretion_strictMonoOn_Ioi p (eqG_pos p) hx hgt
    exact mul_nonneg (by linarith) (by linarith)

private lemma hillSecretion_sub_eqG_lower_bound (p : Params) {Gmin Gmax x : ℝ}
    (hGmin_pos : 0 < Gmin) (hstar_ge : Gmin ≤ eqG p) (hstar_le : eqG p ≤ Gmax)
    (hx_ge : Gmin ≤ x) (hx_le : x ≤ Gmax) :
    (2 * p.σ * p.b ^ 2 * Gmin / (p.b ^ 2 + Gmax ^ 2) ^ 2) * |x - eqG p| ≤
      |hillSecretion p x - hillSecretion p (eqG p)| := by
  set ch : ℝ := 2 * p.σ * p.b ^ 2 * Gmin / (p.b ^ 2 + Gmax ^ 2) ^ 2
  rcases eq_or_ne x (eqG p) with rfl | hne
  · simp
  · have hxpos : 0 < x := lt_of_lt_of_le hGmin_pos hx_ge
    have hlt : min x (eqG p) < max x (eqG p) := min_lt_max.mpr hne
    obtain ⟨ξ, hξ, hEq⟩ := exists_hasDerivAt_eq_slope (hillSecretion p)
      (fun y ↦ 2 * p.σ * p.b ^ 2 * y / (p.b ^ 2 + y ^ 2) ^ 2) hlt
      (fun y _ ↦ (hasDerivAt_hillSecretion p y).continuousAt.continuousWithinAt)
      (fun y _ ↦ hasDerivAt_hillSecretion p y)
    have hξ_ge : Gmin ≤ ξ := (le_min hx_ge hstar_ge).trans hξ.1.le
    have hξ_le : ξ ≤ Gmax := hξ.2.le.trans (max_le hx_le hstar_le)
    have hξ_pos : 0 < ξ := lt_of_lt_of_le hGmin_pos hξ_ge
    have hslope_ge : ch ≤ 2 * p.σ * p.b ^ 2 * ξ / (p.b ^ 2 + ξ ^ 2) ^ 2 := by
      dsimp only [ch]
      have hnum_nn : 0 ≤ 2 * p.σ * p.b ^ 2 :=
        mul_nonneg (mul_nonneg (by norm_num) p.hσ.le) (sq_nonneg p.b)
      have hnum_le : 2 * p.σ * p.b ^ 2 * Gmin ≤ 2 * p.σ * p.b ^ 2 * ξ :=
        mul_le_mul_of_nonneg_left hξ_ge hnum_nn
      have hξ_sq_nn : 0 ≤ ξ := hξ_pos.le
      have hsq : ξ ^ 2 ≤ Gmax ^ 2 := sq_le_sq' (by linarith) hξ_le
      have hden_le : (p.b ^ 2 + ξ ^ 2) ^ 2 ≤ (p.b ^ 2 + Gmax ^ 2) ^ 2 :=
        sq_le_sq' (by linarith [denom_hill_pos p ξ, denom_hill_pos p Gmax]) (by linarith)
      exact div_le_div₀ (mul_nonneg hnum_nn hξ_pos.le) hnum_le
        (sq_pos_of_pos (denom_hill_pos p ξ)) hden_le
    have h1 : hillSecretion p (max x (eqG p)) - hillSecretion p (min x (eqG p)) =
        (2 * p.σ * p.b ^ 2 * ξ / (p.b ^ 2 + ξ ^ 2) ^ 2) * (max x (eqG p) - min x (eqG p)) := by
      rw [eq_div_iff (sub_pos.mpr hlt).ne'] at hEq
      linarith
    rcases lt_or_gt_of_ne hne with h | h
    · rw [min_eq_left h.le, max_eq_right h.le] at h1
      rw [abs_of_neg (sub_neg.mpr h),
        abs_of_neg (sub_neg.mpr (hillSecretion_strictMonoOn_Ioi p hxpos (eqG_pos p) h))]
      have hmul := mul_le_mul_of_nonneg_right hslope_ge (sub_nonneg.mpr h.le)
      linarith
    · rw [min_eq_right h.le, max_eq_left h.le] at h1
      rw [abs_of_pos (sub_pos.mpr h),
        abs_of_pos (sub_pos.mpr (hillSecretion_strictMonoOn_Ioi p (eqG_pos p) hxpos h))]
      have hmul := mul_le_mul_of_nonneg_right hslope_ge (sub_nonneg.mpr h.le)
      linarith

private lemma lyapunovG_le_sq (p : Params) {Gmin x : ℝ}
    (hGmin_pos : 0 < Gmin) (hstar_ge : Gmin ≤ eqG p) (hx_ge : Gmin ≤ x) :
    lyapunovG p x ≤ (p.σ / (p.a * p.b * Gmin)) * (x - eqG p) ^ 2 := by
  set CG : ℝ := p.σ / (p.a * p.b * Gmin)
  have hCG_pos : 0 < CG := div_pos p.hσ (mul_pos (mul_pos p.ha p.hb) hGmin_pos)
  rcases eq_or_ne x (eqG p) with rfl | hne
  · rw [lyapunovG_eqG, sub_self, sq, mul_zero, mul_zero]
  · have hlt : min x (eqG p) < max x (eqG p) := min_lt_max.mpr hne
    obtain ⟨ξ, hξ, hEq⟩ := exists_hasDerivAt_eq_slope (lyapunovG p)
      (fun y ↦ (hillSecretion p y - hillSecretion p (eqG p)) / (p.a * y)) hlt
      (fun y hy ↦ (hasDerivAt_lyapunovG p
        (lt_of_lt_of_le hGmin_pos ((le_min hx_ge hstar_ge).trans hy.1))).continuousAt
        |>.continuousWithinAt)
      (fun y hy ↦ hasDerivAt_lyapunovG p
        (lt_of_lt_of_le hGmin_pos ((le_min hx_ge hstar_ge).trans hy.1.le)))
    have hξ_ge : Gmin ≤ ξ := (le_min hx_ge hstar_ge).trans hξ.1.le
    have hξ_pos : 0 < ξ := lt_of_lt_of_le hGmin_pos hξ_ge
    have hξ_dist : |ξ - eqG p| ≤ |x - eqG p| := by
      rw [abs_le]
      rcases lt_or_gt_of_ne hne with h | h
      · rw [min_eq_left h.le, max_eq_right h.le] at hξ
        rw [abs_of_neg (sub_neg.mpr h)]
        constructor <;> linarith [hξ.1, hξ.2]
      · rw [min_eq_right h.le, max_eq_left h.le] at hξ
        rw [abs_of_pos (sub_pos.mpr h)]
        constructor <;> linarith [hξ.1, hξ.2]
    have hslope_bound : |(hillSecretion p ξ - hillSecretion p (eqG p)) / (p.a * ξ)| ≤
        CG * |x - eqG p| := by
      rw [abs_div, abs_of_pos (mul_pos p.ha hξ_pos)]
      calc |hillSecretion p ξ - hillSecretion p (eqG p)| / (p.a * ξ)
          ≤ ((p.σ / p.b) * |ξ - eqG p|) / (p.a * Gmin) := by
            apply div_le_div₀ (mul_nonneg (div_nonneg p.hσ.le p.hb.le) (abs_nonneg _))
              (abs_hillSecretion_sub_le p ξ (eqG p))
              (mul_pos p.ha hGmin_pos)
              (mul_le_mul_of_nonneg_left hξ_ge p.ha.le)
        _ = CG * |ξ - eqG p| := by dsimp only [CG]; field_simp [p.ha.ne', p.hb.ne', hGmin_pos.ne']
        _ ≤ CG * |x - eqG p| := mul_le_mul_of_nonneg_left hξ_dist hCG_pos.le
    have hdiff_eq : |lyapunovG p x| =
        |(hillSecretion p ξ - hillSecretion p (eqG p)) / (p.a * ξ)| * |x - eqG p| := by
      have h1 : lyapunovG p (max x (eqG p)) - lyapunovG p (min x (eqG p)) =
          ((hillSecretion p ξ - hillSecretion p (eqG p)) / (p.a * ξ)) *
            (max x (eqG p) - min x (eqG p)) := by
        rw [eq_div_iff (sub_pos.mpr hlt).ne'] at hEq; linarith
      have h2 : |lyapunovG p x| = |lyapunovG p (max x (eqG p)) - lyapunovG p (min x (eqG p))| := by
        rcases lt_or_gt_of_ne hne with h | h
        · rw [min_eq_left h.le, max_eq_right h.le, lyapunovG_eqG, zero_sub, abs_neg]
        · rw [min_eq_right h.le, max_eq_left h.le, lyapunovG_eqG, sub_zero]
      have h3 : |max x (eqG p) - min x (eqG p)| = |x - eqG p| := by
        rcases lt_or_gt_of_ne hne with h | h
        · rw [min_eq_left h.le, max_eq_right h.le, abs_sub_comm]
        · rw [min_eq_right h.le, max_eq_left h.le]
      rw [h2, h1, abs_mul, h3]
    calc lyapunovG p x ≤ |lyapunovG p x| := le_abs_self _
      _ = |(hillSecretion p ξ - hillSecretion p (eqG p)) / (p.a * ξ)| * |x - eqG p| := hdiff_eq
      _ ≤ (CG * |x - eqG p|) * |x - eqG p| :=
          mul_le_mul_of_nonneg_right hslope_bound (abs_nonneg _)
      _ = CG * (x - eqG p) ^ 2 := by rw [mul_assoc, ← sq, sq_abs]

private lemma sq_le_lyapunovG (p : Params) {Gmin Gmax x : ℝ}
    (hGmin_pos : 0 < Gmin) (hstar_ge : Gmin ≤ eqG p) (hstar_le : eqG p ≤ Gmax)
    (hx_ge : Gmin ≤ x) (hx_le : x ≤ Gmax) :
    ((2 * p.σ * p.b ^ 2 * Gmin / (p.b ^ 2 + Gmax ^ 2) ^ 2) / (2 * p.a * Gmax)) *
        (x - eqG p) ^ 2 ≤ lyapunovG p x := by
  set ch : ℝ := 2 * p.σ * p.b ^ 2 * Gmin / (p.b ^ 2 + Gmax ^ 2) ^ 2
  set c₂ : ℝ := ch / (2 * p.a * Gmax)
  have hGmax_pos : 0 < Gmax := lt_of_lt_of_le hGmin_pos (hstar_ge.trans hstar_le)
  have hch_pos : 0 < ch :=
    div_pos (mul_pos (mul_pos (mul_pos (by norm_num) p.hσ) (sq_pos_of_pos p.hb)) hGmin_pos)
      (sq_pos_of_pos (add_pos_of_pos_of_nonneg (sq_pos_of_pos p.hb) (sq_nonneg Gmax)))
  let ψ : ℝ → ℝ := fun y ↦ lyapunovG p y - c₂ * (y - eqG p) ^ 2
  have hψStar : ψ (eqG p) = 0 := by
    dsimp only [ψ]
    rw [lyapunovG_eqG, sub_self]
    ring
  have hψ_deriv : ∀ y : ℝ, 0 < y → HasDerivAt ψ
      ((hillSecretion p y - hillSecretion p (eqG p)) / (p.a * y) - 2 * c₂ * (y - eqG p)) y := by
    intro y hy
    have h1 := hasDerivAt_lyapunovG p hy
    have h2 : HasDerivAt (fun r : ℝ ↦ c₂ * (r - eqG p) ^ 2) (2 * c₂ * (y - eqG p)) y := by
      have hd := (((hasDerivAt_id y).sub_const (eqG p)).pow 2).const_mul c₂
      refine hd.congr_deriv ?_
      simp only [id_eq, Nat.add_one_sub_one, pow_one, mul_one]
      ring
    exact h1.sub h2
  have hxpos : 0 < x := lt_of_lt_of_le hGmin_pos hx_ge
  have hψ_nn : 0 ≤ ψ x := by
    rcases lt_trichotomy x (eqG p) with hlt | heq | hgt
    · have hanti : AntitoneOn ψ (Icc x (eqG p)) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc x (eqG p)) ?_ ?_ ?_
        · exact fun y hy ↦
            (hψ_deriv y (lt_of_lt_of_le hxpos hy.1)).continuousAt.continuousWithinAt
        · exact fun y hy ↦
            (hψ_deriv y (lt_of_lt_of_le hxpos
              (interior_subset hy).1)).differentiableAt.differentiableWithinAt
        · intro y hy
          have hyIcc := interior_subset hy
          have hyge : Gmin ≤ y := hx_ge.trans hyIcc.1
          have hyle : y ≤ Gmax := hyIcc.2.trans hstar_le
          have hypos : 0 < y := lt_of_lt_of_le hGmin_pos hyge
          have hylt : y < eqG p := by rw [interior_Icc] at hy; exact hy.2
          rw [(hψ_deriv y hypos).deriv]
          have hlb := hillSecretion_sub_eqG_lower_bound p hGmin_pos hstar_ge hstar_le hyge hyle
          rw [abs_of_neg (sub_neg.mpr hylt),
            abs_of_neg (sub_neg.mpr (hillSecretion_strictMonoOn_Ioi p hypos (eqG_pos p) hylt))]
            at hlb
          have hdiv : 2 * c₂ * (eqG p - y) ≤
              (hillSecretion p (eqG p) - hillSecretion p y) / (p.a * y) := by
            rw [le_div_iff₀ (mul_pos p.ha hypos)]
            have h2c : 2 * c₂ * (p.a * y) ≤ ch := by
              dsimp only [c₂]
              have : 2 * (ch / (2 * p.a * Gmax)) * (p.a * y) = ch * (y / Gmax) := by
                field_simp [p.ha.ne', hGmax_pos.ne']
              rw [this]
              have : y / Gmax ≤ 1 := (div_le_one hGmax_pos).mpr hyle
              nlinarith [hch_pos]
            nlinarith [sub_pos.mpr hylt]
          have hneg_eq : (hillSecretion p y - hillSecretion p (eqG p)) / (p.a * y) =
              -((hillSecretion p (eqG p) - hillSecretion p y) / (p.a * y)) := by ring
          linarith
      rw [← hψStar]
      exact hanti (left_mem_Icc.mpr hlt.le) (right_mem_Icc.mpr hlt.le) hlt.le
    · rw [heq, hψStar]
    · have hmono : MonotoneOn ψ (Icc (eqG p) x) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc (eqG p) x) ?_ ?_ ?_
        · exact fun y hy ↦
            (hψ_deriv y (lt_of_lt_of_le (eqG_pos p) hy.1)).continuousAt.continuousWithinAt
        · exact fun y hy ↦
            (hψ_deriv y (lt_of_lt_of_le (eqG_pos p)
              (interior_subset hy).1)).differentiableAt.differentiableWithinAt
        · intro y hy
          have hyIcc := interior_subset hy
          have hyge : Gmin ≤ y := hstar_ge.trans hyIcc.1
          have hyle : y ≤ Gmax := hyIcc.2.trans hx_le
          have hypos : 0 < y := lt_of_lt_of_le hGmin_pos hyge
          have hygt : eqG p < y := by rw [interior_Icc] at hy; exact hy.1
          rw [(hψ_deriv y hypos).deriv]
          have hlb := hillSecretion_sub_eqG_lower_bound p hGmin_pos hstar_ge hstar_le hyge hyle
          rw [abs_of_pos (sub_pos.mpr hygt),
            abs_of_pos (sub_pos.mpr (hillSecretion_strictMonoOn_Ioi p (eqG_pos p) hypos hygt))]
            at hlb
          have hdiv : 2 * c₂ * (y - eqG p) ≤
              (hillSecretion p y - hillSecretion p (eqG p)) / (p.a * y) := by
            rw [le_div_iff₀ (mul_pos p.ha hypos)]
            have h2c : 2 * c₂ * (p.a * y) ≤ ch := by
              dsimp only [c₂]
              have : 2 * (ch / (2 * p.a * Gmax)) * (p.a * y) = ch * (y / Gmax) := by
                field_simp [p.ha.ne', hGmax_pos.ne']
              rw [this]
              have : y / Gmax ≤ 1 := (div_le_one hGmax_pos).mpr hyle
              nlinarith [hch_pos]
            nlinarith [sub_pos.mpr hygt]
          linarith
      rw [← hψStar]
      exact hmono (left_mem_Icc.mpr hgt.le) (right_mem_Icc.mpr hgt.le) hgt.le
  dsimp only [ψ] at hψ_nn
  linarith

/-- **Global asymptotic stability of `u⋆` in the positive quadrant `(0, ∞)²`**: every positive
solution `(G(t), I(t))` of the spatially homogeneous ODE system converges to the unique
equilibrium `(G⋆, I⋆)` as `t → +∞`. -/
theorem homogeneousODE_global_stability (p : Params) {G I : ℝ → ℝ}
    (hsol : IsHomogeneousODESol p G I) (hG0 : 0 < G 0) (hI0 : 0 < I 0) :
    Tendsto G atTop (𝓝 (eqG p)) ∧ Tendsto I atTop (𝓝 (eqI p)) := by
  have hpos := homogeneousODE_pos_invariant p hsol hG0 hI0
  let V : ℝ → ℝ := fun t ↦ lyapunovV p (G t) (I t)
  let D : ℝ → ℝ := fun t ↦
    p.dI * (I t - eqI p) ^ 2 +
      (eqI p / G t) * (hillSecretion p (G t) - hillSecretion p (eqG p)) * (G t - eqG p)
  have hD_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ D t := by
    intro t ht
    have hGt : 0 < G t := (hpos t ht).1
    have hprod_nn := hillSecretion_sub_eqG_mul_nonneg p hGt
    dsimp only [D]
    have h1 : 0 ≤ p.dI * (I t - eqI p) ^ 2 := mul_nonneg p.hdI.le (sq_nonneg _)
    have h2 : 0 ≤ (eqI p / G t) *
        ((hillSecretion p (G t) - hillSecretion p (eqG p)) * (G t - eqG p)) :=
      mul_nonneg (div_nonneg (eqI_pos p).le hGt.le) hprod_nn
    linarith
  have hV_deriv : ∀ t : ℝ, 0 ≤ t → HasDerivAt V (-D t) t :=
    fun t ht ↦ hasDerivAt_lyapunovV_along_sol p hsol ht (hpos t ht).1
  have hV_anti : AntitoneOn V (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) ?_ ?_ ?_
    · exact fun t ht ↦ (hV_deriv t ht).continuousAt.continuousWithinAt
    · exact fun t ht ↦ (hV_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hV_deriv t (interior_subset ht)).deriv]
      linarith [hD_nn t (interior_subset ht)]
  obtain ⟨Gmin, Gmax, _, hGmin_pos, _, _, hbox⟩ :=
    lyapunovV_sublevel_compact_bounds p (V 0)
  have hbounds : ∀ t : ℝ, 0 ≤ t → Gmin ≤ G t ∧ G t ≤ Gmax := by
    intro t ht
    have hmem := hbox (G t) (I t) (hpos t ht).1 (hV_anti self_mem_Ici ht ht)
    exact ⟨hmem.1, hmem.2.1⟩
  have hGstar_in : Gmin ≤ eqG p ∧ eqG p ≤ Gmax := by
    have hmem := hbox (eqG p) (eqI p) (eqG_pos p) (by
      rw [lyapunovV_eqState]; exact lyapunovV_nonneg p hG0)
    exact ⟨hmem.1, hmem.2.1⟩
  set ch : ℝ := 2 * p.σ * p.b ^ 2 * Gmin / (p.b ^ 2 + Gmax ^ 2) ^ 2
  have hGmax_pos : 0 < Gmax := lt_of_lt_of_le hGmin_pos (hGstar_in.1.trans hGstar_in.2)
  have hch_pos : 0 < ch :=
    div_pos (mul_pos (mul_pos (mul_pos (by norm_num) p.hσ) (sq_pos_of_pos p.hb)) hGmin_pos)
      (sq_pos_of_pos (add_pos_of_pos_of_nonneg (sq_pos_of_pos p.hb) (sq_nonneg Gmax)))
  have hD_quad : ∀ t : ℝ, 0 ≤ t →
      p.dI * (I t - eqI p) ^ 2 + (eqI p / Gmax) * ch * (G t - eqG p) ^ 2 ≤ D t := by
    intro t ht
    obtain ⟨hGge, hGle⟩ := hbounds t ht
    have hGt : 0 < G t := (hpos t ht).1
    have hmean : ch * |G t - eqG p| ≤ |hillSecretion p (G t) - hillSecretion p (eqG p)| :=
      hillSecretion_sub_eqG_lower_bound p hGmin_pos hGstar_in.1 hGstar_in.2 hGge hGle
    have hprod_ge : ch * (G t - eqG p) ^ 2 ≤
        (hillSecretion p (G t) - hillSecretion p (eqG p)) * (G t - eqG p) := by
      have hsign : (hillSecretion p (G t) - hillSecretion p (eqG p)) * (G t - eqG p) =
          |hillSecretion p (G t) - hillSecretion p (eqG p)| * |G t - eqG p| := by
        rw [← abs_mul, abs_of_nonneg (hillSecretion_sub_eqG_mul_nonneg p hGt)]
      rw [hsign]
      calc ch * (G t - eqG p) ^ 2
          = ch * |G t - eqG p| * |G t - eqG p| := by rw [← sq_abs (G t - eqG p)]; ring
        _ ≤ |hillSecretion p (G t) - hillSecretion p (eqG p)| * |G t - eqG p| :=
            mul_le_mul_of_nonneg_right hmean (abs_nonneg _)
    have hratio : eqI p / Gmax ≤ eqI p / G t :=
      div_le_div_of_nonneg_left (eqI_pos p).le hGt hGle
    dsimp only [D]
    have hterm : (eqI p / Gmax) * ch * (G t - eqG p) ^ 2 ≤
        (eqI p / G t) * (hillSecretion p (G t) - hillSecretion p (eqG p)) * (G t - eqG p) := by
      calc (eqI p / Gmax) * ch * (G t - eqG p) ^ 2
          = (eqI p / Gmax) * (ch * (G t - eqG p) ^ 2) := by ring
        _ ≤ (eqI p / G t) * ((hillSecretion p (G t) - hillSecretion p (eqG p)) * (G t - eqG p)) :=
            mul_le_mul hratio hprod_ge (mul_nonneg hch_pos.le (sq_nonneg _))
              (div_nonneg (eqI_pos p).le hGt.le)
        _ = (eqI p / G t) * (hillSecretion p (G t) - hillSecretion p (eqG p)) * (G t - eqG p) := by
            ring
    linarith
  set CG : ℝ := p.σ / (p.a * p.b * Gmin)
  have hCG_pos : 0 < CG := div_pos p.hσ (mul_pos (mul_pos p.ha p.hb) hGmin_pos)
  have hV_upper : ∀ t : ℝ, 0 ≤ t →
      V t ≤ CG * (G t - eqG p) ^ 2 + (1 / 2) * (I t - eqI p) ^ 2 := by
    intro t ht
    obtain ⟨hGge, _⟩ := hbounds t ht
    have hφ_le : lyapunovG p (G t) ≤ CG * (G t - eqG p) ^ 2 :=
      lyapunovG_le_sq p hGmin_pos hGstar_in.1 hGge
    dsimp only [V]
    rw [lyapunovV_eq_lyapunovG]
    linarith
  set c₁ : ℝ := (eqI p / Gmax) * ch
  have hc₁_pos : 0 < c₁ := mul_pos (div_pos (eqI_pos p) hGmax_pos) hch_pos
  set κ : ℝ := min (c₁ / CG) (2 * p.dI)
  have hκ_pos : 0 < κ := lt_min (div_pos hc₁_pos hCG_pos) (mul_pos (by norm_num) p.hdI)
  have hκV_le_D : ∀ t : ℝ, 0 ≤ t → κ * V t ≤ D t := by
    intro t ht
    have h1 : κ * CG ≤ c₁ := (le_div_iff₀ hCG_pos).mp (min_le_left _ _)
    have h2 : κ * (1 / 2) ≤ p.dI := by
      have : κ ≤ 2 * p.dI := min_le_right _ _
      linarith
    calc κ * V t
        ≤ κ * (CG * (G t - eqG p) ^ 2 + (1 / 2) * (I t - eqI p) ^ 2) :=
          mul_le_mul_of_nonneg_left (hV_upper t ht) hκ_pos.le
      _ = (κ * CG) * (G t - eqG p) ^ 2 + (κ * (1 / 2)) * (I t - eqI p) ^ 2 := by ring
      _ ≤ c₁ * (G t - eqG p) ^ 2 + p.dI * (I t - eqI p) ^ 2 := by
          nlinarith [sq_nonneg (G t - eqG p), sq_nonneg (I t - eqI p)]
      _ ≤ D t := by linarith [hD_quad t ht]
  have hV_decay : ∀ t : ℝ, 0 ≤ t → V t ≤ V 0 * Real.exp (-κ * t) := by
    intro t ht
    let W : ℝ → ℝ := fun s ↦ Real.exp (κ * s) * V s
    have hW_deriv : ∀ s : ℝ, 0 ≤ s → HasDerivAt W (Real.exp (κ * s) * (κ * V s - D s)) s := by
      intro s hs
      have h1 : HasDerivAt (fun r ↦ Real.exp (κ * r)) (Real.exp (κ * s) * κ) s := by
        simpa [mul_comm] using ((hasDerivAt_id s).const_mul κ).exp
      have hprod := h1.mul (hV_deriv s hs)
      convert hprod using 1
      ring
    have hW_anti : AntitoneOn W (Icc 0 t) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t) ?_ ?_ ?_
      · exact fun s hs ↦ (hW_deriv s hs.1).continuousAt.continuousWithinAt
      · exact fun s hs ↦ (hW_deriv s (interior_subset hs).1).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [(hW_deriv s (interior_subset hs).1).deriv]
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _)
          (by linarith [hκV_le_D s (interior_subset hs).1])
    have hle : W t ≤ W 0 := hW_anti (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
    dsimp only [W] at hle
    rw [mul_zero, Real.exp_zero, one_mul] at hle
    have := mul_le_mul_of_nonneg_left hle (Real.exp_nonneg (-κ * t))
    have hcancel : Real.exp (-κ * t) * (Real.exp (κ * t) * V t) = V t := by
      rw [← mul_assoc, ← Real.exp_add]
      have : -κ * t + κ * t = 0 := by ring
      rw [this, Real.exp_zero, one_mul]
    linarith
  have hV_tendsto : Tendsto V atTop (𝓝 0) := by
    have hV_nn : ∀ᶠ t in atTop, 0 ≤ V t := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact lyapunovV_nonneg p (hpos t ht).1
    have hV_le : ∀ᶠ t in atTop, V t ≤ V 0 * Real.exp (-κ * t) := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact hV_decay t ht
    have harg : Tendsto (fun t : ℝ ↦ -κ * t) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hκ_pos)
    have hlim : Tendsto (fun t : ℝ ↦ V 0 * Real.exp (-κ * t)) atTop (𝓝 0) := by
      simpa [mul_zero] using (Real.tendsto_exp_atBot.comp harg).const_mul (V 0)
    exact squeeze_zero' hV_nn hV_le hlim
  have hI_tendsto : Tendsto I atTop (𝓝 (eqI p)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨T, hT⟩ := (Metric.tendsto_atTop.mp hV_tendsto) (ε ^ 2 / 2) (by positivity)
    refine ⟨max T 0, fun t ht ↦ ?_⟩
    have ht0 : 0 ≤ t := (le_max_right T 0).trans ht
    have htT : T ≤ t := (le_max_left T 0).trans ht
    have hVt_lt : V t < ε ^ 2 / 2 := by
      have h1 := hT t htT
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (lyapunovV_nonneg p (hpos t ht0).1)] at h1
      exact h1
    have hφ_nn : 0 ≤ lyapunovG p (G t) := lyapunovG_nonneg p (hpos t ht0).1
    have hsq : (I t - eqI p) ^ 2 < ε ^ 2 := by
      have hVeq : V t = lyapunovG p (G t) + (1 / 2) * (I t - eqI p) ^ 2 :=
        lyapunovV_eq_lyapunovG p (G t) (I t)
      linarith
    rw [Real.dist_eq]
    nlinarith [sq_abs (I t - eqI p), abs_nonneg (I t - eqI p)]
  have hG_tendsto : Tendsto G atTop (𝓝 (eqG p)) := by
    set c₂ : ℝ := ch / (2 * p.a * Gmax)
    have hc₂_pos : 0 < c₂ := div_pos hch_pos (mul_pos (mul_pos (by norm_num) p.ha) hGmax_pos)
    have hφ_lower : ∀ t : ℝ, 0 ≤ t → c₂ * (G t - eqG p) ^ 2 ≤ V t := by
      intro t ht
      obtain ⟨hGge, hGle⟩ := hbounds t ht
      have hlb := sq_le_lyapunovG p hGmin_pos hGstar_in.1 hGstar_in.2 hGge hGle
      dsimp only [V]
      rw [lyapunovV_eq_lyapunovG]
      have hInn : 0 ≤ (1 / 2 : ℝ) * (I t - eqI p) ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
      exact (hlb.trans (le_add_of_nonneg_right hInn))
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨T, hT⟩ := (Metric.tendsto_atTop.mp hV_tendsto) (c₂ * ε ^ 2)
      (mul_pos hc₂_pos (sq_pos_of_pos hε))
    refine ⟨max T 0, fun t ht ↦ ?_⟩
    have ht0 : 0 ≤ t := (le_max_right T 0).trans ht
    have htT : T ≤ t := (le_max_left T 0).trans ht
    have hVt_lt : V t < c₂ * ε ^ 2 := by
      have h1 := hT t htT
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (lyapunovV_nonneg p (hpos t ht0).1)] at h1
      exact h1
    have hsq : (G t - eqG p) ^ 2 < ε ^ 2 := by
      have hlb := hφ_lower t ht0
      nlinarith
    rw [Real.dist_eq]
    nlinarith [sq_abs (G t - eqG p), abs_nonneg (G t - eqG p)]
  exact ⟨hG_tendsto, hI_tendsto⟩

end Papers.arxiv_2406_00458
