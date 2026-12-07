module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier López-Pedrares, Marcos
   Suárez-Vázquez, Juan Pérez-Mercader, Alberto P. Muñuzuri, "Minimum nonlinearity for
   pattern-forming Turing instability in a mathematical autocatalytic model", arXiv:2412.13783
   (v2), https://arxiv.org/abs/2412.13783. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_13783.Defs
public import Papers.arxiv_2412_13783.SubcubicImpossibility

/-!
# Cubic and Higher Nonlinearity Threshold for Turing Instability

Formalization of Section 3.3 ("Case $u v^\beta$ ($\beta \geq 2$)") and the sharp threshold
conclusion (Abstract and Section 4, `sec:conclusions`) of
*Minimum nonlinearity for pattern-forming Turing instability in a mathematical autocatalytic
model* (`arXiv:2412.13783v2`), proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2412.13783».autocatalyticJacobian_one_zero_of_two_le`,
  `turingCond1_betaGeTwo_trivial`, `turingCond2_betaGeTwo_trivial`,
  `dispersionDetFull_betaGeTwo_trivial`, `not_hasTuringInstability_betaGeTwo_trivial`:
  for every $\beta \ge 2$, the trivial steady state $(u_0, v_0) = (1, 0)$ satisfies Conditions 1
  and 2 (`tr(A) < 0` and `det(A) > 0` for $F, k > 0$) while its dispersion determinant
  $\Delta(m^2) = (F + m^2 D_u)(F + k + m^2 D_v)$ remains positive for all $m \in \mathbb{R}$,
  ruling out Turing instability at $(1, 0)$.
- `Papers.«arxiv-2412.13783».nontrivial_steady_state_iff`,
  `autocatalyticJacobian_of_nontrivial`, `nontrivial_turingCond1_iff`,
  `nontrivial_turingCond2_iff`, `nontrivial_turingCond3_iff`: exact characterization of nontrivial
  steady states $(u_0, v_0)$ with $v_0 \neq 0$, the reduced Jacobian entries in terms of
  $X = \lambda v_0^\beta$, and algebraic criteria for Turing Conditions 1–3.
- `Papers.«arxiv-2412.13783».exists_turingInstability_of_two_le_beta`: constructive proof that for
  every integer exponent $\beta \ge 2$, there exist positive parameters $(\lambda, F, k, D_u, D_v)$
  and a positive homogeneous steady state $(u_0, v_0)$ exhibiting Turing diffusion-driven
  instability (`HasTuringInstability` and `TauCeti.PDE.IsTuringUnstable`).
- `Papers.«arxiv-2412.13783».minimum_nonlinearity_threshold_iff`: sharp threshold theorem proving
  that an integer exponent $\beta \in \mathbb{N}$ admits positive parameters
  $(\lambda, F, k, D_u, D_v)$ and a nonnegative homogeneous steady state $(u_0, v_0)$ exhibiting
  Turing instability if and only if $\beta \ge 2$ (total reaction nonlinearity degree
  $1 + \beta \ge 3$).

## Source correspondence

- `main.tex:420-445` (eq. `(12)`, label `jaco`): Jacobian matrix at the trivial steady state
  $(u_0, v_0) = (1, 0)$ for $\beta \ge 2$ and verification that Conditions 1 and 2 hold while
  Condition 3 fails for all wavenumbers $m$.
- `main.tex:447-462` (`CompleteSims`): nontrivial steady states for $\beta \ge 2$ and existence of
  Turing-unstable parameter regimes across all higher-order nonlinearities $\beta \ge 2$.
- `main.tex:58`, `main.tex:528-534` (`sec:conclusions`): sharp minimum nonlinearity threshold
  $\beta \ge 2$ (cubic total reaction order).
-/

open scoped Matrix

namespace Papers.arxiv_2412_13783

@[expose] public section

/-! ### 1. Trivial Steady State `(u₀, v₀) = (1, 0)` for `β ≥ 2` -/

/-- For every exponent `β ≥ 2`, the autocatalytic Jacobian at the trivial steady state
`(u₀, v₀) = (1, 0)` simplifies to `diag(-F, -(F + k))`. -/
theorem autocatalyticJacobian_one_zero_of_two_le (lam F k : ℝ) {β : ℕ} (hβ : 2 ≤ β) :
    autocatalyticJacobian lam F k β 1 0 = jacobianMatrix2 (-F) 0 0 (-(F + k)) := by
  have hβ0 : β ≠ 0 := by omega
  have hβ1 : β - 1 ≠ 0 := by omega
  simp [autocatalyticJacobian_def, zero_pow hβ0, zero_pow hβ1]

/-- Trace of the autocatalytic Jacobian at `(1, 0)` for `β ≥ 2`. -/
theorem trace_autocatalyticJacobian_one_zero_of_two_le (lam F k : ℝ) {β : ℕ} (hβ : 2 ≤ β) :
    (autocatalyticJacobian lam F k β 1 0).trace = -F - (F + k) := by
  rw [autocatalyticJacobian_one_zero_of_two_le lam F k hβ, trace_jacobianMatrix2]
  ring

/-- Determinant of the autocatalytic Jacobian at `(1, 0)` for `β ≥ 2`. -/
theorem det_autocatalyticJacobian_one_zero_of_two_le (lam F k : ℝ) {β : ℕ} (hβ : 2 ≤ β) :
    (autocatalyticJacobian lam F k β 1 0).det = F * (F + k) := by
  rw [autocatalyticJacobian_one_zero_of_two_le lam F k hβ, det_jacobianMatrix2]
  ring

/-- Turing Condition 1 holds at `(1, 0)` whenever `0 < F`, `0 < k`, and `2 ≤ β`. -/
theorem turingCond1_betaGeTwo_trivial (lam : ℝ) {F k : ℝ} (hF : 0 < F) (hk : 0 < k)
    {β : ℕ} (hβ : 2 ≤ β) :
    turingCond1 (autocatalyticJacobian lam F k β 1 0) := by
  rw [turingCond1_iff, trace_autocatalyticJacobian_one_zero_of_two_le lam F k hβ]
  linarith

/-- Turing Condition 2 holds at `(1, 0)` whenever `0 < F`, `0 < k`, and `2 ≤ β`. -/
theorem turingCond2_betaGeTwo_trivial (lam : ℝ) {F k : ℝ} (hF : 0 < F) (hk : 0 < k)
    {β : ℕ} (hβ : 2 ≤ β) :
    turingCond2 (autocatalyticJacobian lam F k β 1 0) := by
  rw [turingCond2_iff, det_autocatalyticJacobian_one_zero_of_two_le lam F k hβ]
  nlinarith

/-- For `2 ≤ β`, the full dispersion determinant at `(1, 0)` factors as
`(F + m² * Du) * (F + k + m² * Dv)`. -/
theorem dispersionDetFull_betaGeTwo_trivial (lam F k Du Dv m : ℝ) {β : ℕ} (hβ : 2 ≤ β) :
    dispersionDetFull (autocatalyticJacobian lam F k β 1 0) Du Dv (m ^ 2) =
      (F + m ^ 2 * Du) * (F + k + m ^ 2 * Dv) := by
  rw [autocatalyticJacobian_one_zero_of_two_le lam F k hβ, dispersionDetFull_apply,
    jacobianMatrix2_zero_zero, jacobianMatrix2_one_one, det_jacobianMatrix2]
  ring

/-- Turing Condition 3 fails at `(1, 0)` for `2 ≤ β`, `0 < F`, `0 < k`, and `0 ≤ Du, Dv`. -/
theorem not_turingCond3_betaGeTwo_trivial (lam : ℝ) {F k Du Dv : ℝ}
    (hF : 0 < F) (hk : 0 < k) (hDu : 0 ≤ Du) (hDv : 0 ≤ Dv) {β : ℕ} (hβ : 2 ≤ β) :
    ¬ turingCond3 (autocatalyticJacobian lam F k β 1 0) Du Dv := by
  rw [turingCond3_iff]
  rintro ⟨m, hm⟩
  rw [dispersionDetFull_betaGeTwo_trivial lam F k Du Dv m hβ] at hm
  have h1 : 0 < F + m ^ 2 * Du := by nlinarith [sq_nonneg m]
  have h2 : 0 < F + k + m ^ 2 * Dv := by nlinarith [sq_nonneg m]
  linarith [mul_pos h1 h2]

/-- No Turing instability can occur at the trivial steady state `(1, 0)` for `2 ≤ β`,
`0 < F`, and `0 < k`. -/
theorem not_hasTuringInstability_betaGeTwo_trivial (lam : ℝ) {F k : ℝ}
    (hF : 0 < F) (hk : 0 < k) (Du Dv : ℝ) {β : ℕ} (hβ : 2 ≤ β) :
    ¬ HasTuringInstability (autocatalyticJacobian lam F k β 1 0) Du Dv := by
  rintro ⟨hDu, hDv, _, _, hc3⟩
  exact not_turingCond3_betaGeTwo_trivial lam hF hk hDu.le hDv.le hβ hc3

/-- Equivalence in `TauCeti.PDE` notation: `(1, 0)` is never `IsTuringUnstable` for `2 ≤ β`,
`0 < F`, `0 < k`, and `0 < Du, Dv`. -/
theorem not_isTuringUnstable_tauCeti_betaGeTwo_trivial (lam : ℝ) {F k Du Dv : ℝ}
    (hF : 0 < F) (hk : 0 < k) (hDu : 0 < Du) (hDv : 0 < Dv) {β : ℕ} (hβ : 2 ≤ β) :
    ¬ TauCeti.PDE.IsTuringUnstable (autocatalyticJacobian lam F k β 1 0) (Dv / Du) := by
  intro h
  exact not_hasTuringInstability_betaGeTwo_trivial lam hF hk Du Dv hβ
    ((hasTuringInstability_iff_tauCeti _ Du Dv).mpr ⟨hDu, hDv, h⟩)

/-! ### 2. Nontrivial Steady States and Turing Conditions for `β ≥ 2` -/

/-- Characterization of nontrivial steady states (`v₀ ≠ 0`) for `0 < F` and `1 ≤ β`:
`IsAutocatalyticSteadyState lam F k β u₀ v₀` holds iff `u₀ = 1 - (F + k) / F * v₀` and
`lam * u₀ * v₀ ^ (β - 1) = F + k`. -/
theorem nontrivial_steady_state_iff {lam F k u₀ v₀ : ℝ} {β : ℕ}
    (hF : 0 < F) (hβ : 1 ≤ β) (hv₀ : v₀ ≠ 0) :
    IsAutocatalyticSteadyState lam F k β u₀ v₀ ↔
      u₀ = 1 - (F + k) / F * v₀ ∧ lam * u₀ * v₀ ^ (β - 1) = F + k := by
  have hpow : v₀ ^ β = v₀ ^ (β - 1) * v₀ := by
    conv_lhs => rw [← Nat.sub_add_cancel hβ, pow_succ]
  rw [isAutocatalyticSteadyState_iff, autocatalyticF_apply, autocatalyticG_apply]
  refine ⟨fun ⟨hf, hg⟩ ↦ ?_, fun ⟨hu, hlam_eq⟩ ↦ ?_⟩
  · have hg' : (lam * u₀ * v₀ ^ (β - 1) - (F + k)) * v₀ = 0 := by
      calc
        (lam * u₀ * v₀ ^ (β - 1) - (F + k)) * v₀
            = lam * u₀ * (v₀ ^ (β - 1) * v₀) - (F + k) * v₀ := by ring
        _ = lam * u₀ * v₀ ^ β - (F + k) * v₀ := by rw [← hpow]
        _ = 0 := hg
    have hlam_eq : lam * u₀ * v₀ ^ (β - 1) = F + k :=
      sub_eq_zero.mp ((mul_eq_zero.mp hg').resolve_right hv₀)
    have hlam_β : lam * u₀ * v₀ ^ β = (F + k) * v₀ := by
      calc
        lam * u₀ * v₀ ^ β = lam * u₀ * (v₀ ^ (β - 1) * v₀) := by rw [hpow]
        _ = (lam * u₀ * v₀ ^ (β - 1)) * v₀ := by ring
        _ = (F + k) * v₀ := by rw [hlam_eq]
    have hu : u₀ = 1 - (F + k) / F * v₀ := by
      have hf' : F * u₀ = F - (F + k) * v₀ := by linarith
      field_simp [hF.ne']
      linarith
    exact ⟨hu, hlam_eq⟩
  · have hlam_β : lam * u₀ * v₀ ^ β = (F + k) * v₀ := by
      calc
        lam * u₀ * v₀ ^ β = lam * u₀ * (v₀ ^ (β - 1) * v₀) := by rw [hpow]
        _ = (lam * u₀ * v₀ ^ (β - 1)) * v₀ := by ring
        _ = (F + k) * v₀ := by rw [hlam_eq]
    have hFu : F * (1 - u₀) = (F + k) * v₀ := by
      rw [hu]
      field_simp [hF.ne']
      ring
    exact ⟨by linarith, by linarith⟩

/-- At any steady state satisfying `lam * u₀ * v₀ ^ (β - 1) = F + k`, writing `X := lam * v₀ ^ β`,
the autocatalytic Jacobian reduces to
`jacobianMatrix2 (-X - F) (-β * (F + k)) X ((β - 1) * (F + k))`. -/
theorem autocatalyticJacobian_of_nontrivial {lam F k u₀ v₀ : ℝ} {β : ℕ}
    (hss : lam * u₀ * v₀ ^ (β - 1) = F + k) :
    autocatalyticJacobian lam F k β u₀ v₀ =
      jacobianMatrix2 (-(lam * v₀ ^ β) - F) (-(β : ℝ) * (F + k))
        (lam * v₀ ^ β) (((β : ℝ) - 1) * (F + k)) := by
  have h1 : -lam * (β : ℝ) * u₀ * v₀ ^ (β - 1) = -(β : ℝ) * (F + k) := by
    calc
      -lam * (β : ℝ) * u₀ * v₀ ^ (β - 1)
          = -(β : ℝ) * (lam * u₀ * v₀ ^ (β - 1)) := by ring
      _ = -(β : ℝ) * (F + k) := by rw [hss]
  have h2 : lam * (β : ℝ) * u₀ * v₀ ^ (β - 1) - (F + k) = ((β : ℝ) - 1) * (F + k) := by
    calc
      lam * (β : ℝ) * u₀ * v₀ ^ (β - 1) - (F + k)
          = (β : ℝ) * (lam * u₀ * v₀ ^ (β - 1)) - (F + k) := by ring
      _ = (β : ℝ) * (F + k) - (F + k) := by rw [hss]
      _ = ((β : ℝ) - 1) * (F + k) := by ring
  rw [autocatalyticJacobian_def, h1, h2]
  ring_nf

/-- Reduced Jacobian formula specialized to a nontrivial `IsAutocatalyticSteadyState` with
`0 < F`, `1 ≤ β`, and `v₀ ≠ 0`. -/
theorem autocatalyticJacobian_of_isAutocatalyticSteadyState {lam F k u₀ v₀ : ℝ} {β : ℕ}
    (hF : 0 < F) (hβ : 1 ≤ β) (hv₀ : v₀ ≠ 0)
    (hss : IsAutocatalyticSteadyState lam F k β u₀ v₀) :
    autocatalyticJacobian lam F k β u₀ v₀ =
      jacobianMatrix2 (-(lam * v₀ ^ β) - F) (-(β : ℝ) * (F + k))
        (lam * v₀ ^ β) (((β : ℝ) - 1) * (F + k)) :=
  autocatalyticJacobian_of_nontrivial
    ((nontrivial_steady_state_iff hF hβ hv₀).mp hss).2

/-- Turing Condition 1 at a nontrivial steady state holds iff
`((β : ℝ) - 1) * (F + k) - F < lam * v₀ ^ β`. -/
theorem nontrivial_turingCond1_iff {lam F k u₀ v₀ : ℝ} {β : ℕ}
    (hss : lam * u₀ * v₀ ^ (β - 1) = F + k) :
    turingCond1 (autocatalyticJacobian lam F k β u₀ v₀) ↔
      ((β : ℝ) - 1) * (F + k) - F < lam * v₀ ^ β := by
  rw [turingCond1_iff, autocatalyticJacobian_of_nontrivial hss, trace_jacobianMatrix2]
  constructor <;> intro h <;> linarith

/-- Turing Condition 2 at a nontrivial steady state with `0 < F` and `0 < k` holds iff
`((β : ℝ) - 1) * F < lam * v₀ ^ β`. -/
theorem nontrivial_turingCond2_iff {lam F k u₀ v₀ : ℝ} {β : ℕ}
    (hF : 0 < F) (hk : 0 < k) (hss : lam * u₀ * v₀ ^ (β - 1) = F + k) :
    turingCond2 (autocatalyticJacobian lam F k β u₀ v₀) ↔
      ((β : ℝ) - 1) * F < lam * v₀ ^ β := by
  rw [turingCond2_iff, autocatalyticJacobian_of_nontrivial hss, det_jacobianMatrix2]
  have hdet :
      (-(lam * v₀ ^ β) - F) * (((β : ℝ) - 1) * (F + k)) -
        (-(β : ℝ) * (F + k)) * (lam * v₀ ^ β) =
      (F + k) * (lam * v₀ ^ β - ((β : ℝ) - 1) * F) := by ring
  rw [hdet, mul_pos_iff_of_pos_left (by linarith)]
  exact sub_pos

/-- Explicit formula for the full dispersion determinant at a nontrivial steady state in terms of
`X = lam * v₀ ^ β`. -/
theorem nontrivial_dispersionDetFull_apply {lam F k u₀ v₀ : ℝ} {β : ℕ}
    (hss : lam * u₀ * v₀ ^ (β - 1) = F + k) (Du Dv κ : ℝ) :
    dispersionDetFull (autocatalyticJacobian lam F k β u₀ v₀) Du Dv κ =
      Du * Dv * κ ^ 2 -
        (Dv * (-(lam * v₀ ^ β) - F) + Du * (((β : ℝ) - 1) * (F + k))) * κ +
        (F + k) * (lam * v₀ ^ β - ((β : ℝ) - 1) * F) := by
  rw [autocatalyticJacobian_of_nontrivial hss, dispersionDetFull_apply,
    jacobianMatrix2_zero_zero, jacobianMatrix2_one_one, det_jacobianMatrix2]
  ring

/-- Quadratic vertex characterization of Turing Condition 3 at a nontrivial steady state with
`0 < F`, `0 < k`, `0 < Du`, and `0 < Dv`. -/
theorem nontrivial_turingCond3_iff {lam F k u₀ v₀ Du Dv : ℝ} {β : ℕ}
    (hF : 0 < F) (hk : 0 < k) (hDu : 0 < Du) (hDv : 0 < Dv)
    (hss : lam * u₀ * v₀ ^ (β - 1) = F + k) :
    turingCond3 (autocatalyticJacobian lam F k β u₀ v₀) Du Dv ↔
      (0 < Du * (((β : ℝ) - 1) * (F + k)) - Dv * (lam * v₀ ^ β + F) ∧
        4 * Du * Dv * ((F + k) * (lam * v₀ ^ β - ((β : ℝ) - 1) * F)) <
          (Du * (((β : ℝ) - 1) * (F + k)) - Dv * (lam * v₀ ^ β + F)) ^ 2) ∨
      lam * v₀ ^ β < ((β : ℝ) - 1) * F := by
  rw [turingCond3_iff_vertex hDu hDv, autocatalyticJacobian_of_nontrivial hss,
    jacobianMatrix2_zero_zero, jacobianMatrix2_one_one, det_jacobianMatrix2]
  have hlin :
      Dv * (-(lam * v₀ ^ β) - F) + Du * (((β : ℝ) - 1) * (F + k)) =
        Du * (((β : ℝ) - 1) * (F + k)) - Dv * (lam * v₀ ^ β + F) := by ring
  have hdet :
      (-(lam * v₀ ^ β) - F) * (((β : ℝ) - 1) * (F + k)) -
        (-(β : ℝ) * (F + k)) * (lam * v₀ ^ β) =
      (F + k) * (lam * v₀ ^ β - ((β : ℝ) - 1) * F) := by ring
  rw [hlin, hdet, mul_neg_iff]
  have hFk : 0 < F + k := by linarith
  constructor
  · rintro (h | ⟨_, hneg⟩ | ⟨hneg, _⟩)
    · exact Or.inl h
    · exact Or.inr (sub_neg.mp hneg)
    · linarith
  · rintro (h | hlt)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨hFk, sub_neg.mpr hlt⟩)

/-! ### 3. Constructive Existence of Turing Instability for Every `β ≥ 2` -/

/-- For every integer nonlinearity exponent `β ≥ 2`, there exist positive reaction and diffusion
parameters `(lam, F, k, Du, Dv)` and a positive steady state `(u₀, v₀)` exhibiting Turing
instability (`HasTuringInstability` and `TauCeti.PDE.IsTuringUnstable`). -/
theorem exists_turingInstability_of_two_le_beta {β : ℕ} (hβ : 2 ≤ β) :
    ∃ lam F k Du Dv u₀ v₀ : ℝ,
      0 < lam ∧ 0 < F ∧ 0 < k ∧ 0 < Du ∧ 0 < Dv ∧ 0 < u₀ ∧ 0 < v₀ ∧
      IsAutocatalyticSteadyState lam F k β u₀ v₀ ∧
      HasTuringInstability (autocatalyticJacobian lam F k β u₀ v₀) Du Dv ∧
      TauCeti.PDE.IsTuringUnstable (autocatalyticJacobian lam F k β u₀ v₀) (Dv / Du) := by
  set b : ℝ := (β : ℝ)
  have hb : (2 : ℝ) ≤ b := Nat.ofNat_le_cast.mpr hβ
  have hb_pos : 0 < b := by linarith
  have hβ1 : 1 ≤ β := by omega
  let F : ℝ := 1
  let k : ℝ := 1
  let u₀ : ℝ := 1 / (4 * b)
  let v₀ : ℝ := (4 * b - 1) / (8 * b)
  let lam : ℝ := 2 / (u₀ * v₀ ^ (β - 1))
  let Du : ℝ := 16 * b
  let Dv : ℝ := 1
  have hu₀ : 0 < u₀ := by dsimp [u₀]; positivity
  have hv₀ : 0 < v₀ := by dsimp [v₀]; exact div_pos (by linarith) (by positivity)
  have hdenom : 0 < u₀ * v₀ ^ (β - 1) := mul_pos hu₀ (pow_pos hv₀ _)
  have hlam : 0 < lam := by dsimp [lam]; positivity
  have hDu : 0 < Du := by dsimp [Du]; positivity
  have hDv : 0 < Dv := zero_lt_one
  have hlam_eq : lam * u₀ * v₀ ^ (β - 1) = F + k := by
    dsimp [lam, F, k]
    field_simp [hdenom.ne']
    ring
  have hu_eq : u₀ = 1 - (F + k) / F * v₀ := by
    dsimp [u₀, v₀, F, k]
    field_simp [hb_pos.ne']
    ring
  have hss : IsAutocatalyticSteadyState lam F k β u₀ v₀ :=
    (nontrivial_steady_state_iff zero_lt_one hβ1 hv₀.ne').mpr ⟨hu_eq, hlam_eq⟩
  have hX : lam * v₀ ^ β = 4 * b - 1 := by
    have hpow : v₀ ^ β = v₀ ^ (β - 1) * v₀ := by
      conv_lhs => rw [← Nat.sub_add_cancel hβ1, pow_succ]
    have hstep : lam * v₀ ^ β = (lam * u₀ * v₀ ^ (β - 1)) * (v₀ / u₀) := by
      rw [hpow]
      field_simp [hu₀.ne']
    rw [hstep, hlam_eq]
    dsimp [u₀, v₀, F, k]
    field_simp [hb_pos.ne']
    ring
  have hc1 : turingCond1 (autocatalyticJacobian lam F k β u₀ v₀) := by
    rw [nontrivial_turingCond1_iff hlam_eq, hX]
    dsimp [b, F, k]
    linarith
  have hc2 : turingCond2 (autocatalyticJacobian lam F k β u₀ v₀) := by
    rw [nontrivial_turingCond2_iff zero_lt_one zero_lt_one hlam_eq, hX]
    dsimp [b, F]
    linarith
  have hc3 : turingCond3 (autocatalyticJacobian lam F k β u₀ v₀) Du Dv := by
    rw [turingCond3_iff]
    refine ⟨1, ?_⟩
    rw [nontrivial_dispersionDetFull_apply hlam_eq, hX]
    dsimp [b, F, k, Du, Dv]
    have hsq : (4 : ℝ) ≤ (β : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hturing : HasTuringInstability (autocatalyticJacobian lam F k β u₀ v₀) Du Dv :=
    ⟨hDu, hDv, hc1, hc2, hc3⟩
  have htau : TauCeti.PDE.IsTuringUnstable (autocatalyticJacobian lam F k β u₀ v₀) (Dv / Du) :=
    ((hasTuringInstability_iff_tauCeti _ Du Dv).mp hturing).2.2
  exact ⟨lam, F, k, Du, Dv, u₀, v₀, hlam, zero_lt_one, zero_lt_one, hDu, hDv, hu₀, hv₀,
    hss, hturing, htau⟩

/-! ### 3. Sharp Minimum Nonlinearity Threshold (`main.tex:58`, `main.tex:528–534`) -/

/-- **Main Threshold Theorem** (`main.tex:58`, `main.tex:528–534`): for the `α = 1`, `β ∈ ℕ`
autocatalytic reaction-diffusion system, there exist positive parameters `(λ, F, k, D_u, D_v)`
and a nonnegative homogeneous steady state `(u₀, v₀)` exhibiting Turing diffusion-driven
instability if and only if `2 ≤ β` (corresponding to total mass-action reaction nonlinearity
degree `1 + β ≥ 3`, cubic or higher). -/
theorem minimum_nonlinearity_threshold_iff (β : ℕ) :
    (∃ lam F k Du Dv u₀ v₀ : ℝ,
      0 < lam ∧ 0 < F ∧ 0 < k ∧ 0 < Du ∧ 0 < Dv ∧ 0 ≤ u₀ ∧ 0 ≤ v₀ ∧
      IsAutocatalyticSteadyState lam F k β u₀ v₀ ∧
      HasTuringInstability (autocatalyticJacobian lam F k β u₀ v₀) Du Dv) ↔ 2 ≤ β := by
  refine ⟨fun ⟨lam, F, k, Du, Dv, u₀, v₀, hlam, hF, hk, _, _, _, _, hss, hturing⟩ ↦ ?_,
    fun hβ ↦ ?_⟩
  · by_contra hlt
    push Not at hlt
    rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h0 | rfl
    · have hb0 : β = 0 := Nat.lt_one_iff.mp h0
      subst hb0
      exact not_hasTuringInstability_autocatalytic_zero hlam hF hk u₀ v₀ Du Dv hturing
    · exact not_hasTuringInstability_betaOne hlam hF hk hss Du Dv hturing
  · obtain ⟨lam, F, k, Du, Dv, u₀, v₀, hlam, hF, hk, hDu, hDv, hu₀, hv₀, hss, hturing, _⟩ :=
      exists_turingInstability_of_two_le_beta hβ
    exact ⟨lam, F, k, Du, Dv, u₀, v₀, hlam, hF, hk, hDu, hDv, hu₀.le, hv₀.le, hss, hturing⟩

end

end Papers.arxiv_2412_13783
