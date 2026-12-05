module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Praveen Jawaharlal Ayyanathan, Ehsan
   Taheri, "Time-Triggered Reduced Desensitization Formulation For Solving Optimal Control
   Problems", arXiv:2409.03884, https://arxiv.org/abs/2409.03884. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_03884.FuelOptimalOCP
public import Papers.arxiv_2409_03884.TriggerFactors

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Time-Triggered Fuel-Optimal Reduced Desensitization Formulation (RDF)

Formalization under standard Lean axioms of Section 3 of
Praveen Jawaharlal Ayyanathan and Ehsan Taheri, *"Time-Triggered Reduced Desensitization Formulation
For Solving Optimal Control Problems"* (`arXiv:2409.03884`):

- **Thrust elevation and thrust costate dynamics**: partial derivative of the fuel-optimal
  Hamiltonian with respect to thrust magnitude `T` (`hasDerivAt_fuelOptimalHamiltonian_thrust`),
  thrust costate ODE right-hand side `thrustCostateRhs` and unit-costate specialization
  `unitThrustCostateRhs` (`neg_deriv_fuelOptimalHamiltonian_thrust_eq`), piecewise-`C¹` thrust
  costate trajectories (`IsThrustCostateSolution`), backward integral representation
  (`thrustCostate_eq_integral_of_terminal_zero`), coasting constancy and terminal-coast vanishing
  (`thrustCostate_const_on_coast`, `thrustCostate_eq_zero_on_terminal_coast`), and Cauchy–Schwarz
  sensitivity bounds (`abs_thrustCostateRhs_le`, `abs_unitThrustCostateRhs_le`).
- **Full-horizon and time-triggered desensitized cost functionals**: `fullDesensitizedCost`,
  `weightedDesensitizedCost`, and `timeTriggeredDesensitizedCost` (using the sign-corrected window
  trigger `windowTrigger` from `TriggerFactors`), reduction to `fuelOptimalCost` at `Q = 0`
  (`fullDesensitizedCost_zero`, `timeTriggeredDesensitizedCost_zero`), unit-weight identity
  (`weightedDesensitizedCost_one`), and sharp-smoothing limit as `ρ → 0⁺`
  (`tendsto_timeTriggeredDesensitizedCost`).
- **Variational cost ordering and optimality-vs.-desensitization trade-offs**: ordering between
  sensitive, time-triggered, and full-horizon costs (`fuelOptimalCost_le_weightedDesensitizedCost`,
  `fuelOptimalCost_le_timeTriggeredDesensitizedCost`,
  `timeTriggeredDesensitizedCost_le_fullDesensitizedCost`), final-mass vs. costate-norm trade-offs
  (`finalMass_desensitized_le_sensitive`, `finalMass_desensitized_lt_sensitive_of_pos_penalty`),
  and comparisons between time-triggered and full-horizon minimizers
  (`outside_window_penalty_full_le_timeTriggered`, `finalMass_timeTriggered_sub_full_ge`,
  `finalMass_timeTriggered_ge_full_of_window_penalty_le`).
- **Modified direct-optimization boundary residual**: `directRdfResidual` and
  `directRdfResidual_eq_zero_iff`.
- **Concrete non-degenerate witnesses**: `thrustCostate_activeBurn_witness` and
  `desensitization_tradeoff_witness`.

## Main declarations

- `hasDerivAt_fuelOptimalHamiltonian_thrust`, `thrustCostateRhs`, `unitThrustCostateRhs`,
  `neg_deriv_fuelOptimalHamiltonian_thrust_eq`, `IsThrustCostateSolution`,
  `thrustCostate_eq_integral_of_terminal_zero`, `thrustCostate_const_on_coast`,
  `thrustCostate_eq_zero_on_terminal_coast`, `abs_thrustCostateRhs_le`,
  `abs_unitThrustCostateRhs_le`
- `fullDesensitizedCost`, `weightedDesensitizedCost`, `timeTriggeredDesensitizedCost`,
  `fullDesensitizedCost_zero`, `timeTriggeredDesensitizedCost_zero`,
  `weightedDesensitizedCost_one`, `tendsto_timeTriggeredDesensitizedCost`
- `fuelOptimalCost_le_weightedDesensitizedCost`,
  `fuelOptimalCost_le_timeTriggeredDesensitizedCost`,
  `timeTriggeredDesensitizedCost_le_fullDesensitizedCost`,
  `finalMass_desensitized_le_sensitive`, `finalMass_desensitized_lt_sensitive_of_pos_penalty`,
  `outside_window_penalty_full_le_timeTriggered`, `finalMass_timeTriggered_sub_full_ge`,
  `finalMass_timeTriggered_ge_full_of_window_penalty_le`
- `directRdfResidual`, `directRdfResidual_eq_zero_iff`
- `thrustCostate_activeBurn_witness`, `desensitization_tradeoff_witness`

## Source correspondence

- `MainAASCO.tex`, Section 3 (`\label{sec:time_state_rdf}`, lines
  146–192): Equations `\eqref{eq:thrustcostate}`–`\eqref{eq:bcalt}`.

## Formalization Notes

- As formalized in `Papers.arxiv_2409_03884.TriggerFactors`, the second trigger factor `\mu_2` in
  `\eqref{eq:mu1mu2}` (lines 170–176) is printed with `+\tanh((t - t_2)/\rho)` instead of
  `-\tanh((t - t_2)/\rho)`. Accordingly, `timeTriggeredDesensitizedCost` uses the sign-corrected
  window trigger `windowTrigger`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2409_03884

/-! ### 1. Thrust elevation and thrust costate dynamics -/

section ThrustCostate

/-- Partial derivative of `fuelOptimalHamiltonian` with respect to thrust magnitude `T`
for `m ≠ 0` and `c ≠ 0`:
`\partial H / \partial T = (\delta / m)\,\langle \mathbb{B}^\top \lambda_x, \hat{u} \rangle
- \lambda_m (\delta / c)`. -/
theorem hasDerivAt_fuelOptimalHamiltonian_thrust
    (A : EuclideanSpace ℝ (Fin 6) → ℝ → EuclideanSpace ℝ (Fin 6))
    (B : EuclideanSpace ℝ (Fin 6) → ℝ → Matrix (Fin 6) (Fin 3) ℝ)
    (T c : ℝ) (hc : c ≠ 0) (x : EuclideanSpace ℝ (Fin 6)) {m : ℝ} (hm : m ≠ 0)
    (lamX : EuclideanSpace ℝ (Fin 6)) (lamM δ : ℝ)
    (uHat : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    HasDerivAt
      (fun T' ↦ fuelOptimalHamiltonian A B T' c x m lamX lamM δ uHat t)
      ((δ / m) * inner ℝ ((Matrix.toEuclideanLin (B x t)).adjoint lamX) uHat -
        lamM * (δ / c)) T := by
  simp_rw [fuelOptimalHamiltonian_eq]
  set v : ℝ := inner ℝ ((Matrix.toEuclideanLin (B x t)).adjoint lamX) uHat
  set slope : ℝ := (δ / m) * v - lamM * (δ / c)
  have hd : HasDerivAt (fun T' : ℝ ↦ inner ℝ lamX (A x t) + T' * slope)
      (0 + 1 * slope) T :=
    (hasDerivAt_const T (inner ℝ lamX (A x t))).add ((hasDerivAt_id T).mul_const slope)
  rw [zero_add, one_mul] at hd
  refine hd.congr_of_eventuallyEq (Eventually.of_forall fun T' ↦ ?_)
  dsimp only [slope]
  field_simp
  ring

/-- Right-hand side of the RDF thrust costate differential equation
`\dot{\lambda}_T = -(\delta / m)(K_{vr} u_r + K_{vt} u_t + K_{vn} u_n - K_m (m / c))`. -/
noncomputable def thrustCostateRhs
    (Kvr Kvt Kvn Km c m δ : ℝ) (uHat : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -(δ / m) * (Kvr * uHat 0 + Kvt * uHat 1 + Kvn * uHat 2 - Km * (m / c))

/-- Definitional unfolding of `thrustCostateRhs`. -/
lemma thrustCostateRhs_def
    (Kvr Kvt Kvn Km c m δ : ℝ) (uHat : EuclideanSpace ℝ (Fin 3)) :
    thrustCostateRhs Kvr Kvt Kvn Km c m δ uHat =
      -(δ / m) * (Kvr * uHat 0 + Kvt * uHat 1 + Kvn * uHat 2 - Km * (m / c)) := rfl

/-- Pointwise evaluation of `thrustCostateRhs`. -/
@[simp, grind =]
lemma thrustCostateRhs_apply
    (Kvr Kvt Kvn Km c m δ : ℝ) (uHat : EuclideanSpace ℝ (Fin 3)) :
    thrustCostateRhs Kvr Kvt Kvn Km c m δ uHat =
      -(δ / m) * (Kvr * uHat 0 + Kvt * uHat 1 + Kvn * uHat 2 - Km * (m / c)) := rfl

/-- Unit-costate specialization `K_{vr} = K_{vt} = K_{vn} = K_m = 1` of `thrustCostateRhs`. -/
noncomputable def unitThrustCostateRhs
    (c m δ : ℝ) (uHat : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  thrustCostateRhs 1 1 1 1 c m δ uHat

/-- Definitional unfolding of `unitThrustCostateRhs`. -/
lemma unitThrustCostateRhs_def
    (c m δ : ℝ) (uHat : EuclideanSpace ℝ (Fin 3)) :
    unitThrustCostateRhs c m δ uHat = thrustCostateRhs 1 1 1 1 c m δ uHat := rfl

/-- Pointwise evaluation of `unitThrustCostateRhs`. -/
@[simp, grind =]
lemma unitThrustCostateRhs_apply
    (c m δ : ℝ) (uHat : EuclideanSpace ℝ (Fin 3)) :
    unitThrustCostateRhs c m δ uHat =
      -(δ / m) * (uHat 0 + uHat 1 + uHat 2 - m / c) := by
  simp only [unitThrustCostateRhs_def, thrustCostateRhs_apply, one_mul]

/-- Identification of `-\partial H / \partial T` with `thrustCostateRhs` when the adjoint velocity
components equal `(K_{vr}, K_{vt}, K_{vn})`, `\lambda_m = K_m`, `m ≠ 0`, and `c ≠ 0`. -/
theorem neg_deriv_fuelOptimalHamiltonian_thrust_eq
    {B : EuclideanSpace ℝ (Fin 6) → ℝ → Matrix (Fin 6) (Fin 3) ℝ}
    {Kvr Kvt Kvn Km c m δ t : ℝ} {x lamX : EuclideanSpace ℝ (Fin 6)}
    {uHat : EuclideanSpace ℝ (Fin 3)}
    (hm : m ≠ 0) (hc : c ≠ 0)
    (h0 : ((Matrix.toEuclideanLin (B x t)).adjoint lamX) 0 = Kvr)
    (h1 : ((Matrix.toEuclideanLin (B x t)).adjoint lamX) 1 = Kvt)
    (h2 : ((Matrix.toEuclideanLin (B x t)).adjoint lamX) 2 = Kvn)
    {lamM : ℝ} (hM : lamM = Km) :
    -((δ / m) * inner ℝ ((Matrix.toEuclideanLin (B x t)).adjoint lamX) uHat -
        lamM * (δ / c)) =
      thrustCostateRhs Kvr Kvt Kvn Km c m δ uHat := by
  have hinner : inner ℝ ((Matrix.toEuclideanLin (B x t)).adjoint lamX) uHat =
      Kvr * uHat 0 + Kvt * uHat 1 + Kvn * uHat 2 := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, RCLike.conj_to_real, h0, h1, h2]
    ring
  rw [hinner, hM, thrustCostateRhs_apply]
  field_simp

/-- Predicate asserting that `\lambda_T : ℝ → ℝ` is a piecewise-`C¹` solution to the RDF thrust
costate ODE on `[t₀, t_f]` satisfying the terminal boundary condition `\lambda_T(t_f) = 0`. -/
def IsThrustCostateSolution
    (Kvr Kvt Kvn Km c t₀ tf : ℝ) (m δ lamT : ℝ → ℝ)
    (uHat : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  TauCeti.IsPiecewiseC1On lamT t₀ tf ∧
    (∃ F : Finset ℝ, ∀ t ∈ Set.Ioo t₀ tf \ (F : Set ℝ),
      HasDerivAt lamT (thrustCostateRhs Kvr Kvt Kvn Km c (m t) (δ t) (uHat t)) t) ∧
    lamT tf = 0

/-- Definitional unfolding of `IsThrustCostateSolution`. -/
lemma isThrustCostateSolution_def
    (Kvr Kvt Kvn Km c t₀ tf : ℝ) (m δ lamT : ℝ → ℝ)
    (uHat : ℝ → EuclideanSpace ℝ (Fin 3)) :
    IsThrustCostateSolution Kvr Kvt Kvn Km c t₀ tf m δ lamT uHat =
      (TauCeti.IsPiecewiseC1On lamT t₀ tf ∧
        (∃ F : Finset ℝ, ∀ t ∈ Set.Ioo t₀ tf \ (F : Set ℝ),
          HasDerivAt lamT (thrustCostateRhs Kvr Kvt Kvn Km c (m t) (δ t) (uHat t)) t) ∧
        lamT tf = 0) := rfl

/-- Unfolding equivalence for `IsThrustCostateSolution`. -/
@[simp, grind =]
lemma isThrustCostateSolution_iff
    {Kvr Kvt Kvn Km c t₀ tf : ℝ} {m δ lamT : ℝ → ℝ}
    {uHat : ℝ → EuclideanSpace ℝ (Fin 3)} :
    IsThrustCostateSolution Kvr Kvt Kvn Km c t₀ tf m δ lamT uHat ↔
      TauCeti.IsPiecewiseC1On lamT t₀ tf ∧
        (∃ F : Finset ℝ, ∀ t ∈ Set.Ioo t₀ tf \ (F : Set ℝ),
          HasDerivAt lamT (thrustCostateRhs Kvr Kvt Kvn Km c (m t) (δ t) (uHat t)) t) ∧
        lamT tf = 0 := Iff.rfl

/-- Backward integral representation of the thrust costate: for `t ∈ [t₀, t_f]`, any piecewise-`C¹`
solution with `\lambda_T(t_f) = 0` and integrable right-hand side satisfies
`\lambda_T(t) = \int_t^{t_f} -\dot{\lambda}_T(s)\,ds`. -/
theorem thrustCostate_eq_integral_of_terminal_zero
    {Kvr Kvt Kvn Km c t₀ tf t : ℝ} {m δ lamT : ℝ → ℝ}
    {uHat : ℝ → EuclideanSpace ℝ (Fin 3)}
    (ht : t ∈ Set.Icc t₀ tf)
    (hsol : IsThrustCostateSolution Kvr Kvt Kvn Km c t₀ tf m δ lamT uHat)
    (hint : IntervalIntegrable
      (fun s ↦ thrustCostateRhs Kvr Kvt Kvn Km c (m s) (δ s) (uHat s)) volume t₀ tf) :
    lamT t =
      ∫ s in t..tf, -thrustCostateRhs Kvr Kvt Kvn Km c (m s) (δ s) (uHat s) := by
  obtain ⟨hpw, ⟨F, hderiv⟩, hterm⟩ := isThrustCostateSolution_iff.mp hsol
  have hsub_uIcc : Set.uIcc t tf ⊆ Set.uIcc t₀ tf := by
    rw [Set.uIcc_of_le ht.2, Set.uIcc_of_le (ht.1.trans ht.2)]
    exact Set.Icc_subset_Icc ht.1 le_rfl
  have hcont : ContinuousOn lamT (Set.uIcc t tf) := hpw.continuousOn.mono hsub_uIcc
  have hderiv' : ∀ s ∈ Set.Ioo (min t tf) (max t tf) \ (F : Set ℝ),
      HasDerivAt lamT (thrustCostateRhs Kvr Kvt Kvn Km c (m s) (δ s) (uHat s)) s := by
    intro s hs
    rw [min_eq_left ht.2, max_eq_right ht.2] at hs
    exact hderiv s ⟨Set.Ioo_subset_Ioo ht.1 le_rfl hs.1, hs.2⟩
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_off_finset
    hcont hderiv' (hint.mono_set hsub_uIcc)
  rw [intervalIntegral.integral_neg, hftc, hterm, zero_sub, neg_neg]

/-- On any coasting subinterval `[a, b] ⊆ [t₀, t_f]` where `\delta(s) = 0` on `(a, b)`, the
thrust costate remains constant: `\lambda_T(a) = \lambda_T(b)`. -/
theorem thrustCostate_const_on_coast
    {Kvr Kvt Kvn Km c t₀ tf a b : ℝ} {m δ lamT : ℝ → ℝ}
    {uHat : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hsol : IsThrustCostateSolution Kvr Kvt Kvn Km c t₀ tf m δ lamT uHat)
    (hab : a ≤ b) (hsub : Set.Icc a b ⊆ Set.Icc t₀ tf)
    (hδ : ∀ s ∈ Set.Ioo a b, δ s = 0) :
    lamT a = lamT b := by
  obtain ⟨hpw, ⟨F, hderiv⟩, -⟩ := isThrustCostateSolution_iff.mp hsol
  obtain ⟨ht₀a, hbtf⟩ := (Set.Icc_subset_Icc_iff hab).mp hsub
  have hsub_uIcc : Set.uIcc a b ⊆ Set.uIcc t₀ tf := by
    rw [Set.uIcc_of_le hab, Set.uIcc_of_le (ht₀a.trans (hab.trans hbtf))]
    exact hsub
  have hcont : ContinuousOn lamT (Set.uIcc a b) := hpw.continuousOn.mono hsub_uIcc
  have hderiv' : ∀ s ∈ Set.Ioo (min a b) (max a b) \ (F : Set ℝ), HasDerivAt lamT 0 s := by
    intro s hs
    rw [min_eq_left hab, max_eq_right hab] at hs
    have hd := hderiv s ⟨Set.Ioo_subset_Ioo ht₀a hbtf hs.1, hs.2⟩
    simpa [hδ s hs.1] using hd
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_off_finset
    hcont hderiv' intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at hftc
  linarith

/-- On any terminal coasting interval `[a, t_f] ⊆ [t₀, t_f]` where `\delta(s) = 0` on `(a, t_f)`,
the thrust costate vanishes identically: `\lambda_T(a) = 0`. -/
theorem thrustCostate_eq_zero_on_terminal_coast
    {Kvr Kvt Kvn Km c t₀ tf a : ℝ} {m δ lamT : ℝ → ℝ}
    {uHat : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hsol : IsThrustCostateSolution Kvr Kvt Kvn Km c t₀ tf m δ lamT uHat)
    (ha : a ∈ Set.Icc t₀ tf)
    (hδ : ∀ s ∈ Set.Ioo a tf, δ s = 0) :
    lamT a = 0 := by
  have hconst := thrustCostate_const_on_coast hsol ha.2 (Set.Icc_subset_Icc ha.1 le_rfl) hδ
  rw [hconst, (isThrustCostateSolution_iff.mp hsol).2.2]

/-- Cauchy–Schwarz pointwise magnitude bound on `thrustCostateRhs`: for `0 < m`, `0 < c`, and
unit steering `‖\hat{u}‖ = 1`,
`|\dot{\lambda}_T| \le (|\delta| / m)(\sqrt{K_{vr}^2 + K_{vt}^2 + K_{vn}^2} + |K_m| (m / c))`. -/
theorem abs_thrustCostateRhs_le
    {Kvr Kvt Kvn Km c m δ : ℝ} {uHat : EuclideanSpace ℝ (Fin 3)}
    (hm : 0 < m) (hc : 0 < c) (hu : ‖uHat‖ = 1) :
    |thrustCostateRhs Kvr Kvt Kvn Km c m δ uHat| ≤
      (|δ| / m) * (Real.sqrt (Kvr ^ 2 + Kvt ^ 2 + Kvn ^ 2) + |Km| * (m / c)) := by
  rw [thrustCostateRhs_apply, abs_mul, abs_neg, abs_div, abs_of_pos hm]
  let k : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![Kvr, Kvt, Kvn]
  have hk_inner : inner ℝ k uHat = Kvr * uHat 0 + Kvt * uHat 1 + Kvn * uHat 2 := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [k, RCLike.inner_apply, RCLike.conj_to_real, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hk_norm : ‖k‖ = Real.sqrt (Kvr ^ 2 + Kvt ^ 2 + Kvn ^ 2) := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp [k, Real.norm_eq_abs, sq_abs]
  have hcs : |Kvr * uHat 0 + Kvt * uHat 1 + Kvn * uHat 2| ≤
      Real.sqrt (Kvr ^ 2 + Kvt ^ 2 + Kvn ^ 2) := by
    rw [← hk_inner, ← hk_norm]
    simpa [hu] using abs_real_inner_le_norm k uHat
  have htri : |Kvr * uHat 0 + Kvt * uHat 1 + Kvn * uHat 2 - Km * (m / c)| ≤
      Real.sqrt (Kvr ^ 2 + Kvt ^ 2 + Kvn ^ 2) + |Km| * (m / c) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_pos (div_pos hm hc)]
    linarith
  exact mul_le_mul_of_nonneg_left htri (div_nonneg (abs_nonneg δ) hm.le)

/-- Unit-costate Cauchy–Schwarz bound on `unitThrustCostateRhs`: for `0 < m`, `0 < c`, and
`‖\hat{u}‖ = 1`,
`|\dot{\lambda}_T| \le (|\delta| / m)(\sqrt{3} + m / c)`. -/
theorem abs_unitThrustCostateRhs_le
    {c m δ : ℝ} {uHat : EuclideanSpace ℝ (Fin 3)}
    (hm : 0 < m) (hc : 0 < c) (hu : ‖uHat‖ = 1) :
    |unitThrustCostateRhs c m δ uHat| ≤ (|δ| / m) * (Real.sqrt 3 + m / c) := by
  rw [unitThrustCostateRhs_def]
  have hle := abs_thrustCostateRhs_le (Kvr := 1) (Kvt := 1) (Kvn := 1) (Km := 1)
    (δ := δ) hm hc hu
  have h3 : (1 : ℝ) ^ 2 + 1 ^ 2 + 1 ^ 2 = 3 := by norm_num
  simpa only [h3, abs_one, one_mul] using hle

end ThrustCostate

/-! ### 2. Full-horizon and time-triggered desensitized cost functionals -/

section CostFunctionals

/-- Full-horizon RDF desensitized cost functional
`J = -m(t_f) + \int_{t₀}^{t_f} Q\,\lambda_T(t)^2\,dt`. -/
noncomputable def fullDesensitizedCost
    (Q : ℝ) (m lamT : ℝ → ℝ) (t₀ tf : ℝ) : ℝ :=
  -m tf + ∫ t in t₀..tf, Q * (lamT t) ^ 2

/-- Definitional unfolding of `fullDesensitizedCost`. -/
lemma fullDesensitizedCost_def
    (Q : ℝ) (m lamT : ℝ → ℝ) (t₀ tf : ℝ) :
    fullDesensitizedCost Q m lamT t₀ tf =
      -m tf + ∫ t in t₀..tf, Q * (lamT t) ^ 2 := rfl

/-- Pointwise evaluation of `fullDesensitizedCost`. -/
@[simp, grind =]
lemma fullDesensitizedCost_apply
    (Q : ℝ) (m lamT : ℝ → ℝ) (t₀ tf : ℝ) :
    fullDesensitizedCost Q m lamT t₀ tf =
      -m tf + ∫ t in t₀..tf, Q * (lamT t) ^ 2 := rfl

/-- Weighted RDF desensitized cost functional
`J_w = -m(t_f) + \int_{t₀}^{t_f} w(t)\,Q\,\lambda_T(t)^2\,dt`. -/
noncomputable def weightedDesensitizedCost
    (w : ℝ → ℝ) (Q : ℝ) (m lamT : ℝ → ℝ) (t₀ tf : ℝ) : ℝ :=
  -m tf + ∫ t in t₀..tf, w t * Q * (lamT t) ^ 2

/-- Definitional unfolding of `weightedDesensitizedCost`. -/
lemma weightedDesensitizedCost_def
    (w : ℝ → ℝ) (Q : ℝ) (m lamT : ℝ → ℝ) (t₀ tf : ℝ) :
    weightedDesensitizedCost w Q m lamT t₀ tf =
      -m tf + ∫ t in t₀..tf, w t * Q * (lamT t) ^ 2 := rfl

/-- Pointwise evaluation of `weightedDesensitizedCost`. -/
@[simp, grind =]
lemma weightedDesensitizedCost_apply
    (w : ℝ → ℝ) (Q : ℝ) (m lamT : ℝ → ℝ) (t₀ tf : ℝ) :
    weightedDesensitizedCost w Q m lamT t₀ tf =
      -m tf + ∫ t in t₀..tf, w t * Q * (lamT t) ^ 2 := rfl

/-- Time-triggered RDF desensitized cost functional over window `[t₁, t₂]` with smoothing parameter
`\rho`, using the sign-corrected smooth window factor `windowTrigger t t₁ t₂ \rho`. -/
noncomputable def timeTriggeredDesensitizedCost
    (t₁ t₂ ρ Q : ℝ) (m lamT : ℝ → ℝ) (t₀ tf : ℝ) : ℝ :=
  weightedDesensitizedCost (fun t ↦ windowTrigger t t₁ t₂ ρ) Q m lamT t₀ tf

/-- Definitional unfolding of `timeTriggeredDesensitizedCost`. -/
lemma timeTriggeredDesensitizedCost_def
    (t₁ t₂ ρ Q : ℝ) (m lamT : ℝ → ℝ) (t₀ tf : ℝ) :
    timeTriggeredDesensitizedCost t₁ t₂ ρ Q m lamT t₀ tf =
      weightedDesensitizedCost (fun t ↦ windowTrigger t t₁ t₂ ρ) Q m lamT t₀ tf := rfl

/-- Pointwise evaluation of `timeTriggeredDesensitizedCost`. -/
@[simp, grind =]
lemma timeTriggeredDesensitizedCost_apply
    (t₁ t₂ ρ Q : ℝ) (m lamT : ℝ → ℝ) (t₀ tf : ℝ) :
    timeTriggeredDesensitizedCost t₁ t₂ ρ Q m lamT t₀ tf =
      -m tf + ∫ t in t₀..tf, windowTrigger t t₁ t₂ ρ * Q * (lamT t) ^ 2 := rfl

/-- At `Q = 0`, `fullDesensitizedCost` reduces to the sensitive objective `fuelOptimalCost m tf`. -/
theorem fullDesensitizedCost_zero (m lamT : ℝ → ℝ) (t₀ tf : ℝ) :
    fullDesensitizedCost 0 m lamT t₀ tf = fuelOptimalCost m tf := by
  rw [fullDesensitizedCost_apply, fuelOptimalCost_apply]
  simp only [zero_mul, intervalIntegral.integral_zero, add_zero]

/-- At `Q = 0`, `timeTriggeredDesensitizedCost` reduces to the sensitive objective
`fuelOptimalCost m tf`. -/
theorem timeTriggeredDesensitizedCost_zero (t₁ t₂ ρ : ℝ) (m lamT : ℝ → ℝ) (t₀ tf : ℝ) :
    timeTriggeredDesensitizedCost t₁ t₂ ρ 0 m lamT t₀ tf = fuelOptimalCost m tf := by
  rw [timeTriggeredDesensitizedCost_apply, fuelOptimalCost_apply]
  simp only [mul_zero, zero_mul, intervalIntegral.integral_zero, add_zero]

/-- With unit weight `w = 1`, `weightedDesensitizedCost` coincides with `fullDesensitizedCost`. -/
theorem weightedDesensitizedCost_one (Q : ℝ) (m lamT : ℝ → ℝ) (t₀ tf : ℝ) :
    weightedDesensitizedCost (fun _ ↦ 1) Q m lamT t₀ tf =
      fullDesensitizedCost Q m lamT t₀ tf := by
  rw [weightedDesensitizedCost_apply, fullDesensitizedCost_apply]
  simp only [one_mul]

/-- Sharp-smoothing limit of the time-triggered desensitized cost functional: for
`t₀ ≤ t₁ < t₂ ≤ t_f` and integrable `t ↦ Q\,\lambda_T(t)^2`, as `\rho \to 0^+`,
`timeTriggeredDesensitizedCost t₁ t₂ \rho Q m \lambda_T t₀ t_f` converges to
`-m(t_f) + \int_{t₁}^{t₂} Q\,\lambda_T(t)^2\,dt`. -/
theorem tendsto_timeTriggeredDesensitizedCost
    {t₀ t₁ t₂ tf : ℝ} (h01 : t₀ ≤ t₁) (h12 : t₁ < t₂) (h2f : t₂ ≤ tf)
    {Q : ℝ} {m lamT : ℝ → ℝ}
    (hlam : IntervalIntegrable (fun t ↦ Q * (lamT t) ^ 2) volume t₀ tf) :
    Tendsto (fun ρ ↦ timeTriggeredDesensitizedCost t₁ t₂ ρ Q m lamT t₀ tf)
      (𝓝[>] 0) (𝓝 (-m tf + ∫ t in t₁..t₂, Q * (lamT t) ^ 2)) := by
  have hint := tendsto_integral_windowTrigger_mul h01 h12 h2f hlam
  have hlim := tendsto_const_nhds (x := -m tf) |>.add hint
  refine hlim.congr fun ρ ↦ ?_
  rw [timeTriggeredDesensitizedCost_apply]
  simp only [mul_assoc]

end CostFunctionals

/-! ### 3. Variational cost ordering and final-mass / costate-norm trade-offs -/

section VariationalTradeoffs

/-- For `t₀ ≤ t_f`, `0 ≤ Q`, and nonnegative weight `w ≥ 0` on `[t₀, t_f]`, the sensitive fuel
cost is bounded above by the weighted desensitized cost. -/
theorem fuelOptimalCost_le_weightedDesensitizedCost
    {w : ℝ → ℝ} {Q : ℝ} {m lamT : ℝ → ℝ} {t₀ tf : ℝ}
    (ht : t₀ ≤ tf) (hQ : 0 ≤ Q) (hw : ∀ t ∈ Set.Icc t₀ tf, 0 ≤ w t) :
    fuelOptimalCost m tf ≤ weightedDesensitizedCost w Q m lamT t₀ tf := by
  rw [fuelOptimalCost_apply, weightedDesensitizedCost_apply]
  have hnonneg : 0 ≤ ∫ t in t₀..tf, w t * Q * (lamT t) ^ 2 :=
    intervalIntegral.integral_nonneg ht fun t ht_mem ↦
      mul_nonneg (mul_nonneg (hw t ht_mem) hQ) (sq_nonneg (lamT t))
  linarith

/-- For `t₀ ≤ t_f` and `0 ≤ Q`, the sensitive fuel cost is bounded above by the time-triggered
desensitized cost. -/
theorem fuelOptimalCost_le_timeTriggeredDesensitizedCost
    {t₁ t₂ ρ Q : ℝ} {m lamT : ℝ → ℝ} {t₀ tf : ℝ}
    (ht : t₀ ≤ tf) (hQ : 0 ≤ Q) :
    fuelOptimalCost m tf ≤ timeTriggeredDesensitizedCost t₁ t₂ ρ Q m lamT t₀ tf :=
  fuelOptimalCost_le_weightedDesensitizedCost ht hQ fun t _ ↦ (windowTrigger_pos t t₁ t₂ ρ).le

/-- For `t₀ ≤ t_f`, `0 ≤ Q`, and integrable `t ↦ Q\,\lambda_T(t)^2`, the time-triggered
desensitized cost is bounded above by the full-horizon desensitized cost. -/
theorem timeTriggeredDesensitizedCost_le_fullDesensitizedCost
    {t₁ t₂ ρ Q : ℝ} {m lamT : ℝ → ℝ} {t₀ tf : ℝ}
    (ht : t₀ ≤ tf) (hQ : 0 ≤ Q)
    (hlam : IntervalIntegrable (fun t ↦ Q * (lamT t) ^ 2) volume t₀ tf) :
    timeTriggeredDesensitizedCost t₁ t₂ ρ Q m lamT t₀ tf ≤
      fullDesensitizedCost Q m lamT t₀ tf := by
  rw [timeTriggeredDesensitizedCost_apply, fullDesensitizedCost_apply]
  have hint_tt : IntervalIntegrable
      (fun t ↦ windowTrigger t t₁ t₂ ρ * (Q * (lamT t) ^ 2)) volume t₀ tf :=
    hlam.continuousOn_mul (continuous_windowTrigger t₁ t₂ ρ).continuousOn
  have heq : (∫ t in t₀..tf, windowTrigger t t₁ t₂ ρ * Q * (lamT t) ^ 2) =
      ∫ t in t₀..tf, windowTrigger t t₁ t₂ ρ * (Q * (lamT t) ^ 2) :=
    intervalIntegral.integral_congr fun t _ ↦ mul_assoc _ _ _
  have hmono : (∫ t in t₀..tf, windowTrigger t t₁ t₂ ρ * (Q * (lamT t) ^ 2)) ≤
      ∫ t in t₀..tf, Q * (lamT t) ^ 2 := by
    refine intervalIntegral.integral_mono ht hint_tt hlam fun t ↦ ?_
    have hnonneg : 0 ≤ Q * (lamT t) ^ 2 := mul_nonneg hQ (sq_nonneg (lamT t))
    calc
      windowTrigger t t₁ t₂ ρ * (Q * (lamT t) ^ 2)
          ≤ 1 * (Q * (lamT t) ^ 2) :=
            mul_le_mul_of_nonneg_right (windowTrigger_lt_one t t₁ t₂ ρ).le hnonneg
      _ = Q * (lamT t) ^ 2 := one_mul _
  linarith

/-- **Optimality–desensitization variational trade-off.** If `(m_Q, \lambda_{T,Q})` minimizes
`weightedDesensitizedCost w Q` over an admissible family `S` and `(m_0, \lambda_{T,0}) \in S`
minimizes `fuelOptimalCost · t_f` over `S`, then `m_Q(t_f) ≤ m_0(t_f)`, and whenever `0 < Q`,
`\int_{t₀}^{t_f} w(t)\,\lambda_{T,Q}(t)^2\,dt ≤ \int_{t₀}^{t_f} w(t)\,\lambda_{T,0}(t)^2\,dt`. -/
theorem finalMass_desensitized_le_sensitive
    {S : Set ((ℝ → ℝ) × (ℝ → ℝ))}
    {w : ℝ → ℝ} {Q t₀ tf : ℝ}
    {mQ lamTQ m0 lamT0 : ℝ → ℝ}
    (hmQ : (mQ, lamTQ) ∈ S) (hm0 : (m0, lamT0) ∈ S)
    (hminQ : ∀ p ∈ S,
      weightedDesensitizedCost w Q mQ lamTQ t₀ tf ≤
        weightedDesensitizedCost w Q p.1 p.2 t₀ tf)
    (hmin0 : ∀ p ∈ S,
      fuelOptimalCost m0 tf ≤ fuelOptimalCost p.1 tf) :
    mQ tf ≤ m0 tf ∧
      (0 < Q →
        ∫ t in t₀..tf, w t * (lamTQ t) ^ 2 ≤ ∫ t in t₀..tf, w t * (lamT0 t) ^ 2) := by
  have hmass_neg : -m0 tf ≤ -mQ tf := by
    simpa only [fuelOptimalCost_apply] using hmin0 (mQ, lamTQ) hmQ
  have hmass : mQ tf ≤ m0 tf := by linarith
  refine ⟨hmass, fun hQ ↦ ?_⟩
  have hcost := hminQ (m0, lamT0) hm0
  rw [weightedDesensitizedCost_apply, weightedDesensitizedCost_apply] at hcost
  dsimp only at hcost
  have hmul : Q * ∫ t in t₀..tf, w t * (lamTQ t) ^ 2 ≤
      Q * ∫ t in t₀..tf, w t * (lamT0 t) ^ 2 := by
    have hrewQ : (∫ t in t₀..tf, w t * Q * (lamTQ t) ^ 2) =
        Q * ∫ t in t₀..tf, w t * (lamTQ t) ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      ring
    have hrew0 : (∫ t in t₀..tf, w t * Q * (lamT0 t) ^ 2) =
        Q * ∫ t in t₀..tf, w t * (lamT0 t) ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      ring
    linarith
  exact le_of_mul_le_mul_left hmul hQ

/-- **Strict final-mass decrease when the sensitive fuel-optimal trajectory is unique.** If
`(m_0, \lambda_{T,0})` uniquely minimizes `fuelOptimalCost · t_f` over `S` and
`(m_Q, \lambda_{T,Q}) \in S` achieves strictly lower weighted desensitized cost than
`(m_0, \lambda_{T,0})`, then `m_Q(t_f) < m_0(t_f)`. -/
theorem finalMass_desensitized_lt_sensitive_of_pos_penalty
    {S : Set ((ℝ → ℝ) × (ℝ → ℝ))}
    {w : ℝ → ℝ} {Q t₀ tf : ℝ}
    {mQ lamTQ m0 lamT0 : ℝ → ℝ}
    (hmQ : (mQ, lamTQ) ∈ S)
    (hmin0 : ∀ p ∈ S, fuelOptimalCost m0 tf ≤ fuelOptimalCost p.1 tf)
    (huniq0 : ∀ p ∈ S, fuelOptimalCost p.1 tf ≤ fuelOptimalCost m0 tf → p = (m0, lamT0))
    (hstrict : weightedDesensitizedCost w Q mQ lamTQ t₀ tf <
      weightedDesensitizedCost w Q m0 lamT0 t₀ tf) :
    mQ tf < m0 tf := by
  have hle : mQ tf ≤ m0 tf := by
    have h := hmin0 (mQ, lamTQ) hmQ
    rw [fuelOptimalCost_apply, fuelOptimalCost_apply] at h
    dsimp only at h
    linarith
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hp : (mQ, lamTQ) = (m0, lamT0) := by
    refine huniq0 (mQ, lamTQ) hmQ ?_
    rw [fuelOptimalCost_apply, fuelOptimalCost_apply]
    dsimp only
    rw [heq]
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
  exact lt_irrefl _ hstrict

/-- **Strict final-mass decrease when desensitization shifts the terminal mass.** If
`(m_0, \lambda_{T,0})` minimizes `fuelOptimalCost · t_f` over `S` and `(m_Q, \lambda_{T,Q}) \in S`
has `m_Q(t_f) ≠ m_0(t_f)`, then `m_Q(t_f) < m_0(t_f)`. -/
theorem finalMass_desensitized_lt_sensitive_of_ne
    {S : Set ((ℝ → ℝ) × (ℝ → ℝ))}
    {tf : ℝ} {mQ lamTQ m0 : ℝ → ℝ}
    (hmQ : (mQ, lamTQ) ∈ S)
    (hmin0 : ∀ p ∈ S, fuelOptimalCost m0 tf ≤ fuelOptimalCost p.1 tf)
    (hne : mQ tf ≠ m0 tf) :
    mQ tf < m0 tf := by
  have hle : mQ tf ≤ m0 tf := by
    have h := hmin0 (mQ, lamTQ) hmQ
    rw [fuelOptimalCost_apply, fuelOptimalCost_apply] at h
    dsimp only at h
    linarith
  exact lt_of_le_of_ne hle hne

/-- **Outside-window costate penalty comparison.** For `0 < Q`, if `(m_{\mathrm{full}},
\lambda_{T,\mathrm{full}}) \in S` minimizes `fullDesensitizedCost Q` over `S` and
`(m_{\mathrm{TT}}, \lambda_{T,\mathrm{TT}}) \in S` minimizes `timeTriggeredDesensitizedCost`
over `S` (with integrable squared costates), then the outside-window penalty
`(1 - \mu_1\mu_2)\lambda_T^2` of the full-horizon minimizer is at most that of the time-triggered
minimizer. -/
theorem outside_window_penalty_full_le_timeTriggered
    {S : Set ((ℝ → ℝ) × (ℝ → ℝ))}
    {t₁ t₂ ρ Q t₀ tf : ℝ} (hQ : 0 < Q)
    {m_full lamT_full m_TT lamT_TT : ℝ → ℝ}
    (hm_full : (m_full, lamT_full) ∈ S)
    (hm_TT : (m_TT, lamT_TT) ∈ S)
    (hmin_full : ∀ p ∈ S,
      fullDesensitizedCost Q m_full lamT_full t₀ tf ≤
        fullDesensitizedCost Q p.1 p.2 t₀ tf)
    (hmin_TT : ∀ p ∈ S,
      timeTriggeredDesensitizedCost t₁ t₂ ρ Q m_TT lamT_TT t₀ tf ≤
        timeTriggeredDesensitizedCost t₁ t₂ ρ Q p.1 p.2 t₀ tf)
    (hint_full : IntervalIntegrable (fun t ↦ (lamT_full t) ^ 2) volume t₀ tf)
    (hint_TT : IntervalIntegrable (fun t ↦ (lamT_TT t) ^ 2) volume t₀ tf) :
    (∫ t in t₀..tf, (1 - windowTrigger t t₁ t₂ ρ) * (lamT_full t) ^ 2) ≤
      (∫ t in t₀..tf, (1 - windowTrigger t t₁ t₂ ρ) * (lamT_TT t) ^ 2) := by
  have h1 := hmin_full (m_TT, lamT_TT) hm_TT
  have h2 := hmin_TT (m_full, lamT_full) hm_full
  rw [fullDesensitizedCost_apply, fullDesensitizedCost_apply] at h1
  rw [timeTriggeredDesensitizedCost_apply, timeTriggeredDesensitizedCost_apply] at h2
  dsimp only at h1 h2
  have hcont : ContinuousOn (fun t ↦ windowTrigger t t₁ t₂ ρ) (Set.uIcc t₀ tf) :=
    (continuous_windowTrigger t₁ t₂ ρ).continuousOn
  have hw_full : IntervalIntegrable
      (fun t ↦ windowTrigger t t₁ t₂ ρ * (lamT_full t) ^ 2) volume t₀ tf :=
    hint_full.continuousOn_mul hcont
  have hw_TT : IntervalIntegrable
      (fun t ↦ windowTrigger t t₁ t₂ ρ * (lamT_TT t) ^ 2) volume t₀ tf :=
    hint_TT.continuousOn_mul hcont
  have hsub_full : (∫ t in t₀..tf, (1 - windowTrigger t t₁ t₂ ρ) * (lamT_full t) ^ 2) =
      (∫ t in t₀..tf, (lamT_full t) ^ 2) -
        (∫ t in t₀..tf, windowTrigger t t₁ t₂ ρ * (lamT_full t) ^ 2) := by
    rw [← intervalIntegral.integral_sub hint_full hw_full]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    ring
  have hsub_TT : (∫ t in t₀..tf, (1 - windowTrigger t t₁ t₂ ρ) * (lamT_TT t) ^ 2) =
      (∫ t in t₀..tf, (lamT_TT t) ^ 2) -
        (∫ t in t₀..tf, windowTrigger t t₁ t₂ ρ * (lamT_TT t) ^ 2) := by
    rw [← intervalIntegral.integral_sub hint_TT hw_TT]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    ring
  have hfactor : ∀ g : ℝ → ℝ,
      (∫ t in t₀..tf, Q * g t) = Q * ∫ t in t₀..tf, g t :=
    fun g ↦ intervalIntegral.integral_const_mul Q g
  have hmul : Q * (∫ t in t₀..tf, (1 - windowTrigger t t₁ t₂ ρ) * (lamT_full t) ^ 2) ≤
      Q * (∫ t in t₀..tf, (1 - windowTrigger t t₁ t₂ ρ) * (lamT_TT t) ^ 2) := by
    rw [hsub_full, hsub_TT]
    have hf1 : (∫ t in t₀..tf, Q * (lamT_full t) ^ 2) =
        Q * ∫ t in t₀..tf, (lamT_full t) ^ 2 := hfactor _
    have hf2 : (∫ t in t₀..tf, Q * (lamT_TT t) ^ 2) =
        Q * ∫ t in t₀..tf, (lamT_TT t) ^ 2 := hfactor _
    have hw1 : (∫ t in t₀..tf, windowTrigger t t₁ t₂ ρ * Q * (lamT_full t) ^ 2) =
        Q * ∫ t in t₀..tf, windowTrigger t t₁ t₂ ρ * (lamT_full t) ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun t _ ↦ by ring
    have hw2 : (∫ t in t₀..tf, windowTrigger t t₁ t₂ ρ * Q * (lamT_TT t) ^ 2) =
        Q * ∫ t in t₀..tf, windowTrigger t t₁ t₂ ρ * (lamT_TT t) ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun t _ ↦ by ring
    linarith
  exact le_of_mul_le_mul_left hmul hQ

/-- **Final-mass difference bound between time-triggered and full-horizon minimizers.** If
`(m_{\mathrm{TT}}, \lambda_{T,\mathrm{TT}})` minimizes `timeTriggeredDesensitizedCost` over `S` and
`(m_{\mathrm{full}}, \lambda_{T,\mathrm{full}}) \in S`, then
`Q (\int w\,\lambda_{T,\mathrm{TT}}^2 - \int w\,\lambda_{T,\mathrm{full}}^2) ≤
m_{\mathrm{TT}}(t_f) - m_{\mathrm{full}}(t_f)`. -/
theorem finalMass_timeTriggered_sub_full_ge
    {S : Set ((ℝ → ℝ) × (ℝ → ℝ))}
    {t₁ t₂ ρ Q t₀ tf : ℝ}
    {m_full lamT_full m_TT lamT_TT : ℝ → ℝ}
    (hm_full : (m_full, lamT_full) ∈ S)
    (hmin_TT : ∀ p ∈ S,
      timeTriggeredDesensitizedCost t₁ t₂ ρ Q m_TT lamT_TT t₀ tf ≤
        timeTriggeredDesensitizedCost t₁ t₂ ρ Q p.1 p.2 t₀ tf) :
    Q * ((∫ t in t₀..tf, windowTrigger t t₁ t₂ ρ * (lamT_TT t) ^ 2) -
        (∫ t in t₀..tf, windowTrigger t t₁ t₂ ρ * (lamT_full t) ^ 2)) ≤
      m_TT tf - m_full tf := by
  have hcost := hmin_TT (m_full, lamT_full) hm_full
  rw [timeTriggeredDesensitizedCost_apply, timeTriggeredDesensitizedCost_apply] at hcost
  dsimp only at hcost
  have hw1 : (∫ t in t₀..tf, windowTrigger t t₁ t₂ ρ * Q * (lamT_TT t) ^ 2) =
      Q * ∫ t in t₀..tf, windowTrigger t t₁ t₂ ρ * (lamT_TT t) ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  have hw2 : (∫ t in t₀..tf, windowTrigger t t₁ t₂ ρ * Q * (lamT_full t) ^ 2) =
      Q * ∫ t in t₀..tf, windowTrigger t t₁ t₂ ρ * (lamT_full t) ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  linarith

/-- **Final-mass improvement of time-triggered over full-horizon desensitization.** For `0 ≤ Q`, if
`(m_{\mathrm{TT}}, \lambda_{T,\mathrm{TT}})` minimizes `timeTriggeredDesensitizedCost` over `S`
(`(m_{\mathrm{full}}, \lambda_{T,\mathrm{full}}) \in S`) and the window costate penalty of
`\lambda_{T,\mathrm{full}}` is at most that of `\lambda_{T,\mathrm{TT}}`, then
`m_{\mathrm{full}}(t_f) ≤ m_{\mathrm{TT}}(t_f)`. -/
theorem finalMass_timeTriggered_ge_full_of_window_penalty_le
    {S : Set ((ℝ → ℝ) × (ℝ → ℝ))}
    {t₁ t₂ ρ Q t₀ tf : ℝ} (hQ : 0 ≤ Q)
    {m_full lamT_full m_TT lamT_TT : ℝ → ℝ}
    (hm_full : (m_full, lamT_full) ∈ S)
    (hmin_TT : ∀ p ∈ S,
      timeTriggeredDesensitizedCost t₁ t₂ ρ Q m_TT lamT_TT t₀ tf ≤
        timeTriggeredDesensitizedCost t₁ t₂ ρ Q p.1 p.2 t₀ tf)
    (hpen : (∫ t in t₀..tf, windowTrigger t t₁ t₂ ρ * (lamT_full t) ^ 2) ≤
      (∫ t in t₀..tf, windowTrigger t t₁ t₂ ρ * (lamT_TT t) ^ 2)) :
    m_full tf ≤ m_TT tf := by
  have hsub := finalMass_timeTriggered_sub_full_ge hm_full hmin_TT
  have hnonneg : 0 ≤ Q * ((∫ t in t₀..tf, windowTrigger t t₁ t₂ ρ * (lamT_TT t) ^ 2) -
      (∫ t in t₀..tf, windowTrigger t t₁ t₂ ρ * (lamT_full t) ^ 2)) :=
    mul_nonneg hQ (sub_nonneg.mpr hpen)
  linarith

end VariationalTradeoffs

/-! ### 4. Modified direct-optimization boundary residual -/

section DirectRdfResidual

/-- Modified boundary residual `\Psi = [(x(t_f) - x_T)^\top, \lambda_T(t_f)]^\top` for the
direct-optimization RDF formulation. -/
def directRdfResidual
    (xT : EuclideanSpace ℝ (Fin 6)) (x : ℝ → EuclideanSpace ℝ (Fin 6))
    (lamT : ℝ → ℝ) (tf : ℝ) : EuclideanSpace ℝ (Fin 6) × ℝ :=
  (x tf - xT, lamT tf)

/-- Definitional unfolding of `directRdfResidual`. -/
lemma directRdfResidual_def
    (xT : EuclideanSpace ℝ (Fin 6)) (x : ℝ → EuclideanSpace ℝ (Fin 6))
    (lamT : ℝ → ℝ) (tf : ℝ) :
    directRdfResidual xT x lamT tf = (x tf - xT, lamT tf) := rfl

/-- Pointwise evaluation of `directRdfResidual`. -/
@[simp, grind =]
lemma directRdfResidual_apply
    (xT : EuclideanSpace ℝ (Fin 6)) (x : ℝ → EuclideanSpace ℝ (Fin 6))
    (lamT : ℝ → ℝ) (tf : ℝ) :
    directRdfResidual xT x lamT tf = (x tf - xT, lamT tf) := rfl

/-- Vanishing of `directRdfResidual` characterizes the fixed terminal state `x(t_f) = x_T`
together with the terminal thrust costate condition `\lambda_T(t_f) = 0`. -/
theorem directRdfResidual_eq_zero_iff
    (xT : EuclideanSpace ℝ (Fin 6)) (x : ℝ → EuclideanSpace ℝ (Fin 6))
    (lamT : ℝ → ℝ) (tf : ℝ) :
    directRdfResidual xT x lamT tf = 0 ↔ x tf = xT ∧ lamT tf = 0 := by
  rw [directRdfResidual_apply, Prod.mk_eq_zero, sub_eq_zero]

end DirectRdfResidual

/-! ### 5. Concrete non-degenerate intended-domain witnesses -/

section Witnesses

private noncomputable def witnessActiveBurnCostate (t : ℝ) : ℝ :=
  if t ≤ 1 then Real.log (3 - t) - Real.log 2 + (t - 1) / 4 else 0

private lemma isPiecewiseC1On_witnessActiveBurnCostate :
    TauCeti.IsPiecewiseC1On witnessActiveBurnCostate 0 2 := by
  have h1 : ContDiffOn ℝ 1 (fun t : ℝ ↦ Real.log (3 - t) - Real.log 2 + (t - 1) / 4)
      (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    intro t ht
    have h3t : (3 : ℝ) - t ≠ 0 := by linarith [ht.2]
    exact (((((contDiffAt_const.sub contDiffAt_id).log h3t).sub contDiffAt_const).add
      ((contDiffAt_id.sub contDiffAt_const).div_const 4))).contDiffWithinAt
  have h2 : ContDiffOn ℝ 1 (fun _ : ℝ ↦ (0 : ℝ)) (Set.uIcc 1 2) := contDiffOn_const
  have hmatch : Real.log (3 - (1 : ℝ)) - Real.log 2 + ((1 : ℝ) - 1) / 4 = 0 := by norm_num
  exact (TauCeti.IsPiecewiseC1On.of_contDiffOn h1).if_le
    (TauCeti.IsPiecewiseC1On.of_contDiffOn h2) zero_le_one (by norm_num) hmatch

/-- **Concrete active-burn thrust costate witness.** On `[0, 2]` with exhaust velocity `c = 4`,
unit costate weights `K_{vr} = K_{vt} = K_{vn} = K_m = 1`, active burn `\delta = 1` on `[0, 1]`
and coast `\delta = 0` on `(1, 2]`, the closed-form costate
`\lambda_T(t) = \mathbf{1}_{t \le 1}(\ln(3 - t) - \ln 2 + (t - 1)/4)` is an exact piecewise-`C¹`
solution of the thrust costate ODE (`IsThrustCostateSolution`) with `\lambda_T(2) = 0` and
`\lambda_T(t) > 0` throughout `[0, 1)`. -/
theorem thrustCostate_activeBurn_witness :
    let m : ℝ → ℝ := fun t ↦ if t ≤ 1 then 3 - t else 2
    let δ : ℝ → ℝ := fun t ↦ if t ≤ 1 then 1 else 0
    let uHat : ℝ → EuclideanSpace ℝ (Fin 3) := fun _ ↦ WithLp.toLp 2 ![1, 0, 0]
    let lamT : ℝ → ℝ := fun t ↦
      if t ≤ 1 then Real.log (3 - t) - Real.log 2 + (t - 1) / 4 else 0
    IsThrustCostateSolution 1 1 1 1 4 0 2 m δ lamT uHat ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, δ t = 1) ∧
      (∀ t ∈ Set.Ioc (1 : ℝ) 2, δ t = 0) ∧
      lamT 2 = 0 ∧
      (∀ t ∈ Set.Ico (0 : ℝ) 1, 0 < lamT t) := by
  intro m δ uHat lamT
  change IsThrustCostateSolution 1 1 1 1 4 0 2 m δ witnessActiveBurnCostate uHat ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, δ t = 1) ∧
    (∀ t ∈ Set.Ioc (1 : ℝ) 2, δ t = 0) ∧
    witnessActiveBurnCostate 2 = 0 ∧
    (∀ t ∈ Set.Ico (0 : ℝ) 1, 0 < witnessActiveBurnCostate t)
  refine ⟨isThrustCostateSolution_iff.mpr
      ⟨isPiecewiseC1On_witnessActiveBurnCostate, ⟨{1}, fun t ht ↦ ?_⟩, ?_⟩,
    fun t ht ↦ ite_eq_left ht.2, fun t ht ↦ ite_eq_right (not_le.mpr ht.1), ?_, fun t ht ↦ ?_⟩
  · have hne : t ≠ 1 := fun h ↦ ht.2 (Finset.mem_coe.mpr (Finset.mem_singleton.mpr h))
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h3t : 3 - t ≠ 0 := by linarith
      have hlog : HasDerivAt (fun s : ℝ ↦ Real.log (3 - s)) (-(3 - t)⁻¹) t := by
        refine (((hasDerivAt_id t).const_sub 3).log h3t).congr_deriv ?_
        dsimp only [id_eq]
        ring
      have hlin : HasDerivAt (fun s : ℝ ↦ (s - 1) / 4) (1 / 4) t := by
        simpa using ((hasDerivAt_id t).sub_const 1).div_const 4
      have harc1 : HasDerivAt
          (fun s : ℝ ↦ Real.log (3 - s) - Real.log 2 + (s - 1) / 4)
          (thrustCostateRhs 1 1 1 1 4 (m t) (δ t) (uHat t)) t := by
        refine ((hlog.sub_const (Real.log 2)).add hlin).congr_deriv ?_
        rw [thrustCostateRhs_apply]
        simp only [m, δ, uHat, hlt.le, ↓reduceIte, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        field_simp
        ring
      refine harc1.congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hlt] with s hs
      simp [witnessActiveBurnCostate, hs.le]
    · have hnot : ¬ t ≤ 1 := not_le.mpr hgt
      have harc2 : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ))
          (thrustCostateRhs 1 1 1 1 4 (m t) (δ t) (uHat t)) t := by
        rw [thrustCostateRhs_apply]
        simp only [δ, hnot, ↓reduceIte, zero_div, neg_zero, zero_mul]
        exact hasDerivAt_const t (0 : ℝ)
      refine harc2.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hgt] with s hs
      simp [witnessActiveBurnCostate, not_le.mpr hs]
  · simp [witnessActiveBurnCostate]
  · simp [witnessActiveBurnCostate]
  · rw [witnessActiveBurnCostate, ite_eq_left ht.2.le]
    have h3t_pos : 0 < 3 - t := by linarith [ht.2]
    have h1t_pos : 0 < 1 - t := sub_pos.mpr ht.2
    have hx_ne : -(1 - t) / (3 - t) ≠ 0 := div_ne_zero (neg_ne_zero.mpr h1t_pos.ne') h3t_pos.ne'
    have hexp := Real.add_one_lt_exp hx_ne
    have hadd_eq : -(1 - t) / (3 - t) + 1 = 2 / (3 - t) := by
      field_simp
      ring
    rw [hadd_eq] at hexp
    have hlog := Real.log_lt_log (by positivity) hexp
    rw [Real.log_exp, Real.log_div (by norm_num) h3t_pos.ne', neg_div] at hlog
    have hinv : (1 - t) / 4 < (1 - t) / (3 - t) := by
      refine div_lt_div_of_pos_left h1t_pos h3t_pos ?_
      linarith [ht.1]
    have hneg : (t - 1) / 4 = -((1 - t) / 4) := by ring
    rw [hneg]
    linarith

private noncomputable def witnessTTCostate (t : ℝ) : ℝ :=
  if t ≤ 1 / 2 then 1 - 2 * t else 0

private noncomputable def witnessWindowBump (t : ℝ) : ℝ :=
  if t ≤ 1 then 0 else if t ≤ 2 then (t - 1) * (2 - t) else 0

private lemma isPiecewiseC1On_witnessTTCostate :
    TauCeti.IsPiecewiseC1On witnessTTCostate 0 3 := by
  have h1 : ContDiffOn ℝ 1 (fun t : ℝ ↦ 1 - 2 * t) (Set.uIcc 0 (1 / 2)) :=
    contDiffOn_const.sub (contDiffOn_const.mul contDiffOn_id)
  have h2 : ContDiffOn ℝ 1 (fun _ : ℝ ↦ (0 : ℝ)) (Set.uIcc (1 / 2) 3) := contDiffOn_const
  exact (TauCeti.IsPiecewiseC1On.of_contDiffOn h1).if_le
    (TauCeti.IsPiecewiseC1On.of_contDiffOn h2) (by norm_num) (by norm_num) (by norm_num)

private lemma isPiecewiseC1On_witnessWindowBump :
    TauCeti.IsPiecewiseC1On witnessWindowBump 0 3 := by
  have h1 : ContDiffOn ℝ 1 (fun _ : ℝ ↦ (0 : ℝ)) (Set.uIcc 0 1) := contDiffOn_const
  have h2 : ContDiffOn ℝ 1 (fun t : ℝ ↦ (t - 1) * (2 - t)) (Set.uIcc 1 2) :=
    (contDiffOn_id.sub contDiffOn_const).mul (contDiffOn_const.sub contDiffOn_id)
  have h3 : ContDiffOn ℝ 1 (fun _ : ℝ ↦ (0 : ℝ)) (Set.uIcc 2 3) := contDiffOn_const
  have h23 : TauCeti.IsPiecewiseC1On
      (fun t : ℝ ↦ if t ≤ 2 then (t - 1) * (2 - t) else 0) 1 3 :=
    (TauCeti.IsPiecewiseC1On.of_contDiffOn h2).if_le
      (TauCeti.IsPiecewiseC1On.of_contDiffOn h3) (by norm_num) (by norm_num) (by norm_num)
  exact (TauCeti.IsPiecewiseC1On.of_contDiffOn h1).if_le h23 zero_le_one (by norm_num)
    (by norm_num)

private lemma onTrigger_le_exp_two_mul (y : ℝ) :
    onTrigger y 0 1 ≤ Real.exp (2 * y) := by
  rw [onTrigger_apply, sub_zero, div_one]
  have hexp_pos : 0 < Real.exp y := Real.exp_pos y
  have hexp_neg : 0 < Real.exp (-y) := Real.exp_pos (-y)
  have h1 : (1 + Real.tanh y) / 2 = Real.exp y / (Real.exp y + Real.exp (-y)) := by
    rw [Real.tanh_eq]
    field_simp
    ring
  have h2 : Real.exp y / (Real.exp y + Real.exp (-y)) ≤ Real.exp y / Real.exp (-y) :=
    div_le_div_of_nonneg_left hexp_pos.le hexp_neg (by linarith)
  have h3 : Real.exp y / Real.exp (-y) = Real.exp (2 * y) := by
    rw [← Real.exp_sub]
    congr 1
    ring
  linarith

private lemma tanh_nonneg_of_nonneg' {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.tanh x := by
  rw [Real.tanh_eq]
  exact div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith)))
    (add_pos (Real.exp_pos x) (Real.exp_pos (-x))).le

private lemma tanh_nonpos_of_nonpos' {x : ℝ} (hx : x ≤ 0) : Real.tanh x ≤ 0 := by
  rw [Real.tanh_eq]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (Real.exp_le_exp.mpr (by linarith)))
    (add_pos (Real.exp_pos x) (Real.exp_pos (-x))).le

/-- **Concrete time-triggered vs. full-horizon desensitization witness.** On `[0, 3]` with
time-trigger window `[1, 2]`, smoothing `\rho = 1/20`, and penalty weight `Q = 1`, there exists
an explicit 2-trajectory admissible family `S = {(m_{\mathrm{full}}, \lambda_{T,\mathrm{full}}),
(m_{\mathrm{TT}}, \lambda_{T,\mathrm{TT}})}` of piecewise-`C¹` trajectories vanishing at `t_f = 3`
such that:
- `(m_{\mathrm{full}}, \lambda_{T,\mathrm{full}})` strictly minimizes `fullDesensitizedCost` on `S`,
- `(m_{\mathrm{TT}}, \lambda_{T,\mathrm{TT}})` strictly minimizes `timeTriggeredDesensitizedCost`
  on `S`,
- both trajectories achieve the exact same window costate penalty
  `\int_0^3 w(t)\,\lambda_T(t)^2\,dt`, and
- `m_{\mathrm{TT}}(3) > m_{\mathrm{full}}(3)` strictly. -/
theorem desensitization_tradeoff_witness :
    let t₀ : ℝ := 0
    let t₁ : ℝ := 1
    let t₂ : ℝ := 2
    let tf : ℝ := 3
    let ρ : ℝ := 1 / 20
    let Q : ℝ := 1
    let w : ℝ → ℝ := fun t ↦ windowTrigger t t₁ t₂ ρ
    let v : ℝ → ℝ := fun t ↦ if t ≤ 1 / 2 then 1 - 2 * t else 0
    let φ : ℝ → ℝ := fun t ↦ if t ≤ 1 then 0 else if t ≤ 2 then (t - 1) * (2 - t) else 0
    let Iw : ℝ := ∫ t in t₀..tf, w t * (φ t) ^ 2
    let Jw : ℝ := ∫ t in t₀..tf, w t * (v t) ^ 2
    let m_full : ℝ → ℝ := fun t ↦ 3 - t / 3
    let lamT_full : ℝ → ℝ := fun t ↦ Real.sqrt (Jw / Iw) * φ t
    let m_TT : ℝ → ℝ := fun t ↦ 3 - (3 / 10) * t
    let lamT_TT : ℝ → ℝ := v
    let S : Set ((ℝ → ℝ) × (ℝ → ℝ)) := {(m_full, lamT_full), (m_TT, lamT_TT)}
    TauCeti.IsPiecewiseC1On lamT_full t₀ tf ∧
      TauCeti.IsPiecewiseC1On lamT_TT t₀ tf ∧
      lamT_full tf = 0 ∧
      lamT_TT tf = 0 ∧
      (∀ p ∈ S,
        fullDesensitizedCost Q m_full lamT_full t₀ tf ≤
          fullDesensitizedCost Q p.1 p.2 t₀ tf) ∧
      (∀ p ∈ S,
        timeTriggeredDesensitizedCost t₁ t₂ ρ Q m_TT lamT_TT t₀ tf ≤
          timeTriggeredDesensitizedCost t₁ t₂ ρ Q p.1 p.2 t₀ tf) ∧
      (∫ t in t₀..tf, w t * (lamT_TT t) ^ 2) =
        (∫ t in t₀..tf, w t * (lamT_full t) ^ 2) ∧
      m_full tf < m_TT tf := by
  intro t₀ t₁ t₂ tf ρ Q w v φ Iw Jw m_full lamT_full m_TT lamT_TT S
  change TauCeti.IsPiecewiseC1On (fun t ↦ Real.sqrt (Jw / Iw) * witnessWindowBump t) 0 3 ∧
    TauCeti.IsPiecewiseC1On witnessTTCostate 0 3 ∧
    Real.sqrt (Jw / Iw) * witnessWindowBump 3 = 0 ∧
    witnessTTCostate 3 = 0 ∧
    (∀ p ∈ ({(m_full, fun t ↦ Real.sqrt (Jw / Iw) * witnessWindowBump t),
        (m_TT, witnessTTCostate)} : Set ((ℝ → ℝ) × (ℝ → ℝ))),
      fullDesensitizedCost Q m_full (fun t ↦ Real.sqrt (Jw / Iw) * witnessWindowBump t) 0 3 ≤
        fullDesensitizedCost Q p.1 p.2 0 3) ∧
    (∀ p ∈ ({(m_full, fun t ↦ Real.sqrt (Jw / Iw) * witnessWindowBump t),
        (m_TT, witnessTTCostate)} : Set ((ℝ → ℝ) × (ℝ → ℝ))),
      timeTriggeredDesensitizedCost 1 2 (1 / 20) Q m_TT witnessTTCostate 0 3 ≤
        timeTriggeredDesensitizedCost 1 2 (1 / 20) Q p.1 p.2 0 3) ∧
    (∫ t in (0 : ℝ)..3, windowTrigger t 1 2 (1 / 20) * (witnessTTCostate t) ^ 2) =
      (∫ t in (0 : ℝ)..3,
        windowTrigger t 1 2 (1 / 20) * (Real.sqrt (Jw / Iw) * witnessWindowBump t) ^ 2) ∧
    m_full 3 < m_TT 3
  have hv_cont : ContinuousOn witnessTTCostate (Set.uIcc 0 3) :=
    isPiecewiseC1On_witnessTTCostate.continuousOn
  have hφ_cont : ContinuousOn witnessWindowBump (Set.uIcc 0 3) :=
    isPiecewiseC1On_witnessWindowBump.continuousOn
  have hw_cont : ContinuousOn (fun t ↦ windowTrigger t 1 2 (1 / 20)) (Set.uIcc 0 3) :=
    (continuous_windowTrigger 1 2 (1 / 20)).continuousOn
  have hv_sq_int : (∫ t in (0 : ℝ)..3, (witnessTTCostate t) ^ 2) = 1 / 6 := by
    have hsplit : (∫ t in (0 : ℝ)..3, (witnessTTCostate t) ^ 2) =
        (∫ t in (0 : ℝ)..(1 / 2), (witnessTTCostate t) ^ 2) +
          (∫ t in (1 / 2)..3, (witnessTTCostate t) ^ 2) :=
      (intervalIntegral.integral_add_adjacent_intervals
        ((hv_cont.pow 2).mono (Set.uIcc_subset_uIcc (by norm_num) (by norm_num))).intervalIntegrable
        ((hv_cont.pow 2).mono
          (Set.uIcc_subset_uIcc (by norm_num) (by norm_num))).intervalIntegrable).symm
    have hint1 : (∫ t in (0 : ℝ)..(1 / 2), (witnessTTCostate t) ^ 2) = 1 / 6 := by
      have hcongr : (∫ t in (0 : ℝ)..(1 / 2), (witnessTTCostate t) ^ 2) =
          ∫ t in (0 : ℝ)..(1 / 2), (1 - 2 * t) ^ 2 :=
        intervalIntegral.integral_congr fun t ht ↦ by
          rw [Set.uIcc_of_le (by norm_num)] at ht
          dsimp only [witnessTTCostate]
          rw [ite_eq_left ht.2]
      rw [hcongr]
      have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (1 / 2),
          HasDerivAt (fun s : ℝ ↦ -(1 - 2 * s) ^ 3 / 6) ((1 - 2 * t) ^ 2) t := fun t _ ↦ by
        have hlin : HasDerivAt (fun s : ℝ ↦ 1 - 2 * s) (-2) t :=
          ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).const_mul 2)).congr_of_eventuallyEq
            (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by ring)
        exact ((hlin.pow 3).neg.div_const 6).congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((continuous_const.sub (continuous_const.mul
          continuous_id)).pow 2).continuousOn.intervalIntegrable]
      norm_num
    have hint2 : (∫ t in (1 / 2 : ℝ)..3, (witnessTTCostate t) ^ 2) = 0 := by
      have hcongr : (∫ t in (1 / 2 : ℝ)..3, (witnessTTCostate t) ^ 2) =
          ∫ _ in (1 / 2 : ℝ)..3, (0 : ℝ) :=
        intervalIntegral.integral_congr fun t ht ↦ by
          rw [Set.uIcc_of_le (by norm_num)] at ht
          dsimp only [witnessTTCostate]
          rcases eq_or_lt_of_le ht.1 with rfl | hlt
          · split_ifs <;> norm_num
          · rw [ite_eq_right (not_le.mpr hlt)]
            norm_num
      rw [hcongr, intervalIntegral.integral_zero]
    rw [hsplit, hint1, hint2, add_zero]
  set P : ℝ := ∫ t in (0 : ℝ)..3, (witnessWindowBump t) ^ 2
  have hP_pos : 0 < P := by
    refine intervalIntegral.integral_pos (by norm_num)
      ((Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 3) ▸ hφ_cont).pow 2)
      (fun t _ ↦ sq_nonneg _) ⟨3 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    dsimp only [witnessWindowBump]
    split_ifs <;> linarith
  have hIw_eq : Iw = ∫ t in (0 : ℝ)..3, windowTrigger t 1 2 (1 / 20) * (witnessWindowBump t) ^ 2 :=
    rfl
  have hJw_eq : Jw = ∫ t in (0 : ℝ)..3, windowTrigger t 1 2 (1 / 20) * (witnessTTCostate t) ^ 2 :=
    rfl
  have hIw_ge : (1 / 4) * P ≤ Iw := by
    rw [← intervalIntegral.integral_const_mul, hIw_eq]
    refine intervalIntegral.integral_mono_on (by norm_num)
      (continuousOn_const.mul (hφ_cont.pow 2)).intervalIntegrable
      (hw_cont.mul (hφ_cont.pow 2)).intervalIntegrable fun t _ ↦ ?_
    dsimp only [witnessWindowBump]
    split_ifs with hle1 hle2
    · simp
    · have hon : 1 / 2 ≤ onTrigger t 1 (1 / 20) := by
        rw [onTrigger_apply]
        have harg : 0 ≤ (t - 1) / (1 / 20) :=
          div_nonneg (sub_nonneg.mpr (lt_of_not_ge hle1).le) (by norm_num)
        linarith [tanh_nonneg_of_nonneg' harg]
      have hoff : 1 / 2 ≤ offTrigger t 2 (1 / 20) := by
        rw [offTrigger_apply]
        have harg : (t - 2) / (1 / 20) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle2) (by norm_num)
        linarith [tanh_nonpos_of_nonpos' harg]
      have hw_ge : 1 / 4 ≤ windowTrigger t 1 2 (1 / 20) := by
        rw [windowTrigger_def]
        nlinarith
      exact mul_le_mul_of_nonneg_right hw_ge (sq_nonneg _)
    · simp
  have hIw_pos : 0 < Iw := by linarith
  have hJw_nonneg : 0 ≤ Jw :=
    hJw_eq ▸ intervalIntegral.integral_nonneg (by norm_num) fun t _ ↦
      mul_nonneg (windowTrigger_pos t 1 2 (1 / 20)).le (sq_nonneg _)
  have hJw_le : Jw ≤ 1 / 120 := by
    have hmono : Jw ≤ ∫ t in (0 : ℝ)..3, (1 / 20 : ℝ) * (witnessTTCostate t) ^ 2 := by
      rw [hJw_eq]
      refine intervalIntegral.integral_mono_on (by norm_num)
        (hw_cont.mul (hv_cont.pow 2)).intervalIntegrable
        (continuousOn_const.mul (hv_cont.pow 2)).intervalIntegrable fun t _ ↦ ?_
      dsimp only [witnessTTCostate]
      split_ifs with hle
      · have hon_le : onTrigger t 1 (1 / 20) ≤ 1 / 20 := by
          have hy : onTrigger t 1 (1 / 20) = onTrigger ((t - 1) / (1 / 20)) 0 1 := by
            simp [onTrigger_apply]
          rw [hy]
          have hexp1 := onTrigger_le_exp_two_mul ((t - 1) / (1 / 20))
          have hexp2 : Real.exp (2 * ((t - 1) / (1 / 20))) ≤ Real.exp (-20) :=
            Real.exp_le_exp.mpr (by linarith)
          have hexp3 : Real.exp (-20) < 1 / 20 := by
            rw [Real.exp_neg, one_div]
            have h20 : (21 : ℝ) < Real.exp 20 := by
              linarith [Real.add_one_lt_exp (by norm_num : (20 : ℝ) ≠ 0)]
            exact inv_lt_of_inv_lt₀ (by norm_num) (by linarith)
          linarith
        have hoff_lt : offTrigger t 2 (1 / 20) < 1 := offTrigger_lt_one t 2 (1 / 20)
        have hon_pos : 0 < onTrigger t 1 (1 / 20) := onTrigger_pos t 1 (1 / 20)
        have hw_le : windowTrigger t 1 2 (1 / 20) ≤ 1 / 20 := by
          rw [windowTrigger_def]
          nlinarith
        exact mul_le_mul_of_nonneg_right hw_le (sq_nonneg _)
      · simp
    rw [intervalIntegral.integral_const_mul, hv_sq_int] at hmono
    linarith
  have hmatch_pen : (∫ t in (0 : ℝ)..3,
        windowTrigger t 1 2 (1 / 20) * (witnessTTCostate t) ^ 2) =
      (∫ t in (0 : ℝ)..3,
        windowTrigger t 1 2 (1 / 20) * (Real.sqrt (Jw / Iw) * witnessWindowBump t) ^ 2) := by
    have hcongr : (∫ t in (0 : ℝ)..3,
        windowTrigger t 1 2 (1 / 20) * (Real.sqrt (Jw / Iw) * witnessWindowBump t) ^ 2) =
        ∫ t in (0 : ℝ)..3,
          (Jw / Iw) * (windowTrigger t 1 2 (1 / 20) * (witnessWindowBump t) ^ 2) :=
      intervalIntegral.integral_congr fun t _ ↦ by
        rw [mul_pow, Real.sq_sqrt (div_nonneg hJw_nonneg hIw_pos.le)]
        ring
    rw [hcongr, intervalIntegral.integral_const_mul, ← hIw_eq, div_mul_cancel₀ _ hIw_pos.ne',
      ← hJw_eq]
  have hfull_sq_le : (∫ t in (0 : ℝ)..3,
      (Real.sqrt (Jw / Iw) * witnessWindowBump t) ^ 2) ≤ 1 / 30 := by
    have h1 : (∫ t in (0 : ℝ)..3, (Real.sqrt (Jw / Iw) * witnessWindowBump t) ^ 2) =
        ∫ t in (0 : ℝ)..3, (Jw / Iw) * (witnessWindowBump t) ^ 2 :=
      intervalIntegral.integral_congr fun t _ ↦ by
        rw [mul_pow, Real.sq_sqrt (div_nonneg hJw_nonneg hIw_pos.le)]
    rw [h1, intervalIntegral.integral_const_mul]
    have hdiv : Jw / Iw ≤ 1 / 30 / P := (div_le_div_iff₀ hIw_pos hP_pos).mpr (by nlinarith)
    exact (mul_le_mul_of_nonneg_right hdiv hP_pos.le).trans_eq (div_mul_cancel₀ _ hP_pos.ne')
  have hm_full_val : m_full 3 = 2 := by dsimp only [m_full]; norm_num
  have hm_TT_val : m_TT 3 = 21 / 10 := by dsimp only [m_TT]; norm_num
  refine ⟨isPiecewiseC1On_witnessWindowBump.const_smul (Real.sqrt (Jw / Iw)),
    isPiecewiseC1On_witnessTTCostate,
    by dsimp only [witnessWindowBump]; split_ifs <;> linarith,
    by dsimp only [witnessTTCostate]; split_ifs <;> linarith, ?_, ?_, hmatch_pen,
    by rw [hm_full_val, hm_TT_val]; norm_num⟩
  · intro p hp
    rcases hp with rfl | rfl
    · exact le_rfl
    · rw [fullDesensitizedCost_apply, fullDesensitizedCost_apply]
      dsimp only [Q]
      simp only [one_mul, hm_full_val, hm_TT_val]
      linarith
  · intro p hp
    rcases hp with rfl | rfl
    · rw [timeTriggeredDesensitizedCost_apply, timeTriggeredDesensitizedCost_apply]
      dsimp only [Q]
      simp only [hm_TT_val, hm_full_val]
      have hw1 : (∫ t in (0 : ℝ)..3,
          windowTrigger t 1 2 (1 / 20) * 1 * (witnessTTCostate t) ^ 2) =
          ∫ t in (0 : ℝ)..3, windowTrigger t 1 2 (1 / 20) * (witnessTTCostate t) ^ 2 :=
        intervalIntegral.integral_congr fun t _ ↦ by ring
      have hw2 : (∫ t in (0 : ℝ)..3,
          windowTrigger t 1 2 (1 / 20) * 1 *
            (Real.sqrt (Jw / Iw) * witnessWindowBump t) ^ 2) =
          ∫ t in (0 : ℝ)..3,
            windowTrigger t 1 2 (1 / 20) *
              (Real.sqrt (Jw / Iw) * witnessWindowBump t) ^ 2 :=
        intervalIntegral.integral_congr fun t _ ↦ by ring
      rw [hw1, hw2]
      linarith
    · exact le_rfl

end Witnesses

end Papers.arxiv_2409_03884
