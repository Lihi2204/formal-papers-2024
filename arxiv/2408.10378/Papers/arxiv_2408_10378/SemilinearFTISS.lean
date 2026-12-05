module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaorong Sun, Jun Zheng, Guchuan Zhu,
   "Finite-time input-to-state stability for infinite-dimensional systems", arXiv:2408.10378
   (v1), https://arxiv.org/abs/2408.10378. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Semigroups.Approximation
public import PaperLib.Analysis.Semigroups.CommutingPerturbation
public import PaperLib.Analysis.Semigroups.Duhamel
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Papers.arxiv_2408_10378.CompactSemigroup
public import Papers.arxiv_2408_10378.ControlSystem
public import TauCeti.Analysis.Semigroups.Generator.IteratedDomain

import TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjoint
import TauCeti.Analysis.InnerProductSpace.QuadraticForm.Bounds
import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank
import TauCeti.Analysis.Semigroups.Generation.Yosida.Basic
import TauCeti.Topology.Compactness.Normed
import TauCeti.Topology.UniformSpace.Ascoli

/-!
# Semilinear FTISS Theorem (`Theorem 2`) and Settling-Time Bound (`Remark 1`)

Formalizes Theorem 2 (`\label{th2}`) and Remark 1 (`\label{Rem-1}`) from Section 2.3 of Sun,
Zheng, and Zhu (`arXiv:2408.10378v1`) under standard Lean axioms, building on the positive-operator
and compact-semigroup mild existence theory in `CompactSemigroup`:

1. **Theorem 2 (`\label{th2}`), Remark 1 (`\label{Rem-1}`), and Yosida-regularized Dini**
   **dissipation**: rigorous justification of the Lyapunov Dini inequality via Yosida approximations
   `μ • R(μ, A)` under forward-complete mild flows (`IsMildFlow`) and along individual mild
   trajectories, proving that `V(x) = ⟨P x, x⟩` is an FTISS-LF and establishing FTISS and the sharp
   disturbance-free settling-time estimate.
2. **Formalization notes on Theorem 2**: explicit Lean counterexamples on genuine Hilbert and
   compact-semigroup spaces documenting the missing growth/boundedness condition in the Pazy
   Corollary 6.2.3 step (`(H4)` + `(H5)` alone allow finite-time blow-up `ẋ = -x + x²`), the need
   for bounded continuous controls (`BC(ℝ≥0; U)` per **(H1)** rather than `C(ℝ≥0; U)`), and the
   non-vacuity of `PA + A^* P` when `P ≠ I`.

## Main declarations

* `Papers.«arxiv-2408.10378».IsSemilinearStructuralBound`: structural inequality `\eqref{ro}` on
  `D(A)` (agreeing with `⟪(P A + A† P) x, x⟫` whenever `P x ∈ D(A†)` via
  `two_mul_inner_generator_eq_add_hilbertAdjoint`).
* `Papers.«arxiv-2408.10378».IsMildFlow`: mild-solution transition flow satisfying
  `IsFTISSLyapunovFunctionalWith` and `ControlFlow.IsFTISS` in
  `theorem2_isFTISS_of_structuralBound`.
* `Papers.«arxiv-2408.10378».remark1_settlingTime_le`: disturbance-free settling time bound
  (`Remark 1`, `\label{Rem-1}`).
* `Papers.«arxiv-2408.10378».finiteTimeBlowup_example_not_globalMildSolution`,
  `Papers.«arxiv-2408.10378».unboundedContinuousControl_counterexample_theorem2`,
  `Papers.«arxiv-2408.10378».noncommutingPositive_operator_counterexample_ro`: formalization-note
  witnesses.

## Source correspondence

Reference: `ftiss.tex`, Section 2.3 (`\label{4}`, lines 540–622).

* **Theorem 2** (`\label{th2}`, `\eqref{ro}`, `\eqref{mild-sol}`, lines 540–612):
  `IsSemilinearStructuralBound`, `isFTISSLyapunovFunctionalWith_of_structuralBound`,
  `theorem2_isFTISS_of_structuralBound`.
* **Remark 1** (`\label{Rem-1}`, lines 613–620): `remark1_settlingTime_le`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped NNReal InnerProductSpace BoundedContinuousFunction

namespace Papers.arxiv_2408_10378
/-! ### 4. Yosida-Regularized Dini Inequality (`Theorem 2` & `Remark 1`) -/

section StructuralBoundDef

variable {X U Uc : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Uc] [FunLike Uc ℝ≥0 U]

/-- Structural dissipativity inequality on `D(A)` for a positive bounded operator `P` and
nonlinearity `Ξ : ℝ → X → U → X`:
`2 ⟨P (A x), x⟩ + 2 ⟨Ξ(t, x, u(t)), P x⟩ ≤ -b ‖x‖^τ + c ‖x‖ ζ(‖u‖)`
for all `t > 0`, `x ∈ D(A)`, and `u : Uc`. Whenever `P x ∈ D(A†)`, `2 ⟨P (A x), x⟩` equals
`⟨(P A + A† P) x, x⟩` (`two_mul_inner_generator_eq_add_hilbertAdjoint`). -/
def IsSemilinearStructuralBound (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (P : X →L[ℝ] X) (Ξ : ℝ → X → U → X) (ζ : ℝ → ℝ) (b c τ : ℝ) : Prop :=
  ODE.IsClassK ζ ∧ 0 < b ∧ 0 < c ∧ τ ∈ Ioo (1 : ℝ) 2 ∧
    ∀ (t : ℝ), 0 < t → ∀ (x : X) (hx : x ∈ S.domain) (u : Uc),
      2 * ⟪P (S.generator ⟨x, S.generator_domain.symm ▸ hx⟩), x⟫_ℝ +
        2 * ⟪Ξ t x (u t.toNNReal), P x⟫_ℝ ≤
        -b * ‖x‖ ^ τ + c * ‖x‖ * ζ ‖u‖

/-- Definitional expansion of `IsSemilinearStructuralBound`. -/
theorem isSemilinearStructuralBound_def
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (P : X →L[ℝ] X) (Ξ : ℝ → X → U → X) (ζ : ℝ → ℝ) (b c τ : ℝ) :
    IsSemilinearStructuralBound (Uc := Uc) S P Ξ ζ b c τ =
      (ODE.IsClassK ζ ∧ 0 < b ∧ 0 < c ∧ τ ∈ Ioo (1 : ℝ) 2 ∧
        ∀ (t : ℝ), 0 < t → ∀ (x : X) (hx : x ∈ S.domain) (u : Uc),
          2 * ⟪P (S.generator ⟨x, S.generator_domain.symm ▸ hx⟩), x⟫_ℝ +
            2 * ⟪Ξ t x (u t.toNNReal), P x⟫_ℝ ≤
            -b * ‖x‖ ^ τ + c * ‖x‖ * ζ ‖u‖) := by rfl

/-- Unfolding equivalence for `IsSemilinearStructuralBound`. -/
@[simp, grind =]
theorem isSemilinearStructuralBound_iff
    {S : TauCeti.Semigroups.StronglyContinuousSemigroup X}
    {P : X →L[ℝ] X} {Ξ : ℝ → X → U → X} {ζ : ℝ → ℝ} {b c τ : ℝ} :
    IsSemilinearStructuralBound (Uc := Uc) S P Ξ ζ b c τ ↔
      ODE.IsClassK ζ ∧ 0 < b ∧ 0 < c ∧ τ ∈ Ioo (1 : ℝ) 2 ∧
        ∀ (t : ℝ), 0 < t → ∀ (x : X) (hx : x ∈ S.domain) (u : Uc),
          2 * ⟪P (S.generator ⟨x, S.generator_domain.symm ▸ hx⟩), x⟫_ℝ +
            2 * ⟪Ξ t x (u t.toNNReal), P x⟫_ℝ ≤
            -b * ‖x‖ ^ τ + c * ‖x‖ * ζ ‖u‖ := by rfl

end StructuralBoundDef

section YosidaDissipation

variable {X U Uc : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [TopologicalSpace U] [NormedAddCommGroup Uc] [FunLike Uc ℝ≥0 U]

/-- When `x ∈ S.domain` and `P x ∈ S.hilbertAdjoint.domain`, `2 ⟪P (A x), x⟫` equals
`⟪P (A x), x⟫ + ⟪A† (P x), x⟫ = ⟪P (A x) + A† (P x), x⟫`. -/
theorem two_mul_inner_generator_eq_add_hilbertAdjoint
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) {P : X →L[ℝ] X}
    (hP : IsPositiveOperator P) {x : X} (hx : x ∈ S.domain) (hPx : P x ∈ S.hilbertAdjoint.domain) :
    2 * ⟪P (S.generator ⟨x, S.generator_domain.symm ▸ hx⟩), x⟫_ℝ =
      ⟪P (S.generator ⟨x, S.generator_domain.symm ▸ hx⟩) +
        S.hilbertAdjoint.generator ⟨P x, S.hilbertAdjoint.generator_domain.symm ▸ hPx⟩, x⟫_ℝ := by
  let Ax : X := S.generator ⟨x, S.generator_domain.symm ▸ hx⟩
  have h1 : ⟪P Ax, x⟫_ℝ = ⟪Ax, P x⟫_ℝ := by
    calc ⟪P Ax, x⟫_ℝ = ⟪Ax, ContinuousLinearMap.adjoint P x⟫_ℝ :=
          (ContinuousLinearMap.adjoint_inner_right P Ax x).symm
      _ = ⟪Ax, P x⟫_ℝ := by rw [hP.1.adjoint_eq]
  have h2' : ⟪Ax, P x⟫_ℝ =
      ⟪S.hilbertAdjoint.generator ⟨P x, S.hilbertAdjoint.generator_domain.symm ▸ hPx⟩, x⟫_ℝ := by
    let gPx : X := S.hilbertAdjoint.generator ⟨P x, S.hilbertAdjoint.generator_domain.symm ▸ hPx⟩
    have h2 : ⟪Ax, P x⟫_ℝ = ⟪x, gPx⟫_ℝ := S.hilbertAdjoint_generator_inner hx hPx
    calc ⟪Ax, P x⟫_ℝ = ⟪x, gPx⟫_ℝ := h2
      _ = ⟪gPx, x⟫_ℝ := real_inner_comm gPx x
  change 2 * ⟪P Ax, x⟫_ℝ =
    ⟪P Ax + S.hilbertAdjoint.generator ⟨P x, S.hilbertAdjoint.generator_domain.symm ▸ hPx⟩, x⟫_ℝ
  rw [inner_add_left, h1, h2']
  ring

/-- **Yosida-regularized semilinear mild-solution quadratic identity**: if `x(t)` is a mild
solution of `ẋ(t) = A x(t) + f(t)` on `[0, ∞)` and `f` is continuous on `[0, ∞)`, then for every
resolvent point `μ > ω` of `S`, `R x(t) = μ R(μ, A) x(t)` is a classical solution whose quadratic
Lyapunov energy satisfies the integral identity. -/
theorem quadratic_sub_eq_intervalIntegral_yosida
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) {ω M : ℝ}
    (hb : S.HasGrowthBound ω M) {μ : ℝ} (hμ : ω < μ)
    {P : X →L[ℝ] X} (hP : IsPositiveOperator P)
    {f : ℝ → X} (hf : ContinuousOn f (Ici 0)) {x₀ : X} {x : ℝ → X}
    (hx : TauCeti.Semigroups.IsInhomogeneousMildSolution S.generator f x₀ x) :
    let R : X →L[ℝ] X := μ • S.resolvent hb μ hμ
    ∀ t : ℝ, 0 ≤ t →
      ⟪P (R (x t)), R (x t)⟫_ℝ - ⟪P (R x₀), R x₀⟫_ℝ =
        ∫ s in (0 : ℝ)..t, (2 * ⟪P (S.generator ⟨R (x s), S.generator_domain.symm ▸
          S.domain.smul_mem μ (S.resolvent_mem_domain hb μ hμ (x s))⟩), R (x s)⟫_ℝ +
          2 * ⟪R (f s), P (R (x s))⟫_ℝ) := by
  intro R t ht
  have hx_eq : ∀ s : ℝ, 0 ≤ s → x s = S.duhamel f x₀ s := fun s hs ↦ hx.eq_duhamel hs
  let Rf : ℝ → X := fun s ↦ R (f s)
  have hRf_cont : ContinuousOn Rf (Ici 0) := R.continuous.comp_continuousOn hf
  have hRx0_dom : R x₀ ∈ S.domain := S.domain.smul_mem μ (S.resolvent_mem_domain hb μ hμ x₀)
  have hRf_dom : ∃ g : ℝ → X, ContinuousOn g (Ici 0) ∧
      ∀ s : ℝ, 0 ≤ s → ∃ hs : Rf s ∈ S.domain,
        S.generator ⟨Rf s, S.generator_domain.symm ▸ hs⟩ = g s := by
    let B : X →L[ℝ] X := LinearPMap.yosidaApproximation S.generator μ
    refine ⟨fun s ↦ B (f s), B.continuous.comp_continuousOn hf, fun s _ ↦ ?_⟩
    have hmem : Rf s ∈ S.domain := S.domain.smul_mem μ (S.resolvent_mem_domain hb μ hμ (f s))
    refine ⟨hmem, ?_⟩
    have hμ_res : μ ∈ LinearPMap.resolventSet S.generator := S.mem_resolventSet_generator hb hμ
    have hres_eq : S.resolvent hb μ hμ = LinearPMap.resolvent S.generator μ := by
      rw [S.generator_resolvent_eq hb hμ]
    have hdom_eq : (⟨Rf s, S.generator_domain.symm ▸ hmem⟩ : S.generator.domain) =
        μ • ⟨LinearPMap.resolvent S.generator μ (f s),
          LinearPMap.resolvent_mem_domain hμ_res (f s)⟩ :=
      Subtype.ext (by simp [Rf, R, hres_eq])
    rw [hdom_eq, S.generator.map_smul]
    exact (LinearPMap.yosidaApproximation_apply_eq_smul_apply_resolvent hμ_res (f s)).symm
  have hclass := S.isInhomogeneousClassicalSolution_duhamel hRx0_dom hRf_cont hRf_dom
  have hR_comm : ∀ s : ℝ, R (S.realOperator s x₀) = S.realOperator s (R x₀) := fun s ↦ by
    have hμ_res : μ ∈ LinearPMap.resolventSet S.generator := S.mem_resolventSet_generator hb hμ
    have hcomm := S.commute_realOperator_resolvent hμ_res s
    have hres_eq : S.resolvent hb μ hμ = LinearPMap.resolvent S.generator μ := by
      rw [S.generator_resolvent_eq hb hμ]
    change (μ • S.resolvent hb μ hμ) (S.realOperator s x₀) =
      S.realOperator s ((μ • S.resolvent hb μ hμ) x₀)
    rw [hres_eq, smul_apply, smul_apply, map_smul]
    congr 1
    exact (DFunLike.congr_fun hcomm.eq x₀).symm
  have hR_duhamel : ∀ s : ℝ, 0 ≤ s → R (x s) = S.duhamel Rf (R x₀) s := fun s hs ↦ by
    rw [hx_eq s hs, S.duhamel_apply, S.duhamel_apply, map_add, hR_comm s]
    congr 1
    have hci : ContinuousOn (fun r ↦ S.realOperator (s - r) (f r)) (Icc 0 s) :=
      S.continuousOn_realOperator_apply (continuous_const.sub continuous_id).continuousOn
        (hf.mono Icc_subset_Ici_self)
    have hi : IntervalIntegrable (fun r ↦ S.realOperator (s - r) (f r)) volume 0 s :=
      (uIcc_of_le hs ▸ hci).intervalIntegrable
    rw [← intervalIntegral.integral_of_le hs, ← R.intervalIntegral_comp_comm hi,
      ← intervalIntegral.integral_of_le hs]
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    have hμ_res : μ ∈ LinearPMap.resolventSet S.generator := S.mem_resolventSet_generator hb hμ
    have hcomm := S.commute_realOperator_resolvent hμ_res (s - r)
    have hres_eq : S.resolvent hb μ hμ = LinearPMap.resolvent S.generator μ := by
      rw [S.generator_resolvent_eq hb hμ]
    change (μ • S.resolvent hb μ hμ) (S.realOperator (s - r) (f r)) =
      S.realOperator (s - r) ((μ • S.resolvent hb μ hμ) (f r))
    rw [hres_eq, smul_apply, smul_apply, map_smul]
    congr 1
    exact (DFunLike.congr_fun hcomm.eq (f r)).symm
  let y : ℝ → X := fun s ↦ R (x s)
  let V_fun : ℝ → ℝ := fun s ↦ ⟪P (y s), y s⟫_ℝ
  let V_deriv : ℝ → ℝ := fun s ↦ 2 * ⟪P (S.generator ⟨y s, S.generator_domain.symm ▸
    S.domain.smul_mem μ (S.resolvent_mem_domain hb μ hμ (x s))⟩), y s⟫_ℝ +
      2 * ⟪Rf s, P (y s)⟫_ℝ
  have hclass_y : TauCeti.Semigroups.IsInhomogeneousClassicalSolution S.generator Rf (R x₀) y :=
    hclass.congr (Set.eqOn_refl _ _) fun s hs ↦ (hR_duhamel s hs).symm
  rw [TauCeti.Semigroups.isInhomogeneousClassicalSolution_iff] at hclass_y
  obtain ⟨_, y', hy'_cont, hy'_d⟩ := hclass_y
  have hV_deriv : ∀ s ∈ uIcc 0 t, HasDerivWithinAt V_fun (V_deriv s) (Ici 0) s := by
    intro s hs
    have hs0 : 0 ≤ s := (uIcc_of_le ht ▸ hs).1
    obtain ⟨hys_dom, hys_der, hys_eq⟩ := hy'_d s hs0
    have hPy_der : HasDerivWithinAt (fun r ↦ P (y r)) (P (y' s)) (Ici 0) s :=
      P.hasFDerivAt.comp_hasDerivWithinAt s hys_der
    have hinner := hPy_der.inner (𝕜 := ℝ) hys_der
    have hval_eq : ⟪P (y' s), y s⟫_ℝ + ⟪P (y s), y' s⟫_ℝ = V_deriv s := by
      have hsymm : ⟪P (y s), y' s⟫_ℝ = ⟪P (y' s), y s⟫_ℝ := by
        calc ⟪P (y s), y' s⟫_ℝ = ⟪y s, ContinuousLinearMap.adjoint P (y' s)⟫_ℝ :=
              (ContinuousLinearMap.adjoint_inner_right P (y s) (y' s)).symm
          _ = ⟪y s, P (y' s)⟫_ℝ := by rw [hP.1.adjoint_eq]
          _ = ⟪P (y' s), y s⟫_ℝ := real_inner_comm _ _
      have hgen_eq : S.generator ⟨y s, hys_dom⟩ = S.generator ⟨y s, S.generator_domain.symm ▸
          S.domain.smul_mem μ (S.resolvent_mem_domain hb μ hμ (x s))⟩ := rfl
      rw [hsymm, hys_eq, hgen_eq, map_add, inner_add_left]
      have hPx_rf : ⟪P (Rf s), y s⟫_ℝ = ⟪Rf s, P (y s)⟫_ℝ := by
        calc ⟪P (Rf s), y s⟫_ℝ = ⟪Rf s, ContinuousLinearMap.adjoint P (y s)⟫_ℝ :=
              (ContinuousLinearMap.adjoint_inner_right P (Rf s) (y s)).symm
          _ = ⟪Rf s, P (y s)⟫_ℝ := by rw [hP.1.adjoint_eq]
      dsimp only [V_deriv]
      rw [hPx_rf]; ring
    have hinner' : HasDerivWithinAt (fun r ↦ ⟪P (y r), y r⟫_ℝ) (V_deriv s) (Ici 0) s := by
      refine hinner.congr_deriv ?_
      rw [add_comm, hval_eq]
    simpa only [V_fun] using hinner'
  have hV_deriv_int : ContinuousOn V_deriv (Icc 0 t) := by
    have heq_on : Set.EqOn V_deriv (fun s ↦ 2 * ⟪P (y' s - Rf s), y s⟫_ℝ + 2 * ⟪Rf s, P (y s)⟫_ℝ)
        (Icc 0 t) := by
      intro s hs
      obtain ⟨hys_dom, _, hys_eq⟩ := hy'_d s hs.1
      have hgen_sub : S.generator ⟨y s, S.generator_domain.symm ▸
          S.domain.smul_mem μ (S.resolvent_mem_domain hb μ hμ (x s))⟩ = y' s - Rf s := by
        change S.generator ⟨y s, hys_dom⟩ = y' s - Rf s
        rw [hys_eq]; abel
      dsimp only [V_deriv]
      rw [hgen_sub]
    refine ContinuousOn.congr ?_ heq_on
    have hy_cont : ContinuousOn y (Icc 0 t) :=
      (R.continuous.comp_continuousOn hx.continuousOn).mono Icc_subset_Ici_self
    have hy'_icc : ContinuousOn y' (Icc 0 t) := hy'_cont.mono Icc_subset_Ici_self
    have hRf_icc : ContinuousOn Rf (Icc 0 t) := hRf_cont.mono Icc_subset_Ici_self
    exact (continuousOn_const.mul ((P.continuous.comp_continuousOn (hy'_icc.sub hRf_icc)).inner
      hy_cont)).add
      (continuousOn_const.mul (hRf_icc.inner (P.continuous.comp_continuousOn hy_cont)))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
    (fun s hs ↦ ((hV_deriv s (uIcc_of_le ht ▸ hs)).continuousWithinAt).mono Icc_subset_Ici_self)
    (fun s hs ↦ (hV_deriv s (uIcc_of_le ht ▸ Ioo_subset_Icc_self hs)).hasDerivAt
      (Ici_mem_nhds hs.1))
    (uIcc_of_le ht ▸ hV_deriv_int).intervalIntegrable
  simpa only [V_fun, y, hx.apply_zero, V_deriv] using hftc.symm

/-- **Yosida limit of the quadratic dissipation inequality**: under `IsSemilinearStructuralBound`,
any mild solution `x` of `ẋ = A x + Ξ(t, x, u(t))` on `[0, T]` (`0 ≤ T`) with continuous forcing
satisfies
`⟨P x(T), x(T)⟩ - ⟨P x₀, x₀⟩ ≤ ∫₀ᵀ (-b ‖x(s)‖^τ + c ‖x(s)‖ ζ(‖u‖)) ds`. -/
theorem quadratic_sub_le_integral_of_structuralBound
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    {P : X →L[ℝ] X} (hP : IsPositiveOperator P)
    {Ξ : ℝ → X → U → X} {ζ : ℝ → ℝ} {b c τ : ℝ}
    (hro : IsSemilinearStructuralBound (Uc := Uc) S P Ξ ζ b c τ)
    (hΞ : ContinuousOn (fun p : ℝ × X × U ↦ Ξ p.1 p.2.1 p.2.2) (Ici 0 ×ˢ univ ×ˢ univ))
    (u : Uc) (hu_cont : Continuous (fun s : ℝ≥0 ↦ u s))
    {x₀ : X} {x : ℝ → X}
    (hx : IsSemilinearMildSolution S (fun s y ↦ Ξ s y (u s.toNNReal)) x₀ x)
    {T : ℝ} (hT : 0 ≤ T) :
    ⟪P (x T), x T⟫_ℝ - ⟪P x₀, x₀⟫_ℝ ≤
      ∫ s in (0 : ℝ)..T, (-b * ‖x s‖ ^ τ + c * ‖x s‖ * ζ ‖u‖) := by
  rcases hT.eq_or_lt with rfl | hT_pos
  · simp [hx.apply_zero]
  · obtain ⟨ω, M, hb⟩ := S.existsGrowthBound
    let f : ℝ → X := fun s ↦ Ξ s (x s) (u s.toNNReal)
    have hf : ContinuousOn f (Ici 0) := by
      have hpair : ContinuousOn (fun s : ℝ ↦ (s, x s, u s.toNNReal)) (Ici 0) :=
        continuousOn_id.prodMk
          (hx.continuousOn.prodMk (hu_cont.comp continuous_real_toNNReal).continuousOn)
      exact hΞ.comp hpair fun s hs ↦ ⟨hs, trivial, trivial⟩
    have hmild : TauCeti.Semigroups.IsInhomogeneousMildSolution S.generator f x₀ x :=
      hx.isInhomogeneousMildSolution hf
    let μ_n : ℕ → ℝ := fun n ↦ max ω 0 + 1 + (n : ℝ)
    have hμ_gt : ∀ n : ℕ, ω < μ_n n := fun n ↦ by
      dsimp only [μ_n]; linarith [le_max_left ω 0, Nat.cast_nonneg (α := ℝ) n]
    have hμ_tend : Tendsto μ_n atTop atTop := by
      refine tendsto_atTop_mono (fun n ↦ ?_) tendsto_natCast_atTop_atTop
      dsimp only [μ_n]; linarith [le_max_right ω 0]
    let R_n : ℕ → X →L[ℝ] X := fun n ↦ μ_n n • S.resolvent hb (μ_n n) (hμ_gt n)
    have hR_tend : ∀ y : X, Tendsto (fun n ↦ R_n n y) atTop (𝓝 y) := fun y ↦ by
      have hbase := (TauCeti.Semigroups.StronglyContinuousSemigroup.tendsto_smul_resolventFun_apply
        S hb y).comp hμ_tend
      refine hbase.congr fun n ↦ ?_
      dsimp only [R_n, Function.comp_def, smul_apply]
      rw [S.resolventFun_of_lt hb (hμ_gt n)]
      rfl
    have hR_bd : ∀ᶠ n in atTop, ‖R_n n‖ ≤ 2 * M := by
      have hgt : ∀ᶠ n in atTop, 2 * |ω| + 1 ≤ μ_n n :=
        (Filter.tendsto_atTop.mp hμ_tend) (2 * |ω| + 1)
      refine hgt.mono fun n hn ↦ ?_
      dsimp only [R_n]
      have hμ_nn : 0 ≤ μ_n n := by linarith [abs_nonneg ω]
      rw [norm_smul, Real.norm_of_nonneg hμ_nn]
      have hres := S.resolvent_norm_le hb (μ_n n) (hμ_gt n)
      have hden : μ_n n / 2 ≤ μ_n n - ω := by
        have h1 : ω ≤ |ω| := le_abs_self ω
        linarith
      have hpos_den : 0 < μ_n n - ω := sub_pos.mpr (hμ_gt n)
      have hM_nn : 0 ≤ M := (zero_lt_one.trans_le hb.one_le).le
      calc μ_n n * ‖S.resolvent hb (μ_n n) (hμ_gt n)‖
          ≤ μ_n n * (M / (μ_n n - ω)) := mul_le_mul_of_nonneg_left hres hμ_nn
        _ ≤ μ_n n * (M / (μ_n n / 2)) := by
            gcongr
        _ = 2 * M := by
            have hne : μ_n n ≠ 0 := by linarith [abs_nonneg ω]
            field_simp [hne]
    have hR_dom : ∀ (n : ℕ) (z : X), R_n n z ∈ S.domain := fun n z ↦
      S.domain.smul_mem (μ_n n) (S.resolvent_mem_domain hb (μ_n n) (hμ_gt n) z)
    let Φ_n : ℕ → ℝ → ℝ := fun n s ↦
      2 * ⟪P (S.generator ⟨R_n n (x s), S.generator_domain.symm ▸ hR_dom n (x s)⟩),
        R_n n (x s)⟫_ℝ + 2 * ⟪R_n n (f s), P (R_n n (x s))⟫_ℝ
    let Ψ : ℝ → ℝ := fun s ↦ -b * ‖x s‖ ^ τ + c * ‖x s‖ * ζ ‖u‖
    have hΦ_eq : ∀ (n : ℕ), ∀ s ∈ Ioc 0 T, Φ_n n s =
        (2 * ⟪P (S.generator ⟨R_n n (x s), S.generator_domain.symm ▸ hR_dom n (x s)⟩),
          R_n n (x s)⟫_ℝ +
          2 * ⟪Ξ s (R_n n (x s)) (u s.toNNReal), P (R_n n (x s))⟫_ℝ) +
          2 * ⟪R_n n (f s) - Ξ s (R_n n (x s)) (u s.toNNReal),
            P (R_n n (x s))⟫_ℝ := fun n s _ ↦ by
      dsimp only [Φ_n]
      rw [add_assoc]; congr 1
      rw [← mul_add, ← inner_add_left, add_sub_cancel]
    have hΦ_le' : ∀ n : ℕ, ∀ s ∈ Ioc 0 T, Φ_n n s ≤
        (-b * ‖R_n n (x s)‖ ^ τ + c * ‖R_n n (x s)‖ * ζ ‖u‖) +
          2 * ⟪R_n n (f s) - Ξ s (R_n n (x s)) (u s.toNNReal),
            P (R_n n (x s))⟫_ℝ := by
      intro n s hs
      rw [hΦ_eq n s hs]
      have hro_s := hro.2.2.2.2 s hs.1 (R_n n (x s)) (hR_dom n (x s)) u
      exact add_le_add_left hro_s _
    have hLHS_tend : Tendsto (fun n ↦ ⟪P (R_n n (x T)), R_n n (x T)⟫_ℝ -
        ⟪P (R_n n x₀), R_n n x₀⟫_ℝ) atTop (𝓝 (⟪P (x T), x T⟫_ℝ - ⟪P x₀, x₀⟫_ℝ)) := by
      refine Tendsto.sub ?_ ?_
      · exact (P.continuous.continuousAt.tendsto.comp (hR_tend (x T))).inner (hR_tend (x T))
      · exact (P.continuous.continuousAt.tendsto.comp (hR_tend x₀)).inner (hR_tend x₀)
    let rhs_n : ℕ → ℝ → ℝ := fun n s ↦
      (-b * ‖R_n n (x s)‖ ^ τ + c * ‖R_n n (x s)‖ * ζ ‖u‖) +
        2 * ⟪R_n n (f s) - Ξ s (R_n n (x s)) (u s.toNNReal),
          P (R_n n (x s))⟫_ℝ
    have hrhs_tend_pt : ∀ s ∈ Icc 0 T, Tendsto (fun n ↦ rhs_n n s) atTop (𝓝 (Ψ s)) := by
      intro s hs
      have hRx_s := hR_tend (x s)
      have hRf_s := hR_tend (f s)
      have hf_s_eq : f s = Ξ s (x s) (u s.toNNReal) := rfl
      have hΞ_cont_at : ContinuousAt (fun z : X ↦ Ξ s z (u s.toNNReal)) (x s) := by
        have hcomp : Continuous (fun z : X ↦ (s, z, u s.toNNReal)) :=
          continuous_const.prodMk (continuous_id.prodMk continuous_const)
        have hcont : Continuous (fun z : X ↦ Ξ s z (u s.toNNReal)) :=
          hΞ.comp_continuous hcomp fun _ ↦ ⟨hs.1, trivial, trivial⟩
        exact hcont.continuousAt
      have hΞ_tend : Tendsto (fun n ↦ Ξ s (R_n n (x s)) (u s.toNNReal)) atTop
          (𝓝 (f s)) := by
        rw [hf_s_eq]; exact hΞ_cont_at.tendsto.comp hRx_s
      have hdiff_tend :
          Tendsto (fun n ↦ R_n n (f s) - Ξ s (R_n n (x s)) (u s.toNNReal))
            atTop (𝓝 0) := by
        simpa only [sub_self] using hRf_s.sub hΞ_tend
      have hterm1 : Tendsto (fun n ↦ -b * ‖R_n n (x s)‖ ^ τ + c * ‖R_n n (x s)‖ * ζ ‖u‖) atTop
          (𝓝 (Ψ s)) := by
        refine Tendsto.add ?_ ?_
        · exact tendsto_const_nhds.mul
            ((Real.continuous_rpow_const (by linarith [hro.2.2.2.1.1])).continuousAt.tendsto.comp
              hRx_s.norm)
        · exact (tendsto_const_nhds.mul hRx_s.norm).mul_const _
      have hterm2 : Tendsto (fun n ↦
          2 * ⟪R_n n (f s) - Ξ s (R_n n (x s)) (u s.toNNReal),
            P (R_n n (x s))⟫_ℝ) atTop (𝓝 0) := by
        have hP_tend : Tendsto (fun n ↦ P (R_n n (x s))) atTop (𝓝 (P (x s))) :=
          P.continuous.continuousAt.tendsto.comp hRx_s
        have h_in := tendsto_const_nhds (x := (2 : ℝ)).mul (hdiff_tend.inner hP_tend)
        simpa only [inner_zero_left, mul_zero] using h_in
      simpa only [rhs_n, add_zero] using hterm1.add hterm2
    have hK_img : IsCompact ((fun s : ℝ ↦ x s) '' Icc 0 T) :=
      isCompact_Icc.image_of_continuousOn (hx.continuousOn.mono Icc_subset_Ici_self)
    obtain ⟨M_x, hMx_bd⟩ := hK_img.isBounded.exists_norm_le
    let R_x : ℝ := max M_x 1
    have hRx_bd : ∀ s ∈ Icc 0 T, ‖x s‖ ≤ R_x := fun s hs ↦
      (hMx_bd (x s) ⟨s, hs, rfl⟩).trans (le_max_left _ _)
    have hKf_img : IsCompact (f '' Icc 0 T) :=
      isCompact_Icc.image_of_continuousOn (hf.mono Icc_subset_Ici_self)
    obtain ⟨M_f, hMf_bd⟩ := hKf_img.isBounded.exists_norm_le
    let R_f : ℝ := max M_f 1
    have hRf_bd : ∀ s ∈ Icc 0 T, ‖f s‖ ≤ R_f := fun s hs ↦
      (hMf_bd (f s) ⟨s, hs, rfl⟩).trans (le_max_left _ _)
    let K_x : Set X := (fun s : ℝ ↦ x s) '' Icc 0 T
    let G_pt : X × Icc (0 : ℝ) T → X := fun p ↦ Ξ p.2.1 (x p.2.1 + p.1) (u p.2.1.toNNReal)
    have hG_pt_cont : Continuous G_pt := by
      have h_x_icc : Continuous (fun s : Icc (0 : ℝ) T ↦ x s.1) :=
        hx.continuousOn.comp_continuous continuous_subtype_val fun s ↦ s.2.1
      have harg : Continuous (fun p : X × Icc (0 : ℝ) T ↦
          (p.2.1, x p.2.1 + p.1, u p.2.1.toNNReal)) :=
        continuous_subtype_val.comp continuous_snd |>.prodMk
          (((h_x_icc.comp continuous_snd).add continuous_fst).prodMk
            ((hu_cont.comp continuous_real_toNNReal).comp
              (continuous_subtype_val.comp continuous_snd)))
      exact hΞ.comp_continuous harg fun p ↦ ⟨p.2.2.1, trivial, trivial⟩
    obtain ⟨δ_tube, hδ_tube_pos, C_Ξ_bd, hC_Ξ_bd⟩ :
        ∃ δ > (0 : ℝ), ∃ C : ℝ, ∀ (h : X) (s : Icc (0 : ℝ) T), ‖h‖ < δ → ‖G_pt (h, s)‖ ≤ C := by
      have : CompactSpace (Icc (0 : ℝ) T) := isCompact_iff_compactSpace.mp isCompact_Icc
      have hK_icc_comp : IsCompact (univ : Set (Icc (0 : ℝ) T)) := isCompact_univ
      have h0_cont : Continuous (fun s : Icc (0 : ℝ) T ↦ G_pt (0, s)) :=
        hG_pt_cont.comp (continuous_const.prodMk continuous_id)
      obtain ⟨C₀, hC₀⟩ := hK_icc_comp.exists_bound_of_continuousOn h0_cont.continuousOn
      have hQ : ∀ s ∈ (univ : Set (Icc (0 : ℝ) T)),
          ∀ᶠ z in 𝓝 ((0 : X), s), ‖G_pt (z.1, z.2)‖ ≤ max C₀ 0 + 1 := fun s hs ↦ by
        have hz0 : ‖G_pt (0, s)‖ < max C₀ 0 + 1 :=
          (hC₀ s hs).trans_lt (by linarith [le_max_left C₀ 0])
        exact (hG_pt_cont.continuousAt.norm.eventually_lt_const hz0).mono fun _ hz ↦ hz.le
      obtain ⟨δ, hδ_pos, htube⟩ := hK_icc_comp.exists_pos_forall_norm_lt
        (Q := fun (h : X) (s : Icc (0 : ℝ) T) ↦ ‖G_pt (h, s)‖ ≤ max C₀ 0 + 1) hQ
      exact ⟨δ, hδ_pos, max C₀ 0 + 1, fun h s hh ↦ htube hh s trivial⟩
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hR_bd
    have hM_nn : 0 ≤ M := (zero_lt_one.trans_le hb.one_le).le
    have hEqui : EquicontinuousOn (fun m (y : X) ↦ R_n (m + N₁) y) K_x := by
      have hmod : Equicontinuous (fun m (y : X) ↦ R_n (m + N₁) y) := by
        refine Metric.equicontinuous_of_continuity_modulus (fun r : ℝ ↦ (2 * M) * r) ?_ _
          fun y z m ↦ ?_
        · have htend : Tendsto (fun r : ℝ ↦ (2 * M) * r) (𝓝 0) (𝓝 ((2 * M) * 0)) :=
            (continuous_const.mul continuous_id : Continuous (fun r : ℝ ↦ (2 * M) * r)).tendsto 0
          simpa only [mul_zero] using htend
        · rw [dist_eq_norm, dist_eq_norm, ← map_sub]
          exact ((R_n (m + N₁)).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right (hN₁ (m + N₁) (Nat.le_add_left _ _)) (norm_nonneg _))
      exact hmod.equicontinuousOn K_x
    have hUnif : TendstoUniformlyOn (fun m (y : X) ↦ R_n (m + N₁) y) id atTop K_x :=
      EquicontinuousOn.tendstoUniformlyOn_of_tendsto hEqui hK_img
        fun y _ ↦ (hR_tend y).comp (tendsto_add_atTop_nat N₁)
    have hUnif_ev : ∀ᶠ m in atTop, ∀ y ∈ K_x, ‖R_n (m + N₁) y - y‖ < δ_tube := by
      have hU := Metric.tendstoUniformlyOn_iff.mp hUnif δ_tube hδ_tube_pos
      refine hU.mono fun m hm y hy ↦ ?_
      simpa [dist_eq_norm, norm_sub_rev] using hm y hy
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp hUnif_ev
    let N₀ : ℕ := N₂ + N₁
    have hR_tail_unif : ∀ n ≥ N₀, ∀ s ∈ Icc (0 : ℝ) T, ‖R_n n (x s) - x s‖ < δ_tube := by
      intro n hn s hs
      have hm : N₂ ≤ n - N₁ := Nat.le_sub_of_add_le hn
      have hadd : n - N₁ + N₁ = n := Nat.sub_add_cancel (Nat.le_trans (Nat.le_add_left N₁ N₂) hn)
      simpa [hadd] using hN₂ (n - N₁) hm (x s) ⟨s, hs, rfl⟩
    let M_2 : ℝ := max (2 * M) 1
    let C_unif : ℝ := b * (M_2 * R_x) ^ τ + c * (M_2 * R_x) * ζ ‖u‖ +
      2 * (M_2 * R_f + max C_Ξ_bd 0) * (‖P‖ * (M_2 * R_x))
    have h_meas_icc : ∀ n : ℕ, ContinuousOn (rhs_n n) (Icc 0 T) := by
      intro n
      have hRx_cont : ContinuousOn (fun s ↦ R_n n (x s)) (Icc 0 T) :=
        (R_n n).continuous.comp_continuousOn (hx.continuousOn.mono Icc_subset_Ici_self)
      have hRf_cont' : ContinuousOn (fun s ↦ R_n n (f s)) (Icc 0 T) :=
        (R_n n).continuous.comp_continuousOn (hf.mono Icc_subset_Ici_self)
      have hΞ_cont' : ContinuousOn (fun s ↦ Ξ s (R_n n (x s)) (u s.toNNReal)) (Icc 0 T) := by
        have hpair : ContinuousOn (fun s ↦ (s, R_n n (x s), u s.toNNReal)) (Icc 0 T) :=
          continuousOn_id.prodMk (hRx_cont.prodMk
            ((hu_cont.comp continuous_real_toNNReal).continuousOn.mono Icc_subset_Ici_self))
        exact hΞ.comp hpair fun s hs ↦ ⟨hs.1, trivial, trivial⟩
      exact ((continuousOn_const.mul ((Real.continuous_rpow_const
        (by linarith [hro.2.2.2.1.1])).comp_continuousOn hRx_cont.norm)).add
        ((continuousOn_const.mul hRx_cont.norm).mul continuousOn_const)).add
        (continuousOn_const.mul ((hRf_cont'.sub hΞ_cont').inner
          (P.continuous.comp_continuousOn hRx_cont)))
    have h_meas : ∀ n : ℕ, AEStronglyMeasurable (rhs_n n) (volume.restrict (Ioc 0 T)) := fun n ↦
      ((h_meas_icc n).aestronglyMeasurable measurableSet_Icc).mono_measure
        (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
    have h_dom : ∀ᶠ n in atTop, ∀ᵐ s ∂(volume.restrict (Ioc 0 T)), ‖rhs_n n s‖ ≤ C_unif := by
      refine (hR_bd.and (eventually_ge_atTop N₀)).mono fun n ⟨hn, hn₀⟩ ↦ ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hsIcc : s ∈ Icc 0 T := ⟨hs.1.le, hs.2⟩
      have hRn_norm : ‖R_n n‖ ≤ M_2 := hn.trans (le_max_left _ _)
      have hRx_norm : ‖R_n n (x s)‖ ≤ M_2 * R_x :=
        ((R_n n).le_opNorm (x s)).trans (mul_le_mul hRn_norm (hRx_bd s hsIcc) (norm_nonneg _)
          (by positivity))
      have hRf_norm : ‖R_n n (f s)‖ ≤ M_2 * R_f :=
        ((R_n n).le_opNorm (f s)).trans (mul_le_mul hRn_norm (hRf_bd s hsIcc) (norm_nonneg _)
          (by positivity))
      have hΞ_norm : ‖Ξ s (R_n n (x s)) (u s.toNNReal)‖ ≤ max C_Ξ_bd 0 := by
        have hbd := hC_Ξ_bd (R_n n (x s) - x s) ⟨s, hsIcc⟩ (hR_tail_unif n hn₀ s hsIcc)
        have hG_eq : G_pt (R_n n (x s) - x s, ⟨s, hsIcc⟩) = Ξ s (R_n n (x s)) (u s.toNNReal) := by
          simp only [G_pt, add_sub_cancel]
        rw [hG_eq] at hbd
        exact hbd.trans (le_max_left _ _)
      have h1 : ‖-b * ‖R_n n (x s)‖ ^ τ‖ ≤ b * (M_2 * R_x) ^ τ := by
        rw [norm_mul, norm_neg, Real.norm_of_nonneg hro.2.1.le,
          Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (norm_nonneg _) hRx_norm (by linarith [hro.2.2.2.1.1]))
          hro.2.1.le
      have h2 : ‖c * ‖R_n n (x s)‖ * ζ ‖u‖‖ ≤ c * (M_2 * R_x) * ζ ‖u‖ := by
        have hc_nn : 0 ≤ c := hro.2.2.1.le
        have hζnn : 0 ≤ ζ ‖u‖ := hro.1.nonneg (norm_nonneg _)
        rw [Real.norm_of_nonneg (by positivity)]
        gcongr
      have h3 : ‖2 * ⟪R_n n (f s) - Ξ s (R_n n (x s)) (u s.toNNReal),
          P (R_n n (x s))⟫_ℝ‖ ≤ 2 * (M_2 * R_f + max C_Ξ_bd 0) * (‖P‖ * (M_2 * R_x)) := by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg zero_le_two]
        have hcs := abs_real_inner_le_norm
          (R_n n (f s) - Ξ s (R_n n (x s)) (u s.toNNReal)) (P (R_n n (x s)))
        have hd : ‖R_n n (f s) - Ξ s (R_n n (x s)) (u s.toNNReal)‖ ≤
            M_2 * R_f + max C_Ξ_bd 0 :=
          (norm_sub_le _ _).trans (add_le_add hRf_norm hΞ_norm)
        have hPbd : ‖P (R_n n (x s))‖ ≤ ‖P‖ * (M_2 * R_x) :=
          (P.le_opNorm _).trans (mul_le_mul_of_nonneg_left hRx_norm (norm_nonneg P))
        calc 2 * |⟪R_n n (f s) - Ξ s (R_n n (x s)) (u s.toNNReal), P (R_n n (x s))⟫_ℝ|
            ≤ 2 * (‖R_n n (f s) - Ξ s (R_n n (x s)) (u s.toNNReal)‖ *
                ‖P (R_n n (x s))‖) := by gcongr
          _ ≤ 2 * ((M_2 * R_f + max C_Ξ_bd 0) * (‖P‖ * (M_2 * R_x))) := by gcongr
          _ = 2 * (M_2 * R_f + max C_Ξ_bd 0) * (‖P‖ * (M_2 * R_x)) := by ring
      dsimp only [rhs_n]
      have htri1 : ‖-b * ‖R_n n (x s)‖ ^ τ + c * ‖R_n n (x s)‖ * ζ ‖u‖ +
              2 * ⟪R_n n (f s) - Ξ s (R_n n (x s)) (u s.toNNReal),
                P (R_n n (x s))⟫_ℝ‖ ≤
          ‖-b * ‖R_n n (x s)‖ ^ τ + c * ‖R_n n (x s)‖ * ζ ‖u‖‖ +
            ‖2 * ⟪R_n n (f s) - Ξ s (R_n n (x s)) (u s.toNNReal),
              P (R_n n (x s))⟫_ℝ‖ := norm_add_le _ _
      have htri2 : ‖-b * ‖R_n n (x s)‖ ^ τ + c * ‖R_n n (x s)‖ * ζ ‖u‖‖ ≤
          ‖-b * ‖R_n n (x s)‖ ^ τ‖ + ‖c * ‖R_n n (x s)‖ * ζ ‖u‖‖ := norm_add_le _ _
      dsimp only [C_unif]
      linarith
    have h_tend_ae : ∀ᵐ s ∂(volume.restrict (Ioc 0 T)),
        Tendsto (fun n ↦ rhs_n n s) atTop (𝓝 (Ψ s)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact hrhs_tend_pt s ⟨hs.1.le, hs.2⟩
    have hRHS_tend : Tendsto (fun n ↦ ∫ s in Ioc 0 T, rhs_n n s) atTop
        (𝓝 (∫ s in Ioc 0 T, Ψ s)) :=
      tendsto_integral_filter_of_dominated_convergence (fun _ ↦ C_unif) (.of_forall h_meas)
        h_dom (integrableOn_const (hs := measure_Ioc_lt_top.ne)) h_tend_ae
    have h_step_le : ∀ᶠ n in atTop,
        ⟪P (R_n n (x T)), R_n n (x T)⟫_ℝ - ⟪P (R_n n x₀), R_n n x₀⟫_ℝ ≤
          ∫ s in Ioc 0 T, rhs_n n s := by
      refine hR_bd.mono fun n _ ↦ ?_
      have hquad := quadratic_sub_eq_intervalIntegral_yosida S hb (hμ_gt n) hP hf hmild T hT_pos.le
      rw [hquad, intervalIntegral.integral_of_le hT_pos.le]
      have hA_R : ∀ z : X, S.generator ⟨R_n n z, S.generator_domain.symm ▸ hR_dom n z⟩ =
          LinearPMap.yosidaApproximation S.generator (μ_n n) z := fun z ↦ by
        have hμ_res : μ_n n ∈ LinearPMap.resolventSet S.generator :=
          S.mem_resolventSet_generator hb (hμ_gt n)
        have hres_eq : S.resolvent hb (μ_n n) (hμ_gt n) =
            LinearPMap.resolvent S.generator (μ_n n) := by
          rw [S.generator_resolvent_eq hb (hμ_gt n)]
        have hdom_eq : (⟨R_n n z, S.generator_domain.symm ▸ hR_dom n z⟩ : S.generator.domain) =
            μ_n n • ⟨LinearPMap.resolvent S.generator (μ_n n) z,
              LinearPMap.resolvent_mem_domain hμ_res z⟩ :=
          Subtype.ext (by simp [R_n, hres_eq])
        rw [hdom_eq, S.generator.map_smul]
        exact (LinearPMap.yosidaApproximation_apply_eq_smul_apply_resolvent hμ_res z).symm
      have hΦ_cont : ContinuousOn (Φ_n n) (Icc 0 T) := by
        let B := LinearPMap.yosidaApproximation S.generator (μ_n n)
        have heq : Set.EqOn (Φ_n n) (fun s ↦ 2 * ⟪P (B (x s)), R_n n (x s)⟫_ℝ +
            2 * ⟪R_n n (f s), P (R_n n (x s))⟫_ℝ) (Icc 0 T) := fun s _ ↦ by
          dsimp only [Φ_n]; rw [hA_R (x s)]
        refine ContinuousOn.congr ?_ heq
        have hx_c : ContinuousOn x (Icc 0 T) := hx.continuousOn.mono Icc_subset_Ici_self
        have hf_c : ContinuousOn f (Icc 0 T) := hf.mono Icc_subset_Ici_self
        exact (continuousOn_const.mul ((P.continuous.comp (B.continuous)).comp_continuousOn hx_c
          |>.inner ((R_n n).continuous.comp_continuousOn hx_c))).add
          (continuousOn_const.mul (((R_n n).continuous.comp_continuousOn hf_c).inner
            (P.continuous.comp_continuousOn ((R_n n).continuous.comp_continuousOn hx_c))))
      have hΦ_int : IntegrableOn (Φ_n n) (Ioc 0 T) volume :=
        (hΦ_cont.integrableOn_Icc).mono_set Ioc_subset_Icc_self
      have hrhs_int : IntegrableOn (rhs_n n) (Ioc 0 T) volume :=
        ((h_meas_icc n).integrableOn_Icc).mono_set Ioc_subset_Icc_self
      exact setIntegral_mono_on hΦ_int hrhs_int measurableSet_Ioc fun s hs ↦ hΦ_le' n s hs
    rw [intervalIntegral.integral_of_le hT_pos.le]
    exact le_of_tendsto_of_tendsto hLHS_tend hRHS_tend h_step_le

end YosidaDissipation

section MildFlowDef

variable {X U Uc : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup U] [NormedAddCommGroup Uc] [FunLike Uc ℝ≥0 U]
  [IsShiftInvariantInputSpace U Uc]

/-- A control flow `sys : ControlFlow X U Uc` is a **mild flow** for `(S, Ξ)` if every trajectory
`t ↦ sys.phi t x₀ u` is a global mild solution of `ẋ = A x + Ξ(t, x, u(t))` from `x₀`. -/
def IsMildFlow (sys : ControlFlow X U Uc)
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) (Ξ : ℝ → X → U → X) : Prop :=
  ∀ (x₀ : X) (u : Uc),
    IsSemilinearMildSolution S (fun s y ↦ Ξ s y (u s.toNNReal)) x₀ (fun t ↦ sys.phi t.toNNReal x₀ u)

/-- Definitional expansion of `IsMildFlow`. -/
theorem isMildFlow_def (sys : ControlFlow X U Uc)
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) (Ξ : ℝ → X → U → X) :
    IsMildFlow sys S Ξ = ∀ (x₀ : X) (u : Uc),
      IsSemilinearMildSolution S (fun s y ↦ Ξ s y (u s.toNNReal)) x₀
        (fun t ↦ sys.phi t.toNNReal x₀ u) := by rfl

/-- Unfolding equivalence for `IsMildFlow`. -/
@[simp, grind =]
theorem isMildFlow_iff {sys : ControlFlow X U Uc}
    {S : TauCeti.Semigroups.StronglyContinuousSemigroup X} {Ξ : ℝ → X → U → X} :
    IsMildFlow sys S Ξ ↔ ∀ (x₀ : X) (u : Uc),
      IsSemilinearMildSolution S (fun s y ↦ Ξ s y (u s.toNNReal)) x₀
        (fun t ↦ sys.phi t.toNNReal x₀ u) := by rfl

end MildFlowDef

section Theorem2

variable {X U Uc : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup U] [NormedAddCommGroup Uc] [FunLike Uc ℝ≥0 U]
  [IsShiftInvariantInputSpace U Uc]

/-- When `IsSemilinearStructuralBound` holds and `sys` is a mild flow with continuous inputs
`u : Uc`, `V(x) := ⟨P x, x⟩` satisfies `IsFTISSLyapunovFunctionalWith` with
`M = (b - ε₀) * (max ‖P‖ μ₁) ^ (-(τ / 2))`, `σ₀ = τ / 2`, `α₁(r) = μ₁ r²`,
`α₂(r) = max ‖P‖ μ₁ * r²`, and `χ(r) = ((c / ε₀) ζ(r)) ^ (1 / (τ - 1))`. -/
theorem isFTISSLyapunovFunctionalWith_of_structuralBound
    {sys : ControlFlow X U Uc}
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    {P : X →L[ℝ] X} {μ₁ : ℝ} (hco : IsCoerciveOperatorWith P μ₁) (hP : IsPositiveOperator P)
    {Ξ : ℝ → X → U → X} {ζ : ℝ → ℝ} {b c τ : ℝ}
    (hro : IsSemilinearStructuralBound (Uc := Uc) S P Ξ ζ b c τ)
    (hΞ : ContinuousOn (fun p : ℝ × X × U ↦ Ξ p.1 p.2.1 p.2.2) (Ici 0 ×ˢ univ ×ˢ univ))
    (hmild : IsMildFlow sys S Ξ)
    (hu_cont : ∀ u : Uc, Continuous (fun s : ℝ≥0 ↦ u s))
    {ε₀ : ℝ} (hε₀ : ε₀ ∈ Ioo 0 b) :
    let μ₂ : ℝ := max ‖P‖ μ₁
    let σ₀ : ℝ := τ / 2
    let M : ℝ := (b - ε₀) * μ₂ ^ (-σ₀)
    let α₁ : ℝ → ℝ := fun r ↦ μ₁ * r ^ 2
    let α₂ : ℝ → ℝ := fun r ↦ μ₂ * r ^ 2
    let χ : ℝ → ℝ := fun r ↦ ((c / ε₀) * ζ r) ^ (1 / (τ - 1))
    IsFTISSLyapunovFunctionalWith sys (fun x ↦ ⟪P x, x⟫_ℝ) M σ₀ α₁ α₂ χ := by
  intro μ₂ σ₀ M α₁ α₂ χ
  have hμ₁_pos : 0 < μ₁ := hco.1
  have hμ₂_pos : 0 < μ₂ := lt_of_lt_of_le hμ₁_pos (le_max_right _ _)
  have hP_le : ‖P‖ ≤ μ₂ := le_max_left _ _
  have hσ₀ : σ₀ ∈ Ioo (0 : ℝ) 1 := by
    have hτ1 : 1 < τ := hro.2.2.2.1.1
    have hτ2 : τ < 2 := hro.2.2.2.1.2
    exact ⟨by dsimp only [σ₀]; linarith, by dsimp only [σ₀]; linarith⟩
  have hM_pos : 0 < M :=
    mul_pos (sub_pos.mpr hε₀.2) (Real.rpow_pos_of_pos hμ₂_pos _)
  have hα₁ : ODE.IsClassKInf α₁ := by
    simpa [α₁, Real.rpow_two] using isClassKInf_const_mul_rpow hμ₁_pos zero_lt_two
  have hα₂ : ODE.IsClassKInf α₂ := by
    simpa [α₂, Real.rpow_two] using isClassKInf_const_mul_rpow hμ₂_pos zero_lt_two
  have hτ_sub : 0 < τ - 1 := sub_pos.mpr hro.2.2.2.1.1
  have hχ : ODE.IsClassK χ :=
    isClassK_rpow_comp (hro.1.const_mul (div_pos hro.2.2.1 hε₀.1)) (one_div_pos.mpr hτ_sub)
  have hV_cont : Continuous (fun x : X ↦ ⟪P x, x⟫_ℝ) := (P.continuous).inner continuous_id
  have hV_nn : ∀ x : X, 0 ≤ ⟪P x, x⟫_ℝ := hco.inner_nonneg
  have hsand : ∀ x : X, α₁ ‖x‖ ≤ ⟪P x, x⟫_ℝ ∧ ⟪P x, x⟫_ℝ ≤ α₂ ‖x‖ := fun x ↦ by
    exact ⟨by simpa [α₁] using hco.2 x, by
      simpa [α₂] using (inner_apply_self_le_opNorm_mul_sq P x).trans
        (mul_le_mul_of_nonneg_right hP_le (sq_nonneg ‖x‖))⟩
  rw [isFTISSLyapunovFunctionalWith_iff]
  refine ⟨hV_cont, hV_nn, hM_pos, hσ₀, hα₁, hα₂, hχ, hsand, fun x u hux ↦ ?_⟩
  have hquad := fun {t : ℝ} (ht : 0 ≤ t) ↦
    quadratic_sub_le_integral_of_structuralBound S hP hro hΞ u (hu_cont u) (hmild x u) ht
  have h_slope_bound : ∀ t : ℝ, 0 < t →
      (⟪P (sys.phi t.toNNReal x u), sys.phi t.toNNReal x u⟫_ℝ - ⟪P x, x⟫_ℝ) / t ≤
        (1 / t) * ∫ s in (0 : ℝ)..t, (-b * ‖sys.phi s.toNNReal x u‖ ^ τ +
          c * ‖sys.phi s.toNNReal x u‖ * ζ ‖u‖) := fun t ht ↦ by
    have hq := hquad ht.le
    rw [div_eq_inv_mul, one_div]
    exact mul_le_mul_of_nonneg_left hq (inv_nonneg.mpr ht.le)
  let g : ℝ → ℝ := fun s ↦ -b * ‖sys.phi s.toNNReal x u‖ ^ τ +
    c * ‖sys.phi s.toNNReal x u‖ * ζ ‖u‖
  have hg_cont : Continuous g := by
    have hphi : Continuous (fun s : ℝ ↦ sys.phi s.toNNReal x u) :=
      (sys.continuous_phi x u).comp continuous_real_toNNReal
    exact (continuous_const.mul ((Real.continuous_rpow_const
      (by linarith [hro.2.2.2.1.1])).comp hphi.norm)).add
      ((continuous_const.mul hphi.norm).mul continuous_const)
  have hg0 : g 0 = -b * ‖x‖ ^ τ + c * ‖x‖ * ζ ‖u‖ := by
    simp [g]
  have h_avg_tend : Tendsto (fun t : ℝ ↦ (1 / t) * ∫ s in (0 : ℝ)..t, g s) (𝓝[>] 0) (𝓝 (g 0)) := by
    have hprim : HasDerivAt (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, g s) (g 0) 0 :=
      intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 0)
        (hg_cont.stronglyMeasurableAtFilter _ _) hg_cont.continuousAt
    have hslope := hasDerivAt_iff_tendsto_slope.mp hprim
    have heq : (fun t : ℝ ↦ (1 / t) * ∫ s in (0 : ℝ)..t, g s) =ᶠ[𝓝[>] 0]
        slope (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, g s) 0 := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      simp [slope_def_field, div_eq_inv_mul]
    exact (hslope.mono_left (nhdsWithin_mono _ (fun _ ht ↦ ne_of_gt ht))).congr' heq.symm
  have hlimsup_le : lieDerivDini sys (fun x ↦ ⟪P x, x⟫_ℝ) u x ≤ ((g 0 : ℝ) : EReal) := by
    rw [lieDerivDini_eq_limsup]
    have h_avg_lt : ∀ ε > (0 : ℝ), ∀ᶠ s in 𝓝[>] 0,
        (⟪P (sys.phi s.toNNReal x u), sys.phi s.toNNReal x u⟫_ℝ - ⟪P x, x⟫_ℝ) / s ≤ g 0 + ε := by
      intro ε hε
      have h_avg_ev : ∀ᶠ t in 𝓝[>] 0, (1 / t) * ∫ s in (0 : ℝ)..t, g s < g 0 + ε :=
        h_avg_tend (Iio_mem_nhds (lt_add_of_pos_right _ hε))
      filter_upwards [self_mem_nhdsWithin, h_avg_ev] with s (hs : 0 < s) havg
      exact (h_slope_bound s hs).trans havg.le
    have h_ereal : ∀ ε > (0 : ℝ),
        Filter.limsup (fun s : ℝ ↦
          (((⟪P (sys.phi s.toNNReal x u), sys.phi s.toNNReal x u⟫_ℝ - ⟪P x, x⟫_ℝ) / s : ℝ) : EReal))
          (𝓝[>] 0) ≤ ((g 0 + ε : ℝ) : EReal) := fun ε hε ↦ by
      refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
      filter_upwards [h_avg_lt ε hε] with s hs
      exact EReal.coe_le_coe_iff.mpr hs
    let L : EReal := Filter.limsup (fun s : ℝ ↦
      (((⟪P (sys.phi s.toNNReal x u), sys.phi s.toNNReal x u⟫_ℝ - ⟪P x, x⟫_ℝ) / s : ℝ) : EReal))
      (𝓝[>] 0)
    change L ≤ ((g 0 : ℝ) : EReal)
    cases hL : L with
    | bot => exact bot_le
    | top =>
        exfalso
        have h1 := h_ereal 1 zero_lt_one
        change L ≤ ((g 0 + 1 : ℝ) : EReal) at h1
        rw [hL] at h1
        exact not_le_of_gt (EReal.coe_lt_top (g 0 + 1)) h1
    | coe r =>
        rw [EReal.coe_le_coe_iff]
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        have h1 := h_ereal ε hε
        change L ≤ ((g 0 + ε : ℝ) : EReal) at h1
        rw [hL, EReal.coe_le_coe_iff] at h1
        exact h1
  have hux' : c * ‖x‖ * ζ ‖u‖ ≤ ε₀ * ‖x‖ ^ τ := by
    rcases eq_or_ne ‖x‖ 0 with hx0 | hx_pos_ne
    · rw [hx0]; simp [Real.zero_rpow (by linarith [hro.2.2.2.1.1] : τ ≠ 0)]
    · have hx_pos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) hx_pos_ne.symm
      have hpow : ((c / ε₀) * ζ ‖u‖) ≤ ‖x‖ ^ (τ - 1) := by
        have hbase : (((c / ε₀) * ζ ‖u‖) ^ (1 / (τ - 1))) ^ (τ - 1) ≤ ‖x‖ ^ (τ - 1) :=
          Real.rpow_le_rpow (Real.rpow_nonneg (mul_nonneg (div_nonneg hro.2.2.1.le hε₀.1.le)
            (hro.1.nonneg (norm_nonneg _))) _) hux hτ_sub.le
        rwa [← Real.rpow_mul (mul_nonneg (div_nonneg hro.2.2.1.le hε₀.1.le)
          (hro.1.nonneg (norm_nonneg _))), one_div_mul_cancel hτ_sub.ne', Real.rpow_one] at hbase
      have hmul := mul_le_mul_of_nonneg_left hpow (mul_nonneg hε₀.1.le hx_pos.le)
      have hrpow_add : ‖x‖ * ‖x‖ ^ (τ - 1) = ‖x‖ ^ τ := by
        calc ‖x‖ * ‖x‖ ^ (τ - 1) = ‖x‖ ^ (1 : ℝ) * ‖x‖ ^ (τ - 1) := by rw [Real.rpow_one]
          _ = ‖x‖ ^ (1 + (τ - 1)) := (Real.rpow_add hx_pos _ _).symm
          _ = ‖x‖ ^ τ := by ring_nf
      calc c * ‖x‖ * ζ ‖u‖ = ε₀ * ‖x‖ * ((c / ε₀) * ζ ‖u‖) := by
            have := hε₀.1.ne'; field_simp
        _ = (ε₀ * ‖x‖) * ((c / ε₀) * ζ ‖u‖) := rfl
        _ ≤ (ε₀ * ‖x‖) * ‖x‖ ^ (τ - 1) := by
            simpa only [mul_assoc] using hmul
        _ = ε₀ * (‖x‖ * ‖x‖ ^ (τ - 1)) := by ring
        _ = ε₀ * ‖x‖ ^ τ := by rw [hrpow_add]
  have hg0_le : g 0 ≤ -M * ⟪P x, x⟫_ℝ ^ σ₀ := by
    have hnorm_ge : μ₂ ^ (-(1 / 2 : ℝ)) * ⟪P x, x⟫_ℝ ^ (1 / 2 : ℝ) ≤ ‖x‖ :=
      hco.sqrt_inner_le_norm hμ₂_pos hP_le x
    have hpow_ge : (μ₂ ^ (-(1 / 2 : ℝ)) * ⟪P x, x⟫_ℝ ^ (1 / 2 : ℝ)) ^ τ ≤ ‖x‖ ^ τ :=
      Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg hμ₂_pos.le _)
        (Real.rpow_nonneg (hco.inner_nonneg x) _)) hnorm_ge (by linarith [hro.2.2.2.1.1])
    have hmul_pow : (μ₂ ^ (-(1 / 2 : ℝ)) * ⟪P x, x⟫_ℝ ^ (1 / 2 : ℝ)) ^ τ =
        μ₂ ^ (-σ₀) * ⟪P x, x⟫_ℝ ^ σ₀ := by
      rw [Real.mul_rpow (Real.rpow_nonneg hμ₂_pos.le _) (Real.rpow_nonneg (hco.inner_nonneg x) _),
        ← Real.rpow_mul hμ₂_pos.le, ← Real.rpow_mul (hco.inner_nonneg x)]
      congr 2 <;> dsimp only [σ₀] <;> ring
    have hbe_pos : 0 ≤ b - ε₀ := sub_nonneg.mpr hε₀.2.le
    calc g 0 = -b * ‖x‖ ^ τ + c * ‖x‖ * ζ ‖u‖ := hg0
      _ ≤ -b * ‖x‖ ^ τ + ε₀ * ‖x‖ ^ τ := add_le_add_right hux' (-b * ‖x‖ ^ τ)
      _ = -(b - ε₀) * ‖x‖ ^ τ := by ring
      _ ≤ -(b - ε₀) * (μ₂ ^ (-σ₀) * ⟪P x, x⟫_ℝ ^ σ₀) := by
          rw [neg_mul, neg_mul, neg_le_neg_iff]
          exact mul_le_mul_of_nonneg_left (hmul_pow ▸ hpow_ge) hbe_pos
      _ = -M * ⟪P x, x⟫_ℝ ^ σ₀ := by dsimp only [M]; ring
  exact hlimsup_le.trans (EReal.coe_le_coe_iff.mpr hg0_le)

/-- **Semilinear FTISS under structural dissipativity**: for a mild flow `sys` driven by a
$C_0$-semigroup `S` and continuous inputs satisfying `IsSemilinearStructuralBound`,
`V(x) := ⟨P x, x⟩` is an FTISS-LF and `sys` is FTISS (`sys.IsFTISS`). -/
theorem theorem2_isFTISS_of_structuralBound
    {sys : ControlFlow X U Uc}
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    {P : X →L[ℝ] X} {μ₁ : ℝ} (hco : IsCoerciveOperatorWith P μ₁) (hP : IsPositiveOperator P)
    {Ξ : ℝ → X → U → X} {ζ : ℝ → ℝ} {b c τ : ℝ}
    (hro : IsSemilinearStructuralBound (Uc := Uc) S P Ξ ζ b c τ)
    (hΞ : ContinuousOn (fun p : ℝ × X × U ↦ Ξ p.1 p.2.1 p.2.2) (Ici 0 ×ˢ univ ×ˢ univ))
    (hmild : IsMildFlow sys S Ξ)
    (hu_cont : ∀ u : Uc, Continuous (fun s : ℝ≥0 ↦ u s)) :
    IsFTISSLyapunovFunctional sys (fun x ↦ ⟪P x, x⟫_ℝ) ∧ sys.IsFTISS := by
  have hε₀ : b / 2 ∈ Ioo 0 b := ⟨half_pos hro.2.1, half_lt_self hro.2.1⟩
  have hLFWith := isFTISSLyapunovFunctionalWith_of_structuralBound S hco hP hro hΞ hmild hu_cont hε₀
  have hLF := hLFWith.isFTISSLyapunovFunctional
  exact ⟨hLF, sys.isFTISS_of_isFTISSLyapunovFunctional hLF⟩

/-- **Disturbance-free semilinear settling-time bound**: under `IsSemilinearStructuralBound` and
`‖u‖ = 0`, any trajectory reaches `0` by time `2 ‖P‖ ^ (τ / 2) / ((2 - τ) b) * V(x₀) ^ (1 - τ / 2)`.
-/
theorem remark1_settlingTime_le
    {sys : ControlFlow X U Uc}
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    {P : X →L[ℝ] X} {μ₁ : ℝ} (hco : IsCoerciveOperatorWith P μ₁) (hP : IsPositiveOperator P)
    {Ξ : ℝ → X → U → X} {ζ : ℝ → ℝ} {b c τ : ℝ}
    (hro : IsSemilinearStructuralBound (Uc := Uc) S P Ξ ζ b c τ)
    (hΞ : ContinuousOn (fun p : ℝ × X × U ↦ Ξ p.1 p.2.1 p.2.2) (Ici 0 ×ˢ univ ×ˢ univ))
    (hmild : IsMildFlow sys S Ξ)
    (hu_cont : ∀ u : Uc, Continuous (fun s : ℝ≥0 ↦ u s))
    (x₀ : X) {u : Uc} (hu : ‖u‖ = 0)
    {t : ℝ≥0}
    (ht : 2 * ‖P‖ ^ (τ / 2) / ((2 - τ) * b) * ⟪P x₀, x₀⟫_ℝ ^ (1 - τ / 2) ≤ (t : ℝ)) :
    sys.phi t x₀ u = 0 := by
  by_cases hX : Nontrivial X
  swap
  · have : Subsingleton X := not_nontrivial_iff_subsingleton.mp hX
    exact Subsingleton.elim _ _
  have ht_max :
      2 * max ‖P‖ μ₁ ^ (τ / 2) / ((2 - τ) * b) * ⟪P x₀, x₀⟫_ℝ ^ (1 - τ / 2) ≤ (t : ℝ) := by
    rwa [max_eq_left hco.le_opNorm]
  let μ₂ : ℝ := max ‖P‖ μ₁
  let Tstar : ℝ := 2 * μ₂ ^ (τ / 2) / ((2 - τ) * b) * ⟪P x₀, x₀⟫_ℝ ^ (1 - τ / 2)
  have hμ₂_pos : 0 < μ₂ := lt_of_lt_of_le hco.1 (le_max_right _ _)
  have h2mτ : 0 < 2 - τ := sub_pos.mpr hro.2.2.2.1.2
  have hVnn : 0 ≤ ⟪P x₀, x₀⟫_ℝ := hco.inner_nonneg x₀
  rcases hVnn.eq_or_lt with hV0 | hVpos
  · have h_zero : ftissSettlingTime ((b - b / 2) * μ₂ ^ (-(τ / 2))) (τ / 2) ⟪P x₀, x₀⟫_ℝ = 0 := by
      rw [ftissSettlingTime_def, ← hV0, Real.zero_rpow (by linarith [hro.2.2.2.1.2]), zero_div]
    have hLFWith := isFTISSLyapunovFunctionalWith_of_structuralBound S hco hP hro hΞ hmild hu_cont
      ⟨half_pos hro.2.1, half_lt_self hro.2.1⟩
    exact phi_eq_zero_of_ge_settlingTime hLFWith x₀ hu (h_zero ▸ t.coe_nonneg)
  · have hTstar_pos : 0 < Tstar := by
      dsimp only [Tstar]
      have h1 : 0 < μ₂ ^ (τ / 2) := Real.rpow_pos_of_pos hμ₂_pos _
      have h2 : 0 < ⟪P x₀, x₀⟫_ℝ ^ (1 - τ / 2) := Real.rpow_pos_of_pos hVpos _
      have h3 : 0 < b := hro.2.1
      positivity
    have h_zero_gt : ∀ s : ℝ≥0, Tstar < (s : ℝ) → sys.phi s x₀ u = 0 := by
      intro s hs
      have hdiff_pos : 0 < (s : ℝ) - Tstar := sub_pos.mpr hs
      have hs_pos : 0 < (s : ℝ) := hTstar_pos.trans hs
      have hb_pos : 0 < b := hro.2.1
      let ε₀ : ℝ := min (b / 2) (b * ((s : ℝ) - Tstar) / (2 * (s : ℝ)))
      have hε₀_mem : ε₀ ∈ Ioo 0 b := ⟨lt_min (half_pos hb_pos) (by positivity),
        (min_le_left _ _).trans_lt (half_lt_self hb_pos)⟩
      have hε₀_le : ε₀ ≤ b * ((s : ℝ) - Tstar) / (2 * (s : ℝ)) := min_le_right _ _
      have hbe_pos : 0 < b - ε₀ := sub_pos.mpr hε₀_mem.2
      have hT_eq : ftissSettlingTime ((b - ε₀) * μ₂ ^ (-(τ / 2))) (τ / 2) ⟪P x₀, x₀⟫_ℝ =
          (b / (b - ε₀)) * Tstar := by
        rw [ftissSettlingTime_def, show (1 : ℝ) - τ / 2 = (2 - τ) / 2 by ring,
          Real.rpow_neg hμ₂_pos.le]
        dsimp only [Tstar]
        field_simp [hbe_pos.ne', hb_pos.ne', h2mτ.ne',
          (Real.rpow_pos_of_pos hμ₂_pos (τ / 2)).ne']
      have h_bound : (b / (b - ε₀)) * Tstar ≤ (s : ℝ) := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hbe_pos]
        have h1 : 2 * (s : ℝ) * ε₀ ≤ b * ((s : ℝ) - Tstar) :=
          (le_div_iff₀' (by positivity)).mp hε₀_le
        have h2 : ε₀ * (s : ℝ) ≤ b * ((s : ℝ) - Tstar) := by nlinarith [hε₀_mem.1.le, hs_pos]
        linarith
      have hLFWith := isFTISSLyapunovFunctionalWith_of_structuralBound S hco hP hro hΞ hmild hu_cont
        hε₀_mem
      exact phi_eq_zero_of_ge_settlingTime hLFWith x₀ hu (hT_eq ▸ h_bound)
    rcases lt_or_eq_of_le ht_max with hgt | heq
    · exact h_zero_gt t hgt
    · let seq : ℕ → ℝ≥0 := fun n ↦ t + 1 / ((n : ℝ≥0) + 1)
      have hseq_gt : ∀ n : ℕ, Tstar < (seq n : ℝ) := fun n ↦ by
        have hT_eq : Tstar = (t : ℝ) := heq
        rw [hT_eq]
        simp only [seq, NNReal.coe_add, NNReal.coe_div, NNReal.coe_one, NNReal.coe_natCast]
        exact lt_add_of_pos_right _ (by positivity)
      have hseq_tend : Tendsto seq atTop (𝓝 t) := by
        rw [← NNReal.tendsto_coe]
        have h0 := (tendsto_const_nhds (x := (t : ℝ))).add
          tendsto_one_div_add_atTop_nhds_zero_nat
        rw [add_zero] at h0
        exact h0.congr fun n ↦ by simp [seq, one_div]
      have hphi_tend : Tendsto (fun n ↦ sys.phi (seq n) x₀ u) atTop (𝓝 (sys.phi t x₀ u)) :=
        (sys.continuous_phi x₀ u).continuousAt.tendsto.comp hseq_tend
      have hphi_zero : Tendsto (fun n ↦ sys.phi (seq n) x₀ u) atTop (𝓝 (0 : X)) :=
        tendsto_const_nhds.congr fun n ↦ (h_zero_gt (seq n) (hseq_gt n)).symm
      exact tendsto_nhds_unique hphi_tend hphi_zero

end Theorem2

/-! ### 5. Clarifications on Theorem 2 (`README.md#formalization-notes` Witnesses) -/

section Counterexamples

/-- **Finite-time blow-up without growth or dissipative sign**: on `X = ℝ` with immediately compact
semigroup `S(t) = e^{-t} id` (generator `A = -id`), the continuous nonlinearity `Ξ(t, x, u) = x²`
is continuous on `[0, ∞) × ℝ × ℝ`, yet from `x₀ = 2` there is no global mild solution on `[0, ∞)`
(since `1 / (e^t x(t)) + 1 - e^{-t} = 1/2` forces blow-up at `t = log 2`). -/
theorem finiteTimeBlowup_example_not_globalMildSolution :
    let S : TauCeti.Semigroups.StronglyContinuousSemigroup ℝ :=
      TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded (-ContinuousLinearMap.id ℝ ℝ)
    let Ξ : ℝ → ℝ → ℝ → ℝ := fun _ x _ ↦ x ^ 2
    S.IsImmediatelyCompact ∧
      ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ Ξ p.1 p.2.1 p.2.2) (Ici 0 ×ˢ univ ×ˢ univ) ∧
      ¬ ∃ x : ℝ → ℝ, IsSemilinearMildSolution S (fun s y ↦ Ξ s y 0) 2 x := by
  intro S Ξ
  refine ⟨?_, ?_, ?_⟩
  · rw [TauCeti.Semigroups.StronglyContinuousSemigroup.isImmediatelyCompact_iff_forall_pos]
    intro t _
    have hfg : (S.realOperator t : ℝ →ₗ[ℝ] ℝ).HasFiniteRange := by
      change Submodule.FG ((S.realOperator t : ℝ →ₗ[ℝ] ℝ).range)
      exact Module.Finite.fg_top.of_le le_top
    exact hfg.isCompactOperator
  · exact (continuous_snd.fst.pow 2).continuousOn
  · rintro ⟨x, hx⟩
    have hx_cont : ContinuousOn x (Ici 0) := hx.continuousOn
    have hS_op : ∀ s : ℝ, 0 ≤ s → ∀ y : ℝ, S.realOperator s y = Real.exp (-s) * y := by
      intro s hs y
      rw [TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def]
      change (TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded
        (-ContinuousLinearMap.id ℝ ℝ)) (Real.toNNReal s) y = _
      rw [TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded_apply,
        Real.coe_toNNReal s hs, smul_neg, ← neg_smul]
      change (NormedSpace.exp ((-s) • (1 : ℝ →L[ℝ] ℝ))) y = Real.exp (-s) * y
      have hexp : NormedSpace.exp ((-s) • (1 : ℝ →L[ℝ] ℝ)) =
          (Real.exp (-s)) • (1 : ℝ →L[ℝ] ℝ) := by
        rw [← Algebra.algebraMap_eq_smul_one, ← NormedSpace.algebraMap_exp_comm,
          Real.exp_eq_exp_ℝ, Algebra.algebraMap_eq_smul_one]
      rw [hexp, smul_apply]
      change Real.exp (-s) • ContinuousLinearMap.id ℝ ℝ y = Real.exp (-s) * y
      rw [ContinuousLinearMap.id_apply, smul_eq_mul]
    let z : ℝ → ℝ := fun t ↦ Real.exp t * x t
    have hz_eq : ∀ t : ℝ, 0 ≤ t → z t = 2 + ∫ s in (0 : ℝ)..t, Real.exp s * (x s) ^ 2 := by
      intro t ht
      have hm := hx.eq_duhamel ht
      rw [S.duhamel_apply, hS_op t ht 2] at hm
      have hint_eq : ∫ s in Ioc 0 t, S.realOperator (t - s) (x s ^ 2) =
          Real.exp (-t) * ∫ s in (0 : ℝ)..t, Real.exp s * (x s) ^ 2 := by
        rw [← intervalIntegral.integral_of_le ht, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        have hs' : s ∈ Icc 0 t := uIcc_of_le ht ▸ hs
        rw [hS_op (t - s) (sub_nonneg.mpr hs'.2) (x s ^ 2)]
        rw [← mul_assoc, ← Real.exp_add]
        ring_nf
      dsimp only [z]
      rw [hm, hint_eq]
      calc Real.exp t *
              (Real.exp (-t) * 2 + Real.exp (-t) * ∫ s in (0 : ℝ)..t, Real.exp s * x s ^ 2)
          = (Real.exp t * Real.exp (-t)) * 2 +
              (Real.exp t * Real.exp (-t)) * ∫ s in (0 : ℝ)..t, Real.exp s * x s ^ 2 := by ring
        _ = 2 + ∫ s in (0 : ℝ)..t, Real.exp s * x s ^ 2 := by
            rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, one_mul]
    have hz_deriv : ∀ t : ℝ, 0 ≤ t →
        HasDerivWithinAt z (Real.exp (-t) * (z t) ^ 2) (Ici 0) t := by
      intro t ht
      let g : ℝ → ℝ := fun s ↦ Real.exp s * (x s) ^ 2
      have hg_cont : ContinuousOn g (Ici 0) :=
        Real.continuous_exp.continuousOn.mul (hx_cont.pow 2)
      have hi : IntervalIntegrable g volume 0 t :=
        (hg_cont.mono (uIcc_of_le ht ▸ Icc_subset_Ici_self)).intervalIntegrable
      have h_int_deriv : HasDerivWithinAt (fun r ↦ 2 + ∫ s in (0 : ℝ)..r, g s) (g t) (Ici 0) t := by
        have hprim : HasDerivWithinAt (fun r ↦ ∫ s in (0 : ℝ)..r, g s) (g t) (Ici 0) t := by
          rcases ht.eq_or_lt with rfl | ht_pos
          · exact intervalIntegral.integral_hasDerivWithinAt_right hi
              ((hg_cont.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter_nhdsWithin
                measurableSet_Ioi 0) ((hg_cont 0 self_mem_Ici).mono Ioi_subset_Ici_self)
          · exact (intervalIntegral.integral_hasDerivAt_right hi
              ((hg_cont.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi t ht_pos)
              ((hg_cont t ht_pos.le).continuousAt (Ici_mem_nhds ht_pos))).hasDerivWithinAt
        simpa using hprim.const_add 2
      have hgt_eq : g t = Real.exp (-t) * (z t) ^ 2 := by
        dsimp only [g, z]
        have hexp1 : Real.exp (-t) * Real.exp t = 1 := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        calc Real.exp t * x t ^ 2
            = (Real.exp (-t) * Real.exp t) * (Real.exp t * x t ^ 2) := by
              rw [hexp1, one_mul]
          _ = Real.exp (-t) * (Real.exp t * x t) ^ 2 := by ring
      rw [← hgt_eq]
      exact h_int_deriv.congr (fun s hs ↦ hz_eq s hs) (hz_eq t ht)
    have hz_ge2 : ∀ t : ℝ, 0 ≤ t → 2 ≤ z t := fun t ht ↦ by
      rw [hz_eq t ht]
      have hnn : 0 ≤ ∫ s in (0 : ℝ)..t, Real.exp s * x s ^ 2 :=
        intervalIntegral.integral_nonneg ht fun s _ ↦ mul_nonneg (Real.exp_pos s).le (sq_nonneg _)
      linarith
    let w : ℝ → ℝ := fun t ↦ (z t)⁻¹ + (1 - Real.exp (-t))
    have hw_deriv : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt w 0 (Ici 0) t := by
      intro t ht
      have hz_ne : z t ≠ 0 := (by linarith [hz_ge2 t ht] : 0 < z t).ne'
      have hinv := (hz_deriv t ht).inv hz_ne
      have hexp : HasDerivWithinAt (fun s : ℝ ↦ 1 - Real.exp (-s)) (Real.exp (-t)) (Ici 0) t := by
        have h1 := ((hasDerivAt_neg t).exp).hasDerivWithinAt (s := Ici 0)
        have h2 := (hasDerivWithinAt_const t (Ici 0) (1 : ℝ)).sub h1
        have h3 : (0 : ℝ) - Real.exp (-t) * (-1) = Real.exp (-t) := by ring
        rw [h3] at h2
        exact h2
      have hsum := HasDerivWithinAt.add hinv hexp
      have hval : -(Real.exp (-t) * z t ^ 2) / z t ^ 2 + Real.exp (-t) = 0 := by
        field_simp [pow_ne_zero 2 hz_ne]; ring
      exact hval ▸ hsum
    have hlog_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hw_diff : DifferentiableOn ℝ w (Ioo 0 (Real.log 2)) := fun s hs ↦
      ((hw_deriv s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1)).differentiableAt.differentiableWithinAt
    have hw_deriv_zero : Set.EqOn (deriv w) 0 (Ioo 0 (Real.log 2)) := fun s hs ↦
      ((hw_deriv s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1)).deriv
    have hw_cont : ContinuousOn w (Icc 0 (Real.log 2)) := fun s hs ↦
      ((hz_deriv s hs.1).continuousWithinAt.mono Icc_subset_Ici_self).inv₀
        (by linarith [hz_ge2 s hs.1]) |>.add
        ((continuousOn_const.sub (Real.continuous_exp.comp continuous_neg).continuousOn) s hs)
    have hw_const : w (Real.log 2) = w 0 := by
      have hmid : ∀ s ∈ Ioo 0 (Real.log 2), w s = w (Real.log 2 / 2) := fun s hs ↦
        isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo hw_diff hw_deriv_zero hs
          ⟨half_pos hlog_pos, half_lt_self hlog_pos⟩
      have htend0 : Tendsto w (𝓝[>] 0) (𝓝 (w 0)) := by
        have hmem : Icc (0 : ℝ) (Real.log 2) ∈ 𝓝[>] 0 := by
          filter_upwards [Ioo_mem_nhdsGT hlog_pos] with s hs
          exact ⟨hs.1.le, hs.2.le⟩
        exact (hw_cont 0 ⟨le_rfl, hlog_pos.le⟩).tendsto.mono_left
          (le_inf nhdsWithin_le_nhds (Filter.le_principal_iff.mpr hmem))
      have htendL : Tendsto w (𝓝[<] (Real.log 2)) (𝓝 (w (Real.log 2))) := by
        have hmem : Icc (0 : ℝ) (Real.log 2) ∈ 𝓝[<] (Real.log 2) := by
          filter_upwards [Ioo_mem_nhdsLT hlog_pos] with s hs
          exact ⟨hs.1.le, hs.2.le⟩
        exact (hw_cont (Real.log 2) ⟨hlog_pos.le, le_rfl⟩).tendsto.mono_left
          (le_inf nhdsWithin_le_nhds (Filter.le_principal_iff.mpr hmem))
      let c := w (Real.log 2 / 2)
      have hconst_0 : Tendsto w (𝓝[>] 0) (𝓝 c) :=
        tendsto_const_nhds.congr' (by
          filter_upwards [Ioo_mem_nhdsGT hlog_pos] with s hs
          exact (hmid s hs).symm)
      have hconst_L : Tendsto w (𝓝[<] (Real.log 2)) (𝓝 c) :=
        tendsto_const_nhds.congr' (by
          filter_upwards [Ioo_mem_nhdsLT hlog_pos] with s hs
          exact (hmid s hs).symm)
      exact (tendsto_nhds_unique htendL hconst_L).trans (tendsto_nhds_unique htend0 hconst_0).symm
    have hw0 : w 0 = 1 / 2 := by
      have hz0 : z 0 = 2 := by simp [hz_eq 0 le_rfl]
      simp [w, hz0]
    have hwlog : w (Real.log 2) = (z (Real.log 2))⁻¹ + 1 / 2 := by
      dsimp only [w]
      rw [Real.exp_neg, Real.exp_log zero_lt_two]
      norm_num
    rw [hw0, hwlog] at hw_const
    have hinv0 : (z (Real.log 2))⁻¹ = 0 := by linarith
    have hz_pos : 0 < z (Real.log 2) := by linarith [hz_ge2 (Real.log 2) hlog_pos.le]
    exact (inv_pos.mpr hz_pos).ne' hinv0

/-- **Bounded vs. unbounded continuous controls**: there exists `u : ℝ≥0 →ᵇ ℝ` with `u 0 = 0` and
`‖u‖ = 1` (showing structural bounds on `‖u‖` cannot be reduced to `u 0`), and there exists a
continuous function `v : ℝ≥0 → ℝ` that is unbounded on `ℝ≥0`. -/
theorem unboundedContinuousControl_counterexample_theorem2 :
    (∃ u : ℝ≥0 →ᵇ ℝ, u 0 = 0 ∧ ‖u‖ = 1) ∧
      ∃ v : ℝ≥0 → ℝ, Continuous v ∧ ¬ BddAbove (range (fun t : ℝ≥0 ↦ ‖v t‖)) := by
  let u0 : ℝ≥0 →ᵇ ℝ :=
    ⟨⟨fun t ↦ min (t : ℝ) 1, (NNReal.continuous_coe).min continuous_const⟩, 1,
      fun s t ↦ by
        rw [Real.dist_eq]
        have h1 : 0 ≤ min (s : ℝ) 1 := le_min s.coe_nonneg zero_le_one
        have h2 : 0 ≤ min (t : ℝ) 1 := le_min t.coe_nonneg zero_le_one
        have h3 : min (s : ℝ) 1 ≤ 1 := min_le_right _ _
        have h4 : min (t : ℝ) 1 ≤ 1 := min_le_right _ _
        exact abs_le.mpr ⟨by linarith, by linarith⟩⟩
  refine ⟨⟨u0, by simp [u0], ?_⟩, ⟨fun t ↦ (t : ℝ), NNReal.continuous_coe, ?_⟩⟩
  · apply le_antisymm
    · refine (BoundedContinuousFunction.norm_le zero_le_one).mpr fun t ↦ ?_
      change ‖min (t : ℝ) 1‖ ≤ 1
      rw [Real.norm_of_nonneg (le_min t.coe_nonneg zero_le_one)]
      exact min_le_right _ _
    · have h1 := BoundedContinuousFunction.norm_coe_le_norm u0 (1 : ℝ≥0)
      simpa [u0] using h1
  · rintro ⟨B, hB⟩
    let t₀ : ℝ≥0 := ⟨max (B + 1) 0, le_max_right _ _⟩
    have hlt : ‖(t₀ : ℝ)‖ ≤ B := hB ⟨t₀, rfl⟩
    have hnorm : ‖(t₀ : ℝ)‖ = max (B + 1) 0 := Real.norm_of_nonneg (le_max_right _ _)
    rw [hnorm] at hlt
    linarith [le_max_left (B + 1) 0]

/-- **Non-commuting `P` and `P A + A^* P`**: on `X = ℝ²`, even when `A = -I + 3 J` is dissipative
(`⟨A x, x⟩ = -‖x‖²`) and `P = diag(1, 4)` is positive and coercive (`μ₁ = 1`), the symmetric form
`P A + A^* P` can take strictly positive values (`⟨(P A + A^* P) x, x⟩ = 5 > 0` at `x = (1, -1/2)`),
showing that `IsSemilinearStructuralBound` is a joint condition on `(P, A, Ξ)`. -/
theorem noncommutingPositive_operator_counterexample_ro :
    ∃ (A P : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)),
      IsPositiveOperator P ∧
      IsCoerciveOperatorWith P 1 ∧
      (∀ x : EuclideanSpace ℝ (Fin 2), ⟪A x, x⟫_ℝ = -‖x‖ ^ 2) ∧
      ∃ x : EuclideanSpace ℝ (Fin 2), 0 < ⟪(P.comp A + A.adjoint.comp P) x, x⟫_ℝ := by
  let e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] (Fin 2 → ℝ) :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)
  let A_mat : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun v ↦ ![ -v 0 + 3 * v 1, -3 * v 0 - v 1 ]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c u ↦ by ext i; fin_cases i <;> simp <;> ring }
  let P_mat : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun v ↦ ![ v 0, 4 * v 1 ]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun c u ↦ by ext i; fin_cases i <;> simp [mul_left_comm] }
  let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    e.symm.toContinuousLinearMap.comp
      ((A_mat.toContinuousLinearMap).comp e.toContinuousLinearMap)
  let P : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    e.symm.toContinuousLinearMap.comp
      ((P_mat.toContinuousLinearMap).comp e.toContinuousLinearMap)
  have hP0 : ∀ x : EuclideanSpace ℝ (Fin 2), (P x) 0 = x 0 := fun _ ↦ rfl
  have hP1 : ∀ x : EuclideanSpace ℝ (Fin 2), (P x) 1 = 4 * x 1 := fun _ ↦ rfl
  have hA0 : ∀ x : EuclideanSpace ℝ (Fin 2), (A x) 0 = -x 0 + 3 * x 1 := fun _ ↦ rfl
  have hA1 : ∀ x : EuclideanSpace ℝ (Fin 2), (A x) 1 = -3 * x 0 - x 1 := fun _ ↦ rfl
  have hP_inner : ∀ x y : EuclideanSpace ℝ (Fin 2), ⟪P x, y⟫_ℝ = x 0 * y 0 + 4 * x 1 * y 1 := by
    intro x y
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [hP0, hP1, RCLike.inner_apply, conj_trivial]
    ring
  have hA_inner : ∀ x y : EuclideanSpace ℝ (Fin 2),
      ⟪A x, y⟫_ℝ = (-x 0 + 3 * x 1) * y 0 + (-3 * x 0 - x 1) * y 1 := by
    intro x y
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [hA0, hA1, RCLike.inner_apply, conj_trivial]
    ring
  have hP_sa : ContinuousLinearMap.adjoint P = P := by
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_right ℝ
    intro y
    rw [ContinuousLinearMap.adjoint_inner_left, real_inner_comm (P y) x, hP_inner y x, hP_inner x y]
    ring
  have hP_pos : IsPositiveOperator P := by
    refine ⟨?_, fun x hx ↦ ?_⟩
    · rw [ContinuousLinearMap.isSelfAdjoint_iff', hP_sa]
    · rw [hP_inner]
      have hnorm : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two] at hnorm
      simp only [Real.norm_eq_abs, sq_abs] at hnorm
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  have hP_co : IsCoerciveOperatorWith P 1 := by
    refine ⟨one_pos, fun x ↦ ?_⟩
    rw [one_mul, hP_inner, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  have hA_diss : ∀ x : EuclideanSpace ℝ (Fin 2), ⟪A x, x⟫_ℝ = -‖x‖ ^ 2 := fun x ↦ by
    rw [hA_inner, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    ring
  let x₀ : EuclideanSpace ℝ (Fin 2) := e.symm ![1, -(1 / 2)]
  refine ⟨A, P, hP_pos, hP_co, hA_diss, x₀, ?_⟩
  have hx₀_0 : x₀.ofLp 0 = 1 := rfl
  have hx₀_1 : x₀.ofLp 1 = -(1 / 2) := rfl
  have h_eval : ⟪(P.comp A + A.adjoint.comp P) x₀, x₀⟫_ℝ = 5 := by
    calc ⟪(P.comp A + A.adjoint.comp P) x₀, x₀⟫_ℝ
        = ⟪P (A x₀), x₀⟫_ℝ + ⟪A.adjoint (P x₀), x₀⟫_ℝ := by
            simp [ContinuousLinearMap.comp_apply, inner_add_left]
      _ = ⟪P (A x₀), x₀⟫_ℝ + ⟪P x₀, A x₀⟫_ℝ := by
            rw [ContinuousLinearMap.adjoint_inner_left]
      _ = 2 * ⟪P (A x₀), x₀⟫_ℝ := by
            have hsym : ⟪P x₀, A x₀⟫_ℝ = ⟪P (A x₀), x₀⟫_ℝ := by
              calc ⟪P x₀, A x₀⟫_ℝ = ⟪x₀, ContinuousLinearMap.adjoint P (A x₀)⟫_ℝ :=
                    (ContinuousLinearMap.adjoint_inner_right P x₀ (A x₀)).symm
                _ = ⟪x₀, P (A x₀)⟫_ℝ := by rw [hP_sa]
                _ = ⟪P (A x₀), x₀⟫_ℝ := real_inner_comm _ _
            rw [hsym]; ring
      _ = 2 * ⟪A x₀, P x₀⟫_ℝ := by
            congr 1
            calc ⟪P (A x₀), x₀⟫_ℝ = ⟪A x₀, ContinuousLinearMap.adjoint P x₀⟫_ℝ :=
                  (ContinuousLinearMap.adjoint_inner_right P (A x₀) x₀).symm
              _ = ⟪A x₀, P x₀⟫_ℝ := by rw [hP_sa]
      _ = 2 * ((-x₀.ofLp 0 + 3 * x₀.ofLp 1) * (P x₀).ofLp 0 +
            (-3 * x₀.ofLp 0 - x₀.ofLp 1) * (P x₀).ofLp 1) := by
            rw [hA_inner x₀ (P x₀)]
      _ = 2 * ((-x₀.ofLp 0 + 3 * x₀.ofLp 1) * x₀.ofLp 0 +
            (-3 * x₀.ofLp 0 - x₀.ofLp 1) * (4 * x₀.ofLp 1)) := by
            have hp0 : (P x₀).ofLp 0 = x₀.ofLp 0 := hP0 x₀
            have hp1 : (P x₀).ofLp 1 = 4 * x₀.ofLp 1 := hP1 x₀
            rw [hp0, hp1]
      _ = 2 * ((-1 + 3 * -(1 / 2)) * 1 + (-3 * 1 - -(1 / 2)) * (4 * -(1 / 2))) := by
            rw [hx₀_0, hx₀_1]
      _ = 5 := by norm_num
  rw [h_eval]
  norm_num

end Counterexamples

end Papers.arxiv_2408_10378

