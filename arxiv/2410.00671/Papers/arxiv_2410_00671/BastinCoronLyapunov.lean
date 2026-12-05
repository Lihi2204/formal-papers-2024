module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Gugat, "New Lyapunov functions for
   systems with source terms", arXiv:2410.00671, https://arxiv.org/abs/2410.00671. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.HyperbolicWeights
public import Papers.arxiv_2410_00671.BastinCoronStability

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Lyapunov Stability and Instability Criteria for the Bastin--Coron System

This module formalizes Sections 2.1, 4, and 5 of Martin Gugat, *New Lyapunov functions for systems
with source terms* (`arXiv:2410.00671`):

- **Section 2.1 (`\label{proposition1a}`, `\eqref{alteschranke}`)**:
  - `HyperbolicBalance.bastinCoron_exp_stabilization` (Proposition 2): exponential stabilization
    via exponential weights when $|k| \le e^{-\lambda L}$ and
    $\mathcal{M} < \frac{\lambda}{1 + e^{2\lambda L}}$.
  - `HyperbolicBalance.bastinCoron_exp_weight_limit_eq` (`\eqref{alteschranke}`): exact supremum
    $\sup_{z > 0} \frac{z}{1 + e^{2z}} = \frac{W_0(e^{-1})}{2} \in (0.139, 0.140)$.
- **Section 3 (`\label{lemma1}`, `\eqref{quationt23022024}`)**:
  - `HyperbolicBalance.hyperbolicWeight_lemma1`: 1-to-1 paper-namespace recall of parts (a)--(e)
    and `\eqref{quationt23022024}` of Lemma 1 from
    `PaperLib.Analysis.SpecialFunctions.HyperbolicWeights`.
- **Section 4 (`\label{proposition1b}`, `\eqref{10072023}`--`\eqref{10072023xyz}`)**:
  - `HyperbolicBalance.bastinCoron_hyperbolic_stabilization_of_params` and
    `HyperbolicBalance.bastinCoron_hyperbolic_stabilization` (Proposition 3): exponential
    stabilization via hyperbolic weights $h_\pm(\upsilon, \psi, x - L)$ for
    $\mathcal{M} L < \frac{1}{2}$ and small feedback gain $|k|$.
- **Section 5**:
  - `HyperbolicBalance.bastinCoron_affine_energy_monotone` and
    `HyperbolicBalance.bastinCoron_affine_instability` (Proposition 4): non-decreasing affine
    Lyapunov energy and failure of exponential stability when $\mathcal{M} L < \frac{1}{2}$ and
    $k^2 \ge \frac{1 + 2\mathcal{M} L}{1 - 2\mathcal{M} L}$.

## Source correspondence

- `main.tex`:
  - Section 2.1, Proposition 2, `\eqref{alteschranke}`:
    `bastinCoron_exp_stabilization`, `bastinCoron_exp_weight_limit_eq`.
  - Section 3, Lemma 1, `\eqref{quationt23022024}`:
    `hyperbolicWeight_lemma1`.
  - Section 4, Proposition 3, `\eqref{lyapdefi}`, `\eqref{10072023}`,
    `\eqref{10072023xyz}`:
    `bastinCoron_hyperbolic_stabilization_of_params`, `bastinCoron_hyperbolic_stabilization`.
  - Section 5, Proposition 4:
    `bastinCoron_affine_energy_monotone`, `bastinCoron_affine_instability`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set TopologicalSpace
open scoped InnerProductSpace ENNReal Topology

namespace Papers.arxiv_2410_00671.HyperbolicBalance

/-! ### 3. Section 2.1 Proposition 2 & `\eqref{alteschranke}` -/

private lemma mulBounded_of_cont {L : ℝ} {w : ℝ → ℝ} (hw : ContinuousOn w (Set.Icc 0 L)) :
    ∃ (C : ℝ) (_ : AEStronglyMeasurable w (volume.restrict (Set.Ioc 0 L)))
      (_ : ∀ᵐ y ∂(volume.restrict (Set.Ioc 0 L)), |w y| ≤ C), True := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hw
  exact ⟨C, (hw.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc, by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    simpa [Real.norm_eq_abs] using hC y (Set.Ioc_subset_Icc_self hy), trivial⟩

private lemma integrable_Ioc_mul_sq' {L : ℝ} {w : ℝ → ℝ}
    (hw : ContinuousOn w (Set.Icc 0 L)) (u : IntervalL2 0 L) :
    Integrable (fun y ↦ w y * (u y) ^ 2) (volume.restrict (Set.Ioc 0 L)) := by
  obtain ⟨_, hm, hb, _⟩ := mulBounded_of_cont hw
  refine (L2.integrable_inner (𝕜 := ℝ) (mulBoundedL2 w hm hb u) u).congr ?_
  filter_upwards [coeFn_mulBoundedL2 w hm hb u] with y hy
  rw [hy, RCLike.inner_apply, conj_trivial]; ring

private lemma integrable_Ioc_mul_mul' {L : ℝ} {w : ℝ → ℝ}
    (hw : ContinuousOn w (Set.Icc 0 L)) (u v : IntervalL2 0 L) :
    Integrable (fun y ↦ w y * u y * v y) (volume.restrict (Set.Ioc 0 L)) := by
  obtain ⟨_, hm, hb, _⟩ := mulBounded_of_cont hw
  refine (L2.integrable_inner (𝕜 := ℝ) (mulBoundedL2 w hm hb u) v).congr ?_
  filter_upwards [coeFn_mulBoundedL2 w hm hb u] with y hy
  rw [hy, RCLike.inner_apply, conj_trivial]; ring

private lemma integral_sq_eq_norm_sq' {L : ℝ} (u : IntervalL2 0 L) :
    ∫ y in Set.Ioc (0 : ℝ) L, (u y) ^ 2 = ‖u‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (.of_forall fun y ↦ by simp [sq])

private lemma linearPMap_apply_eq_of_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    {T₁ T₂ : E →ₗ.[ℝ] E} (h : T₁ = T₂) {x : E} (hx₁ : x ∈ T₁.domain) (hx₂ : x ∈ T₂.domain) :
    T₁ ⟨x, hx₁⟩ = T₂ ⟨x, hx₂⟩ := by
  subst h; rfl

private lemma hasDerivWithinAt_and_derivWithin_le_of_bound {L M k s B : ℝ} (hL : 0 < L)
    {wPos wNeg : ℝ → ℝ} (hwPos : ContDiff ℝ 1 wPos) (hwNeg : ContDiff ℝ 1 wNeg)
    {x₀ : BastinCoronState L} (hx₀ : x₀ ∈ bastinCoronDomain hL k) (hs : s ∈ Set.Ici 0)
    (hxdom : (bastinCoronSemigroup hL M k).realOperator s x₀ ∈ bastinCoronDomain hL k)
    (hB : ((1 / 2) * ∫ y in (0 : ℝ)..L,
        (deriv wPos y * (TauCeti.W1p.value (domainFstW1p hL hxdom) y) ^ 2 -
          deriv wNeg y * (TauCeti.W1p.value (domainSndW1p hL hxdom) y) ^ 2 -
          2 * M * (wPos y + wNeg y) *
            TauCeti.W1p.value (domainFstW1p hL hxdom) y *
            TauCeti.W1p.value (domainSndW1p hL hxdom) y)) +
        (1 / 2) * ((wNeg L - wPos L) *
          (TauCeti.W1p.intervalTraceL hL (domainFstW1p hL hxdom)).2 ^ 2 +
          (wPos 0 * k ^ 2 - wNeg 0) *
            (TauCeti.W1p.intervalTraceL hL (domainSndW1p hL hxdom)).1 ^ 2) ≤ B) :
    HasDerivWithinAt
      (fun τ ↦ weightedBastinCoronEnergy L wPos wNeg
        ((bastinCoronSemigroup hL M k).realOperator τ x₀))
      (derivWithin
        (fun τ ↦ weightedBastinCoronEnergy L wPos wNeg
          ((bastinCoronSemigroup hL M k).realOperator τ x₀))
        (Set.Ici 0) s)
      (Set.Ici 0) s ∧
    derivWithin
      (fun τ ↦ weightedBastinCoronEnergy L wPos wNeg
        ((bastinCoronSemigroup hL M k).realOperator τ x₀))
      (Set.Ici 0) s ≤ B := by
  let S := bastinCoronSemigroup hL M k
  have hx₀_S : x₀ ∈ S.domain := by rwa [bastinCoronSemigroup_domain]
  have horb := S.realOperator_hasDerivWithinAt_Ici ⟨x₀, hx₀_S⟩ hs
  have hgen : S.generator ⟨S.realOperator s x₀,
      by rw [S.generator_domain]; exact S.realOperator_mem_domain hx₀_S⟩ =
      bastinCoronOp hL M k ⟨S.realOperator s x₀, bastinCoronOp_domain hL M k ▸ hxdom⟩ :=
    linearPMap_apply_eq_of_eq (bastinCoronSemigroup_generator hL M k) _ _
  rw [hgen] at horb
  have hEd := hasDerivWithinAt_weightedBastinCoronEnergy hL hwPos hwNeg hxdom horb
  have hdw_eq := hEd.derivWithin (uniqueDiffOn_Ici 0 s hs)
  exact ⟨hdw_eq ▸ hEd, hdw_eq ▸ hB⟩

private lemma hasDerivWithinAt_and_derivWithin_ge_of_bound {L M k s B : ℝ} (hL : 0 < L)
    {wPos wNeg : ℝ → ℝ} (hwPos : ContDiff ℝ 1 wPos) (hwNeg : ContDiff ℝ 1 wNeg)
    {x₀ : BastinCoronState L} (hx₀ : x₀ ∈ bastinCoronDomain hL k) (hs : s ∈ Set.Ici 0)
    (hxdom : (bastinCoronSemigroup hL M k).realOperator s x₀ ∈ bastinCoronDomain hL k)
    (hB : B ≤ ((1 / 2) * ∫ y in (0 : ℝ)..L,
        (deriv wPos y * (TauCeti.W1p.value (domainFstW1p hL hxdom) y) ^ 2 -
          deriv wNeg y * (TauCeti.W1p.value (domainSndW1p hL hxdom) y) ^ 2 -
          2 * M * (wPos y + wNeg y) *
            TauCeti.W1p.value (domainFstW1p hL hxdom) y *
            TauCeti.W1p.value (domainSndW1p hL hxdom) y)) +
        (1 / 2) * ((wNeg L - wPos L) *
          (TauCeti.W1p.intervalTraceL hL (domainFstW1p hL hxdom)).2 ^ 2 +
          (wPos 0 * k ^ 2 - wNeg 0) *
            (TauCeti.W1p.intervalTraceL hL (domainSndW1p hL hxdom)).1 ^ 2)) :
    HasDerivWithinAt
      (fun τ ↦ weightedBastinCoronEnergy L wPos wNeg
        ((bastinCoronSemigroup hL M k).realOperator τ x₀))
      (derivWithin
        (fun τ ↦ weightedBastinCoronEnergy L wPos wNeg
          ((bastinCoronSemigroup hL M k).realOperator τ x₀))
        (Set.Ici 0) s)
      (Set.Ici 0) s ∧
    B ≤ derivWithin
      (fun τ ↦ weightedBastinCoronEnergy L wPos wNeg
        ((bastinCoronSemigroup hL M k).realOperator τ x₀))
      (Set.Ici 0) s := by
  let S := bastinCoronSemigroup hL M k
  have hx₀_S : x₀ ∈ S.domain := by rwa [bastinCoronSemigroup_domain]
  have horb := S.realOperator_hasDerivWithinAt_Ici ⟨x₀, hx₀_S⟩ hs
  have hgen : S.generator ⟨S.realOperator s x₀,
      by rw [S.generator_domain]; exact S.realOperator_mem_domain hx₀_S⟩ =
      bastinCoronOp hL M k ⟨S.realOperator s x₀, bastinCoronOp_domain hL M k ▸ hxdom⟩ :=
    linearPMap_apply_eq_of_eq (bastinCoronSemigroup_generator hL M k) _ _
  rw [hgen] at horb
  have hEd := hasDerivWithinAt_weightedBastinCoronEnergy hL hwPos hwNeg hxdom horb
  have hdw_eq := hEd.derivWithin (uniqueDiffOn_Ici 0 s hs)
  exact ⟨hdw_eq ▸ hEd, hdw_eq ▸ hB⟩

private lemma weightedBastinCoronEnergy_eq_of_mem_domain {L k : ℝ} (hL : 0 < L)
    (wPos wNeg : ℝ → ℝ) {z : BastinCoronState L} (hzdom : z ∈ bastinCoronDomain hL k) :
    weightedBastinCoronEnergy L wPos wNeg z =
      (1 / 2) * ∫ y in (0 : ℝ)..L,
        (wPos y * (TauCeti.W1p.value (domainFstW1p hL hzdom) y) ^ 2 +
          wNeg y * (TauCeti.W1p.value (domainSndW1p hL hzdom) y) ^ 2) := by
  have hspec := domainW1p_spec hL hzdom
  conv_lhs => rw [hspec.1]
  rw [weightedBastinCoronEnergy_def, intervalIntegral.integral_of_le hL.le,
    intervalIntegral.integral_of_le hL.le]
  refine congrArg ((1 / 2 : ℝ) * ·) (integral_congr_ae ?_)
  filter_upwards
    [coeFn_w1pToBastinCoronState_fst (domainFstW1p hL hzdom, domainSndW1p hL hzdom),
     coeFn_w1pToBastinCoronState_snd (domainFstW1p hL hzdom, domainSndW1p hL hzdom)]
    with y h1 h2
  rw [h1, h2]

private lemma integrable_Ioc_two_mul_M_mul_weight_sum {L : ℝ} (M : ℝ)
    {wPos wNeg : ℝ → ℝ} (hwPos : ContDiff ℝ 1 wPos) (hwNeg : ContDiff ℝ 1 wNeg)
    (uPos uNeg : TauCeti.W1p volume ⟨Set.Ioo 0 L, isOpen_Ioo⟩ 2) :
    Integrable
      (fun y ↦ 2 * M * (wPos y + wNeg y) * TauCeti.W1p.value uPos y * TauCeti.W1p.value uNeg y)
      (volume.restrict (Set.Ioc 0 L)) := by
  let vPos := lpIooEquivIntervalL2 L (TauCeti.W1p.value uPos)
  let vNeg := lpIooEquivIntervalL2 L (TauCeti.W1p.value uNeg)
  refine ((integrable_Ioc_mul_mul'
    (hwPos.continuous.continuousOn.add hwNeg.continuous.continuousOn)
    vPos vNeg).const_mul (2 * M)).congr ?_
  filter_upwards [coeFn_lpIooEquivIntervalL2_Ioc (TauCeti.W1p.value uPos),
    coeFn_lpIooEquivIntervalL2_Ioc (TauCeti.W1p.value uNeg)] with y hy1 hy2
  dsimp only [vPos, vNeg, Pi.add_apply]
  rw [hy1, hy2]; ring

/-- **Proposition 2**: if $\lambda > 0$, $|k| \le e^{-\lambda L}$, and
$|\mathcal{M}| < \frac{\lambda}{1 + e^{2\lambda L}}$, then the closed-loop Bastin--Coron system is
exponentially stable on $L^2(0, L)^2$ (and in particular for all initial states in
$H^1(0, L)^2$). -/
theorem bastinCoron_exp_stabilization {L M k lam : ℝ} (hL : 0 < L) (hlam : 0 < lam)
    (hk : |k| ≤ Real.exp (-lam * L))
    (hM : |M| < lam / (1 + Real.exp (2 * lam * L))) :
    IsExponentiallyStableBastinCoron hL M k := by
  let wPos : ℝ → ℝ := fun y ↦ Real.exp (lam * (L - y))
  let wNeg : ℝ → ℝ := fun y ↦ Real.exp (lam * (y - L))
  have hwPos : ContDiff ℝ 1 wPos :=
    Real.contDiff_exp.comp (contDiff_const.mul (contDiff_const.sub contDiff_id))
  have hwNeg : ContDiff ℝ 1 wNeg :=
    Real.contDiff_exp.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
  let γ : ℝ := lam - |M| * (1 + Real.exp (2 * lam * L))
  have hγ_pos : 0 < γ := by
    have h1 := (lt_div_iff₀ (by positivity : 0 < 1 + Real.exp (2 * lam * L))).mp hM
    dsimp [γ]; linarith
  have hm_pos : 0 < Real.exp (-lam * L) := Real.exp_pos _
  have hMw_pos : 0 < Real.exp (lam * L) := Real.exp_pos _
  have hm_bd : ∀ y ∈ Set.Icc 0 L, Real.exp (-lam * L) ≤ wPos y ∧ Real.exp (-lam * L) ≤ wNeg y := by
    intro y hy
    refine ⟨Real.exp_le_exp.mpr ?_, Real.exp_le_exp.mpr ?_⟩
    · nlinarith [hy.1, hy.2]
    · nlinarith [hy.1, hy.2]
  have hMw_bd : ∀ y ∈ Set.Icc 0 L, wPos y ≤ Real.exp (lam * L) ∧ wNeg y ≤ Real.exp (lam * L) := by
    intro y hy
    refine ⟨Real.exp_le_exp.mpr ?_, Real.exp_le_exp.mpr ?_⟩
    · nlinarith [hy.1, hy.2]
    · nlinarith [hy.1, hy.2]
  have hdecay : ∀ x₀ : BastinCoronState L, x₀ ∈ bastinCoronDomain hL k → ∀ t : ℝ, 0 ≤ t →
      weightedBastinCoronEnergy L wPos wNeg ((bastinCoronSemigroup hL M k).realOperator t x₀) ≤
        Real.exp (-γ * t) * weightedBastinCoronEnergy L wPos wNeg x₀ := by
    intro x₀ hx₀ t ht
    refine weightedBastinCoronEnergy_le_exp_of_deriv_le hL hwPos hwNeg x₀ hx₀ ?_ t ht
    intro s hs hxdom
    refine hasDerivWithinAt_and_derivWithin_le_of_bound hL hwPos hwNeg hx₀ hs hxdom ?_
    let uPos := domainFstW1p hL hxdom
    let uNeg := domainSndW1p hL hxdom
    have hbcL : wNeg L - wPos L = 0 := by dsimp [wPos, wNeg]; simp
    have hbc0 : wPos 0 * k ^ 2 - wNeg 0 ≤ 0 := by
      dsimp [wPos, wNeg]
      have hk2 : k ^ 2 ≤ Real.exp (-2 * lam * L) := by
        have := pow_le_pow_left₀ (abs_nonneg k) hk 2
        rw [sq_abs, ← Real.exp_nat_mul] at this
        convert this using 2; ring
      calc Real.exp (lam * (L - 0)) * k ^ 2 - Real.exp (lam * (0 - L))
          ≤ Real.exp (lam * (L - 0)) * Real.exp (-2 * lam * L) - Real.exp (lam * (0 - L)) :=
            sub_le_sub_right (mul_le_mul_of_nonneg_left hk2 (Real.exp_pos _).le) _
        _ = 0 := by
            rw [← Real.exp_add]
            exact sub_eq_zero.mpr (congrArg Real.exp (by ring))
    have hbc_nonpos :
        (1 / 2) * ((wNeg L - wPos L) * (TauCeti.W1p.intervalTraceL hL uPos).2 ^ 2 +
          (wPos 0 * k ^ 2 - wNeg 0) * (TauCeti.W1p.intervalTraceL hL uNeg).1 ^ 2) ≤ 0 := by
      rw [hbcL, zero_mul, zero_add]
      exact mul_nonpos_of_nonneg_of_nonpos (by norm_num)
        (mul_nonpos_of_nonpos_of_nonneg hbc0 (sq_nonneg _))
    have hdwPos : deriv wPos = fun y ↦ -lam * wPos y := by
      ext y
      have h1 : HasDerivAt wPos (-lam * wPos y) y := by
        simpa [wPos, Function.comp_def] using
          ((Real.hasDerivAt_exp (lam * (L - y))).comp y
            (((hasDerivAt_const y L).sub (hasDerivAt_id y)).const_mul lam)).congr_deriv (by ring)
      exact h1.deriv
    have hdwNeg : deriv wNeg = fun y ↦ lam * wNeg y := by
      ext y
      have h1 : HasDerivAt wNeg (lam * wNeg y) y := by
        simpa [wNeg, Function.comp_def] using
          ((Real.hasDerivAt_exp (lam * (y - L))).comp y
            (((hasDerivAt_id y).sub_const L).const_mul lam)).congr_deriv (by ring)
      exact h1.deriv
    rw [hdwPos, hdwNeg]
    have hpt : ∀ y ∈ Set.Ioc 0 L,
        (-lam * wPos y * (TauCeti.W1p.value uPos y) ^ 2 -
          lam * wNeg y * (TauCeti.W1p.value uNeg y) ^ 2 -
          2 * M * (wPos y + wNeg y) * TauCeti.W1p.value uPos y * TauCeti.W1p.value uNeg y) ≤
        -γ * (wPos y * (TauCeti.W1p.value uPos y) ^ 2 +
          wNeg y * (TauCeti.W1p.value uNeg y) ^ 2) := by
      intro y hy
      have hcross :
          -2 * M * (wPos y + wNeg y) * TauCeti.W1p.value uPos y * TauCeti.W1p.value uNeg y ≤
          |M| * (1 + Real.exp (2 * lam * L)) *
            (wPos y * (TauCeti.W1p.value uPos y) ^ 2 +
              wNeg y * (TauCeti.W1p.value uNeg y) ^ 2) := by
        have hr1 : wNeg y ≤ Real.exp (2 * lam * L) * wPos y := by
          dsimp [wPos, wNeg]; rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [hy.2])
        have hr2 : wPos y ≤ Real.exp (2 * lam * L) * wNeg y := by
          dsimp [wPos, wNeg]; rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [hy.1])
        have habs_prod :
            |2 * M * (wPos y + wNeg y) * TauCeti.W1p.value uPos y * TauCeti.W1p.value uNeg y| ≤
            |M| * (1 + Real.exp (2 * lam * L)) *
              (wPos y * (TauCeti.W1p.value uPos y) ^ 2 +
                wNeg y * (TauCeti.W1p.value uNeg y) ^ 2) := by
          have h2ab : 2 * |TauCeti.W1p.value uPos y| * |TauCeti.W1p.value uNeg y| ≤
              (TauCeti.W1p.value uPos y) ^ 2 + (TauCeti.W1p.value uNeg y) ^ 2 := by
            nlinarith [sq_nonneg (|TauCeti.W1p.value uPos y| - |TauCeti.W1p.value uNeg y|),
              sq_abs (TauCeti.W1p.value uPos y), sq_abs (TauCeti.W1p.value uNeg y)]
          have hwsum_pos : 0 ≤ wPos y + wNeg y :=
            add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
          calc |2 * M * (wPos y + wNeg y) * TauCeti.W1p.value uPos y * TauCeti.W1p.value uNeg y|
              = |M| * (wPos y + wNeg y) *
                  (2 * |TauCeti.W1p.value uPos y| * |TauCeti.W1p.value uNeg y|) := by
                simp only [abs_mul, Nat.abs_ofNat, abs_of_nonneg hwsum_pos]; ring
            _ ≤ |M| * (wPos y + wNeg y) *
                  ((TauCeti.W1p.value uPos y) ^ 2 + (TauCeti.W1p.value uNeg y) ^ 2) :=
                mul_le_mul_of_nonneg_left h2ab (mul_nonneg (abs_nonneg M) hwsum_pos)
            _ = |M| * ((wPos y + wNeg y) * (TauCeti.W1p.value uPos y) ^ 2 +
                  (wPos y + wNeg y) * (TauCeti.W1p.value uNeg y) ^ 2) := by ring
            _ ≤ |M| * ((1 + Real.exp (2 * lam * L)) * wPos y * (TauCeti.W1p.value uPos y) ^ 2 +
                  (1 + Real.exp (2 * lam * L)) * wNeg y * (TauCeti.W1p.value uNeg y) ^ 2) := by
                gcongr <;> linarith
            _ = |M| * (1 + Real.exp (2 * lam * L)) *
                  (wPos y * (TauCeti.W1p.value uPos y) ^ 2 +
                    wNeg y * (TauCeti.W1p.value uNeg y) ^ 2) := by ring
        linarith [(abs_le.mp habs_prod).1]
      dsimp [γ]; linarith
    have hint_lhs : Integrable
        (fun y ↦ -lam * wPos y * (TauCeti.W1p.value uPos y) ^ 2 -
          lam * wNeg y * (TauCeti.W1p.value uNeg y) ^ 2 -
          2 * M * (wPos y + wNeg y) * TauCeti.W1p.value uPos y * TauCeti.W1p.value uNeg y)
        (volume.restrict (Set.Ioc 0 L)) := by
      let vPos := lpIooEquivIntervalL2 L (TauCeti.W1p.value uPos)
      let vNeg := lpIooEquivIntervalL2 L (TauCeti.W1p.value uNeg)
      have h1 : Integrable (fun y ↦ -lam * wPos y * (TauCeti.W1p.value uPos y) ^ 2)
          (volume.restrict (Set.Ioc 0 L)) := by
        refine ((integrable_Ioc_mul_sq' hwPos.continuous.continuousOn vPos).const_mul
          (-lam)).congr ?_
        filter_upwards [coeFn_lpIooEquivIntervalL2_Ioc (TauCeti.W1p.value uPos)] with y hy
        dsimp only [vPos]; rw [hy]; ring
      have h2 : Integrable (fun y ↦ lam * wNeg y * (TauCeti.W1p.value uNeg y) ^ 2)
          (volume.restrict (Set.Ioc 0 L)) := by
        refine ((integrable_Ioc_mul_sq' hwNeg.continuous.continuousOn vNeg).const_mul lam).congr
          ?_
        filter_upwards [coeFn_lpIooEquivIntervalL2_Ioc (TauCeti.W1p.value uNeg)] with y hy
        dsimp only [vNeg]; rw [hy]; ring
      have h3 := integrable_Ioc_two_mul_M_mul_weight_sum M hwPos hwNeg uPos uNeg
      exact (h1.sub h2).sub h3
    have hint_rhs : Integrable
        (fun y ↦ -γ * (wPos y * (TauCeti.W1p.value uPos y) ^ 2 +
          wNeg y * (TauCeti.W1p.value uNeg y) ^ 2))
        (volume.restrict (Set.Ioc 0 L)) := by
      let vPos := lpIooEquivIntervalL2 L (TauCeti.W1p.value uPos)
      let vNeg := lpIooEquivIntervalL2 L (TauCeti.W1p.value uNeg)
      refine (((integrable_Ioc_mul_sq' hwPos.continuous.continuousOn vPos).add
        (integrable_Ioc_mul_sq' hwNeg.continuous.continuousOn vNeg)).const_mul (-γ)).congr ?_
      filter_upwards [coeFn_lpIooEquivIntervalL2_Ioc (TauCeti.W1p.value uPos),
        coeFn_lpIooEquivIntervalL2_Ioc (TauCeti.W1p.value uNeg)] with y hy1 hy2
      dsimp only [vPos, vNeg, Pi.add_apply]; rw [hy1, hy2]
    have hint_le : ∫ y in (0 : ℝ)..L,
        (-lam * wPos y * (TauCeti.W1p.value uPos y) ^ 2 -
          lam * wNeg y * (TauCeti.W1p.value uNeg y) ^ 2 -
          2 * M * (wPos y + wNeg y) * TauCeti.W1p.value uPos y * TauCeti.W1p.value uNeg y) ≤
        -γ * ∫ y in (0 : ℝ)..L,
          (wPos y * (TauCeti.W1p.value uPos y) ^ 2 +
            wNeg y * (TauCeti.W1p.value uNeg y) ^ 2) := by
      rw [intervalIntegral.integral_of_le hL.le, intervalIntegral.integral_of_le hL.le,
        ← integral_const_mul]
      exact setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioc hpt
    rw [weightedBastinCoronEnergy_eq_of_mem_domain hL wPos wNeg hxdom]
    linarith
  have hnorm := bastinCoronSemigroup_norm_le_of_weightedEnergy_decay hL hm_pos hMw_pos
    hwPos hwNeg hm_bd hMw_bd hdecay
  refine ⟨Real.sqrt (Real.exp (lam * L) / Real.exp (-lam * L)), γ / 2,
    by positivity, half_pos hγ_pos, hnorm⟩

/-- **Equation `\eqref{alteschranke}`**: the supremum over $z > 0$ of $\frac{z}{1 + e^{2z}}$ is
$\frac{W_0(e^{-1})}{2} \in (0.139, 0.140)$, bounding the admissible $\mathcal{M} L$ range of
Proposition 2. -/
theorem bastinCoron_exp_weight_limit_eq :
    sSup ((fun z : ℝ ↦ z / (1 + Real.exp (2 * z))) '' Set.Ioi 0) =
      Real.lambertW (Real.exp (-1)) / 2 ∧
    (139 / 1000 : ℝ) < Real.lambertW (Real.exp (-1)) / 2 ∧
    Real.lambertW (Real.exp (-1)) / 2 < (14 / 100 : ℝ) :=
  ⟨Real.sSup_div_one_add_exp_two_mul_eq,
    by linarith [Real.lambertW_exp_neg_one_div_two_bounds.1],
    by linarith [Real.lambertW_exp_neg_one_div_two_bounds.2]⟩

/-! ### 3. Section 3 Lemma 1 Recall -/

/-- **Lemma 1 (`\label{lemma1}`, `\eqref{quationt23022024}`)**: 1-to-1 paper-namespace recall of
parts (a)--(e) for the hyperbolic weight functions $h_\pm(\upsilon, \psi, x)$ on $[-L, L]$
when $L > 0$, $\psi > 0$, and $\upsilon > \tanh^2(\psi L)$, proved in
`PaperLib.Analysis.SpecialFunctions.HyperbolicWeights`. -/
theorem hyperbolicWeight_lemma1 {L ψ υ : ℝ} (hL : 0 < L) (hψ : 0 < ψ)
    (hυ : Real.tanh (ψ * L) ^ 2 < υ) :
    ((∀ x ∈ Set.Icc (-L) L,
        0 < Real.hyperbolicWeightPlus υ ψ x ∧ 0 < Real.hyperbolicWeightMinus υ ψ x) ∧
      (∀ x : ℝ,
        iteratedDeriv 2 (Real.hyperbolicWeightPlus υ ψ) x =
          ψ ^ 2 * Real.hyperbolicWeightPlus υ ψ x ∧
        iteratedDeriv 2 (Real.hyperbolicWeightMinus υ ψ) x =
          ψ ^ 2 * Real.hyperbolicWeightMinus υ ψ x) ∧
      StrictConvexOn ℝ (Set.Icc (-L) L) (Real.hyperbolicWeightPlus υ ψ) ∧
      StrictConvexOn ℝ (Set.Icc (-L) L) (Real.hyperbolicWeightMinus υ ψ)) ∧
    (Real.hyperbolicWeightPlus υ ψ 0 = Real.sqrt υ ∧
      Real.hyperbolicWeightMinus υ ψ 0 = Real.sqrt υ ∧
      deriv (Real.hyperbolicWeightPlus υ ψ) 0 = -ψ ∧
      deriv (Real.hyperbolicWeightMinus υ ψ) 0 = ψ) ∧
    ((∀ x ∈ Set.Icc (-L) L,
        Real.hyperbolicWeightPlus υ ψ x / Real.hyperbolicWeightMinus υ ψ x =
          2 * Real.sqrt υ / (Real.sqrt υ + Real.tanh (ψ * x)) - 1) ∧
      (∀ x ∈ Set.Icc (-L) L,
        deriv (fun y ↦ Real.hyperbolicWeightPlus υ ψ y / Real.hyperbolicWeightMinus υ ψ y) x < 0) ∧
      StrictAntiOn (fun x ↦ Real.hyperbolicWeightPlus υ ψ x / Real.hyperbolicWeightMinus υ ψ x)
        (Set.Icc (-L) L) ∧
      StrictMonoOn (fun x ↦ Real.hyperbolicWeightMinus υ ψ x / Real.hyperbolicWeightPlus υ ψ x)
        (Set.Icc (-L) L) ∧
      (∀ x ∈ Set.Ioo 0 L,
        (0 < Real.hyperbolicWeightPlus υ ψ x / Real.hyperbolicWeightMinus υ ψ x ∧
          Real.hyperbolicWeightPlus υ ψ x / Real.hyperbolicWeightMinus υ ψ x < 1) ∧
        Real.hyperbolicWeightMinus υ ψ x / Real.hyperbolicWeightPlus υ ψ x <
          (Real.sqrt υ + Real.tanh (ψ * L)) / (Real.sqrt υ - Real.tanh (ψ * L))) ∧
      (Real.hyperbolicWeightPlus υ ψ (L / 2) / Real.hyperbolicWeightMinus υ ψ (L / 2) =
        (Real.sqrt υ - Real.tanh (ψ * (L / 2))) / (Real.sqrt υ + Real.tanh (ψ * (L / 2))) ∧
      Real.hyperbolicWeightPlus υ ψ (L / 2) / Real.hyperbolicWeightMinus υ ψ (L / 2) =
        (Real.sqrt υ * (1 + 1 / Real.cosh (ψ * L)) - Real.tanh (ψ * L)) /
          (Real.sqrt υ * (1 + 1 / Real.cosh (ψ * L)) + Real.tanh (ψ * L)))) ∧
    (∀ x : ℝ, Real.hyperbolicWeightMinus υ ψ x = Real.hyperbolicWeightPlus υ ψ (-x)) ∧
    ((∀ x : ℝ,
        deriv (Real.hyperbolicWeightPlus υ ψ) x =
          -ψ * ((υ + 1) / (2 * Real.sqrt υ)) * Real.hyperbolicWeightPlus υ ψ x +
            ψ * ((υ - 1) / (2 * Real.sqrt υ)) * Real.hyperbolicWeightMinus υ ψ x ∧
        deriv (Real.hyperbolicWeightMinus υ ψ) x =
          -ψ * ((υ - 1) / (2 * Real.sqrt υ)) * Real.hyperbolicWeightPlus υ ψ x +
            ψ * ((υ + 1) / (2 * Real.sqrt υ)) * Real.hyperbolicWeightMinus υ ψ x) ∧
      (υ ≤ 1 →
        StrictAntiOn (Real.hyperbolicWeightPlus υ ψ) (Set.Icc (-L) L) ∧
        StrictMonoOn (Real.hyperbolicWeightMinus υ ψ) (Set.Icc (-L) L))) := by
  have hυ_pos : 0 < υ := lt_of_le_of_lt (sq_nonneg _) hυ
  refine ⟨⟨fun x hx ↦ ⟨Real.hyperbolicWeightPlus_pos hL.le hψ hυ hx,
      Real.hyperbolicWeightMinus_pos hL.le hψ hυ hx⟩,
    fun x ↦ ⟨Real.iteratedDeriv_two_hyperbolicWeightPlus υ ψ x,
      Real.iteratedDeriv_two_hyperbolicWeightMinus υ ψ x⟩,
    Real.strictConvexOn_hyperbolicWeightPlus hL hψ hυ,
    Real.strictConvexOn_hyperbolicWeightMinus hL hψ hυ⟩,
    ⟨Real.hyperbolicWeightPlus_zero υ ψ, Real.hyperbolicWeightMinus_zero υ ψ,
      Real.deriv_hyperbolicWeightPlus_zero υ ψ, Real.deriv_hyperbolicWeightMinus_zero υ ψ⟩,
    ⟨fun x hx ↦ Real.hyperbolicWeightPlus_div_hyperbolicWeightMinus_eq (by
        have hm := Real.hyperbolicWeightMinus_pos hL.le hψ hυ hx
        rw [Real.hyperbolicWeightMinus_eq_cosh_mul] at hm
        have hch : 0 < Real.cosh (ψ * x) := Real.cosh_pos _
        exact (pos_of_mul_pos_right hm hch.le).ne'),
      fun x hx ↦ Real.deriv_hyperbolicWeightPlus_div_hyperbolicWeightMinus_neg hυ_pos hψ
        (Real.hyperbolicWeightMinus_pos hL.le hψ hυ hx).ne',
      Real.strictAntiOn_hyperbolicWeightPlus_div_hyperbolicWeightMinus hL hψ hυ,
      Real.strictMonoOn_hyperbolicWeightMinus_div_hyperbolicWeightPlus hL hψ hυ,
      fun x hx ↦ ⟨Real.hyperbolicWeightPlus_div_hyperbolicWeightMinus_Ioo hL hψ hυ hx,
        Real.hyperbolicWeightMinus_div_hyperbolicWeightPlus_Ioo hL hψ hυ hx⟩,
      ⟨Real.hyperbolicWeightPlus_div_hyperbolicWeightMinus_eq_tanh υ ψ (L / 2),
        Real.hyperbolicWeightPlus_div_hyperbolicWeightMinus_half υ ψ L⟩⟩,
    Real.hyperbolicWeightMinus_eq_hyperbolicWeightPlus_neg υ ψ,
    ⟨fun x ↦ ⟨Real.deriv_hyperbolicWeightPlus_eq_linear_comb hυ_pos ψ x,
        Real.deriv_hyperbolicWeightMinus_eq_linear_comb hυ_pos ψ x⟩,
      fun hυ_le ↦ ⟨Real.strictAntiOn_hyperbolicWeightPlus hL hψ hυ hυ_le,
        Real.strictMonoOn_hyperbolicWeightMinus hL hψ hυ hυ_le⟩⟩⟩

/-! ### 4. Section 4 Proposition 3 with Hyperbolic Weights -/

/-- **Proposition 3 (`\label{proposition1b}`, explicit parameter form)**: if $\psi > 0$,
$\upsilon \in (\tanh^2(\psi L), 1)$,
$|\mathcal{M}| L \le \frac{\psi L}{2}(\upsilon^{-1/2} - \upsilon^{1/2})$ (`\eqref{10072023xyz}`),
and $k^2 \le \frac{\sqrt{\upsilon} - \tanh(\psi L)}{\sqrt{\upsilon} + \tanh(\psi L)}$, then the
hyperbolic-weight Lyapunov functional decays exponentially at rate $\psi \sqrt{\upsilon}$ and
the closed-loop Bastin--Coron system is exponentially stable on $L^2(0, L)^2$. -/
theorem bastinCoron_hyperbolic_stabilization_of_params {L M k ψ υ : ℝ}
    (hL : 0 < L) (hψ : 0 < ψ) (hυ : υ ∈ Set.Ioo (Real.tanh (ψ * L) ^ 2) 1)
    (hM : |M| * L ≤ (ψ * L / 2) * (1 / Real.sqrt υ - Real.sqrt υ))
    (hk : k ^ 2 ≤ (Real.sqrt υ - Real.tanh (ψ * L)) / (Real.sqrt υ + Real.tanh (ψ * L))) :
    IsExponentiallyStableBastinCoron hL M k := by
  let wPos : ℝ → ℝ := fun y ↦ Real.hyperbolicWeightPlus υ ψ (y - L)
  let wNeg : ℝ → ℝ := fun y ↦ Real.hyperbolicWeightMinus υ ψ (y - L)
  have hwPos : ContDiff ℝ 1 wPos :=
    (Real.contDiff_hyperbolicWeightPlus υ ψ).comp (contDiff_id.sub contDiff_const)
  have hwNeg : ContDiff ℝ 1 wNeg :=
    (Real.contDiff_hyperbolicWeightMinus υ ψ).comp (contDiff_id.sub contDiff_const)
  have hυ_pos : 0 < υ := lt_of_le_of_lt (sq_nonneg _) hυ.1
  have hsqrt_pos : 0 < Real.sqrt υ := Real.sqrt_pos.mpr hυ_pos
  have hγ_pos : 0 < ψ * Real.sqrt υ := mul_pos hψ hsqrt_pos
  have hwPos_L_pos : 0 < Real.hyperbolicWeightPlus υ ψ L :=
    Real.hyperbolicWeightPlus_pos hL.le hψ hυ.1 ⟨by linarith, le_rfl⟩
  have hwNeg_L_pos : 0 < Real.hyperbolicWeightMinus υ ψ L :=
    Real.hyperbolicWeightMinus_pos hL.le hψ hυ.1 ⟨by linarith, le_rfl⟩
  have hm_pos : 0 < Real.hyperbolicWeightPlus υ ψ L := hwPos_L_pos
  have hMw_pos : 0 < Real.hyperbolicWeightMinus υ ψ L := hwNeg_L_pos
  have hanti : StrictAntiOn (Real.hyperbolicWeightPlus υ ψ) (Set.Icc (-L) L) :=
    Real.strictAntiOn_hyperbolicWeightPlus hL hψ hυ.1 hυ.2.le
  have hmono : StrictMonoOn (Real.hyperbolicWeightMinus υ ψ) (Set.Icc (-L) L) :=
    Real.strictMonoOn_hyperbolicWeightMinus hL hψ hυ.1 hυ.2.le
  have hm_bd : ∀ y ∈ Set.Icc 0 L,
      Real.hyperbolicWeightPlus υ ψ L ≤ wPos y ∧ Real.hyperbolicWeightPlus υ ψ L ≤ wNeg y := by
    intro y hy
    have hyL : y - L ∈ Set.Icc (-L) L := ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hneg_yL : -(y - L) ∈ Set.Icc (-L) L := ⟨by linarith [hy.2], by linarith [hy.1]⟩
    refine ⟨hanti.antitoneOn hyL ⟨by linarith, le_rfl⟩ (by linarith [hy.2]), ?_⟩
    have heq : wNeg y = Real.hyperbolicWeightPlus υ ψ (-(y - L)) :=
      Real.hyperbolicWeightMinus_eq_hyperbolicWeightPlus_neg υ ψ (y - L)
    rw [heq]
    exact hanti.antitoneOn hneg_yL ⟨by linarith, le_rfl⟩ (by linarith [hy.1])
  have hMw_bd : ∀ y ∈ Set.Icc 0 L,
      wPos y ≤ Real.hyperbolicWeightMinus υ ψ L ∧ wNeg y ≤ Real.hyperbolicWeightMinus υ ψ L := by
    intro y hy
    have hyL : y - L ∈ Set.Icc (-L) L := ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hneg_yL : -(y - L) ∈ Set.Icc (-L) L := ⟨by linarith [hy.2], by linarith [hy.1]⟩
    refine ⟨?_, hmono.monotoneOn hyL ⟨by linarith, le_rfl⟩ (by linarith [hy.2])⟩
    have heq : wPos y = Real.hyperbolicWeightMinus υ ψ (-(y - L)) := by
      rw [Real.hyperbolicWeightMinus_eq_hyperbolicWeightPlus_neg, neg_neg]
    rw [heq]
    exact hmono.monotoneOn hneg_yL ⟨by linarith, le_rfl⟩ (by linarith [hy.1])
  have hM_div : |M| ≤ (ψ / 2) * (1 / Real.sqrt υ - Real.sqrt υ) := by
    have hmul : |M| * L ≤ ((ψ / 2) * (1 / Real.sqrt υ - Real.sqrt υ)) * L := by
      linarith [show (ψ * L / 2) * (1 / Real.sqrt υ - Real.sqrt υ) =
        ((ψ / 2) * (1 / Real.sqrt υ - Real.sqrt υ)) * L by ring]
    exact le_of_mul_le_mul_right hmul hL
  have hdecay : ∀ x₀ : BastinCoronState L, x₀ ∈ bastinCoronDomain hL k → ∀ t : ℝ, 0 ≤ t →
      weightedBastinCoronEnergy L wPos wNeg ((bastinCoronSemigroup hL M k).realOperator t x₀) ≤
        Real.exp (-(ψ * Real.sqrt υ) * t) * weightedBastinCoronEnergy L wPos wNeg x₀ := by
    intro x₀ hx₀ t ht
    refine weightedBastinCoronEnergy_le_exp_of_deriv_le hL hwPos hwNeg x₀ hx₀ ?_ t ht
    intro s hs hxdom
    refine hasDerivWithinAt_and_derivWithin_le_of_bound hL hwPos hwNeg hx₀ hs hxdom ?_
    let uPos := domainFstW1p hL hxdom
    let uNeg := domainSndW1p hL hxdom
    have hbcL : wNeg L - wPos L = 0 := by
      dsimp only [wPos, wNeg]
      rw [sub_self, Real.hyperbolicWeightPlus_zero, Real.hyperbolicWeightMinus_zero, sub_self]
    have hbc0 : wPos 0 * k ^ 2 - wNeg 0 ≤ 0 := by
      dsimp only [wPos, wNeg]
      have h0L : (0 : ℝ) - L = -L := by ring
      rw [h0L, Real.hyperbolicWeightMinus_eq_hyperbolicWeightPlus_neg, neg_neg]
      have hpos_negL : Real.hyperbolicWeightPlus υ ψ (-L) = Real.hyperbolicWeightMinus υ ψ L := by
        rw [Real.hyperbolicWeightMinus_eq_hyperbolicWeightPlus_neg]
      rw [hpos_negL]
      have hden_ne : Real.sqrt υ + Real.tanh (ψ * L) ≠ 0 := by
        have ht : |Real.tanh (ψ * L)| < Real.sqrt υ := by
          rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) hυ.1
        exact (by linarith [neg_abs_le (Real.tanh (ψ * L)), ht] :
          0 < Real.sqrt υ + Real.tanh (ψ * L)).ne'
      have hratio : Real.hyperbolicWeightPlus υ ψ L / Real.hyperbolicWeightMinus υ ψ L =
          (Real.sqrt υ - Real.tanh (ψ * L)) / (Real.sqrt υ + Real.tanh (ψ * L)) := by
        rw [Real.hyperbolicWeightPlus_div_hyperbolicWeightMinus_eq hden_ne]
        field_simp [hden_ne]; ring
      have hk_le : k ^ 2 ≤ Real.hyperbolicWeightPlus υ ψ L / Real.hyperbolicWeightMinus υ ψ L :=
        by
        rwa [hratio]
      have hmul := (le_div_iff₀ hwNeg_L_pos).mp hk_le
      linarith
    have hbc_nonpos :
        (1 / 2) * ((wNeg L - wPos L) * (TauCeti.W1p.intervalTraceL hL uPos).2 ^ 2 +
          (wPos 0 * k ^ 2 - wNeg 0) * (TauCeti.W1p.intervalTraceL hL uNeg).1 ^ 2) ≤ 0 := by
      rw [hbcL, zero_mul, zero_add]
      exact mul_nonpos_of_nonneg_of_nonpos (by norm_num)
        (mul_nonpos_of_nonpos_of_nonneg hbc0 (sq_nonneg _))
    have hdwPos : ∀ y : ℝ, deriv wPos y =
        -ψ * ((υ + 1) / (2 * Real.sqrt υ)) * wPos y +
          ψ * ((υ - 1) / (2 * Real.sqrt υ)) * wNeg y := by
      intro y
      have hsub : HasDerivAt (fun x : ℝ ↦ x - L) 1 y := by
        simpa using (hasDerivAt_id y).sub_const L
      have hd : HasDerivAt wPos
          (ψ * (Real.sqrt υ * Real.sinh (ψ * (y - L)) - Real.cosh (ψ * (y - L)))) y := by
        simpa [wPos, Function.comp_def] using
          ((Real.hasDerivAt_hyperbolicWeightPlus υ ψ (y - L)).comp y hsub).congr_deriv (mul_one _)
      rw [hd.deriv]
      dsimp only [wPos, wNeg]
      rw [Real.hyperbolicWeightPlus_def, Real.hyperbolicWeightMinus_def]
      have hsq : Real.sqrt υ ^ 2 = υ := Real.sq_sqrt hυ_pos.le
      field_simp [hsqrt_pos.ne']; rw [← hsq, Real.sqrt_sq hsqrt_pos.le]; ring
    have hdwNeg : ∀ y : ℝ, deriv wNeg y =
        -ψ * ((υ - 1) / (2 * Real.sqrt υ)) * wPos y +
          ψ * ((υ + 1) / (2 * Real.sqrt υ)) * wNeg y := by
      intro y
      have hsub : HasDerivAt (fun x : ℝ ↦ x - L) 1 y := by
        simpa using (hasDerivAt_id y).sub_const L
      have hd : HasDerivAt wNeg
          (ψ * (Real.sqrt υ * Real.sinh (ψ * (y - L)) + Real.cosh (ψ * (y - L)))) y := by
        simpa [wNeg, Function.comp_def] using
          ((Real.hasDerivAt_hyperbolicWeightMinus υ ψ (y - L)).comp y hsub).congr_deriv (mul_one _)
      rw [hd.deriv]
      dsimp only [wPos, wNeg]
      rw [Real.hyperbolicWeightPlus_def, Real.hyperbolicWeightMinus_def]
      have hsq : Real.sqrt υ ^ 2 = υ := Real.sq_sqrt hυ_pos.le
      field_simp [hsqrt_pos.ne']; rw [← hsq, Real.sqrt_sq hsqrt_pos.le]; ring
    have hpt : ∀ y ∈ Set.Ioc 0 L,
        (deriv wPos y * (TauCeti.W1p.value uPos y) ^ 2 -
          deriv wNeg y * (TauCeti.W1p.value uNeg y) ^ 2 -
          2 * M * (wPos y + wNeg y) * TauCeti.W1p.value uPos y * TauCeti.W1p.value uNeg y) ≤
        -(ψ * Real.sqrt υ) * (wPos y * (TauCeti.W1p.value uPos y) ^ 2 +
          wNeg y * (TauCeti.W1p.value uNeg y) ^ 2) := by
      intro y hy
      have hyL : y - L ∈ Set.Icc (-L) L := ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have hwPos_y : 0 < wPos y := Real.hyperbolicWeightPlus_pos hL.le hψ hυ.1 hyL
      have hwNeg_y : 0 < wNeg y := Real.hyperbolicWeightMinus_pos hL.le hψ hυ.1 hyL
      have hcross :
          -2 * M * (wPos y + wNeg y) * TauCeti.W1p.value uPos y * TauCeti.W1p.value uNeg y ≤
          |M| * (wPos y + wNeg y) *
            ((TauCeti.W1p.value uPos y) ^ 2 + (TauCeti.W1p.value uNeg y) ^ 2) := by
        have h2ab : 2 * |TauCeti.W1p.value uPos y| * |TauCeti.W1p.value uNeg y| ≤
            (TauCeti.W1p.value uPos y) ^ 2 + (TauCeti.W1p.value uNeg y) ^ 2 := by
          nlinarith [sq_nonneg (|TauCeti.W1p.value uPos y| - |TauCeti.W1p.value uNeg y|),
            sq_abs (TauCeti.W1p.value uPos y), sq_abs (TauCeti.W1p.value uNeg y)]
        have hwsum : 0 ≤ wPos y + wNeg y := add_nonneg hwPos_y.le hwNeg_y.le
        have habs :
            |2 * M * (wPos y + wNeg y) * TauCeti.W1p.value uPos y * TauCeti.W1p.value uNeg y| ≤
            |M| * (wPos y + wNeg y) *
              ((TauCeti.W1p.value uPos y) ^ 2 + (TauCeti.W1p.value uNeg y) ^ 2) := by
          calc |2 * M * (wPos y + wNeg y) * TauCeti.W1p.value uPos y * TauCeti.W1p.value uNeg y|
              = |M| * (wPos y + wNeg y) *
                  (2 * |TauCeti.W1p.value uPos y| * |TauCeti.W1p.value uNeg y|) := by
                simp only [abs_mul, Nat.abs_ofNat, abs_of_nonneg hwsum]; ring
            _ ≤ |M| * (wPos y + wNeg y) *
                  ((TauCeti.W1p.value uPos y) ^ 2 + (TauCeti.W1p.value uNeg y) ^ 2) :=
                mul_le_mul_of_nonneg_left h2ab (mul_nonneg (abs_nonneg M) hwsum)
        linarith [(abs_le.mp habs).1]
      have hM_coeff : |M| ≤ ψ * ((1 - υ) / (2 * Real.sqrt υ)) := by
        calc |M| ≤ (ψ / 2) * (1 / Real.sqrt υ - Real.sqrt υ) := hM_div
          _ = ψ * ((1 - υ) / (2 * Real.sqrt υ)) := by
              have hsq : Real.sqrt υ ^ 2 = υ := Real.sq_sqrt hυ_pos.le
              field_simp [hsqrt_pos.ne']; linarith
      have h1mυ_nonneg : 0 ≤ (1 - υ) / (2 * Real.sqrt υ) :=
        div_nonneg (by linarith [hυ.2]) (by positivity)
      have hid_coeff :
          ψ * ((υ + 1) / (2 * Real.sqrt υ)) - ψ * ((1 - υ) / (2 * Real.sqrt υ)) =
          ψ * Real.sqrt υ := by
        have hsq : Real.sqrt υ ^ 2 = υ := Real.sq_sqrt hυ_pos.le
        field_simp [hsqrt_pos.ne']; linarith
      rw [hdwPos y, hdwNeg y]
      have hrem_nonneg : 0 ≤
          (ψ * ((1 - υ) / (2 * Real.sqrt υ)) - |M|) *
            (wNeg y * (TauCeti.W1p.value uPos y) ^ 2 + wPos y * (TauCeti.W1p.value uNeg y) ^ 2) +
          (ψ * ((υ + 1) / (2 * Real.sqrt υ)) - |M| - ψ * Real.sqrt υ) *
            (wPos y * (TauCeti.W1p.value uPos y) ^ 2 +
              wNeg y * (TauCeti.W1p.value uNeg y) ^ 2) := by
        refine add_nonneg
          (mul_nonneg (by linarith)
            (add_nonneg (mul_nonneg hwNeg_y.le (sq_nonneg _))
              (mul_nonneg hwPos_y.le (sq_nonneg _))))
          (mul_nonneg (by linarith)
            (add_nonneg (mul_nonneg hwPos_y.le (sq_nonneg _))
              (mul_nonneg hwNeg_y.le (sq_nonneg _))))
      have hexpand :
          (-ψ * ((υ + 1) / (2 * Real.sqrt υ)) * wPos y +
              ψ * ((υ - 1) / (2 * Real.sqrt υ)) * wNeg y) * (TauCeti.W1p.value uPos y) ^ 2 -
            (-ψ * ((υ - 1) / (2 * Real.sqrt υ)) * wPos y +
              ψ * ((υ + 1) / (2 * Real.sqrt υ)) * wNeg y) * (TauCeti.W1p.value uNeg y) ^ 2 +
            |M| * (wPos y + wNeg y) *
              ((TauCeti.W1p.value uPos y) ^ 2 + (TauCeti.W1p.value uNeg y) ^ 2) +
            (ψ * Real.sqrt υ) *
              (wPos y * (TauCeti.W1p.value uPos y) ^ 2 +
                wNeg y * (TauCeti.W1p.value uNeg y) ^ 2) =
          -((ψ * ((1 - υ) / (2 * Real.sqrt υ)) - |M|) *
              (wNeg y * (TauCeti.W1p.value uPos y) ^ 2 + wPos y * (TauCeti.W1p.value uNeg y) ^ 2) +
            (ψ * ((υ + 1) / (2 * Real.sqrt υ)) - |M| - ψ * Real.sqrt υ) *
              (wPos y * (TauCeti.W1p.value uPos y) ^ 2 +
                wNeg y * (TauCeti.W1p.value uNeg y) ^ 2)) := by
        rw [← hid_coeff]; ring
      linarith [hcross, hrem_nonneg, hexpand]
    have hint_lhs : Integrable
        (fun y ↦ deriv wPos y * (TauCeti.W1p.value uPos y) ^ 2 -
          deriv wNeg y * (TauCeti.W1p.value uNeg y) ^ 2 -
          2 * M * (wPos y + wNeg y) * TauCeti.W1p.value uPos y * TauCeti.W1p.value uNeg y)
        (volume.restrict (Set.Ioc 0 L)) := by
      let vPos := lpIooEquivIntervalL2 L (TauCeti.W1p.value uPos)
      let vNeg := lpIooEquivIntervalL2 L (TauCeti.W1p.value uNeg)
      have h1 : Integrable (fun y ↦ deriv wPos y * (TauCeti.W1p.value uPos y) ^ 2)
          (volume.restrict (Set.Ioc 0 L)) := by
        refine (integrable_Ioc_mul_sq' (hwPos.continuous_deriv le_rfl).continuousOn
          vPos).congr ?_
        filter_upwards [coeFn_lpIooEquivIntervalL2_Ioc
          (TauCeti.W1p.value uPos)] with y hy
        dsimp only [vPos]; rw [hy]
      have h2 : Integrable (fun y ↦ deriv wNeg y * (TauCeti.W1p.value uNeg y) ^ 2)
          (volume.restrict (Set.Ioc 0 L)) := by
        refine (integrable_Ioc_mul_sq' (hwNeg.continuous_deriv le_rfl).continuousOn
          vNeg).congr ?_
        filter_upwards [coeFn_lpIooEquivIntervalL2_Ioc
          (TauCeti.W1p.value uNeg)] with y hy
        dsimp only [vNeg]; rw [hy]
      have h3 := integrable_Ioc_two_mul_M_mul_weight_sum M hwPos hwNeg uPos uNeg
      exact (h1.sub h2).sub h3
    have hint_rhs : Integrable
        (fun y ↦ -(ψ * Real.sqrt υ) * (wPos y * (TauCeti.W1p.value uPos y) ^ 2 +
          wNeg y * (TauCeti.W1p.value uNeg y) ^ 2))
        (volume.restrict (Set.Ioc 0 L)) := by
      let vPos := lpIooEquivIntervalL2 L (TauCeti.W1p.value uPos)
      let vNeg := lpIooEquivIntervalL2 L (TauCeti.W1p.value uNeg)
      refine (((integrable_Ioc_mul_sq' hwPos.continuous.continuousOn vPos).add
        (integrable_Ioc_mul_sq' hwNeg.continuous.continuousOn vNeg)).const_mul
        (-(ψ * Real.sqrt υ))).congr ?_
      filter_upwards [coeFn_lpIooEquivIntervalL2_Ioc (TauCeti.W1p.value uPos),
        coeFn_lpIooEquivIntervalL2_Ioc (TauCeti.W1p.value uNeg)] with y hy1 hy2
      dsimp only [vPos, vNeg, Pi.add_apply]; rw [hy1, hy2]
    have hint_le : ∫ y in (0 : ℝ)..L,
        (deriv wPos y * (TauCeti.W1p.value uPos y) ^ 2 -
          deriv wNeg y * (TauCeti.W1p.value uNeg y) ^ 2 -
          2 * M * (wPos y + wNeg y) * TauCeti.W1p.value uPos y * TauCeti.W1p.value uNeg y) ≤
        -(ψ * Real.sqrt υ) * ∫ y in (0 : ℝ)..L,
          (wPos y * (TauCeti.W1p.value uPos y) ^ 2 +
            wNeg y * (TauCeti.W1p.value uNeg y) ^ 2) := by
      rw [intervalIntegral.integral_of_le hL.le, intervalIntegral.integral_of_le hL.le,
        ← integral_const_mul]
      exact setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioc hpt
    rw [weightedBastinCoronEnergy_eq_of_mem_domain hL wPos wNeg hxdom]
    linarith
  have hnorm := bastinCoronSemigroup_norm_le_of_weightedEnergy_decay hL hm_pos hMw_pos
    hwPos hwNeg hm_bd hMw_bd hdecay
  refine ⟨Real.sqrt (Real.hyperbolicWeightMinus υ ψ L / Real.hyperbolicWeightPlus υ ψ L),
    (ψ * Real.sqrt υ) / 2, by positivity, half_pos hγ_pos, hnorm⟩

/-- **Proposition 3**: whenever $|\mathcal{M}| L < \frac{1}{2}$ and
$|k|$ is sufficiently small (specifically $k^2 < \frac{1 - 2|\mathcal{M}| L}{1 + 2|\mathcal{M}| L}$,
which covers all $|k| < 1$ as $|\mathcal{M}| L \to 0^+$ and strictly enlarges the exponential-weight
bound `\eqref{alteschranke}`), there exist hyperbolic weight parameters $(\psi, \upsilon)$
establishing exponential stability of the closed-loop Bastin--Coron system. -/
theorem bastinCoron_hyperbolic_stabilization {L M k : ℝ} (hL : 0 < L)
    (hk : k ^ 2 < (1 - 2 * |M| * L) / (1 + 2 * |M| * L)) :
    IsExponentiallyStableBastinCoron hL M k := by
  have hk_lt_one : k ^ 2 < 1 := by
    have hden_pos : 0 < 1 + 2 * |M| * L := by positivity
    have h1 : (1 - 2 * |M| * L) / (1 + 2 * |M| * L) ≤ 1 := by
      rw [div_le_one hden_pos]; linarith [mul_nonneg (abs_nonneg M) hL.le]
    exact lt_of_lt_of_le hk h1
  have habs_k : |k| < 1 := by
    rw [← sq_abs] at hk_lt_one
    nlinarith [abs_nonneg k]
  have hM_joint : |M| * L < (1 - k ^ 2) / (2 * (1 + k ^ 2)) := by
    have h1pk : 0 < 1 + k ^ 2 := by positivity
    have h1pM : 0 < 1 + 2 * |M| * L := by positivity
    have hk_mul : k ^ 2 * (1 + 2 * |M| * L) < 1 - 2 * |M| * L := (lt_div_iff₀ h1pM).mp hk
    rw [lt_div_iff₀ (by positivity)]
    linarith
  obtain ⟨ψ, hψ, υ, hυ, hM_cond, hk_cond⟩ :=
    (Real.exists_hyperbolicWeight_joint_iff hL).mpr ⟨habs_k, hM_joint⟩
  exact bastinCoron_hyperbolic_stabilization_of_params hL hψ hυ hM_cond hk_cond

/-! ### 5. Section 5 Proposition 4 with Affine Linear Weights -/

/-- **Proposition 4 (`\label{proposition1bb}`, Lyapunov energy monotonicity)**: when
$0 \le \mathcal{M}$, $\mathcal{M} L < \frac{1}{2}$, and
$k^2 \ge \frac{1 + 2\mathcal{M} L}{1 - 2\mathcal{M} L}$, the affine-weighted Lyapunov functional
$\mathcal{E}(t) = \frac{1}{2} \int_0^L \bigl((1 + 2\mathcal{M}(x-L))\delta_+^2 +
(1 - 2\mathcal{M}(x-L))\delta_-^2\bigr)\,dx$ is non-decreasing along all trajectories starting in
`bastinCoronDomain hL k`. -/
theorem bastinCoron_affine_energy_monotone {L M k : ℝ} (hL : 0 < L)
    (hM_nonneg : 0 ≤ M) (hML : M * L < 1 / 2)
    (hk : (1 + 2 * M * L) / (1 - 2 * M * L) ≤ k ^ 2)
    (x₀ : BastinCoronState L) (hx₀ : x₀ ∈ bastinCoronDomain hL k) (t : ℝ) (ht : 0 ≤ t) :
    weightedBastinCoronEnergy L
      (fun y ↦ Real.affineWeightPlus (2 * M) (y - L))
      (fun y ↦ Real.affineWeightMinus (2 * M) (y - L)) x₀ ≤
    weightedBastinCoronEnergy L
      (fun y ↦ Real.affineWeightPlus (2 * M) (y - L))
      (fun y ↦ Real.affineWeightMinus (2 * M) (y - L))
      ((bastinCoronSemigroup hL M k).realOperator t x₀) := by
  let wPos : ℝ → ℝ := fun y ↦ Real.affineWeightPlus (2 * M) (y - L)
  let wNeg : ℝ → ℝ := fun y ↦ Real.affineWeightMinus (2 * M) (y - L)
  have hwPos : ContDiff ℝ 1 wPos :=
    (Real.contDiff_affineWeightPlus (2 * M)).comp (contDiff_id.sub contDiff_const)
  have hwNeg : ContDiff ℝ 1 wNeg :=
    (Real.contDiff_affineWeightMinus (2 * M)).comp (contDiff_id.sub contDiff_const)
  refine weightedBastinCoronEnergy_ge_of_deriv_nonneg hL x₀ hx₀ ?_ t ht
  intro s hs hxdom
  refine hasDerivWithinAt_and_derivWithin_ge_of_bound hL hwPos hwNeg hx₀ hs hxdom ?_
  let uPos := domainFstW1p hL hxdom
  let uNeg := domainSndW1p hL hxdom
  have hbcL : wNeg L - wPos L = 0 := by
    dsimp [wPos, wNeg]; simp [Real.affineWeightPlus_zero, Real.affineWeightMinus_zero]
  have hbc0 : 0 ≤ wPos 0 * k ^ 2 - wNeg 0 := by
    dsimp [wPos, wNeg]
    rw [Real.affineWeightPlus_def, Real.affineWeightMinus_def]
    have hden_pos : 0 < 1 - 2 * M * L := by linarith
    have hmul := (div_le_iff₀ hden_pos).mp hk
    linarith
  have hbc_nonneg :
      0 ≤ (1 / 2) * ((wNeg L - wPos L) * (TauCeti.W1p.intervalTraceL hL uPos).2 ^ 2 +
        (wPos 0 * k ^ 2 - wNeg 0) * (TauCeti.W1p.intervalTraceL hL uNeg).1 ^ 2) := by
    rw [hbcL, zero_mul, zero_add]
    exact mul_nonneg (by norm_num) (mul_nonneg hbc0 (sq_nonneg _))
  have hdwPos : ∀ y : ℝ, deriv wPos y = M * (wPos y + wNeg y) := by
    intro y
    have hsub : HasDerivAt (fun x : ℝ ↦ x - L) 1 y := by
      simpa using (hasDerivAt_id y).sub_const L
    have hd : HasDerivAt wPos (2 * M) y := by
      simpa [wPos, Function.comp_def] using
        ((Real.hasDerivAt_affineWeightPlus (2 * M) (y - L)).comp y hsub).congr_deriv (mul_one _)
    rw [hd.deriv]; dsimp only [wPos, wNeg]
    rw [Real.affineWeightPlus_def, Real.affineWeightMinus_def]; ring
  have hdwNeg : ∀ y : ℝ, deriv wNeg y = -M * (wPos y + wNeg y) := by
    intro y
    have hsub : HasDerivAt (fun x : ℝ ↦ x - L) 1 y := by
      simpa using (hasDerivAt_id y).sub_const L
    have hd : HasDerivAt wNeg (-(2 * M)) y := by
      simpa [wNeg, Function.comp_def] using
        ((Real.hasDerivAt_affineWeightMinus (2 * M) (y - L)).comp y hsub).congr_deriv (mul_one _)
    rw [hd.deriv]; dsimp only [wPos, wNeg]
    rw [Real.affineWeightPlus_def, Real.affineWeightMinus_def]; ring
  have hpt : ∀ y ∈ Set.Ioc 0 L,
      0 ≤ deriv wPos y * (TauCeti.W1p.value uPos y) ^ 2 -
        deriv wNeg y * (TauCeti.W1p.value uNeg y) ^ 2 -
        2 * M * (wPos y + wNeg y) * TauCeti.W1p.value uPos y * TauCeti.W1p.value uNeg y := by
    intro y hy
    rw [hdwPos y, hdwNeg y]
    have hid :
        M * (wPos y + wNeg y) * (TauCeti.W1p.value uPos y) ^ 2 -
          -M * (wPos y + wNeg y) * (TauCeti.W1p.value uNeg y) ^ 2 -
          2 * M * (wPos y + wNeg y) * TauCeti.W1p.value uPos y * TauCeti.W1p.value uNeg y =
        M * (wPos y + wNeg y) * (TauCeti.W1p.value uPos y - TauCeti.W1p.value uNeg y) ^ 2 := by
      ring
    rw [hid]
    have hw_sum : wPos y + wNeg y = 2 := by
      dsimp [wPos, wNeg]; rw [Real.affineWeightPlus_def, Real.affineWeightMinus_def]; ring
    rw [hw_sum]
    exact mul_nonneg (by linarith) (sq_nonneg _)
  have hint_int : Integrable
      (fun y ↦ deriv wPos y * (TauCeti.W1p.value uPos y) ^ 2 -
        deriv wNeg y * (TauCeti.W1p.value uNeg y) ^ 2 -
        2 * M * (wPos y + wNeg y) * TauCeti.W1p.value uPos y * TauCeti.W1p.value uNeg y)
      (volume.restrict (Set.Ioc 0 L)) := by
    let vPos := lpIooEquivIntervalL2 L (TauCeti.W1p.value uPos)
    let vNeg := lpIooEquivIntervalL2 L (TauCeti.W1p.value uNeg)
    have h1 : Integrable (fun y ↦ deriv wPos y * (TauCeti.W1p.value uPos y) ^ 2)
        (volume.restrict (Set.Ioc 0 L)) := by
      refine (integrable_Ioc_mul_sq' (hwPos.continuous_deriv le_rfl).continuousOn
        vPos).congr ?_
      filter_upwards [coeFn_lpIooEquivIntervalL2_Ioc (TauCeti.W1p.value uPos)] with y hy
      dsimp only [vPos]; rw [hy]
    have h2 : Integrable (fun y ↦ deriv wNeg y * (TauCeti.W1p.value uNeg y) ^ 2)
        (volume.restrict (Set.Ioc 0 L)) := by
      refine (integrable_Ioc_mul_sq' (hwNeg.continuous_deriv le_rfl).continuousOn
        vNeg).congr ?_
      filter_upwards [coeFn_lpIooEquivIntervalL2_Ioc (TauCeti.W1p.value uNeg)] with y hy
      dsimp only [vNeg]; rw [hy]
    have h3 := integrable_Ioc_two_mul_M_mul_weight_sum M hwPos hwNeg uPos uNeg
    exact (h1.sub h2).sub h3
  have hint_nonneg : 0 ≤ ∫ y in (0 : ℝ)..L,
      (deriv wPos y * (TauCeti.W1p.value uPos y) ^ 2 -
        deriv wNeg y * (TauCeti.W1p.value uNeg y) ^ 2 -
        2 * M * (wPos y + wNeg y) * TauCeti.W1p.value uPos y * TauCeti.W1p.value uNeg y) := by
    rw [intervalIntegral.integral_of_le hL.le]
    exact setIntegral_nonneg_of_ae_restrict
      ((ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall hpt))
  linarith

/-- **Proposition 4 (`\label{proposition1bb}`, instability)**: if $0 \le \mathcal{M}$,
$\mathcal{M} L < \frac{1}{2}$, and $k^2 \ge \frac{1 + 2\mathcal{M} L}{1 - 2\mathcal{M} L}$, then
the closed-loop Bastin--Coron system is not exponentially stable: there exists $c_0 > 0$ such
that $\|(S(t) x_0)\| \ge c_0 \|x_0\|$ for all $x_0 \in \text{bastinCoronDomain}$ and $t \ge 0$,
and hence `¬ IsExponentiallyStableBastinCoron hL M k`. -/
theorem bastinCoron_affine_instability {L M k : ℝ} (hL : 0 < L)
    (hM_nonneg : 0 ≤ M) (hML : M * L < 1 / 2)
    (hk : (1 + 2 * M * L) / (1 - 2 * M * L) ≤ k ^ 2) :
    (∃ c₀ > 0, ∀ x₀ : BastinCoronState L, x₀ ∈ bastinCoronDomain hL k → ∀ t : ℝ, 0 ≤ t →
      c₀ * ‖x₀‖ ≤ ‖(bastinCoronSemigroup hL M k).realOperator t x₀‖) ∧
    ¬ IsExponentiallyStableBastinCoron hL M k := by
  let wPos : ℝ → ℝ := fun y ↦ Real.affineWeightPlus (2 * M) (y - L)
  let wNeg : ℝ → ℝ := fun y ↦ Real.affineWeightMinus (2 * M) (y - L)
  have hwPos : ContDiff ℝ 1 wPos :=
    (Real.contDiff_affineWeightPlus (2 * M)).comp (contDiff_id.sub contDiff_const)
  have hwNeg : ContDiff ℝ 1 wNeg :=
    (Real.contDiff_affineWeightMinus (2 * M)).comp (contDiff_id.sub contDiff_const)
  have hwPos_cont : ContinuousOn wPos (Set.Icc 0 L) := hwPos.continuous.continuousOn
  have hwNeg_cont : ContinuousOn wNeg (Set.Icc 0 L) := hwNeg.continuous.continuousOn
  have hm_pos : 0 < 1 - 2 * M * L := by linarith
  have hMw_pos : 0 < 1 + 2 * M * L := by linarith [mul_nonneg hM_nonneg hL.le]
  have hm_bd : ∀ y ∈ Set.Icc 0 L, 1 - 2 * M * L ≤ wPos y ∧ 1 - 2 * M * L ≤ wNeg y := by
    intro y hy
    dsimp [wPos, wNeg]
    rw [Real.affineWeightPlus_def, Real.affineWeightMinus_def]
    refine ⟨by nlinarith [hy.1, hy.2], by nlinarith [hy.1, hy.2]⟩
  have hMw_bd : ∀ y ∈ Set.Icc 0 L, wPos y ≤ 1 + 2 * M * L ∧ wNeg y ≤ 1 + 2 * M * L := by
    intro y hy
    dsimp [wPos, wNeg]
    rw [Real.affineWeightPlus_def, Real.affineWeightMinus_def]
    refine ⟨by nlinarith [hy.1, hy.2], by nlinarith [hy.1, hy.2]⟩
  let c₀ : ℝ := Real.sqrt ((1 - 2 * M * L) / (1 + 2 * M * L))
  have hc₀_pos : 0 < c₀ := Real.sqrt_pos.mpr (div_pos hm_pos hMw_pos)
  have hlb : ∀ x₀ : BastinCoronState L, x₀ ∈ bastinCoronDomain hL k → ∀ t : ℝ, 0 ≤ t →
      c₀ * ‖x₀‖ ≤ ‖(bastinCoronSemigroup hL M k).realOperator t x₀‖ := by
    intro x₀ hx₀ t ht
    have hlow := mul_norm_sq_le_weightedBastinCoronEnergy hL.le hwPos_cont hwNeg_cont hm_bd x₀
    have hup := weightedBastinCoronEnergy_le_mul_norm_sq hL.le hwPos_cont hwNeg_cont hMw_bd
      ((bastinCoronSemigroup hL M k).realOperator t x₀)
    have hmono := bastinCoron_affine_energy_monotone hL hM_nonneg hML hk x₀ hx₀ t ht
    have hsq : (c₀ * ‖x₀‖) ^ 2 ≤ ‖(bastinCoronSemigroup hL M k).realOperator t x₀‖ ^ 2 := by
      have h1 : ((1 - 2 * M * L) / 2) * ‖x₀‖ ^ 2 ≤
          ((1 + 2 * M * L) / 2) * ‖(bastinCoronSemigroup hL M k).realOperator t x₀‖ ^ 2 :=
        (hlow.trans hmono).trans hup
      have h2 : ((1 - 2 * M * L) / (1 + 2 * M * L)) * ‖x₀‖ ^ 2 ≤
          ‖(bastinCoronSemigroup hL M k).realOperator t x₀‖ ^ 2 := by
        have hhalf : 0 < (1 + 2 * M * L) / 2 := half_pos hMw_pos
        have := (div_le_iff₀' hhalf).mpr h1
        calc ((1 - 2 * M * L) / (1 + 2 * M * L)) * ‖x₀‖ ^ 2
            = (((1 - 2 * M * L) / 2) * ‖x₀‖ ^ 2) / ((1 + 2 * M * L) / 2) := by
              field_simp [hMw_pos.ne']
          _ ≤ ‖(bastinCoronSemigroup hL M k).realOperator t x₀‖ ^ 2 := this
      rw [mul_pow, Real.sq_sqrt (div_nonneg hm_pos.le hMw_pos.le)]
      exact h2
    exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq
  refine ⟨⟨c₀, hc₀_pos, hlb⟩, ?_⟩
  rintro ⟨C, γ, hC, hγ, hdec⟩
  have hne_exists : ∃ x₀ : BastinCoronState L, x₀ ∈ bastinCoronDomain hL k ∧ x₀ ≠ 0 := by
    by_contra! hall
    have hzero : ∀ z : BastinCoronState L, z = 0 := fun z ↦
      (isClosed_singleton.closure_subset_iff.mpr hall) (dense_bastinCoronDomain hL k z)
    let f₁ : ℝ → ℝ := fun _ ↦ 1
    have hf₁ : MemLp f₁ 2 (volume.restrict (Set.Ioc 0 L)) := memLp_const 1
    let z₁ : BastinCoronState L := toBastinCoronState f₁ f₁ hf₁ hf₁
    have hz₁_zero : z₁ = 0 := hzero z₁
    have hnorm1 : ‖z₁.ofLp.1‖ ^ 2 = L := by
      rw [← integral_sq_eq_norm_sq']
      have hae := coeFn_toBastinCoronState_fst f₁ f₁ hf₁ hf₁
      calc ∫ y in Set.Ioc 0 L, (z₁.ofLp.1 y) ^ 2
          = ∫ _ in Set.Ioc (0 : ℝ) L, (1 : ℝ) := by
            refine integral_congr_ae ?_
            filter_upwards [hae] with y hy
            dsimp only [z₁, f₁] at hy ⊢
            rw [hy, one_pow]
        _ = L := by rw [setIntegral_const, Measure.real_def, Real.volume_Ioc]; simp [hL.le]
    have hnorm0 : ‖z₁.ofLp.1‖ ^ 2 = 0 := by rw [hz₁_zero]; simp
    linarith
  obtain ⟨x₀, hx₀_dom, hx₀_ne⟩ := hne_exists
  have hx₀_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀_ne
  have hlim : Tendsto (fun t : ℝ ↦ C * Real.exp (-γ * t) * ‖x₀‖) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ γ * t) atTop atTop := Tendsto.const_mul_atTop hγ tendsto_id
    have h2 : Tendsto (fun t : ℝ ↦ -γ * t) atTop atBot := by
      have h2' := tendsto_neg_atTop_atBot.comp h1
      simpa [Function.comp_def, neg_mul] using h2'
    have h3 : Tendsto (fun t : ℝ ↦ Real.exp (-γ * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp h2
    simpa using (tendsto_const_nhds.mul h3).mul_const ‖x₀‖
  have hev := hlim.eventually (Iio_mem_nhds (mul_pos hc₀_pos hx₀_pos))
  obtain ⟨t, ht_nonneg, ht_lt⟩ := (eventually_ge_atTop (0 : ℝ) |>.and hev).exists
  have h1 := hlb x₀ hx₀_dom t ht_nonneg
  have h2 := hdec x₀ t ht_nonneg
  linarith

end HyperbolicBalance
end arxiv_2410_00671
end Papers
