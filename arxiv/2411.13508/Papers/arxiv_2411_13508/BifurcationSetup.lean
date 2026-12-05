module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan P. Creedon, "Existence of All Wilton
   Ripples of the Kawahara Equation", arXiv:2411.13508 (arXiv:2411.13508v2),
   https://arxiv.org/abs/2411.13508, DOI: https://doi.org/10.1007/s00021-026-01014-9. Original
   paper copyright (c) 2026 Ryan P. Creedon, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md. -/

public import Papers.arxiv_2411_13508.AuxiliaryEquation

/-!
# Kawahara Equation: Smoothness Bootstrap, Reduced Bifurcation Map, and Division API

$H^\infty_{\mathrm{per,even}}$ elliptic regularity bootstrap for traveling-wave solutions and for
the auxiliary solution $u_r(a, b, c_r)$ on a fixed parameter neighborhood, reduced
finite-dimensional bifurcation map $\tilde{\mathcal{B}}$, quartic remainder bounds, analytic
division bridge for `Bifurcation.dividedPow`, and shared rescaling/implicit-branch lemmas. All
results are proved under standard Lean axioms.

## Main declarations

- **$H^\infty$ bootstrap**:
  `Papers.arxiv_2411_13508.exists_evenCircleSobolev_of_kawaharaOp_eq_zero`,
  `Papers.arxiv_2411_13508.contDiff_toRealContinuousMap_of_kawaharaOp_eq_zero`,
  `Papers.arxiv_2411_13508.urLift`, `Papers.arxiv_2411_13508.analyticOnNhd_urLift`,
  `Papers.arxiv_2411_13508.inclusion_urLift_eq_ur`,
  `Papers.arxiv_2411_13508.contDiff_toRealContinuousMap_ur`.
- **Bifurcation map and division bridge**: `Papers.arxiv_2411_13508.tildeB`,
  `Papers.arxiv_2411_13508.termT1`, `Papers.arxiv_2411_13508.termT2`,
  `Papers.arxiv_2411_13508.termT3`, `Papers.arxiv_2411_13508.kawaharaOp_eq_zero_iff_urAux`,
  `Papers.arxiv_2411_13508.analyticOnNhd_tildeB`, `Papers.arxiv_2411_13508.isBigO_termT3`,
  `Papers.arxiv_2411_13508.isBigO_termT2_sub_ur2Quad`,
  `Papers.arxiv_2411_13508.iteratedDeriv_eq_zero_of_isBigO`,
  `Papers.arxiv_2411_13508.dividedPow_analytic_of_sub_isBigO`,
  `Papers.arxiv_2411_13508.isInvertible_prodCLM_of_det_ne_zero`.
- **Shared rescaling and implicit-branch helpers**:
  `Papers.arxiv_2411_13508.isBigO_comp_rescale_norm4`,
  `Papers.arxiv_2411_13508.isBigO_pow_four_pow_three`,
  `Papers.arxiv_2411_13508.isInvertible_inr_comp_fderiv`,
  `Papers.arxiv_2411_13508.analytic_implicit_pair_exists`.

## Source correspondence

In `Kawahara_Wilton_Ripples_v2.tex` (`arXiv:2411.13508v2`):
- Section 2.3 (`\label{Beqn}`--`\label{T3_exp_final}`): `Papers.arxiv_2411_13508.tildeB`,
  `Papers.arxiv_2411_13508.termT1`, `Papers.arxiv_2411_13508.termT2`,
  `Papers.arxiv_2411_13508.termT3`, `Papers.arxiv_2411_13508.kawaharaOp_eq_zero_iff_urAux`,
  `Papers.arxiv_2411_13508.isBigO_termT3`,
  `Papers.arxiv_2411_13508.isBigO_termT2_sub_ur2Quad`.
- Section 2.3.1--2.3.3 bootstrap and implicit-function framework:
  `Papers.arxiv_2411_13508.urLift`, `Papers.arxiv_2411_13508.analyticOnNhd_urLift`,
  `Papers.arxiv_2411_13508.contDiff_toRealContinuousMap_ur`,
  `Papers.arxiv_2411_13508.contDiff_toRealContinuousMap_of_kawaharaOp_eq_zero`,
  `Papers.arxiv_2411_13508.dividedPow_analytic_of_sub_isBigO`,
  `Papers.arxiv_2411_13508.analytic_implicit_pair_exists`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Bifurcation Filter MeasureTheory Set Topology
open TauCeti (CircleSobolev)
open AddCircle (EvenCircleSobolev)
open scoped ContDiff Real Nat

namespace Papers.arxiv_2411_13508

local instance instFactTwoPiPosBifSetup : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
local instance instFactHalfLtFourBifSetup : Fact ((1 / 2 : ℝ) < 4) := ⟨by norm_num⟩

/-! ### 1. $H^\infty_{\mathrm{per,even}}$ Regularity Bootstrap on a Fixed Neighborhood -/

section SmoothnessBootstrap

private lemma kawaharaOp_eq_zero_iff_shiftBiharmonic {K : ℕ} {s₀ : ℝ} (hs₀ : 0 ≤ s₀) (c : ℝ)
    (u : EvenCircleSobolev (s₀ + 4)) :
    kawaharaOp K (c, EvenCircleSobolev.inclusion (by linarith : 4 ≤ s₀ + 4) u) = 0 ↔
      EvenCircleSobolev.shiftBiharmonicEquiv (betaParam K) (betaParam_pos K) s₀ u =
        (1 - c) • EvenCircleSobolev.inclusion (by linarith : s₀ ≤ s₀ + 4) u -
          EvenCircleSobolev.secondDeriv (2 * π) (by linarith : s₀ + 2 ≤ s₀ + 4) u -
          EvenCircleSobolev.inclusion (by linarith : s₀ ≤ s₀ + 4) (by
            let _ : Fact (1 / 2 < s₀ + 4) := ⟨by linarith⟩
            exact u * u) := by
  let _ : Fact (1 / 2 < s₀ + 4) := ⟨by linarith⟩
  have hmul : (EvenCircleSobolev.inclusion (by linarith : 4 ≤ s₀ + 4) u *
      EvenCircleSobolev.inclusion (by linarith : 4 ≤ s₀ + 4) u).realCoeff = (u * u).realCoeff := by
    ext n; rw [EvenCircleSobolev.realCoeff_mul, EvenCircleSobolev.realCoeff_mul]; simp
  have hpi : 2 * π ≠ 0 := Real.two_pi_pos.ne'
  have hstep : EvenCircleSobolev.inclusion hs₀
      (EvenCircleSobolev.shiftBiharmonicEquiv (betaParam K) (betaParam_pos K) s₀ u -
        ((1 - c) • EvenCircleSobolev.inclusion (by linarith : s₀ ≤ s₀ + 4) u -
          EvenCircleSobolev.secondDeriv (2 * π) (by linarith : s₀ + 2 ≤ s₀ + 4) u -
          EvenCircleSobolev.inclusion (by linarith : s₀ ≤ s₀ + 4) (u * u))) =
      kawaharaOp K (c, EvenCircleSobolev.inclusion (by linarith : 4 ≤ s₀ + 4) u) := by
    refine EvenCircleSobolev.ext_realCoeff fun n ↦ ?_
    simp only [EvenCircleSobolev.realCoeff_inclusion, EvenCircleSobolev.realCoeff_sub,
      EvenCircleSobolev.realCoeff_shiftBiharmonicEquiv, EvenCircleSobolev.realCoeff_smul,
      EvenCircleSobolev.realCoeff_secondDeriv, kawaharaOp_apply, EvenCircleSobolev.realCoeff_add,
      realCoeff_kawaharaLin]
    rw [congrFun hmul n]
    have hdiv : 2 * π * (n : ℝ) / (2 * π) = (n : ℝ) := by field_simp
    rw [hdiv]
    ring
  rw [← hstep, ← map_zero (EvenCircleSobolev.inclusion hs₀),
    (EvenCircleSobolev.inclusion_injective hs₀).eq_iff, sub_eq_zero]

/-- One-step elliptic bootstrap in `EvenCircleSobolev`: if `u : EvenCircleSobolev s` (`s ≥ 4`)
solves `kawaharaOp K (c, inclusion _ u) = 0`, then `u` lifts to `EvenCircleSobolev (s + 2)`. -/
theorem exists_evenCircleSobolev_add_two_of_kawaharaOp_eq_zero {K : ℕ} {s : ℝ} (hs : 4 ≤ s)
    {c : ℝ} {u : EvenCircleSobolev s}
    (hu : kawaharaOp K (c, EvenCircleSobolev.inclusion hs u) = 0) :
    ∃ v : EvenCircleSobolev (s + 2), EvenCircleSobolev.inclusion (by linarith) v = u := by
  let s₀ : ℝ := s - 4
  have hs₀ : 0 ≤ s₀ := by dsimp [s₀]; linarith
  have hle : s₀ + 4 ≤ s := by dsimp [s₀]; linarith
  have hge : s ≤ s₀ + 4 := by dsimp [s₀]; linarith
  let u' : EvenCircleSobolev (s₀ + 4) := EvenCircleSobolev.inclusion hle u
  have hu' : kawaharaOp K (c, EvenCircleSobolev.inclusion (by linarith : 4 ≤ s₀ + 4) u') = 0 := by
    simpa [u', EvenCircleSobolev.inclusion_inclusion] using hu
  have heq := (kawaharaOp_eq_zero_iff_shiftBiharmonic hs₀ c u').mp hu'
  let _ : Fact (1 / 2 < s) := ⟨by linarith⟩
  let _ : Fact (1 / 2 < s₀ + 4) := ⟨by linarith⟩
  let rhs : EvenCircleSobolev (s₀ + 2) :=
    (1 - c) • EvenCircleSobolev.inclusion (by linarith : s₀ + 2 ≤ s) u -
      EvenCircleSobolev.secondDeriv (2 * π) (by linarith : (s₀ + 2) + 2 ≤ s) u -
      EvenCircleSobolev.inclusion (by linarith : s₀ + 2 ≤ s) (u * u)
  let v₀ : EvenCircleSobolev ((s₀ + 2) + 4) :=
    (EvenCircleSobolev.shiftBiharmonicEquiv (betaParam K) (betaParam_pos K) (s₀ + 2)).symm rhs
  let v : EvenCircleSobolev (s + 2) :=
    EvenCircleSobolev.inclusion (by dsimp [s₀]; linarith : s + 2 ≤ (s₀ + 2) + 4) v₀
  refine ⟨v, EvenCircleSobolev.ext_realCoeff fun n ↦ ?_⟩
  have hpos : 1 + betaParam K * (n : ℝ) ^ 4 ≠ 0 :=
    ne_of_gt (by have := betaParam_pos K; positivity)
  have h1 := congrArg (fun x : EvenCircleSobolev s₀ ↦ x.realCoeff n) heq
  rw [EvenCircleSobolev.realCoeff_shiftBiharmonicEquiv] at h1
  have huu : (u' * u').realCoeff n = (u * u).realCoeff n := by
    rw [EvenCircleSobolev.realCoeff_mul, EvenCircleSobolev.realCoeff_mul]; simp [u']
  have hpi : 2 * π ≠ 0 := Real.two_pi_pos.ne'
  have hdiv : 2 * π * (n : ℝ) / (2 * π) = (n : ℝ) := by field_simp
  simp only [EvenCircleSobolev.realCoeff_sub, EvenCircleSobolev.realCoeff_smul,
    EvenCircleSobolev.realCoeff_inclusion, EvenCircleSobolev.realCoeff_secondDeriv,
    hdiv, huu, u'] at h1
  have hv : v.realCoeff n = (1 + betaParam K * (n : ℝ) ^ 4)⁻¹ * rhs.realCoeff n := by
    simp only [v, v₀, EvenCircleSobolev.realCoeff_inclusion,
      EvenCircleSobolev.realCoeff_shiftBiharmonicEquiv_symm]
  have hrhs : rhs.realCoeff n =
      (1 - c) * u.realCoeff n - -(n : ℝ) ^ 2 * u.realCoeff n - (u * u).realCoeff n := by
    simp [rhs, EvenCircleSobolev.realCoeff_secondDeriv, hdiv]
  rw [EvenCircleSobolev.realCoeff_inclusion, hv, hrhs, ← h1]
  field_simp [hpos]

/-- Inductive $H^{4 + 2n}$ regularity lift for any `H^4` solution of `kawaharaOp K (c, u) = 0`. -/
theorem exists_evenCircleSobolev_of_kawaharaOp_eq_zero (K : ℕ) {c : ℝ} {u : EvenCircleSobolev 4}
    (hu : kawaharaOp K (c, u) = 0) (n : ℕ) :
    ∃ v : EvenCircleSobolev (4 + 2 * (n : ℝ)),
      EvenCircleSobolev.inclusion (by linarith : 4 ≤ 4 + 2 * (n : ℝ)) v = u := by
  induction n with
  | zero =>
    refine ⟨EvenCircleSobolev.inclusion (by norm_num) u,
      EvenCircleSobolev.ext_realCoeff fun k ↦ by simp⟩
  | succ n ih =>
    obtain ⟨v_n, hv_n⟩ := ih
    have hsn : (4 : ℝ) ≤ 4 + 2 * (n : ℝ) := by linarith
    have huv : kawaharaOp K (c, EvenCircleSobolev.inclusion hsn v_n) = 0 := by rwa [hv_n]
    obtain ⟨w, hw⟩ := exists_evenCircleSobolev_add_two_of_kawaharaOp_eq_zero hsn huv
    let w' : EvenCircleSobolev (4 + 2 * ((n + 1 : ℕ) : ℝ)) :=
      EvenCircleSobolev.inclusion (by push_cast; linarith) w
    refine ⟨w', EvenCircleSobolev.ext_realCoeff fun k ↦ ?_⟩
    have h1 := congrArg (fun x : EvenCircleSobolev (4 + 2 * (n : ℝ)) ↦ x.realCoeff k) hw
    have h2 := congrArg (fun x : EvenCircleSobolev 4 ↦ x.realCoeff k) hv_n
    simp only [EvenCircleSobolev.realCoeff_inclusion, w'] at h1 h2 ⊢
    exact h1.trans h2

/-- Any `H^4` solution `u` of `kawaharaOp K (c, u) = 0` has a $C^\infty$ real-valued periodic
representative (`u ∈ H^\infty_{\mathrm{per,even}}`). -/
theorem contDiff_toRealContinuousMap_of_kawaharaOp_eq_zero (K : ℕ) {c : ℝ}
    {u : EvenCircleSobolev 4} (hu : kawaharaOp K (c, u) = 0) :
    ContDiff ℝ ∞ fun x : ℝ ↦ EvenCircleSobolev.toRealContinuousMap (2 * π) (by norm_num) u x := by
  rw [contDiff_infty]
  intro k
  obtain ⟨v, hv⟩ := exists_evenCircleSobolev_of_kawaharaOp_eq_zero K hu k
  have hk : (k : ℝ) + 1 / 2 < 4 + 2 * (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hrep : (fun x : ℝ ↦ EvenCircleSobolev.toRealContinuousMap (2 * π) (by norm_num) u x) =
      fun x : ℝ ↦ EvenCircleSobolev.toRealContinuousMap (2 * π) (by linarith) v x := by
    ext x
    rw [← hv, EvenCircleSobolev.toRealContinuousMap_inclusion]
  rw [hrep]
  exact EvenCircleSobolev.contDiff_toRealContinuousMap (2 * π) hk v

private lemma half_lt_four_add_two_mul (n : ℕ) : (1 / 2 : ℝ) < 4 + 2 * (n : ℝ) := by
  linarith [Nat.cast_nonneg (α := ℝ) n]

private instance instFactHalfLtLift (n : ℕ) : Fact ((1 / 2 : ℝ) < 4 + 2 * (n : ℝ)) :=
  ⟨half_lt_four_add_two_mul n⟩

private def auxLiftStep (K : ℕ) (n : ℕ) (p : ℝ × ℝ × ℝ)
    (v : EvenCircleSobolev (4 + 2 * (n : ℝ))) :
    EvenCircleSobolev (4 + 2 * ((n + 1 : ℕ) : ℝ)) :=
  let s : ℝ := 2 + 2 * (n : ℝ)
  have hs_le : s ≤ 4 + 2 * (n : ℝ) := by dsimp [s]; linarith
  have hs_der : s + 2 ≤ 4 + 2 * (n : ℝ) := by dsimp [s]; linarith
  let u0 : EvenCircleSobolev (4 + 2 * (n : ℝ)) :=
    p.1 • EvenCircleSobolev.cosMode (4 + 2 * (n : ℝ)) 1 +
      p.2.1 • EvenCircleSobolev.cosMode (4 + 2 * (n : ℝ)) K
  let rhs : EvenCircleSobolev s :=
    (1 - baseSpeed K - p.2.2) • EvenCircleSobolev.inclusion hs_le v -
      EvenCircleSobolev.secondDeriv (2 * π) hs_der v -
      projQ s K (EvenCircleSobolev.inclusion hs_le ((u0 + v) ^ 2))
  let lifted : EvenCircleSobolev (s + 4) :=
    (EvenCircleSobolev.shiftBiharmonicEquiv (betaParam K) (betaParam_pos K) s).symm rhs
  EvenCircleSobolev.inclusion (by dsimp [s]; push_cast; linarith) lifted

/-- Recursive bootstrap lift `urLift K hK n : ℝ × ℝ × ℝ → EvenCircleSobolev (4 + 2 * n)` of
`ur K hK`, analytic in `(a, b, c_r)` on the fixed neighborhood `auxOpen K hK` for every `n : ℕ`. -/
def urLift (K : ℕ) (hK : 2 ≤ K) :
    (n : ℕ) → ℝ × ℝ × ℝ → EvenCircleSobolev (4 + 2 * (n : ℝ))
  | 0 => fun p ↦ EvenCircleSobolev.inclusion (by norm_num) (ur K hK p)
  | n + 1 => fun p ↦ auxLiftStep K n p (urLift K hK n p)

private lemma analyticAt_auxLiftStep (K : ℕ) (n : ℕ) {p₀ : ℝ × ℝ × ℝ}
    {v : ℝ × ℝ × ℝ → EvenCircleSobolev (4 + 2 * (n : ℝ))} (hv : AnalyticAt ℝ v p₀) :
    AnalyticAt ℝ (fun p ↦ auxLiftStep K n p (v p)) p₀ := by
  let s : ℝ := 2 + 2 * (n : ℝ)
  have hs_le : s ≤ 4 + 2 * (n : ℝ) := by dsimp [s]; linarith
  have hs_der : s + 2 ≤ 4 + 2 * (n : ℝ) := by dsimp [s]; linarith
  have hp1 : AnalyticAt ℝ (fun p : ℝ × ℝ × ℝ ↦ p.1) p₀ := analyticAt_fst
  have hp21 : AnalyticAt ℝ (fun p : ℝ × ℝ × ℝ ↦ p.2.1) p₀ :=
    analyticAt_fst.comp analyticAt_snd
  have hp22 : AnalyticAt ℝ (fun p : ℝ × ℝ × ℝ ↦ p.2.2) p₀ :=
    analyticAt_snd.comp analyticAt_snd
  have hu0 : AnalyticAt ℝ (fun p : ℝ × ℝ × ℝ ↦
      p.1 • EvenCircleSobolev.cosMode (4 + 2 * (n : ℝ)) 1 +
        p.2.1 • EvenCircleSobolev.cosMode (4 + 2 * (n : ℝ)) K) p₀ :=
    (hp1.smul analyticAt_const).add (hp21.smul analyticAt_const)
  have hsum : AnalyticAt ℝ (fun p : ℝ × ℝ × ℝ ↦
      (p.1 • EvenCircleSobolev.cosMode (4 + 2 * (n : ℝ)) 1 +
        p.2.1 • EvenCircleSobolev.cosMode (4 + 2 * (n : ℝ)) K) + v p) p₀ := hu0.add hv
  have hmul : AnalyticAt ℝ (fun p : ℝ × ℝ × ℝ ↦
      ((p.1 • EvenCircleSobolev.cosMode (4 + 2 * (n : ℝ)) 1 +
        p.2.1 • EvenCircleSobolev.cosMode (4 + 2 * (n : ℝ)) K) + v p) *
      ((p.1 • EvenCircleSobolev.cosMode (4 + 2 * (n : ℝ)) 1 +
        p.2.1 • EvenCircleSobolev.cosMode (4 + 2 * (n : ℝ)) K) + v p)) p₀ :=
    (EvenCircleSobolev.analyticAt_mul _).comp (hsum.prod hsum)
  have hsq : AnalyticAt ℝ (fun p : ℝ × ℝ × ℝ ↦
      ((p.1 • EvenCircleSobolev.cosMode (4 + 2 * (n : ℝ)) 1 +
        p.2.1 • EvenCircleSobolev.cosMode (4 + 2 * (n : ℝ)) K) + v p) ^ 2) p₀ := by
    simpa only [sq] using hmul
  have hrhs : AnalyticAt ℝ (fun p : ℝ × ℝ × ℝ ↦
      (1 - baseSpeed K - p.2.2) • EvenCircleSobolev.inclusion hs_le (v p) -
        EvenCircleSobolev.secondDeriv (2 * π) hs_der (v p) -
        projQ s K (EvenCircleSobolev.inclusion hs_le
          (((p.1 • EvenCircleSobolev.cosMode (4 + 2 * (n : ℝ)) 1 +
            p.2.1 • EvenCircleSobolev.cosMode (4 + 2 * (n : ℝ)) K) +
            v p) ^ 2))) p₀ :=
    (((analyticAt_const.sub hp22).smul
        (((EvenCircleSobolev.inclusion hs_le).analyticAt _).comp hv)).sub
      (((EvenCircleSobolev.secondDeriv (2 * π) hs_der).analyticAt _).comp hv)).sub
      (((projQ s K).analyticAt _).comp
        (((EvenCircleSobolev.inclusion hs_le).analyticAt _).comp hsq))
  have hlifted :=
    ((EvenCircleSobolev.shiftBiharmonicEquiv (betaParam K) (betaParam_pos K)
      s).symm.toContinuousLinearMap.analyticAt _).comp hrhs
  change AnalyticAt ℝ (fun p ↦ EvenCircleSobolev.inclusion
    (by dsimp [s]; push_cast; linarith : 4 + 2 * ((n + 1 : ℕ) : ℝ) ≤ s + 4)
    ((EvenCircleSobolev.shiftBiharmonicEquiv (betaParam K) (betaParam_pos K)
      s).symm.toContinuousLinearMap _)) p₀
  exact ((EvenCircleSobolev.inclusion
    (by dsimp [s]; push_cast; linarith : 4 + 2 * ((n + 1 : ℕ) : ℝ) ≤ s + 4)).analyticAt
    _).comp hlifted

/-- Every bootstrap lift `urLift K hK n` is real-analytic on the fixed open neighborhood
`auxOpen K hK` (independent of `n`). -/
theorem analyticOnNhd_urLift (K : ℕ) (hK : 2 ≤ K) (n : ℕ) :
    AnalyticOnNhd ℝ (urLift K hK n) (auxOpen K hK) := by
  induction n with
  | zero =>
    intro p hp
    exact ((EvenCircleSobolev.inclusion (by norm_num)).analyticAt _).comp
      (analyticOnNhd_ur K hK p hp)
  | succ n ih =>
    intro p hp
    exact analyticAt_auxLiftStep K n (ih p hp)

/-- On `auxOpen K hK`, each `urLift K hK n p` projects identically to `ur K hK p` in
`EvenCircleSobolev 4`. -/
theorem inclusion_urLift_eq_ur (K : ℕ) (hK : 2 ≤ K) (n : ℕ) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ auxOpen K hK) :
    EvenCircleSobolev.inclusion (by linarith : 4 ≤ 4 + 2 * (n : ℝ)) (urLift K hK n p) =
      ur K hK p := by
  induction n with
  | zero =>
    refine EvenCircleSobolev.ext_realCoeff fun k ↦ ?_
    simp [urLift]
  | succ n ih =>
    let s : ℝ := 2 + 2 * (n : ℝ)
    have hs_le : s ≤ 4 + 2 * (n : ℝ) := by dsimp [s]; linarith
    have hs_der : s + 2 ≤ 4 + 2 * (n : ℝ) := by dsimp [s]; linarith
    have hA := kawaharaAuxA_urAux K hK hp
    rw [kawaharaAuxA_eq hK] at hA
    refine EvenCircleSobolev.ext_realCoeff fun k ↦ ?_
    have hdivk : 2 * π * (k : ℝ) / (2 * π) = (k : ℝ) := by
      have hpi : 2 * π ≠ 0 := Real.two_pi_pos.ne'
      field_simp
    have hA_k := congrArg (fun x : EvenCircleSobolev 0 ↦ x.realCoeff k) hA
    have h_ih_all : ∀ m : ℤ, (urLift K hK n p).realCoeff m = (ur K hK p).realCoeff m := fun m ↦ by
      have hm := congrArg (fun x : EvenCircleSobolev 4 ↦ x.realCoeff m) ih
      simpa only [EvenCircleSobolev.realCoeff_inclusion] using hm
    have hmul_eq : ∀ m : ℤ,
        ((p.1 • EvenCircleSobolev.cosMode 4 1 + p.2.1 • EvenCircleSobolev.cosMode 4 K +
          ur K hK p) ^ 2).realCoeff m =
        ((p.1 • EvenCircleSobolev.cosMode (4 + 2 * (n : ℝ)) 1 +
          p.2.1 • EvenCircleSobolev.cosMode (4 + 2 * (n : ℝ)) K +
          urLift K hK n p) ^ 2).realCoeff m := fun m ↦ by
      simp only [sq, EvenCircleSobolev.realCoeff_mul, EvenCircleSobolev.realCoeff_add,
        EvenCircleSobolev.realCoeff_smul, EvenCircleSobolev.realCoeff_cosMode]
      congr 1 with j
      rw [h_ih_all (m - j), h_ih_all j]
    have hprojQ_k :
        (projQ 0 K (EvenCircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 4)
          ((p.1 • EvenCircleSobolev.cosMode 4 1 + p.2.1 • EvenCircleSobolev.cosMode 4 K +
            ur K hK p) ^ 2))).realCoeff k =
        (projQ s K (EvenCircleSobolev.inclusion hs_le
          ((p.1 • EvenCircleSobolev.cosMode (4 + 2 * (n : ℝ)) 1 +
            p.2.1 • EvenCircleSobolev.cosMode (4 + 2 * (n : ℝ)) K +
            urLift K hK n p) ^ 2))).realCoeff k := by
      simp only [realCoeff_projQ, realCoeff_projP, EvenCircleSobolev.realCoeff_inclusion,
        EvenCircleSobolev.realCoeff_cosMode, hmul_eq k,
        EvenCircleSobolev.cosCoeffCLM_inclusion]
      rw [EvenCircleSobolev.cosCoeffCLM_of_pos _ one_pos,
        EvenCircleSobolev.cosCoeffCLM_of_pos _ one_pos,
        EvenCircleSobolev.cosCoeffCLM_of_pos _ (by omega : 0 < K),
        EvenCircleSobolev.cosCoeffCLM_of_pos _ (by omega : 0 < K)]
      simp only [Nat.cast_one]
      rw [hmul_eq 1, hmul_eq (K : ℤ)]
    have hQsh : (projQ 0 K (shiftedLin K (ur K hK p))).realCoeff k =
        shiftedLinSymbol K k * (ur K hK p).realCoeff k := by
      rw [projQ_shiftedLin, realCoeff_shiftedLin]
    have hsym_k : shiftedLinSymbol K k =
        baseSpeed K - (k : ℝ) ^ 2 + betaParam K * (k : ℝ) ^ 4 := by
      rw [shiftedLinSymbol_def, baseSpeed_eq, betaParam_def]
      have hden : (1 + (K : ℝ) ^ 2) ≠ 0 := by positivity
      field_simp; ring
    simp only [EvenCircleSobolev.realCoeff_add, EvenCircleSobolev.realCoeff_smul,
      EvenCircleSobolev.realCoeff_inclusion, EvenCircleSobolev.realCoeff_zero,
      coe_urAux] at hA_k
    rw [hQsh, hsym_k, hprojQ_k] at hA_k
    have h_lift : (urLift K hK (n + 1) p).realCoeff k =
        (1 + betaParam K * (k : ℝ) ^ 4)⁻¹ *
          ((1 - baseSpeed K - p.2.2) * (urLift K hK n p).realCoeff k -
            (-(k : ℝ) ^ 2 * (urLift K hK n p).realCoeff k) -
            (projQ s K (EvenCircleSobolev.inclusion hs_le
              ((p.1 • EvenCircleSobolev.cosMode (4 + 2 * (n : ℝ)) 1 +
                p.2.1 • EvenCircleSobolev.cosMode (4 + 2 * (n : ℝ)) K +
                urLift K hK n p) ^ 2))).realCoeff k) := by
      change (auxLiftStep K n p (urLift K hK n p)).realCoeff k = _
      simp only [auxLiftStep, EvenCircleSobolev.realCoeff_inclusion,
        EvenCircleSobolev.realCoeff_shiftBiharmonicEquiv_symm, EvenCircleSobolev.realCoeff_sub,
        EvenCircleSobolev.realCoeff_smul, EvenCircleSobolev.realCoeff_secondDeriv, hdivk]
      rfl
    rw [EvenCircleSobolev.realCoeff_inclusion, h_lift, h_ih_all k]
    have hpos : 1 + betaParam K * (k : ℝ) ^ 4 ≠ 0 :=
      ne_of_gt (by have := betaParam_pos K; positivity)
    have hsol : (projQ s K (EvenCircleSobolev.inclusion hs_le
        ((p.1 • EvenCircleSobolev.cosMode (4 + 2 * (n : ℝ)) 1 +
          p.2.1 • EvenCircleSobolev.cosMode (4 + 2 * (n : ℝ)) K +
          urLift K hK n p) ^ 2))).realCoeff k =
        -(p.2.2 * (ur K hK p).realCoeff k +
          (baseSpeed K - (k : ℝ) ^ 2 + betaParam K * (k : ℝ) ^ 4) * (ur K hK p).realCoeff k) :=
      eq_neg_of_add_eq_zero_right hA_k
    rw [hsol]
    field_simp [hpos]
    ring

/-- For every `p ∈ auxOpen K hK`, the spatial profile of `ur K hK p` is $C^\infty$
(`H^\infty_{\mathrm{per,even}}`). -/
theorem contDiff_toRealContinuousMap_ur (K : ℕ) (hK : 2 ≤ K) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ auxOpen K hK) :
    ContDiff ℝ ∞ fun x : ℝ ↦
      EvenCircleSobolev.toRealContinuousMap (2 * π) (by norm_num) (ur K hK p) x := by
  rw [contDiff_infty]
  intro k
  have hk : (k : ℝ) + 1 / 2 < 4 + 2 * (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hrep : (fun x : ℝ ↦
      EvenCircleSobolev.toRealContinuousMap (2 * π) (by norm_num) (ur K hK p) x) =
      fun x : ℝ ↦
        EvenCircleSobolev.toRealContinuousMap (2 * π) (by linarith) (urLift K hK k p) x := by
    ext x
    rw [← inclusion_urLift_eq_ur K hK k hp, EvenCircleSobolev.toRealContinuousMap_inclusion]
  rw [hrep]
  exact EvenCircleSobolev.contDiff_toRealContinuousMap (2 * π) hk (urLift K hK k p)

end SmoothnessBootstrap

/-! ### 2. Reduced Bifurcation Equation `tildeB`, `T₁, T₂, T₃`, and `dividedPow` Bridge -/

section BifurcationReduction

/-- Reduced finite-dimensional bifurcation map $\tilde{\mathcal{B}} : \mathbb{R}^3 \to
\mathbb{R}^2$. -/
@[expose] def tildeB (K : ℕ) (hK : 2 ≤ K) (p : ℝ × ℝ × ℝ) : ℝ × ℝ :=
  let full := p.1 • EvenCircleSobolev.cosMode 4 1 + p.2.1 • EvenCircleSobolev.cosMode 4 K +
    ur K hK p
  (EvenCircleSobolev.cosCoeffCLM 4 1 (full ^ 2) + p.1 * p.2.2,
    EvenCircleSobolev.cosCoeffCLM 4 K (full ^ 2) + p.2.1 * p.2.2)

/-- Leading mode-squared term $\mathcal{T}_{k, 1}(a, b)$. -/
@[expose] def termT1 (K k : ℕ) (a b : ℝ) : ℝ :=
  EvenCircleSobolev.cosCoeffCLM 4 k
    ((a • EvenCircleSobolev.cosMode 4 1 + b • EvenCircleSobolev.cosMode 4 K) ^ 2)

/-- Linear-in-`u_r` interaction term $\mathcal{T}_{k, 2}(a, b, c_r)$. -/
@[expose] def termT2 (K : ℕ) (hK : 2 ≤ K) (k : ℕ) (p : ℝ × ℝ × ℝ) : ℝ :=
  EvenCircleSobolev.cosCoeffCLM 4 k
    ((2 : ℝ) • ((p.1 • EvenCircleSobolev.cosMode 4 1 + p.2.1 • EvenCircleSobolev.cosMode 4 K) *
      ur K hK p))

/-- Quadratic-in-`u_r` remainder term $\mathcal{T}_{k, 3}(a, b, c_r)$. -/
@[expose] def termT3 (K : ℕ) (hK : 2 ≤ K) (k : ℕ) (p : ℝ × ℝ × ℝ) : ℝ :=
  EvenCircleSobolev.cosCoeffCLM 4 k (ur K hK p ^ 2)

/-- Decomposition of the first component of `tildeB K hK p` into `termT1`, `termT2`, `termT3`,
and `p.1 * p.2.2`. -/
theorem tildeB_fst_eq (K : ℕ) (hK : 2 ≤ K) (p : ℝ × ℝ × ℝ) :
    (tildeB K hK p).1 =
      termT1 K 1 p.1 p.2.1 + termT2 K hK 1 p + termT3 K hK 1 p + p.1 * p.2.2 := by
  simp only [tildeB, termT1, termT2, termT3]
  have hsq : (p.1 • EvenCircleSobolev.cosMode 4 1 + p.2.1 • EvenCircleSobolev.cosMode 4 K +
      ur K hK p) ^ 2 =
      (p.1 • EvenCircleSobolev.cosMode 4 1 + p.2.1 • EvenCircleSobolev.cosMode 4 K) ^ 2 +
        (2 : ℝ) • ((p.1 • EvenCircleSobolev.cosMode 4 1 +
          p.2.1 • EvenCircleSobolev.cosMode 4 K) * ur K hK p) +
        ur K hK p ^ 2 := by
    rw [two_smul]; ring
  rw [hsq, map_add, map_add]

/-- Decomposition of the second component of `tildeB K hK p` into `termT1`, `termT2`, `termT3`,
and `p.2.1 * p.2.2`. -/
theorem tildeB_snd_eq (K : ℕ) (hK : 2 ≤ K) (p : ℝ × ℝ × ℝ) :
    (tildeB K hK p).2 =
      termT1 K K p.1 p.2.1 + termT2 K hK K p + termT3 K hK K p + p.2.1 * p.2.2 := by
  simp only [tildeB, termT1, termT2, termT3]
  have hsq : (p.1 • EvenCircleSobolev.cosMode 4 1 + p.2.1 • EvenCircleSobolev.cosMode 4 K +
      ur K hK p) ^ 2 =
      (p.1 • EvenCircleSobolev.cosMode 4 1 + p.2.1 • EvenCircleSobolev.cosMode 4 K) ^ 2 +
        (2 : ℝ) • ((p.1 • EvenCircleSobolev.cosMode 4 1 +
          p.2.1 • EvenCircleSobolev.cosMode 4 K) * ur K hK p) +
        ur K hK p ^ 2 := by
    rw [two_smul]; ring
  rw [hsq, map_add, map_add]

/-- Equivalence between `kawaharaBifB K (urAux K hK p) p.1 p.2.1 p.2.2 = 0` and
`tildeB K hK p = 0`. -/
theorem kawaharaBifB_urAux_eq_zero_iff (K : ℕ) (hK : 2 ≤ K) (p : ℝ × ℝ × ℝ) :
    kawaharaBifB K (urAux K hK p) p.1 p.2.1 p.2.2 = 0 ↔ tildeB K hK p = 0 := by
  rw [kawaharaBifB_eq_zero_iff hK, tildeB, Prod.ext_iff]
  simp [coe_urAux]

/-- Local equivalence between `kawaharaOp = 0` and `(w = urAux p) ∧ (tildeB p = 0)`
on `auxOpen K hK`. -/
theorem kawaharaOp_eq_zero_iff_urAux (K : ℕ) (hK : 2 ≤ K) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ auxOpen K hK) {w : nullCompl K} (hw : w ∈ auxValOpen K hK) :
    kawaharaOp K (baseSpeed K + p.2.2,
        p.1 • EvenCircleSobolev.cosMode 4 1 + p.2.1 • EvenCircleSobolev.cosMode 4 K +
          (w : EvenCircleSobolev 4)) = 0 ↔
      w = urAux K hK p ∧ tildeB K hK p = 0 := by
  rw [← kawaharaAuxG_def, kawaharaAuxG_eq_zero_iff_urAux K hK hp hw,
    kawaharaBifB_urAux_eq_zero_iff K hK p]

/-- Real-analyticity of `tildeB K hK` on `auxOpen K hK`. -/
theorem analyticOnNhd_tildeB (K : ℕ) (hK : 2 ≤ K) :
    AnalyticOnNhd ℝ (tildeB K hK) (auxOpen K hK) := by
  intro p hp
  have hp1 : AnalyticAt ℝ (fun q : ℝ × ℝ × ℝ ↦ q.1) p := analyticAt_fst
  have hp21 : AnalyticAt ℝ (fun q : ℝ × ℝ × ℝ ↦ q.2.1) p := analyticAt_fst.comp analyticAt_snd
  have hp22 : AnalyticAt ℝ (fun q : ℝ × ℝ × ℝ ↦ q.2.2) p := analyticAt_snd.comp analyticAt_snd
  have hur := analyticOnNhd_ur K hK p hp
  have hfull : AnalyticAt ℝ (fun q : ℝ × ℝ × ℝ ↦
      q.1 • EvenCircleSobolev.cosMode 4 1 + q.2.1 • EvenCircleSobolev.cosMode 4 K +
        ur K hK q) p :=
    ((hp1.smul analyticAt_const).add (hp21.smul analyticAt_const)).add hur
  have hmul : AnalyticAt ℝ (fun q : ℝ × ℝ × ℝ ↦
      (q.1 • EvenCircleSobolev.cosMode 4 1 + q.2.1 • EvenCircleSobolev.cosMode 4 K +
        ur K hK q) *
      (q.1 • EvenCircleSobolev.cosMode 4 1 + q.2.1 • EvenCircleSobolev.cosMode 4 K +
        ur K hK q)) p :=
    (EvenCircleSobolev.analyticAt_mul _).comp (hfull.prod hfull)
  have hsq : AnalyticAt ℝ (fun q : ℝ × ℝ × ℝ ↦
      (q.1 • EvenCircleSobolev.cosMode 4 1 + q.2.1 • EvenCircleSobolev.cosMode 4 K +
        ur K hK q) ^ 2) p := by
    simpa only [sq] using hmul
  exact ((((EvenCircleSobolev.cosCoeffCLM 4 1).analyticAt _).comp hsq).add (hp1.mul hp22)).prod
    ((((EvenCircleSobolev.cosCoeffCLM 4 K).analyticAt _).comp hsq).add (hp21.mul hp22))

/-- Quartic bound $\mathcal{T}_{k, 3} = O(\|(a, b, c_r)\|^4)$ near `(0, 0, 0)`. -/
theorem isBigO_termT3 (K : ℕ) (hK : 2 ≤ K) (k : ℕ) :
    termT3 K hK k =O[𝓝 (0 : ℝ × ℝ × ℝ)] (fun p ↦ ‖p‖ ^ 4) := by
  obtain ⟨C, hC⟩ := (isBigO_ur_sq K hK).bound
  let M : ℝ := ‖EvenCircleSobolev.mulCLM (s := 4)‖
  refine Asymptotics.isBigO_iff.2 ⟨2 * M * C ^ 2, ?_⟩
  filter_upwards [hC] with p hp
  rw [Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ ‖p‖ ^ 4)]
  have h1 : |termT3 K hK k p| ≤ 2 * ‖ur K hK p ^ 2‖ :=
    abs_cosCoeffCLM_le_two_norm (by norm_num) k _
  have h2 : ‖ur K hK p ^ 2‖ ≤ M * ‖ur K hK p‖ ^ 2 := by
    rw [sq, sq]
    simpa [EvenCircleSobolev.mulCLM_apply, mul_assoc] using
      (EvenCircleSobolev.mulCLM (s := 4)).le_opNorm₂ (ur K hK p) (ur K hK p)
  rw [Real.norm_of_nonneg (sq_nonneg _)] at hp
  have hC0 : 0 ≤ C := by
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hC
    let q : ℝ × ℝ × ℝ := (r / 2, 0, 0)
    have hq_norm : ‖q‖ = r / 2 := by
      simp only [q, Prod.norm_def, norm_zero, max_self, Real.norm_eq_abs, abs_div]
      rw [abs_of_pos hr, abs_of_pos (by norm_num : (0 : ℝ) < 2), max_eq_left (by positivity)]
    have hq_mem : q ∈ Metric.ball (0 : ℝ × ℝ × ℝ) r := by
      rw [Metric.mem_ball, dist_zero_right, hq_norm]; linarith
    have hq : ‖ur K hK q‖ ≤ C * ‖‖q‖ ^ 2‖ := hball hq_mem
    rw [Real.norm_of_nonneg (sq_nonneg _), hq_norm] at hq
    exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hq) (sq_pos_of_pos (half_pos hr))
  have h3 : ‖ur K hK p‖ ^ 2 ≤ (C * ‖p‖ ^ 2) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hp 2
  have hM0 : 0 ≤ M := norm_nonneg _
  calc ‖termT3 K hK k p‖ = |termT3 K hK k p| := Real.norm_eq_abs _
    _ ≤ 2 * ‖ur K hK p ^ 2‖ := h1
    _ ≤ 2 * (M * ‖ur K hK p‖ ^ 2) := by gcongr
    _ ≤ 2 * (M * (C * ‖p‖ ^ 2) ^ 2) := by gcongr
    _ = 2 * M * C ^ 2 * ‖p‖ ^ 4 := by ring

/-- Quartic remainder estimate for `termT2` after replacing `ur` by its quadratic part
`ur2Quad`. -/
theorem isBigO_termT2_sub_ur2Quad (K : ℕ) (hK : 2 ≤ K) (k : ℕ) :
    (fun p : ℝ × ℝ × ℝ ↦
      termT2 K hK k p -
        EvenCircleSobolev.cosCoeffCLM 4 k ((2 : ℝ) •
          ((p.1 • EvenCircleSobolev.cosMode 4 1 + p.2.1 • EvenCircleSobolev.cosMode 4 K) *
            ur2Quad K hK p.1 p.2.1))) =O[𝓝 (0 : ℝ × ℝ × ℝ)] (fun p ↦ ‖p‖ ^ 4) := by
  obtain ⟨C, hC⟩ := (isBigO_taylorRemainder2_ur K hK).bound
  let M : ℝ := ‖EvenCircleSobolev.mulCLM (s := 4)‖
  let L : ℝ := ‖EvenCircleSobolev.cosMode 4 1‖ + ‖EvenCircleSobolev.cosMode 4 K‖
  refine Asymptotics.isBigO_iff.2 ⟨4 * M * L * C, ?_⟩
  filter_upwards [hC] with p hp
  rw [Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ ‖p‖ ^ 4)]
  have hsub : termT2 K hK k p -
      EvenCircleSobolev.cosCoeffCLM 4 k ((2 : ℝ) •
        ((p.1 • EvenCircleSobolev.cosMode 4 1 + p.2.1 • EvenCircleSobolev.cosMode 4 K) *
          ur2Quad K hK p.1 p.2.1)) =
      EvenCircleSobolev.cosCoeffCLM 4 k ((2 : ℝ) •
        ((p.1 • EvenCircleSobolev.cosMode 4 1 + p.2.1 • EvenCircleSobolev.cosMode 4 K) *
          ContDiff.taylorRemainder2 (ur K hK) (0, 0, 0) p)) := by
    simp only [termT2, ← map_sub, ← smul_sub, ← mul_sub,
      ur_eq_ur2Quad_add_taylorRemainder2 K hK p, add_sub_cancel_left]
  have h1 : |EvenCircleSobolev.cosCoeffCLM 4 k ((2 : ℝ) •
      ((p.1 • EvenCircleSobolev.cosMode 4 1 + p.2.1 • EvenCircleSobolev.cosMode 4 K) *
        ContDiff.taylorRemainder2 (ur K hK) (0, 0, 0) p))| ≤
      2 * ‖(2 : ℝ) • ((p.1 • EvenCircleSobolev.cosMode 4 1 +
        p.2.1 • EvenCircleSobolev.cosMode 4 K) *
          ContDiff.taylorRemainder2 (ur K hK) (0, 0, 0) p)‖ :=
    abs_cosCoeffCLM_le_two_norm (by norm_num) k _
  have hp1 : |p.1| ≤ ‖p‖ := by
    simpa [Real.norm_eq_abs] using (norm_fst_le p)
  have hp21 : |p.2.1| ≤ ‖p‖ := by
    simpa [Real.norm_eq_abs] using (norm_fst_le p.2).trans (norm_snd_le p)
  have hu0 : ‖p.1 • EvenCircleSobolev.cosMode 4 1 +
      p.2.1 • EvenCircleSobolev.cosMode 4 K‖ ≤ L * ‖p‖ := by
    calc ‖p.1 • EvenCircleSobolev.cosMode 4 1 + p.2.1 • EvenCircleSobolev.cosMode 4 K‖
        ≤ ‖p.1 • EvenCircleSobolev.cosMode 4 1‖ + ‖p.2.1 • EvenCircleSobolev.cosMode 4 K‖ :=
          norm_add_le _ _
      _ = |p.1| * ‖EvenCircleSobolev.cosMode 4 1‖ + |p.2.1| * ‖EvenCircleSobolev.cosMode 4 K‖ := by
          simp [norm_smul, Real.norm_eq_abs]
      _ ≤ ‖p‖ * ‖EvenCircleSobolev.cosMode 4 1‖ + ‖p‖ * ‖EvenCircleSobolev.cosMode 4 K‖ := by
          gcongr
      _ = L * ‖p‖ := by simp only [L]; ring
  have hmul : ‖(p.1 • EvenCircleSobolev.cosMode 4 1 + p.2.1 • EvenCircleSobolev.cosMode 4 K) *
      ContDiff.taylorRemainder2 (ur K hK) (0, 0, 0) p‖ ≤
      M * (L * ‖p‖) * ‖ContDiff.taylorRemainder2 (ur K hK) (0, 0, 0) p‖ := by
    have hm := (EvenCircleSobolev.mulCLM (s := 4)).le_opNorm₂
      (p.1 • EvenCircleSobolev.cosMode 4 1 + p.2.1 • EvenCircleSobolev.cosMode 4 K)
      (ContDiff.taylorRemainder2 (ur K hK) (0, 0, 0) p)
    simp only [EvenCircleSobolev.mulCLM_apply] at hm
    exact hm.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hu0 (norm_nonneg _)) (norm_nonneg _))
  rw [Real.norm_of_nonneg (by positivity)] at hp
  have hM0 : 0 ≤ M := norm_nonneg _
  have hL0 : 0 ≤ L := by positivity
  calc ‖termT2 K hK k p - _‖ = |termT2 K hK k p - _| := Real.norm_eq_abs _
    _ ≤ 2 * ‖(2 : ℝ) • ((p.1 • EvenCircleSobolev.cosMode 4 1 +
          p.2.1 • EvenCircleSobolev.cosMode 4 K) *
          ContDiff.taylorRemainder2 (ur K hK) (0, 0, 0) p)‖ := by rw [hsub]; exact h1
    _ = 4 * ‖(p.1 • EvenCircleSobolev.cosMode 4 1 +
          p.2.1 • EvenCircleSobolev.cosMode 4 K) *
          ContDiff.taylorRemainder2 (ur K hK) (0, 0, 0) p‖ := by
          rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; ring
    _ ≤ 4 * (M * (L * ‖p‖) * ‖ContDiff.taylorRemainder2 (ur K hK) (0, 0, 0) p‖) := by gcongr
    _ ≤ 4 * (M * (L * ‖p‖) * (C * ‖p‖ ^ 3)) := by gcongr
    _ = 4 * M * L * C * ‖p‖ ^ 4 := by ring

/-- If `g : ℝ → F` into a real Banach space is analytic at `0` and `g =O[𝓝 0] (fun a ↦ a ^ k)`,
then all derivatives `iteratedDeriv j g 0` vanish for `j < k`. -/
theorem iteratedDeriv_eq_zero_of_isBigO {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {g : ℝ → F} {k : ℕ} (hg : AnalyticAt ℝ g 0)
    (hO : g =O[𝓝 (0 : ℝ)] (fun a : ℝ ↦ a ^ k)) (j : ℕ) (hjk : j < k) :
    iteratedDeriv j g 0 = 0 := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    let H : ℝ × Unit → F := fun q ↦ g q.1
    have hH : AnalyticAt ℝ H (0, ()) := hg.comp_of_eq analyticAt_fst rfl
    have hvan : ∀ᶠ _ : Unit in 𝓝 (), ∀ i < j, iteratedDeriv i (fun s ↦ H (s, ())) 0 = 0 :=
      Eventually.of_forall fun _ i hij ↦ ih i hij (hij.trans hjk)
    have hev := Bifurcation.eventually_pow_smul_dividedPow hH hvan
    have hcont : ContinuousAt (fun a : ℝ ↦ Bifurcation.dividedPow j H (a, ())) 0 :=
      (Bifurcation.analyticAt_dividedPow hH j).continuousAt.comp_of_eq
        ((continuousAt_id : ContinuousAt id (0 : ℝ)).prodMk
          (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ ()) (0 : ℝ))) rfl
    obtain ⟨C, hCO⟩ := hO.bound
    have hlim : Tendsto (fun a : ℝ ↦ Bifurcation.dividedPow j H (a, ())) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hpow_tend : Tendsto (fun a : ℝ ↦ C * |a| ^ (k - j)) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
        have hk_pos : k - j ≠ 0 := by omega
        have hc : ContinuousAt (fun a : ℝ ↦ C * |a| ^ (k - j)) 0 := by fun_prop
        simpa [hk_pos] using hc.tendsto.mono_left nhdsWithin_le_nhds
      refine squeeze_zero' ?_ ?_ hpow_tend
      · exact Eventually.of_forall fun _ ↦ norm_nonneg _
      · have hev_line : ∀ᶠ a : ℝ in 𝓝 (0 : ℝ), a ^ j • Bifurcation.dividedPow j H (a, ()) = g a :=
          ((continuousAt_id : ContinuousAt id (0 : ℝ)).prodMk
            (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ ()) (0 : ℝ))).tendsto.eventually hev
        have hball : ∀ᶠ a : ℝ in 𝓝 (0 : ℝ), |a| ≤ 1 := by
          filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with a ha
          rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ha
          exact ha.le
        filter_upwards [self_mem_nhdsWithin, hev_line.filter_mono nhdsWithin_le_nhds,
          hCO.filter_mono nhdsWithin_le_nhds, hball.filter_mono nhdsWithin_le_nhds]
          with a ha0 hfac hbd ha1
        rw [Real.norm_eq_abs, abs_pow] at hbd
        have hdiv_eq : Bifurcation.dividedPow j H (a, ()) = (a ^ j)⁻¹ • g a := by
          rw [← hfac, smul_smul, inv_mul_cancel₀ (pow_ne_zero j ha0), one_smul]
        rw [hdiv_eq, norm_smul, norm_inv, Real.norm_eq_abs, abs_pow]
        have hkj : k = (k - j) + j := by omega
        calc (|a| ^ j)⁻¹ * ‖g a‖ ≤ (|a| ^ j)⁻¹ * (C * |a| ^ k) :=
              mul_le_mul_of_nonneg_left hbd (by positivity)
          _ = C * |a| ^ (k - j) := by
              nth_rw 1 [hkj]
              rw [pow_add]
              have ha_pos : |a| ^ j ≠ 0 := pow_ne_zero j (abs_ne_zero.mpr ha0)
              field_simp [ha_pos]
    have heq_lim : Bifurcation.dividedPow j H (0, ()) = 0 :=
      tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds) hlim
    rw [Bifurcation.dividedPow_zero_left] at heq_lim
    have hfac_ne : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
    exact (smul_eq_zero.mp heq_lim).resolve_left (inv_ne_zero hfac_ne)

/-- Analytic division bridge for `Bifurcation.dividedPow`: if `h(a, y) - a ^ m • P(y)` is
`O(a ^ (m + 1))` for `y` near `y₀`, then `dividedPow m h` is analytic at `(0, y₀)`, satisfies
`a ^ m • dividedPow m h (a, y) = h (a, y)` near `(0, y₀)`, evaluates to `P y₀` at `(0, y₀)`,
and has `y`-slice derivative `fderiv ℝ P y₀` at `y₀`. -/
theorem dividedPow_analytic_of_sub_isBigO {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {h : ℝ × E → F} {y₀ : E} {P : E → F} (m : ℕ) (hh : AnalyticAt ℝ h ((0 : ℝ), y₀))
    (hrem : ∀ᶠ y : E in 𝓝 y₀,
      (fun a : ℝ ↦ h (a, y) - a ^ m • P y) =O[𝓝 (0 : ℝ)] (fun a : ℝ ↦ a ^ (m + 1))) :
    AnalyticAt ℝ (Bifurcation.dividedPow m h) ((0 : ℝ), y₀) ∧
      (∀ᶠ p : ℝ × E in 𝓝 ((0 : ℝ), y₀), p.1 ^ m • Bifurcation.dividedPow m h p = h p) ∧
      Bifurcation.dividedPow m h ((0 : ℝ), y₀) = P y₀ ∧
      fderiv ℝ (fun y : E ↦ Bifurcation.dividedPow m h ((0 : ℝ), y)) y₀ = fderiv ℝ P y₀ := by
  have hhy : ∀ᶠ y : E in 𝓝 y₀, AnalyticAt ℝ (fun a : ℝ ↦ h (a, y)) 0 := by
    have hcont : ContinuousAt (fun y : E ↦ ((0 : ℝ), y)) y₀ :=
      continuousAt_const.prodMk continuousAt_id
    filter_upwards [hcont.tendsto.eventually ((isOpen_analyticAt ℝ h).mem_nhds hh)] with y hy
    exact hy.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
  have hev_eq : ∀ᶠ y : E in 𝓝 y₀,
      (∀ j < m, iteratedDeriv j (fun s : ℝ ↦ h (s, y)) 0 = 0) ∧
        (m.factorial : ℝ)⁻¹ • iteratedDeriv m (fun s : ℝ ↦ h (s, y)) 0 = P y := by
    filter_upwards [hhy, hrem] with y hy hO
    have hg : AnalyticAt ℝ (fun a : ℝ ↦ h (a, y) - a ^ m • P y) 0 :=
      hy.sub ((analyticAt_id.pow m).smul analyticAt_const)
    have hvan : ∀ j < m + 1, iteratedDeriv j (fun a : ℝ ↦ h (a, y) - a ^ m • P y) 0 = 0 :=
      fun j hj ↦ iteratedDeriv_eq_zero_of_isBigO hg hO j hj
    have hpow_cd (k : ℕ) : ContDiffAt ℝ k (fun a : ℝ ↦ a ^ m • P y) 0 :=
      ((contDiffAt_id.pow m).smul contDiffAt_const)
    have hdiff_id (j : ℕ) :
        iteratedDeriv j (fun a : ℝ ↦ h (a, y) - a ^ m • P y) 0 =
          iteratedDeriv j (fun a : ℝ ↦ h (a, y)) 0 -
            iteratedDeriv j (fun a : ℝ ↦ a ^ m • P y) 0 :=
      iteratedDeriv_sub (hy.contDiffAt.of_le le_top) (hpow_cd j)
    have hpow_val (j : ℕ) :
        iteratedDeriv j (fun a : ℝ ↦ a ^ m • P y) 0 =
          (if j = m then (m.factorial : ℝ) else 0) • P y := by
      have hsmul : (fun a : ℝ ↦ a ^ m • P y) = fun a ↦ (a ^ m) • P y := rfl
      rw [hsmul, iteratedDeriv_smul_const (contDiffAt_id.pow m) (P y), iteratedDeriv_fun_pow_zero]
      split_ifs <;> simp
    refine ⟨fun j hj ↦ ?_, ?_⟩
    · have h0 := hvan j (hj.trans (Nat.lt_succ_self m))
      rw [hdiff_id j, hpow_val j, ite_eq_right_iff.mpr (fun h ↦ absurd h hj.ne),
        zero_smul, sub_zero] at h0
      exact h0
    · have hm0 := hvan m (Nat.lt_succ_self m)
      rw [hdiff_id m, hpow_val m] at hm0
      simp only [↓reduceIte, sub_eq_zero] at hm0
      rw [hm0, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr m.factorial_ne_zero), one_smul]
  have hvan : ∀ᶠ y : E in 𝓝 y₀, ∀ j < m, iteratedDeriv j (fun s : ℝ ↦ h (s, y)) 0 = 0 :=
    hev_eq.mono fun _ hy ↦ hy.1
  have hval_ev : (fun y : E ↦ Bifurcation.dividedPow m h ((0 : ℝ), y)) =ᶠ[𝓝 y₀] P :=
    hev_eq.mono fun y hy ↦ by
      dsimp only
      rw [Bifurcation.dividedPow_zero_left, hy.2]
  exact ⟨Bifurcation.analyticAt_dividedPow hh m,
    Bifurcation.eventually_pow_smul_dividedPow hh hvan,
    hval_ev.eq_of_nhds,
    hval_ev.fderiv_eq⟩

/-- Invertibility of a `2 × 2` linear operator on `ℝ × ℝ` from nonzero determinant. -/
theorem isInvertible_prodCLM_of_det_ne_zero {L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)}
    {a₁₁ a₁₂ a₂₁ a₂₂ : ℝ}
    (hL : ∀ x : ℝ × ℝ, L x = (a₁₁ * x.1 + a₁₂ * x.2, a₂₁ * x.1 + a₂₂ * x.2))
    (hdet : a₁₁ * a₂₂ - a₁₂ * a₂₁ ≠ 0) : L.IsInvertible := by
  let det := a₁₁ * a₂₂ - a₁₂ * a₂₁
  have hdet' : det ≠ 0 := hdet
  let invL : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    { toFun := fun y ↦ ((a₂₂ * y.1 - a₁₂ * y.2) / det, (-a₂₁ * y.1 + a₁₁ * y.2) / det)
      map_add' := fun y₁ y₂ ↦ by ext <;> simp <;> ring
      map_smul' := fun r y ↦ by ext <;> simp <;> ring
      cont := by fun_prop }
  refine ⟨ContinuousLinearEquiv.equivOfInverse L invL (fun x ↦ ?_) (fun y ↦ ?_), rfl⟩
  · ext <;> simp only [invL, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, hL x] <;>
      field_simp [hdet'] <;> dsimp only [det] <;> ring
  · ext <;> simp only [invL, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, hL] <;>
      field_simp [hdet'] <;> dsimp only [det] <;> ring

end BifurcationReduction

/-! ### 3. Shared Analytic Rescaling, Big-O Composition, and Implicit Branch Helpers -/

section SharedBifurcationHelpers

/-- Composition of an `O(‖p‖^4)` map on `ℝ × ℝ × ℝ` with the weighted rescaling
`a ↦ (a, c₁ * a * y.1, c₂ * a ^ d * y.2)` (`1 ≤ d`) yields an `O(a^4)` map at `0`. -/
theorem isBigO_comp_rescale_norm4 {f : ℝ × ℝ × ℝ → ℝ × ℝ} {c₁ c₂ : ℝ} {d : ℕ}
    (hd : 1 ≤ d) (hf : f =O[𝓝 (0 : ℝ × ℝ × ℝ)] (fun p ↦ ‖p‖ ^ 4)) (y : ℝ × ℝ) :
    (fun a : ℝ ↦ f (a, c₁ * a * y.1, c₂ * a ^ d * y.2)) =O[𝓝 (0 : ℝ)] (fun a ↦ a ^ 4) := by
  let g : ℝ → ℝ × ℝ × ℝ := fun a ↦ (a, c₁ * a * y.1, c₂ * a ^ d * y.2)
  have hg_cont : ContinuousAt g 0 := by
    have hc : Continuous g := by fun_prop
    exact hc.continuousAt
  have hg0 : g 0 = (0 : ℝ × ℝ × ℝ) := by
    simp [g, zero_pow (by omega : d ≠ 0)]
  have hf_comp : (fun a ↦ f (g a)) =O[𝓝 (0 : ℝ)] (fun a ↦ ‖g a‖ ^ 4) :=
    hf.comp_tendsto (hg0 ▸ hg_cont.tendsto)
  let M : ℝ := 1 + |c₁ * y.1| + |c₂ * y.2|
  have hg_lin : (fun a ↦ ‖g a‖ ^ 4) =O[𝓝 (0 : ℝ)] (fun a : ℝ ↦ a ^ 4) := by
    refine Asymptotics.isBigO_iff.2 ⟨M ^ 4, ?_⟩
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with a ha
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ha
    have ha_pow : |a| ^ d ≤ |a| := by
      have : |a| ^ d ≤ |a| ^ 1 := pow_le_pow_of_le_one (abs_nonneg a) ha.le hd
      simpa using this
    have hnorm : ‖g a‖ ≤ M * |a| := by
      have h1 : |c₁ * a * y.1| ≤ M * |a| := by
        rw [mul_right_comm, abs_mul]
        nlinarith [abs_nonneg a, abs_nonneg (c₂ * y.2)]
      have h2 : |c₂ * a ^ d * y.2| ≤ M * |a| := by
        rw [mul_right_comm, abs_mul, abs_pow]
        have h2a : |c₂ * y.2| * |a| ^ d ≤ |c₂ * y.2| * |a| :=
          mul_le_mul_of_nonneg_left ha_pow (abs_nonneg _)
        nlinarith [abs_nonneg a, abs_nonneg (c₁ * y.1)]
      have h0 : |a| ≤ M * |a| := by
        nlinarith [abs_nonneg (c₁ * y.1), abs_nonneg (c₂ * y.2), abs_nonneg a]
      simp only [g, Prod.norm_def, Real.norm_eq_abs]
      exact max_le h0 (max_le h1 h2)
    have ha4_nonneg : 0 ≤ a ^ 4 := by
      have h4 : a ^ 4 = (a ^ 2) ^ 2 := by ring
      rw [h4]; exact sq_nonneg _
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 4), Real.norm_of_nonneg ha4_nonneg]
    calc ‖g a‖ ^ 4 ≤ (M * |a|) ^ 4 := pow_le_pow_left₀ (norm_nonneg _) hnorm 4
      _ = M ^ 4 * a ^ 4 := by
          rw [mul_pow, show |a| ^ 4 = a ^ 4 by
            rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]]
  exact hf_comp.trans hg_lin

/-- Asymptotic domination `(fun a : ℝ ↦ a ^ 4) =O[𝓝 0] (fun a ↦ a ^ 3)`. -/
theorem isBigO_pow_four_pow_three :
    (fun a : ℝ ↦ a ^ 4) =O[𝓝 (0 : ℝ)] (fun a : ℝ ↦ a ^ 3) := by
  refine Asymptotics.isBigO_iff.2 ⟨1, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with a ha
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ha
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_pow, one_mul,
    show (4 : ℕ) = 3 + 1 by rfl, pow_succ]
  exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg a) 3) ha.le

/-- Partial-Jacobian invertibility of `fderiv ℝ h (0, y₀) ∘L inr` from an explicit `2 × 2`
matrix representation of the slice derivative `fderiv ℝ P y₀` with nonzero determinant. -/
theorem isInvertible_inr_comp_fderiv {h : ℝ × (ℝ × ℝ) → ℝ × ℝ} {y₀ : ℝ × ℝ}
    (hh : AnalyticAt ℝ h ((0 : ℝ), y₀)) {P : ℝ × ℝ → ℝ × ℝ}
    (hslice : fderiv ℝ (fun y : ℝ × ℝ ↦ h ((0 : ℝ), y)) y₀ = fderiv ℝ P y₀)
    {a₁₁ a₁₂ a₂₁ a₂₂ : ℝ}
    (hP : ∀ x : ℝ × ℝ, fderiv ℝ P y₀ x = (a₁₁ * x.1 + a₁₂ * x.2, a₂₁ * x.1 + a₂₂ * x.2))
    (hdet : a₁₁ * a₂₂ - a₁₂ * a₂₁ ≠ 0) :
    (fderiv ℝ h ((0 : ℝ), y₀) ∘L ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)).IsInvertible := by
  have hinr : HasFDerivAt (fun y : ℝ × ℝ ↦ ((0 : ℝ), y))
      (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)) y₀ := by
    have h0 : HasFDerivAt (fun y : ℝ × ℝ ↦ ((0 : ℝ), y))
        ((0 : (ℝ × ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ (ℝ × ℝ))) y₀ :=
      (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) y₀).prodMk (hasFDerivAt_id (𝕜 := ℝ) y₀)
    exact h0.congr_fderiv (ContinuousLinearMap.ext fun x ↦ by simp)
  have hdiff : DifferentiableAt ℝ h ((0 : ℝ), y₀) := hh.differentiableAt
  have hcomp := (hdiff.hasFDerivAt.comp y₀ hinr).fderiv
  have heq : fderiv ℝ h ((0 : ℝ), y₀) ∘L ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ) = fderiv ℝ P y₀ := by
    rw [← hcomp, ← hslice]; rfl
  rw [heq]
  exact isInvertible_prodCLM_of_det_ne_zero hP hdet

/-- Real-analytic implicit function theorem for a pair of scalar branches `(b_t, c_t)` solving
`h (a, (b_t a, c_t a)) = 0` near `(0, y₀)` with local uniqueness. -/
theorem analytic_implicit_pair_exists {h : ℝ × (ℝ × ℝ) → ℝ × ℝ} {y₀ : ℝ × ℝ}
    (hh : AnalyticAt ℝ h ((0 : ℝ), y₀)) (hh0 : h ((0 : ℝ), y₀) = 0)
    (hinv : (fderiv ℝ h ((0 : ℝ), y₀) ∘L ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)).IsInvertible) :
    ∃ (b_t c_t : ℝ → ℝ),
      AnalyticAt ℝ b_t 0 ∧ AnalyticAt ℝ c_t 0 ∧ b_t 0 = y₀.1 ∧ c_t 0 = y₀.2 ∧
      (∀ᶠ a : ℝ in 𝓝 0, h (a, (b_t a, c_t a)) = 0) ∧
      (∀ᶠ q : ℝ × ℝ × ℝ in 𝓝 (0, y₀.1, y₀.2),
        h (q.1, (q.2.1, q.2.2)) = 0 ↔ b_t q.1 = q.2.1 ∧ c_t q.1 = q.2.2) := by
  have hcd : ContDiffAt ℝ ω h ((0 : ℝ), y₀) := hh.contDiffAt
  let ψ : ℝ → ℝ × ℝ := hcd.implicitFunction WithTop.top_ne_zero hinv
  have hψ_an : AnalyticAt ℝ ψ 0 :=
    (hcd.contDiffAt_implicitFunction WithTop.top_ne_zero hinv).analyticAt
  have hψ0 : ψ 0 = y₀ := hcd.implicitFunction_apply_self WithTop.top_ne_zero hinv
  have hψ_eq : ∀ᶠ a : ℝ in 𝓝 0, h (a, ψ a) = 0 := by
    filter_upwards [hcd.eventually_apply_implicitFunction WithTop.top_ne_zero hinv] with a ha
    exact ha.trans hh0
  have hψ_uniq : ∀ᶠ v : ℝ × (ℝ × ℝ) in 𝓝 ((0 : ℝ), y₀),
      h v = 0 ↔ ψ v.1 = v.2 := by
    filter_upwards [hcd.eventually_apply_eq_iff_implicitFunction WithTop.top_ne_zero hinv] with v hv
    simpa only [hh0] using hv
  let e : (ℝ × ℝ × ℝ) ≃ₜ (ℝ × (ℝ × ℝ)) :=
    { toFun := fun q ↦ (q.1, (q.2.1, q.2.2))
      invFun := fun v ↦ (v.1, v.2.1, v.2.2)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hψ_uniq' : ∀ᶠ q : ℝ × ℝ × ℝ in 𝓝 (0, y₀.1, y₀.2),
      h (q.1, (q.2.1, q.2.2)) = 0 ↔ (ψ q.1).1 = q.2.1 ∧ (ψ q.1).2 = q.2.2 := by
    have hev : ∀ᶠ q : ℝ × ℝ × ℝ in 𝓝 (0, y₀.1, y₀.2), h (e q) = 0 ↔ ψ (e q).1 = (e q).2 :=
      (e.continuous.tendsto ((0 : ℝ), y₀.1, y₀.2)).eventually hψ_uniq
    filter_upwards [hev] with q hq
    simpa [e, Prod.ext_iff] using hq
  refine ⟨fun a ↦ (ψ a).1, fun a ↦ (ψ a).2, analyticAt_fst.comp hψ_an,
    analyticAt_snd.comp hψ_an, congrArg Prod.fst hψ0, congrArg Prod.snd hψ0, hψ_eq, hψ_uniq'⟩

end SharedBifurcationHelpers

end Papers.arxiv_2411_13508

end
