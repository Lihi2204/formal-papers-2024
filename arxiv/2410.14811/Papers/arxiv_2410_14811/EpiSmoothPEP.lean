module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Luner, Benjamin Grimmer, "Performance
   Estimation for Smooth and Strongly Convex Sets", arXiv:2410.14811,
   https://arxiv.org/abs/2410.14811, DOI: https://doi.org/10.1007/s10107-026-02373-x. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_14811.EpiSmooth

import Mathlib.Analysis.Convex.Hull
import Papers.arxiv_2410_14811.FrankWolfe
import Papers.arxiv_2410_14811.FunctionInterp

/-!
# Smooth and Epismooth Performance Estimation and Rescaling

Formalization of the smooth and epismooth performance estimation problems (PEPs), the epigraph
calculus/interpolation bridge, and the rescaling identities from Sections 2.1 and 6.1 and Appendix
E.1 of `arXiv:2410.14811`:

1. **Smooth gradient-method PEP (`Eqn:GM`, `Eqn:basicGD-example1`, `Eqn:basicGD-example2`)**:
   `gmNext`, `IsGMTrajectory`, `IsSmoothPEPInstance`, `pSmoothPEP`, `IsSmoothPEPFiniteFeasible`,
   and the exact finite equivalence `pSmoothPEP_eq_finite`.
2. **Epismooth calculus bridge & PEP (`Eqn:OptEpiGDInfinite`, `Appendix.tex:203-210`)**:
   `isEpiSmooth_iff_inSetClass_epiSet`, interior differentiability from a subgradient on an
   `L`-epismooth potential (`hasFDerivAt_toReal_of_isEpiSmooth_of_mem_erealSubdifferential`),
   `IsEpiSmoothPEPInstance`, `pEpiSmoothPEP`, `IsEpiSmoothFiniteFeasible`,
   `IsEpiSmoothUnitFeasible`, and exact finite equivalences `pEpiSmoothPEP_eq_finite` and
   `pEpiSmoothPEP_eq_finite_unit` in any real inner product space `E`.
3. **PEP rescaling (`Lem:PEP-rescaling`, `EpiSmooth.tex:65-75`)**:
   `pSmoothPEP_rescale_R`, `pSmoothPEP_rescale_L`, `pEpiSmoothPEP_rescale`, and the zero-radius
   vanishing `pEpiSmoothPEP_zero`.

## Source correspondence

- `Preliminaries.tex`:
  `\label{Eqn:GM}`, `\label{Eqn:basicGD-example2}`.
- `EpiSmooth.tex`:
  `\label{Eqn:OptEpiGDInfinite}`, `\label{Lem:PEP-rescaling}`.
- `Appendix.tex`:
  `\label{App:ES-PEP-rescale-proof}`.

## Formalization Notes

None in this module (see `Papers/arxiv_2410_14811/EpiSmoothSDP.lean` and
`README.md#formalization-notes` for the `Eqn:SDP_EpiSmooth_FullVersion` sign-constraint
erratum).
-/

public section

open Filter Metric Set
open scoped ENNReal NNReal InnerProductSpace Matrix BigOperators Pointwise Topology

namespace Papers.arxiv_2410_14811

section SmoothPEP

/-- One step of the classic gradient method `Eqn:GM` (`Preliminaries.tex:21`):
`x_{i+1} = x_i - L⁻¹ • ∑ j ≤ i, H i j • g j`. -/
noncomputable def gmNext {E : Type*} [AddCommGroup E] [Module ℝ E] {N : ℕ} (x g : Fin (N + 1) → E)
    (H : Matrix (Fin N) (Fin N) ℝ) (L : ℝ) (i : Fin N) : E :=
  x i.castSucc - L⁻¹ • ∑ j ∈ Finset.Iic i, H i j • g j.castSucc

/-- Definitional unfolding of `gmNext`. -/
theorem gmNext_def {E : Type*} [AddCommGroup E] [Module ℝ E] {N : ℕ} (x g : Fin (N + 1) → E)
    (H : Matrix (Fin N) (Fin N) ℝ) (L : ℝ) (i : Fin N) :
    gmNext x g H L i =
      x i.castSucc - L⁻¹ • ∑ j ∈ Finset.Iic i, H i j • g j.castSucc := by rfl

/-- Trajectory predicate for the classic gradient method `Eqn:GM`. -/
def IsGMTrajectory {E : Type*} [AddCommGroup E] [Module ℝ E] {N : ℕ} (x g : Fin (N + 1) → E)
    (H : Matrix (Fin N) (Fin N) ℝ) (L : ℝ) : Prop :=
  ∀ i : Fin N, x i.succ = gmNext x g H L i

/-- Definitional unfolding of `IsGMTrajectory`. -/
theorem isGMTrajectory_def {E : Type*} [AddCommGroup E] [Module ℝ E] {N : ℕ} (x g : Fin (N + 1) → E)
    (H : Matrix (Fin N) (Fin N) ℝ) (L : ℝ) :
    IsGMTrajectory x g H L = ∀ i : Fin N, x i.succ = gmNext x g H L i := by rfl

section SmoothPEPNormed

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Infinite-dimensional feasible instance of `Eqn:basicGD-example1` (`p_S(L, R)`):
`φ ∈ F_{0, L}`, `∇φ(x_★) = 0`, `‖x_0 - x_★‖ ≤ R`, and `(x_i)` follows `Eqn:GM`. -/
def IsSmoothPEPInstance {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (L R : ℝ)
    (φ : E → EReal) (x : Fin (N + 1) → E) (xStar : E) : Prop :=
  InFuncClass 0 (ENNReal.ofReal L) φ ∧
    ‖x 0 - xStar‖ ≤ R ∧
    (0 : E) ∈ Optimization.erealSubdifferential φ xStar ∧
    ∃ g : Fin (N + 1) → E,
      (∀ k : Fin (N + 1), g k ∈ Optimization.erealSubdifferential φ (x k)) ∧
      IsGMTrajectory x g H L

/-- Definitional unfolding of `IsSmoothPEPInstance`. -/
theorem isSmoothPEPInstance_def {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (L R : ℝ)
    (φ : E → EReal) (x : Fin (N + 1) → E) (xStar : E) :
    IsSmoothPEPInstance H L R φ x xStar =
      (InFuncClass 0 (ENNReal.ofReal L) φ ∧
        ‖x 0 - xStar‖ ≤ R ∧
        (0 : E) ∈ Optimization.erealSubdifferential φ xStar ∧
        ∃ g : Fin (N + 1) → E,
          (∀ k : Fin (N + 1), g k ∈ Optimization.erealSubdifferential φ (x k)) ∧
          IsGMTrajectory x g H L) := by rfl

end SmoothPEPNormed

/-- Infinite-dimensional worst-case performance `p_S(L, R) ∈ EReal` (`Eqn:basicGD-example1`). -/
noncomputable def pSmoothPEP (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (N : ℕ) (H : Matrix (Fin N) (Fin N) ℝ) (L R : ℝ) : EReal :=
  sSup {v : EReal | ∃ (φ : E → EReal) (x : Fin (N + 1) → E) (xStar : E),
    IsSmoothPEPInstance H L R φ x xStar ∧
    v = (((φ (x (Fin.last N))).toReal - (φ xStar).toReal : ℝ) : EReal)}

section SmoothPEPDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Finite observation-level feasibility for `Eqn:basicGD-example2`. -/
def IsSmoothPEPFiniteFeasible {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (L R : ℝ)
    (x g : Option (Fin (N + 1)) → E) (f : Option (Fin (N + 1)) → ℝ) : Prop :=
  ‖x (some 0) - x none‖ ≤ R ∧
  g none = 0 ∧
  IsGMTrajectory (fun k ↦ x (some k)) (fun k ↦ g (some k)) H L ∧
  ∀ k l : Option (Fin (N + 1)), 0 ≤ qHatFunc 0 L (x k) (g k) (f k) (x l) (g l) (f l)

/-- Definitional unfolding of `IsSmoothPEPFiniteFeasible`. -/
theorem isSmoothPEPFiniteFeasible_def {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (L R : ℝ)
    (x g : Option (Fin (N + 1)) → E) (f : Option (Fin (N + 1)) → ℝ) :
    IsSmoothPEPFiniteFeasible H L R x g f =
      (‖x (some 0) - x none‖ ≤ R ∧
        g none = 0 ∧
        IsGMTrajectory (fun k ↦ x (some k)) (fun k ↦ g (some k)) H L ∧
        ∀ k l : Option (Fin (N + 1)),
          0 ≤ qHatFunc 0 L (x k) (g k) (f k) (x l) (g l) (f l)) := by rfl

/-- **Finite-dimensional PEP equivalence (`Eqn:basicGD-example1` = `Eqn:basicGD-example2`)**:
for `0 < L` on a Hilbert space `E`, `pSmoothPEP E N H L R` equals the supremum of `f_N - f_★`
over all `F_{0, L}`-interpolable gradient-method trajectories. -/
theorem pSmoothPEP_eq_finite [CompleteSpace E] {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    {L : ℝ} (hL : 0 < L) (R : ℝ) :
    pSmoothPEP E N H L R =
      sSup {v : EReal | ∃ (x g : Option (Fin (N + 1)) → E) (f : Option (Fin (N + 1)) → ℝ),
        IsSmoothPEPFiniteFeasible H L R x g f ∧
        v = ((f (some (Fin.last N)) - f none : ℝ) : EReal)} := by
  refine le_antisymm (sSup_le ?_) (sSup_le ?_)
  · rintro _ ⟨φ, x, xStar, ⟨hφ, hx0, hgStar, g, hg, htraj⟩, rfl⟩
    obtain ⟨hcoe, _, _, _, hsub⟩ := inFuncClass_real_regularity ENNReal.ofReal_ne_top hφ
    let x' : Option (Fin (N + 1)) → E
      | none => xStar
      | some k => x k
    let g' : Option (Fin (N + 1)) → E
      | none => 0
      | some k => g k
    let f' : Option (Fin (N + 1)) → ℝ
      | none => (φ xStar).toReal
      | some k => (φ (x k)).toReal
    have hFunc : IsFuncInterpolable 0 (ENNReal.ofReal L) x' g' f' := by
      rw [isFuncInterpolable_iff]
      refine ⟨φ, hφ, fun k ↦ ?_⟩
      cases k with
      | none => exact ⟨hcoe xStar, hgStar⟩
      | some i => exact ⟨hcoe (x i), hg i⟩
    have hq := (funcInterp_zero_lt_iff hL).1 hFunc
    have hFeas : IsSmoothPEPFiniteFeasible H L R x' g' f' := by
      refine ⟨hx0, rfl, htraj, fun k l ↦ ?_⟩
      rw [qHatFunc_zero]
      linarith [hq k l]
    exact le_sSup ⟨x', g', f', hFeas, rfl⟩
  · rintro _ ⟨x, g, f, ⟨hx0, hgStar, htraj, hq⟩, rfl⟩
    have hFunc : IsFuncInterpolable 0 (ENNReal.ofReal L) x g f := by
      rw [funcInterp_zero_lt_iff hL]
      intro k l
      have hkl := hq k l
      rw [qHatFunc_zero] at hkl
      linarith
    rw [isFuncInterpolable_iff] at hFunc
    obtain ⟨φ, hφ, hmatch⟩ := hFunc
    have hxStar : (0 : E) ∈ Optimization.erealSubdifferential φ (x none) := by
      simpa [hgStar] using (hmatch none).2
    have hInst : IsSmoothPEPInstance H L R φ (fun k ↦ x (some k)) (x none) :=
      ⟨hφ, hx0, hxStar, fun k ↦ g (some k), fun k ↦ (hmatch (some k)).2, htraj⟩
    have hval : ((f (some (Fin.last N)) - f none : ℝ) : EReal) =
        (((φ (x (some (Fin.last N)))).toReal - (φ (x none)).toReal : ℝ) : EReal) := by
      rw [(hmatch (some (Fin.last N))).1, (hmatch none).1, EReal.toReal_coe, EReal.toReal_coe]
    exact hval ▸ le_sSup ⟨φ, fun k ↦ x (some k), x none, hInst, rfl⟩

end SmoothPEPDefs

end SmoothPEP

section EpismoothBridgeAndPEP

section EpismoothBridgeNormed

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Equivalence between `IsEpiSmooth (ENNReal.ofReal L) φ` and `InSetClass 0 (ENNReal.ofReal L) ⊤
(epiSet φ)`. -/
theorem isEpiSmooth_iff_inSetClass_epiSet (L : ℝ≥0∞) (φ : E → EReal) :
    IsEpiSmooth L φ ↔ InSetClass 0 L ⊤ (epiSet φ) := by
  rw [isEpiSmooth_iff, inSetClass_iff]
  constructor
  · intro hsm
    have hsm' := hsm
    rw [isSmoothSet_def] at hsm'
    exact ⟨isStronglyConvexSet_zero_iff.2 ⟨hsm'.1, hsm'.2.1, hsm'.2.2.1⟩, hsm, Or.inl rfl⟩
  · intro hcls
    exact hcls.2.1

/-- **Interior differentiability of `L`-epismooth functions (`0 < L`)**:
if `φ : E → EReal` is `L`-epismooth (`IsEpiSmooth (ENNReal.ofReal L) φ`), finite at `x` with
`φ x = fx`, and `g ∈ ∂φ x`, then `φ` is finite on an open neighborhood of `x` and its real part
`y ↦ (φ y).toReal` has Fréchet derivative `innerSL ℝ g` at `x`. -/
theorem hasFDerivAt_toReal_of_isEpiSmooth_of_mem_erealSubdifferential
    {L : ℝ} (hL : 0 < L) {φ : E → EReal} (hφ : IsEpiSmooth (ENNReal.ofReal L) φ)
    {x g : E} {fx : ℝ} (hfx : φ x = (fx : EReal))
    (hg : g ∈ Optimization.erealSubdifferential φ x) :
    (∀ᶠ y in 𝓝 x, φ y ≠ ⊥ ∧ φ y ≠ ⊤) ∧
      HasFDerivAt (fun y : E ↦ (φ y).toReal) (innerSL ℝ g) x := by
  have hg_sub := hg
  rw [Optimization.erealSubdifferential_def, TauCeti.mem_subdifferential_iff] at hg_sub
  have hbot_all : ∀ y : E, φ y ≠ ⊥ := fun y hy ↦ by
    have h := hg_sub.2.2 y
    rw [hfx, hy] at h
    exact EReal.coe_ne_bot _ (le_bot_iff.1 h)
  have hsm := (isSmoothSet_iff_of_ne_zero (ENNReal.ofReal_pos.2 hL).ne').1 (isEpiSmooth_iff.1 hφ)
  rw [ENNReal.toReal_ofReal hL.le] at hsm
  rcases hsm with ⟨-, hcl, -, hball⟩
  set z : WithLp 2 (E × ℝ) := WithLp.toLp 2 (x, fx)
  set s : ℝ := Real.sqrt (‖g‖ ^ 2 + 1)
  have hs_pos : 0 < s := Real.sqrt_pos.2 (by positivity)
  set n : WithLp 2 (E × ℝ) := WithLp.toLp 2 ((1 / s) • g, -1 / s)
  have hn1 : ‖n‖ = 1 := by
    have hsq : ‖n‖ ^ 2 = 1 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      have hn_fst : n.fst = (1 / s) • g := rfl
      have hn_snd : n.snd = -1 / s := rfl
      rw [hn_fst, hn_snd, norm_smul, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs,
        sq_abs, mul_pow]
      have hs_sq : s ^ 2 = ‖g‖ ^ 2 + 1 := Real.sq_sqrt (by positivity)
      field_simp [hs_pos.ne']
      linarith [hs_sq]
    nlinarith [norm_nonneg n]
  have hn_cone : n ∈ Optimization.normalCone (epiSet φ) z := by
    have hraw := epigraphNormal_mem_normalCone_epiSet hfx hg
    have hnsm : n = s⁻¹ • WithLp.toLp 2 (g, (-1 : ℝ)) := by
      apply WithLp.ofLp_injective 2
      ext <;> simp [n, one_div, neg_div]
    rw [hnsm]
    exact ⟨hraw.1, fun p hp ↦ by
      rw [real_inner_smul_left]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hs_pos.le) (hraw.2 p hp)⟩
  have hz_front : z ∈ frontier (epiSet φ) := by
    refine ⟨hcl.closure_eq.symm ▸ hn_cone.1, fun hint ↦ ?_⟩
    obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hint)
    have hp : z + (ε / 2) • n ∈ epiSet φ := hb <| by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (half_pos hε).le, hn1, mul_one]
      exact half_lt_self hε
    have hineq := hn_cone.2 _ hp
    rw [add_sub_cancel_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hn1] at hineq
    linarith
  have hsub := hball z hz_front n hn_cone hn1
  have hle_ball : ∀ y : E, φ y ≤ epiBallUB (fun _ ↦ fx) (fun _ ↦ g) x L y :=
    (closedBall_subset_epiSet_iff_le_epiBallUB hL φ (fun _ ↦ fx) (fun _ ↦ g) x).1 hsub
  obtain ⟨r, C, hr_pos, hC_nn, hb_approx⟩ :=
    epiBallUB_second_order_approx hL (fun _ ↦ fx) (fun _ ↦ g) x
  have hfin : ∀ᶠ y in 𝓝 x, φ y ≠ ⊥ ∧ φ y ≠ ⊤ := by
    refine Metric.eventually_nhds_iff.2 ⟨r, hr_pos, fun y hy ↦ ⟨hbot_all y, ?_⟩⟩
    rw [dist_eq_norm] at hy
    obtain ⟨b, hb_eq, _⟩ := hb_approx (y - x) hy
    rw [add_sub_cancel] at hb_eq
    have hle := hle_ball y
    rw [hb_eq] at hle
    intro htop
    rw [htop] at hle
    exact (EReal.coe_lt_top b).not_ge hle
  refine ⟨hfin, ?_⟩
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.IsLittleO.of_bound fun ε hε ↦ ?_
  set A : ℝ := L * s / 2 * (1 + ‖g‖ ^ 2)
  have hA_nn : 0 ≤ A := by positivity
  set δ : ℝ := min r (ε / (A + C + 1))
  have hδ_pos : 0 < δ := lt_min hr_pos (by positivity)
  filter_upwards [Metric.ball_mem_nhds (0 : E) (lt_min one_pos hδ_pos)] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  have hh_lt1 : ‖h‖ < 1 := hh.trans_le (min_le_left _ _)
  have hh_lt_r : ‖h‖ < r := hh.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hh_lt_eps : ‖h‖ < ε / (A + C + 1) :=
    hh.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨b, hb_eq, hb_err⟩ := hb_approx h hh_lt_r
  have hle_b : φ (x + h) ≤ (b : EReal) := hb_eq ▸ hle_ball (x + h)
  have hge_aff : ((fx + ⟪g, h⟫_ℝ : ℝ) : EReal) ≤ φ (x + h) := by
    have hsub' := hg_sub.2.2 (x + h)
    rw [hfx, innerₗ_apply_apply, real_inner_comm, add_sub_cancel_left] at hsub'
    simpa only [EReal.coe_add] using hsub'
  have hreal_lo : fx + ⟪g, h⟫_ℝ ≤ (φ (x + h)).toReal := by
    have hne_top : φ (x + h) ≠ ⊤ := fun htop ↦ by
      rw [htop] at hle_b; exact (EReal.coe_lt_top b).not_ge hle_b
    have hcoe_eq : (((φ (x + h)).toReal : ℝ) : EReal) = φ (x + h) :=
      EReal.coe_toReal hne_top (hbot_all (x + h))
    rw [← hcoe_eq] at hge_aff
    exact EReal.coe_le_coe_iff.1 hge_aff
  have hreal_hi : (φ (x + h)).toReal ≤ b := by
    have hne_top : φ (x + h) ≠ ⊤ := fun htop ↦ by
      rw [htop] at hle_b; exact (EReal.coe_lt_top b).not_ge hle_b
    have hcoe_eq : (((φ (x + h)).toReal : ℝ) : EReal) = φ (x + h) :=
      EReal.coe_toReal hne_top (hbot_all (x + h))
    rw [← hcoe_eq] at hle_b
    exact EReal.coe_le_coe_iff.1 hle_b
  have hfx_eq : (φ x).toReal = fx := by rw [hfx, EReal.toReal_coe]
  have hb_hi : b ≤ fx + ⟪g, h⟫_ℝ +
      (L * s / 2) * (‖h‖ ^ 2 + ⟪g, h⟫_ℝ ^ 2) + C * ‖h‖ ^ 3 := by
    have := (abs_le.1 hb_err).2
    dsimp only [s] at this ⊢
    linarith
  have hquad_le : ‖h‖ ^ 2 + ⟪g, h⟫_ℝ ^ 2 ≤ (1 + ‖g‖ ^ 2) * ‖h‖ ^ 2 := by
    have hcs : ⟪g, h⟫_ℝ ^ 2 ≤ (‖g‖ * ‖h‖) ^ 2 := by
      rw [← sq_abs ⟪g, h⟫_ℝ]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm g h) 2
    nlinarith
  have hA_le : (L * s / 2) * (‖h‖ ^ 2 + ⟪g, h⟫_ℝ ^ 2) ≤ A * ‖h‖ ^ 2 := by
    calc (L * s / 2) * (‖h‖ ^ 2 + ⟪g, h⟫_ℝ ^ 2)
        ≤ (L * s / 2) * ((1 + ‖g‖ ^ 2) * ‖h‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hquad_le (by positivity)
      _ = A * ‖h‖ ^ 2 := by dsimp only [A]; ring
  have hC_le : C * ‖h‖ ^ 3 ≤ C * ‖h‖ ^ 2 := by
    have hpow : ‖h‖ ^ 3 ≤ ‖h‖ ^ 2 := by
      calc ‖h‖ ^ 3 = ‖h‖ ^ 2 * ‖h‖ := by ring
        _ ≤ ‖h‖ ^ 2 * 1 := mul_le_mul_of_nonneg_left hh_lt1.le (sq_nonneg _)
        _ = ‖h‖ ^ 2 := mul_one _
    exact mul_le_mul_of_nonneg_left hpow hC_nn
  have hdiff_nn : 0 ≤ (φ (x + h)).toReal - (φ x).toReal - (innerSL ℝ g) h := by
    simp only [hfx_eq, innerSL_apply_apply]; linarith
  have hdiff_le : (φ (x + h)).toReal - (φ x).toReal - (innerSL ℝ g) h ≤ (A + C) * ‖h‖ ^ 2 := by
    simp only [hfx_eq, innerSL_apply_apply]; linarith only [hreal_hi, hb_hi, hA_le, hC_le]
  have hAC_eps : (A + C) * ‖h‖ ≤ ε := by
    calc (A + C) * ‖h‖ ≤ (A + C) * (ε / (A + C + 1)) :=
          mul_le_mul_of_nonneg_left hh_lt_eps.le (by positivity)
      _ ≤ (A + C + 1) * (ε / (A + C + 1)) :=
          mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hε.le (by positivity))
      _ = ε := by field_simp [(by positivity : A + C + 1 ≠ 0)]
  rw [Real.norm_eq_abs, abs_of_nonneg hdiff_nn]
  calc (φ (x + h)).toReal - (φ x).toReal - (innerSL ℝ g) h
      ≤ (A + C) * ‖h‖ ^ 2 := hdiff_le
    _ = ((A + C) * ‖h‖) * ‖h‖ := by ring
    _ ≤ ε * ‖h‖ := mul_le_mul_of_nonneg_right hAC_eps (norm_nonneg h)

/-- Infinite-dimensional feasible instance of `Eqn:OptEpiGDInfinite` (`EpiSmooth.tex:55-60`):
`φ` is `L`-epismooth, finite at `x_★` and along `(x_k)`, `0 ∈ ∂φ(x_★)`, `g_k ∈ ∂φ(x_k)`,
`‖x_0 - x_★‖ ≤ R`, and `(x_i)` follows `Eqn:Epi-GM`. -/
def IsEpiSmoothPEPInstance {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (L R : ℝ)
    (φ : E → EReal) (x : Fin (N + 1) → E) (xStar : E) : Prop :=
  IsEpiSmooth (ENNReal.ofReal L) φ ∧
    ‖x 0 - xStar‖ ≤ R ∧
    φ xStar ≠ ⊥ ∧ φ xStar ≠ ⊤ ∧
    (0 : E) ∈ Optimization.erealSubdifferential φ xStar ∧
    ∃ g : Fin (N + 1) → E,
      (∀ k : Fin (N + 1), φ (x k) ≠ ⊥ ∧ φ (x k) ≠ ⊤ ∧
        g k ∈ Optimization.erealSubdifferential φ (x k)) ∧
      IsEpiGMTrajectory x g H L

/-- Definitional unfolding of `IsEpiSmoothPEPInstance`. -/
theorem isEpiSmoothPEPInstance_def {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (L R : ℝ)
    (φ : E → EReal) (x : Fin (N + 1) → E) (xStar : E) :
    IsEpiSmoothPEPInstance H L R φ x xStar =
      (IsEpiSmooth (ENNReal.ofReal L) φ ∧
        ‖x 0 - xStar‖ ≤ R ∧
        φ xStar ≠ ⊥ ∧ φ xStar ≠ ⊤ ∧
        (0 : E) ∈ Optimization.erealSubdifferential φ xStar ∧
        ∃ g : Fin (N + 1) → E,
          (∀ k : Fin (N + 1), φ (x k) ≠ ⊥ ∧ φ (x k) ≠ ⊤ ∧
            g k ∈ Optimization.erealSubdifferential φ (x k)) ∧
          IsEpiGMTrajectory x g H L) := by rfl

end EpismoothBridgeNormed

/-- Infinite-dimensional worst-case performance `p_ES(L, R) ∈ EReal` (`Eqn:OptEpiGDInfinite`). -/
noncomputable def pEpiSmoothPEP (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (N : ℕ) (H : Matrix (Fin N) (Fin N) ℝ) (L R : ℝ) : EReal :=
  sSup {v : EReal | ∃ (φ : E → EReal) (x : Fin (N + 1) → E) (xStar : E),
    IsEpiSmoothPEPInstance H L R φ x xStar ∧
    v = (((φ (x (Fin.last N))).toReal - (φ xStar).toReal : ℝ) : EReal)}

/-- Definitional unfolding of `pEpiSmoothPEP`. -/
theorem pEpiSmoothPEP_def (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (N : ℕ) (H : Matrix (Fin N) (Fin N) ℝ) (L R : ℝ) :
    pEpiSmoothPEP E N H L R =
      sSup {v : EReal | ∃ (φ : E → EReal) (x : Fin (N + 1) → E) (xStar : E),
        IsEpiSmoothPEPInstance H L R φ x xStar ∧
        v = (((φ (x (Fin.last N))).toReal - (φ xStar).toReal : ℝ) : EReal)} := by rfl

section EpismoothBridgeDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Finite epigraph-level feasibility for `Appendix.tex:203-210` in the `(x, g, f)` coordinates. -/
def IsEpiSmoothFiniteFeasible {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (L R : ℝ)
    (x g : Option (Fin (N + 1)) → E) (f : Option (Fin (N + 1)) → ℝ) : Prop :=
  ‖x (some 0) - x none‖ ≤ R ∧
  g none = 0 ∧
  IsEpiGMTrajectory (fun k ↦ x (some k)) (fun k ↦ g (some k)) H L ∧
  ∀ k l : Option (Fin (N + 1)), 0 ≤ qHatSet 0 L (x k) (g k) (f k) (x l) (g l) (f l)

/-- Definitional unfolding of `IsEpiSmoothFiniteFeasible`. -/
theorem isEpiSmoothFiniteFeasible_def {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (L R : ℝ)
    (x g : Option (Fin (N + 1)) → E) (f : Option (Fin (N + 1)) → ℝ) :
    IsEpiSmoothFiniteFeasible H L R x g f =
      (‖x (some 0) - x none‖ ≤ R ∧
        g none = 0 ∧
        IsEpiGMTrajectory (fun k ↦ x (some k)) (fun k ↦ g (some k)) H L ∧
        ∀ k l : Option (Fin (N + 1)),
          0 ≤ qHatSet 0 L (x k) (g k) (f k) (x l) (g l) (f l)) := by rfl

/-- Finite normalized epigraph feasibility (`Appendix.tex:203-210`, `(b_k, t_k)` coordinates):
`b_★ = 0, t_★ = -1`, `‖b_k‖^2 + t_k^2 = 1`, `t_k < 0`, `‖x_0 - x_★‖ ≤ R`,
`x_{i+1} = x_i - L⁻¹ ∑ H_{ij} b_j`, and pairwise set-smoothness inequalities. -/
def IsEpiSmoothUnitFeasible {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (L R : ℝ)
    (x b : Option (Fin (N + 1)) → E) (f t : Option (Fin (N + 1)) → ℝ) : Prop :=
  ‖x (some 0) - x none‖ ≤ R ∧
  b none = 0 ∧
  (∀ k : Option (Fin (N + 1)), ‖b k‖ ^ 2 + t k ^ 2 = 1 ∧ t k < 0) ∧
  (∀ i : Fin N, x (some i.succ) =
    x (some i.castSucc) - L⁻¹ • ∑ j ∈ Finset.Iic i, H i j • b (some j.castSucc)) ∧
  ∀ k l : Option (Fin (N + 1)),
    ⟪b k, (x l - (1 / L) • b l) - (x k - (1 / L) • b k)⟫_ℝ +
      t k * ((f l - (1 / L) * t l) - (f k - (1 / L) * t k)) ≤ 0

/-- Definitional unfolding of `IsEpiSmoothUnitFeasible`. -/
theorem isEpiSmoothUnitFeasible_def {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (L R : ℝ)
    (x b : Option (Fin (N + 1)) → E) (f t : Option (Fin (N + 1)) → ℝ) :
    IsEpiSmoothUnitFeasible H L R x b f t =
      (‖x (some 0) - x none‖ ≤ R ∧
        b none = 0 ∧
        (∀ k : Option (Fin (N + 1)), ‖b k‖ ^ 2 + t k ^ 2 = 1 ∧ t k < 0) ∧
        (∀ i : Fin N, x (some i.succ) =
          x (some i.castSucc) - L⁻¹ • ∑ j ∈ Finset.Iic i, H i j • b (some j.castSucc)) ∧
        ∀ k l : Option (Fin (N + 1)),
          ⟪b k, (x l - (1 / L) • b l) - (x k - (1 / L) • b k)⟫_ℝ +
            t k * ((f l - (1 / L) * t l) - (f k - (1 / L) * t k)) ≤ 0) := by rfl

theorem epigraph_qHatSet_iff_unit {L : ℝ} (xi gi : E) (fi : ℝ) (xj gj : E) (fj : ℝ) :
    let si := Real.sqrt (‖gi‖ ^ 2 + 1)
    let sj := Real.sqrt (‖gj‖ ^ 2 + 1)
    let bi := (1 / si) • gi
    let ti := -1 / si
    let bj := (1 / sj) • gj
    let tj := -1 / sj
    0 ≤ qHatSet 0 L xi gi fi xj gj fj ↔
      ⟪bi, (xj - (1 / L) • bj) - (xi - (1 / L) • bi)⟫_ℝ +
        ti * ((fj - (1 / L) * tj) - (fi - (1 / L) * ti)) ≤ 0 := by
  intro si sj bi ti bj tj
  rw [qHatSet_def]; simp only [↓reduceIte]
  set zi : WithLp 2 (E × ℝ) := WithLp.toLp 2 (xi, fi)
  set zj : WithLp 2 (E × ℝ) := WithLp.toLp 2 (xj, fj)
  set ni : WithLp 2 (E × ℝ) := WithLp.toLp 2 (bi, ti)
  set nj : WithLp 2 (E × ℝ) := WithLp.toLp 2 (bj, tj)
  have hneg : ⟪ni, (zi - (1 / L) • ni) - (zj - (1 / L) • nj)⟫_ℝ =
      -(⟪bi, (xj - (1 / L) • bj) - (xi - (1 / L) • bi)⟫_ℝ +
        ti * ((fj - (1 / L) * tj) - (fi - (1 / L) * ti))) := by
    rw [show ⟪ni, (zi - (1 / L) • ni) - (zj - (1 / L) • nj)⟫_ℝ =
        -⟪ni, -((zi - (1 / L) • ni) - (zj - (1 / L) • nj))⟫_ℝ by rw [inner_neg_right, neg_neg],
      show -((zi - (1 / L) • ni) - (zj - (1 / L) • nj)) =
        (zj - (1 / L) • nj) - (zi - (1 / L) • ni) by abel,
      WithLp.prod_inner_apply]
    change -(⟪bi, (xj - (1 / L) • bj) - (xi - (1 / L) • bi)⟫_ℝ +
      ⟪ti, (fj - (1 / L) * tj) - (fi - (1 / L) * ti)⟫_ℝ) = _
    rw [RCLike.inner_apply, conj_trivial, mul_comm ti _]
  rw [hneg]; constructor <;> intro h <;> linarith

/-- Equivalence between `IsEpiSmoothFiniteFeasible` (`(g, f)` coordinates) and
`IsEpiSmoothUnitFeasible` (`(b, t)` coordinates). -/
theorem exists_epiSmoothUnitFeasible_iff {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (L R : ℝ)
    (v : ℝ) :
    (∃ (x g : Option (Fin (N + 1)) → E) (f : Option (Fin (N + 1)) → ℝ),
      IsEpiSmoothFiniteFeasible H L R x g f ∧ f (some (Fin.last N)) - f none = v) ↔
    (∃ (x b : Option (Fin (N + 1)) → E) (f t : Option (Fin (N + 1)) → ℝ),
      IsEpiSmoothUnitFeasible H L R x b f t ∧ f (some (Fin.last N)) - f none = v) := by
  constructor
  · rintro ⟨x, g, f, ⟨hx0, hgStar, htraj, hq⟩, rfl⟩
    let s : Option (Fin (N + 1)) → ℝ := fun k ↦ Real.sqrt (‖g k‖ ^ 2 + 1)
    let b : Option (Fin (N + 1)) → E := fun k ↦ (1 / s k) • g k
    let t : Option (Fin (N + 1)) → ℝ := fun k ↦ -1 / s k
    have hs_pos : ∀ k, 0 < s k := fun k ↦ Real.sqrt_pos.2 (by positivity)
    refine ⟨x, b, f, t, ⟨hx0, by simp [b, hgStar], fun k ↦ ⟨?_, ?_⟩, fun i ↦ ?_, fun k l ↦ ?_⟩,
      rfl⟩
    · have hsq : (s k) ^ 2 = ‖g k‖ ^ 2 + 1 := Real.sq_sqrt (by positivity)
      simp only [b, t, norm_smul, Real.norm_of_nonneg (one_div_nonneg.2 (hs_pos k).le), mul_pow]
      field_simp [(hs_pos k).ne']; linarith [hsq]
    · exact div_neg_of_neg_of_pos (by norm_num) (hs_pos k)
    · have hii := htraj
      rw [isEpiGMTrajectory_def] at hii
      have hi := hii i
      rw [epiGMNext_def] at hi
      refine hi.trans ?_
      congr 2; apply Finset.sum_congr rfl; intro j _
      rw [smul_smul, show H i j / s (some j.castSucc) = H i j * (1 / s (some j.castSucc)) by ring,
        ← smul_smul]
    · exact (epigraph_qHatSet_iff_unit (x k) (g k) (f k) (x l) (g l) (f l)).1 (hq k l)
  · rintro ⟨x, b, f, t, ⟨hx0, hbStar, hunit, hstep, hineq⟩, rfl⟩
    let g : Option (Fin (N + 1)) → E := fun k ↦ (-t k)⁻¹ • b k
    have hs_eq : ∀ k, Real.sqrt (‖g k‖ ^ 2 + 1) = (-t k)⁻¹ := fun k ↦ by
      have ht_neg : t k < 0 := (hunit k).2
      have hnt_pos : 0 < -t k := neg_pos.2 ht_neg
      have hsq1 : ‖b k‖ ^ 2 + t k ^ 2 = 1 := (hunit k).1
      have hsq : ‖g k‖ ^ 2 + 1 = ((-t k)⁻¹) ^ 2 := by
        dsimp only [g]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hnt_pos.le), mul_pow, inv_pow]
        have hnt_ne : t k ≠ 0 := ht_neg.ne
        field_simp [hnt_ne]
        linear_combination hsq1
      rw [hsq, Real.sqrt_sq (inv_nonneg.2 hnt_pos.le)]
    have hb_eq : ∀ k, (1 / Real.sqrt (‖g k‖ ^ 2 + 1)) • g k = b k := fun k ↦ by
      have hnt_ne : -t k ≠ 0 := (neg_pos.2 (hunit k).2).ne'
      rw [hs_eq k, one_div, inv_inv]; dsimp only [g]; rw [smul_inv_smul₀ hnt_ne]
    have ht_eq : ∀ k, -1 / Real.sqrt (‖g k‖ ^ 2 + 1) = t k := fun k ↦ by
      have hnt_ne : -t k ≠ 0 := (neg_pos.2 (hunit k).2).ne'
      rw [hs_eq k]; field_simp [hnt_ne]
    refine ⟨x, g, f, ⟨hx0, by simp [g, hbStar], ?_, fun k l ↦ ?_⟩, rfl⟩
    · rw [isEpiGMTrajectory_def]; intro i; rw [epiGMNext_def]
      convert hstep i using 2; congr 1; apply Finset.sum_congr rfl; intro j _
      have h1 := hb_eq (some j.castSucc)
      have h1' : (H i j / Real.sqrt (‖g (some j.castSucc)‖ ^ 2 + 1)) • g (some j.castSucc) =
          H i j • b (some j.castSucc) := by
        rw [show H i j / Real.sqrt (‖g (some j.castSucc)‖ ^ 2 + 1) =
          H i j * (1 / Real.sqrt (‖g (some j.castSucc)‖ ^ 2 + 1)) by ring, ← smul_smul, h1]
      exact h1'
    · refine (epigraph_qHatSet_iff_unit (L := L) (x k) (g k) (f k) (x l) (g l) (f l)).2 ?_
      have hineq_kl := hineq k l
      rw [← hb_eq k, ← ht_eq k, ← hb_eq l, ← ht_eq l] at hineq_kl
      exact hineq_kl

private lemma isClosed_convexHull_add_ray {ι : Type*} [Finite ι] (p : ι → WithLp 2 (E × ℝ)) :
    let ray : Set (WithLp 2 (E × ℝ)) := {w : WithLp 2 (E × ℝ) | w.fst = 0 ∧ 0 ≤ w.snd}
    IsClosed (convexHull ℝ (Set.range p) + ray) ∧
      Convex ℝ (convexHull ℝ (Set.range p) + ray) := by
  intro ray
  have hK_comp : IsCompact (convexHull ℝ (Set.range p)) :=
    (Set.finite_range p).isCompact_convexHull (𝕜 := ℝ)
  have hK_cv : Convex ℝ (convexHull ℝ (Set.range p)) := convex_convexHull ℝ (Set.range p)
  have hray_cl : IsClosed ray := by
    have heq : ray = ((WithLp.fstL 2 ℝ E ℝ) ⁻¹' {(0 : E)}) ∩
        {w : WithLp 2 (E × ℝ) | 0 ≤ WithLp.sndL 2 ℝ E ℝ w} := by
      ext w; simp [ray]
    rw [heq]
    exact (isClosed_singleton.preimage (WithLp.fstL 2 ℝ E ℝ).continuous).inter
      (isClosed_le continuous_const (WithLp.sndL 2 ℝ E ℝ).continuous)
  have hray_cv : Convex ℝ ray := fun u hu v hv a b ha hb _ ↦
    ⟨by simp [hu.1, hv.1], by
      change 0 ≤ a * u.snd + b * v.snd
      exact add_nonneg (mul_nonneg ha hu.2) (mul_nonneg hb hv.2)⟩
  have hadd_cl : IsClosed (convexHull ℝ (Set.range p) + ray) := by
    rw [← isSeqClosed_iff_isClosed]
    intro seq q hseq hq
    choose k hk r hr hkr using fun n ↦ Set.mem_add.1 (hseq n)
    obtain ⟨k₀, hk₀, φ, hφ, hkφ⟩ := hK_comp.tendsto_subseq hk
    have hrφ : Tendsto (r ∘ φ) atTop (𝓝 (q - k₀)) := by
      have heq : r ∘ φ = fun n ↦ seq (φ n) - k (φ n) := funext fun n ↦
        eq_sub_of_add_eq' (hkr (φ n))
      rw [heq]; exact (hq.comp hφ.tendsto_atTop).sub hkφ
    exact ⟨k₀, hk₀, q - k₀, hray_cl.mem_of_tendsto hrφ (Eventually.of_forall fun n ↦ hr (φ n)),
      add_sub_cancel k₀ q⟩
  exact ⟨hadd_cl, hK_cv.add hray_cv⟩

private lemma exists_inSetClass_epiSet_of_qHatSet_nonneg
    {ι : Type*} [Nonempty ι] [Finite ι] {L : ℝ} (hL : 0 < L)
    (x g : ι → E) (f : ι → ℝ)
    (hq : ∀ i j : ι, 0 ≤ qHatSet 0 L (x i) (g i) (f i) (x j) (g j) (f j)) :
    ∃ φ : E → EReal, IsEpiSmooth (ENNReal.ofReal L) φ ∧
      ∀ i : ι, φ (x i) = (f i : EReal) ∧ g i ∈ Optimization.erealSubdifferential φ (x i) := by
  classical
  let s : ι → ℝ := fun i ↦ Real.sqrt (‖g i‖ ^ 2 + 1)
  let z : ι → WithLp 2 (E × ℝ) := fun i ↦ WithLp.toLp 2 (x i, f i)
  let n : ι → WithLp 2 (E × ℝ) := fun i ↦ WithLp.toLp 2 ((1 / s i) • g i, -1 / s i)
  let c : ι → WithLp 2 (E × ℝ) := fun i ↦ z i - (1 / L) • n i
  let ray : Set (WithLp 2 (E × ℝ)) := {w : WithLp 2 (E × ℝ) | w.fst = 0 ∧ 0 ≤ w.snd}
  let C₀ : Set (WithLp 2 (E × ℝ)) := convexHull ℝ (Set.range c) + ray
  obtain ⟨hC₀_cl, hC₀_cv⟩ := isClosed_convexHull_add_ray c
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have h0_ray : (0 : WithLp 2 (E × ℝ)) ∈ ray := ⟨rfl, le_rfl⟩
  have hC₀_ne : C₀.Nonempty := ⟨c i₀, c i₀, subset_convexHull ℝ _ ⟨i₀, rfl⟩, 0, h0_ray, add_zero _⟩
  let C : Set (WithLp 2 (E × ℝ)) := C₀ + Metric.closedBall (0 : WithLp 2 (E × ℝ)) (1 / L)
  have hC_ne : C.Nonempty := ⟨c i₀, c i₀, ⟨c i₀, subset_convexHull ℝ _ ⟨i₀, rfl⟩, 0, h0_ray,
    add_zero _⟩, 0, Metric.mem_closedBall_self (by positivity), add_zero _⟩
  have hC_cl : IsClosed C := by
    rw [← isSeqClosed_iff_isClosed]
    intro seq q hseq hq_lim
    choose u hu b hb hub using fun m ↦ Set.mem_add.1 (hseq m)
    have hK_comp : IsCompact (convexHull ℝ (Set.range c)) :=
      (Set.finite_range c).isCompact_convexHull (𝕜 := ℝ)
    choose k hk r hr hkr using fun m ↦ Set.mem_add.1 (hu m)
    obtain ⟨k₀, hk₀, ψ, hψ, hkψ⟩ := hK_comp.tendsto_subseq hk
    have hb_bdd : ∀ m, ‖b m‖ ≤ 1 / L := fun m ↦ by
      simpa [mem_closedBall_zero_iff] using hb m
    have hb_snd_bdd : ∀ m, b m ∈ {w : WithLp 2 (E × ℝ) | |w.snd| ≤ 1 / L} := fun m ↦ by
      have h1 := hb_bdd m
      have hsq : |(b m).snd| ^ 2 ≤ ‖b m‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2, sq_abs]
        have hsnd : ‖(b m).snd‖ ^ 2 = (b m).snd ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
        linarith [sq_nonneg ‖(b m).fst‖]
      rw [Set.mem_ofPred_eq]
      exact (abs_le_of_sq_le_sq' (hsq.trans (pow_le_pow_left₀ (norm_nonneg _) h1 2))
        (by positivity)).2
    have hcomp_Icc : IsCompact (Set.Icc (-(1 / L)) (1 / L)) := isCompact_Icc
    obtain ⟨bs0, -, η, hη, hbsη⟩ := hcomp_Icc.tendsto_subseq fun m ↦
      abs_le.1 (hb_snd_bdd (ψ m))
    let idx := fun m ↦ ψ (η m)
    have hidx_mono : StrictMono idx := hψ.comp hη
    have hbs_lim : Tendsto (fun m ↦ (b (idx m)).snd) atTop (𝓝 bs0) := hbsη
    have hk_lim : Tendsto (fun m ↦ k (idx m)) atTop (𝓝 k₀) := hkψ.comp hη.tendsto_atTop
    have hseq_lim : Tendsto (fun m ↦ seq (idx m)) atTop (𝓝 q) :=
      hq_lim.comp hidx_mono.tendsto_atTop
    have hu_fst_eq : ∀ m, (u (idx m)).fst = (k (idx m)).fst := fun m ↦ by
      have h1 := congrArg (fun w : WithLp 2 (E × ℝ) ↦ w.fst) (hkr (idx m))
      have hr0 : (r (idx m)).fst = 0 := (hr (idx m)).1
      change (k (idx m)).fst + (r (idx m)).fst = (u (idx m)).fst at h1
      rw [hr0, add_zero] at h1; exact h1.symm
    have hb_fst_lim : Tendsto (fun m ↦ (b (idx m)).fst) atTop (𝓝 (q.fst - k₀.fst)) := by
      have hbf : (fun m ↦ (b (idx m)).fst) = fun m ↦ (seq (idx m)).fst - (k (idx m)).fst := by
        ext m
        have h1 := congrArg (fun w : WithLp 2 (E × ℝ) ↦ w.fst) (hub (idx m))
        change (u (idx m)).fst + (b (idx m)).fst = (seq (idx m)).fst at h1
        rw [hu_fst_eq m] at h1
        exact eq_sub_of_add_eq' h1
      rw [hbf]
      exact ((WithLp.fstL 2 ℝ E ℝ).continuous.tendsto _ |>.comp hseq_lim).sub
        ((WithLp.fstL 2 ℝ E ℝ).continuous.tendsto _ |>.comp hk_lim)
    let b0 : WithLp 2 (E × ℝ) := WithLp.toLp 2 (q.fst - k₀.fst, bs0)
    have hb_lim : Tendsto (fun m ↦ b (idx m)) atTop (𝓝 b0) := by
      have h1 : Tendsto (fun m ↦ ((b (idx m)).fst, (b (idx m)).snd)) atTop
          (𝓝 (b0.fst, b0.snd)) :=
        hb_fst_lim.prodMk_nhds hbs_lim
      exact ((WithLp.prod_continuous_toLp (p := 2) (α := E) (β := ℝ)).tendsto _).comp h1
    have hb0_mem : b0 ∈ Metric.closedBall (0 : WithLp 2 (E × ℝ)) (1 / L) :=
      isClosed_closedBall.mem_of_tendsto hb_lim (Eventually.of_forall fun m ↦ hb (idx m))
    have hu_lim : Tendsto (fun m ↦ u (idx m)) atTop (𝓝 (q - b0)) := by
      have huf : (fun m ↦ u (idx m)) = fun m ↦ seq (idx m) - b (idx m) :=
        funext fun m ↦ eq_sub_of_add_eq (hub (idx m))
      rw [huf]; exact hseq_lim.sub hb_lim
    exact ⟨q - b0, hC₀_cl.mem_of_tendsto hu_lim (Eventually.of_forall fun m ↦ hu (idx m)),
      b0, hb0_mem, sub_add_cancel q b0⟩
  have hC_cv : Convex ℝ C := hC₀_cv.add (convex_closedBall 0 (1 / L))
  have hC_sm : IsSmoothSet (ENNReal.ofReal L) C := by
    rw [isSmoothSet_iff_of_ne_zero (ENNReal.ofReal_pos.2 hL).ne', ENNReal.toReal_ofReal hL.le]
    refine ⟨hC_ne, hC_cl, hC_cv, fun w _ m hm hm1 y hy ↦ ?_⟩
    rcases Set.mem_add.1 hm.1 with ⟨u, hu, b, hb, hub⟩
    rw [mem_closedBall_zero_iff] at hb
    have h1 : ⟪m, (u + L⁻¹ • m) - w⟫_ℝ ≤ 0 := hm.2 (u + L⁻¹ • m) ⟨u, hu, L⁻¹ • m, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hL.le), hm1,
        mul_one, one_div], rfl⟩
    have hsub : (u + L⁻¹ • m) - w = L⁻¹ • m - b := by rw [← hub]; abel
    rw [hsub, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hm1] at h1
    have hmb : L⁻¹ ≤ ⟪m, b⟫_ℝ := by linarith
    have hnsq : ‖b - L⁻¹ • m‖ ^ 2 ≤ 0 := by
      rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm m b, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.2 hL.le), hm1, mul_one]
      have hbn : ‖b‖ ^ 2 ≤ L⁻¹ ^ 2 := by
        simpa [one_div] using pow_le_pow_left₀ (norm_nonneg b) hb 2
      have hcross : 2 * (L⁻¹ * L⁻¹) ≤ 2 * (L⁻¹ * ⟪m, b⟫_ℝ) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmb (inv_nonneg.2 hL.le)) zero_le_two
      linarith
    have hbm : b = L⁻¹ • m :=
      sub_eq_zero.1 (norm_eq_zero.1 (by nlinarith [norm_nonneg (b - L⁻¹ • m)]))
    have hwu : w - L⁻¹ • m = u := by rw [← hub, hbm]; abel
    rw [Metric.mem_closedBall, dist_eq_norm] at hy
    refine ⟨u, hu, y - u, ?_, add_sub_cancel u y⟩
    rw [mem_closedBall_zero_iff, ← hwu, one_div]; exact hy
  have hnorm_n : ∀ i, ‖n i‖ = 1 := fun i ↦ by
    have hsq : ‖n i‖ ^ 2 = 1 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      have hs_pos : 0 < s i := Real.sqrt_pos.2 (by positivity)
      have hs_sq : (s i) ^ 2 = ‖g i‖ ^ 2 + 1 := Real.sq_sqrt (by positivity)
      have hnf : (n i).fst = (1 / s i) • g i := rfl
      have hns : (n i).snd = -1 / s i := rfl
      rw [hnf, hns, norm_smul, Real.norm_of_nonneg (one_div_nonneg.2 hs_pos.le), mul_pow,
        Real.norm_eq_abs, sq_abs]
      field_simp [hs_pos.ne']
      linarith [hs_sq]
    nlinarith [norm_nonneg (n i)]
  have hni_cone : ∀ i, n i ∈ Optimization.normalCone C (z i) := fun i ↦ by
    have hz_mem : z i ∈ C := ⟨c i, ⟨c i, subset_convexHull ℝ _ ⟨i, rfl⟩, 0, h0_ray, add_zero _⟩,
      (1 / L) • n i, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity), hnorm_n i,
          mul_one],
      by dsimp only [c]; abel⟩
    refine ⟨hz_mem, fun y hy ↦ ?_⟩
    rcases Set.mem_add.1 hy with ⟨u, hu, b, hb, rfl⟩
    rw [mem_closedBall_zero_iff] at hb
    rcases Set.mem_add.1 hu with ⟨k, hk, r, hr, rfl⟩
    have hcb : ⟪n i, b - (1 / L) • n i⟫_ℝ ≤ 0 := by
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hnorm_n i, one_pow,
        mul_one]
      have hcs : ⟪n i, b⟫_ℝ ≤ 1 / L :=
        (real_inner_le_norm (n i) b).trans (by rw [hnorm_n i, one_mul]; exact hb)
      linarith
    have hray_in : ⟪n i, r⟫_ℝ ≤ 0 := by
      rw [WithLp.prod_inner_apply]
      change ⟪(1 / s i) • g i, r.fst⟫_ℝ + ⟪-1 / s i, r.snd⟫_ℝ ≤ 0
      rw [hr.1, inner_zero_right, zero_add, RCLike.inner_apply, conj_trivial]
      have hs_pos : 0 < s i := Real.sqrt_pos.2 (by positivity)
      exact mul_nonpos_of_nonneg_of_nonpos hr.2
        (div_nonpos_of_nonpos_of_nonneg (by norm_num) hs_pos.le)
    have hconv_in : ⟪n i, k - c i⟫_ℝ ≤ 0 := by
      have hsubset : convexHull ℝ (Set.range c) ⊆ {w : WithLp 2 (E × ℝ) | ⟪n i, w - c i⟫_ℝ ≤ 0} :=
        convexHull_min (by
          rintro _ ⟨j, rfl⟩
          have hqij := hq i j
          rw [qHatSet_def] at hqij; simp only [↓reduceIte] at hqij
          change 0 ≤ ⟪n i, c i - c j⟫_ℝ at hqij
          change ⟪n i, c j - c i⟫_ℝ ≤ 0
          rw [show c j - c i = -(c i - c j) by abel, inner_neg_right]; linarith)
          (fun a ha b hb u v hu hv huv ↦ by
            change ⟪n i, (u • a + v • b) - c i⟫_ℝ ≤ 0
            have hlin : (u • a + v • b) - c i = u • (a - c i) + v • (b - c i) := by
              calc (u • a + v • b) - c i = (u • a + v • b) - (u + v) • c i := by
                    rw [huv, one_smul]
                _ = u • (a - c i) + v • (b - c i) := by module
            rw [hlin, inner_add_right, real_inner_smul_right, real_inner_smul_right]
            exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hu ha)
              (mul_nonpos_of_nonneg_of_nonpos hv hb))
      exact hsubset hk
    have hsplit : (k + r + b) - z i = (k - c i) + r + (b - (1 / L) • n i) := by
      dsimp only [c]; abel
    rw [hsplit, inner_add_right, inner_add_right]; linarith
  have hup_ray : ∀ w ∈ C, ∀ t : ℝ, 0 ≤ t → WithLp.toLp 2 (w.fst, w.snd + t) ∈ C := by
    intro w hw t ht
    rcases Set.mem_add.1 hw with ⟨u, hu, b, hb, hub⟩
    rcases Set.mem_add.1 hu with ⟨k, hk, r, hr, hur⟩
    have hr' : r + WithLp.toLp 2 ((0 : E), t) ∈ ray :=
      ⟨by change r.fst + 0 = 0; simp [hr.1], by change 0 ≤ r.snd + t; linarith [hr.2]⟩
    refine ⟨k + (r + WithLp.toLp 2 ((0 : E), t)), ⟨k, hk, _, hr', rfl⟩, b, hb, ?_⟩
    apply WithLp.ofLp_injective 2
    ext <;> simp [← hub, ← hur, add_assoc]
    ring
  let φ : E → EReal :=
    fun y ↦ sInf {r : EReal | ∃ t : ℝ, r = (t : EReal) ∧ WithLp.toLp 2 (y, t) ∈ C}
  have hepi_eq : epiSet φ = C := by
    ext p
    rw [mem_epiSet_iff]
    constructor
    · intro hp
      have hC_lbound :
          BddBelow {r : EReal | ∃ t : ℝ, r = (t : EReal) ∧ WithLp.toLp 2 (p.fst, t) ∈ C} := by
        refine ⟨(f i₀ + ⟪(1 / s i₀) • g i₀, p.fst - x i₀⟫_ℝ * s i₀ - 0 : ℝ), ?_⟩
        rintro _ ⟨t, rfl, htC⟩
        have hineq := (hni_cone i₀).2 _ htC
        rw [WithLp.prod_inner_apply] at hineq
        change ⟪(1 / s i₀) • g i₀, p.fst - x i₀⟫_ℝ + ⟪-1 / s i₀, t - f i₀⟫_ℝ ≤ 0 at hineq
        rw [RCLike.inner_apply, conj_trivial, real_inner_smul_left] at hineq
        have hs_pos : 0 < s i₀ := Real.sqrt_pos.2 (by positivity)
        have hle : f i₀ + ⟪g i₀, p.fst - x i₀⟫_ℝ ≤ t := by
          have hmul := mul_le_mul_of_nonneg_left hineq hs_pos.le
          field_simp [hs_pos.ne'] at hmul
          linarith
        have hmul_eq : ⟪(1 / s i₀) • g i₀, p.fst - x i₀⟫_ℝ * s i₀ = ⟪g i₀, p.fst - x i₀⟫_ℝ := by
          rw [real_inner_smul_left]; field_simp [hs_pos.ne']
        rw [EReal.coe_le_coe_iff, hmul_eq, sub_zero]; exact hle
      have hlt_top : φ p.fst < ⊤ := lt_of_le_of_lt hp (EReal.coe_lt_top p.snd)
      have hne_empty : {t : ℝ | WithLp.toLp 2 (p.fst, t) ∈ C}.Nonempty := by
        by_contra hmt
        have hmt' : {r : EReal | ∃ t : ℝ, r = (t : EReal) ∧ WithLp.toLp 2 (p.fst, t) ∈ C} = ∅ := by
          ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          rintro ⟨t, rfl, htC⟩; exact hmt ⟨t, htC⟩
        have htop : φ p.fst = ⊤ := by dsimp only [φ]; rw [hmt', sInf_empty]
        rw [htop] at hlt_top; exact lt_irrefl ⊤ hlt_top
      set tReal : ℝ := sInf {t : ℝ | WithLp.toLp 2 (p.fst, t) ∈ C}
      have hb_real : BddBelow {t : ℝ | WithLp.toLp 2 (p.fst, t) ∈ C} := by
        refine ⟨f i₀ + ⟪g i₀, p.fst - x i₀⟫_ℝ, fun t htC ↦ ?_⟩
        have hineq := (hni_cone i₀).2 _ htC
        rw [WithLp.prod_inner_apply] at hineq
        change ⟪(1 / s i₀) • g i₀, p.fst - x i₀⟫_ℝ + ⟪-1 / s i₀, t - f i₀⟫_ℝ ≤ 0 at hineq
        rw [RCLike.inner_apply, conj_trivial, real_inner_smul_left] at hineq
        have hs_pos : 0 < s i₀ := Real.sqrt_pos.2 (by positivity)
        have hmul := mul_le_mul_of_nonneg_left hineq hs_pos.le
        field_simp [hs_pos.ne'] at hmul; linarith
      have htReal_mem : WithLp.toLp 2 (p.fst, tReal) ∈ C := by
        have hcl_slice : IsClosed {t : ℝ | WithLp.toLp 2 (p.fst, t) ∈ C} :=
          hC_cl.preimage ((WithLp.prod_continuous_toLp (p := 2) (α := E) (β := ℝ)).comp
            (continuous_const.prodMk continuous_id))
        exact hcl_slice.csInf_mem hne_empty hb_real
      have hφ_eq : φ p.fst = (tReal : EReal) := by
        refine le_antisymm (sInf_le ⟨tReal, rfl, htReal_mem⟩) (le_sInf ?_)
        rintro _ ⟨t, rfl, htC⟩
        exact EReal.coe_le_coe_iff.2 (csInf_le hb_real htC)
      rw [hφ_eq, EReal.coe_le_coe_iff] at hp
      have hup := hup_ray (WithLp.toLp 2 (p.fst, tReal)) htReal_mem (p.snd - tReal)
        (sub_nonneg.2 hp)
      convert hup using 1
      apply WithLp.ofLp_injective 2
      ext <;> simp [add_sub_cancel]
    · intro hp
      exact sInf_le ⟨p.snd, rfl, hp⟩
  have hsm_φ : IsEpiSmooth (ENNReal.ofReal L) φ := by rw [isEpiSmooth_iff, hepi_eq]; exact hC_sm
  refine ⟨φ, hsm_φ, fun i ↦ ?_⟩
  have hz_mem : z i ∈ epiSet φ := hepi_eq ▸ (hni_cone i).1
  rw [mem_epiSet_iff] at hz_mem
  have hle_val : (f i : EReal) ≤ φ (x i) := by
    refine le_sInf ?_
    rintro _ ⟨t, rfl, htC⟩
    have hineq := (hni_cone i).2 _ htC
    rw [WithLp.prod_inner_apply] at hineq
    change ⟪(1 / s i) • g i, x i - x i⟫_ℝ + ⟪-1 / s i, t - f i⟫_ℝ ≤ 0 at hineq
    rw [sub_self, inner_zero_right, zero_add, RCLike.inner_apply, conj_trivial] at hineq
    have hs_pos : 0 < s i := Real.sqrt_pos.2 (by positivity)
    have hmul := mul_le_mul_of_nonneg_left hineq hs_pos.le
    field_simp [hs_pos.ne'] at hmul
    exact EReal.coe_le_coe_iff.2 (by linarith)
  have hφ_eq : φ (x i) = (f i : EReal) := le_antisymm hz_mem hle_val
  refine ⟨hφ_eq, ?_⟩
  rw [Optimization.erealSubdifferential_def, TauCeti.mem_subdifferential_iff]
  refine ⟨hφ_eq ▸ EReal.coe_ne_bot _, hφ_eq ▸ EReal.coe_ne_top _, fun y ↦ ?_⟩
  by_cases htop : φ y = ⊤
  · simp [htop]
  · have hbot : φ y ≠ ⊥ := fun hb ↦ by
      have hmem : WithLp.toLp 2 (y, f i + ⟪g i, y - x i⟫_ℝ - 1) ∈ C := by
        rw [← hepi_eq, mem_epiSet_iff]; change φ y ≤ _; rw [hb]; exact bot_le
      have hineq := (hni_cone i).2 _ hmem
      rw [WithLp.prod_inner_apply] at hineq
      change ⟪(1 / s i) • g i, y - x i⟫_ℝ +
        ⟪-1 / s i, f i + ⟪g i, y - x i⟫_ℝ - 1 - f i⟫_ℝ ≤ 0 at hineq
      rw [RCLike.inner_apply, conj_trivial, real_inner_smul_left] at hineq
      have hs_pos : 0 < s i := Real.sqrt_pos.2 (by positivity)
      have hmul := mul_le_mul_of_nonneg_left hineq hs_pos.le
      field_simp [hs_pos.ne'] at hmul; linarith
    have hy_eq : φ y = ((φ y).toReal : EReal) := (EReal.coe_toReal htop hbot).symm
    have hyC : WithLp.toLp 2 (y, (φ y).toReal) ∈ C := by
      rw [← hepi_eq, mem_epiSet_iff]
      change φ y ≤ ((φ y).toReal : EReal)
      exact hy_eq.le
    have hineq := (hni_cone i).2 _ hyC
    rw [WithLp.prod_inner_apply] at hineq
    change ⟪(1 / s i) • g i, y - x i⟫_ℝ + ⟪-1 / s i, (φ y).toReal - f i⟫_ℝ ≤ 0 at hineq
    rw [RCLike.inner_apply, conj_trivial, real_inner_smul_left] at hineq
    have hs_pos : 0 < s i := Real.sqrt_pos.2 (by positivity)
    have hmul := mul_le_mul_of_nonneg_left hineq hs_pos.le
    field_simp [hs_pos.ne'] at hmul
    rw [hφ_eq, hy_eq, innerₗ_apply_apply, real_inner_comm, ← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith

/-- **Finite epigraph-PEP equivalence (`Appendix.tex:203-210`)**:
for `0 < L` in any Hilbert space `E`, `pEpiSmoothPEP E N H L R` equals the supremum of `f_N - f_★`
over `IsEpiSmoothFiniteFeasible`. -/
theorem pEpiSmoothPEP_eq_finite {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    {L : ℝ} (hL : 0 < L) (R : ℝ) :
    pEpiSmoothPEP E N H L R =
      sSup {v : EReal | ∃ (x g : Option (Fin (N + 1)) → E) (f : Option (Fin (N + 1)) → ℝ),
        IsEpiSmoothFiniteFeasible H L R x g f ∧
        v = ((f (some (Fin.last N)) - f none : ℝ) : EReal)} := by
  refine le_antisymm (sSup_le ?_) (sSup_le ?_)
  · rintro _ ⟨φ, x, xStar, ⟨hφ, hx0, hbotS, htopS, hgStar, g, hg, htraj⟩, rfl⟩
    let x' : Option (Fin (N + 1)) → E | none => xStar | some k => x k
    let g' : Option (Fin (N + 1)) → E | none => 0 | some k => g k
    let f' : Option (Fin (N + 1)) → ℝ | none => (φ xStar).toReal | some k => (φ (x k)).toReal
    have hSet : IsSetInterpolable 0 (ENNReal.ofReal L) ⊤
        (fun i ↦ WithLp.toLp 2 (x' i, f' i)) (fun i ↦ WithLp.toLp 2 (g' i, -1))
        Empty.elim Empty.elim := by
      rw [isSetInterpolable_iff]
      refine ⟨epiSet φ, (isEpiSmooth_iff_inSetClass_epiSet (ENNReal.ofReal L) φ).1 hφ,
        fun i ↦ ?_, fun k ↦ Empty.elim k⟩
      cases i with
      | none =>
        have hcoe : φ xStar = ((φ xStar).toReal : EReal) := (EReal.coe_toReal htopS hbotS).symm
        exact ⟨mem_epiSet_iff.2 hcoe.le, epigraphNormal_mem_normalCone_epiSet hcoe hgStar⟩
      | some k =>
        have hcoe : φ (x k) = ((φ (x k)).toReal : EReal) :=
          (EReal.coe_toReal (hg k).2.1 (hg k).1).symm
        exact ⟨mem_epiSet_iff.2 hcoe.le, epigraphNormal_mem_normalCone_epiSet hcoe (hg k).2.2⟩
    have hq := qHatSet_zero_nonneg_of_isSetInterpolable hL hSet
    exact le_sSup ⟨x', g', f', ⟨hx0, rfl, htraj, hq⟩, rfl⟩
  · rintro _ ⟨x, g, f, ⟨hx0, hgStar, htraj, hq⟩, rfl⟩
    obtain ⟨φ, hφ, hmatch⟩ := exists_inSetClass_epiSet_of_qHatSet_nonneg hL x g f hq
    have hxStar : (0 : E) ∈ Optimization.erealSubdifferential φ (x none) := by
      simpa [hgStar] using (hmatch none).2
    have hbotS : φ (x none) ≠ ⊥ := by rw [(hmatch none).1]; exact EReal.coe_ne_bot _
    have htopS : φ (x none) ≠ ⊤ := by rw [(hmatch none).1]; exact EReal.coe_ne_top _
    have hInst : IsEpiSmoothPEPInstance H L R φ (fun k ↦ x (some k)) (x none) :=
      ⟨hφ, hx0, hbotS, htopS, hxStar, fun k ↦ g (some k), fun k ↦
        ⟨by rw [(hmatch (some k)).1]; exact EReal.coe_ne_bot _,
         by rw [(hmatch (some k)).1]; exact EReal.coe_ne_top _, (hmatch (some k)).2⟩, htraj⟩
    have hval : ((f (some (Fin.last N)) - f none : ℝ) : EReal) =
        (((φ (x (some (Fin.last N)))).toReal - (φ (x none)).toReal : ℝ) : EReal) := by
      rw [(hmatch (some (Fin.last N))).1, (hmatch none).1, EReal.toReal_coe, EReal.toReal_coe]
    exact hval ▸ le_sSup ⟨φ, fun k ↦ x (some k), x none, hInst, rfl⟩

/-- Unit-normal `(b, t)` finite-dimensional equivalence for `pEpiSmoothPEP`. -/
theorem pEpiSmoothPEP_eq_finite_unit {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    {L : ℝ} (hL : 0 < L) (R : ℝ) :
    pEpiSmoothPEP E N H L R =
      sSup {v : EReal | ∃ (x b : Option (Fin (N + 1)) → E) (f t : Option (Fin (N + 1)) → ℝ),
        IsEpiSmoothUnitFeasible H L R x b f t ∧
        v = ((f (some (Fin.last N)) - f none : ℝ) : EReal)} := by
  rw [pEpiSmoothPEP_eq_finite H hL R]
  congr 1; ext v; simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, g, f, hFeas, rfl⟩
    obtain ⟨x', b', f', t', hU, hEq⟩ :=
      (exists_epiSmoothUnitFeasible_iff H L R (f (some (Fin.last N)) - f none)).1
        ⟨x, g, f, hFeas, rfl⟩
    exact ⟨x', b', f', t', hU, by rw [hEq]⟩
  · rintro ⟨x, b, f, t, hFeas, rfl⟩
    obtain ⟨x', g', f', hF, hEq⟩ :=
      (exists_epiSmoothUnitFeasible_iff H L R (f (some (Fin.last N)) - f none)).2
        ⟨x, b, f, t, hFeas, rfl⟩
    exact ⟨x', g', f', hF, by rw [hEq]⟩

/-- Nonnegativity of `f_k - f_★` for any feasible unit epigraph trajectory (`L > 0`). -/
theorem epiSmoothUnit_nonneg_of_feasible {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ}
    {L R : ℝ} (hL : 0 < L) {x b : Option (Fin (N + 1)) → E} {f t : Option (Fin (N + 1)) → ℝ}
    (hFeas : IsEpiSmoothUnitFeasible H L R x b f t) (k : Fin (N + 1)) :
    0 ≤ f (some k) - f none := by
  have hineq := hFeas.2.2.2.2 none (some k)
  have hb0 : b none = 0 := hFeas.2.1
  have ht0_sq : t none ^ 2 = 1 := by
    have hu := (hFeas.2.2.1 none).1
    rw [hb0, norm_zero, zero_pow two_ne_zero, zero_add] at hu
    exact hu
  have ht0_neg : t none < 0 := (hFeas.2.2.1 none).2
  have ht0 : t none = -1 := by nlinarith [ht0_sq, ht0_neg]
  have htk_abs : t (some k) ^ 2 ≤ 1 := by
    linarith [sq_nonneg ‖b (some k)‖, (hFeas.2.2.1 (some k)).1]
  have htk_ge : -1 ≤ t (some k) := by nlinarith
  rw [hb0, inner_zero_left, zero_add, ht0] at hineq
  have hlin : (1 / L) * (1 + t (some k)) ≤ f (some k) - f none := by linarith
  exact (mul_nonneg (by positivity) (by linarith)).trans hlin

/-- Zero-radius vanishing: for `L > 0`, every feasible `R = 0` trajectory stays at `x_★` with zero
objective gap, so `pEpiSmoothPEP E N H L 0 = 0`. -/
theorem pEpiSmoothPEP_zero {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    {L : ℝ} (hL : 0 < L) :
    pEpiSmoothPEP E N H L 0 = 0 := by
  rw [pEpiSmoothPEP_eq_finite_unit H hL 0]
  have hzero_at_pt : ∀ (x b : Option (Fin (N + 1)) → E) (f t : Option (Fin (N + 1)) → ℝ),
      IsEpiSmoothUnitFeasible H L 0 x b f t → ∀ k : Fin (N + 1),
        x (some k) = x none → b (some k) = 0 ∧ t (some k) = -1 ∧ f (some k) = f none := by
    intro x b f t hUnit k hxk
    have hqks := hUnit.2.2.2.2 (some k) none
    have hqsk := hUnit.2.2.2.2 none (some k)
    have hbStar : b none = 0 := hUnit.2.1
    have htStar_sq : t none ^ 2 = 1 := by
      have hu := (hUnit.2.2.1 none).1
      rw [hbStar, norm_zero, zero_pow two_ne_zero, zero_add] at hu
      exact hu
    have htStar : t none = -1 := by nlinarith [htStar_sq, (hUnit.2.2.1 none).2]
    rw [hxk, hbStar, htStar, smul_zero, sub_zero] at hqks hqsk
    rw [inner_zero_left, zero_add] at hqsk
    have hfl_ge : (1 / L) * (1 + t (some k)) ≤ f (some k) - f none := by linarith
    have hnormk : ‖b (some k)‖ ^ 2 + t (some k) ^ 2 = 1 := (hUnit.2.2.1 (some k)).1
    have htk_neg : t (some k) < 0 := (hUnit.2.2.1 (some k)).2
    have hinnerk : ⟪b (some k), x none - (x none - (1 / L) • b (some k))⟫_ℝ =
        (1 / L) * ‖b (some k)‖ ^ 2 := by
      rw [show x none - (x none - (1 / L) • b (some k)) =
          (1 / L) • b (some k) by abel, real_inner_smul_right, real_inner_self_eq_norm_sq]
    have hqks' : ⟪b (some k), x none - (x none - (1 / L) • b (some k))⟫_ℝ +
        t (some k) * (f none - 1 / L * -1 - (f (some k) - 1 / L * t (some k))) ≤ 0 := hqks
    rw [hinnerk] at hqks'
    have hcomb : (1 / L) * ‖b (some k)‖ ^ 2 + t (some k) * ((1 / L) * (-1 - t (some k))) +
        t (some k) * ((1 / L) * (1 + t (some k))) ≤ 0 := by
      nlinarith [hqks', hfl_ge, htk_neg]
    have hcomb' : (1 / L) * ‖b (some k)‖ ^ 2 ≤ 0 := by linarith
    have hbnormk : ‖b (some k)‖ = 0 := by
      have : ‖b (some k)‖ ^ 2 ≤ 0 := by nlinarith [one_div_pos.2 hL]
      nlinarith [norm_nonneg (b (some k))]
    have hbk : b (some k) = 0 := norm_eq_zero.1 hbnormk
    have htk : t (some k) = -1 := by
      rw [hbnormk, zero_pow two_ne_zero, zero_add] at hnormk
      nlinarith [hnormk, htk_neg]
    have hfk : f (some k) = f none := by
      have hqks'' := hqks
      rw [hbk, htk, smul_zero, sub_zero, sub_self, inner_zero_right, zero_add] at hqks''
      rw [htk, add_neg_cancel, mul_zero] at hfl_ge
      linarith [hfl_ge, htk, hqks'']
    exact ⟨hbk, htk, hfk⟩
  refine le_antisymm (sSup_le ?_) (le_sSup ?_)
  · rintro _ ⟨x, b, f, t, hUnit, rfl⟩
    have htraj : ∀ n : ℕ, (hn : n < N + 1) →
        x (some ⟨n, hn⟩) = x none ∧ b (some ⟨n, hn⟩) = 0 ∧
        t (some ⟨n, hn⟩) = -1 ∧ f (some ⟨n, hn⟩) = f none := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro hn
        cases n with
        | zero =>
          have hx0 : x (some 0) = x none := sub_eq_zero.1 (norm_le_zero_iff.1 hUnit.1)
          have h0 := hzero_at_pt x b f t hUnit 0 hx0
          exact ⟨hx0, h0⟩
        | succ m =>
          have hm : m < N := by omega
          have hm1 : m < N + 1 := by omega
          let i : Fin N := ⟨m, hm⟩
          have hi_eq : (⟨m + 1, hn⟩ : Fin (N + 1)) = i.succ := rfl
          have hi_cast : i.castSucc = ⟨m, hm1⟩ := rfl
          have hxi : x (some i.castSucc) = x none := (ih m (Nat.lt_succ_self m) hm1).1
          have hbj : ∀ j ∈ Finset.Iic i, b (some j.castSucc) = 0 := fun j hj ↦ by
            have hj_le : j ≤ i := Finset.mem_Iic.1 hj
            have hj_lt : j.val < m + 1 := Nat.lt_succ_of_le hj_le
            have hj1 : j.val < N + 1 := by omega
            exact (ih j.val hj_lt hj1).2.1
          have hxsucc : x (some i.succ) = x none := by
            rw [hUnit.2.2.2.1 i, hxi]
            have hsum0 : ∑ j ∈ Finset.Iic i, H i j • b (some j.castSucc) = 0 :=
              Finset.sum_eq_zero fun j hj ↦ by rw [hbj j hj, smul_zero]
            rw [hsum0, smul_zero, sub_zero]
          rw [hi_eq]
          have hsucc := hzero_at_pt x b f t hUnit i.succ hxsucc
          exact ⟨hxsucc, hsucc⟩
    have hlast := (htraj N (Nat.lt_succ_self N)).2.2.2
    change ((f (some ⟨N, Nat.lt_succ_self N⟩) - f none : ℝ) : EReal) ≤ 0
    rw [hlast, sub_self, EReal.coe_zero]
  · refine ⟨fun _ ↦ (0 : E), fun _ ↦ (0 : E), fun _ ↦ (0 : ℝ), fun _ ↦ (-1 : ℝ),
      ⟨by simp, rfl, fun _ ↦ ⟨by norm_num, by norm_num⟩, fun _ ↦ by simp, fun _ _ ↦ by simp⟩,
      by simp⟩

end EpismoothBridgeDefs

end EpismoothBridgeAndPEP

section PEPRescaling

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma pSmoothPEP_finite_sSup_rescale_R {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    {L η : ℝ} (hη : 0 < η) (R : ℝ) :
    sSup {v : EReal | ∃ (x g : Option (Fin (N + 1)) → E) (f : Option (Fin (N + 1)) → ℝ),
      IsSmoothPEPFiniteFeasible H L (η * R) x g f ∧
      v = ((f (some (Fin.last N)) - f none : ℝ) : EReal)} =
    ((η ^ 2 : ℝ) : EReal) *
      sSup {v : EReal | ∃ (x g : Option (Fin (N + 1)) → E) (f : Option (Fin (N + 1)) → ℝ),
        IsSmoothPEPFiniteFeasible H L R x g f ∧
        v = ((f (some (Fin.last N)) - f none : ℝ) : EReal)} := by
  set S1 : Set EReal :=
    {v : EReal | ∃ (x g : Option (Fin (N + 1)) → E) (f : Option (Fin (N + 1)) → ℝ),
      IsSmoothPEPFiniteFeasible H L (η * R) x g f ∧
      v = ((f (some (Fin.last N)) - f none : ℝ) : EReal)}
  set S2 : Set EReal :=
    {v : EReal | ∃ (x g : Option (Fin (N + 1)) → E) (f : Option (Fin (N + 1)) → ℝ),
      IsSmoothPEPFiniteFeasible H L R x g f ∧
      v = ((f (some (Fin.last N)) - f none : ℝ) : EReal)}
  have hη2_pos : 0 < η ^ 2 := sq_pos_of_pos hη
  have hscale_fe : ∀ (x g : Option (Fin (N + 1)) → E) (f : Option (Fin (N + 1)) → ℝ)
      {a R₁ R₂ : ℝ}, 0 < a → a * R₁ = R₂ →
      IsSmoothPEPFiniteFeasible H L R₁ x g f →
      IsSmoothPEPFiniteFeasible H L R₂ (fun k ↦ a • x k) (fun k ↦ a • g k)
        (fun k ↦ a ^ 2 * f k) := by
    rintro x g f a R₁ R₂ ha rfl ⟨hx0, hgStar, htraj, hq⟩
    refine ⟨?_, by simp [hgStar], fun i ↦ ?_, fun k l ↦ ?_⟩
    · rw [← smul_sub, norm_smul, Real.norm_of_nonneg ha.le]
      exact mul_le_mul_of_nonneg_left hx0 ha.le
    · have hii := htraj
      rw [isGMTrajectory_def] at hii
      have hi := hii i
      rw [gmNext_def] at hi ⊢
      have hsum_eq : ∑ j ∈ Finset.Iic i, H i j • (a • g (some j.castSucc)) =
          a • ∑ j ∈ Finset.Iic i, H i j • g (some j.castSucc) := by
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_comm]
      calc a • x (some i.succ)
          = a • (x (some i.castSucc) - L⁻¹ • ∑ j ∈ Finset.Iic i, H i j • g (some j.castSucc)) :=
            congrArg (a • ·) hi
        _ = a • x (some i.castSucc) -
              L⁻¹ • ∑ j ∈ Finset.Iic i, H i j • (a • g (some j.castSucc)) := by
            rw [hsum_eq, smul_sub, smul_comm a L⁻¹]
    · rw [qHatFunc_zero]
      have hkl := hq k l; rw [qHatFunc_zero] at hkl
      have hnorm : ‖a • g k - a • g l‖ ^ 2 = a ^ 2 * ‖g k - g l‖ ^ 2 := by
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg ha.le, mul_pow]
      have hinn : ⟪a • g k, a • x l - a • x k⟫_ℝ = a ^ 2 * ⟪g k, x l - x k⟫_ℝ := by
        rw [← smul_sub, real_inner_smul_left, real_inner_smul_right]; ring
      rw [hnorm, hinn]
      have heq : a ^ 2 * f l - a ^ 2 * f k - a ^ 2 * ⟪g k, x l - x k⟫_ℝ -
          1 / (2 * L) * (a ^ 2 * ‖g k - g l‖ ^ 2) =
          a ^ 2 * (f l - f k - ⟪g k, x l - x k⟫_ℝ - 1 / (2 * L) * ‖g k - g l‖ ^ 2) := by ring
      rw [heq]; exact mul_nonneg (sq_nonneg a) hkl
  have h12 : S1 ⊆ (fun w : EReal ↦ ((η ^ 2 : ℝ) : EReal) * w) '' S2 := by
    intro v hv; rcases hv with ⟨x, g, f, hFeas, rfl⟩
    refine ⟨((η⁻¹ ^ 2 * (f (some (Fin.last N)) - f none) : ℝ) : EReal),
      ⟨fun k ↦ η⁻¹ • x k, fun k ↦ η⁻¹ • g k, fun k ↦ η⁻¹ ^ 2 * f k,
        hscale_fe x g f (inv_pos.2 hη) (by field_simp [hη.ne']) hFeas, ?_⟩, ?_⟩
    · congr 1; ring
    · change ((η ^ 2 : ℝ) : EReal) * ((η⁻¹ ^ 2 * (f (some (Fin.last N)) - f none) : ℝ) : EReal) = _
      rw [← EReal.coe_mul]; congr 1; field_simp [hη.ne']
  have h21 : ((fun w : EReal ↦ ((η ^ 2 : ℝ) : EReal) * w) '' S2) ⊆ S1 := by
    rintro _ ⟨_, ⟨x, g, f, hFeas, rfl⟩, rfl⟩
    refine ⟨fun k ↦ η • x k, fun k ↦ η • g k, fun k ↦ η ^ 2 * f k,
      hscale_fe x g f hη rfl hFeas, ?_⟩
    change ((η ^ 2 : ℝ) : EReal) * ((f (some (Fin.last N)) - f none : ℝ) : EReal) = _
    rw [← EReal.coe_mul]; congr 1; ring
  have hS1_eq : S1 = (fun w : EReal ↦ ((η ^ 2 : ℝ) : EReal) * w) '' S2 :=
    Set.Subset.antisymm h12 h21
  rw [hS1_eq]
  refine le_antisymm (sSup_le ?_) ?_
  · rintro _ ⟨w, hw, rfl⟩
    exact mul_le_mul_of_nonneg_left (le_sSup hw) (EReal.coe_nonneg.2 hη2_pos.le)
  · have hle_s2 : sSup S2 ≤
        ((η⁻¹ ^ 2 : ℝ) : EReal) * sSup ((fun w : EReal ↦ ((η ^ 2 : ℝ) : EReal) * w) '' S2) :=
      sSup_le fun w hw ↦ by
        have hmem : ((η ^ 2 : ℝ) : EReal) * w ∈
            (fun w : EReal ↦ ((η ^ 2 : ℝ) : EReal) * w) '' S2 := ⟨w, hw, rfl⟩
        have hmul := mul_le_mul_of_nonneg_left (le_sSup hmem)
          (EReal.coe_nonneg.2 (pow_nonneg (inv_nonneg.2 hη.le) 2))
        have hinv : ((η⁻¹ ^ 2 : ℝ) : EReal) * (((η ^ 2 : ℝ) : EReal) * w) = w := by
          rw [← mul_assoc, ← EReal.coe_mul, show η⁻¹ ^ 2 * η ^ 2 = 1 by field_simp [hη.ne'],
            EReal.coe_one, one_mul]
        exact hinv ▸ hmul
    have hmul2 := mul_le_mul_of_nonneg_left hle_s2 (EReal.coe_nonneg.2 hη2_pos.le)
    have hinv2 : ((η ^ 2 : ℝ) : EReal) *
        (((η⁻¹ ^ 2 : ℝ) : EReal) * sSup ((fun w : EReal ↦ ((η ^ 2 : ℝ) : EReal) * w) '' S2)) =
        sSup ((fun w : EReal ↦ ((η ^ 2 : ℝ) : EReal) * w) '' S2) := by
      rw [← mul_assoc, ← EReal.coe_mul, show η ^ 2 * η⁻¹ ^ 2 = 1 by field_simp [hη.ne'],
        EReal.coe_one, one_mul]
    exact hinv2 ▸ hmul2

private lemma pSmoothPEP_finite_sSup_rescale_L {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    {L η : ℝ} (hL : 0 < L) (hη : 0 < η) (R : ℝ) :
    sSup {v : EReal | ∃ (x g : Option (Fin (N + 1)) → E) (f : Option (Fin (N + 1)) → ℝ),
      IsSmoothPEPFiniteFeasible H (η * L) R x g f ∧
      v = ((f (some (Fin.last N)) - f none : ℝ) : EReal)} =
    (η : EReal) *
      sSup {v : EReal | ∃ (x g : Option (Fin (N + 1)) → E) (f : Option (Fin (N + 1)) → ℝ),
        IsSmoothPEPFiniteFeasible H L R x g f ∧
        v = ((f (some (Fin.last N)) - f none : ℝ) : EReal)} := by
  set S1 : Set EReal :=
    {v : EReal | ∃ (x g : Option (Fin (N + 1)) → E) (f : Option (Fin (N + 1)) → ℝ),
      IsSmoothPEPFiniteFeasible H (η * L) R x g f ∧
      v = ((f (some (Fin.last N)) - f none : ℝ) : EReal)}
  set S2 : Set EReal :=
    {v : EReal | ∃ (x g : Option (Fin (N + 1)) → E) (f : Option (Fin (N + 1)) → ℝ),
      IsSmoothPEPFiniteFeasible H L R x g f ∧
      v = ((f (some (Fin.last N)) - f none : ℝ) : EReal)}
  have hscale_fe : ∀ (x g : Option (Fin (N + 1)) → E) (f : Option (Fin (N + 1)) → ℝ)
      {a L₁ L₂ : ℝ}, 0 < a → 0 < L₁ → a * L₁ = L₂ →
      IsSmoothPEPFiniteFeasible H L₁ R x g f →
      IsSmoothPEPFiniteFeasible H L₂ R x (fun k ↦ a • g k) (fun k ↦ a * f k) := by
    rintro x g f a L₁ L₂ ha hL₁ rfl ⟨hx0, hgStar, htraj, hq⟩
    refine ⟨hx0, by simp [hgStar], fun i ↦ ?_, fun k l ↦ ?_⟩
    · have hii := htraj
      rw [isGMTrajectory_def] at hii
      have hi := hii i
      rw [gmNext_def] at hi ⊢
      have hsum_eq : ∑ j ∈ Finset.Iic i, H i j • (a • g (some j.castSucc)) =
          a • ∑ j ∈ Finset.Iic i, H i j • g (some j.castSucc) := by
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_comm]
      have hscalar : (a * L₁)⁻¹ • (a • ∑ j ∈ Finset.Iic i, H i j • g (some j.castSucc)) =
          L₁⁻¹ • ∑ j ∈ Finset.Iic i, H i j • g (some j.castSucc) := by
        rw [smul_smul, mul_inv_rev, mul_comm L₁⁻¹ a⁻¹, mul_assoc,
          show a⁻¹ * (L₁⁻¹ * a) = L₁⁻¹ by field_simp [ha.ne']]
      calc x (some i.succ)
          = x (some i.castSucc) - L₁⁻¹ • ∑ j ∈ Finset.Iic i, H i j • g (some j.castSucc) := hi
        _ = x (some i.castSucc) -
              (a * L₁)⁻¹ • ∑ j ∈ Finset.Iic i, H i j • (a • g (some j.castSucc)) := by
            rw [hsum_eq, hscalar]
    · rw [qHatFunc_zero]; have hkl := hq k l; rw [qHatFunc_zero] at hkl
      have hnorm : ‖a • g k - a • g l‖ ^ 2 = a ^ 2 * ‖g k - g l‖ ^ 2 := by
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg ha.le, mul_pow]
      have hinn : ⟪a • g k, x l - x k⟫_ℝ = a * ⟪g k, x l - x k⟫_ℝ := real_inner_smul_left _ _ _
      rw [hnorm, hinn]
      have heq : a * f l - a * f k - a * ⟪g k, x l - x k⟫_ℝ -
          1 / (2 * (a * L₁)) * (a ^ 2 * ‖g k - g l‖ ^ 2) =
          a * (f l - f k - ⟪g k, x l - x k⟫_ℝ - 1 / (2 * L₁) * ‖g k - g l‖ ^ 2) := by
        field_simp [ha.ne', hL₁.ne']
      rw [heq]; exact mul_nonneg ha.le hkl
  have h12 : S1 ⊆ (fun w : EReal ↦ (η : EReal) * w) '' S2 := by
    intro v hv; rcases hv with ⟨x, g, f, hFeas, rfl⟩
    refine ⟨((η⁻¹ * (f (some (Fin.last N)) - f none) : ℝ) : EReal),
      ⟨x, fun k ↦ η⁻¹ • g k, fun k ↦ η⁻¹ * f k,
        hscale_fe x g f (inv_pos.2 hη) (mul_pos hη hL) (by field_simp [hη.ne']) hFeas, ?_⟩, ?_⟩
    · congr 1; ring
    · change (η : EReal) * ((η⁻¹ * (f (some (Fin.last N)) - f none) : ℝ) : EReal) = _
      rw [← EReal.coe_mul]; congr 1; field_simp [hη.ne']
  have h21 : ((fun w : EReal ↦ (η : EReal) * w) '' S2) ⊆ S1 := by
    rintro _ ⟨_, ⟨x, g, f, hFeas, rfl⟩, rfl⟩
    refine ⟨x, fun k ↦ η • g k, fun k ↦ η * f k, hscale_fe x g f hη hL rfl hFeas, ?_⟩
    change (η : EReal) * ((f (some (Fin.last N)) - f none : ℝ) : EReal) = _
    rw [← EReal.coe_mul]; congr 1; ring
  have hS1_eq : S1 = (fun w : EReal ↦ (η : EReal) * w) '' S2 := Set.Subset.antisymm h12 h21
  rw [hS1_eq]
  refine le_antisymm (sSup_le ?_) ?_
  · rintro _ ⟨w, hw, rfl⟩; exact mul_le_mul_of_nonneg_left (le_sSup hw) (EReal.coe_nonneg.2 hη.le)
  · have hle_s2 : sSup S2 ≤
        ((η⁻¹ : ℝ) : EReal) * sSup ((fun w : EReal ↦ (η : EReal) * w) '' S2) :=
      sSup_le fun w hw ↦ by
        have hmem : (η : EReal) * w ∈ (fun w : EReal ↦ (η : EReal) * w) '' S2 := ⟨w, hw, rfl⟩
        have hmul := mul_le_mul_of_nonneg_left (le_sSup hmem) (EReal.coe_nonneg.2 (inv_pos.2 hη).le)
        have hinv : ((η⁻¹ : ℝ) : EReal) * ((η : EReal) * w) = w := by
          rw [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hη.ne', EReal.coe_one, one_mul]
        exact hinv ▸ hmul
    have hmul2 := mul_le_mul_of_nonneg_left hle_s2 (EReal.coe_nonneg.2 hη.le)
    have hinv2 : (η : EReal) *
        (((η⁻¹ : ℝ) : EReal) * sSup ((fun w : EReal ↦ (η : EReal) * w) '' S2)) =
        sSup ((fun w : EReal ↦ (η : EReal) * w) '' S2) := by
      rw [← mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ hη.ne', EReal.coe_one, one_mul]
    exact hinv2 ▸ hmul2

private lemma pEpiSmoothPEP_finite_sSup_rescale {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    {L η : ℝ} (hL : 0 < L) (hη : 0 < η) (R : ℝ) :
    sSup {v : EReal | ∃ (x b : Option (Fin (N + 1)) → E) (f t : Option (Fin (N + 1)) → ℝ),
      IsEpiSmoothUnitFeasible H L (η * R) x b f t ∧
      v = ((f (some (Fin.last N)) - f none : ℝ) : EReal)} =
    (η : EReal) *
      sSup {v : EReal | ∃ (x b : Option (Fin (N + 1)) → E) (f t : Option (Fin (N + 1)) → ℝ),
        IsEpiSmoothUnitFeasible H (η * L) R x b f t ∧
        v = ((f (some (Fin.last N)) - f none : ℝ) : EReal)} := by
  set S1 : Set EReal :=
    {v : EReal | ∃ (x b : Option (Fin (N + 1)) → E) (f t : Option (Fin (N + 1)) → ℝ),
      IsEpiSmoothUnitFeasible H L (η * R) x b f t ∧
      v = ((f (some (Fin.last N)) - f none : ℝ) : EReal)}
  set S2 : Set EReal :=
    {v : EReal | ∃ (x b : Option (Fin (N + 1)) → E) (f t : Option (Fin (N + 1)) → ℝ),
      IsEpiSmoothUnitFeasible H (η * L) R x b f t ∧
      v = ((f (some (Fin.last N)) - f none : ℝ) : EReal)}
  have h12 : S1 ⊆ (fun w : EReal ↦ (η : EReal) * w) '' S2 := by
    intro v hv; rcases hv with ⟨x, b, f, t, ⟨hx0, hbStar, hunit, hstep, hineq⟩, rfl⟩
    refine ⟨((η⁻¹ * (f (some (Fin.last N)) - f none) : ℝ) : EReal),
      ⟨fun k ↦ η⁻¹ • x k, b, fun k ↦ η⁻¹ * f k, t, ⟨?_, hbStar, hunit, fun i ↦ ?_, fun k l ↦ ?_⟩,
        by congr 1; ring⟩, ?_⟩
    · rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_pos.2 hη).le]
      calc η⁻¹ * ‖x (some 0) - x none‖ ≤ η⁻¹ * (η * R) :=
            mul_le_mul_of_nonneg_left hx0 (inv_pos.2 hη).le
        _ = R := by field_simp [hη.ne']
    · have hi := hstep i
      have hsub := congrArg (η⁻¹ • ·) hi
      rw [smul_sub, smul_smul, show η⁻¹ * L⁻¹ = (η * L)⁻¹ by rw [mul_inv_rev, mul_comm]] at hsub
      exact hsub
    · have hkl := hineq k l
      have hvec : (η⁻¹ • x l - (1 / (η * L)) • b l) - (η⁻¹ • x k - (1 / (η * L)) • b k) =
          η⁻¹ • ((x l - (1 / L) • b l) - (x k - (1 / L) • b k)) := by
        simp only [smul_sub, smul_smul]
        have heq : η⁻¹ * (1 / L) = 1 / (η * L) := by field_simp [hη.ne', hL.ne']
        rw [heq]
      have hsca : (η⁻¹ * f l - (1 / (η * L)) * t l) - (η⁻¹ * f k - (1 / (η * L)) * t k) =
          η⁻¹ * ((f l - (1 / L) * t l) - (f k - (1 / L) * t k)) := by
        field_simp [hη.ne', hL.ne']
      rw [hvec, hsca, real_inner_smul_right]
      have hfac : η⁻¹ * ⟪b k, (x l - (1 / L) • b l) - (x k - (1 / L) • b k)⟫_ℝ +
          t k * (η⁻¹ * ((f l - (1 / L) * t l) - (f k - (1 / L) * t k))) =
          η⁻¹ * (⟪b k, (x l - (1 / L) • b l) - (x k - (1 / L) • b k)⟫_ℝ +
            t k * ((f l - (1 / L) * t l) - (f k - (1 / L) * t k))) := by ring
      rw [hfac]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.2 hη).le hkl
    · change (η : EReal) * ((η⁻¹ * (f (some (Fin.last N)) - f none) : ℝ) : EReal) = _
      rw [← EReal.coe_mul]; congr 1; field_simp [hη.ne']
  have h21 : ((fun w : EReal ↦ (η : EReal) * w) '' S2) ⊆ S1 := by
    rintro _ ⟨_, ⟨x, b, f, t, ⟨hx0, hbStar, hunit, hstep, hineq⟩, rfl⟩, rfl⟩
    refine ⟨fun k ↦ η • x k, b, fun k ↦ η * f k, t, ⟨?_, hbStar, hunit, fun i ↦ ?_, fun k l ↦ ?_⟩,
      ?_⟩
    · rw [← smul_sub, norm_smul, Real.norm_of_nonneg hη.le]
      exact mul_le_mul_of_nonneg_left hx0 hη.le
    · have hi := hstep i
      have hsub := congrArg (η • ·) hi
      rw [smul_sub, smul_smul] at hsub
      have heq : η * (η * L)⁻¹ = L⁻¹ := by field_simp [hη.ne', hL.ne']
      rwa [heq] at hsub
    · have hkl := hineq k l
      have hvec : (η • x l - (1 / L) • b l) - (η • x k - (1 / L) • b k) =
          η • ((x l - (1 / (η * L)) • b l) - (x k - (1 / (η * L)) • b k)) := by
        simp only [smul_sub, smul_smul]
        have heq : η * (1 / (η * L)) = 1 / L := by field_simp [hη.ne', hL.ne']
        rw [heq]
      have hsca : (η * f l - (1 / L) * t l) - (η * f k - (1 / L) * t k) =
          η * ((f l - (1 / (η * L)) * t l) - (f k - (1 / (η * L)) * t k)) := by
        field_simp [hη.ne', hL.ne']
      rw [hvec, hsca, real_inner_smul_right]
      have hfac : η * ⟪b k, (x l - (1 / (η * L)) • b l) - (x k - (1 / (η * L)) • b k)⟫_ℝ +
          t k * (η * ((f l - (1 / (η * L)) * t l) - (f k - (1 / (η * L)) * t k))) =
          η * (⟪b k, (x l - (1 / (η * L)) • b l) - (x k - (1 / (η * L)) • b k)⟫_ℝ +
            t k * ((f l - (1 / (η * L)) * t l) - (f k - (1 / (η * L)) * t k))) := by ring
      rw [hfac]
      exact mul_nonpos_of_nonneg_of_nonpos hη.le hkl
    · change (η : EReal) * ((f (some (Fin.last N)) - f none : ℝ) : EReal) = _
      rw [← EReal.coe_mul]; congr 1; ring
  have hS1_eq : S1 = (fun w : EReal ↦ (η : EReal) * w) '' S2 := Set.Subset.antisymm h12 h21
  rw [hS1_eq]
  refine le_antisymm (sSup_le ?_) ?_
  · rintro _ ⟨w, hw, rfl⟩; exact mul_le_mul_of_nonneg_left (le_sSup hw) (EReal.coe_nonneg.2 hη.le)
  · have hle_s2 : sSup S2 ≤
        ((η⁻¹ : ℝ) : EReal) * sSup ((fun w : EReal ↦ (η : EReal) * w) '' S2) :=
      sSup_le fun w hw ↦ by
        have hmem : (η : EReal) * w ∈ (fun w : EReal ↦ (η : EReal) * w) '' S2 := ⟨w, hw, rfl⟩
        have hmul := mul_le_mul_of_nonneg_left (le_sSup hmem) (EReal.coe_nonneg.2 (inv_pos.2 hη).le)
        have hinv : ((η⁻¹ : ℝ) : EReal) * ((η : EReal) * w) = w := by
          rw [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hη.ne', EReal.coe_one, one_mul]
        exact hinv ▸ hmul
    have hmul2 := mul_le_mul_of_nonneg_left hle_s2 (EReal.coe_nonneg.2 hη.le)
    have hinv2 : (η : EReal) *
        (((η⁻¹ : ℝ) : EReal) * sSup ((fun w : EReal ↦ (η : EReal) * w) '' S2)) =
        sSup ((fun w : EReal ↦ (η : EReal) * w) '' S2) := by
      rw [← mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ hη.ne', EReal.coe_one, one_mul]
    exact hinv2 ▸ hmul2

/-- **Radius rescaling of smooth PEP (`Lem:PEP-rescaling`, `EpiSmooth.tex:68`)**:
for `0 < L`, `0 < η`, `p_S(L, η * R) = η^2 * p_S(L, R)`. -/
theorem pSmoothPEP_rescale_R [CompleteSpace E] {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    {L η : ℝ} (hL : 0 < L) (hη : 0 < η) (R : ℝ) :
    pSmoothPEP E N H L (η * R) = ((η ^ 2 : ℝ) : EReal) * pSmoothPEP E N H L R := by
  rw [pSmoothPEP_eq_finite H hL (η * R), pSmoothPEP_eq_finite H hL R]
  exact pSmoothPEP_finite_sSup_rescale_R H hη R

/-- **Smoothness rescaling of smooth PEP (`Lem:PEP-rescaling`, `EpiSmooth.tex:69`)**:
for `0 < L`, `0 < η`, `p_S(η * L, R) = η * p_S(L, R)`. -/
theorem pSmoothPEP_rescale_L [CompleteSpace E] {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    {L η : ℝ} (hL : 0 < L) (hη : 0 < η) (R : ℝ) :
    pSmoothPEP E N H (η * L) R = (η : EReal) * pSmoothPEP E N H L R := by
  rw [pSmoothPEP_eq_finite H (mul_pos hη hL) R, pSmoothPEP_eq_finite H hL R]
  exact pSmoothPEP_finite_sSup_rescale_L H hL hη R

/-- **Epismooth PEP rescaling (`Lem:PEP-rescaling`, `EpiSmooth.tex:71`)**:
for `0 < L`, `0 < η`, `p_ES(L, η * R) = η * p_ES(η * L, R)`. -/
theorem pEpiSmoothPEP_rescale {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    {L η : ℝ} (hL : 0 < L) (hη : 0 < η) (R : ℝ) :
    pEpiSmoothPEP E N H L (η * R) = (η : EReal) * pEpiSmoothPEP E N H (η * L) R := by
  rw [pEpiSmoothPEP_eq_finite_unit H hL (η * R),
    pEpiSmoothPEP_eq_finite_unit H (mul_pos hη hL) R]
  exact pEpiSmoothPEP_finite_sSup_rescale H hL hη R

end PEPRescaling

end Papers.arxiv_2410_14811
