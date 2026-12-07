module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ion Necoara, "Higher-order tensor methods
   for minimizing difference of convex functions", arXiv:2401.05063,
   https://arxiv.org/abs/2401.05063. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.HighOrder.Taylor
public import PaperLib.Optimization.VariationalAnalysis.LimitingSubdiff
public import PaperLib.Optimization.VariationalAnalysis.LojasiewiczExponent
public import TauCeti.Analysis.Convex.Hessian

import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# DC Objective, Higher-Order Surrogate Model, and Subproblem Reformulations

Formalization of Sections 1 and 3 of Ion Necoara, *"Higher-order tensor methods for minimizing
difference of convex functions"* (`arXiv:2401.05063v1`):

1. **DC Objective and Stationarity** (Eqs. (1)–(2)): `dcObj`,
   effective domain and finiteness lemmas, `IsStationaryPoint`, Fermat optimality, and
   `C¹`/subdifferential stationarity characterizations.
2. **Standing Assumptions**: `Assumption1` and boundedness below
   (`Assumption1.exists_lowerBound`).
3. **Surrogate Model and Algorithm HO-DC** (Eqs. (11)–(13)):
   `hoDcSmoothModel`, `hoDcModel`, two-term majorization (`sub_add_dcObj_le_hoDcModel`,
   `dcObj_le_hoDcModel`), `C¹` regularity and uncurried derivative continuity, fixed-point
   stationarity equivalence (`isStationaryPoint_hoDcModel_self_iff`), and `IsHODCSequence`.

## Main declarations

- `dcObj`, `IsStationaryPoint`, `isStationaryPoint_dcObj_iff`,
  `isStationaryPoint_dcObj_iff_gradient`, `isStationaryPoint_dcObj_iff_subdifferential`,
  `isStationaryPoint_of_isLocalMin`.
- `Assumption1`, `Assumption1.exists_lowerBound`.
- `hoDcSmoothModel`, `hoDcModel`, `hoDcModel_self`, `sub_add_dcObj_le_hoDcModel`,
  `dcObj_le_hoDcModel`, `hasFDerivAt_hoDcSmoothModel`, `fderiv_hoDcSmoothModel_self`,
  `contDiff_hoDcSmoothModel`, `continuous_fderiv_hoDcSmoothModel_uncurry`,
  `isStationaryPoint_hoDcModel_self_iff`, `IsHODCSequence`, `IsHODCSequence.psi_ne_top`,
  `fderiv_sub_fderiv_hoDcSmoothModel_mem_limitingSubdiff_dcObj`,
  `IsHODCSequence.nonempty_limitingSubdiff_dcObj_succ`.

## Source correspondence

`higherorderDC_0.tex` (`arXiv:2401.05063v1`):
- Section 1 (Eqs. (1)–(2)): `dcObj`, `IsStationaryPoint`.
- Section 3 (Assumption 3.1, Eqs. (11)–(13)):
  `Assumption1`, `hoDcSmoothModel`, `hoDcModel`, `IsHODCSequence`.

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped Topology RealInnerProductSpace Gradient

namespace Papers.arxiv_2401_05063

private lemma ereal_coe_add_ne_bot (a : ℝ) (b : EReal) : (a : EReal) + b ≠ ⊥ ↔ b ≠ ⊥ := by
  induction b with
  | bot => simp
  | top => simp
  | coe r => rw [← EReal.coe_add]; simp [EReal.coe_ne_bot]

private lemma ereal_coe_add_ne_top (a : ℝ) (b : EReal) : (a : EReal) + b ≠ ⊤ ↔ b ≠ ⊤ := by
  induction b with
  | bot => simp
  | top => simp
  | coe r => rw [← EReal.coe_add]; simp [EReal.coe_ne_top]

/-! ### Section 1: DC Objective and Stationarity -/

section DCProblem

variable {E : Type*}

/-- The composite difference-of-convex objective `F(x) = f(x) - g(x) + ψ(x)` in `EReal`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def dcObj (f : E → ℝ) (ψ : E → EReal) (g : E → ℝ) (x : E) : EReal :=
  ((f x - g x : ℝ) : EReal) + ψ x

/-- Definitional unfolding of `dcObj`. -/
theorem dcObj_def (f : E → ℝ) (ψ : E → EReal) (g : E → ℝ) (x : E) :
    dcObj f ψ g x = ((f x - g x : ℝ) : EReal) + ψ x := rfl

/-- When `ψ x ≠ ⊥`, the DC objective `dcObj f ψ g x` never takes the value `⊥`. -/
theorem dcObj_ne_bot {f : E → ℝ} {ψ : E → EReal} {g : E → ℝ} {x : E} (hψ : ψ x ≠ ⊥) :
    dcObj f ψ g x ≠ ⊥ :=
  (ereal_coe_add_ne_bot (f x - g x) (ψ x)).mpr hψ

/-- The DC objective `dcObj f ψ g x` is not `⊤` if and only if `ψ x ≠ ⊤`. -/
@[simp, grind =]
theorem dcObj_ne_top_iff (f : E → ℝ) (ψ : E → EReal) (g : E → ℝ) (x : E) :
    dcObj f ψ g x ≠ ⊤ ↔ ψ x ≠ ⊤ :=
  ereal_coe_add_ne_top (f x - g x) (ψ x)

/-- The effective domain of `dcObj f ψ g` coincides with the effective domain of `ψ`. -/
theorem effectiveDomain_dcObj_eq (f : E → ℝ) (ψ : E → EReal) (g : E → ℝ) :
    {x : E | dcObj f ψ g x ≠ ⊤} = {x : E | ψ x ≠ ⊤} := by
  ext x
  exact dcObj_ne_top_iff f ψ g x

/-- Real representative identity `(dcObj f ψ g x).toReal = f x - g x + (ψ x).toReal` where `ψ x`
is finite. -/
theorem toReal_dcObj {f : E → ℝ} {ψ : E → EReal} {g : E → ℝ} {x : E}
    (hbot : ψ x ≠ ⊥) (htop : ψ x ≠ ⊤) :
    (dcObj f ψ g x).toReal = f x - g x + (ψ x).toReal := by
  conv_lhs => rw [dcObj_def, ← EReal.coe_toReal htop hbot, ← EReal.coe_add, EReal.toReal_coe]

section StationarySeminormed

variable [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- A point `x` is a limiting-subdifferential stationary point of `φ : E → EReal` if
`0 ∈ ∂φ(x)`. -/
@[expose, nolint defsWithUnderscore] def IsStationaryPoint (φ : E → EReal) (x : E) : Prop :=
  (0 : E →L[ℝ] ℝ) ∈ VariationalAnalysis.limitingSubdiff φ x

/-- Definitional unfolding of `IsStationaryPoint`. -/
theorem isStationaryPoint_def (φ : E → EReal) (x : E) :
    IsStationaryPoint φ x = ((0 : E →L[ℝ] ℝ) ∈ VariationalAnalysis.limitingSubdiff φ x) := rfl

/-- Membership characterization of `IsStationaryPoint`. -/
@[simp, grind =]
theorem isStationaryPoint_iff (φ : E → EReal) (x : E) :
    IsStationaryPoint φ x ↔ (0 : E →L[ℝ] ℝ) ∈ VariationalAnalysis.limitingSubdiff φ x := Iff.rfl

/-- Fermat's rule: any local minimizer of `φ` at which `φ` is finite is a stationary point. -/
theorem isStationaryPoint_of_isLocalMin {φ : E → EReal} {x : E}
    (hbot : φ x ≠ ⊥) (htop : φ x ≠ ⊤) (hmin : IsLocalMin φ x) : IsStationaryPoint φ x :=
  VariationalAnalysis.zero_mem_limitingSubdiff_of_isLocalMin hbot htop hmin

/-- Any local minimizer of `dcObj f ψ g` in `dom ψ` with `ψ x ≠ ⊥` is a stationary point. -/
theorem isStationaryPoint_dcObj_of_isLocalMin {f g : E → ℝ} {ψ : E → EReal} {x : E}
    (hbot : ψ x ≠ ⊥) (htop : ψ x ≠ ⊤) (hmin : IsLocalMin (dcObj f ψ g) x) :
    IsStationaryPoint (dcObj f ψ g) x :=
  isStationaryPoint_of_isLocalMin (dcObj_ne_bot hbot)
    ((dcObj_ne_top_iff f ψ g x).mpr htop) hmin

end StationarySeminormed

/-- Smooth-plus-nonsmooth stationarity equivalence for `dcObj` when `f` and `g` are `C¹` at `x`:
`0 ∈ ∂(f - g + ψ)(x)` iff `-(Df(x) - Dg(x)) ∈ ∂ψ(x)`. -/
theorem isStationaryPoint_dcObj_iff [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {ψ : E → EReal} {x : E}
    (hf : ContDiffAt ℝ 1 f x) (hg : ContDiffAt ℝ 1 g x) :
    IsStationaryPoint (dcObj f ψ g) x ↔
      -(fderiv ℝ f x - fderiv ℝ g x) ∈ VariationalAnalysis.limitingSubdiff ψ x := by
  have hfun : dcObj f ψ g = fun y ↦ ψ y + ((f y - g y : ℝ) : EReal) :=
    funext fun y ↦ by rw [dcObj_def, add_comm]
  have hsub_fd : fderiv ℝ (fun y ↦ f y - g y) x = fderiv ℝ f x - fderiv ℝ g x :=
    ((hf.differentiableAt one_ne_zero).hasFDerivAt.sub
      (hg.differentiableAt one_ne_zero).hasFDerivAt).fderiv
  rw [isStationaryPoint_iff, hfun,
    VariationalAnalysis.mem_limitingSubdiff_add_coe_iff_of_contDiffAt (hf.sub hg),
    zero_sub, hsub_fd]

section StationaryHilbert

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Gradient stationarity equivalence for `dcObj` on a real Hilbert space when `f` and `g` are
`C¹` at `x`. -/
theorem isStationaryPoint_dcObj_iff_gradient {f g : E → ℝ} {ψ : E → EReal} {x : E}
    (hf : ContDiffAt ℝ 1 f x) (hg : ContDiffAt ℝ 1 g x) :
    IsStationaryPoint (dcObj f ψ g) x ↔
      InnerProductSpace.toDual ℝ E (-(∇ f x - ∇ g x)) ∈
        VariationalAnalysis.limitingSubdiff ψ x := by
  rw [isStationaryPoint_dcObj_iff hf hg, map_neg, map_sub, toDual_gradient, toDual_gradient]

/-- Convex-subdifferential stationarity equivalence for `dcObj` on a real Hilbert space when
`ψ` has convex epigraph and `f`, `g` are `C¹` at `x`. -/
theorem isStationaryPoint_dcObj_iff_subdifferential {f g : E → ℝ} {ψ : E → EReal} {x : E}
    (hf : ContDiffAt ℝ 1 f x) (hg : ContDiffAt ℝ 1 g x)
    (hψ : Convex ℝ {z : E × ℝ | ψ z.1 ≤ (z.2 : EReal)}) :
    IsStationaryPoint (dcObj f ψ g) x ↔
      -(∇ f x - ∇ g x) ∈ TauCeti.subdifferential (innerₗ E) ψ x := by
  rw [isStationaryPoint_dcObj_iff_gradient hf hg,
    VariationalAnalysis.toDual_mem_limitingSubdiff_iff_mem_subdifferential hψ]

end StationaryHilbert

end DCProblem

/-! ### Section 2: Standing Assumptions (`Assumption1`) -/

section Assumptions

/-- Standing assumptions for the higher-order DC algorithm: orders `1 ≤ p, q`, global `C^p` /
`C^q` convex smooth components `f, g` with `L_p` / `L_q`-Lipschitz `p`-th / `q`-th directional
derivatives, proper lower semicontinuous convex `ψ` with closed effective domain, and existence of
a global minimizer of `dcObj f ψ g`. -/
structure Assumption1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (ψ : E → EReal) (g : E → ℝ) (p q : ℕ) (L_p L_q : ℝ) : Prop where
  /-- Order `p` of the Taylor model for `f` satisfies `1 ≤ p`. -/
  hp : 1 ≤ p
  /-- Order `q` of the Taylor model for `g` satisfies `1 ≤ q`. -/
  hq : 1 ≤ q
  /-- Smooth component `f` is `C^p`. -/
  hf_contDiff : ContDiff ℝ p f
  /-- Smooth component `f` is convex on `Set.univ`. -/
  hf_convex : ConvexOn ℝ Set.univ f
  /-- `p`-th directional derivative of `f` is `L_p`-Lipschitz. -/
  hf_lip : Optimization.HasLipschitzIteratedDeriv f p L_p
  /-- Smooth component `g` is `C^q`. -/
  hg_contDiff : ContDiff ℝ q g
  /-- Smooth component `g` is convex on `Set.univ`. -/
  hg_convex : ConvexOn ℝ Set.univ g
  /-- `q`-th directional derivative of `g` is `L_q`-Lipschitz. -/
  hg_lip : Optimization.HasLipschitzIteratedDeriv g q L_q
  /-- Nonsmooth convex term `ψ` never takes the value `⊥`. -/
  hψ_ne_bot : ∀ x, ψ x ≠ ⊥
  /-- Nonsmooth convex term `ψ` is lower semicontinuous. -/
  hψ_lsc : LowerSemicontinuous ψ
  /-- Nonsmooth convex term `ψ` has a convex real epigraph. -/
  hψ_convex : Convex ℝ {z : E × ℝ | ψ z.1 ≤ (z.2 : EReal)}
  /-- Effective domain `{x | ψ x ≠ ⊤}` is closed. -/
  hψ_dom_closed : IsClosed {x : E | ψ x ≠ ⊤}
  /-- Existence of a global minimizer `x_opt` of `dcObj f ψ g` in `dom ψ`. -/
  h_sol : ∃ x_opt : E, ψ x_opt ≠ ⊤ ∧ ∀ y : E, dcObj f ψ g x_opt ≤ dcObj f ψ g y

/-- Under `Assumption1`, `dcObj f ψ g` is bounded below on `dom ψ` by a finite real constant
`F_star`. -/
theorem Assumption1.exists_lowerBound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {ψ : E → EReal} {g : E → ℝ} {p q : ℕ} {L_p L_q : ℝ}
    (h : Assumption1 f ψ g p q L_p L_q) :
    ∃ F_star : ℝ, ∀ y : E, ψ y ≠ ⊤ → F_star ≤ (dcObj f ψ g y).toReal := by
  obtain ⟨x_opt, _, hx_min⟩ := h.h_sol
  refine ⟨(dcObj f ψ g x_opt).toReal, fun y hy ↦ ?_⟩
  exact EReal.toReal_le_toReal (hx_min y) (dcObj_ne_bot (h.hψ_ne_bot x_opt))
    ((dcObj_ne_top_iff f ψ g y).mpr hy)

end Assumptions

/-! ### Section 3: Surrogate Model `m_p^q(y; x)` and Algorithm HO-DC -/

section SurrogateModel

variable {E : Type*} [NormedAddCommGroup E]

section SurrogateBase

variable [NormedSpace ℝ E]

/-- Smooth part `T_{p,q}(y; x)` of the higher-order DC surrogate model:
`T_p^f(y; x) + M_p / (p + 1)! * ‖y - x‖^(p + 1) - T_q^g(y; x) + M_q / (q + 1)! * ‖y - x‖^(q + 1)`.
-/
@[expose, nolint defsWithUnderscore]
noncomputable def hoDcSmoothModel (f g : E → ℝ) (p q : ℕ) (M_p M_q : ℝ) (x y : E) : ℝ :=
  Optimization.highOrderTaylorPoly f p x y +
    (M_p / ((p + 1).factorial : ℝ)) * ‖y - x‖ ^ (p + 1) -
  Optimization.highOrderTaylorPoly g q x y +
    (M_q / ((q + 1).factorial : ℝ)) * ‖y - x‖ ^ (q + 1)

/-- Definitional unfolding of `hoDcSmoothModel`. -/
theorem hoDcSmoothModel_def (f g : E → ℝ) (p q : ℕ) (M_p M_q : ℝ) (x y : E) :
    hoDcSmoothModel f g p q M_p M_q x y =
      Optimization.highOrderTaylorPoly f p x y +
        (M_p / ((p + 1).factorial : ℝ)) * ‖y - x‖ ^ (p + 1) -
      Optimization.highOrderTaylorPoly g q x y +
        (M_q / ((q + 1).factorial : ℝ)) * ‖y - x‖ ^ (q + 1) := rfl

/-- At the anchor point `y = x`, `hoDcSmoothModel` agrees with `f x - g x`. -/
@[simp, grind =]
theorem hoDcSmoothModel_self (f g : E → ℝ) (p q : ℕ) (M_p M_q : ℝ) (x : E) :
    hoDcSmoothModel f g p q M_p M_q x x = f x - g x := by
  simp [hoDcSmoothModel_def]

/-- Extended-real higher-order DC surrogate model `m_p^q(y; x) = T_{p,q}(y; x) + ψ(y)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def hoDcModel (f : E → ℝ) (ψ : E → EReal) (g : E → ℝ)
    (p q : ℕ) (M_p M_q : ℝ) (x y : E) : EReal :=
  ((hoDcSmoothModel f g p q M_p M_q x y : ℝ) : EReal) + ψ y

/-- Definitional unfolding of `hoDcModel`. -/
theorem hoDcModel_def (f : E → ℝ) (ψ : E → EReal) (g : E → ℝ)
    (p q : ℕ) (M_p M_q : ℝ) (x y : E) :
    hoDcModel f ψ g p q M_p M_q x y =
      ((hoDcSmoothModel f g p q M_p M_q x y : ℝ) : EReal) + ψ y := rfl

/-- `hoDcModel` avoids `⊥` iff `ψ` does at `y`. -/
@[simp, grind =]
theorem hoDcModel_ne_bot_iff (f : E → ℝ) (ψ : E → EReal) (g : E → ℝ)
    (p q : ℕ) (M_p M_q : ℝ) (x y : E) :
    hoDcModel f ψ g p q M_p M_q x y ≠ ⊥ ↔ ψ y ≠ ⊥ :=
  ereal_coe_add_ne_bot (hoDcSmoothModel f g p q M_p M_q x y) (ψ y)

/-- `hoDcModel` avoids `⊤` iff `ψ` does at `y`. -/
@[simp, grind =]
theorem hoDcModel_ne_top_iff (f : E → ℝ) (ψ : E → EReal) (g : E → ℝ)
    (p q : ℕ) (M_p M_q : ℝ) (x y : E) :
    hoDcModel f ψ g p q M_p M_q x y ≠ ⊤ ↔ ψ y ≠ ⊤ :=
  ereal_coe_add_ne_top (hoDcSmoothModel f g p q M_p M_q x y) (ψ y)

/-- At `y = x`, the surrogate model equals the DC objective: `m_p^q(x; x) = F(x)`. -/
@[simp, grind =]
theorem hoDcModel_self (f : E → ℝ) (ψ : E → EReal) (g : E → ℝ)
    (p q : ℕ) (M_p M_q : ℝ) (x : E) :
    hoDcModel f ψ g p q M_p M_q x x = dcObj f ψ g x := by
  rw [hoDcModel_def, hoDcSmoothModel_self, dcObj_def]

/-- Sharp two-term Taylor majorization inequality for `hoDcModel`:
`((M_p - L_p)/(p+1)! * ‖y - x‖^(p+1) + (M_q - L_q)/(q+1)! * ‖y - x‖^(q+1)) + F(y) ≤ m_p^q(y; x)`.
-/
theorem sub_add_dcObj_le_hoDcModel {f g : E → ℝ} {ψ : E → EReal} {p q : ℕ} {L_p L_q M_p M_q : ℝ}
    (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hf_cd : ContDiff ℝ p f) (hg_cd : ContDiff ℝ q g)
    (hf_lip : Optimization.HasLipschitzIteratedDeriv f p L_p)
    (hg_lip : Optimization.HasLipschitzIteratedDeriv g q L_q) (x y : E) :
    ((((M_p - L_p) / ((p + 1).factorial : ℝ)) * ‖y - x‖ ^ (p + 1) +
        ((M_q - L_q) / ((q + 1).factorial : ℝ)) * ‖y - x‖ ^ (q + 1) : ℝ) : EReal) +
        dcObj f ψ g y ≤
      hoDcModel f ψ g p q M_p M_q x y := by
  have hf_b := (abs_le.mp (hf_lip.abs_sub_highOrderTaylorPoly_le hp hf_cd x y)).2
  have hg_b := (abs_le.mp (hg_lip.abs_sub_highOrderTaylorPoly_le hq hg_cd x y)).1
  have hreal :
      (((M_p - L_p) / ((p + 1).factorial : ℝ)) * ‖y - x‖ ^ (p + 1) +
        ((M_q - L_q) / ((q + 1).factorial : ℝ)) * ‖y - x‖ ^ (q + 1)) + (f y - g y) ≤
      hoDcSmoothModel f g p q M_p M_q x y := by
    rw [hoDcSmoothModel_def]
    linarith [show (M_p - L_p) / ((p + 1).factorial : ℝ) * ‖y - x‖ ^ (p + 1) =
        M_p / ((p + 1).factorial : ℝ) * ‖y - x‖ ^ (p + 1) -
        L_p / ((p + 1).factorial : ℝ) * ‖y - x‖ ^ (p + 1) by ring,
      show (M_q - L_q) / ((q + 1).factorial : ℝ) * ‖y - x‖ ^ (q + 1) =
        M_q / ((q + 1).factorial : ℝ) * ‖y - x‖ ^ (q + 1) -
        L_q / ((q + 1).factorial : ℝ) * ‖y - x‖ ^ (q + 1) by ring]
  rw [dcObj_def, hoDcModel_def, ← add_assoc, ← EReal.coe_add]
  exact add_le_add (EReal.coe_le_coe_iff.mpr hreal) le_rfl

/-- Global upper majorant property `F(y) ≤ m_p^q(y; x)` whenever `L_p ≤ M_p` and `L_q ≤ M_q`. -/
theorem dcObj_le_hoDcModel {f g : E → ℝ} {ψ : E → EReal} {p q : ℕ} {L_p L_q M_p M_q : ℝ}
    (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hf_cd : ContDiff ℝ p f) (hg_cd : ContDiff ℝ q g)
    (hf_lip : Optimization.HasLipschitzIteratedDeriv f p L_p)
    (hg_lip : Optimization.HasLipschitzIteratedDeriv g q L_q)
    (hMp : L_p ≤ M_p) (hMq : L_q ≤ M_q) (x y : E) :
    dcObj f ψ g y ≤ hoDcModel f ψ g p q M_p M_q x y := by
  have hnonneg :
      (0 : ℝ) ≤ ((M_p - L_p) / ((p + 1).factorial : ℝ)) * ‖y - x‖ ^ (p + 1) +
        ((M_q - L_q) / ((q + 1).factorial : ℝ)) * ‖y - x‖ ^ (q + 1) := by
    have h1 : 0 ≤ M_p - L_p := sub_nonneg.mpr hMp
    have h2 : 0 ≤ M_q - L_q := sub_nonneg.mpr hMq
    positivity
  calc dcObj f ψ g y = (0 : EReal) + dcObj f ψ g y := (zero_add _).symm
    _ ≤ _ := add_le_add (EReal.coe_le_coe_iff.mpr hnonneg) le_rfl
    _ ≤ hoDcModel f ψ g p q M_p M_q x y :=
      sub_add_dcObj_le_hoDcModel hp hq hf_cd hg_cd hf_lip hg_lip x y

/-- A sequence `x : ℕ → E` generated by Algorithm HO-DC (Eqs. (12)–(13)):
`x 0 ∈ dom ψ`, each `x (k + 1)` is a stationary point of `m_p^q(·; x k)`, and each step satisfies
the descent condition `m_p^q(x (k + 1); x k) ≤ F(x k)`. -/
@[expose, nolint defsWithUnderscore]
def IsHODCSequence (f : E → ℝ) (ψ : E → EReal) (g : E → ℝ)
    (p q : ℕ) (M_p M_q : ℝ) (x : ℕ → E) : Prop :=
  ψ (x 0) ≠ ⊤ ∧
    (∀ k, IsStationaryPoint (hoDcModel f ψ g p q M_p M_q (x k)) (x (k + 1))) ∧
    (∀ k, hoDcModel f ψ g p q M_p M_q (x k) (x (k + 1)) ≤ dcObj f ψ g (x k))

/-- Definitional unfolding of `IsHODCSequence`. -/
theorem isHODCSequence_def (f : E → ℝ) (ψ : E → EReal) (g : E → ℝ)
    (p q : ℕ) (M_p M_q : ℝ) (x : ℕ → E) :
    IsHODCSequence f ψ g p q M_p M_q x =
      (ψ (x 0) ≠ ⊤ ∧
        (∀ k, IsStationaryPoint (hoDcModel f ψ g p q M_p M_q (x k)) (x (k + 1))) ∧
        (∀ k, hoDcModel f ψ g p q M_p M_q (x k) (x (k + 1)) ≤ dcObj f ψ g (x k))) := rfl

/-- Membership equivalence for `IsHODCSequence`. -/
@[simp, grind =]
theorem isHODCSequence_iff (f : E → ℝ) (ψ : E → EReal) (g : E → ℝ)
    (p q : ℕ) (M_p M_q : ℝ) (x : ℕ → E) :
    IsHODCSequence f ψ g p q M_p M_q x ↔
      ψ (x 0) ≠ ⊤ ∧
        (∀ k, IsStationaryPoint (hoDcModel f ψ g p q M_p M_q (x k)) (x (k + 1))) ∧
        (∀ k, hoDcModel f ψ g p q M_p M_q (x k) (x (k + 1)) ≤ dcObj f ψ g (x k)) := Iff.rfl

/-- Every iterate of an HO-DC sequence lies in the effective domain of `ψ`. -/
theorem IsHODCSequence.psi_ne_top {f : E → ℝ} {ψ : E → EReal} {g : E → ℝ}
    {p q : ℕ} {M_p M_q : ℝ} {x : ℕ → E}
    (hx : IsHODCSequence f ψ g p q M_p M_q x) (k : ℕ) : ψ (x k) ≠ ⊤ := by
  cases k with
  | zero => exact hx.1
  | succ k =>
    exact (hoDcModel_ne_top_iff f ψ g p q M_p M_q (x k) (x (k + 1))).mp
      (VariationalAnalysis.ne_top_of_mem_limitingSubdiff (hx.2.1 k))

private lemma fderiv_highOrderTaylorPoly_self {f : E → ℝ} {p : ℕ} (hp : 1 ≤ p) {x : E}
    (hf : ContDiffAt ℝ p f x) :
    fderiv ℝ (fun y ↦ Optimization.highOrderTaylorPoly f p x y) x = fderiv ℝ f x := by
  rw [(Optimization.hasFDerivAt_highOrderTaylorPoly hf x).fderiv]
  ext u
  rw [sum_apply, Finset.sum_eq_single 0]
  · simp [iteratedFDeriv_one_apply]
  · intro j _ hj0
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
    simp only [smul_apply, smul_eq_mul, ContinuousMultilinearMap.toContinuousLinearMap_apply]
    have hne : (1 : Fin (k + 2)) ≠ 0 :=
      Fin.ne_of_val_ne (by simp [Nat.mod_eq_of_lt (by omega : 1 < k + 2)])
    have hzero : Function.update (fun _ : Fin (k + 2) ↦ x - x) 0 u 1 = 0 := by
      rw [Function.update_of_ne hne, sub_self]
    rw [(iteratedFDeriv ℝ (k + 2) f x).map_coord_zero (1 : Fin (k + 2)) hzero, mul_zero]
  · intro h0
    exact False.elim (h0 (Finset.mem_range.mpr hp))

private lemma contDiff_highOrderTaylorPoly (f : E → ℝ) (p : ℕ) (x : E) (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun y ↦ Optimization.highOrderTaylorPoly f p x y) := by
  simp_rw [Optimization.highOrderTaylorPoly_def, Optimization.iteratedDirectionalDeriv_def]
  refine contDiff_const.add (ContDiff.sum fun i _ ↦ contDiff_const.mul ?_)
  exact (ContinuousMultilinearMap.contDiff (iteratedFDeriv ℝ i f x)).comp
    (contDiff_pi.mpr fun _ ↦ contDiff_id.sub contDiff_const)

private lemma continuous_taylorFDeriv_uncurry {f : E → ℝ} {p : ℕ} (hf : ContDiff ℝ p f) :
    Continuous (fun z : E × E ↦ fderiv ℝ (Optimization.highOrderTaylorPoly f p z.2) z.1) := by
  have heq : (fun z : E × E ↦ fderiv ℝ (Optimization.highOrderTaylorPoly f p z.2) z.1) =
      fun z : E × E ↦ ∑ j ∈ Finset.range p, (1 / (j.factorial : ℝ)) •
        (continuousMultilinearCurryRightEquiv' ℝ j E ℝ
          (iteratedFDeriv ℝ (j + 1) f z.2)) (fun _ : Fin j ↦ z.1 - z.2) := by
    ext ⟨y, x⟩ u
    rw [(Optimization.hasFDerivAt_highOrderTaylorPoly hf.contDiffAt y).fderiv,
      sum_apply, sum_apply]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [smul_apply, smul_eq_mul, ContinuousMultilinearMap.toContinuousLinearMap_apply,
      continuousMultilinearCurryRightEquiv_apply']
    congr 1
    let σ : Equiv.Perm (Fin (j + 1)) := Equiv.swap 0 (Fin.last j)
    have hperm : Function.update (fun _ : Fin (j + 1) ↦ y - x) 0 u =
        Fin.snoc (fun _ : Fin j ↦ y - x) u ∘ σ := by
      ext k
      simp only [Function.comp_apply, σ]
      by_cases hj0 : j = 0
      · subst hj0
        have hk : k = 0 := Fin.fin_one_eq_zero k
        subst hk
        simp [Fin.snoc]
      · by_cases hk0 : k = 0
        · subst hk0
          simp [Equiv.swap_apply_left, Fin.snoc]
        · rw [Function.update_of_ne hk0]
          by_cases hkl : k = Fin.last j
          · subst hkl
            rw [Equiv.swap_apply_right]
            simp [Fin.snoc, Nat.pos_of_ne_zero hj0]
          · rw [Equiv.swap_apply_of_ne_of_ne hk0 hkl]
            have hlt : k.val < j :=
              Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp k.isLt) (fun h ↦ hkl (Fin.ext h))
            simp [Fin.snoc, hlt]
    rw [hperm]
    exact Optimization.iteratedFDeriv_perm_eq
      (hf.contDiffAt.of_le (by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hj))) σ _
  rw [heq]
  refine continuous_finsetSum (Finset.range p) fun j hj ↦ ?_
  have hjp : ((j + 1 : ℕ) : WithTop ℕ∞) ≤ p := by
    exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hj)
  have hcd_it : Continuous (fun z : E × E ↦
      continuousMultilinearCurryRightEquiv' ℝ j E ℝ (iteratedFDeriv ℝ (j + 1) f z.2)) :=
    (continuousMultilinearCurryRightEquiv' ℝ j E ℝ).continuous.comp
      ((hf.continuous_iteratedFDeriv hjp).comp continuous_snd)
  exact (continuous_eval.comp
    (hcd_it.prodMk (continuous_pi fun _ ↦ continuous_fst.sub continuous_snd))).const_smul
    (1 / (j.factorial : ℝ))

end SurrogateBase

section SmoothSurrogate

variable [InnerProductSpace ℝ E]

private lemma hasFDerivAt_regPow {p : ℕ} (hp : 1 ≤ p) (M : ℝ) (x y : E) :
    HasFDerivAt (fun z : E ↦ (M / ((p + 1).factorial : ℝ)) * ‖z - x‖ ^ (p + 1))
      ((M / (p.factorial : ℝ) * ‖y - x‖ ^ (p - 1)) • innerSL ℝ (y - x)) y := by
  have hp1 : (1 : ℝ) < ((p + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < p + 1)
  have hpow : HasFDerivAt (fun z : E ↦ ‖z - x‖ ^ (p + 1))
      ((((p + 1 : ℕ) : ℝ) * ‖y - x‖ ^ (p - 1)) • innerSL ℝ (y - x)) y := by
    convert (hasFDerivAt_norm_rpow (y - x) hp1).comp y ((hasFDerivAt_id y).sub_const x) using 1
    · ext z
      exact (Real.rpow_natCast ‖z - x‖ (p + 1)).symm
    · rw [ContinuousLinearMap.comp_id]
      congr 2
      have hcast : ((p - 1 : ℕ) : ℝ) + 2 = ((p + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : p - 1 + 2 = p + 1)
      rw [show (((p + 1 : ℕ) : ℝ) - 2) = ((p - 1 : ℕ) : ℝ) by linarith, Real.rpow_natCast]
  convert hpow.const_mul (M / ((p + 1).factorial : ℝ)) using 1
  rw [smul_smul, Nat.factorial_succ]
  congr 1
  push_cast
  have hp0 : (p.factorial : ℝ) ≠ 0 := by positivity
  have hp1' : ((p : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hp0, hp1']

/-- Exact Fréchet derivative of `y ↦ hoDcSmoothModel f g p q M_p M_q x y`. -/
theorem hasFDerivAt_hoDcSmoothModel {f g : E → ℝ} {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (M_p M_q : ℝ) {x : E} (hf : ContDiffAt ℝ p f x) (hg : ContDiffAt ℝ q g x) (y : E) :
    HasFDerivAt (fun z ↦ hoDcSmoothModel f g p q M_p M_q x z)
      (fderiv ℝ (Optimization.highOrderTaylorPoly f p x) y +
        (M_p / (p.factorial : ℝ) * ‖y - x‖ ^ (p - 1)) • innerSL ℝ (y - x) -
        fderiv ℝ (Optimization.highOrderTaylorPoly g q x) y +
        (M_q / (q.factorial : ℝ) * ‖y - x‖ ^ (q - 1)) • innerSL ℝ (y - x)) y := by
  have hTf := (Optimization.hasFDerivAt_highOrderTaylorPoly hf y).fderiv ▸
    Optimization.hasFDerivAt_highOrderTaylorPoly hf y
  have hTg := (Optimization.hasFDerivAt_highOrderTaylorPoly hg y).fderiv ▸
    Optimization.hasFDerivAt_highOrderTaylorPoly hg y
  have hfun : (fun z ↦ hoDcSmoothModel f g p q M_p M_q x z) =
      fun z ↦ Optimization.highOrderTaylorPoly f p x z +
        (M_p / ((p + 1).factorial : ℝ)) * ‖z - x‖ ^ (p + 1) -
        Optimization.highOrderTaylorPoly g q x z +
        (M_q / ((q + 1).factorial : ℝ)) * ‖z - x‖ ^ (q + 1) :=
    funext (hoDcSmoothModel_def f g p q M_p M_q x)
  rw [hfun]
  exact ((hTf.add (hasFDerivAt_regPow hp M_p x y)).sub hTg).add (hasFDerivAt_regPow hq M_q x y)

/-- At `y = x`, `fderiv ℝ (hoDcSmoothModel f g p q M_p M_q x) x = fderiv ℝ f x - fderiv ℝ g x`.
-/
theorem fderiv_hoDcSmoothModel_self {f g : E → ℝ} {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (M_p M_q : ℝ) {x : E} (hf : ContDiffAt ℝ p f x) (hg : ContDiffAt ℝ q g x) :
    fderiv ℝ (hoDcSmoothModel f g p q M_p M_q x) x = fderiv ℝ f x - fderiv ℝ g x := by
  rw [(hasFDerivAt_hoDcSmoothModel hp hq M_p M_q hf hg x).fderiv,
    fderiv_highOrderTaylorPoly_self hp hf, fderiv_highOrderTaylorPoly_self hq hg]
  simp

/-- `hoDcSmoothModel f g p q M_p M_q x` is `C¹` on `E` for all `1 ≤ p, q`. -/
theorem contDiff_hoDcSmoothModel (f g : E → ℝ) {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (M_p M_q : ℝ) (x : E) :
    ContDiff ℝ 1 (hoDcSmoothModel f g p q M_p M_q x) := by
  have hfun : hoDcSmoothModel f g p q M_p M_q x =
      fun z ↦ Optimization.highOrderTaylorPoly f p x z +
        (M_p / ((p + 1).factorial : ℝ)) * ‖z - x‖ ^ (p + 1) -
        Optimization.highOrderTaylorPoly g q x z +
        (M_q / ((q + 1).factorial : ℝ)) * ‖z - x‖ ^ (q + 1) :=
    funext (hoDcSmoothModel_def f g p q M_p M_q x)
  have hnormPow : ∀ {r : ℕ}, 1 ≤ r → ContDiff ℝ 1 (fun z : E ↦ ‖z - x‖ ^ (r + 1)) := by
    intro r hr
    have hr1 : (1 : ℝ) < ((r + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < r + 1)
    have hcd := ((contDiff_id (E := E)).sub (contDiff_const (c := x))).norm_rpow hr1
    convert hcd using 1
    ext z
    exact (Real.rpow_natCast ‖z - x‖ (r + 1)).symm
  rw [hfun]
  exact (((contDiff_highOrderTaylorPoly f p x 1).add (contDiff_const.mul (hnormPow hp))).sub
    (contDiff_highOrderTaylorPoly g q x 1)).add (contDiff_const.mul (hnormPow hq))

/-- Joint continuity of `(y, x) ↦ fderiv ℝ (hoDcSmoothModel f g p q M_p M_q x) y` on `E × E`. -/
theorem continuous_fderiv_hoDcSmoothModel_uncurry {f g : E → ℝ} {p q : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (M_p M_q : ℝ) (hf : ContDiff ℝ p f) (hg : ContDiff ℝ q g) :
    Continuous (fun z : E × E ↦ fderiv ℝ (hoDcSmoothModel f g p q M_p M_q z.2) z.1) := by
  have heq : (fun z : E × E ↦ fderiv ℝ (hoDcSmoothModel f g p q M_p M_q z.2) z.1) =
      fun z : E × E ↦
        fderiv ℝ (Optimization.highOrderTaylorPoly f p z.2) z.1 +
        (M_p / (p.factorial : ℝ) * ‖z.1 - z.2‖ ^ (p - 1)) • innerSL ℝ (z.1 - z.2) -
        fderiv ℝ (Optimization.highOrderTaylorPoly g q z.2) z.1 +
        (M_q / (q.factorial : ℝ) * ‖z.1 - z.2‖ ^ (q - 1)) • innerSL ℝ (z.1 - z.2) :=
    funext fun ⟨y, x⟩ ↦
      (hasFDerivAt_hoDcSmoothModel hp hq M_p M_q hf.contDiffAt hg.contDiffAt y).fderiv
  have hreg : ∀ (r : ℕ) (M : ℝ), Continuous (fun z : E × E ↦
      (M / (r.factorial : ℝ) * ‖z.1 - z.2‖ ^ (r - 1)) • innerSL ℝ (z.1 - z.2)) := fun r M ↦
    (continuous_const.mul (((continuous_fst.sub continuous_snd).norm).pow (r - 1))).smul
      ((innerSL ℝ).continuous.comp (continuous_fst.sub continuous_snd))
  rw [heq]
  exact (((continuous_taylorFDeriv_uncurry hf).add (hreg p M_p)).sub
    (continuous_taylorFDeriv_uncurry hg)).add (hreg q M_q)

/-- Fixed-point stationarity equivalence: `x` is a stationary point of `m_p^q(·; x)` if and only
if `x` is a stationary point of `F`. -/
theorem isStationaryPoint_hoDcModel_self_iff {f g : E → ℝ} {ψ : E → EReal} {p q : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (M_p M_q : ℝ) {x : E}
    (hf : ContDiffAt ℝ p f x) (hg : ContDiffAt ℝ q g x) :
    IsStationaryPoint (hoDcModel f ψ g p q M_p M_q x) x ↔ IsStationaryPoint (dcObj f ψ g) x := by
  have hfun : hoDcModel f ψ g p q M_p M_q x =
      fun y ↦ ψ y + ((hoDcSmoothModel f g p q M_p M_q x y : ℝ) : EReal) :=
    funext fun y ↦ by rw [hoDcModel_def, add_comm]
  have hm_cd : ContDiffAt ℝ 1 (hoDcSmoothModel f g p q M_p M_q x) x :=
    (contDiff_hoDcSmoothModel f g hp hq M_p M_q x).contDiffAt
  rw [isStationaryPoint_iff, hfun,
    VariationalAnalysis.mem_limitingSubdiff_add_coe_iff_of_contDiffAt hm_cd,
    zero_sub, fderiv_hoDcSmoothModel_self hp hq M_p M_q hf hg,
    ← isStationaryPoint_dcObj_iff (hf.of_le (by exact_mod_cast hp))
      (hg.of_le (by exact_mod_cast hq))]

/-- Explicit limiting subgradient of `dcObj f ψ g` at `y` constructed from a stationary point `y`
of the surrogate model `hoDcModel f ψ g p q M_p M_q x`. -/
theorem fderiv_sub_fderiv_hoDcSmoothModel_mem_limitingSubdiff_dcObj
    {f g : E → ℝ} {ψ : E → EReal} {p q : ℕ} {M_p M_q : ℝ} {x y : E}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hf : ContDiffAt ℝ 1 f y) (hg : ContDiffAt ℝ 1 g y)
    (hstat : IsStationaryPoint (hoDcModel f ψ g p q M_p M_q x) y) :
    fderiv ℝ f y - fderiv ℝ g y - fderiv ℝ (hoDcSmoothModel f g p q M_p M_q x) y ∈
      VariationalAnalysis.limitingSubdiff (dcObj f ψ g) y := by
  have hm_fun : hoDcModel f ψ g p q M_p M_q x =
      fun z ↦ ψ z + ((hoDcSmoothModel f g p q M_p M_q x z : ℝ) : EReal) :=
    funext fun z ↦ by rw [hoDcModel_def, add_comm]
  have hF_fun : dcObj f ψ g = fun z ↦ ψ z + ((f z - g z : ℝ) : EReal) :=
    funext fun z ↦ by rw [dcObj_def, add_comm]
  have hm_cd : ContDiffAt ℝ 1 (hoDcSmoothModel f g p q M_p M_q x) y :=
    (contDiff_hoDcSmoothModel f g hp hq M_p M_q x).contDiffAt
  have hψ_mem : -fderiv ℝ (hoDcSmoothModel f g p q M_p M_q x) y ∈
      VariationalAnalysis.limitingSubdiff ψ y := by
    rw [isStationaryPoint_iff, hm_fun,
      VariationalAnalysis.mem_limitingSubdiff_add_coe_iff_of_contDiffAt hm_cd, zero_sub] at hstat
    exact hstat
  have hfg_fd : fderiv ℝ (fun z ↦ f z - g z) y = fderiv ℝ f y - fderiv ℝ g y :=
    ((hf.differentiableAt one_ne_zero).hasFDerivAt.sub
      (hg.differentiableAt one_ne_zero).hasFDerivAt).fderiv
  rw [hF_fun, VariationalAnalysis.mem_limitingSubdiff_add_coe_iff_of_contDiffAt (hf.sub hg),
    hfg_fd]
  convert hψ_mem using 1
  abel

/-- Every successor iterate `x (k + 1)` of an HO-DC sequence has nonempty limiting subdifferential
for `dcObj f ψ g`. -/
theorem IsHODCSequence.nonempty_limitingSubdiff_dcObj_succ
    {f g : E → ℝ} {ψ : E → EReal} {p q : ℕ} {M_p M_q : ℝ} {x : ℕ → E}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hf : ContDiff ℝ p f) (hg : ContDiff ℝ q g)
    (hx : IsHODCSequence f ψ g p q M_p M_q x) (k : ℕ) :
    (VariationalAnalysis.limitingSubdiff (dcObj f ψ g) (x (k + 1))).Nonempty :=
  ⟨_, fderiv_sub_fderiv_hoDcSmoothModel_mem_limitingSubdiff_dcObj hp hq
    (hf.contDiffAt.of_le (by exact_mod_cast hp))
    (hg.contDiffAt.of_le (by exact_mod_cast hq)) (hx.2.1 k)⟩

end SmoothSurrogate

end SurrogateModel

end Papers.arxiv_2401_05063
