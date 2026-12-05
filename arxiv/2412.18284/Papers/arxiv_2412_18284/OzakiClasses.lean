module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Molla Basir Ahamed, Rajesh Hossain,
   "Pre-Schwarzian and Schwarzian norm Estimates for class of Ozaki Close-to-Convex functions",
   arXiv:2412.18284, https://arxiv.org/abs/2412.18284v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_18284.PreSchwarzian
public import PaperLib.Analysis.UnivalentFunctions.CloseToConvex
public import TauCeti.Analysis.Complex.Conformal.Schwarzian

import PaperLib.Analysis.HarmonicMapping.BoundaryDisc
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Ozaki Classes, Hyperbolic Schwarzian Norm, and Subordination Representation

Formalizes the hyperbolic Schwarzian norm API, the Ozaki class $\mathcal{F}(\lambda)$ and Ozaki
close-to-convex class $\mathcal{F}_0(\lambda)$ ($\frac{1}{2} \le \lambda \le 1$), the
Ozaki–Kaplan close-to-convexity and univalence theorems, the Schwarz subordination representation
for $1 + z P_f(z)$, and the equivalent real-part and disc characterizations of
$\mathcal{F}_0(\lambda)$ under standard Lean axioms.

## Main declarations

- **Hyperbolic Schwarzian norm API**:
  `Papers.arxiv_2412_18284.schwarzianNormENNReal`,
  `Papers.arxiv_2412_18284.schwarzianNorm`,
  `Papers.arxiv_2412_18284.HasFiniteSchwarzianNorm`,
  `Papers.arxiv_2412_18284.IsSchwarzianBoundedBy`, and associated finiteness, nonnegativity,
  congruence, and identity lemmas.
- **Ozaki classes and Ozaki–Kaplan univalence**:
  `Papers.arxiv_2412_18284.IsOzakiClass`,
  `Papers.arxiv_2412_18284.IsOzakiCloseToConvex`, convex-class equivalences at $\lambda = 1/2$,
  and `IsOzakiClass.isCloseToConvex` / `IsOzakiClass.isSchlicht`.
- **Schwarz and subordination representation**:
  `Papers.arxiv_2412_18284.ozakiDominant`,
  `Papers.arxiv_2412_18284.ozakiSchwarzMap`, and
  `Papers.arxiv_2412_18284.ozakiReducedFunction`, expressing $P_f(z)$ in terms of
  $\phi(z) = P_f(z) / ((1 + 2\lambda) + z P_f(z))$.
- **Equivalent characterizations of $\mathcal{F}_0(\lambda)$**:
  `Papers.arxiv_2412_18284.isOzakiCloseToConvex_iff_re_ge`,
  `Papers.arxiv_2412_18284.isOzakiCloseToConvex_iff_norm_sub_le`, and the convex corollaries at
  $\lambda = 1/2$.

## Source correspondence

In `main.tex` (`arXiv:2412.18284v1`):
- Section 1, eqs. for $\|S_f\|$ (lines 102–128): `schwarzianNormENNReal`, `schwarzianNorm`,
  `HasFiniteSchwarzianNorm`, `IsSchwarzianBoundedBy`.
- Definition 1.1 and eqs. (1.3)–(1.4) (`\label{Eq-1.2}`–`\label{Eq-1.3}`, lines 141–155):
  `IsOzakiClass`, `IsOzakiCloseToConvex`, `isOzakiClass_half_iff_isConvexAnalytic`,
  `isOzakiCloseToConvex_half_iff_isConvexAnalytic`, `IsOzakiClass.isCloseToConvex`,
  `IsOzakiClass.isSchlicht`.
- Section 2, eqs. (2.1)–(2.3) (lines 197–215): `ozakiDominant`, `ozakiSchwarzMap`,
  `ozakiReducedFunction`, `IsOzakiClass.isSubordinate_ozakiDominant`,
  `IsOzakiClass.preSchwarzian_eq_ozakiReducedFunction`.
- Theorem 2.1 (lines 184–245), Corollary 2.1 (lines 250–258), and Corollary 2.2
  (lines 260–268): `isOzakiCloseToConvex_iff_re_ge`, `isOzakiCloseToConvex_iff_norm_sub_le`,
  `re_one_add_mul_preSchwarzian_ge_of_isConvexAnalytic`,
  `norm_one_sub_norm_sq_mul_preSchwarzian_sub_two_conj_le_of_isConvexAnalytic`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_18284

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal

/-! ### Section 1: Hyperbolic Schwarzian norm API -/

section SchwarzianNorm

/-- Extended nonnegative real Schwarzian norm
`⨆ z : Metric.ball (0 : ℂ) 1, ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ 2 * ‖TauCeti.schwarzian f z‖)`. -/
@[expose] noncomputable def schwarzianNormENNReal (f : ℂ → ℂ) : ℝ≥0∞ :=
  ⨆ z : Metric.ball (0 : ℂ) 1, ENNReal.ofReal ((1 - ‖(z : ℂ)‖ ^ 2) ^ 2 * ‖TauCeti.schwarzian f z‖)

/-- Definitional formula for `schwarzianNormENNReal`. -/
theorem schwarzianNormENNReal_def (f : ℂ → ℂ) :
    schwarzianNormENNReal f =
      ⨆ z : Metric.ball (0 : ℂ) 1,
        ENNReal.ofReal ((1 - ‖(z : ℂ)‖ ^ 2) ^ 2 * ‖TauCeti.schwarzian f z‖) := by
  rfl

/-- The hyperbolic Schwarzian norm
`‖S_f‖ = sup_{z ∈ B(0, 1)} (1 - ‖z‖ ^ 2) ^ 2 * ‖TauCeti.schwarzian f z‖`. -/
@[expose] noncomputable def schwarzianNorm (f : ℂ → ℂ) : ℝ :=
  sSup ((fun z : ℂ ↦ (1 - ‖z‖ ^ 2) ^ 2 * ‖TauCeti.schwarzian f z‖) '' Metric.ball 0 1)

/-- Definitional formula for `schwarzianNorm`. -/
theorem schwarzianNorm_def (f : ℂ → ℂ) :
    schwarzianNorm f =
      sSup ((fun z : ℂ ↦ (1 - ‖z‖ ^ 2) ^ 2 * ‖TauCeti.schwarzian f z‖) '' Metric.ball 0 1) := by
  rfl

/-- Finiteness guard for the real supremum in `schwarzianNorm`. -/
@[expose] def HasFiniteSchwarzianNorm (f : ℂ → ℂ) : Prop :=
  BddAbove ((fun z : ℂ ↦ (1 - ‖z‖ ^ 2) ^ 2 * ‖TauCeti.schwarzian f z‖) '' Metric.ball 0 1)

/-- Definitional formula for `HasFiniteSchwarzianNorm`. -/
theorem hasFiniteSchwarzianNorm_def (f : ℂ → ℂ) :
    HasFiniteSchwarzianNorm f ↔
      BddAbove ((fun z : ℂ ↦ (1 - ‖z‖ ^ 2) ^ 2 * ‖TauCeti.schwarzian f z‖) '' Metric.ball 0 1) :=
  Iff.rfl

/-- Definitional characterization of `HasFiniteSchwarzianNorm`. -/
@[simp, grind =]
theorem hasFiniteSchwarzianNorm_iff {f : ℂ → ℂ} :
    HasFiniteSchwarzianNorm f ↔
      BddAbove ((fun z : ℂ ↦ (1 - ‖z‖ ^ 2) ^ 2 * ‖TauCeti.schwarzian f z‖) '' Metric.ball 0 1) :=
  Iff.rfl

/-- Pointwise hyperbolic Schwarzian bound `(1 - ‖z‖ ^ 2) ^ 2 * ‖TauCeti.schwarzian f z‖ ≤ A`
throughout `Metric.ball (0 : ℂ) 1`. -/
@[expose] def IsSchwarzianBoundedBy (f : ℂ → ℂ) (A : ℝ) : Prop :=
  ∀ z ∈ Metric.ball (0 : ℂ) 1, (1 - ‖z‖ ^ 2) ^ 2 * ‖TauCeti.schwarzian f z‖ ≤ A

/-- Definitional formula for `IsSchwarzianBoundedBy`. -/
theorem isSchwarzianBoundedBy_def (f : ℂ → ℂ) (A : ℝ) :
    IsSchwarzianBoundedBy f A ↔
      ∀ z ∈ Metric.ball (0 : ℂ) 1, (1 - ‖z‖ ^ 2) ^ 2 * ‖TauCeti.schwarzian f z‖ ≤ A :=
  Iff.rfl

/-- Definitional characterization of `IsSchwarzianBoundedBy`. -/
@[simp, grind =]
theorem isSchwarzianBoundedBy_iff {f : ℂ → ℂ} {A : ℝ} :
    IsSchwarzianBoundedBy f A ↔
      ∀ z ∈ Metric.ball (0 : ℂ) 1, (1 - ‖z‖ ^ 2) ^ 2 * ‖TauCeti.schwarzian f z‖ ≤ A :=
  Iff.rfl

/-- Any hyperbolic Schwarzian bound `A` is nonnegative (by evaluating at `0`). -/
theorem IsSchwarzianBoundedBy.nonneg {f : ℂ → ℂ} {A : ℝ} (hA : IsSchwarzianBoundedBy f A) :
    0 ≤ A := by
  have h0 := hA 0 (mem_ball_self one_pos)
  simpa using (norm_nonneg (TauCeti.schwarzian f 0)).trans (by simpa using h0)

/-- Pointwise Schwarzian bound `‖TauCeti.schwarzian f z‖ ≤ A / (1 - ‖z‖ ^ 2) ^ 2` on
`Metric.ball (0 : ℂ) 1`. -/
theorem IsSchwarzianBoundedBy.norm_schwarzian_le {f : ℂ → ℂ} {A : ℝ}
    (hA : IsSchwarzianBoundedBy f A) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖TauCeti.schwarzian f z‖ ≤ A / (1 - ‖z‖ ^ 2) ^ 2 := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hden : 0 < (1 - ‖z‖ ^ 2) ^ 2 := sq_pos_of_pos (by nlinarith [norm_nonneg z])
  rw [le_div_iff₀ hden, mul_comm]
  exact hA z hz

/-- `IsSchwarzianBoundedBy f A` holds if and only if `HasFiniteSchwarzianNorm f` and
`schwarzianNorm f ≤ A`. -/
theorem isSchwarzianBoundedBy_iff_hasFiniteSchwarzianNorm_and_le {f : ℂ → ℂ} {A : ℝ} :
    IsSchwarzianBoundedBy f A ↔ HasFiniteSchwarzianNorm f ∧ schwarzianNorm f ≤ A := by
  have hne :
      ((fun z : ℂ ↦ (1 - ‖z‖ ^ 2) ^ 2 * ‖TauCeti.schwarzian f z‖) '' Metric.ball 0 1).Nonempty :=
    ⟨_, 0, mem_ball_self one_pos, rfl⟩
  rw [isSchwarzianBoundedBy_iff, hasFiniteSchwarzianNorm_iff, schwarzianNorm_def]
  exact ⟨fun hA ↦ let hb : BddAbove _ := ⟨A, by rintro _ ⟨z, hz, rfl⟩; exact hA z hz⟩;
    ⟨hb, csSup_le hne (by rintro _ ⟨z, hz, rfl⟩; exact hA z hz)⟩,
    fun ⟨hb, hle⟩ z hz ↦ (le_csSup hb ⟨z, hz, rfl⟩).trans hle⟩

/-- `HasFiniteSchwarzianNorm f` holds if and only if `f` admits some finite Schwarzian bound `A`. -/
theorem hasFiniteSchwarzianNorm_iff_exists_isSchwarzianBoundedBy {f : ℂ → ℂ} :
    HasFiniteSchwarzianNorm f ↔ ∃ A : ℝ, IsSchwarzianBoundedBy f A := by
  rw [hasFiniteSchwarzianNorm_iff, bddAbove_def]
  exact ⟨fun ⟨A, hA⟩ ↦ ⟨A, fun z hz ↦ hA _ ⟨z, hz, rfl⟩⟩,
    fun ⟨A, hA⟩ ↦ ⟨A, by rintro _ ⟨z, hz, rfl⟩; exact hA z hz⟩⟩

/-- `HasFiniteSchwarzianNorm f` holds if and only if `schwarzianNormENNReal f < ⊤`. -/
theorem hasFiniteSchwarzianNorm_iff_schwarzianNormENNReal_lt_top {f : ℂ → ℂ} :
    HasFiniteSchwarzianNorm f ↔ schwarzianNormENNReal f < ⊤ := by
  rw [hasFiniteSchwarzianNorm_iff_exists_isSchwarzianBoundedBy, schwarzianNormENNReal_def]
  refine ⟨fun ⟨A, hA⟩ ↦ lt_of_le_of_lt (iSup_le fun z ↦ ENNReal.ofReal_le_ofReal (hA z.1 z.2))
    (ENNReal.ofReal_lt_top (r := A)), fun hlt ↦ ⟨_, fun z hz ↦ (ENNReal.ofReal_le_iff_le_toReal
      hlt.ne).mp (le_iSup (fun w : Metric.ball (0 : ℂ) 1 ↦
        ENNReal.ofReal ((1 - ‖(w : ℂ)‖ ^ 2) ^ 2 * ‖TauCeti.schwarzian f w‖)) ⟨z, hz⟩)⟩⟩

/-- The hyperbolic Schwarzian norm is always nonnegative. -/
theorem schwarzianNorm_nonneg (f : ℂ → ℂ) : 0 ≤ schwarzianNorm f := by
  rw [schwarzianNorm_def]
  refine Real.sSup_nonneg ?_
  rintro _ ⟨z, _, rfl⟩
  exact mul_nonneg (sq_nonneg _) (norm_nonneg _)

/-- Any `IsSchwarzianBoundedBy f A` hypothesis implies `HasFiniteSchwarzianNorm f`. -/
theorem IsSchwarzianBoundedBy.hasFiniteSchwarzianNorm {f : ℂ → ℂ} {A : ℝ}
    (hA : IsSchwarzianBoundedBy f A) : HasFiniteSchwarzianNorm f :=
  (isSchwarzianBoundedBy_iff_hasFiniteSchwarzianNorm_and_le.mp hA).1

/-- Any `IsSchwarzianBoundedBy f A` hypothesis implies `schwarzianNorm f ≤ A`. -/
theorem IsSchwarzianBoundedBy.schwarzianNorm_le {f : ℂ → ℂ} {A : ℝ}
    (hA : IsSchwarzianBoundedBy f A) : schwarzianNorm f ≤ A :=
  (isSchwarzianBoundedBy_iff_hasFiniteSchwarzianNorm_and_le.mp hA).2

/-- Contrapositive criterion for refuting `IsSchwarzianBoundedBy f A` from a single point in
`Metric.ball (0 : ℂ) 1`. -/
theorem not_isSchwarzianBoundedBy_of_gt {f : ℂ → ℂ} {A : ℝ} {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (hgt : A < (1 - ‖z‖ ^ 2) ^ 2 * ‖TauCeti.schwarzian f z‖) :
    ¬ IsSchwarzianBoundedBy f A :=
  fun hA ↦ not_le_of_gt hgt (hA z hz)

/-- Agreement of two functions on `Metric.ball (0 : ℂ) 1` implies agreement of their Schwarzian
derivatives on `Metric.ball (0 : ℂ) 1`. -/
theorem schwarzian_congr_ball {f₁ f₂ : ℂ → ℂ} (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) :
    Set.EqOn (TauCeti.schwarzian f₁) (TauCeti.schwarzian f₂) (Metric.ball 0 1) :=
  fun _ hz ↦ (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).schwarzian_eq

/-- `schwarzianNormENNReal` depends only on the values of `f` on `Metric.ball (0 : ℂ) 1`. -/
theorem schwarzianNormENNReal_congr_ball {f₁ f₂ : ℂ → ℂ}
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) :
    schwarzianNormENNReal f₁ = schwarzianNormENNReal f₂ := by
  rw [schwarzianNormENNReal_def, schwarzianNormENNReal_def]
  exact iSup_congr fun z ↦ by rw [schwarzian_congr_ball heq z.2]

/-- `schwarzianNorm` depends only on the values of `f` on `Metric.ball (0 : ℂ) 1`. -/
theorem schwarzianNorm_congr_ball {f₁ f₂ : ℂ → ℂ} (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) :
    schwarzianNorm f₁ = schwarzianNorm f₂ := by
  rw [schwarzianNorm_def, schwarzianNorm_def]
  exact congrArg sSup (image_congr fun z hz ↦ by rw [schwarzian_congr_ball heq hz])

/-- `HasFiniteSchwarzianNorm` is preserved under agreement on `Metric.ball (0 : ℂ) 1`. -/
theorem HasFiniteSchwarzianNorm.congr {f₁ f₂ : ℂ → ℂ} (hf : HasFiniteSchwarzianNorm f₁)
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) : HasFiniteSchwarzianNorm f₂ := by
  rw [hasFiniteSchwarzianNorm_iff] at hf ⊢
  have himg : ((fun z : ℂ ↦ (1 - ‖z‖ ^ 2) ^ 2 * ‖TauCeti.schwarzian f₁ z‖) '' Metric.ball 0 1) =
      ((fun z : ℂ ↦ (1 - ‖z‖ ^ 2) ^ 2 * ‖TauCeti.schwarzian f₂ z‖) '' Metric.ball 0 1) :=
    image_congr fun z hz ↦ by rw [schwarzian_congr_ball heq hz]
  rwa [← himg]

/-- `IsSchwarzianBoundedBy` is preserved under agreement on `Metric.ball (0 : ℂ) 1`. -/
theorem IsSchwarzianBoundedBy.congr {f₁ f₂ : ℂ → ℂ} {A : ℝ} (hf : IsSchwarzianBoundedBy f₁ A)
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) : IsSchwarzianBoundedBy f₂ A :=
  fun z hz ↦ by rw [← schwarzian_congr_ball heq hz]; exact hf z hz

/-- The Schwarzian derivative of the identity map vanishes identically. -/
@[simp]
theorem schwarzian_id (z : ℂ) : TauCeti.schwarzian id z = 0 := by
  have hid : (id : ℂ → ℂ) = fun y ↦ 1 * y + 0 := by funext y; simp
  rw [hid, TauCeti.schwarzian_affine]

/-- The identity map has hyperbolic Schwarzian norm bounded by `0`. -/
theorem isSchwarzianBoundedBy_id : IsSchwarzianBoundedBy id 0 :=
  fun _ _ ↦ by simp

/-- The hyperbolic Schwarzian norm of the identity map is `0`. -/
@[simp]
theorem schwarzianNorm_id : schwarzianNorm id = 0 :=
  le_antisymm isSchwarzianBoundedBy_id.schwarzianNorm_le (schwarzianNorm_nonneg id)

/-- For a locally univalent function `f` on `Metric.ball (0 : ℂ) 1`, the Schwarzian derivative
satisfies $S_f(z) = P_f'(z) - \frac{1}{2} P_f(z)^2$. -/
theorem schwarzian_eq_deriv_preSchwarzian_sub_half_sq {f : ℂ → ℂ}
    (hf : Complex.IsLocallyUnivalent f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    TauCeti.schwarzian f z =
      deriv (Complex.preSchwarzian f) z - (Complex.preSchwarzian f z) ^ 2 / 2 := by
  have han : AnalyticAt ℂ f z := hf.differentiableOn.analyticAt (isOpen_ball.mem_nhds hz)
  have hlog : logDeriv (deriv f) = Complex.preSchwarzian f :=
    funext fun w ↦ by rw [logDeriv_apply, Complex.preSchwarzian_apply]
  rw [TauCeti.schwarzian_eq_deriv_logDeriv_deriv_sub han (hf.deriv_ne_zero hz), hlog]

end SchwarzianNorm

/-! ### Section 2: Ozaki classes $\mathcal{F}(\lambda)$ and $\mathcal{F}_0(\lambda)$ and
univalence -/

section OzakiClasses

/-- The Ozaki class $\mathcal{F}(\lambda)$ (`-1 / 2 < lam ≤ 1`): locally univalent normalized
analytic functions on `Metric.ball (0 : ℂ) 1` satisfying
`1 / 2 - lam < (1 + z * Complex.preSchwarzian f z).re` throughout `Metric.ball (0 : ℂ) 1`. -/
@[expose] def IsOzakiClass (lam : ℝ) (f : ℂ → ℂ) : Prop :=
  (-1 / 2 : ℝ) < lam ∧ lam ≤ 1 ∧ Complex.IsNormalizedAnalytic f ∧ Complex.IsLocallyUnivalent f ∧
    ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 / 2 - lam < (1 + z * Complex.preSchwarzian f z).re

/-- Definitional formula for `IsOzakiClass`. -/
theorem isOzakiClass_def (lam : ℝ) (f : ℂ → ℂ) :
    IsOzakiClass lam f ↔
      (-1 / 2 : ℝ) < lam ∧ lam ≤ 1 ∧ Complex.IsNormalizedAnalytic f ∧
        Complex.IsLocallyUnivalent f ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 / 2 - lam < (1 + z * Complex.preSchwarzian f z).re :=
  Iff.rfl

/-- Definitional characterization of `IsOzakiClass`. -/
@[simp, grind =]
theorem isOzakiClass_iff {lam : ℝ} {f : ℂ → ℂ} :
    IsOzakiClass lam f ↔
      (-1 / 2 : ℝ) < lam ∧ lam ≤ 1 ∧ Complex.IsNormalizedAnalytic f ∧
        Complex.IsLocallyUnivalent f ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 / 2 - lam < (1 + z * Complex.preSchwarzian f z).re :=
  Iff.rfl

/-- Lower parameter bound `-1 / 2 < lam` for `IsOzakiClass lam f`. -/
theorem IsOzakiClass.neg_half_lt_lam {lam : ℝ} {f : ℂ → ℂ} (hf : IsOzakiClass lam f) :
    (-1 / 2 : ℝ) < lam := hf.1

/-- Upper parameter bound `lam ≤ 1` for `IsOzakiClass lam f`. -/
theorem IsOzakiClass.lam_le_one {lam : ℝ} {f : ℂ → ℂ} (hf : IsOzakiClass lam f) :
    lam ≤ 1 := hf.2.1

/-- Parameter interval membership `lam ∈ Ioc (-1 / 2) 1` for `IsOzakiClass lam f`. -/
theorem IsOzakiClass.lam_mem_Ioc {lam : ℝ} {f : ℂ → ℂ} (hf : IsOzakiClass lam f) :
    lam ∈ Ioc (-1 / 2 : ℝ) 1 := ⟨hf.neg_half_lt_lam, hf.lam_le_one⟩

/-- Positivity of `1 + 2 * lam` for `IsOzakiClass lam f`. -/
theorem IsOzakiClass.one_add_two_mul_lam_pos {lam : ℝ} {f : ℂ → ℂ} (hf : IsOzakiClass lam f) :
    0 < 1 + 2 * lam := by linarith [hf.neg_half_lt_lam]

/-- Normalized analyticity projection for `IsOzakiClass`. -/
theorem IsOzakiClass.isNormalizedAnalytic {lam : ℝ} {f : ℂ → ℂ} (hf : IsOzakiClass lam f) :
    Complex.IsNormalizedAnalytic f := hf.2.2.1

/-- Local univalence projection for `IsOzakiClass`. -/
theorem IsOzakiClass.isLocallyUnivalent {lam : ℝ} {f : ℂ → ℂ} (hf : IsOzakiClass lam f) :
    Complex.IsLocallyUnivalent f := hf.2.2.2.1

/-- Real-part inequality `1 / 2 - lam < (1 + z * preSchwarzian f z).re` on `Metric.ball 0 1`. -/
theorem IsOzakiClass.re_one_add_mul_preSchwarzian_gt {lam : ℝ} {f : ℂ → ℂ}
    (hf : IsOzakiClass lam f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 / 2 - lam < (1 + z * Complex.preSchwarzian f z).re := hf.2.2.2.2 z hz

/-- Monotonicity of `IsOzakiClass` in the parameter `lam ≤ μ ≤ 1`. -/
theorem IsOzakiClass.mono {lam μ : ℝ} {f : ℂ → ℂ} (hf : IsOzakiClass lam f) (hle : lam ≤ μ)
    (hμ1 : μ ≤ 1) : IsOzakiClass μ f :=
  ⟨hf.neg_half_lt_lam.trans_le hle, hμ1, hf.isNormalizedAnalytic, hf.isLocallyUnivalent,
    fun z hz ↦ (by linarith : 1 / 2 - μ ≤ 1 / 2 - lam).trans_lt
      (hf.re_one_add_mul_preSchwarzian_gt hz)⟩

/-- Agreement on `Metric.ball (0 : ℂ) 1` preserves `IsOzakiClass`. -/
theorem IsOzakiClass.congr {lam : ℝ} {f₁ f₂ : ℂ → ℂ} (hf : IsOzakiClass lam f₁)
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) : IsOzakiClass lam f₂ := by
  refine ⟨hf.neg_half_lt_lam, hf.lam_le_one, hf.isNormalizedAnalytic.congr heq,
    hf.isLocallyUnivalent.congr heq, fun z hz ↦ ?_⟩
  rw [← Complex.preSchwarzian_congr_ball heq hz]
  exact hf.re_one_add_mul_preSchwarzian_gt hz

/-- The Ozaki close-to-convex class $\mathcal{F}_0(\lambda)$: members of `IsOzakiClass lam` with
parameter `1 / 2 ≤ lam ≤ 1`. -/
@[expose] def IsOzakiCloseToConvex (lam : ℝ) (f : ℂ → ℂ) : Prop :=
  (1 / 2 : ℝ) ≤ lam ∧ lam ≤ 1 ∧ IsOzakiClass lam f

/-- Definitional formula for `IsOzakiCloseToConvex`. -/
theorem isOzakiCloseToConvex_def (lam : ℝ) (f : ℂ → ℂ) :
    IsOzakiCloseToConvex lam f ↔ (1 / 2 : ℝ) ≤ lam ∧ lam ≤ 1 ∧ IsOzakiClass lam f :=
  Iff.rfl

/-- Definitional characterization of `IsOzakiCloseToConvex`. -/
@[simp, grind =]
theorem isOzakiCloseToConvex_iff {lam : ℝ} {f : ℂ → ℂ} :
    IsOzakiCloseToConvex lam f ↔ (1 / 2 : ℝ) ≤ lam ∧ lam ≤ 1 ∧ IsOzakiClass lam f :=
  Iff.rfl

/-- Lower parameter bound `1 / 2 ≤ lam` for `IsOzakiCloseToConvex`. -/
theorem IsOzakiCloseToConvex.half_le_lam {lam : ℝ} {f : ℂ → ℂ} (hf : IsOzakiCloseToConvex lam f) :
    (1 / 2 : ℝ) ≤ lam := hf.1

/-- Upper parameter bound `lam ≤ 1` for `IsOzakiCloseToConvex`. -/
theorem IsOzakiCloseToConvex.lam_le_one {lam : ℝ} {f : ℂ → ℂ} (hf : IsOzakiCloseToConvex lam f) :
    lam ≤ 1 := hf.2.1

/-- Parameter interval membership `lam ∈ Icc (1 / 2) 1` for `IsOzakiCloseToConvex`. -/
theorem IsOzakiCloseToConvex.lam_mem_Icc {lam : ℝ} {f : ℂ → ℂ} (hf : IsOzakiCloseToConvex lam f) :
    lam ∈ Icc (1 / 2 : ℝ) 1 := ⟨hf.1, hf.2.1⟩

/-- Underlying `IsOzakiClass` membership for `IsOzakiCloseToConvex`. -/
theorem IsOzakiCloseToConvex.isOzakiClass {lam : ℝ} {f : ℂ → ℂ} (hf : IsOzakiCloseToConvex lam f) :
    IsOzakiClass lam f := hf.2.2

/-- Normalized analyticity projection for `IsOzakiCloseToConvex`. -/
theorem IsOzakiCloseToConvex.isNormalizedAnalytic {lam : ℝ} {f : ℂ → ℂ}
    (hf : IsOzakiCloseToConvex lam f) : Complex.IsNormalizedAnalytic f :=
  hf.isOzakiClass.isNormalizedAnalytic

/-- Local univalence projection for `IsOzakiCloseToConvex`. -/
theorem IsOzakiCloseToConvex.isLocallyUnivalent {lam : ℝ} {f : ℂ → ℂ}
    (hf : IsOzakiCloseToConvex lam f) : Complex.IsLocallyUnivalent f :=
  hf.isOzakiClass.isLocallyUnivalent

/-- Real-part inequality `1 / 2 - lam < (1 + z * preSchwarzian f z).re` for
`IsOzakiCloseToConvex`. -/
theorem IsOzakiCloseToConvex.re_one_add_mul_preSchwarzian_gt {lam : ℝ} {f : ℂ → ℂ}
    (hf : IsOzakiCloseToConvex lam f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 / 2 - lam < (1 + z * Complex.preSchwarzian f z).re :=
  hf.isOzakiClass.re_one_add_mul_preSchwarzian_gt hz

/-- Monotonicity of `IsOzakiCloseToConvex` in `lam ≤ μ ≤ 1`. -/
theorem IsOzakiCloseToConvex.mono {lam μ : ℝ} {f : ℂ → ℂ} (hf : IsOzakiCloseToConvex lam f)
    (hle : lam ≤ μ) (hμ1 : μ ≤ 1) : IsOzakiCloseToConvex μ f :=
  ⟨hf.half_le_lam.trans hle, hμ1, hf.isOzakiClass.mono hle hμ1⟩

/-- Agreement on `Metric.ball (0 : ℂ) 1` preserves `IsOzakiCloseToConvex`. -/
theorem IsOzakiCloseToConvex.congr {lam : ℝ} {f₁ f₂ : ℂ → ℂ} (hf : IsOzakiCloseToConvex lam f₁)
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) : IsOzakiCloseToConvex lam f₂ :=
  ⟨hf.half_le_lam, hf.lam_le_one, hf.isOzakiClass.congr heq⟩

/-- Positive witness: the identity map belongs to `IsOzakiClass lam` for `-1 / 2 < lam ≤ 1`. -/
theorem isOzakiClass_id {lam : ℝ} (hlo : (-1 / 2 : ℝ) < lam) (hhi : lam ≤ 1) :
    IsOzakiClass lam id := by
  refine ⟨hlo, hhi, Complex.isNormalizedAnalytic_id, Complex.isLocallyUnivalent_id, fun z _ ↦ ?_⟩
  rw [Complex.preSchwarzian_id, mul_zero, add_zero, one_re]
  linarith

/-- Positive witness: the identity map belongs to `IsOzakiCloseToConvex lam` for
`1 / 2 ≤ lam ≤ 1`. -/
theorem isOzakiCloseToConvex_id {lam : ℝ} (hlo : (1 / 2 : ℝ) ≤ lam) (hhi : lam ≤ 1) :
    IsOzakiCloseToConvex lam id :=
  ⟨hlo, hhi, isOzakiClass_id (by linarith) hhi⟩

/-- Negative witness: `z ↦ z ^ 2` does not belong to `IsOzakiClass lam` for any `lam`. -/
theorem not_isOzakiClass_sq (lam : ℝ) : ¬ IsOzakiClass lam (fun z : ℂ ↦ z ^ 2) :=
  fun hf ↦ Complex.not_isLocallyUnivalent_sq hf.isLocallyUnivalent

/-- Negative witness: `z ↦ z ^ 2` does not belong to `IsOzakiCloseToConvex lam` for any `lam`. -/
theorem not_isOzakiCloseToConvex_sq (lam : ℝ) : ¬ IsOzakiCloseToConvex lam (fun z : ℂ ↦ z ^ 2) :=
  fun hf ↦ not_isOzakiClass_sq lam hf.isOzakiClass

/-- For `-1 / 2 < lam ≤ 1`, `IsOzakiClass lam f` coincides with
`Complex.IsConvexOfOrder (1 / 2 - lam) f`. -/
theorem isOzakiClass_iff_isConvexOfOrder {lam : ℝ} (hlo : (-1 / 2 : ℝ) < lam) (hhi : lam ≤ 1)
    {f : ℂ → ℂ} :
    IsOzakiClass lam f ↔ Complex.IsConvexOfOrder (1 / 2 - lam) f := by
  rw [isOzakiClass_iff, Complex.isConvexOfOrder_iff, Complex.isLocallyUnivalent_iff]
  refine ⟨fun ⟨_, _, hfA, ⟨_, hne⟩, hre⟩ ↦ ⟨hfA, hne, fun z hz ↦ ?_⟩,
    fun ⟨hfA, hne, hre⟩ ↦ ⟨hlo, hhi, hfA, ⟨hfA.differentiableOn, hne⟩, fun z hz ↦ ?_⟩⟩
  · simpa [Complex.preSchwarzian_apply, mul_div_assoc] using hre z hz
  · simpa [Complex.preSchwarzian_apply, mul_div_assoc] using hre z hz

/-- Every function in `IsOzakiClass lam` is convex of order `1 / 2 - lam`. -/
theorem IsOzakiClass.isConvexOfOrder {lam : ℝ} {f : ℂ → ℂ} (hf : IsOzakiClass lam f) :
    Complex.IsConvexOfOrder (1 / 2 - lam) f :=
  (isOzakiClass_iff_isConvexOfOrder hf.neg_half_lt_lam hf.lam_le_one).mp hf

/-- At `lam = 1 / 2`, `IsOzakiClass (1 / 2) f` is equivalent to `Complex.IsConvexAnalytic f`. -/
theorem isOzakiClass_half_iff_isConvexAnalytic {f : ℂ → ℂ} :
    IsOzakiClass (1 / 2) f ↔ Complex.IsConvexAnalytic f := by
  rw [isOzakiClass_iff_isConvexOfOrder (by norm_num) (by norm_num), sub_self,
    Complex.isConvexOfOrder_zero_iff_isConvexAnalytic]

/-- When `lam ≤ 1 / 2`, every function in `IsOzakiClass lam` belongs to the analytic convex class
`Complex.IsConvexAnalytic`. -/
theorem IsOzakiClass.isConvexAnalytic_of_le_half {lam : ℝ} {f : ℂ → ℂ} (hf : IsOzakiClass lam f)
    (hle : lam ≤ 1 / 2) : Complex.IsConvexAnalytic f :=
  isOzakiClass_half_iff_isConvexAnalytic.mp (hf.mono hle (by norm_num))

/-- At `lam = 1 / 2`, `IsOzakiCloseToConvex (1 / 2) f` is equivalent to
`Complex.IsConvexAnalytic f`. -/
theorem isOzakiCloseToConvex_half_iff_isConvexAnalytic {f : ℂ → ℂ} :
    IsOzakiCloseToConvex (1 / 2) f ↔ Complex.IsConvexAnalytic f := by
  rw [isOzakiCloseToConvex_iff, isOzakiClass_half_iff_isConvexAnalytic]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨le_rfl, by norm_num, h⟩⟩

/-- Every convex analytic function belongs to `IsOzakiCloseToConvex lam` for all
`1 / 2 ≤ lam ≤ 1`. -/
theorem isOzakiCloseToConvex_of_isConvexAnalytic {lam : ℝ} {f : ℂ → ℂ}
    (hlo : (1 / 2 : ℝ) ≤ lam) (hhi : lam ≤ 1) (hf : Complex.IsConvexAnalytic f) :
    IsOzakiCloseToConvex lam f :=
  (isOzakiCloseToConvex_half_iff_isConvexAnalytic.mpr hf).mono hlo hhi

private lemma exists_holomorphic_log_deriv_on_ball {f : ℂ → ℂ}
    (hfA : Complex.IsNormalizedAnalytic f) (hfL : Complex.IsLocallyUnivalent f) :
    ∃ L : ℂ → ℂ, DifferentiableOn ℂ L (Metric.ball 0 1) ∧ L 0 = 0 ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt L (Complex.preSchwarzian f z) z) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, Complex.exp (L z) = deriv f z := by
  have hd_diff : DifferentiableOn ℂ (deriv f) (Metric.ball 0 1) :=
    hfL.differentiableOn.deriv isOpen_ball
  obtain ⟨H, hH⟩ := (hfL.differentiableOn_preSchwarzian).isExactOn_ball
  let L : ℂ → ℂ := fun z ↦ H z - H 0
  have hL : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt L (Complex.preSchwarzian f z) z :=
    fun z hz ↦ (hH z hz).sub_const (H 0)
  have hL0 : L 0 = 0 := sub_self (H 0)
  let k : ℂ → ℂ := fun z ↦ deriv f z * Complex.exp (-L z)
  have hk : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt k 0 z := fun z hz ↦ by
    have hdf : HasDerivAt (deriv f) (deriv (deriv f) z) z :=
      (hd_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    refine (hdf.mul (hL z hz).neg.cexp).congr_deriv ?_
    rw [Complex.preSchwarzian_apply]
    have hne := hfL.deriv_ne_zero hz
    field_simp [hne]
    ring
  have hk0 : k 0 = 1 := by
    simp [k, hL0, hfA.deriv_zero]
  refine ⟨L, fun z hz ↦ (hL z hz).differentiableAt.differentiableWithinAt, hL0, hL, fun z hz ↦ ?_⟩
  have hkz : deriv f z * Complex.exp (-L z) = 1 :=
    (isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) 1).isPreconnected
      (fun w hw ↦ (hk w hw).differentiableAt.differentiableWithinAt)
      (fun w hw ↦ (hk w hw).deriv) hz (mem_ball_self one_pos)).trans hk0
  rw [← one_mul (Complex.exp (L z)), ← hkz, mul_assoc, ← Complex.exp_add, neg_add_cancel,
    Complex.exp_zero, mul_one]

private lemma one_sub_mul_conj_circle_re_ge {z : ℂ} (u : Circle) :
    1 - ‖z‖ ≤ (1 - z * starRingEnd ℂ (u : ℂ)).re := by
  have hnorm : ‖z * starRingEnd ℂ (u : ℂ)‖ = ‖z‖ := by
    rw [norm_mul, norm_conj, Circle.norm_coe, mul_one]
  have hle : (z * starRingEnd ℂ (u : ℂ)).re ≤ ‖z‖ :=
    (Complex.re_le_norm _).trans_eq hnorm
  rw [sub_re, one_re]
  linarith

private lemma one_sub_mul_conj_circle_mem_slitPlane {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (u : Circle) : 1 - z * starRingEnd ℂ (u : ℂ) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  linarith [mem_ball_zero_iff.mp hz, one_sub_mul_conj_circle_re_ge (z := z) u]

private lemma hasDerivAt_integral_neg_clog_circle (μ : Measure Circle) [IsProbabilityMeasure μ]
    {z₀ : ℂ} (hz₀ : z₀ ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt (fun z ↦ ∫ u : Circle, -Complex.log (1 - z * starRingEnd ℂ (u : ℂ)) ∂μ)
      (∫ u : Circle, starRingEnd ℂ (u : ℂ) / (1 - z₀ * starRingEnd ℂ (u : ℂ)) ∂μ) z₀ := by
  have hz₀_lt : ‖z₀‖ < 1 := mem_ball_zero_iff.mp hz₀
  set r : ℝ := (1 + ‖z₀‖) / 2
  have hr_gt : ‖z₀‖ < r := by dsimp [r]; linarith
  have hr_lt : r < 1 := by dsimp [r]; linarith
  have h1mr_pos : 0 < 1 - r := sub_pos.mpr hr_lt
  let F : ℂ → Circle → ℂ := fun z u ↦ -Complex.log (1 - z * starRingEnd ℂ (u : ℂ))
  let F' : ℂ → Circle → ℂ := fun z u ↦ starRingEnd ℂ (u : ℂ) / (1 - z * starRingEnd ℂ (u : ℂ))
  have hF_cont : ∀ {z : ℂ}, z ∈ Metric.ball (0 : ℂ) 1 → Continuous (F z) := fun {z} hz ↦ by
    rw [continuous_iff_continuousAt]
    intro u
    have hc : Continuous (fun v : Circle ↦ 1 - z * starRingEnd ℂ (v : ℂ)) :=
      continuous_const.sub (continuous_const.mul (continuous_conj.comp continuous_subtype_val))
    exact (hc.continuousAt.clog (one_sub_mul_conj_circle_mem_slitPlane hz u)).neg
  have hF'_cont : Continuous (F' z₀) := by
    have hc1 : Continuous (fun v : Circle ↦ starRingEnd ℂ (v : ℂ)) :=
      continuous_conj.comp continuous_subtype_val
    have hc2 : Continuous (fun v : Circle ↦ 1 - z₀ * starRingEnd ℂ (v : ℂ)) :=
      continuous_const.sub (continuous_const.mul hc1)
    exact hc1.div hc2 fun u ↦
      Complex.slitPlane_ne_zero (one_sub_mul_conj_circle_mem_slitPlane hz₀ u)
  have hs : Metric.ball (0 : ℂ) r ∈ 𝓝 z₀ :=
    isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hr_gt)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (bound := fun _ : Circle ↦ (1 - r)⁻¹) hs ?_ ?_ hF'_cont.aestronglyMeasurable ?_
    (integrable_const _) ?_).2
  · filter_upwards [isOpen_ball.mem_nhds hz₀] with z hz
    exact (hF_cont hz).aestronglyMeasurable
  · exact (hF_cont hz₀).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · refine Filter.Eventually.of_forall fun u z hz ↦ ?_
    have hz_lt : ‖z‖ < r := mem_ball_zero_iff.mp hz
    have hre : 1 - r ≤ (1 - z * starRingEnd ℂ (u : ℂ)).re :=
      (by linarith : 1 - r ≤ 1 - ‖z‖).trans (one_sub_mul_conj_circle_re_ge u)
    have hnorm : 1 - r ≤ ‖1 - z * starRingEnd ℂ (u : ℂ)‖ :=
      hre.trans (Complex.re_le_norm _)
    dsimp [F']
    rw [norm_div, norm_conj, Circle.norm_coe, one_div]
    exact inv_anti₀ h1mr_pos hnorm
  · refine Filter.Eventually.of_forall fun u z hz ↦ ?_
    have hz1 : z ∈ Metric.ball (0 : ℂ) 1 := Metric.ball_subset_ball hr_lt.le hz
    have hlin : HasDerivAt (fun w : ℂ ↦ 1 - w * starRingEnd ℂ (u : ℂ))
        (-starRingEnd ℂ (u : ℂ)) z := by
      simpa using ((hasDerivAt_id' z).mul_const (starRingEnd ℂ (u : ℂ))).const_sub 1
    exact (HasDerivAt.clog hlin (one_sub_mul_conj_circle_mem_slitPlane hz1 u)).neg.congr_deriv
      (by dsimp [F']; ring)

private lemma abs_arg_one_sub_mul_conj_circle_le {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (u : Circle) :
    |(1 - z * starRingEnd ℂ (u : ℂ)).arg| ≤ Real.arccos ((1 - ‖z‖) / (1 + ‖z‖)) := by
  set w : ℂ := 1 - z * starRingEnd ℂ (u : ℂ)
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hw_re : 1 - ‖z‖ ≤ w.re := one_sub_mul_conj_circle_re_ge u
  have hw_re_pos : 0 < w.re := by linarith
  have hw_ne : w ≠ 0 := fun h0 ↦ by simp [h0] at hw_re_pos
  have hw_norm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  have hw_norm_le : ‖w‖ ≤ 1 + ‖z‖ := by
    calc ‖1 - z * starRingEnd ℂ (u : ℂ)‖
        ≤ ‖(1 : ℂ)‖ + ‖z * starRingEnd ℂ (u : ℂ)‖ := norm_sub_le _ _
      _ = 1 + ‖z‖ := by rw [norm_one, norm_mul, norm_conj, Circle.norm_coe, mul_one]
  have hcos_ge : (1 - ‖z‖) / (1 + ‖z‖) ≤ Real.cos w.arg := by
    rw [Complex.cos_arg hw_ne]
    calc (1 - ‖z‖) / (1 + ‖z‖)
        ≤ (1 - ‖z‖) / ‖w‖ :=
          div_le_div_of_nonneg_left (by linarith) hw_norm_pos hw_norm_le
      _ ≤ w.re / ‖w‖ := div_le_div_of_nonneg_right hw_re hw_norm_pos.le
  have harg_le_pi : |w.arg| ≤ Real.pi := Complex.abs_arg_le_pi w
  have hcos_abs : Real.cos |w.arg| = Real.cos w.arg := Real.cos_abs w.arg
  rw [← Real.arccos_cos (abs_nonneg w.arg) harg_le_pi, hcos_abs]
  exact Real.arccos_le_arccos hcos_ge

private lemma third_mul_preSchwarzian_eq_integral_of_herglotz (μ : Measure Circle)
    [IsProbabilityMeasure μ] {f : ℂ → ℂ} {w : ℂ} (hwB : w ∈ Metric.ball (0 : ℂ) 1)
    (hw0 : w ≠ 0)
    (hpw : 1 + (2 / 3 : ℂ) * (w * Complex.preSchwarzian f w) = μ.herglotzTransform w) :
    (1 / 3 : ℂ) * Complex.preSchwarzian f w =
      ∫ u : Circle, starRingEnd ℂ (u : ℂ) / (1 - w * starRingEnd ℂ (u : ℂ)) ∂μ := by
  rw [Complex.herglotzTransform_eq_integral_conj] at hpw
  have h1_int : Integrable (fun _ : Circle ↦ (1 : ℂ)) μ := integrable_const 1
  have hker_int : Integrable (fun u : Circle ↦
      (1 + w * starRingEnd ℂ (u : ℂ)) / (1 - w * starRingEnd ℂ (u : ℂ))) μ := by
    refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
    have hc : Continuous (fun u : Circle ↦ starRingEnd ℂ (u : ℂ)) :=
      continuous_conj.comp continuous_subtype_val
    exact (continuous_const.add (continuous_const.mul hc)).div
      (continuous_const.sub (continuous_const.mul hc)) fun u ↦
        Complex.slitPlane_ne_zero (one_sub_mul_conj_circle_mem_slitPlane hwB u)
  have h1_eval : (∫ _ : Circle, (1 : ℂ) ∂μ) = 1 := by
    simp [Measure.real]
  have hsub : (2 * w) * ((1 / 3 : ℂ) * Complex.preSchwarzian f w) =
      ∫ u : Circle,
        ((1 + w * starRingEnd ℂ (u : ℂ)) / (1 - w * starRingEnd ℂ (u : ℂ)) - 1) ∂μ := by
    have hdiff := integral_sub hker_int h1_int
    rw [← hpw, h1_eval] at hdiff
    exact (by ring :
      (2 * w) * ((1 / 3 : ℂ) * Complex.preSchwarzian f w) =
        1 + (2 / 3 : ℂ) * (w * Complex.preSchwarzian f w) - 1).trans hdiff.symm
  have hker_eq : (fun u : Circle ↦
      (1 + w * starRingEnd ℂ (u : ℂ)) / (1 - w * starRingEnd ℂ (u : ℂ)) - 1) =
      fun u : Circle ↦ (2 * w) * (starRingEnd ℂ (u : ℂ) / (1 - w * starRingEnd ℂ (u : ℂ))) := by
    ext u
    have hne := Complex.slitPlane_ne_zero (one_sub_mul_conj_circle_mem_slitPlane hwB u)
    field_simp [hne]
    ring
  rw [hker_eq, MeasureTheory.integral_const_mul] at hsub
  exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hw0) hsub

/-- **Ozaki–Kaplan close-to-convexity theorem:** every function `f` in the Ozaki class
`IsOzakiClass lam` (`-1 / 2 < lam ≤ 1`) belongs to `Complex.IsCloseToConvex` (specifically with
angle `0`, witnessed by the convex primitive of `(f')^(2/3)`). -/
theorem IsOzakiClass.isCloseToConvex {lam : ℝ} {f : ℂ → ℂ} (hf : IsOzakiClass lam f) :
    Complex.IsCloseToConvex f := by
  have hf1 : IsOzakiClass 1 f := hf.mono hf.lam_le_one le_rfl
  obtain ⟨L, hL_diff, hL0, hL_deriv, hL_exp⟩ :=
    exists_holomorphic_log_deriv_on_ball hf1.isNormalizedAnalytic hf1.isLocallyUnivalent
  have hg'_diff : DifferentiableOn ℂ (fun z ↦ Complex.exp ((2 / 3 : ℂ) * L z))
      (Metric.ball 0 1) :=
    (hL_diff.const_mul (2 / 3 : ℂ)).cexp
  obtain ⟨G, hG⟩ := hg'_diff.isExactOn_ball
  let g : ℂ → ℂ := fun z ↦ G z - G 0
  have hg_hasDeriv : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt g (Complex.exp ((2 / 3 : ℂ) * L z)) z :=
    fun z hz ↦ (hG z hz).sub_const (G 0)
  have hg_deriv : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv g z = Complex.exp ((2 / 3 : ℂ) * L z) :=
    fun z hz ↦ (hg_hasDeriv z hz).deriv
  have hg_norm : Complex.IsNormalizedAnalytic g := by
    rw [Complex.isNormalizedAnalytic_iff]
    refine ⟨fun z hz ↦ (hg_hasDeriv z hz).differentiableAt.differentiableWithinAt,
      sub_self (G 0), ?_⟩
    rw [hg_deriv 0 (mem_ball_self one_pos), hL0, mul_zero, Complex.exp_zero]
  have hg_d2 : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      deriv (deriv g) z / deriv g z = (2 / 3 : ℂ) * Complex.preSchwarzian f z := fun z hz ↦ by
    have hev : deriv g =ᶠ[𝓝 z] fun w ↦ Complex.exp ((2 / 3 : ℂ) * L w) := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw using hg_deriv w hw
    have hd : HasDerivAt (fun w ↦ Complex.exp ((2 / 3 : ℂ) * L w))
        (Complex.exp ((2 / 3 : ℂ) * L z) * ((2 / 3 : ℂ) * Complex.preSchwarzian f z)) z :=
      ((hL_deriv z hz).const_mul (2 / 3 : ℂ)).cexp
    rw [hev.deriv_eq, hd.deriv, hg_deriv z hz,
      mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]
  have hg_conv : Complex.IsConvexAnalytic g := by
    rw [Complex.isConvexAnalytic_iff]
    refine ⟨hg_norm, fun z hz ↦ by rw [hg_deriv z hz]; exact Complex.exp_ne_zero _, fun z hz ↦ ?_⟩
    have hid : 1 + z * deriv (deriv g) z / deriv g z =
        (1 / 3 : ℂ) + (2 / 3 : ℂ) * (1 + z * Complex.preSchwarzian f z) := by
      rw [mul_div_assoc, hg_d2 z hz]
      ring
    have hre := hf1.re_one_add_mul_preSchwarzian_gt hz
    have hcalc : (1 + z * deriv (deriv g) z / deriv g z).re =
        1 / 3 + 2 / 3 * (1 + z * Complex.preSchwarzian f z).re := by
      rw [hid, add_re, show (1 / 3 : ℂ) = ((1 / 3 : ℝ) : ℂ) by push_cast; ring,
        show (2 / 3 : ℂ) = ((2 / 3 : ℝ) : ℂ) by push_cast; ring, ofReal_re, re_ofReal_mul]
    rw [hcalc]
    linarith
  let p : ℂ → ℂ := fun z ↦ 1 + (2 / 3 : ℂ) * (z * Complex.preSchwarzian f z)
  have hp_car : Complex.IsNormalizedCaratheodory p := by
    rw [Complex.isNormalizedCaratheodory_iff, Complex.isCaratheodoryOnDisc_iff]
    refine ⟨⟨?_, fun z hz ↦ ?_⟩, by simp [p]⟩
    · exact (differentiableOn_const 1).add
        ((differentiableOn_id.mul hf1.isLocallyUnivalent.differentiableOn_preSchwarzian).const_mul
          (2 / 3 : ℂ))
    · have hre := hf1.re_one_add_mul_preSchwarzian_gt hz
      have hcalc : (p z).re = 1 / 3 + 2 / 3 * (1 + z * Complex.preSchwarzian f z).re := by
        have hp_eq : p z = (1 / 3 : ℂ) + (2 / 3 : ℂ) * (1 + z * Complex.preSchwarzian f z) := by
          dsimp [p]; ring
        rw [hp_eq, add_re, show (1 / 3 : ℂ) = ((1 / 3 : ℝ) : ℂ) by push_cast; ring,
          show (2 / 3 : ℂ) = ((2 / 3 : ℝ) : ℂ) by push_cast; ring, ofReal_re, re_ofReal_mul]
      rw [hcalc]
      linarith
  obtain ⟨μ, hμ_prob, hp_rep⟩ := Complex.exists_isProbabilityMeasure_herglotzTransform_eq hp_car
  let Q : ℂ → ℂ := fun z ↦ ∫ u : Circle, -Complex.log (1 - z * starRingEnd ℂ (u : ℂ)) ∂μ
  have hQ0 : Q 0 = 0 := by simp [Q]
  have hdiff_zero : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt (fun w ↦ (1 / 3 : ℂ) * L w - Q w) 0 z := fun z hz ↦ by
    have hdL : HasDerivAt (fun w ↦ (1 / 3 : ℂ) * L w)
        ((1 / 3 : ℂ) * Complex.preSchwarzian f z) z :=
      (hL_deriv z hz).const_mul (1 / 3 : ℂ)
    have hdQ : HasDerivAt Q
        (∫ u : Circle, starRingEnd ℂ (u : ℂ) / (1 - z * starRingEnd ℂ (u : ℂ)) ∂μ) z :=
      hasDerivAt_integral_neg_clog_circle μ hz
    refine (hdL.sub hdQ).congr_deriv ?_
    suffices h_eq : (1 / 3 : ℂ) * Complex.preSchwarzian f z =
        ∫ u : Circle, starRingEnd ℂ (u : ℂ) / (1 - z * starRingEnd ℂ (u : ℂ)) ∂μ from
      sub_eq_zero.mpr h_eq
    by_cases hz0 : z = 0
    · subst hz0
      have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
      have hcont_lhs : ContinuousAt (fun w ↦ (1 / 3 : ℂ) * Complex.preSchwarzian f w) 0 :=
        ((hf1.isLocallyUnivalent.differentiableOn_preSchwarzian.const_mul
          (1 / 3 : ℂ)).continuousOn.continuousAt (isOpen_ball.mem_nhds h0_mem))
      have hcont_rhs : ContinuousAt
          (fun w ↦ ∫ u : Circle, starRingEnd ℂ (u : ℂ) / (1 - w * starRingEnd ℂ (u : ℂ)) ∂μ) 0 := by
        have hQ_diff : DifferentiableOn ℂ Q (Metric.ball 0 1) := fun w hw ↦
          (hasDerivAt_integral_neg_clog_circle μ hw).differentiableAt.differentiableWithinAt
        have hQ_deriv_eq : deriv Q =ᶠ[𝓝 (0 : ℂ)]
            fun w ↦ ∫ u : Circle, starRingEnd ℂ (u : ℂ) / (1 - w * starRingEnd ℂ (u : ℂ)) ∂μ := by
          filter_upwards [isOpen_ball.mem_nhds h0_mem] with w hw
          exact (hasDerivAt_integral_neg_clog_circle μ hw).deriv
        exact ((hQ_diff.deriv isOpen_ball).continuousOn.continuousAt
          (isOpen_ball.mem_nhds h0_mem)).congr hQ_deriv_eq
      have hev : (fun w ↦ ∫ u : Circle,
          starRingEnd ℂ (u : ℂ) / (1 - w * starRingEnd ℂ (u : ℂ)) ∂μ) =ᶠ[𝓝[≠] (0 : ℂ)]
          fun w ↦ (1 / 3 : ℂ) * Complex.preSchwarzian f w := by
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (isOpen_ball.mem_nhds h0_mem)] with w hw0 hwB
        exact (third_mul_preSchwarzian_eq_integral_of_herglotz μ hwB hw0 (hp_rep w hwB)).symm
      exact tendsto_nhds_unique (hcont_lhs.tendsto.mono_left nhdsWithin_le_nhds)
        ((hcont_rhs.tendsto.mono_left nhdsWithin_le_nhds).congr' hev)
    · exact third_mul_preSchwarzian_eq_integral_of_herglotz μ hz hz0 (hp_rep z hz)
  have hLQ_eq : ∀ z ∈ Metric.ball (0 : ℂ) 1, (1 / 3 : ℂ) * L z = Q z := fun z hz ↦ by
    have h0 := (isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) 1).isPreconnected
      (fun w hw ↦ (hdiff_zero w hw).differentiableAt.differentiableWithinAt)
      (fun w hw ↦ (hdiff_zero w hw).deriv) hz (mem_ball_self one_pos))
    rw [hL0, mul_zero, hQ0, sub_zero] at h0
    exact sub_eq_zero.mp h0
  rw [Complex.isCloseToConvex_iff]
  refine ⟨hf1.isNormalizedAnalytic, g, hg_conv, fun z hz ↦ ?_⟩
  have hquot : deriv f z / deriv g z = Complex.exp ((1 / 3 : ℂ) * L z) := by
    rw [← hL_exp z hz, hg_deriv z hz, ← Complex.exp_sub]
    congr 1
    ring
  rw [hquot, Complex.exp_re]
  have him_lt : |((1 / 3 : ℂ) * L z).im| < Real.pi / 2 := by
    have hF_int : Integrable (fun u : Circle ↦ -Complex.log (1 - z * starRingEnd ℂ (u : ℂ))) μ := by
      refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
      rw [continuous_iff_continuousAt]
      intro u
      have hc : Continuous (fun v : Circle ↦ 1 - z * starRingEnd ℂ (v : ℂ)) :=
        continuous_const.sub (continuous_const.mul (continuous_conj.comp continuous_subtype_val))
      exact (hc.continuousAt.clog (one_sub_mul_conj_circle_mem_slitPlane hz u)).neg
    have him_eq : ((1 / 3 : ℂ) * L z).im =
        ∫ u : Circle, -(1 - z * starRingEnd ℂ (u : ℂ)).arg ∂μ := by
      rw [hLQ_eq z hz]
      have hcomm := Complex.imCLM.integral_comp_comm hF_int
      simpa [Q, Complex.log_im] using hcomm.symm
    rw [him_eq]
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    set B : ℝ := Real.arccos ((1 - ‖z‖) / (1 + ‖z‖))
    have hB_lt : B < Real.pi / 2 := by
      rw [← Real.arccos_zero]
      exact Real.arccos_lt_arccos (by linarith) (div_pos (by linarith) (by positivity))
        ((div_le_one (by positivity)).mpr (by linarith [norm_nonneg z]))
    have hnorm_int :
        ‖∫ u : Circle, -(1 - z * starRingEnd ℂ (u : ℂ)).arg ∂μ‖ ≤
          ∫ u : Circle, ‖-(1 - z * starRingEnd ℂ (u : ℂ)).arg‖ ∂μ :=
      norm_integral_le_integral_norm _
    rw [Real.norm_eq_abs] at hnorm_int
    calc |∫ u : Circle, -(1 - z * starRingEnd ℂ (u : ℂ)).arg ∂μ|
        ≤ ∫ u : Circle, ‖-(1 - z * starRingEnd ℂ (u : ℂ)).arg‖ ∂μ := hnorm_int
      _ ≤ ∫ _ : Circle, B ∂μ := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
            (integrable_const B) (Filter.Eventually.of_forall fun u ↦ ?_)
          change ‖-(1 - z * starRingEnd ℂ (u : ℂ)).arg‖ ≤ B
          rw [Real.norm_eq_abs, abs_neg]
          exact abs_arg_one_sub_mul_conj_circle_le hz u
      _ = B := by simp [Measure.real]
      _ < Real.pi / 2 := hB_lt
  rw [abs_lt] at him_lt
  exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨him_lt.1, him_lt.2⟩)

/-- **Ozaki univalence theorem:** every function `f` in `IsOzakiClass lam` (`-1 / 2 < lam ≤ 1`)
is univalent (`Complex.IsSchlicht`). -/
theorem IsOzakiClass.isSchlicht {lam : ℝ} {f : ℂ → ℂ} (hf : IsOzakiClass lam f) :
    Complex.IsSchlicht f :=
  hf.isCloseToConvex.isSchlicht

/-- Every function in `IsOzakiCloseToConvex lam` belongs to `Complex.IsCloseToConvex`. -/
theorem IsOzakiCloseToConvex.isCloseToConvex {lam : ℝ} {f : ℂ → ℂ}
    (hf : IsOzakiCloseToConvex lam f) : Complex.IsCloseToConvex f :=
  hf.isOzakiClass.isCloseToConvex

/-- Every function in `IsOzakiCloseToConvex lam` is univalent (`Complex.IsSchlicht`). -/
theorem IsOzakiCloseToConvex.isSchlicht {lam : ℝ} {f : ℂ → ℂ}
    (hf : IsOzakiCloseToConvex lam f) : Complex.IsSchlicht f :=
  hf.isOzakiClass.isSchlicht

end OzakiClasses

/-! ### Section 3: Subordination and Schwarz representation for $\mathcal{F}(\lambda)$ -/

section SubordinationRepresentation

/-- The dominant rational map `z ↦ (1 + 2 * lam * z) / (1 - z)` appearing in the subordination
characterization of $\mathcal{F}(\lambda)$ and $\mathcal{F}_0(\lambda)$. -/
@[expose] noncomputable def ozakiDominant (lam : ℝ) (z : ℂ) : ℂ :=
  (1 + 2 * (lam : ℂ) * z) / (1 - z)

/-- Definitional formula for `ozakiDominant`. -/
theorem ozakiDominant_def (lam : ℝ) :
    ozakiDominant lam = fun z ↦ (1 + 2 * (lam : ℂ) * z) / (1 - z) := rfl

/-- Pointwise evaluation formula for `ozakiDominant`. -/
@[simp, grind =]
theorem ozakiDominant_apply (lam : ℝ) (z : ℂ) :
    ozakiDominant lam z = (1 + 2 * (lam : ℂ) * z) / (1 - z) := rfl

/-- At `z = 0`, `ozakiDominant lam 0 = 1`. -/
theorem ozakiDominant_zero (lam : ℝ) : ozakiDominant lam 0 = 1 := by simp

private lemma one_sub_ne_zero_of_mem_ball {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 - z ≠ 0 := by
  intro h0
  have hlt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hz1 : z = 1 := (sub_eq_zero.mp h0).symm
  rw [hz1, norm_one] at hlt
  exact lt_irrefl 1 hlt

/-- `ozakiDominant lam` is complex differentiable on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_ozakiDominant (lam : ℝ) :
    DifferentiableOn ℂ (ozakiDominant lam) (Metric.ball 0 1) := by
  refine ((differentiableOn_const 1).add
    (differentiableOn_id.const_mul (2 * (lam : ℂ)))).div
    ((differentiableOn_const 1).sub differentiableOn_id) fun z hz ↦ ?_
  exact one_sub_ne_zero_of_mem_ball hz

/-- When `-1 / 2 < lam`, `ozakiDominant lam` is injective on `Metric.ball (0 : ℂ) 1`. -/
theorem injOn_ozakiDominant {lam : ℝ} (hlam : (-1 / 2 : ℝ) < lam) :
    Set.InjOn (ozakiDominant lam) (Metric.ball 0 1) := by
  intro z₁ hz₁ z₂ hz₂ heq
  have h1 : 1 - z₁ ≠ 0 := one_sub_ne_zero_of_mem_ball hz₁
  have h2 : 1 - z₂ ≠ 0 := one_sub_ne_zero_of_mem_ball hz₂
  rw [ozakiDominant_apply, ozakiDominant_apply, div_eq_div_iff h1 h2] at heq
  have hfac : (1 + 2 * (lam : ℂ)) * (z₁ - z₂) = 0 := by linear_combination heq
  have hlamc : (1 + 2 * (lam : ℂ)) ≠ 0 := by
    have hpos : (0 : ℝ) < 1 + 2 * lam := by linarith
    have hre : (1 + 2 * (lam : ℂ)).re = 1 + 2 * lam := by norm_cast
    intro h0
    rw [h0, zero_re] at hre
    linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hlamc)

/-- Real-part identity for `ozakiDominant lam` on `Metric.ball (0 : ℂ) 1`:
`(ozakiDominant lam z).re = 1 / 2 - lam + (1 / 2 + lam) * (1 - ‖z‖ ^ 2) / ‖1 - z‖ ^ 2`. -/
theorem ozakiDominant_re_eq {lam : ℝ} {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (ozakiDominant lam z).re =
      1 / 2 - lam + (1 / 2 + lam) * (1 - ‖z‖ ^ 2) / ‖1 - z‖ ^ 2 := by
  have h1 : 1 - z ≠ 0 := one_sub_ne_zero_of_mem_ball hz
  rw [ozakiDominant_apply, div_re]
  have hn_pos : 0 < ‖1 - z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h1)
  have hid :
      (1 + 2 * (lam : ℂ) * z).re * (1 - z).re + (1 + 2 * (lam : ℂ) * z).im * (1 - z).im =
        (1 / 2 - lam) * ‖1 - z‖ ^ 2 + (1 / 2 + lam) * (1 - ‖z‖ ^ 2) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.normSq_apply]
    simp only [add_re, add_im, sub_re, sub_im, mul_re, mul_im, one_re, one_im, ofReal_re,
      ofReal_im, re_ofNat, im_ofNat]
    ring
  rw [show Complex.normSq (1 - z) = ‖1 - z‖ ^ 2 from Complex.normSq_eq_norm_sq (1 - z),
    ← add_div, hid]
  field_simp [hn_pos.ne']

/-- The associated Schwarz function `ozakiSchwarzMap lam f z` defined by
`(z * Complex.preSchwarzian f z) / ((1 + 2 * lam : ℂ) + z * Complex.preSchwarzian f z)`. -/
@[expose] noncomputable def ozakiSchwarzMap (lam : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (z * Complex.preSchwarzian f z) / ((1 + 2 * (lam : ℂ)) + z * Complex.preSchwarzian f z)

/-- Definitional formula for `ozakiSchwarzMap`. -/
theorem ozakiSchwarzMap_def (lam : ℝ) (f : ℂ → ℂ) :
    ozakiSchwarzMap lam f = fun z ↦
      (z * Complex.preSchwarzian f z) / ((1 + 2 * (lam : ℂ)) + z * Complex.preSchwarzian f z) :=
  rfl

/-- Pointwise evaluation formula for `ozakiSchwarzMap`. -/
@[simp, grind =]
theorem ozakiSchwarzMap_apply (lam : ℝ) (f : ℂ → ℂ) (z : ℂ) :
    ozakiSchwarzMap lam f z =
      (z * Complex.preSchwarzian f z) / ((1 + 2 * (lam : ℂ)) + z * Complex.preSchwarzian f z) :=
  rfl

/-- At `z = 0`, `ozakiSchwarzMap lam f 0 = 0`. -/
theorem ozakiSchwarzMap_zero (lam : ℝ) (f : ℂ → ℂ) : ozakiSchwarzMap lam f 0 = 0 := by simp

/-- The reduced holomorphic function `phi(z) = P_f(z) / ((1 + 2 * lam) + z * P_f(z))`
satisfying `omega(z) = z * phi(z)` and `P_f(z) = (1 + 2 * lam) * phi(z) / (1 - z * phi(z))`. -/
@[expose] noncomputable def ozakiReducedFunction (lam : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  Complex.preSchwarzian f z / ((1 + 2 * (lam : ℂ)) + z * Complex.preSchwarzian f z)

/-- Definitional formula for `ozakiReducedFunction`. -/
theorem ozakiReducedFunction_def (lam : ℝ) (f : ℂ → ℂ) :
    ozakiReducedFunction lam f = fun z ↦
      Complex.preSchwarzian f z / ((1 + 2 * (lam : ℂ)) + z * Complex.preSchwarzian f z) :=
  rfl

/-- Pointwise evaluation formula for `ozakiReducedFunction`. -/
@[simp, grind =]
theorem ozakiReducedFunction_apply (lam : ℝ) (f : ℂ → ℂ) (z : ℂ) :
    ozakiReducedFunction lam f z =
      Complex.preSchwarzian f z / ((1 + 2 * (lam : ℂ)) + z * Complex.preSchwarzian f z) :=
  rfl

/-- Factorization `ozakiSchwarzMap lam f z = z * ozakiReducedFunction lam f z`. -/
theorem ozakiSchwarzMap_eq_mul_ozakiReducedFunction (lam : ℝ) (f : ℂ → ℂ) (z : ℂ) :
    ozakiSchwarzMap lam f z = z * ozakiReducedFunction lam f z := by
  rw [ozakiSchwarzMap_apply, ozakiReducedFunction_apply, mul_div_assoc]

/-- For `IsOzakiClass lam f`, the common denominator `(1 + 2 * lam) + z * preSchwarzian f z`
has strictly positive real part `> 1 / 2 + lam > 0` and is therefore nonzero throughout
`Metric.ball (0 : ℂ) 1`. -/
theorem IsOzakiClass.one_add_two_mul_lam_add_mul_preSchwarzian_ne_zero {lam : ℝ} {f : ℂ → ℂ}
    (hf : IsOzakiClass lam f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (1 + 2 * (lam : ℂ)) + z * Complex.preSchwarzian f z ≠ 0 := by
  have hre : 1 / 2 + lam < ((1 + 2 * (lam : ℂ)) + z * Complex.preSchwarzian f z).re := by
    have hid : (1 + 2 * (lam : ℂ)) + z * Complex.preSchwarzian f z =
        2 * (lam : ℂ) + (1 + z * Complex.preSchwarzian f z) := by ring
    rw [hid, add_re, show (2 * (lam : ℂ)).re = 2 * lam by norm_cast]
    linarith [hf.re_one_add_mul_preSchwarzian_gt hz]
  have hpos : 0 < ((1 + 2 * (lam : ℂ)) + z * Complex.preSchwarzian f z).re := by
    linarith [hf.neg_half_lt_lam]
  intro h0
  rw [h0, zero_re] at hpos
  exact lt_irrefl 0 hpos

/-- For `IsOzakiClass lam f`, `ozakiSchwarzMap lam f` belongs to `Complex.IsSchwarzMap`. -/
theorem IsOzakiClass.isSchwarzMap_ozakiSchwarzMap {lam : ℝ} {f : ℂ → ℂ}
    (hf : IsOzakiClass lam f) : Complex.IsSchwarzMap (ozakiSchwarzMap lam f) := by
  rw [Complex.isSchwarzMap_iff]
  refine ⟨?_, ?_, ozakiSchwarzMap_zero lam f⟩
  · have hnum : DifferentiableOn ℂ (fun z ↦ z * Complex.preSchwarzian f z) (Metric.ball 0 1) :=
      differentiableOn_id.mul hf.isLocallyUnivalent.differentiableOn_preSchwarzian
    exact hnum.div ((differentiableOn_const _).add hnum)
      fun z hz ↦ hf.one_add_two_mul_lam_add_mul_preSchwarzian_ne_zero hz
  · intro z hz
    rw [mem_ball_zero_iff, ozakiSchwarzMap_apply, norm_div]
    have hden_ne := hf.one_add_two_mul_lam_add_mul_preSchwarzian_ne_zero hz
    have hden_pos : 0 < ‖(1 + 2 * (lam : ℂ)) + z * Complex.preSchwarzian f z‖ :=
      norm_pos_iff.mpr hden_ne
    rw [div_lt_one hden_pos, ← sq_lt_sq₀ (norm_nonneg _) hden_pos.le, ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq]
    set q : ℂ := z * Complex.preSchwarzian f z
    have hre_q : -1 / 2 - lam < q.re := by
      have h := hf.re_one_add_mul_preSchwarzian_gt hz
      rw [add_re, one_re] at h
      linarith
    have h1lam : 0 < 1 + 2 * lam := hf.one_add_two_mul_lam_pos
    have hdiff_sq :
        Complex.normSq ((1 + 2 * (lam : ℂ)) + q) - Complex.normSq q =
          (1 + 2 * lam) * (1 + 2 * lam + 2 * q.re) := by
      simp only [Complex.normSq_apply, add_re, add_im, one_re, one_im, mul_re, mul_im,
        ofReal_re, ofReal_im, re_ofNat, im_ofNat]
      ring
    have hpos_diff : 0 < Complex.normSq ((1 + 2 * (lam : ℂ)) + q) - Complex.normSq q := by
      rw [hdiff_sq]
      exact mul_pos h1lam (by linarith)
    linarith

/-- For `IsOzakiClass lam f`, `1 + z * preSchwarzian f z` is subordinated to `ozakiDominant lam`
via `ozakiSchwarzMap lam f`. -/
theorem IsOzakiClass.one_add_mul_preSchwarzian_eq_ozakiDominant_comp {lam : ℝ} {f : ℂ → ℂ}
    (hf : IsOzakiClass lam f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 + z * Complex.preSchwarzian f z = ozakiDominant lam (ozakiSchwarzMap lam f z) := by
  have hden := hf.one_add_two_mul_lam_add_mul_preSchwarzian_ne_zero hz
  have h1ω : 1 - ozakiSchwarzMap lam f z ≠ 0 :=
    one_sub_ne_zero_of_mem_ball (hf.isSchwarzMap_ozakiSchwarzMap.mapsTo hz)
  rw [ozakiDominant_apply, ozakiSchwarzMap_apply]
  have hid : 1 - z * Complex.preSchwarzian f z /
      ((1 + 2 * (lam : ℂ)) + z * Complex.preSchwarzian f z) =
      (1 + 2 * (lam : ℂ)) / ((1 + 2 * (lam : ℂ)) + z * Complex.preSchwarzian f z) := by
    field_simp [hden]
    ring
  rw [hid]
  have hden1 : (1 + 2 * (lam : ℂ)) ≠ 0 := by
    have hpos : 0 < 1 + 2 * lam := hf.one_add_two_mul_lam_pos
    intro h0
    have hre : (1 + 2 * (lam : ℂ)).re = 1 + 2 * lam := by norm_cast
    rw [h0, zero_re] at hre
    linarith
  field_simp [hden, h1ω, hden1]
  ring

/-- Subordination characterization of `IsOzakiClass lam f`: `1 + z * preSchwarzian f z` is
subordinate to `ozakiDominant lam`. -/
theorem IsOzakiClass.isSubordinate_ozakiDominant {lam : ℝ} {f : ℂ → ℂ} (hf : IsOzakiClass lam f) :
    Complex.IsSubordinate (fun z ↦ 1 + z * Complex.preSchwarzian f z) (ozakiDominant lam) := by
  rw [Complex.isSubordinate_iff]
  exact ⟨ozakiSchwarzMap lam f, hf.isSchwarzMap_ozakiSchwarzMap,
    fun z hz ↦ hf.one_add_mul_preSchwarzian_eq_ozakiDominant_comp hz⟩

/-- Conversely, if `-1 / 2 < lam ≤ 1`, `f` is normalized analytic and locally univalent, and
`z ↦ 1 + z * preSchwarzian f z` is subordinate to `ozakiDominant lam`, then `IsOzakiClass lam f`. -/
theorem isOzakiClass_iff_isSubordinate_ozakiDominant {lam : ℝ} (hlo : (-1 / 2 : ℝ) < lam)
    (hhi : lam ≤ 1) {f : ℂ → ℂ} :
    IsOzakiClass lam f ↔
      Complex.IsNormalizedAnalytic f ∧ Complex.IsLocallyUnivalent f ∧
        Complex.IsSubordinate (fun z ↦ 1 + z * Complex.preSchwarzian f z) (ozakiDominant lam) := by
  refine ⟨fun hf ↦ ⟨hf.isNormalizedAnalytic, hf.isLocallyUnivalent, hf.isSubordinate_ozakiDominant⟩,
    ?_⟩
  rintro ⟨hfA, hfL, hsub⟩
  rw [Complex.isSubordinate_iff] at hsub
  obtain ⟨ω, hω, heq⟩ := hsub
  refine ⟨hlo, hhi, hfA, hfL, fun z hz ↦ ?_⟩
  have heqz : 1 + z * Complex.preSchwarzian f z = ozakiDominant lam (ω z) := heq hz
  rw [heqz, ozakiDominant_re_eq (hω.mapsTo hz)]
  have hω1 : ‖ω z‖ < 1 := mem_ball_zero_iff.mp (hω.mapsTo hz)
  have h1ω_pos : 0 < ‖1 - ω z‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (one_sub_ne_zero_of_mem_ball (hω.mapsTo hz)))
  have hterm : 0 < (1 / 2 + lam) * (1 - ‖ω z‖ ^ 2) / ‖1 - ω z‖ ^ 2 := by
    have hnum : 0 < (1 / 2 + lam) * (1 - ‖ω z‖ ^ 2) :=
      mul_pos (by linarith) (by nlinarith [norm_nonneg (ω z)])
    exact div_pos hnum h1ω_pos
  linarith

/-- For `IsOzakiClass lam f`, `ozakiReducedFunction lam f` agrees with
`dslope (ozakiSchwarzMap lam f) 0` on `Metric.ball (0 : ℂ) 1` (and in fact everywhere on `ℂ`). -/
theorem IsOzakiClass.ozakiReducedFunction_eq_dslope {lam : ℝ} {f : ℂ → ℂ}
    (hf : IsOzakiClass lam f) :
    ozakiReducedFunction lam f = dslope (ozakiSchwarzMap lam f) 0 := by
  ext z
  by_cases hz0 : z = 0
  · subst hz0
    rw [dslope_same, ozakiReducedFunction_apply, zero_mul, add_zero]
    have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
    have hpre : DifferentiableAt ℂ (Complex.preSchwarzian f) 0 :=
      hf.isLocallyUnivalent.differentiableOn_preSchwarzian.differentiableAt
        (isOpen_ball.mem_nhds h0)
    have hnum : HasDerivAt (fun w : ℂ ↦ w * Complex.preSchwarzian f w)
        (Complex.preSchwarzian f 0) 0 := by
      have hm := (hasDerivAt_id' (0 : ℂ)).mul hpre.hasDerivAt
      exact hm.congr_deriv (by simp)
    have hden : HasDerivAt (fun w : ℂ ↦ (1 + 2 * (lam : ℂ)) + w * Complex.preSchwarzian f w)
        (Complex.preSchwarzian f 0) 0 :=
      (hnum.const_add (1 + 2 * (lam : ℂ)))
    have hden0 : (1 + 2 * (lam : ℂ)) + (0 : ℂ) * Complex.preSchwarzian f 0 ≠ 0 := by
      simpa using hf.one_add_two_mul_lam_add_mul_preSchwarzian_ne_zero h0
    have hquot : HasDerivAt (ozakiSchwarzMap lam f)
        ((Complex.preSchwarzian f 0 * ((1 + 2 * (lam : ℂ)) + 0 * Complex.preSchwarzian f 0) -
            0 * Complex.preSchwarzian f 0 * Complex.preSchwarzian f 0) /
          ((1 + 2 * (lam : ℂ)) + 0 * Complex.preSchwarzian f 0) ^ 2) 0 :=
      hnum.div hden hden0
    rw [hquot.deriv]
    have hden0' : (1 + 2 * (lam : ℂ)) ≠ 0 := by simpa using hden0
    field_simp [hden0']
    ring
  · rw [dslope_of_ne _ hz0, slope_def_field, ozakiSchwarzMap_zero, sub_zero, sub_zero,
      ozakiSchwarzMap_eq_mul_ozakiReducedFunction, mul_div_cancel_left₀ _ hz0]

/-- `ozakiReducedFunction lam f` is complex differentiable on `Metric.ball (0 : ℂ) 1`. -/
theorem IsOzakiClass.differentiableOn_ozakiReducedFunction {lam : ℝ} {f : ℂ → ℂ}
    (hf : IsOzakiClass lam f) :
    DifferentiableOn ℂ (ozakiReducedFunction lam f) (Metric.ball 0 1) :=
  hf.isLocallyUnivalent.differentiableOn_preSchwarzian.div
    ((differentiableOn_const _).add
      (differentiableOn_id.mul hf.isLocallyUnivalent.differentiableOn_preSchwarzian))
    fun _ hz ↦ hf.one_add_two_mul_lam_add_mul_preSchwarzian_ne_zero hz

/-- Schwarz-lemma bound for the reduced function: for `IsOzakiClass lam f`,
`‖ozakiReducedFunction lam f z‖ ≤ 1` throughout `Metric.ball (0 : ℂ) 1`. -/
theorem IsOzakiClass.norm_ozakiReducedFunction_le_one {lam : ℝ} {f : ℂ → ℂ}
    (hf : IsOzakiClass lam f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖ozakiReducedFunction lam f z‖ ≤ 1 := by
  rw [hf.ozakiReducedFunction_eq_dslope]
  exact hf.isSchwarzMap_ozakiSchwarzMap.norm_dslope_le_one hz

/-- Evaluation at `0`: `ozakiReducedFunction lam f 0 = preSchwarzian f 0 / (1 + 2 * lam)`. -/
theorem ozakiReducedFunction_zero (lam : ℝ) (f : ℂ → ℂ) :
    ozakiReducedFunction lam f 0 = Complex.preSchwarzian f 0 / (1 + 2 * (lam : ℂ)) := by
  simp [ozakiReducedFunction_apply]

/-- When `deriv (deriv f) 0 = 0`, `ozakiReducedFunction lam f` vanishes at `0`. -/
theorem ozakiReducedFunction_zero_eq_zero {lam : ℝ} {f : ℂ → ℂ}
    (hd2 : deriv (deriv f) 0 = 0) : ozakiReducedFunction lam f 0 = 0 := by
  simp [ozakiReducedFunction_apply, hd2]

/-- Strictly inside the unit disc: when `IsOzakiClass lam f` and `deriv (deriv f) 0 = 0`,
`ozakiReducedFunction lam f` maps `Metric.ball 0 1` into `Metric.ball 0 1` and is therefore
itself a `Complex.IsSchwarzMap` (in particular `‖ozakiReducedFunction lam f z‖ ≤ ‖z‖`). -/
theorem IsOzakiClass.isSchwarzMap_ozakiReducedFunction_of_deriv_deriv_zero {lam : ℝ} {f : ℂ → ℂ}
    (hf : IsOzakiClass lam f) (hd2 : deriv (deriv f) 0 = 0) :
    Complex.IsSchwarzMap (ozakiReducedFunction lam f) := by
  rw [Complex.isSchwarzMap_iff]
  refine ⟨hf.differentiableOn_ozakiReducedFunction, fun z hz ↦ ?_,
    ozakiReducedFunction_zero_eq_zero hd2⟩
  rw [mem_ball_zero_iff]
  by_contra hnot
  have hnorm1 : ‖ozakiReducedFunction lam f z‖ = 1 :=
    le_antisymm (hf.norm_ozakiReducedFunction_le_one hz) (not_lt.mp hnot)
  have hmax : IsMaxOn (norm ∘ ozakiReducedFunction lam f) (Metric.ball 0 1) z := fun w hw ↦ by
    change ‖ozakiReducedFunction lam f w‖ ≤ ‖ozakiReducedFunction lam f z‖
    rw [hnorm1]
    exact hf.norm_ozakiReducedFunction_le_one hw
  have hconst : Set.EqOn (ozakiReducedFunction lam f)
      (Function.const ℂ (ozakiReducedFunction lam f z)) (Metric.ball 0 1) :=
    Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
      (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball
      hf.differentiableOn_ozakiReducedFunction hz hmax
  have h0 := hconst (mem_ball_self one_pos)
  rw [ozakiReducedFunction_zero_eq_zero hd2] at h0
  simp only [Function.const_apply] at h0
  rw [← h0, norm_zero] at hnorm1
  exact zero_ne_one hnorm1

/-- When `IsOzakiClass lam f` and `deriv (deriv f) 0 = 0`, the Schwarz lemma yields
`‖ozakiReducedFunction lam f z‖ ≤ ‖z‖` on `Metric.ball (0 : ℂ) 1`. -/
theorem IsOzakiClass.norm_ozakiReducedFunction_le_norm {lam : ℝ} {f : ℂ → ℂ}
    (hf : IsOzakiClass lam f) (hd2 : deriv (deriv f) 0 = 0) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : ‖ozakiReducedFunction lam f z‖ ≤ ‖z‖ :=
  (hf.isSchwarzMap_ozakiReducedFunction_of_deriv_deriv_zero hd2).norm_le_norm hz

/-- Pointwise identity `1 - z * ozakiReducedFunction lam f z ≠ 0` on `Metric.ball 0 1`. -/
theorem IsOzakiClass.one_sub_mul_ozakiReducedFunction_ne_zero {lam : ℝ} {f : ℂ → ℂ}
    (hf : IsOzakiClass lam f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 - z * ozakiReducedFunction lam f z ≠ 0 := by
  rw [← ozakiSchwarzMap_eq_mul_ozakiReducedFunction]
  exact one_sub_ne_zero_of_mem_ball (hf.isSchwarzMap_ozakiSchwarzMap.mapsTo hz)

/-- Pointwise formula expressing the pre-Schwarzian derivative of `f ∈ IsOzakiClass lam`
in terms of `ozakiReducedFunction lam f`:
`P_f(z) = (1 + 2 * lam) * phi(z) / (1 - z * phi(z))`. -/
theorem IsOzakiClass.preSchwarzian_eq_ozakiReducedFunction {lam : ℝ} {f : ℂ → ℂ}
    (hf : IsOzakiClass lam f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    Complex.preSchwarzian f z =
      (1 + 2 * (lam : ℂ)) * ozakiReducedFunction lam f z /
        (1 - z * ozakiReducedFunction lam f z) := by
  have hden := hf.one_add_two_mul_lam_add_mul_preSchwarzian_ne_zero hz
  have h1φ := hf.one_sub_mul_ozakiReducedFunction_ne_zero hz
  rw [ozakiReducedFunction_apply] at h1φ ⊢
  have hid : 1 - z * (Complex.preSchwarzian f z /
      ((1 + 2 * (lam : ℂ)) + z * Complex.preSchwarzian f z)) =
      (1 + 2 * (lam : ℂ)) / ((1 + 2 * (lam : ℂ)) + z * Complex.preSchwarzian f z) := by
    field_simp [hden]
    ring
  rw [hid]
  have hden1 : (1 + 2 * (lam : ℂ)) ≠ 0 := by
    have hpos : 0 < 1 + 2 * lam := hf.one_add_two_mul_lam_pos
    intro h0
    have hre : (1 + 2 * (lam : ℂ)).re = 1 + 2 * lam := by norm_cast
    rw [h0, zero_re] at hre
    linarith
  field_simp [hden, hden1]
  rw [mul_div_cancel_right₀ _ (by rw [mul_comm (Complex.preSchwarzian f z) z]; exact hden)]

end SubordinationRepresentation

/-! ### Section 4: Equivalent characterizations of $\mathcal{F}_0(\lambda)$ -/

section Characterizations

private lemma ozaki_ineq_two_iff_three {lam : ℝ} (hlam : 0 < 1 + 2 * lam) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (p : ℂ) :
    1 / 2 - lam + 1 / 2 * ((1 - ‖z‖ ^ 2) / (1 + 2 * lam)) * ‖p‖ ^ 2 ≤ (1 + z * p).re ↔
      ‖((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * p - (1 + 2 * (lam : ℂ)) * starRingEnd ℂ z‖ ≤ 1 + 2 * lam := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1z : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  set A : ℝ := 1 + 2 * lam
  set s : ℝ := 1 - ‖z‖ ^ 2
  have hnorm_sq :
      ‖(s : ℂ) * p - (A : ℂ) * starRingEnd ℂ z‖ ^ 2 =
        s ^ 2 * ‖p‖ ^ 2 - 2 * A * s * (z * p).re + A ^ 2 * ‖z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_mul, Complex.normSq_mul,
      Complex.normSq_ofReal, Complex.normSq_ofReal, Complex.normSq_conj, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq]
    have hre_cross :
        ((s : ℂ) * p * starRingEnd ℂ ((A : ℂ) * starRingEnd ℂ z)).re = A * s * (z * p).re := by
      rw [map_mul, conj_ofReal, conj_conj]
      have hmul : (s : ℂ) * p * ((A : ℂ) * z) = ((A * s : ℝ) : ℂ) * (z * p) := by
        push_cast; ring
      rw [hmul, re_ofReal_mul]
    rw [hre_cross]
    ring
  have hiff_sq :
      ‖(s : ℂ) * p - (A : ℂ) * starRingEnd ℂ z‖ ≤ A ↔
        ‖(s : ℂ) * p - (A : ℂ) * starRingEnd ℂ z‖ ^ 2 ≤ A ^ 2 :=
    ⟨fun h ↦ pow_le_pow_left₀ (norm_nonneg _) h 2,
      fun h ↦ (sq_le_sq₀ (norm_nonneg _) hlam.le).mp h⟩
  rw [show (1 + 2 * (lam : ℂ)) = (A : ℂ) by push_cast [A]; rfl, hiff_sq, hnorm_sq]
  have hcalc :
      (s ^ 2 * ‖p‖ ^ 2 - 2 * A * s * (z * p).re + A ^ 2 * ‖z‖ ^ 2 ≤ A ^ 2) ↔
        1 / 2 - lam + 1 / 2 * (s / A) * ‖p‖ ^ 2 ≤ (1 + z * p).re := by
    have hsub : A ^ 2 - A ^ 2 * ‖z‖ ^ 2 = A ^ 2 * s := by dsimp [s]; ring
    have hre1 : (1 + z * p).re = 1 + (z * p).re := by rw [add_re, one_re]
    rw [hre1]
    constructor
    · intro h
      have h1 : s * ‖p‖ ^ 2 ≤ A * (A + 2 * (z * p).re) := by
        have hmul : s * (s * ‖p‖ ^ 2) ≤ s * (A * (A + 2 * (z * p).re)) := by
          linarith
        exact le_of_mul_le_mul_left hmul h1z
      have h2 : s / A * ‖p‖ ^ 2 ≤ A + 2 * (z * p).re := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hlam]
        linarith
      dsimp only [A] at h2
      linarith
    · intro h
      have h2 : s / A * ‖p‖ ^ 2 ≤ A + 2 * (z * p).re := by
        dsimp only [A]
        linarith
      have h1 : s * ‖p‖ ^ 2 ≤ A * (A + 2 * (z * p).re) := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hlam] at h2
        linarith
      have hmul : s * (s * ‖p‖ ^ 2) ≤ s * (A * (A + 2 * (z * p).re)) :=
        mul_le_mul_of_nonneg_left h1 h1z.le
      linarith
  exact hcalc.symm

/-- **Equivalent characterization of $\mathcal{F}_0(\lambda)$ (condition (i) $\leftrightarrow$
(ii))**: for `1 / 2 ≤ lam ≤ 1`, a normalized analytic locally univalent function `f` belongs to
`IsOzakiCloseToConvex lam` if and only if
`1 / 2 - lam + 1 / 2 * ((1 - ‖z‖ ^ 2) / (1 + 2 * lam)) * ‖P_f(z)‖ ^ 2 ≤ (1 + z * P_f(z)).re`
for every `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem isOzakiCloseToConvex_iff_re_ge {lam : ℝ} (hlo : (1 / 2 : ℝ) ≤ lam) (hhi : lam ≤ 1)
    {f : ℂ → ℂ} :
    IsOzakiCloseToConvex lam f ↔
      Complex.IsNormalizedAnalytic f ∧ Complex.IsLocallyUnivalent f ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1,
          1 / 2 - lam +
              1 / 2 * ((1 - ‖z‖ ^ 2) / (1 + 2 * lam)) * ‖Complex.preSchwarzian f z‖ ^ 2 ≤
            (1 + z * Complex.preSchwarzian f z).re := by
  have h1lam : 0 < 1 + 2 * lam := by linarith
  constructor
  · intro hf
    refine ⟨hf.isNormalizedAnalytic, hf.isLocallyUnivalent, fun z hz ↦ ?_⟩
    have hphi := hf.isOzakiClass.norm_ozakiReducedFunction_le_one hz
    have hpre := hf.isOzakiClass.preSchwarzian_eq_ozakiReducedFunction hz
    have h1φ := hf.isOzakiClass.one_sub_mul_ozakiReducedFunction_ne_zero hz
    set φ : ℂ := ozakiReducedFunction lam f z
    have hp_mul : Complex.preSchwarzian f z =
        ((1 + 2 * (lam : ℂ)) + z * Complex.preSchwarzian f z) * φ := by
      have hid : (1 + 2 * (lam : ℂ)) + z * Complex.preSchwarzian f z =
          (1 + 2 * (lam : ℂ)) / (1 - z * φ) := by
        rw [hpre]
        field_simp [h1φ]
        ring
      rw [hid, hpre]
      ring
    have hnorm_sq :
        ‖Complex.preSchwarzian f z‖ ^ 2 ≤
          ‖(1 + 2 * (lam : ℂ)) + z * Complex.preSchwarzian f z‖ ^ 2 := by
      calc ‖Complex.preSchwarzian f z‖ ^ 2
          = ‖((1 + 2 * (lam : ℂ)) + z * Complex.preSchwarzian f z) * φ‖ ^ 2 := by rw [← hp_mul]
        _ = ‖(1 + 2 * (lam : ℂ)) + z * Complex.preSchwarzian f z‖ ^ 2 * ‖φ‖ ^ 2 := by
            rw [norm_mul, mul_pow]
        _ ≤ ‖(1 + 2 * (lam : ℂ)) + z * Complex.preSchwarzian f z‖ ^ 2 * 1 ^ 2 := by gcongr
        _ = ‖(1 + 2 * (lam : ℂ)) + z * Complex.preSchwarzian f z‖ ^ 2 := by ring
    have hden_expand :
        ‖(1 + 2 * (lam : ℂ)) + z * Complex.preSchwarzian f z‖ ^ 2 =
          (1 + 2 * lam) ^ 2 + 2 * (1 + 2 * lam) * (z * Complex.preSchwarzian f z).re +
            ‖z‖ ^ 2 * ‖Complex.preSchwarzian f z‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_mul,
        Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
      have hof : (1 + 2 * (lam : ℂ)) = ((1 + 2 * lam : ℝ) : ℂ) := by push_cast; ring
      have hre2 :
          ((((1 + 2 * lam : ℝ) : ℂ)) * starRingEnd ℂ (z * Complex.preSchwarzian f z)).re =
            (1 + 2 * lam) * (z * Complex.preSchwarzian f z).re := by
        rw [re_ofReal_mul, conj_re]
      rw [hof, Complex.normSq_eq_norm_sq, Complex.norm_real, Real.norm_of_nonneg h1lam.le, hre2]
      ring
    rw [hden_expand] at hnorm_sq
    have hfactor :
        (1 - ‖z‖ ^ 2) * ‖Complex.preSchwarzian f z‖ ^ 2 ≤
          (1 + 2 * lam) * (1 + 2 * lam + 2 * (z * Complex.preSchwarzian f z).re) := by
      linarith
    have hdiv :
        (1 - ‖z‖ ^ 2) / (1 + 2 * lam) * ‖Complex.preSchwarzian f z‖ ^ 2 ≤
          1 + 2 * lam + 2 * (z * Complex.preSchwarzian f z).re := by
      rw [div_mul_eq_mul_div, div_le_iff₀ h1lam]
      linarith
    have hre1 : (1 + z * Complex.preSchwarzian f z).re =
        1 + (z * Complex.preSchwarzian f z).re := by rw [add_re, one_re]
    rw [hre1]
    linarith
  · rintro ⟨hfA, hfL, hineq⟩
    refine ⟨hlo, hhi, by linarith, hhi, hfA, hfL, fun z hz ↦ ?_⟩
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have h1z : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    by_cases hp0 : Complex.preSchwarzian f z = 0
    · rw [hp0, mul_zero, add_zero, one_re]
      linarith
    · have hpos :
          0 < 1 / 2 * ((1 - ‖z‖ ^ 2) / (1 + 2 * lam)) * ‖Complex.preSchwarzian f z‖ ^ 2 := by
        have hnorm_pos : 0 < ‖Complex.preSchwarzian f z‖ := norm_pos_iff.mpr hp0
        positivity
      linarith [hineq z hz]

/-- **Equivalent characterization of $\mathcal{F}_0(\lambda)$ (condition (i) $\leftrightarrow$
(iii))**: for `1 / 2 ≤ lam ≤ 1`, a normalized analytic locally univalent function `f` belongs to
`IsOzakiCloseToConvex lam` if and only if
`‖(1 - ‖z‖ ^ 2) * P_f(z) - (1 + 2 * lam) * conj z‖ ≤ 1 + 2 * lam` throughout
`Metric.ball (0 : ℂ) 1`. -/
theorem isOzakiCloseToConvex_iff_norm_sub_le {lam : ℝ} (hlo : (1 / 2 : ℝ) ≤ lam) (hhi : lam ≤ 1)
    {f : ℂ → ℂ} :
    IsOzakiCloseToConvex lam f ↔
      Complex.IsNormalizedAnalytic f ∧ Complex.IsLocallyUnivalent f ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1,
          ‖((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * Complex.preSchwarzian f z -
            (1 + 2 * (lam : ℂ)) * starRingEnd ℂ z‖ ≤ 1 + 2 * lam := by
  have h1lam : 0 < 1 + 2 * lam := by linarith
  rw [isOzakiCloseToConvex_iff_re_ge hlo hhi]
  constructor <;> rintro ⟨hfA, hfL, hz_bound⟩ <;> refine ⟨hfA, hfL, fun z hz ↦ ?_⟩
  · exact (ozaki_ineq_two_iff_three h1lam hz (Complex.preSchwarzian f z)).mp (hz_bound z hz)
  · exact (ozaki_ineq_two_iff_three h1lam hz (Complex.preSchwarzian f z)).mpr (hz_bound z hz)

/-- Pointwise real-part characterization for `IsOzakiCloseToConvex`. -/
theorem IsOzakiCloseToConvex.re_one_add_mul_preSchwarzian_ge {lam : ℝ} {f : ℂ → ℂ}
    (hf : IsOzakiCloseToConvex lam f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 / 2 - lam + 1 / 2 * ((1 - ‖z‖ ^ 2) / (1 + 2 * lam)) * ‖Complex.preSchwarzian f z‖ ^ 2 ≤
      (1 + z * Complex.preSchwarzian f z).re :=
  ((isOzakiCloseToConvex_iff_re_ge hf.half_le_lam hf.lam_le_one).mp hf).2.2 z hz

/-- Pointwise disc characterization for `IsOzakiCloseToConvex`. -/
theorem IsOzakiCloseToConvex.norm_one_sub_norm_sq_mul_preSchwarzian_sub_le {lam : ℝ} {f : ℂ → ℂ}
    (hf : IsOzakiCloseToConvex lam f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * Complex.preSchwarzian f z -
      (1 + 2 * (lam : ℂ)) * starRingEnd ℂ z‖ ≤ 1 + 2 * lam :=
  ((isOzakiCloseToConvex_iff_norm_sub_le hf.half_le_lam hf.lam_le_one).mp hf).2.2 z hz

/-- Specialization of the real-part characterization to `lam = 1 / 2` ($\mathcal{C}$):
for every `f ∈ Complex.IsConvexAnalytic` and `z ∈ Metric.ball (0 : ℂ) 1`,
`1 / 4 * (1 - ‖z‖ ^ 2) * ‖preSchwarzian f z‖ ^ 2 ≤ (1 + z * preSchwarzian f z).re`. -/
theorem re_one_add_mul_preSchwarzian_ge_of_isConvexAnalytic {f : ℂ → ℂ}
    (hf : Complex.IsConvexAnalytic f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 / 4 * (1 - ‖z‖ ^ 2) * ‖Complex.preSchwarzian f z‖ ^ 2 ≤
      (1 + z * Complex.preSchwarzian f z).re := by
  have h := (isOzakiCloseToConvex_half_iff_isConvexAnalytic.mpr hf).re_one_add_mul_preSchwarzian_ge
    hz
  nlinarith

/-- Specialization of the disc characterization to `lam = 1 / 2` ($\mathcal{C}$):
for every `f ∈ Complex.IsConvexAnalytic` and `z ∈ Metric.ball (0 : ℂ) 1`,
`‖(1 - ‖z‖ ^ 2) * preSchwarzian f z - 2 * conj z‖ ≤ 2`. -/
theorem norm_one_sub_norm_sq_mul_preSchwarzian_sub_two_conj_le_of_isConvexAnalytic {f : ℂ → ℂ}
    (hf : Complex.IsConvexAnalytic f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * Complex.preSchwarzian f z - 2 * starRingEnd ℂ z‖ ≤ 2 := by
  have hf_oz := isOzakiCloseToConvex_half_iff_isConvexAnalytic.mpr hf
  have h := hf_oz.norm_one_sub_norm_sq_mul_preSchwarzian_sub_le hz
  rwa [show (1 + 2 * ((1 / 2 : ℝ) : ℂ)) = (2 : ℂ) by norm_num,
    show (1 + 2 * (1 / 2 : ℝ)) = 2 by norm_num] at h

end Characterizations

end Papers.arxiv_2412_18284
