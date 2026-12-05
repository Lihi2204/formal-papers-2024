/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luke Bhan, Yuanyuan Shi, Iasson Karafyllis,
   Miroslav Krstic, James B. Rawlings, "Moving-Horizon Estimators for Hyperbolic and Parabolic
   PDEs in 1-D", arXiv:2401.02516 (v2), https://arxiv.org/abs/2401.02516. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.IntegralEquation.Volterra.Triangular
public import PaperLib.Analysis.PDE.DirichletHeat.StrongSolution
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Order.Compact

/-!
# Shared Definitions for arXiv:2401.02516 (1D Hyperbolic and Parabolic PDE MHEs)

Canonical domains, sup-norm constants ($M_g, M_f, \bar{\lambda}$), regularity and compatibility
conditions, kernel Goursat PDE predicates, and classical / strong-$H^2$ plant and observer solution
predicates for Luke Bhan, Yuanyuan Shi, Iasson Karafyllis, Miroslav Krstic, and James B. Rawlings,
*Moving-Horizon Estimators for Hyperbolic and Parabolic PDEs in 1-D* (`arXiv:2401.02516v2`).

## Main declarations

* `Papers.arxiv_2401_02516.triDomain`, `Papers.arxiv_2401_02516.M_g`,
  `Papers.arxiv_2401_02516.M_f`, `Papers.arxiv_2401_02516.lamBar`.
* `Papers.arxiv_2401_02516.IsHyperbolicAssmp`,
  `Papers.arxiv_2401_02516.IsHyperbolicKernelPDE`,
  `Papers.arxiv_2401_02516.hyperbolicObsGain`,
  `Papers.arxiv_2401_02516.IsHyperbolicCompat`,
  `Papers.arxiv_2401_02516.IsHyperbolicObsCompat`,
  `Papers.arxiv_2401_02516.IsHyperbolicPlantSol`,
  `Papers.arxiv_2401_02516.IsHyperbolicObsSol`,
  `Papers.arxiv_2401_02516.hyperbolicM`, `Papers.arxiv_2401_02516.hyperbolicTheta`.
* `Papers.arxiv_2401_02516.IsParabolicAssmp`,
  `Papers.arxiv_2401_02516.IsParabolicKernelPDE`,
  `Papers.arxiv_2401_02516.parabolicObsGain`,
  `Papers.arxiv_2401_02516.IsParabolicCompat`,
  `Papers.arxiv_2401_02516.IsParabolicPlantSol`,
  `Papers.arxiv_2401_02516.IsParabolicObsSol`,
  `Papers.arxiv_2401_02516.parabolicM`.

## Source correspondence

* `IEEE-mov-hor-obs.tex` (`arXiv:2401.02516v2`):
  * Assumption 1 (Section II): `IsHyperbolicAssmp`, `triDomain`.
  * Eqs. (7)–(8): `M_g`, `M_f`.
  * Compatibility (Eqs. (4)–(5), Eqs. (11)–(12)): `IsHyperbolicCompat`, `IsHyperbolicObsCompat`.
  * Hyperbolic plant & observer (Eqs. (1)–(3), (6), (9)–(10), (13)):
    `IsHyperbolicPlantSol`, `IsHyperbolicObsSol`.
  * Hyperbolic kernel PDE & gain (Eqs. (20)–(22)):
    `IsHyperbolicKernelPDE`, `hyperbolicObsGain`.
  * Hyperbolic overshoot & MHE kernel (Theorem 2, Eq. (31); Theorem 3, Eq. (39)):
    `hyperbolicM`, `hyperbolicTheta`.
  * Assumption 2 (Section III) and $\bar{\lambda}$ (Eq. (46)):
    `IsParabolicAssmp`, `lamBar`.
  * Parabolic compatibility (Eqs. (47)–(48), Eqs. (53)–(54)): `IsParabolicCompat`.
  * Parabolic plant & observer (Eqs. (43)–(45), (50)–(52)):
    `IsParabolicPlantSol`, `IsParabolicObsSol`.
  * Parabolic kernel PDE, gain & overshoot (Eqs. (62)–(65), Theorem 5 Eq. (70)):
    `IsParabolicKernelPDE`, `parabolicObsGain`, `parabolicM`.

## Formalization notes

* Section II writes $u_0 \in C([0, 1])$ before Eq. (5) (which uses $u_0'(1)$) and writes
  $\hat{u}'(1)$ instead of $\hat{u}_0'(1)$ in the observer compatibility discussion; formalized as
  $u_0, \hat{u}_0 \in C^1([0, 1])$ matching Theorems 2 and 3.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_02516

open MeasureTheory Set intervalIntegral DirichletHeat
open scoped ContDiff Real

/-! ### 1. Triangular Domain and Sup-Norm Constants -/

section DomainAndBounds

/-- The closed triangular kernel domain $\mathcal{T} = \{(x, y) \in \mathbb{R}^2 :
0 \le y \le x \le 1\}$. -/
def triDomain : Set (ℝ × ℝ) := triangleIcc 0 1

/-- Definitional expansion of `triDomain`. -/
theorem triDomain_def : triDomain = triangleIcc 0 1 := by rfl

/-- Membership characterization for `triDomain`. -/
@[simp, grind =]
theorem mem_triDomain {p : ℝ × ℝ} : p ∈ triDomain ↔ 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ 1 := by
  rw [triDomain_def, mem_triangleIcc]

/-- `triDomain` is contained in `[0, 1] × [0, 1]`. -/
theorem triDomain_subset_prod : triDomain ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
  rw [triDomain_def]; exact triangleIcc_subset_prod 0 1

/-- `triDomain` is convex in `ℝ × ℝ`. -/
theorem convex_triDomain : Convex ℝ triDomain := by
  rw [triDomain_def]; exact convex_triangleIcc 0 1

/-- `triDomain` is compact in `ℝ × ℝ`. -/
theorem isCompact_triDomain : IsCompact triDomain := by
  rw [triDomain_def]; exact isCompact_triangleIcc 0 1

/-- `triDomain` has the unique differentiability property. -/
theorem uniqueDiffOn_triDomain : UniqueDiffOn ℝ triDomain := by
  rw [triDomain_def]; exact uniqueDiffOn_triangleIcc zero_lt_one

private lemma abs_image_Icc_bddAbove {g : ℝ → ℝ} (hg : ContinuousOn g (Icc (0 : ℝ) 1)) :
    BddAbove ((fun x ↦ |g x|) '' Icc (0 : ℝ) 1) :=
  (isCompact_Icc.image_of_continuousOn hg.abs).bddAbove

private lemma abs_image_triDomain_bddAbove {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn f.uncurry (triangleIcc 0 1)) :
    BddAbove ((fun p : ℝ × ℝ ↦ |f p.1 p.2|) '' triangleIcc 0 1) :=
  ((isCompact_triangleIcc 0 1).image_of_continuousOn hf.abs).bddAbove

/-- Sup-norm bound $M_g = \sup_{x \in [0, 1]} |g(x)|$ (`eq:hyperbolicAssum1`). -/
def M_g (g : ℝ → ℝ) : ℝ :=
  sSup ((fun x ↦ |g x|) '' Icc (0 : ℝ) 1)

/-- Definitional formula for `M_g`. -/
theorem M_g_def (g : ℝ → ℝ) : M_g g = sSup ((fun x ↦ |g x|) '' Icc (0 : ℝ) 1) := by rfl

/-- `M_g g` is nonnegative whenever `g` is continuous on `[0, 1]`. -/
theorem M_g_nonneg {g : ℝ → ℝ} (hg : ContinuousOn g (Icc (0 : ℝ) 1)) : 0 ≤ M_g g := by
  rw [M_g_def]
  exact le_csSup_of_le (abs_image_Icc_bddAbove hg) ⟨0, by norm_num, rfl⟩ (abs_nonneg _)

/-- Pointwise bound $|g(x)| \le M_g(g)$ for $x \in [0, 1]$. -/
theorem abs_le_M_g {g : ℝ → ℝ} (hg : ContinuousOn g (Icc (0 : ℝ) 1))
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : |g x| ≤ M_g g := by
  rw [M_g_def]
  exact le_csSup (abs_image_Icc_bddAbove hg) ⟨x, hx, rfl⟩

/-- Upper bound criterion for `M_g g`. -/
theorem M_g_le_of_forall_le {g : ℝ → ℝ} {C : ℝ}
    (hC : ∀ x ∈ Icc (0 : ℝ) 1, |g x| ≤ C) : M_g g ≤ C := by
  rw [M_g_def]
  refine csSup_le ⟨|g 0|, ⟨0, by norm_num, rfl⟩⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  exact hC x hx

/-- Sup-norm bound $M_f = \sup_{(x, y) \in \mathcal{T}} |f(x, y)|$ (`eq:hyperbolicAssum2`). -/
def M_f (f : ℝ → ℝ → ℝ) : ℝ :=
  sSup ((fun p : ℝ × ℝ ↦ |f p.1 p.2|) '' triangleIcc 0 1)

/-- Definitional formula for `M_f`. -/
theorem M_f_def (f : ℝ → ℝ → ℝ) :
    M_f f = sSup ((fun p : ℝ × ℝ ↦ |f p.1 p.2|) '' triangleIcc 0 1) := by rfl

/-- `M_f f` is nonnegative whenever `f` is continuous on `triangleIcc 0 1`. -/
theorem M_f_nonneg {f : ℝ → ℝ → ℝ} (hf : ContinuousOn f.uncurry (triangleIcc 0 1)) :
    0 ≤ M_f f := by
  rw [M_f_def]
  exact le_csSup_of_le (abs_image_triDomain_bddAbove hf)
    ⟨(0, 0), mem_triangleIcc.2 (by norm_num), rfl⟩ (abs_nonneg _)

/-- Pointwise bound $|f(x, y)| \le M_f(f)$ for $(x, y) \in \mathcal{T}$. -/
theorem abs_le_M_f {f : ℝ → ℝ → ℝ} (hf : ContinuousOn f.uncurry (triangleIcc 0 1))
    {x y : ℝ} (hxy : (x, y) ∈ triangleIcc 0 1) : |f x y| ≤ M_f f := by
  rw [M_f_def]
  exact le_csSup (abs_image_triDomain_bddAbove hf) ⟨(x, y), hxy, rfl⟩

/-- Upper bound criterion for `M_f f`. -/
theorem M_f_le_of_forall_le {f : ℝ → ℝ → ℝ} {C : ℝ}
    (hC : ∀ p ∈ triangleIcc 0 1, |f p.1 p.2| ≤ C) : M_f f ≤ C := by
  rw [M_f_def]
  refine csSup_le ⟨|f 0 0|, ⟨(0, 0), mem_triangleIcc.2 (by norm_num), rfl⟩⟩ ?_
  rintro _ ⟨p, hp, rfl⟩
  exact hC p hp

/-- Sup-norm bound $\bar{\lambda} = \sup_{x \in [0, 1]} |\lambda(x)|$. -/
def lamBar (lam : ℝ → ℝ) : ℝ :=
  sSup ((fun x ↦ |lam x|) '' Icc (0 : ℝ) 1)

/-- Definitional formula for `lamBar`. -/
theorem lamBar_def (lam : ℝ → ℝ) : lamBar lam = sSup ((fun x ↦ |lam x|) '' Icc (0 : ℝ) 1) := by
  rfl

/-- `lamBar lam` is nonnegative whenever `lam` is continuous on `[0, 1]`. -/
theorem lamBar_nonneg {lam : ℝ → ℝ} (hlam : ContinuousOn lam (Icc (0 : ℝ) 1)) :
    0 ≤ lamBar lam :=
  M_g_nonneg hlam

/-- Pointwise bound $|\lambda(x)| \le \bar{\lambda}$ for $x \in [0, 1]$. -/
theorem abs_le_lamBar {lam : ℝ → ℝ} (hlam : ContinuousOn lam (Icc (0 : ℝ) 1))
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : |lam x| ≤ lamBar lam :=
  abs_le_M_g hlam hx

/-- Upper bound criterion for `lamBar lam`. -/
theorem lamBar_le_of_forall_le {lam : ℝ → ℝ} {C : ℝ}
    (hC : ∀ x ∈ Icc (0 : ℝ) 1, |lam x| ≤ C) : lamBar lam ≤ C :=
  M_g_le_of_forall_le hC

end DomainAndBounds

/-! ### 2. 1D Hyperbolic PIDE Predicates (`sec:hyperbolic`) -/

section HyperbolicDefs

/-- Assumption 1 (`assmp1`): $f \in C^1(\mathcal{T})$ and $g \in C^1([0, 1])$. -/
structure IsHyperbolicAssmp (f : ℝ → ℝ → ℝ) (g : ℝ → ℝ) : Prop where
  f_c1 : ContDiffOn ℝ 1 f.uncurry (triangleIcc 0 1)
  g_c1 : ContDiffOn ℝ 1 g (Icc (0 : ℝ) 1)

/-- Definitional characterization of `IsHyperbolicAssmp`. -/
theorem isHyperbolicAssmp_def (f : ℝ → ℝ → ℝ) (g : ℝ → ℝ) :
    IsHyperbolicAssmp f g =
      (ContDiffOn ℝ 1 f.uncurry (triangleIcc 0 1) ∧ ContDiffOn ℝ 1 g (Icc (0 : ℝ) 1)) := by
  apply propext; constructor
  · intro h; exact ⟨h.f_c1, h.g_c1⟩
  · rintro ⟨hf, hg⟩; exact ⟨hf, hg⟩

/-- Characterization of `IsHyperbolicAssmp`. -/
@[simp, grind =]
theorem isHyperbolicAssmp_iff (f : ℝ → ℝ → ℝ) (g : ℝ → ℝ) :
    IsHyperbolicAssmp f g ↔
      ContDiffOn ℝ 1 f.uncurry (triangleIcc 0 1) ∧ ContDiffOn ℝ 1 g (Icc (0 : ℝ) 1) := by
  rw [isHyperbolicAssmp_def]

/-- Hyperbolic backstepping kernel Goursat PDE (`eq:hyperbolicKernelCond1`,
`eq:hyperbolicKernelCond2`): $k \in C^1(\mathcal{T})$,
$k_x(x, y) + k_y(x, y) = f(x, y) - \int_y^x f(x, \eta) k(\eta, y)\,d\eta$ on $\mathcal{T}$, and
$k(1, y) = 0$ on $[0, 1]$. -/
structure IsHyperbolicKernelPDE (f k : ℝ → ℝ → ℝ) : Prop where
  c1 : ContDiffOn ℝ 1 k.uncurry (triangleIcc 0 1)
  pde : ∀ p ∈ triangleIcc (0 : ℝ) 1,
    fderivWithin ℝ k.uncurry (triangleIcc 0 1) p (1, 0) +
      fderivWithin ℝ k.uncurry (triangleIcc 0 1) p (0, 1) =
      f p.1 p.2 - ∫ η in p.2..p.1, f p.1 η * k η p.2
  bc : ∀ y ∈ Icc (0 : ℝ) 1, k 1 y = 0

/-- Definitional characterization of `IsHyperbolicKernelPDE`. -/
theorem isHyperbolicKernelPDE_def (f k : ℝ → ℝ → ℝ) :
    IsHyperbolicKernelPDE f k =
      (ContDiffOn ℝ 1 k.uncurry (triangleIcc 0 1) ∧
       (∀ p ∈ triangleIcc (0 : ℝ) 1,
         fderivWithin ℝ k.uncurry (triangleIcc 0 1) p (1, 0) +
           fderivWithin ℝ k.uncurry (triangleIcc 0 1) p (0, 1) =
           f p.1 p.2 - ∫ η in p.2..p.1, f p.1 η * k η p.2) ∧
       (∀ y ∈ Icc (0 : ℝ) 1, k 1 y = 0)) := by
  apply propext; constructor
  · intro h; exact ⟨h.c1, h.pde, h.bc⟩
  · rintro ⟨hc, hp, hb⟩; exact ⟨hc, hp, hb⟩

/-- Characterization of `IsHyperbolicKernelPDE`. -/
@[simp, grind =]
theorem isHyperbolicKernelPDE_iff (f k : ℝ → ℝ → ℝ) :
    IsHyperbolicKernelPDE f k ↔
      ContDiffOn ℝ 1 k.uncurry (triangleIcc 0 1) ∧
      (∀ p ∈ triangleIcc (0 : ℝ) 1,
        fderivWithin ℝ k.uncurry (triangleIcc 0 1) p (1, 0) +
          fderivWithin ℝ k.uncurry (triangleIcc 0 1) p (0, 1) =
          f p.1 p.2 - ∫ η in p.2..p.1, f p.1 η * k η p.2) ∧
      (∀ y ∈ Icc (0 : ℝ) 1, k 1 y = 0) := by
  rw [isHyperbolicKernelPDE_def]

/-- Hyperbolic observer boundary injection gain $p_1(x) = g(x) - k(x, 0)$
(`eq:hyperbolicObsGain`). -/
def hyperbolicObsGain (g : ℝ → ℝ) (k : ℝ → ℝ → ℝ) (x : ℝ) : ℝ :=
  g x - k x 0

/-- Function-level definitional formula for `hyperbolicObsGain`. -/
theorem hyperbolicObsGain_def (g : ℝ → ℝ) (k : ℝ → ℝ → ℝ) :
    hyperbolicObsGain g k = fun x ↦ g x - k x 0 := by rfl

/-- Pointwise evaluation formula for `hyperbolicObsGain`. -/
@[simp, grind =]
theorem hyperbolicObsGain_apply (g : ℝ → ℝ) (k : ℝ → ℝ → ℝ) (x : ℝ) :
    hyperbolicObsGain g k x = g x - k x 0 := by rfl

/-- Compatibility conditions (`eq:hyperbolicCompat1`, `eq:hyperbolicCompat2`) for the hyperbolic
plant initial data $u_0$ and boundary input $U$. -/
structure IsHyperbolicCompat (f : ℝ → ℝ → ℝ) (g U u₀ : ℝ → ℝ) : Prop where
  bc : u₀ 1 = U 0
  deriv_compat : derivWithin U (Ici 0) 0 =
    derivWithin u₀ (Icc (0 : ℝ) 1) 1 + g 1 * u₀ 0 + ∫ y in (0 : ℝ)..1, f 1 y * u₀ y

/-- Definitional characterization of `IsHyperbolicCompat`. -/
theorem isHyperbolicCompat_def (f : ℝ → ℝ → ℝ) (g U u₀ : ℝ → ℝ) :
    IsHyperbolicCompat f g U u₀ =
      (u₀ 1 = U 0 ∧
       derivWithin U (Ici 0) 0 =
         derivWithin u₀ (Icc (0 : ℝ) 1) 1 + g 1 * u₀ 0 + ∫ y in (0 : ℝ)..1, f 1 y * u₀ y) := by
  apply propext; constructor
  · intro h; exact ⟨h.bc, h.deriv_compat⟩
  · rintro ⟨hb, hd⟩; exact ⟨hb, hd⟩

/-- Characterization of `IsHyperbolicCompat`. -/
@[simp, grind =]
theorem isHyperbolicCompat_iff (f : ℝ → ℝ → ℝ) (g U u₀ : ℝ → ℝ) :
    IsHyperbolicCompat f g U u₀ ↔
      u₀ 1 = U 0 ∧
      derivWithin U (Ici 0) 0 =
        derivWithin u₀ (Icc (0 : ℝ) 1) 1 + g 1 * u₀ 0 + ∫ y in (0 : ℝ)..1, f 1 y * u₀ y := by
  rw [isHyperbolicCompat_def]

/-- Compatibility conditions (`eq:hyperbolicObsCompat1`, `eq:hyperbolicObsCompat2`) for the
hyperbolic observer initial data $\hat{u}_0$, gain $p_1$, plant initial trace $u_0(0)$, and
boundary input $U$. -/
structure IsHyperbolicObsCompat (f : ℝ → ℝ → ℝ) (g p₁ U u₀ uHat₀ : ℝ → ℝ) : Prop where
  bc : uHat₀ 1 = U 0
  deriv_compat : derivWithin U (Ici 0) 0 =
    derivWithin uHat₀ (Icc (0 : ℝ) 1) 1 + g 1 * uHat₀ 0 +
      (∫ y in (0 : ℝ)..1, f 1 y * uHat₀ y) + p₁ 1 * (u₀ 0 - uHat₀ 0)

/-- Definitional characterization of `IsHyperbolicObsCompat`. -/
theorem isHyperbolicObsCompat_def (f : ℝ → ℝ → ℝ) (g p₁ U u₀ uHat₀ : ℝ → ℝ) :
    IsHyperbolicObsCompat f g p₁ U u₀ uHat₀ =
      (uHat₀ 1 = U 0 ∧
       derivWithin U (Ici 0) 0 =
         derivWithin uHat₀ (Icc (0 : ℝ) 1) 1 + g 1 * uHat₀ 0 +
           (∫ y in (0 : ℝ)..1, f 1 y * uHat₀ y) + p₁ 1 * (u₀ 0 - uHat₀ 0)) := by
  apply propext; constructor
  · intro h; exact ⟨h.bc, h.deriv_compat⟩
  · rintro ⟨hb, hd⟩; exact ⟨hb, hd⟩

/-- Characterization of `IsHyperbolicObsCompat`. -/
@[simp, grind =]
theorem isHyperbolicObsCompat_iff (f : ℝ → ℝ → ℝ) (g p₁ U u₀ uHat₀ : ℝ → ℝ) :
    IsHyperbolicObsCompat f g p₁ U u₀ uHat₀ ↔
      uHat₀ 1 = U 0 ∧
      derivWithin U (Ici 0) 0 =
        derivWithin uHat₀ (Icc (0 : ℝ) 1) 1 + g 1 * uHat₀ 0 +
          (∫ y in (0 : ℝ)..1, f 1 y * uHat₀ y) + p₁ 1 * (u₀ 0 - uHat₀ 0) := by
  rw [isHyperbolicObsCompat_def]

/-- Classical $C^1([0, 1] \times [0, \infty))$ solution to the hyperbolic plant PIDE
(`eq:hyperbolicSys1`, `eq:hyperbolicSys2`, `iasson1`). -/
structure IsHyperbolicPlantSol (f : ℝ → ℝ → ℝ) (g U u₀ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop where
  c1 : ContDiffOn ℝ 1 u.uncurry (Icc (0 : ℝ) 1 ×ˢ Ici 0)
  pde : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ (0 : ℝ),
    derivWithin (fun τ ↦ u x τ) (Ici 0) t =
      derivWithin (fun ξ ↦ u ξ t) (Icc (0 : ℝ) 1) x + g x * u 0 t +
        ∫ y in (0 : ℝ)..x, f x y * u y t
  bc : ∀ t ≥ (0 : ℝ), u 1 t = U t
  ic : ∀ x ∈ Icc (0 : ℝ) 1, u x 0 = u₀ x

/-- Definitional characterization of `IsHyperbolicPlantSol`. -/
theorem isHyperbolicPlantSol_def (f : ℝ → ℝ → ℝ) (g U u₀ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    IsHyperbolicPlantSol f g U u₀ u =
      (ContDiffOn ℝ 1 u.uncurry (Icc (0 : ℝ) 1 ×ˢ Ici 0) ∧
       (∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ (0 : ℝ),
         derivWithin (fun τ ↦ u x τ) (Ici 0) t =
           derivWithin (fun ξ ↦ u ξ t) (Icc (0 : ℝ) 1) x + g x * u 0 t +
             ∫ y in (0 : ℝ)..x, f x y * u y t) ∧
       (∀ t ≥ (0 : ℝ), u 1 t = U t) ∧
       (∀ x ∈ Icc (0 : ℝ) 1, u x 0 = u₀ x)) := by
  apply propext; constructor
  · intro h; exact ⟨h.c1, h.pde, h.bc, h.ic⟩
  · rintro ⟨hc, hp, hb, hi⟩; exact ⟨hc, hp, hb, hi⟩

/-- Characterization of `IsHyperbolicPlantSol`. -/
@[simp, grind =]
theorem isHyperbolicPlantSol_iff (f : ℝ → ℝ → ℝ) (g U u₀ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    IsHyperbolicPlantSol f g U u₀ u ↔
      ContDiffOn ℝ 1 u.uncurry (Icc (0 : ℝ) 1 ×ˢ Ici 0) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ (0 : ℝ),
        derivWithin (fun τ ↦ u x τ) (Ici 0) t =
          derivWithin (fun ξ ↦ u ξ t) (Icc (0 : ℝ) 1) x + g x * u 0 t +
            ∫ y in (0 : ℝ)..x, f x y * u y t) ∧
      (∀ t ≥ (0 : ℝ), u 1 t = U t) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, u x 0 = u₀ x) := by
  rw [isHyperbolicPlantSol_def]

/-- Classical $C^1([0, 1] \times [0, \infty))$ solution to the hyperbolic observer PIDE
(`eq:hyperbolicObs1`, `eq:hyperbolicObs2`, `iasson2`) driven by measurement $Y(t) = u(0, t)$. -/
structure IsHyperbolicObsSol (f : ℝ → ℝ → ℝ) (g p₁ U uHat₀ : ℝ → ℝ)
    (u uHat : ℝ → ℝ → ℝ) : Prop where
  c1 : ContDiffOn ℝ 1 uHat.uncurry (Icc (0 : ℝ) 1 ×ˢ Ici 0)
  pde : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ (0 : ℝ),
    derivWithin (fun τ ↦ uHat x τ) (Ici 0) t =
      derivWithin (fun ξ ↦ uHat ξ t) (Icc (0 : ℝ) 1) x + g x * uHat 0 t +
        (∫ y in (0 : ℝ)..x, f x y * uHat y t) + p₁ x * (u 0 t - uHat 0 t)
  bc : ∀ t ≥ (0 : ℝ), uHat 1 t = U t
  ic : ∀ x ∈ Icc (0 : ℝ) 1, uHat x 0 = uHat₀ x

/-- Definitional characterization of `IsHyperbolicObsSol`. -/
theorem isHyperbolicObsSol_def (f : ℝ → ℝ → ℝ) (g p₁ U uHat₀ : ℝ → ℝ)
    (u uHat : ℝ → ℝ → ℝ) :
    IsHyperbolicObsSol f g p₁ U uHat₀ u uHat =
      (ContDiffOn ℝ 1 uHat.uncurry (Icc (0 : ℝ) 1 ×ˢ Ici 0) ∧
       (∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ (0 : ℝ),
         derivWithin (fun τ ↦ uHat x τ) (Ici 0) t =
           derivWithin (fun ξ ↦ uHat ξ t) (Icc (0 : ℝ) 1) x + g x * uHat 0 t +
             (∫ y in (0 : ℝ)..x, f x y * uHat y t) + p₁ x * (u 0 t - uHat 0 t)) ∧
       (∀ t ≥ (0 : ℝ), uHat 1 t = U t) ∧
       (∀ x ∈ Icc (0 : ℝ) 1, uHat x 0 = uHat₀ x)) := by
  apply propext; constructor
  · intro h; exact ⟨h.c1, h.pde, h.bc, h.ic⟩
  · rintro ⟨hc, hp, hb, hi⟩; exact ⟨hc, hp, hb, hi⟩

/-- Characterization of `IsHyperbolicObsSol`. -/
@[simp, grind =]
theorem isHyperbolicObsSol_iff (f : ℝ → ℝ → ℝ) (g p₁ U uHat₀ : ℝ → ℝ)
    (u uHat : ℝ → ℝ → ℝ) :
    IsHyperbolicObsSol f g p₁ U uHat₀ u uHat ↔
      ContDiffOn ℝ 1 uHat.uncurry (Icc (0 : ℝ) 1 ×ˢ Ici 0) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ (0 : ℝ),
        derivWithin (fun τ ↦ uHat x τ) (Ici 0) t =
          derivWithin (fun ξ ↦ uHat ξ t) (Icc (0 : ℝ) 1) x + g x * uHat 0 t +
            (∫ y in (0 : ℝ)..x, f x y * uHat y t) + p₁ x * (u 0 t - uHat 0 t)) ∧
      (∀ t ≥ (0 : ℝ), uHat 1 t = U t) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, uHat x 0 = uHat₀ x) := by
  rw [isHyperbolicObsSol_def]

/-- Overshoot coefficient $M = e^c (1 + (M_f e^{M_f}) e^{M_f e^{M_f}})(1 + M_f e^{M_f})$ in
`thm:hyperbolicErrConverges`. -/
def hyperbolicM (c Mf : ℝ) : ℝ :=
  Real.exp c * (1 + Mf * Real.exp Mf * Real.exp (Mf * Real.exp Mf)) * (1 + Mf * Real.exp Mf)

/-- Definitional formula for `hyperbolicM`. -/
theorem hyperbolicM_def (c Mf : ℝ) :
    hyperbolicM c Mf =
      Real.exp c * (1 + Mf * Real.exp Mf * Real.exp (Mf * Real.exp Mf)) *
        (1 + Mf * Real.exp Mf) := by rfl

/-- Positivity of `hyperbolicM` whenever `0 ≤ Mf`. -/
theorem hyperbolicM_pos (c : ℝ) {Mf : ℝ} (hMf : 0 ≤ Mf) : 0 < hyperbolicM c Mf := by
  rw [hyperbolicM_def]; positivity

/-- Hyperbolic MHE output filter kernel $\theta(x) = p_1(x) + \int_0^x l(x, y) p_1(y)\,dy$
(`eq:hyperbolicExplicit2`). -/
def hyperbolicTheta (p₁ : ℝ → ℝ) (l : ℝ → ℝ → ℝ) (x : ℝ) : ℝ :=
  p₁ x + volterraLowerIntegral l 0 p₁ x

/-- Function-level definitional formula for `hyperbolicTheta`. -/
theorem hyperbolicTheta_def (p₁ : ℝ → ℝ) (l : ℝ → ℝ → ℝ) :
    hyperbolicTheta p₁ l = fun x ↦ p₁ x + volterraLowerIntegral l 0 p₁ x := by rfl

/-- Pointwise evaluation formula for `hyperbolicTheta`. -/
@[simp, grind =]
theorem hyperbolicTheta_apply (p₁ : ℝ → ℝ) (l : ℝ → ℝ → ℝ) (x : ℝ) :
    hyperbolicTheta p₁ l x = p₁ x + volterraLowerIntegral l 0 p₁ x := by rfl

end HyperbolicDefs

/-! ### 3. 1D Parabolic PDE Predicates (`sec:parabolic`) -/

section ParabolicDefs

/-- Assumption 2 (`assump2`): $\lambda \in C^1([0, 1])$. -/
structure IsParabolicAssmp (lam : ℝ → ℝ) : Prop where
  lam_c1 : ContDiffOn ℝ 1 lam (Icc (0 : ℝ) 1)

/-- Definitional characterization of `IsParabolicAssmp`. -/
theorem isParabolicAssmp_def (lam : ℝ → ℝ) :
    IsParabolicAssmp lam = ContDiffOn ℝ 1 lam (Icc (0 : ℝ) 1) := by
  apply propext; constructor
  · intro h; exact h.lam_c1
  · intro h; exact ⟨h⟩

/-- Characterization of `IsParabolicAssmp`. -/
@[simp, grind =]
theorem isParabolicAssmp_iff (lam : ℝ → ℝ) :
    IsParabolicAssmp lam ↔ ContDiffOn ℝ 1 lam (Icc (0 : ℝ) 1) := by
  rw [isParabolicAssmp_def]

/-- Parabolic backstepping kernel Goursat PDE (`eq:parabolicKernelCond1`--
`eq:parabolicKernelCond3`): $k \in C^2(\mathcal{T})$,
$k_{xx}(x, y) - k_{yy}(x, y) = \lambda(y) k(x, y)$ on $\mathcal{T}$, $k(x, 0) = 0$, and
$k(x, x) = -\frac{1}{2} \int_0^x \lambda(y)\,dy$ on $[0, 1]$. -/
structure IsParabolicKernelPDE (lam : ℝ → ℝ) (k : ℝ → ℝ → ℝ) : Prop where
  c2 : ContDiffOn ℝ 2 k.uncurry (triangleIcc 0 1)
  pde : ∀ p ∈ triangleIcc (0 : ℝ) 1,
    fderivWithin ℝ (fun q : ℝ × ℝ ↦ fderivWithin ℝ k.uncurry (triangleIcc 0 1) q (1, 0))
      (triangleIcc 0 1) p (1, 0) -
    fderivWithin ℝ (fun q : ℝ × ℝ ↦ fderivWithin ℝ k.uncurry (triangleIcc 0 1) q (0, 1))
      (triangleIcc 0 1) p (0, 1) = lam p.2 * k p.1 p.2
  bc_zero : ∀ x ∈ Icc (0 : ℝ) 1, k x 0 = 0
  bc_diag : ∀ x ∈ Icc (0 : ℝ) 1, k x x = -(1 / 2 : ℝ) * ∫ y in (0 : ℝ)..x, lam y

/-- Definitional characterization of `IsParabolicKernelPDE`. -/
theorem isParabolicKernelPDE_def (lam : ℝ → ℝ) (k : ℝ → ℝ → ℝ) :
    IsParabolicKernelPDE lam k =
      (ContDiffOn ℝ 2 k.uncurry (triangleIcc 0 1) ∧
       (∀ p ∈ triangleIcc (0 : ℝ) 1,
         fderivWithin ℝ (fun q : ℝ × ℝ ↦ fderivWithin ℝ k.uncurry (triangleIcc 0 1) q (1, 0))
           (triangleIcc 0 1) p (1, 0) -
         fderivWithin ℝ (fun q : ℝ × ℝ ↦ fderivWithin ℝ k.uncurry (triangleIcc 0 1) q (0, 1))
           (triangleIcc 0 1) p (0, 1) = lam p.2 * k p.1 p.2) ∧
       (∀ x ∈ Icc (0 : ℝ) 1, k x 0 = 0) ∧
       (∀ x ∈ Icc (0 : ℝ) 1, k x x = -(1 / 2 : ℝ) * ∫ y in (0 : ℝ)..x, lam y)) := by
  apply propext; constructor
  · intro h; exact ⟨h.c2, h.pde, h.bc_zero, h.bc_diag⟩
  · rintro ⟨hc, hp, hb0, hbd⟩; exact ⟨hc, hp, hb0, hbd⟩

/-- Characterization of `IsParabolicKernelPDE`. -/
@[simp, grind =]
theorem isParabolicKernelPDE_iff (lam : ℝ → ℝ) (k : ℝ → ℝ → ℝ) :
    IsParabolicKernelPDE lam k ↔
      ContDiffOn ℝ 2 k.uncurry (triangleIcc 0 1) ∧
      (∀ p ∈ triangleIcc (0 : ℝ) 1,
        fderivWithin ℝ (fun q : ℝ × ℝ ↦ fderivWithin ℝ k.uncurry (triangleIcc 0 1) q (1, 0))
          (triangleIcc 0 1) p (1, 0) -
        fderivWithin ℝ (fun q : ℝ × ℝ ↦ fderivWithin ℝ k.uncurry (triangleIcc 0 1) q (0, 1))
          (triangleIcc 0 1) p (0, 1) = lam p.2 * k p.1 p.2) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, k x 0 = 0) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, k x x = -(1 / 2 : ℝ) * ∫ y in (0 : ℝ)..x, lam y) := by
  rw [isParabolicKernelPDE_def]

/-- Parabolic observer boundary injection gain $p_1(x) = k(1, x)$. -/
def parabolicObsGain (k : ℝ → ℝ → ℝ) (x : ℝ) : ℝ := k 1 x

/-- Function-level definitional formula for `parabolicObsGain`. -/
theorem parabolicObsGain_def (k : ℝ → ℝ → ℝ) : parabolicObsGain k = fun x ↦ k 1 x := by rfl

/-- Pointwise evaluation formula for `parabolicObsGain`. -/
@[simp, grind =]
theorem parabolicObsGain_apply (k : ℝ → ℝ → ℝ) (x : ℝ) : parabolicObsGain k x = k 1 x := by rfl

/-- Compatibility conditions (`iasson3`, `iasson4`, `iasson6`, `iasson7`) for $u_0 \in H^2(0, 1)$
and $U$: $u_0(0) = 0$ and $u_0(1) = U(0)$. -/
structure IsParabolicCompat (U : ℝ → ℝ) (u₀ : H2₀) : Prop where
  bc_left : h2Rep u₀ ⟨0, by norm_num⟩ = 0
  bc_right : h2Rep u₀ ⟨1, by norm_num⟩ = U 0

/-- Definitional characterization of `IsParabolicCompat`. -/
theorem isParabolicCompat_def (U : ℝ → ℝ) (u₀ : H2₀) :
    IsParabolicCompat U u₀ =
      (h2Rep u₀ ⟨0, by norm_num⟩ = 0 ∧ h2Rep u₀ ⟨1, by norm_num⟩ = U 0) := by
  apply propext; constructor
  · intro h; exact ⟨h.bc_left, h.bc_right⟩
  · rintro ⟨hl, hr⟩; exact ⟨hl, hr⟩

/-- Characterization of `IsParabolicCompat`. -/
@[simp, grind =]
theorem isParabolicCompat_iff (U : ℝ → ℝ) (u₀ : H2₀) :
    IsParabolicCompat U u₀ ↔
      h2Rep u₀ ⟨0, by norm_num⟩ = 0 ∧ h2Rep u₀ ⟨1, by norm_num⟩ = U 0 := by
  rw [isParabolicCompat_def]

/-- Strong $H^2((0, 1))$ solution on $[0, \infty)$ to the parabolic plant PDE (`eq:parabolicSys1`--
`eq:parabolicSys3`, `iasson1`). -/
structure IsParabolicPlantSol (lam : ℝ → ℝ) (hlam : ContinuousOn lam (Icc (0 : ℝ) 1))
    (U : ℝ → ℝ) (u₀ : H2₀) (u : ℝ → H2₀) : Prop where
  sol : IsStrongDirichletHeatSol lam hlam U (fun _ ↦ 0) 0 u
  ic : u 0 = u₀

/-- Definitional characterization of `IsParabolicPlantSol`. -/
theorem isParabolicPlantSol_def (lam : ℝ → ℝ) (hlam : ContinuousOn lam (Icc (0 : ℝ) 1))
    (U : ℝ → ℝ) (u₀ : H2₀) (u : ℝ → H2₀) :
    IsParabolicPlantSol lam hlam U u₀ u =
      (IsStrongDirichletHeatSol lam hlam U (fun _ ↦ 0) 0 u ∧ u 0 = u₀) := by
  apply propext; constructor
  · intro h; exact ⟨h.sol, h.ic⟩
  · rintro ⟨hs, hi⟩; exact ⟨hs, hi⟩

/-- Characterization of `IsParabolicPlantSol`. -/
@[simp, grind =]
theorem isParabolicPlantSol_iff (lam : ℝ → ℝ) (hlam : ContinuousOn lam (Icc (0 : ℝ) 1))
    (U : ℝ → ℝ) (u₀ : H2₀) (u : ℝ → H2₀) :
    IsParabolicPlantSol lam hlam U u₀ u ↔
      IsStrongDirichletHeatSol lam hlam U (fun _ ↦ 0) 0 u ∧ u 0 = u₀ := by
  rw [isParabolicPlantSol_def]

/-- Strong $H^2((0, 1))$ solution on $[0, \infty)$ to the nonlocal parabolic observer PDE
(`eq:parabolicObs1`--`eq:parabolicObs3`, `iasson2`) driven by measurement $Y(t) = u_x(1, t)$. -/
structure IsParabolicObsSol (lam : ℝ → ℝ) (hlam : ContinuousOn lam (Icc (0 : ℝ) 1))
    (p₁ U : ℝ → ℝ) (uHat₀ : H2₀) (u uHat : ℝ → H2₀) : Prop where
  sol : IsStrongDirichletHeatSol lam hlam U
    (fun t ↦ (h2DerivRep (u t) ⟨1, by norm_num⟩ - h2DerivRep (uHat t) ⟨1, by norm_num⟩) •
      spatialSliceLp p₁) 0 uHat
  ic : uHat 0 = uHat₀

/-- Definitional characterization of `IsParabolicObsSol`. -/
theorem isParabolicObsSol_def (lam : ℝ → ℝ) (hlam : ContinuousOn lam (Icc (0 : ℝ) 1))
    (p₁ U : ℝ → ℝ) (uHat₀ : H2₀) (u uHat : ℝ → H2₀) :
    IsParabolicObsSol lam hlam p₁ U uHat₀ u uHat =
      (IsStrongDirichletHeatSol lam hlam U
        (fun t ↦ (h2DerivRep (u t) ⟨1, by norm_num⟩ - h2DerivRep (uHat t) ⟨1, by norm_num⟩) •
          spatialSliceLp p₁) 0 uHat ∧
       uHat 0 = uHat₀) := by
  apply propext; constructor
  · intro h; exact ⟨h.sol, h.ic⟩
  · rintro ⟨hs, hi⟩; exact ⟨hs, hi⟩

/-- Characterization of `IsParabolicObsSol`. -/
@[simp, grind =]
theorem isParabolicObsSol_iff (lam : ℝ → ℝ) (hlam : ContinuousOn lam (Icc (0 : ℝ) 1))
    (p₁ U : ℝ → ℝ) (uHat₀ : H2₀) (u uHat : ℝ → H2₀) :
    IsParabolicObsSol lam hlam p₁ U uHat₀ u uHat ↔
      IsStrongDirichletHeatSol lam hlam U
        (fun t ↦ (h2DerivRep (u t) ⟨1, by norm_num⟩ - h2DerivRep (uHat t) ⟨1, by norm_num⟩) •
          spatialSliceLp p₁) 0 uHat ∧
      uHat 0 = uHat₀ := by
  rw [isParabolicObsSol_def]

/-- Parabolic overshoot constant $M = (1 + \bar{\lambda} e^{2\bar{\lambda}})^2
e^{\bar{\lambda} e^{2\bar{\lambda}}}$ (`eq-overshootM`). -/
def parabolicM (Lbar : ℝ) : ℝ :=
  (1 + Lbar * Real.exp (2 * Lbar)) * (1 + Lbar * Real.exp (2 * Lbar)) *
    Real.exp (Lbar * Real.exp (2 * Lbar))

/-- Definitional formula for `parabolicM`. -/
theorem parabolicM_def (Lbar : ℝ) :
    parabolicM Lbar =
      (1 + Lbar * Real.exp (2 * Lbar)) * (1 + Lbar * Real.exp (2 * Lbar)) *
        Real.exp (Lbar * Real.exp (2 * Lbar)) := by rfl

/-- Positivity of `parabolicM` whenever `0 ≤ Lbar`. -/
theorem parabolicM_pos {Lbar : ℝ} (hL : 0 ≤ Lbar) : 0 < parabolicM Lbar := by
  rw [parabolicM_def]; positivity

end ParabolicDefs

end Papers.arxiv_2401_02516

end
