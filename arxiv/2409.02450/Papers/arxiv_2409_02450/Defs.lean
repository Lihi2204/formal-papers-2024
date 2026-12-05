module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Garejelo, Farzollah Mirzapour, Ali
   Morassaei, "Some extensions from famous theorems for $h$-mid-convex function",
   arXiv:2409.02450, https://arxiv.org/abs/2409.02450. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2409.02450/README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Topology

/-!
# Function Classes and Examples for $h$-Mid-Convex Functions

This module formalizes the definitions, special-case class comparisons, rational Jensen
characterization of mid-convexity, and multiplicative benchmark examples from the introductory
section of `arXiv:2409.02450` under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2409.02450».IsMidConvexOn`: Jensen mid-convexity on a convex subset `I ⊆ ℝ`.
* `Papers.«arxiv-2409.02450».IsGodunovaLevinOn`: Godunova–Levin class $Q(I)$.
* `Papers.«arxiv-2409.02450».IsBrecknerConvexOn`: Breckner $s$-convexity class $K_s^2$.
* `Papers.«arxiv-2409.02450».IsPFunctionOn`: Dragomir–Pečarić–Persson $P$-function class $P(I)$.
* `Papers.«arxiv-2409.02450».IsHConvexOn`, `Papers.«arxiv-2409.02450».IsHConcaveOn`: Varošanec
  $h$-convex ($SX(h, I)$) and $h$-concave ($SV(h, I)$) function classes.
* `Papers.«arxiv-2409.02450».IsHMidConvexOn`: $h$-mid-convexity on `I ⊆ ℝ`.
* `Papers.«arxiv-2409.02450».IsSuperAdditiveOn`, `Papers.«arxiv-2409.02450».IsSubAdditiveOn`,
  `Papers.«arxiv-2409.02450».IsAdditiveOn`: super-additive, sub-additive, and additive functions
  on an additively closed set `J ⊆ ℝ`.
* `Papers.«arxiv-2409.02450».IsSuperMultiplicativeOn`,
  `Papers.«arxiv-2409.02450».IsSubMultiplicativeOn`,
  `Papers.«arxiv-2409.02450».IsMultiplicativeOn`: super-multiplicative, sub-multiplicative, and
  multiplicative functions on a multiplicatively closed set `J ⊆ ℝ`.
* `Papers.«arxiv-2409.02450».isMidConvexOn_iff_rat_jensen`: equivalence between mid-convexity and
  Jensen's inequality for finite rational convex combinations (`\label{eq1.1}`).
* `Papers.«arxiv-2409.02450».IsMidConvexOn.convexOn_of_continuousOn`: every continuous mid-convex
  function on a convex set `I ⊆ ℝ` is convex.
* `Papers.«arxiv-2409.02450».varosanecExampleFun`: the benchmark family
  $h(x) = (c + x)^{p - 1}$ and its multiplicativity, super-multiplicativity, and
  sub-multiplicativity properties on $[0, \infty)$ and $(0, \infty)$.

## Source correspondence

* Introductory definitions, `\label{eq1.1}`, `\label{eq1111}`, `\label{SA}`, `\label{SM}`, class
  identifications for $SX(h, I)$ and $SV(h, I)$, and the benchmark example $h(x) = (c + x)^{p - 1}$
  in `arXiv:2409.02450` (for $c = 0, p = 0$, $x^{-1}$ is defined classically on $(0, \infty)$ and
  extended to $[0, \infty)$ in Lean by `0 ^ (-1 : ℝ) = 0`).
-/

@[expose] public section

namespace Papers.arxiv_2409_02450

/-! ### Special Convexity Classes on Subsets of `ℝ` -/

/-- A function `f : ℝ → ℝ` is mid-convex (Jensen convex) on `I` if `I` is convex and
`f ((x + y) / 2) ≤ (f x + f y) / 2` for all `x, y ∈ I`. -/
def IsMidConvexOn (I : Set ℝ) (f : ℝ → ℝ) : Prop :=
  Convex ℝ I ∧ ∀ ⦃x⦄, x ∈ I → ∀ ⦃y⦄, y ∈ I → f ((x + y) / 2) ≤ (f x + f y) / 2

theorem isMidConvexOn_def (I : Set ℝ) (f : ℝ → ℝ) :
    IsMidConvexOn I f =
      (Convex ℝ I ∧ ∀ ⦃x⦄, x ∈ I → ∀ ⦃y⦄, y ∈ I → f ((x + y) / 2) ≤ (f x + f y) / 2) :=
  rfl

@[simp, grind =]
theorem isMidConvexOn_iff {I : Set ℝ} {f : ℝ → ℝ} :
    IsMidConvexOn I f ↔
      Convex ℝ I ∧ ∀ ⦃x⦄, x ∈ I → ∀ ⦃y⦄, y ∈ I → f ((x + y) / 2) ≤ (f x + f y) / 2 :=
  Iff.rfl

/-- Characterization of mid-convexity on an order-connected subset `I ⊆ ℝ` (i.e., a real
interval). -/
theorem isMidConvexOn_iff_of_ordConnected {I : Set ℝ} (hI : I.OrdConnected) {f : ℝ → ℝ} :
    IsMidConvexOn I f ↔ ∀ ⦃x⦄, x ∈ I → ∀ ⦃y⦄, y ∈ I → f ((x + y) / 2) ≤ (f x + f y) / 2 := by
  simp [IsMidConvexOn, hI.convex]

/-- Constructor for `IsMidConvexOn` on an order-connected subset `I ⊆ ℝ`. -/
theorem IsMidConvexOn.of_ordConnected {I : Set ℝ} (hI : I.OrdConnected) {f : ℝ → ℝ}
    (hf : ∀ ⦃x⦄, x ∈ I → ∀ ⦃y⦄, y ∈ I → f ((x + y) / 2) ≤ (f x + f y) / 2) :
    IsMidConvexOn I f :=
  ⟨hI.convex, hf⟩

/-- Characterization of mid-convexity on a closed interval `Set.Icc a b`. -/
theorem isMidConvexOn_Icc_iff {a b : ℝ} {f : ℝ → ℝ} :
    IsMidConvexOn (Set.Icc a b) f ↔
      ∀ ⦃x⦄, x ∈ Set.Icc a b → ∀ ⦃y⦄, y ∈ Set.Icc a b → f ((x + y) / 2) ≤ (f x + f y) / 2 := by
  simp [IsMidConvexOn, convex_Icc]

/-- Characterization of mid-convexity on an open interval `Set.Ioo a b`. -/
theorem isMidConvexOn_Ioo_iff {a b : ℝ} {f : ℝ → ℝ} :
    IsMidConvexOn (Set.Ioo a b) f ↔
      ∀ ⦃x⦄, x ∈ Set.Ioo a b → ∀ ⦃y⦄, y ∈ Set.Ioo a b → f ((x + y) / 2) ≤ (f x + f y) / 2 := by
  simp [IsMidConvexOn, convex_Ioo]

/-- Every convex function on `I ⊆ ℝ` is mid-convex on `I`. -/
theorem ConvexOn.isMidConvexOn {I : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ I f) :
    IsMidConvexOn I f := by
  refine ⟨hf.1, fun x hx y hy ↦ ?_⟩
  have h := @hf.2 x hx y hy (1 / 2 : ℝ) (1 / 2 : ℝ) (by positivity) (by positivity) (by ring)
  simp only [smul_eq_mul] at h
  have harg : (1 : ℝ) / 2 * x + 1 / 2 * y = (x + y) / 2 := by ring
  rw [harg] at h
  linarith

/-- A function `f : ℝ → ℝ` is a Godunova–Levin function on `I` (belongs to $Q(I)$) if `f` is
non-negative on `I` and `f (t * x + (1 - t) * y) ≤ f x / t + f y / (1 - t)` for all `x, y ∈ I` and
`t ∈ (0, 1)`. -/
def IsGodunovaLevinOn (I : Set ℝ) (f : ℝ → ℝ) : Prop :=
  (∀ ⦃x⦄, x ∈ I → 0 ≤ f x) ∧
    ∀ ⦃x⦄, x ∈ I → ∀ ⦃y⦄, y ∈ I → ∀ ⦃t : ℝ⦄, t ∈ Set.Ioo 0 1 →
      f (t * x + (1 - t) * y) ≤ f x / t + f y / (1 - t)

theorem isGodunovaLevinOn_def (I : Set ℝ) (f : ℝ → ℝ) :
    IsGodunovaLevinOn I f =
      ((∀ ⦃x⦄, x ∈ I → 0 ≤ f x) ∧
        ∀ ⦃x⦄, x ∈ I → ∀ ⦃y⦄, y ∈ I → ∀ ⦃t : ℝ⦄, t ∈ Set.Ioo 0 1 →
          f (t * x + (1 - t) * y) ≤ f x / t + f y / (1 - t)) :=
  rfl

@[simp, grind =]
theorem isGodunovaLevinOn_iff {I : Set ℝ} {f : ℝ → ℝ} :
    IsGodunovaLevinOn I f ↔
      (∀ ⦃x⦄, x ∈ I → 0 ≤ f x) ∧
        ∀ ⦃x⦄, x ∈ I → ∀ ⦃y⦄, y ∈ I → ∀ ⦃t : ℝ⦄, t ∈ Set.Ioo 0 1 →
          f (t * x + (1 - t) * y) ≤ f x / t + f y / (1 - t) :=
  Iff.rfl

/-- A function `f : ℝ → ℝ` is Breckner `s`-convex on `I` (class $K_s^2$ when `I = Set.Ici 0` and
`s ∈ (0, 1]`) if `f` is non-negative on `I` and
`f (t * x + (1 - t) * y) ≤ t ^ s * f x + (1 - t) ^ s * f y` for all `x, y ∈ I` and
`t ∈ [0, 1]`. -/
def IsBrecknerConvexOn (s : ℝ) (I : Set ℝ) (f : ℝ → ℝ) : Prop :=
  (∀ ⦃x⦄, x ∈ I → 0 ≤ f x) ∧
    ∀ ⦃x⦄, x ∈ I → ∀ ⦃y⦄, y ∈ I → ∀ ⦃t : ℝ⦄, t ∈ Set.Icc 0 1 →
      f (t * x + (1 - t) * y) ≤ t ^ s * f x + (1 - t) ^ s * f y

theorem isBrecknerConvexOn_def (s : ℝ) (I : Set ℝ) (f : ℝ → ℝ) :
    IsBrecknerConvexOn s I f =
      ((∀ ⦃x⦄, x ∈ I → 0 ≤ f x) ∧
        ∀ ⦃x⦄, x ∈ I → ∀ ⦃y⦄, y ∈ I → ∀ ⦃t : ℝ⦄, t ∈ Set.Icc 0 1 →
          f (t * x + (1 - t) * y) ≤ t ^ s * f x + (1 - t) ^ s * f y) :=
  rfl

@[simp, grind =]
theorem isBrecknerConvexOn_iff {s : ℝ} {I : Set ℝ} {f : ℝ → ℝ} :
    IsBrecknerConvexOn s I f ↔
      (∀ ⦃x⦄, x ∈ I → 0 ≤ f x) ∧
        ∀ ⦃x⦄, x ∈ I → ∀ ⦃y⦄, y ∈ I → ∀ ⦃t : ℝ⦄, t ∈ Set.Icc 0 1 →
          f (t * x + (1 - t) * y) ≤ t ^ s * f x + (1 - t) ^ s * f y :=
  Iff.rfl

/-- A function `f : ℝ → ℝ` is a $P$-function on `I` (belongs to $P(I)$) if `f` is non-negative on
`I` and `f (t * x + (1 - t) * y) ≤ f x + f y` for all `x, y ∈ I` and `t ∈ [0, 1]`. -/
def IsPFunctionOn (I : Set ℝ) (f : ℝ → ℝ) : Prop :=
  (∀ ⦃x⦄, x ∈ I → 0 ≤ f x) ∧
    ∀ ⦃x⦄, x ∈ I → ∀ ⦃y⦄, y ∈ I → ∀ ⦃t : ℝ⦄, t ∈ Set.Icc 0 1 →
      f (t * x + (1 - t) * y) ≤ f x + f y

theorem isPFunctionOn_def (I : Set ℝ) (f : ℝ → ℝ) :
    IsPFunctionOn I f =
      ((∀ ⦃x⦄, x ∈ I → 0 ≤ f x) ∧
        ∀ ⦃x⦄, x ∈ I → ∀ ⦃y⦄, y ∈ I → ∀ ⦃t : ℝ⦄, t ∈ Set.Icc 0 1 →
          f (t * x + (1 - t) * y) ≤ f x + f y) :=
  rfl

@[simp, grind =]
theorem isPFunctionOn_iff {I : Set ℝ} {f : ℝ → ℝ} :
    IsPFunctionOn I f ↔
      (∀ ⦃x⦄, x ∈ I → 0 ≤ f x) ∧
        ∀ ⦃x⦄, x ∈ I → ∀ ⦃y⦄, y ∈ I → ∀ ⦃t : ℝ⦄, t ∈ Set.Icc 0 1 →
          f (t * x + (1 - t) * y) ≤ f x + f y :=
  Iff.rfl

/-- A function `f : ℝ → ℝ` is `h`-convex on `I` (belongs to Varošanec's class $SX(h, I)$) if `f`
is non-negative on `I` and `f (t * x + (1 - t) * y) ≤ h t * f x + h (1 - t) * f y` for all
`x, y ∈ I` and `t ∈ (0, 1)`. -/
def IsHConvexOn (h : ℝ → ℝ) (I : Set ℝ) (f : ℝ → ℝ) : Prop :=
  (∀ ⦃x⦄, x ∈ I → 0 ≤ f x) ∧
    ∀ ⦃x⦄, x ∈ I → ∀ ⦃y⦄, y ∈ I → ∀ ⦃t : ℝ⦄, t ∈ Set.Ioo 0 1 →
      f (t * x + (1 - t) * y) ≤ h t * f x + h (1 - t) * f y

theorem isHConvexOn_def (h : ℝ → ℝ) (I : Set ℝ) (f : ℝ → ℝ) :
    IsHConvexOn h I f =
      ((∀ ⦃x⦄, x ∈ I → 0 ≤ f x) ∧
        ∀ ⦃x⦄, x ∈ I → ∀ ⦃y⦄, y ∈ I → ∀ ⦃t : ℝ⦄, t ∈ Set.Ioo 0 1 →
          f (t * x + (1 - t) * y) ≤ h t * f x + h (1 - t) * f y) :=
  rfl

@[simp, grind =]
theorem isHConvexOn_iff {h : ℝ → ℝ} {I : Set ℝ} {f : ℝ → ℝ} :
    IsHConvexOn h I f ↔
      (∀ ⦃x⦄, x ∈ I → 0 ≤ f x) ∧
        ∀ ⦃x⦄, x ∈ I → ∀ ⦃y⦄, y ∈ I → ∀ ⦃t : ℝ⦄, t ∈ Set.Ioo 0 1 →
          f (t * x + (1 - t) * y) ≤ h t * f x + h (1 - t) * f y :=
  Iff.rfl

/-- A function `f : ℝ → ℝ` is `h`-concave on `I` (belongs to Varošanec's class $SV(h, I)$) if `f`
is non-negative on `I` and `h t * f x + h (1 - t) * f y ≤ f (t * x + (1 - t) * y)` for all
`x, y ∈ I` and `t ∈ (0, 1)`. -/
def IsHConcaveOn (h : ℝ → ℝ) (I : Set ℝ) (f : ℝ → ℝ) : Prop :=
  (∀ ⦃x⦄, x ∈ I → 0 ≤ f x) ∧
    ∀ ⦃x⦄, x ∈ I → ∀ ⦃y⦄, y ∈ I → ∀ ⦃t : ℝ⦄, t ∈ Set.Ioo 0 1 →
      h t * f x + h (1 - t) * f y ≤ f (t * x + (1 - t) * y)

theorem isHConcaveOn_def (h : ℝ → ℝ) (I : Set ℝ) (f : ℝ → ℝ) :
    IsHConcaveOn h I f =
      ((∀ ⦃x⦄, x ∈ I → 0 ≤ f x) ∧
        ∀ ⦃x⦄, x ∈ I → ∀ ⦃y⦄, y ∈ I → ∀ ⦃t : ℝ⦄, t ∈ Set.Ioo 0 1 →
          h t * f x + h (1 - t) * f y ≤ f (t * x + (1 - t) * y)) :=
  rfl

@[simp, grind =]
theorem isHConcaveOn_iff {h : ℝ → ℝ} {I : Set ℝ} {f : ℝ → ℝ} :
    IsHConcaveOn h I f ↔
      (∀ ⦃x⦄, x ∈ I → 0 ≤ f x) ∧
        ∀ ⦃x⦄, x ∈ I → ∀ ⦃y⦄, y ∈ I → ∀ ⦃t : ℝ⦄, t ∈ Set.Ioo 0 1 →
          h t * f x + h (1 - t) * f y ≤ f (t * x + (1 - t) * y) :=
  Iff.rfl

/-- A function `f : ℝ → ℝ` is `h`-mid-convex on `I` if
`f ((x + y) / 2) ≤ h (1 / 2) * (f x + f y)` for all `x, y ∈ I`. -/
def IsHMidConvexOn (h : ℝ → ℝ) (I : Set ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ ⦃x⦄, x ∈ I → ∀ ⦃y⦄, y ∈ I → f ((x + y) / 2) ≤ h (1 / 2) * (f x + f y)

theorem isHMidConvexOn_def (h : ℝ → ℝ) (I : Set ℝ) (f : ℝ → ℝ) :
    IsHMidConvexOn h I f =
      (∀ ⦃x⦄, x ∈ I → ∀ ⦃y⦄, y ∈ I → f ((x + y) / 2) ≤ h (1 / 2) * (f x + f y)) :=
  rfl

@[simp, grind =]
theorem isHMidConvexOn_iff {h : ℝ → ℝ} {I : Set ℝ} {f : ℝ → ℝ} :
    IsHMidConvexOn h I f ↔
      ∀ ⦃x⦄, x ∈ I → ∀ ⦃y⦄, y ∈ I → f ((x + y) / 2) ≤ h (1 / 2) * (f x + f y) :=
  Iff.rfl

/-! ### Additivity and Multiplicativity Classes for `h` -/

/-- A function `h : ℝ → ℝ` is super-additive on `J` if `J` is closed under addition and
`h x + h y ≤ h (x + y)` for all `x, y ∈ J`. -/
def IsSuperAdditiveOn (J : Set ℝ) (h : ℝ → ℝ) : Prop :=
  (∀ ⦃x⦄, x ∈ J → ∀ ⦃y⦄, y ∈ J → x + y ∈ J) ∧
    ∀ ⦃x⦄, x ∈ J → ∀ ⦃y⦄, y ∈ J → h x + h y ≤ h (x + y)

theorem isSuperAdditiveOn_def (J : Set ℝ) (h : ℝ → ℝ) :
    IsSuperAdditiveOn J h =
      ((∀ ⦃x⦄, x ∈ J → ∀ ⦃y⦄, y ∈ J → x + y ∈ J) ∧
        ∀ ⦃x⦄, x ∈ J → ∀ ⦃y⦄, y ∈ J → h x + h y ≤ h (x + y)) :=
  rfl

@[simp, grind =]
theorem isSuperAdditiveOn_iff {J : Set ℝ} {h : ℝ → ℝ} :
    IsSuperAdditiveOn J h ↔
      (∀ ⦃x⦄, x ∈ J → ∀ ⦃y⦄, y ∈ J → x + y ∈ J) ∧
        ∀ ⦃x⦄, x ∈ J → ∀ ⦃y⦄, y ∈ J → h x + h y ≤ h (x + y) :=
  Iff.rfl

/-- A function `h : ℝ → ℝ` is sub-additive on `J` if `J` is closed under addition and
`h (x + y) ≤ h x + h y` for all `x, y ∈ J`. -/
def IsSubAdditiveOn (J : Set ℝ) (h : ℝ → ℝ) : Prop :=
  (∀ ⦃x⦄, x ∈ J → ∀ ⦃y⦄, y ∈ J → x + y ∈ J) ∧
    ∀ ⦃x⦄, x ∈ J → ∀ ⦃y⦄, y ∈ J → h (x + y) ≤ h x + h y

theorem isSubAdditiveOn_def (J : Set ℝ) (h : ℝ → ℝ) :
    IsSubAdditiveOn J h =
      ((∀ ⦃x⦄, x ∈ J → ∀ ⦃y⦄, y ∈ J → x + y ∈ J) ∧
        ∀ ⦃x⦄, x ∈ J → ∀ ⦃y⦄, y ∈ J → h (x + y) ≤ h x + h y) :=
  rfl

@[simp, grind =]
theorem isSubAdditiveOn_iff {J : Set ℝ} {h : ℝ → ℝ} :
    IsSubAdditiveOn J h ↔
      (∀ ⦃x⦄, x ∈ J → ∀ ⦃y⦄, y ∈ J → x + y ∈ J) ∧
        ∀ ⦃x⦄, x ∈ J → ∀ ⦃y⦄, y ∈ J → h (x + y) ≤ h x + h y :=
  Iff.rfl

/-- A function `h : ℝ → ℝ` is additive on `J` if `J` is closed under addition and
`h (x + y) = h x + h y` for all `x, y ∈ J`. -/
def IsAdditiveOn (J : Set ℝ) (h : ℝ → ℝ) : Prop :=
  (∀ ⦃x⦄, x ∈ J → ∀ ⦃y⦄, y ∈ J → x + y ∈ J) ∧
    ∀ ⦃x⦄, x ∈ J → ∀ ⦃y⦄, y ∈ J → h (x + y) = h x + h y

theorem isAdditiveOn_def (J : Set ℝ) (h : ℝ → ℝ) :
    IsAdditiveOn J h =
      ((∀ ⦃x⦄, x ∈ J → ∀ ⦃y⦄, y ∈ J → x + y ∈ J) ∧
        ∀ ⦃x⦄, x ∈ J → ∀ ⦃y⦄, y ∈ J → h (x + y) = h x + h y) :=
  rfl

@[simp, grind =]
theorem isAdditiveOn_iff {J : Set ℝ} {h : ℝ → ℝ} :
    IsAdditiveOn J h ↔
      (∀ ⦃x⦄, x ∈ J → ∀ ⦃y⦄, y ∈ J → x + y ∈ J) ∧
        ∀ ⦃x⦄, x ∈ J → ∀ ⦃y⦄, y ∈ J → h (x + y) = h x + h y :=
  Iff.rfl

/-- Every additive function on `J` is super-additive on `J`. -/
theorem IsAdditiveOn.isSuperAdditiveOn {J : Set ℝ} {h : ℝ → ℝ} (hh : IsAdditiveOn J h) :
    IsSuperAdditiveOn J h :=
  ⟨hh.1, fun _ hx _ hy ↦ (hh.2 hx hy).symm.le⟩

/-- Every additive function on `J` is sub-additive on `J`. -/
theorem IsAdditiveOn.isSubAdditiveOn {J : Set ℝ} {h : ℝ → ℝ} (hh : IsAdditiveOn J h) :
    IsSubAdditiveOn J h :=
  ⟨hh.1, fun _ hx _ hy ↦ (hh.2 hx hy).le⟩

/-- A function is additive on `J` if and only if it is both super-additive and sub-additive on
`J`. -/
theorem isAdditiveOn_iff_isSuperAdditiveOn_and_isSubAdditiveOn {J : Set ℝ} {h : ℝ → ℝ} :
    IsAdditiveOn J h ↔ IsSuperAdditiveOn J h ∧ IsSubAdditiveOn J h :=
  ⟨fun hh ↦ ⟨hh.isSuperAdditiveOn, hh.isSubAdditiveOn⟩,
    fun ⟨hsup, hsub⟩ ↦ ⟨hsup.1, fun _ hx _ hy ↦ le_antisymm (hsub.2 hx hy) (hsup.2 hx hy)⟩⟩

/-- A function `h : ℝ → ℝ` is super-multiplicative on `J` if `J` is closed under multiplication
and `h x * h y ≤ h (x * y)` for all `x, y ∈ J`. -/
def IsSuperMultiplicativeOn (J : Set ℝ) (h : ℝ → ℝ) : Prop :=
  (∀ ⦃x⦄, x ∈ J → ∀ ⦃y⦄, y ∈ J → x * y ∈ J) ∧
    ∀ ⦃x⦄, x ∈ J → ∀ ⦃y⦄, y ∈ J → h x * h y ≤ h (x * y)

theorem isSuperMultiplicativeOn_def (J : Set ℝ) (h : ℝ → ℝ) :
    IsSuperMultiplicativeOn J h =
      ((∀ ⦃x⦄, x ∈ J → ∀ ⦃y⦄, y ∈ J → x * y ∈ J) ∧
        ∀ ⦃x⦄, x ∈ J → ∀ ⦃y⦄, y ∈ J → h x * h y ≤ h (x * y)) :=
  rfl

@[simp, grind =]
theorem isSuperMultiplicativeOn_iff {J : Set ℝ} {h : ℝ → ℝ} :
    IsSuperMultiplicativeOn J h ↔
      (∀ ⦃x⦄, x ∈ J → ∀ ⦃y⦄, y ∈ J → x * y ∈ J) ∧
        ∀ ⦃x⦄, x ∈ J → ∀ ⦃y⦄, y ∈ J → h x * h y ≤ h (x * y) :=
  Iff.rfl

/-- A function `h : ℝ → ℝ` is sub-multiplicative on `J` if `J` is closed under multiplication and
`h (x * y) ≤ h x * h y` for all `x, y ∈ J`. -/
def IsSubMultiplicativeOn (J : Set ℝ) (h : ℝ → ℝ) : Prop :=
  (∀ ⦃x⦄, x ∈ J → ∀ ⦃y⦄, y ∈ J → x * y ∈ J) ∧
    ∀ ⦃x⦄, x ∈ J → ∀ ⦃y⦄, y ∈ J → h (x * y) ≤ h x * h y

theorem isSubMultiplicativeOn_def (J : Set ℝ) (h : ℝ → ℝ) :
    IsSubMultiplicativeOn J h =
      ((∀ ⦃x⦄, x ∈ J → ∀ ⦃y⦄, y ∈ J → x * y ∈ J) ∧
        ∀ ⦃x⦄, x ∈ J → ∀ ⦃y⦄, y ∈ J → h (x * y) ≤ h x * h y) :=
  rfl

@[simp, grind =]
theorem isSubMultiplicativeOn_iff {J : Set ℝ} {h : ℝ → ℝ} :
    IsSubMultiplicativeOn J h ↔
      (∀ ⦃x⦄, x ∈ J → ∀ ⦃y⦄, y ∈ J → x * y ∈ J) ∧
        ∀ ⦃x⦄, x ∈ J → ∀ ⦃y⦄, y ∈ J → h (x * y) ≤ h x * h y :=
  Iff.rfl

/-- A function `h : ℝ → ℝ` is multiplicative on `J` if `J` is closed under multiplication and
`h (x * y) = h x * h y` for all `x, y ∈ J`. -/
def IsMultiplicativeOn (J : Set ℝ) (h : ℝ → ℝ) : Prop :=
  (∀ ⦃x⦄, x ∈ J → ∀ ⦃y⦄, y ∈ J → x * y ∈ J) ∧
    ∀ ⦃x⦄, x ∈ J → ∀ ⦃y⦄, y ∈ J → h (x * y) = h x * h y

theorem isMultiplicativeOn_def (J : Set ℝ) (h : ℝ → ℝ) :
    IsMultiplicativeOn J h =
      ((∀ ⦃x⦄, x ∈ J → ∀ ⦃y⦄, y ∈ J → x * y ∈ J) ∧
        ∀ ⦃x⦄, x ∈ J → ∀ ⦃y⦄, y ∈ J → h (x * y) = h x * h y) :=
  rfl

@[simp, grind =]
theorem isMultiplicativeOn_iff {J : Set ℝ} {h : ℝ → ℝ} :
    IsMultiplicativeOn J h ↔
      (∀ ⦃x⦄, x ∈ J → ∀ ⦃y⦄, y ∈ J → x * y ∈ J) ∧
        ∀ ⦃x⦄, x ∈ J → ∀ ⦃y⦄, y ∈ J → h (x * y) = h x * h y :=
  Iff.rfl

/-- Every multiplicative function on `J` is super-multiplicative on `J`. -/
theorem IsMultiplicativeOn.isSuperMultiplicativeOn {J : Set ℝ} {h : ℝ → ℝ}
    (hh : IsMultiplicativeOn J h) : IsSuperMultiplicativeOn J h :=
  ⟨hh.1, fun _ hx _ hy ↦ (hh.2 hx hy).symm.le⟩

/-- Every multiplicative function on `J` is sub-multiplicative on `J`. -/
theorem IsMultiplicativeOn.isSubMultiplicativeOn {J : Set ℝ} {h : ℝ → ℝ}
    (hh : IsMultiplicativeOn J h) : IsSubMultiplicativeOn J h :=
  ⟨hh.1, fun _ hx _ hy ↦ (hh.2 hx hy).le⟩

/-- A function is multiplicative on `J` if and only if it is both super-multiplicative and
sub-multiplicative on `J`. -/
theorem isMultiplicativeOn_iff_isSuperMultiplicativeOn_and_isSubMultiplicativeOn
    {J : Set ℝ} {h : ℝ → ℝ} :
    IsMultiplicativeOn J h ↔ IsSuperMultiplicativeOn J h ∧ IsSubMultiplicativeOn J h :=
  ⟨fun hh ↦ ⟨hh.isSuperMultiplicativeOn, hh.isSubMultiplicativeOn⟩,
    fun ⟨hsup, hsub⟩ ↦ ⟨hsup.1, fun _ hx _ hy ↦ le_antisymm (hsub.2 hx hy) (hsup.2 hx hy)⟩⟩

/-! ### Rational Jensen Inequality and Continuity Criterion for Mid-Convexity -/

private lemma avg_mem_of_convex {I : Set ℝ} (hI : Convex ℝ I) {m : ℕ} (hm : 0 < m)
    {x : Fin m → ℝ} (hx : ∀ i, x i ∈ I) :
    (∑ i, x i) / (m : ℝ) ∈ I := by
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hcm := hI.centerMass_mem (t := Finset.univ) (w := fun _ : Fin m ↦ (1 : ℝ))
    (z := x) (fun _ _ ↦ zero_le_one) (by simp [hm]) (fun i _ ↦ hx i)
  simpa [Finset.centerMass, div_eq_inv_mul, hmR.ne'] using hcm

private lemma isMidConvexOn_pow_two_avg_le {I : Set ℝ} {f : ℝ → ℝ} (hf : IsMidConvexOn I f) :
    ∀ k : ℕ, ∀ x : Fin (2 ^ k) → ℝ, (∀ i, x i ∈ I) →
      f ((∑ i, x i) / ((2 ^ k : ℕ) : ℝ)) ≤ (∑ i, f (x i)) / ((2 ^ k : ℕ) : ℝ)
  | 0, x, _ => by
    simp
  | k + 1, x, hx => by
    have h2pow : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := by ring
    let xL : Fin (2 ^ k) → ℝ := fun i ↦ x (Fin.cast h2pow (Fin.castAdd (2 ^ k) i))
    let xR : Fin (2 ^ k) → ℝ := fun i ↦ x (Fin.cast h2pow (Fin.natAdd (2 ^ k) i))
    have hxL_mem : ∀ i, xL i ∈ I := fun i ↦ hx _
    have hxR_mem : ∀ i, xR i ∈ I := fun i ↦ hx _
    have hpow_pos : 0 < 2 ^ k := Nat.pos_of_ne_zero (by positivity)
    have havgL_mem : (∑ i, xL i) / ((2 ^ k : ℕ) : ℝ) ∈ I :=
      avg_mem_of_convex hf.1 hpow_pos hxL_mem
    have havgR_mem : (∑ i, xR i) / ((2 ^ k : ℕ) : ℝ) ∈ I :=
      avg_mem_of_convex hf.1 hpow_pos hxR_mem
    have hsum_split : ∀ g : Fin (2 ^ (k + 1)) → ℝ,
        ∑ i : Fin (2 ^ (k + 1)), g i =
          (∑ i : Fin (2 ^ k), g (Fin.cast h2pow (Fin.castAdd (2 ^ k) i))) +
            ∑ i : Fin (2 ^ k), g (Fin.cast h2pow (Fin.natAdd (2 ^ k) i)) := by
      intro g
      calc
        ∑ i : Fin (2 ^ (k + 1)), g i
          = ∑ j : Fin (2 ^ k + 2 ^ k), g (Fin.cast h2pow j) := by
            refine Finset.sum_bij (fun i _ ↦ Fin.cast h2pow.symm i) (fun _ _ ↦ Finset.mem_univ _)
              (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
              (fun j _ ↦ ⟨Fin.cast h2pow j, Finset.mem_univ _, by ext; simp⟩) ?_
            intro i _
            simp
        _ = (∑ i : Fin (2 ^ k), g (Fin.cast h2pow (Fin.castAdd (2 ^ k) i))) +
              ∑ i : Fin (2 ^ k), g (Fin.cast h2pow (Fin.natAdd (2 ^ k) i)) :=
            Fin.sum_univ_add (fun j ↦ g (Fin.cast h2pow j))
    have hsum_x : (∑ i : Fin (2 ^ (k + 1)), x i) = (∑ i, xL i) + ∑ i, xR i :=
      hsum_split x
    have hsum_fx : (∑ i : Fin (2 ^ (k + 1)), f (x i)) = (∑ i, f (xL i)) + ∑ i, f (xR i) :=
      hsum_split (fun i ↦ f (x i))
    have hcast : ((2 ^ (k + 1) : ℕ) : ℝ) = 2 * ((2 ^ k : ℕ) : ℝ) := by
      push_cast
      ring
    have hsplit :
        (∑ i : Fin (2 ^ (k + 1)), x i) / ((2 ^ (k + 1) : ℕ) : ℝ) =
          ((∑ i, xL i) / ((2 ^ k : ℕ) : ℝ) + (∑ i, xR i) / ((2 ^ k : ℕ) : ℝ)) / 2 := by
      rw [hsum_x, hcast]
      ring
    rw [hsplit]
    calc
      f (((∑ i, xL i) / ((2 ^ k : ℕ) : ℝ) + (∑ i, xR i) / ((2 ^ k : ℕ) : ℝ)) / 2)
        ≤ (f ((∑ i, xL i) / ((2 ^ k : ℕ) : ℝ)) + f ((∑ i, xR i) / ((2 ^ k : ℕ) : ℝ))) / 2 :=
          hf.2 havgL_mem havgR_mem
      _ ≤ ((∑ i, f (xL i)) / ((2 ^ k : ℕ) : ℝ) + (∑ i, f (xR i)) / ((2 ^ k : ℕ) : ℝ)) / 2 := by
          have ihL := isMidConvexOn_pow_two_avg_le hf k xL hxL_mem
          have ihR := isMidConvexOn_pow_two_avg_le hf k xR hxR_mem
          linarith
      _ = (∑ i : Fin (2 ^ (k + 1)), f (x i)) / ((2 ^ (k + 1) : ℕ) : ℝ) := by
          rw [hsum_fx, hcast]
          ring

private lemma isMidConvexOn_avg_le {I : Set ℝ} {f : ℝ → ℝ} (hf : IsMidConvexOn I f)
    {m : ℕ} (hm : 0 < m) (x : Fin m → ℝ) (hx : ∀ i, x i ∈ I) :
    f ((∑ i, x i) / (m : ℝ)) ≤ (∑ i, f (x i)) / (m : ℝ) := by
  have hm_lt : m < 2 ^ m := m.lt_two_pow_self
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let avg := (∑ i, x i) / (m : ℝ)
  have havg_mem : avg ∈ I := avg_mem_of_convex hf.1 hm hx
  let y : Fin (2 ^ m) → ℝ := fun j ↦
    if h : j.1 < m then x ⟨j.1, h⟩ else avg
  have hy_mem : ∀ j, y j ∈ I := by
    intro j
    dsimp [y]
    split_ifs with h
    · exact hx ⟨j.1, h⟩
    · exact havg_mem
  have hpow := isMidConvexOn_pow_two_avg_le hf m y hy_mem
  have hsum_y : ∑ j : Fin (2 ^ m), y j = (∑ i, x i) + ((2 ^ m - m : ℕ) : ℝ) * avg := by
    calc
      ∑ j : Fin (2 ^ m), y j
        = ∑ j : Fin (m + (2 ^ m - m)),
            (if h : j.1 < m then x ⟨j.1, h⟩ else avg) := by
          refine Finset.sum_bij (fun j _ ↦ Fin.cast (by omega) j) (fun _ _ ↦ Finset.mem_univ _)
            (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
            (fun k _ ↦ ⟨Fin.cast (by omega) k, Finset.mem_univ _, by ext; simp⟩) ?_
          intro j _
          simp [y]
      _ = (∑ i : Fin m, x i) + ∑ _ : Fin (2 ^ m - m), avg := by
          rw [Fin.sum_univ_add]
          congr 1
          · refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp [i.isLt]
          · refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hnot : ¬ (m + i.1 < m) := by omega
            simp [hnot]
      _ = (∑ i, x i) + ((2 ^ m - m : ℕ) : ℝ) * avg := by simp
  have hsum_fy :
      ∑ j : Fin (2 ^ m), f (y j) = (∑ i, f (x i)) + ((2 ^ m - m : ℕ) : ℝ) * f avg := by
    calc
      ∑ j : Fin (2 ^ m), f (y j)
        = ∑ j : Fin (m + (2 ^ m - m)),
            f (if h : j.1 < m then x ⟨j.1, h⟩ else avg) := by
          refine Finset.sum_bij (fun j _ ↦ Fin.cast (by omega) j) (fun _ _ ↦ Finset.mem_univ _)
            (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
            (fun k _ ↦ ⟨Fin.cast (by omega) k, Finset.mem_univ _, by ext; simp⟩) ?_
          intro j _
          simp [y]
      _ = (∑ i : Fin m, f (x i)) + ∑ _ : Fin (2 ^ m - m), f avg := by
          rw [Fin.sum_univ_add]
          congr 1
          · refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp [i.isLt]
          · refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hnot : ¬ (m + i.1 < m) := by omega
            simp [hnot]
      _ = (∑ i, f (x i)) + ((2 ^ m - m : ℕ) : ℝ) * f avg := by simp
  have hsub : ((2 ^ m - m : ℕ) : ℝ) = ((2 ^ m : ℕ) : ℝ) - m := by
    exact Nat.cast_sub hm_lt.le
  have hpos : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) := by positivity
  have havg_y : (∑ j, y j) / ((2 ^ m : ℕ) : ℝ) = avg := by
    rw [hsum_y, hsub]
    dsimp [avg]
    field_simp [hmR.ne', hpos.ne']
    ring
  rw [havg_y, hsum_fy, hsub] at hpow
  have hpow2 : f avg * ((2 ^ m : ℕ) : ℝ) ≤
      (∑ i, f (x i)) + (((2 ^ m : ℕ) : ℝ) - m) * f avg :=
    (le_div_iff₀ hpos).mp hpow
  have hmul : f avg * (m : ℝ) ≤ ∑ i, f (x i) := by linarith
  exact (le_div_iff₀ hmR).mpr hmul

private lemma isMidConvexOn_nat_weighted_le {I : Set ℝ} {f : ℝ → ℝ} (hf : IsMidConvexOn I f) :
    ∀ {n : ℕ} (k : Fin n → ℕ) (x : Fin n → ℝ),
      0 < ∑ i, k i → (∀ i, x i ∈ I) →
        f ((∑ i, (k i : ℝ) * x i) / (∑ i, (k i : ℝ))) ≤
          (∑ i, (k i : ℝ) * f (x i)) / (∑ i, (k i : ℝ)) := by
  intro n k x hkpos hx
  -- Expand each `x i` with multiplicity `k i` into a tuple of length `M = ∑ i, k i`.
  let S : ℕ → ℕ := fun r ↦ ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < r), k j
  have hS0 : S 0 = 0 := by simp [S]
  have hSn : S n = ∑ i, k i := by
    simp only [S]
    congr 1
    ext j
    simp
  have hS_succ : ∀ i : Fin n, S (i.1 + 1) = S i.1 + k i := by
    intro i
    simp only [S]
    have hfilter :
        Finset.univ.filter (fun j : Fin n ↦ j.1 < i.1 + 1) =
          insert i (Finset.univ.filter (fun j : Fin n ↦ j.1 < i.1)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
        · exact Or.inr hlt
        · exact Or.inl (Fin.ext heq)
      · rintro (rfl | hlt)
        · omega
        · omega
    rw [hfilter, Finset.sum_insert]
    · ring
    · simp
  have hS_mono : Monotone S := by
    intro a b hab
    refine Finset.sum_le_sum_of_subset fun j hj ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    omega
  -- Map each `t : Fin (∑ i, k i)` to the unique block `idx t : Fin n` with
  -- `S (idx t) ≤ t < S (idx t + 1)`.
  have hexists_block : ∀ t : Fin (∑ i, k i), ∃ i : Fin n, S i.1 ≤ t.1 ∧ t.1 < S (i.1 + 1) := by
    intro t
    by_contra! hnone
    have hle : ∀ r ≤ n, S r ≤ t.1 := by
      intro r hr
      induction r with
      | zero => simp [hS0]
      | succ r ih =>
        have hrn : r < n := Nat.lt_of_succ_le hr
        exact hnone ⟨r, hrn⟩ (ih hrn.le)
    have := hle n le_rfl
    rw [hSn] at this
    exact absurd this (not_le.mpr t.isLt)
  let idx : Fin (∑ i, k i) → Fin n := fun t ↦ Classical.choose (hexists_block t)
  have hidx_spec : ∀ t : Fin (∑ i, k i), S (idx t).1 ≤ t.1 ∧ t.1 < S ((idx t).1 + 1) :=
    fun t ↦ Classical.choose_spec (hexists_block t)
  have hidx_iff : ∀ (t : Fin (∑ i, k i)) (i : Fin n),
      idx t = i ↔ S i.1 ≤ t.1 ∧ t.1 < S (i.1 + 1) := by
    intro t i
    constructor
    · rintro rfl
      exact hidx_spec t
    · rintro ⟨hlo, hhi⟩
      have ⟨hlo', hhi'⟩ := hidx_spec t
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have : S ((idx t).1 + 1) ≤ S i.1 := hS_mono (Nat.succ_le_of_lt hlt)
        omega
      · have : S (i.1 + 1) ≤ S (idx t).1 := hS_mono (Nat.succ_le_of_lt hgt)
        omega
  have hcard_fiber : ∀ i : Fin n,
      (Finset.univ.filter (fun t : Fin (∑ j, k j) ↦ idx t = i)).card = k i := by
    intro i
    have hbij :
        (Finset.univ.filter (fun t : Fin (∑ j, k j) ↦ idx t = i)).card =
          (Finset.Ico (S i.1) (S (i.1 + 1))).card := by
      refine Finset.card_bij (fun t _ ↦ t.1) ?_ ?_ ?_
      · intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hidx_iff] at ht
        exact Finset.mem_Ico.mpr ht
      · intro t₁ _ t₂ _ hval
        exact Fin.ext hval
      · intro m hm
        rw [Finset.mem_Ico] at hm
        have hm_lt : m < ∑ j, k j := by
          calc
            m < S (i.1 + 1) := hm.2
            _ ≤ S n := hS_mono (Nat.succ_le_of_lt i.isLt)
            _ = ∑ j, k j := hSn
        refine ⟨⟨m, hm_lt⟩, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hidx_iff]
        exact hm
    rw [hbij, Nat.card_Ico, hS_succ, Nat.add_sub_cancel_left]
  let y : Fin (∑ i, k i) → ℝ := fun t ↦ x (idx t)
  have hy_mem : ∀ t, y t ∈ I := fun t ↦ hx (idx t)
  have havg := isMidConvexOn_avg_le hf hkpos y hy_mem
  have hsum_eq :
      ∀ g : ℝ → ℝ, ∑ t : Fin (∑ i, k i), g (y t) = ∑ i : Fin n, (k i : ℝ) * g (x i) := by
    intro g
    calc
      ∑ t : Fin (∑ i, k i), g (y t)
        = ∑ i : Fin n, ∑ t ∈ Finset.univ.filter (fun t ↦ idx t = i), g (x (idx t)) := by
          symm
          exact Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
      _ = ∑ i : Fin n, ∑ _t ∈ Finset.univ.filter (fun t ↦ idx t = i), g (x i) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun t ht ↦ ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
          rw [ht]
      _ = ∑ i : Fin n, (k i : ℝ) * g (x i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_const, hcard_fiber, nsmul_eq_mul]
  have hsum_x := hsum_eq id
  have hsum_fx := hsum_eq f
  simp only [id_eq] at hsum_x
  rw [Nat.cast_sum] at havg
  rwa [hsum_x, hsum_fx] at havg

/-- Jensen's inequality for rational convex combinations: if `f : ℝ → ℝ` is mid-convex on `I`,
then `f (∑ i, (w i : ℝ) * x i) ≤ ∑ i, (w i : ℝ) * f (x i)` for every finite rational convex
combination of points in `I`. -/
theorem IsMidConvexOn.rat_jensen_le {I : Set ℝ} {f : ℝ → ℝ} (hf : IsMidConvexOn I f)
    {n : ℕ} (w : Fin n → ℚ) (x : Fin n → ℝ)
    (hw_nonneg : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1) (hx : ∀ i, x i ∈ I) :
    f (∑ i, (w i : ℝ) * x i) ≤ ∑ i, (w i : ℝ) * f (x i) := by
  let D : ℕ := ∏ i : Fin n, (w i).den
  have hD_pos : 0 < D := Finset.prod_pos fun i _ ↦ (w i).den_pos
  have hD_dvd : ∀ i : Fin n, (w i).den ∣ D := fun i ↦ Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  let k : Fin n → ℕ := fun i ↦ (w i).num.toNat * (D / (w i).den)
  have hw_eq : ∀ i : Fin n, (w i : ℝ) = (k i : ℝ) / (D : ℝ) := by
    intro i
    have hnum_nonneg : 0 ≤ (w i).num := Rat.num_nonneg.mpr (hw_nonneg i)
    have htoNat : ((w i).num.toNat : ℤ) = (w i).num := Int.toNat_of_nonneg hnum_nonneg
    have hdvd : (w i).den ∣ D := hD_dvd i
    have hden_pos : (0 : ℝ) < (w i).den := Nat.cast_pos.mpr (w i).den_pos
    have hD_split : (D : ℝ) = ((w i).den : ℝ) * ((D / (w i).den : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
    calc
      (w i : ℝ) = ((w i).num : ℝ) / ((w i).den : ℝ) := by
          exact_mod_cast (Rat.num_div_den (w i)).symm
      _ = (((w i).num.toNat : ℤ) : ℝ) / ((w i).den : ℝ) := by rw [htoNat]
      _ = ((k i : ℝ)) / (D : ℝ) := by
          dsimp [k]
          push_cast
          rw [hD_split]
          have hq_ne : ((D / (w i).den : ℕ) : ℝ) ≠ 0 := by
            have hq_pos : 0 < D / (w i).den :=
              Nat.div_pos (Nat.le_of_dvd hD_pos hdvd) (w i).den_pos
            positivity
          field_simp [hden_pos.ne', hq_ne]
  have hsum_div : ∀ g : Fin n → ℝ, (∑ i, g i) / (D : ℝ) = ∑ i, g i / (D : ℝ) := by
    intro g
    simp_rw [div_eq_mul_inv, Finset.sum_mul]
  have hsum_kR : (∑ i, (k i : ℝ)) = (D : ℝ) := by
    have h1 : (∑ i, (w i : ℝ)) = 1 := by exact_mod_cast hw_sum
    have hD_ne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
    have : (∑ i, (k i : ℝ)) / (D : ℝ) = 1 := by
      rw [hsum_div]
      simpa only [hw_eq] using h1
    exact (div_eq_one_iff_eq hD_ne).mp this
  have hsum_k : ∑ i, k i = D := by
    exact_mod_cast hsum_kR
  have hk_pos : 0 < ∑ i, k i := hsum_k ▸ hD_pos
  have hnat := isMidConvexOn_nat_weighted_le hf k x hk_pos hx
  rw [hsum_kR] at hnat
  have hconv_x : ∑ i, (w i : ℝ) * x i = (∑ i, (k i : ℝ) * x i) / (D : ℝ) := by
    rw [hsum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hw_eq i, div_mul_eq_mul_div]
  have hconv_fx : ∑ i, (w i : ℝ) * f (x i) = (∑ i, (k i : ℝ) * f (x i)) / (D : ℝ) := by
    rw [hsum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hw_eq i, div_mul_eq_mul_div]
  rwa [hconv_x, hconv_fx]

/-- Characterization of mid-convexity via rational Jensen's inequality on a convex set `I ⊆ ℝ`. -/
theorem isMidConvexOn_iff_rat_jensen {I : Set ℝ} (hI : Convex ℝ I) {f : ℝ → ℝ} :
    IsMidConvexOn I f ↔
      ∀ (n : ℕ) (w : Fin n → ℚ) (x : Fin n → ℝ),
        (∀ i, 0 ≤ w i) → ∑ i, w i = 1 → (∀ i, x i ∈ I) →
          f (∑ i, (w i : ℝ) * x i) ≤ ∑ i, (w i : ℝ) * f (x i) := by
  constructor
  · intro hf n w x hw_nonneg hw_sum hx
    exact hf.rat_jensen_le w x hw_nonneg hw_sum hx
  · intro hrat
    refine ⟨hI, fun a ha b hb ↦ ?_⟩
    let w : Fin 2 → ℚ := ![1 / 2, 1 / 2]
    let x : Fin 2 → ℝ := ![a, b]
    have hw_nonneg : ∀ i, 0 ≤ w i := by
      intro i
      fin_cases i <;> norm_num [w]
    have hw_sum : ∑ i, w i = 1 := by
      simp [Fin.sum_univ_two, w]
      norm_num
    have hx_mem : ∀ i, x i ∈ I := by
      intro i
      fin_cases i <;> simpa [x]
    have h := hrat 2 w x hw_nonneg hw_sum hx_mem
    simp only [Fin.sum_univ_two, w, x, Matrix.cons_val_zero, Matrix.cons_val_one] at h
    push_cast at h
    have harg : (1 : ℝ) / 2 * a + 1 / 2 * b = (a + b) / 2 := by ring
    rw [harg] at h
    linarith

/-- Every continuous mid-convex function on a convex set `I ⊆ ℝ` is convex on `I`. -/
theorem IsMidConvexOn.convexOn_of_continuousOn {I : Set ℝ} {f : ℝ → ℝ}
    (hf : IsMidConvexOn I f) (hcont : ContinuousOn f I) : ConvexOn ℝ I f := by
  refine convexOn_iff_forall_pos.mpr ⟨hf.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hb_eq : b = 1 - a := by linarith
  subst hb_eq
  have ha_lt_one : a < 1 := by linarith
  -- Approximate `a ∈ (0, 1)` by a sequence of rationals `q k ∈ (0, 1)` via `Rat.denseRange_cast`.
  have hdense : DenseRange ((↑) : ℚ → ℝ) := Rat.denseRange_cast
  have hmem_closure : a ∈ closure (((↑) : ℚ → ℝ) '' {q : ℚ | 0 < q ∧ q < 1}) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    let δ := min ε (min a (1 - a))
    have hδ_pos : 0 < δ := lt_min hε (lt_min ha (by linarith))
    obtain ⟨q, hq⟩ := Metric.mem_closure_iff.mp (hdense a) δ hδ_pos
    obtain ⟨q0, rfl⟩ := hq.1
    rw [Real.dist_eq] at hq
    have habs := abs_lt.mp hq.2
    have hq_gt : 0 < (q0 : ℝ) := by
      have h1 : a - δ < (q0 : ℝ) := by linarith [habs.1, habs.2]
      have h2 : δ ≤ a := (min_le_right _ _).trans (min_le_left _ _)
      linarith
    have hq_lt : (q0 : ℝ) < 1 := by
      have h1 : (q0 : ℝ) < a + δ := by linarith [habs.1, habs.2]
      have h2 : δ ≤ 1 - a := (min_le_right _ _).trans (min_le_right _ _)
      linarith
    refine ⟨(q0 : ℝ), ⟨q0, ⟨by exact_mod_cast hq_gt, by exact_mod_cast hq_lt⟩, rfl⟩, ?_⟩
    rw [Real.dist_eq]
    exact hq.2.trans_le (min_le_left _ _)
  obtain ⟨u, hu_mem, hu_tendsto⟩ := mem_closure_iff_seq_limit.mp hmem_closure
  have hcombo_mem : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → t * x + (1 - t) * y ∈ I := by
    intro t ht0 ht1
    simpa [smul_eq_mul] using hf.1 hx hy ht0 (by linarith) (by ring)
  have hu_ineq : ∀ k : ℕ, f (u k * x + (1 - u k) * y) ≤ u k * f x + (1 - u k) * f y := by
    intro k
    obtain ⟨q, ⟨hq0, hq1⟩, hqu⟩ := hu_mem k
    rw [← hqu]
    let w : Fin 2 → ℚ := ![q, 1 - q]
    let pts : Fin 2 → ℝ := ![x, y]
    have hw_nonneg : ∀ i, 0 ≤ w i := by
      intro i
      fin_cases i
      · exact hq0.le
      · simp [w]; linarith
    have hw_sum : ∑ i, w i = 1 := by simp [Fin.sum_univ_two, w]
    have hpts : ∀ i, pts i ∈ I := by
      intro i
      fin_cases i <;> simpa [pts]
    have hj := hf.rat_jensen_le w pts hw_nonneg hw_sum hpts
    simpa [Fin.sum_univ_two, w, pts] using hj
  have hseg_tendsto :
      Filter.Tendsto (fun k ↦ u k * x + (1 - u k) * y) Filter.atTop
        (nhdsWithin (a * x + (1 - a) * y) I) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · exact ((hu_tendsto.mul_const x).add ((tendsto_const_nhds.sub hu_tendsto).mul_const y))
    · refine Filter.Eventually.of_forall fun k ↦ ?_
      obtain ⟨q, ⟨hq0, hq1⟩, hqu⟩ := hu_mem k
      rw [← hqu]
      exact hcombo_mem (q : ℝ) (by exact_mod_cast hq0.le) (by exact_mod_cast hq1.le)
  have ha_mem : a * x + (1 - a) * y ∈ I := hcombo_mem a ha.le ha_lt_one.le
  have hflim :
      Filter.Tendsto (fun k ↦ f (u k * x + (1 - u k) * y)) Filter.atTop
        (nhds (f (a * x + (1 - a) * y))) :=
    (hcont (a * x + (1 - a) * y) ha_mem).tendsto.comp hseg_tendsto
  have hrlim :
      Filter.Tendsto (fun k ↦ u k * f x + (1 - u k) * f y) Filter.atTop
        (nhds (a * f x + (1 - a) * f y)) :=
    (hu_tendsto.mul_const (f x)).add ((tendsto_const_nhds.sub hu_tendsto).mul_const (f y))
  have hle := le_of_tendsto_of_tendsto hflim hrlim (Filter.Eventually.of_forall hu_ineq)
  simpa [smul_eq_mul] using hle

/-! ### Varošanec Special-Case Class Identifications -/

/-- On a convex set `I ⊆ ℝ`, `IsHConvexOn id I f` holds if and only if `f` is non-negative on `I`
and convex on `I` ($SX(\mathrm{id}, I)$ equals the non-negative convex functions on `I`). -/
theorem isHConvexOn_id_iff {I : Set ℝ} (hI : Convex ℝ I) {f : ℝ → ℝ} :
    IsHConvexOn id I f ↔ (∀ ⦃x⦄, x ∈ I → 0 ≤ f x) ∧ ConvexOn ℝ I f := by
  refine ⟨fun ⟨hnonneg, hineq⟩ ↦ ⟨hnonneg, ?_⟩, fun ⟨hnonneg, hconv⟩ ↦ ⟨hnonneg, ?_⟩⟩
  · refine convexOn_iff_forall_pos.mpr ⟨hI, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hb_eq : b = 1 - a := by linarith
    subst hb_eq
    have ha1 : a < 1 := by linarith
    simpa [smul_eq_mul] using hineq hx hy ⟨ha, ha1⟩
  · intro x hx y hy t ht
    simpa [smul_eq_mul] using hconv.2 hx hy ht.1.le (by linarith [ht.2]) (by ring)

/-- On a convex set `I ⊆ ℝ`, `IsHConcaveOn id I f` holds if and only if `f` is non-negative on `I`
and concave on `I` ($SV(\mathrm{id}, I)$ equals the non-negative concave functions on `I`). -/
theorem isHConcaveOn_id_iff {I : Set ℝ} (hI : Convex ℝ I) {f : ℝ → ℝ} :
    IsHConcaveOn id I f ↔ (∀ ⦃x⦄, x ∈ I → 0 ≤ f x) ∧ ConcaveOn ℝ I f := by
  refine ⟨fun ⟨hnonneg, hineq⟩ ↦ ⟨hnonneg, ?_⟩, fun ⟨hnonneg, hconc⟩ ↦ ⟨hnonneg, ?_⟩⟩
  · refine concaveOn_iff_forall_pos.mpr ⟨hI, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hb_eq : b = 1 - a := by linarith
    subst hb_eq
    have ha1 : a < 1 := by linarith
    simpa [smul_eq_mul] using hineq hx hy ⟨ha, ha1⟩
  · intro x hx y hy t ht
    simpa [smul_eq_mul] using hconc.2 hx hy ht.1.le (by linarith [ht.2]) (by ring)

/-- For `h(t) = 1 / t`, `IsHConvexOn (fun t ↦ 1 / t) I f` coincides with the Godunova–Levin class
`IsGodunovaLevinOn I f` ($SX(t \mapsto 1/t, I) = Q(I)$). -/
theorem isHConvexOn_inv_iff_isGodunovaLevinOn {I : Set ℝ} {f : ℝ → ℝ} :
    IsHConvexOn (fun t ↦ 1 / t) I f ↔ IsGodunovaLevinOn I f := by
  simp only [IsHConvexOn, IsGodunovaLevinOn, one_div_mul_eq_div]

/-- Every $P$-function on `I` belongs to $SX(1, I)$ (`P(I) ⊆ SX(1, I)`). -/
theorem IsPFunctionOn.isHConvexOn_const_one {I : Set ℝ} {f : ℝ → ℝ}
    (hf : IsPFunctionOn I f) : IsHConvexOn (fun _ ↦ 1) I f :=
  ⟨hf.1, fun _ hx _ hy _ ht ↦ by
    simpa using hf.2 hx hy (Set.Ioo_subset_Icc_self ht)⟩

/-- Every Breckner `s`-convex function on `I` belongs to $SX(t \mapsto t^s, I)$ (in particular,
$K_s^2 \subseteq SX(t \mapsto t^s, [0, \infty))$ for $s \in (0, 1)$). -/
theorem IsBrecknerConvexOn.isHConvexOn_rpow {s : ℝ} {I : Set ℝ} {f : ℝ → ℝ}
    (hf : IsBrecknerConvexOn s I f) : IsHConvexOn (fun t ↦ t ^ s) I f :=
  ⟨hf.1, fun _ hx _ hy _ ht ↦ hf.2 hx hy (Set.Ioo_subset_Icc_self ht)⟩

/-- Every `h`-convex function on `I` is `h`-mid-convex on `I`. -/
theorem IsHConvexOn.isHMidConvexOn {h : ℝ → ℝ} {I : Set ℝ} {f : ℝ → ℝ}
    (hf : IsHConvexOn h I f) : IsHMidConvexOn h I f := by
  intro x hx y hy
  have hhalf : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have h := hf.2 hx hy hhalf
  have harg : (1 / 2 : ℝ) * x + (1 - 1 / 2) * y = (x + y) / 2 := by ring
  have h1m : (1 : ℝ) - 1 / 2 = 1 / 2 := by ring
  rw [harg, h1m, ← mul_add] at h
  exact h

/-- On a convex set `I ⊆ ℝ`, `IsHMidConvexOn id I f` is equivalent to `IsMidConvexOn I f`. -/
theorem isHMidConvexOn_id_iff_of_convex {I : Set ℝ} (hI : Convex ℝ I) {f : ℝ → ℝ} :
    IsHMidConvexOn id I f ↔ IsMidConvexOn I f := by
  simp only [IsHMidConvexOn, IsMidConvexOn, id_eq, hI, true_and]
  refine forall₄_congr fun x _ y _ ↦ ?_
  rw [show (1 / 2 : ℝ) * (f x + f y) = (f x + f y) / 2 by ring]

/-! ### Varošanec's Benchmark Family $h(x) = (c + x)^{p - 1}$ -/

/-- Varošanec's benchmark function `h(x) = (c + x) ^ (p - 1)` on `[0, ∞)`. -/
noncomputable def varosanecExampleFun (c p x : ℝ) : ℝ :=
  (c + x) ^ (p - 1)

theorem varosanecExampleFun_def (c p x : ℝ) :
    varosanecExampleFun c p x = (c + x) ^ (p - 1) :=
  rfl

@[simp, grind =]
theorem varosanecExampleFun_apply (c p x : ℝ) :
    varosanecExampleFun c p x = (c + x) ^ (p - 1) :=
  rfl

/-- For `c = 0` and any `p : ℝ`, `varosanecExampleFun 0 p` is multiplicative on `(0, ∞)`. -/
theorem isMultiplicativeOn_Ioi_varosanecExampleFun_zero (p : ℝ) :
    IsMultiplicativeOn (Set.Ioi 0) (varosanecExampleFun 0 p) := by
  refine ⟨fun x hx y hy ↦ mul_pos hx hy, fun x hx y hy ↦ ?_⟩
  simp only [varosanecExampleFun_apply, zero_add]
  exact Real.mul_rpow hx.le hy.le

/-- For `c = 0` and any `p : ℝ`, `varosanecExampleFun 0 p` is multiplicative on `[0, ∞)` in Lean
(using `Real.mul_rpow` for non-negative bases; note that at `p = 0, x = 0`, `(0 : ℝ) ^ (-1 : ℝ) = 0`
by totalization whereas $0^{-1}$ is undefined in classical real analysis). -/
theorem isMultiplicativeOn_Ici_varosanecExampleFun_zero (p : ℝ) :
    IsMultiplicativeOn (Set.Ici 0) (varosanecExampleFun 0 p) := by
  refine ⟨fun x hx y hy ↦ mul_nonneg hx hy, fun x hx y hy ↦ ?_⟩
  simp only [varosanecExampleFun_apply, zero_add]
  exact Real.mul_rpow hx hy

/-- Any function `h : ℝ → ℝ` that is multiplicative on `[0, ∞)` and agrees with `x ↦ x⁻¹` on
`(0, ∞)` must vanish at `0` (`h 0 = 0`), showing that no nonzero real value at `0` can make `x⁻¹`
multiplicative on `[0, ∞)`. -/
theorem eq_zero_at_zero_of_isMultiplicativeOn_Ici_of_eq_inv_on_Ioi {h : ℝ → ℝ}
    (hmul : IsMultiplicativeOn (Set.Ici 0) h)
    (hinv : ∀ x > 0, h x = x⁻¹) : h 0 = 0 := by
  have h0 : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr le_rfl
  have h2 : (2 : ℝ) ∈ Set.Ici (0 : ℝ) := by simp
  have hmul02 : h (0 * 2) = h 0 * h 2 := hmul.2 h0 h2
  rw [zero_mul, hinv 2 two_pos] at hmul02
  linarith

/-- For `1 ≤ c` and `p ∈ (0, 1)`, `varosanecExampleFun c p` is super-multiplicative on `[0, ∞)`. -/
theorem isSuperMultiplicativeOn_Ici_varosanecExampleFun {c p : ℝ}
    (hc : 1 ≤ c) (hp : p ∈ Set.Ioo 0 1) :
    IsSuperMultiplicativeOn (Set.Ici 0) (varosanecExampleFun c p) := by
  refine ⟨fun x hx y hy ↦ mul_nonneg hx hy, fun x hx y hy ↦ ?_⟩
  simp only [Set.mem_Ici] at hx hy
  simp only [varosanecExampleFun_apply]
  have hcx : 0 ≤ c + x := by linarith
  have hcy : 0 ≤ c + y := by linarith
  have hcxy_pos : 0 < c + x * y := by
    have hxy : 0 ≤ x * y := mul_nonneg hx hy
    linarith
  have hbase : c + x * y ≤ (c + x) * (c + y) := by
    nlinarith
  have hexp : p - 1 ≤ 0 := by linarith [hp.2]
  rw [← Real.mul_rpow hcx hcy]
  exact Real.rpow_le_rpow_of_nonpos hcxy_pos hbase hexp

/-- For `1 ≤ c` and `1 < p`, `varosanecExampleFun c p` is sub-multiplicative on `[0, ∞)`. -/
theorem isSubMultiplicativeOn_Ici_varosanecExampleFun {c p : ℝ}
    (hc : 1 ≤ c) (hp : 1 < p) :
    IsSubMultiplicativeOn (Set.Ici 0) (varosanecExampleFun c p) := by
  refine ⟨fun x hx y hy ↦ mul_nonneg hx hy, fun x hx y hy ↦ ?_⟩
  simp only [Set.mem_Ici] at hx hy
  simp only [varosanecExampleFun_apply]
  have hcx : 0 ≤ c + x := by linarith
  have hcy : 0 ≤ c + y := by linarith
  have hcxy_nonneg : 0 ≤ c + x * y := add_nonneg (by linarith) (mul_nonneg hx hy)
  have hbase : c + x * y ≤ (c + x) * (c + y) := by
    nlinarith
  have hexp : 0 ≤ p - 1 := by linarith
  rw [← Real.mul_rpow hcx hcy]
  exact Real.rpow_le_rpow hcxy_nonneg hbase hexp

/-- At `c = 0` and `p = 0`, any choice of real value for `0⁻¹` either artificially sets `0⁻¹ = 0`
or violates multiplicativity on `[0, ∞)`: no function `h : ℝ → ℝ` with `h 0 ≠ 0` and
`h x = x⁻¹` on `(0, ∞)` is multiplicative on `[0, ∞)`. -/
theorem not_isMultiplicativeOn_Ici_of_eq_inv_on_Ioi_of_ne_zero {h : ℝ → ℝ}
    (hinv : ∀ x > 0, h x = x⁻¹) (h0 : h 0 ≠ 0) :
    ¬ IsMultiplicativeOn (Set.Ici 0) h := fun hmul ↦
  h0 (eq_zero_at_zero_of_isMultiplicativeOn_Ici_of_eq_inv_on_Ioi hmul hinv)

/-- Furthermore, no continuous function `h : ℝ → ℝ` on `[0, ∞)` extending `x ↦ x⁻¹` on `(0, ∞)`
exists at all, witnessing that the `c = 0, p = 0` member of $h(x) = (c + x)^{p - 1}$ is classically
undefined at `x = 0` on `[0, ∞)`. -/
theorem not_continuousOn_Ici_of_eq_inv_on_Ioi {h : ℝ → ℝ}
    (hinv : ∀ x > 0, h x = x⁻¹) : ¬ ContinuousOn h (Set.Ici 0) := by
  intro hcont
  have h0_mem : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr le_rfl
  let u : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hu_pos : ∀ n, 0 < u n := fun n ↦ inv_pos.mpr (by positivity)
  have hu_mem : ∀ n, u n ∈ Set.Ici (0 : ℝ) := fun n ↦ (hu_pos n).le
  have hu_tendsto : Filter.Tendsto u Filter.atTop (nhdsWithin 0 (Set.Ici 0)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Filter.Eventually.of_forall hu_mem)
    exact tendsto_inv_atTop_zero.comp
      (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have hlim_fin : Filter.Tendsto (h ∘ u) Filter.atTop (nhds (h 0)) :=
    (hcont 0 h0_mem).tendsto.comp hu_tendsto
  have hhu_eq : (h ∘ u) = fun n : ℕ ↦ (n : ℝ) + 1 := by
    ext n
    simp only [Function.comp_apply, hinv (u n) (hu_pos n), u, inv_inv]
  rw [hhu_eq] at hlim_fin
  have hlim_top : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  exact not_tendsto_atTop_of_tendsto_nhds hlim_fin hlim_top

end Papers.arxiv_2409_02450
