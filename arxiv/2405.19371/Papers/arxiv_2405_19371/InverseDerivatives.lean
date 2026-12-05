module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Ducharme, "Unifying trigonometric
   and hyperbolic function derivatives via negative integer order polylogarithms",
   arXiv:2405.19371 (v1), https://arxiv.org/abs/2405.19371. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_19371.PolylogStirling
public import Papers.arxiv_2405_19371.ChiTiEulerianB
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import TauCeti.Analysis.SpecialFunctions.Artanh

/-!
# Inverse Trigonometric and Hyperbolic Weighted Derivatives

This module formalizes Section 5 (`\label{inverseDeriv}`) of Andrew Ducharme's paper *Unifying
trigonometric and hyperbolic function derivatives via negative integer order polylogarithms*
(`arXiv:2405.19371v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. Weighted differential operators `weightedDeriv` and `iteratedWeightedDeriv`, reciprocal inverse
   trigonometric and hyperbolic functions (`arccot`, `arccsc`, `arcsec`, `arccsch`, `arcsech`,
   `arccoth`), and the general smooth-substitution commutation theorem.
2. All twelve inverse hyperbolic and inverse trigonometric weighted-derivative identities
   (Section 5, Eqs. (5.1)–(5.12), with Eq. (5.6) repaired to use `arcsech` on `(0, 1)`).
3. General `f / (1 + f)` transformation (Eq. (5.13)) and its `sin` and `cos` specializations
   (Eqs. (5.14)–(5.15)).
-/

namespace Papers.arxiv_2405_19371

open scoped ContDiff

public section

/-! ### 1. Weighted differential operators and reciprocal inverse functions -/

/-- The weighted differential operator `f ↦ (x ↦ g x * deriv f x)` on real functions. -/
noncomputable def weightedDeriv (g f : ℝ → ℝ) (x : ℝ) : ℝ :=
  g x * deriv f x

/-- Unapplied definitional equation for `weightedDeriv`. -/
theorem weightedDeriv_def :
    weightedDeriv = fun (g f : ℝ → ℝ) (x : ℝ) ↦ g x * deriv f x := by
  unfold weightedDeriv
  rfl

/-- Pointwise evaluation of `weightedDeriv`. -/
@[simp, grind =]
theorem weightedDeriv_apply (g f : ℝ → ℝ) (x : ℝ) :
    weightedDeriv g f x = g x * deriv f x := by
  unfold weightedDeriv
  rfl

/-- The `n`-th iterate `(g(x) d/dx)^n f(x)` of the weighted differential operator. -/
noncomputable def iteratedWeightedDeriv (g : ℝ → ℝ) (n : ℕ) (f : ℝ → ℝ) : ℝ → ℝ :=
  (weightedDeriv g)^[n] f

/-- Function-level unfolding of `iteratedWeightedDeriv`. -/
theorem iteratedWeightedDeriv_def (g : ℝ → ℝ) (n : ℕ) (f : ℝ → ℝ) :
    iteratedWeightedDeriv g n f = (weightedDeriv g)^[n] f := by
  unfold iteratedWeightedDeriv
  rfl

/-- Zero-order evaluation of `iteratedWeightedDeriv`. -/
@[simp]
theorem iteratedWeightedDeriv_zero (g f : ℝ → ℝ) :
    iteratedWeightedDeriv g 0 f = f := by
  unfold iteratedWeightedDeriv
  rfl

/-- Successor identity `iteratedWeightedDeriv g (n + 1) f = weightedDeriv g (...)`. -/
theorem iteratedWeightedDeriv_succ (g : ℝ → ℝ) (n : ℕ) (f : ℝ → ℝ) :
    iteratedWeightedDeriv g (n + 1) f = weightedDeriv g (iteratedWeightedDeriv g n f) := by
  rw [iteratedWeightedDeriv_def, Function.iterate_succ_apply', iteratedWeightedDeriv_def]

/-- Pointwise successor unfolding of `iteratedWeightedDeriv`. -/
@[simp]
theorem iteratedWeightedDeriv_succ_apply (g : ℝ → ℝ) (n : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    iteratedWeightedDeriv g (n + 1) f x = g x * deriv (iteratedWeightedDeriv g n f) x := by
  rw [iteratedWeightedDeriv_succ, weightedDeriv_apply]

/-- Inner successor identity `iteratedWeightedDeriv g (n + 1) f = ... (weightedDeriv g f)`. -/
theorem iteratedWeightedDeriv_succ' (g : ℝ → ℝ) (n : ℕ) (f : ℝ → ℝ) :
    iteratedWeightedDeriv g (n + 1) f = iteratedWeightedDeriv g n (weightedDeriv g f) := by
  rw [iteratedWeightedDeriv_def, Function.iterate_succ_apply, iteratedWeightedDeriv_def]

/-- Real inverse cotangent `arccot x = π / 2 - arctan x`. -/
noncomputable def arccot (x : ℝ) : ℝ :=
  Real.pi / 2 - Real.arctan x

/-- Function-level unfolding of `arccot`. -/
theorem arccot_def : arccot = fun x : ℝ ↦ Real.pi / 2 - Real.arctan x := by
  unfold arccot
  rfl

/-- Pointwise evaluation of `arccot`. -/
@[simp, grind =]
theorem arccot_apply (x : ℝ) : arccot x = Real.pi / 2 - Real.arctan x := by
  unfold arccot
  rfl

/-- Real inverse cosecant `arccsc x = arcsin x⁻¹`. -/
noncomputable def arccsc (x : ℝ) : ℝ :=
  Real.arcsin x⁻¹

/-- Function-level unfolding of `arccsc`. -/
theorem arccsc_def : arccsc = fun x : ℝ ↦ Real.arcsin x⁻¹ := by
  unfold arccsc
  rfl

/-- Pointwise evaluation of `arccsc`. -/
@[simp, grind =]
theorem arccsc_apply (x : ℝ) : arccsc x = Real.arcsin x⁻¹ := by
  unfold arccsc
  rfl

/-- Real inverse secant `arcsec x = arccos x⁻¹`. -/
noncomputable def arcsec (x : ℝ) : ℝ :=
  Real.arccos x⁻¹

/-- Function-level unfolding of `arcsec`. -/
theorem arcsec_def : arcsec = fun x : ℝ ↦ Real.arccos x⁻¹ := by
  unfold arcsec
  rfl

/-- Pointwise evaluation of `arcsec`. -/
@[simp, grind =]
theorem arcsec_apply (x : ℝ) : arcsec x = Real.arccos x⁻¹ := by
  unfold arcsec
  rfl

/-- Real inverse hyperbolic cosecant `arccsch x = arsinh x⁻¹`. -/
noncomputable def arccsch (x : ℝ) : ℝ :=
  Real.arsinh x⁻¹

/-- Function-level unfolding of `arccsch`. -/
theorem arccsch_def : arccsch = fun x : ℝ ↦ Real.arsinh x⁻¹ := by
  unfold arccsch
  rfl

/-- Pointwise evaluation of `arccsch`. -/
@[simp, grind =]
theorem arccsch_apply (x : ℝ) : arccsch x = Real.arsinh x⁻¹ := by
  unfold arccsch
  rfl

/-- Real inverse hyperbolic secant `arcsech x = arcosh x⁻¹`. -/
noncomputable def arcsech (x : ℝ) : ℝ :=
  Real.arcosh x⁻¹

/-- Function-level unfolding of `arcsech`. -/
theorem arcsech_def : arcsech = fun x : ℝ ↦ Real.arcosh x⁻¹ := by
  unfold arcsech
  rfl

/-- Pointwise evaluation of `arcsech`. -/
@[simp, grind =]
theorem arcsech_apply (x : ℝ) : arcsech x = Real.arcosh x⁻¹ := by
  unfold arcsech
  rfl

/-- Real inverse hyperbolic cotangent `arccoth x = artanh x⁻¹`. -/
noncomputable def arccoth (x : ℝ) : ℝ :=
  Real.artanh x⁻¹

/-- Function-level unfolding of `arccoth`. -/
theorem arccoth_def : arccoth = fun x : ℝ ↦ Real.artanh x⁻¹ := by
  unfold arccoth
  rfl

/-- Pointwise evaluation of `arccoth`. -/
@[simp, grind =]
theorem arccoth_apply (x : ℝ) : arccoth x = Real.artanh x⁻¹ := by
  unfold arccoth
  rfl

/-! ### 2. Substitution commutation engine for `iteratedWeightedDeriv` -/

/-- Congruence of `iteratedWeightedDeriv g n` on an open set `U`. -/
theorem iteratedWeightedDeriv_eqOn_of_isOpen {g : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    {φ₁ φ₂ : ℝ → ℝ} (hφ : Set.EqOn φ₁ φ₂ U) (n : ℕ) :
    Set.EqOn (iteratedWeightedDeriv g n φ₁) (iteratedWeightedDeriv g n φ₂) U := by
  induction n with
  | zero => exact hφ
  | succ n ih =>
    intro x hx
    rw [iteratedWeightedDeriv_succ_apply, iteratedWeightedDeriv_succ_apply]
    have hev : iteratedWeightedDeriv g n φ₁ =ᶠ[nhds x] iteratedWeightedDeriv g n φ₂ := by
      filter_upwards [hU.mem_nhds hx] with t ht
      exact ih ht
    rw [hev.deriv_eq]

private lemma iteratedWeightedDeriv_neg (g : ℝ → ℝ) (n : ℕ) (f : ℝ → ℝ) :
    iteratedWeightedDeriv g n (fun t ↦ -f t) = fun t ↦ -(iteratedWeightedDeriv g n f t) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    ext x
    rw [iteratedWeightedDeriv_succ_apply, iteratedWeightedDeriv_succ_apply, ih, deriv.fun_neg]
    ring

private lemma contDiffOn_iteratedWeightedDeriv_id (n : ℕ) {V : Set ℝ} (hV : IsOpen V)
    {F : ℝ → ℝ} (hF : ContDiffOn ℝ ∞ F V) :
    ContDiffOn ℝ ∞ (iteratedWeightedDeriv id n F) V := by
  induction n with
  | zero => exact hF
  | succ n ih =>
    have hwd : iteratedWeightedDeriv id (n + 1) F =
        fun y ↦ y * deriv (iteratedWeightedDeriv id n F) y := by
      ext y
      simp [iteratedWeightedDeriv_succ_apply]
    rw [hwd]
    exact contDiffOn_id.mul (ih.deriv_of_isOpen hV le_rfl)

/-- General substitution commutation theorem for `iteratedWeightedDeriv`: if `U` and `V` are
open, `u` is differentiable on `U` with `u '' U ⊆ V` and `g x * deriv u x = u x` on `U`, and
`F` is smooth on `V`, then `(g d/dx)^n (F ∘ u) x = (y d/dy)^n F (u x)`. -/
theorem iteratedWeightedDeriv_comp_eq {U V : Set ℝ} (hU : IsOpen U) (hV : IsOpen V)
    {g u F : ℝ → ℝ} (hu : DifferentiableOn ℝ u U) (hmap : Set.MapsTo u U V)
    (hF : ContDiffOn ℝ ∞ F V) (hgu : ∀ x ∈ U, g x * deriv u x = u x) (n : ℕ) :
    ∀ x ∈ U,
      iteratedWeightedDeriv g n (fun t ↦ F (u t)) x = iteratedWeightedDeriv id n F (u x) := by
  induction n generalizing F with
  | zero =>
    intro x _
    simp
  | succ n ih =>
    intro x hx
    rw [iteratedWeightedDeriv_succ', iteratedWeightedDeriv_succ']
    have hstep : Set.EqOn (weightedDeriv g (fun t ↦ F (u t)))
        (fun t ↦ weightedDeriv id F (u t)) U := by
      intro t ht
      have hdu : DifferentiableAt ℝ u t := (hu t ht).differentiableAt (hU.mem_nhds ht)
      have hdF : DifferentiableAt ℝ F (u t) :=
        ((hF.differentiableOn (by simp)) (u t) (hmap ht)).differentiableAt
          (hV.mem_nhds (hmap ht))
      dsimp only
      rw [weightedDeriv_apply, weightedDeriv_apply, id_eq]
      have hcomp : HasDerivAt (fun s ↦ F (u s)) (deriv F (u t) * deriv u t) t :=
        hdF.hasDerivAt.comp t hdu.hasDerivAt
      rw [hcomp.deriv]
      calc
        g t * (deriv F (u t) * deriv u t) = (g t * deriv u t) * deriv F (u t) := by ring
        _ = u t * deriv F (u t) := by rw [hgu t ht]
    rw [iteratedWeightedDeriv_eqOn_of_isOpen hU hstep n hx]
    have hF' : ContDiffOn ℝ ∞ (weightedDeriv id F) V := by
      have hwd : weightedDeriv id F = fun y ↦ y * deriv F y := by
        ext y
        simp
      rw [hwd]
      exact contDiffOn_id.mul (hF.deriv_of_isOpen hV le_rfl)
    exact ih hF' x hx

private lemma ofReal_iteratedWeightedDeriv_eq {U : Set ℝ} (hU : IsOpen U)
    {H : ℤ → ℂ → ℂ} {F₀ : ℝ → ℝ}
    (h0 : ∀ y ∈ U, H 0 (y : ℂ) = (F₀ y : ℂ))
    (hF₀ : ContDiffOn ℝ ∞ F₀ U)
    (hAn : ∀ (n : ℕ) (y : ℝ), y ∈ U → AnalyticAt ℂ (H (-(n : ℤ))) (y : ℂ))
    (hRec : ∀ (n : ℕ) (y : ℝ), y ∈ U →
      H (-((n + 1 : ℕ) : ℤ)) (y : ℂ) = (y : ℂ) * deriv (H (-(n : ℤ))) (y : ℂ))
    (n : ℕ) {y : ℝ} (hy : y ∈ U) :
    H (-(n : ℤ)) (y : ℂ) = (iteratedWeightedDeriv id n F₀ y : ℂ) := by
  induction n generalizing y with
  | zero => simpa using h0 y hy
  | succ n ih =>
    rw [hRec n y hy, iteratedWeightedDeriv_succ_apply, id_eq, Complex.ofReal_mul]
    have hdH : HasDerivAt (fun t : ℝ ↦ H (-(n : ℤ)) (t : ℂ))
        (deriv (H (-(n : ℤ))) (y : ℂ)) y :=
      (hAn n y hy).differentiableAt.hasDerivAt.comp_ofReal
    have hdF : DifferentiableAt ℝ (iteratedWeightedDeriv id n F₀) y :=
      ((contDiffOn_iteratedWeightedDeriv_id n hU hF₀).differentiableOn (by simp) y
        hy).differentiableAt (hU.mem_nhds hy)
    have hdF_ofReal : HasDerivAt (fun t : ℝ ↦ (iteratedWeightedDeriv id n F₀ t : ℂ))
        ((deriv (iteratedWeightedDeriv id n F₀) y : ℝ) : ℂ) y :=
      hdF.hasDerivAt.ofReal_comp
    have hev : (fun t : ℝ ↦ H (-(n : ℤ)) (t : ℂ)) =ᶠ[nhds y]
        (fun t : ℝ ↦ (iteratedWeightedDeriv id n F₀ t : ℂ)) := by
      filter_upwards [hU.mem_nhds hy] with t ht
      exact ih ht
    have hderiv_eq : deriv (H (-(n : ℤ))) (y : ℂ) =
        ((deriv (iteratedWeightedDeriv id n F₀) y : ℝ) : ℂ) := by
      rw [← hdH.deriv, hev.deriv_eq, hdF_ofReal.deriv]
    rw [hderiv_eq]

private lemma contDiffOn_chi0 :
    ContDiffOn ℝ ∞ (fun t : ℝ ↦ t / (1 - t ^ 2)) {t : ℝ | t ≠ 1 ∧ t ≠ -1} := by
  refine contDiffOn_id.div (contDiffOn_const.sub (contDiffOn_id.pow 2)) fun t ht ↦ ?_
  have hfac : 1 - t ^ 2 = (1 - t) * (1 + t) := by ring
  rw [hfac]
  exact mul_ne_zero (sub_ne_zero.mpr ht.1.symm) fun h ↦ ht.2 (by linarith)

private lemma contDiffOn_ti0 :
    ContDiffOn ℝ ∞ (fun t : ℝ ↦ t / (1 + t ^ 2)) Set.univ :=
  contDiffOn_id.div (contDiffOn_const.add (contDiffOn_id.pow 2)) fun _t _ ↦ by positivity

private lemma contDiffOn_li0 :
    ContDiffOn ℝ ∞ (fun t : ℝ ↦ t / (1 - t)) {t : ℝ | t ≠ 1} :=
  contDiffOn_id.div (contDiffOn_const.sub contDiffOn_id) fun _t ht ↦ sub_ne_zero.mpr (Ne.symm ht)

private lemma legendreChi_neg_nat_ofReal_eq (n : ℕ) {y : ℝ} (hy1 : y ≠ 1) (hy2 : y ≠ -1) :
    legendreChi (-(n : ℤ)) (y : ℂ) =
      (iteratedWeightedDeriv id n (fun t : ℝ ↦ t / (1 - t ^ 2)) y : ℂ) := by
  have hc1 : ∀ {t : ℝ}, t ≠ 1 → (t : ℂ) ≠ 1 := fun h ↦ by exact_mod_cast h
  have hc2 : ∀ {t : ℝ}, t ≠ -1 → (t : ℂ) ≠ -1 := fun h ↦ by exact_mod_cast h
  refine ofReal_iteratedWeightedDeriv_eq (isOpen_ne.inter isOpen_ne)
    (fun t ht ↦ ?_) contDiffOn_chi0
    (fun m t ht ↦ analyticAt_legendreChi_neg_nat m (hc1 ht.1) (hc2 ht.2))
    (fun m t ht ↦ legendreChi_neg_nat_succ m (hc1 ht.1) (hc2 ht.2))
    n ⟨hy1, hy2⟩
  rw [legendreChi_zero_weight (hc1 ht.1) (hc2 ht.2)]
  push_cast
  rfl

private lemma inverseTangentIntegral_neg_nat_ofReal_eq (n : ℕ) (y : ℝ) :
    inverseTangentIntegral (-(n : ℤ)) (y : ℂ) =
      (iteratedWeightedDeriv id n (fun t : ℝ ↦ t / (1 + t ^ 2)) y : ℂ) := by
  have ofReal_ne_I : ∀ t : ℝ, (t : ℂ) ≠ Complex.I := fun t h ↦ by
    have := congrArg Complex.im h
    simp at this
  have ofReal_ne_neg_I : ∀ t : ℝ, (t : ℂ) ≠ -Complex.I := fun t h ↦ by
    have := congrArg Complex.im h
    simp at this
  refine ofReal_iteratedWeightedDeriv_eq isOpen_univ
    (fun t _ ↦ ?_) contDiffOn_ti0
    (fun m t _ ↦ analyticAt_inverseTangentIntegral_neg_nat m (ofReal_ne_I t) (ofReal_ne_neg_I t))
    (fun m t _ ↦ inverseTangentIntegral_neg_nat_succ m (ofReal_ne_I t) (ofReal_ne_neg_I t))
    n (Set.mem_univ y)
  rw [inverseTangentIntegral_zero_weight (ofReal_ne_I t) (ofReal_ne_neg_I t)]
  push_cast
  rfl

private lemma polylog_neg_nat_ofReal_eq (n : ℕ) {y : ℝ} (hy1 : y ≠ 1) :
    TauCeti.Polylog.polylog (-(n : ℤ)) (y : ℂ) =
      (iteratedWeightedDeriv id n (fun t : ℝ ↦ t / (1 - t)) y : ℂ) := by
  refine ofReal_iteratedWeightedDeriv_eq isOpen_ne
    (fun t _ ↦ ?_) contDiffOn_li0
    (fun m t ht ↦ TauCeti.Polylog.analyticAt_polylog_neg_nat m (Complex.ofReal_inj.ne.mpr ht))
    (fun m t _ ↦ TauCeti.Polylog.polylog_neg_nat_succ m (t : ℂ))
    n hy1
  rw [TauCeti.Polylog.polylog_zero_weight]
  push_cast
  rfl

private lemma legendreChi_eq_iteratedWeightedDeriv_of_deriv
    {U : Set ℝ} (hU : IsOpen U) {g u φ : ℝ → ℝ}
    (hu : DifferentiableOn ℝ u U)
    (hu1 : ∀ x ∈ U, u x ≠ 1) (hu2 : ∀ x ∈ U, u x ≠ -1)
    (hgu : ∀ x ∈ U, g x * deriv u x = u x)
    (hφ : ∀ x ∈ U, g x * deriv φ x = u x / (1 - u x ^ 2))
    (n : ℕ) {x : ℝ} (hx : x ∈ U) :
    legendreChi (-(n : ℤ)) (u x : ℂ) = (iteratedWeightedDeriv g (n + 1) φ x : ℂ) := by
  rw [iteratedWeightedDeriv_succ']
  have hstep : Set.EqOn (weightedDeriv g φ) (fun t ↦ (fun y ↦ y / (1 - y ^ 2)) (u t)) U :=
    fun t ht ↦ by simp [weightedDeriv_apply, hφ t ht]
  rw [iteratedWeightedDeriv_eqOn_of_isOpen hU hstep n hx,
    iteratedWeightedDeriv_comp_eq hU (isOpen_ne.inter isOpen_ne) hu
      (fun t ht ↦ ⟨hu1 t ht, hu2 t ht⟩) contDiffOn_chi0 hgu n x hx]
  exact legendreChi_neg_nat_ofReal_eq n (hu1 x hx) (hu2 x hx)

private lemma inverseTangentIntegral_eq_iteratedWeightedDeriv_of_deriv
    {U : Set ℝ} (hU : IsOpen U) {g u φ : ℝ → ℝ}
    (hu : DifferentiableOn ℝ u U)
    (hgu : ∀ x ∈ U, g x * deriv u x = u x)
    (hφ : ∀ x ∈ U, g x * deriv φ x = u x / (1 + u x ^ 2))
    (n : ℕ) {x : ℝ} (hx : x ∈ U) :
    inverseTangentIntegral (-(n : ℤ)) (u x : ℂ) = (iteratedWeightedDeriv g (n + 1) φ x : ℂ) := by
  rw [iteratedWeightedDeriv_succ']
  have hstep : Set.EqOn (weightedDeriv g φ) (fun t ↦ (fun y ↦ y / (1 + y ^ 2)) (u t)) U :=
    fun t ht ↦ by simp [weightedDeriv_apply, hφ t ht]
  rw [iteratedWeightedDeriv_eqOn_of_isOpen hU hstep n hx,
    iteratedWeightedDeriv_comp_eq hU isOpen_univ hu (fun _ _ ↦ Set.mem_univ _)
      contDiffOn_ti0 hgu n x hx]
  exact inverseTangentIntegral_neg_nat_ofReal_eq n (u x)

/-! ### 3. Twelve inverse hyperbolic and trigonometric weighted-derivative identities -/

/-- Section 5, Eq. (5.1): $\chi_{-n}(x) = \left(x \frac{d}{dx}\right)^{n+1} \mathrm{artanh}\,x$
for $|x| < 1$. -/
theorem legendreChi_neg_nat_eq_iteratedWeightedDeriv_artanh (n : ℕ) {x : ℝ} (hx : |x| < 1) :
    legendreChi (-(n : ℤ)) (x : ℂ) =
      (iteratedWeightedDeriv id (n + 1) Real.artanh x : ℂ) := by
  have hx' : x ∈ Set.Ioo (-1 : ℝ) 1 := abs_lt.mp hx
  refine legendreChi_eq_iteratedWeightedDeriv_of_deriv isOpen_Ioo differentiableOn_id
    (fun t ht ↦ ht.2.ne) (fun t ht ↦ ht.1.ne') (fun t _ ↦ by simp) (fun t ht ↦ ?_) n hx'
  rw [id_eq, Real.deriv_artanh ht, div_eq_mul_inv]

/-- Section 5, Eq. (5.2): $\chi_{-n}(1/x) = \left(-x \frac{d}{dx}\right)^{n+1} \mathrm{arccoth}\,x$
for $1 < |x|$. -/
theorem legendreChi_neg_nat_inv_eq_iteratedWeightedDeriv_arccoth (n : ℕ) {x : ℝ}
    (hx : 1 < |x|) :
    legendreChi (-(n : ℤ)) ((x⁻¹ : ℝ) : ℂ) =
      (iteratedWeightedDeriv (fun t ↦ -t) (n + 1) arccoth x : ℂ) := by
  let U : Set ℝ := {t : ℝ | 1 < |t|}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_abs
  have ht0 : ∀ t ∈ U, t ≠ 0 := fun t ht h ↦ by simp [U, h] at ht; linarith
  have htinv_ioo : ∀ t ∈ U, t⁻¹ ∈ Set.Ioo (-1 : ℝ) 1 := fun t ht ↦ by
    have hlt : |t⁻¹| < 1 := by
      rw [abs_inv]
      exact inv_lt_one_of_one_lt₀ ht
    exact abs_lt.mp hlt
  refine legendreChi_eq_iteratedWeightedDeriv_of_deriv hU
    (fun t ht ↦ (hasDerivAt_inv (ht0 t ht)).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (htinv_ioo t ht).2.ne) (fun t ht ↦ (htinv_ioo t ht).1.ne')
    (fun t ht ↦ ?_) (fun t ht ↦ ?_) n hx
  · rw [(hasDerivAt_inv (ht0 t ht)).deriv]
    field_simp [ht0 t ht]
  · have harccoth : HasDerivAt arccoth ((1 - (t⁻¹) ^ 2)⁻¹ * -(t ^ 2)⁻¹) t := by
      simpa [arccoth_def] using (hasDerivAt_inv (ht0 t ht)).artanh (htinv_ioo t ht)
    rw [harccoth.deriv]
    have hne : 1 - t⁻¹ ^ 2 ≠ 0 := by
      have := htinv_ioo t ht
      nlinarith [this.1, this.2]
    field_simp [ht0 t ht, hne]

/-- Section 5, Eq. (5.3):
$\chi_{-n}(x / \sqrt{1 + x^2}) = \left((x + x^3)\frac{d}{dx}\right)^{n+1} \mathrm{arsinh}\,x$
for all $x \in \mathbb{R}$. -/
theorem legendreChi_neg_nat_div_sqrt_one_add_sq_eq_iteratedWeightedDeriv_arsinh
    (n : ℕ) (x : ℝ) :
    legendreChi (-(n : ℤ)) ((x / Real.sqrt (1 + x ^ 2) : ℝ) : ℂ) =
      (iteratedWeightedDeriv (fun t ↦ t + t ^ 3) (n + 1) Real.arsinh x : ℂ) := by
  have hpos : ∀ t : ℝ, 0 < 1 + t ^ 2 := fun t ↦ by positivity
  have hsqrt_pos : ∀ t : ℝ, 0 < Real.sqrt (1 + t ^ 2) := fun t ↦ Real.sqrt_pos.mpr (hpos t)
  have hu_deriv : ∀ t : ℝ, HasDerivAt (fun s ↦ s / Real.sqrt (1 + s ^ 2))
      ((Real.sqrt (1 + t ^ 2) - t * (2 * t / (2 * Real.sqrt (1 + t ^ 2)))) /
        (Real.sqrt (1 + t ^ 2)) ^ 2) t := fun t ↦ by
    have hsq : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t).const_add 1
    convert (hasDerivAt_id' t).div (hsq.sqrt (hpos t).ne') (hsqrt_pos t).ne' using 2
    ring
  have hu_lt : ∀ t : ℝ, |t / Real.sqrt (1 + t ^ 2)| < 1 := fun t ↦ by
    rw [abs_div, abs_of_pos (hsqrt_pos t), div_lt_one (hsqrt_pos t), ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg t) (by linarith)
  refine legendreChi_eq_iteratedWeightedDeriv_of_deriv isOpen_univ
    (fun t _ ↦ (hu_deriv t).differentiableAt.differentiableWithinAt)
    (fun t _ ↦ (abs_lt.mp (hu_lt t)).2.ne) (fun t _ ↦ (abs_lt.mp (hu_lt t)).1.ne')
    (fun t _ ↦ ?_) (fun t _ ↦ ?_) n (Set.mem_univ x)
  · rw [(hu_deriv t).deriv, Real.sq_sqrt (hpos t).le]
    field_simp [(hsqrt_pos t).ne']
    rw [Real.sq_sqrt (hpos t).le]
    ring
  · rw [(Real.hasDerivAt_arsinh t).deriv]
    have hden : 1 - (t / Real.sqrt (1 + t ^ 2)) ^ 2 ≠ 0 := by
      have hsq : (t / Real.sqrt (1 + t ^ 2)) ^ 2 < 1 := by
        rw [div_pow, Real.sq_sqrt (hpos t).le, div_lt_one (hpos t)]
        linarith
      linarith
    field_simp [(hsqrt_pos t).ne', hden]
    rw [Real.sq_sqrt (hpos t).le]
    ring

/-- Section 5, Eq. (5.4):
$\chi_{-n}(1/(x \sqrt{1 + x^{-2}})) = \left(-(x + x^{-1})\frac{d}{dx}\right)^{n+1}
\mathrm{arccsch}\,x$ for all $x \ne 0$. -/
theorem legendreChi_neg_nat_inv_mul_sqrt_eq_iteratedWeightedDeriv_arccsch
    (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    legendreChi (-(n : ℤ)) (((x * Real.sqrt (1 + x⁻¹ ^ 2))⁻¹ : ℝ) : ℂ) =
      (iteratedWeightedDeriv (fun t ↦ -(t + t⁻¹)) (n + 1) arccsch x : ℂ) := by
  let U : Set ℝ := {t : ℝ | t ≠ 0}
  have hpos : ∀ t : ℝ, 0 < 1 + t⁻¹ ^ 2 := fun t ↦ by positivity
  have hsqrt_pos : ∀ t : ℝ, 0 < Real.sqrt (1 + t⁻¹ ^ 2) := fun t ↦ Real.sqrt_pos.mpr (hpos t)
  have hu_deriv : ∀ t ∈ U, HasDerivAt (fun s ↦ (s * Real.sqrt (1 + s⁻¹ ^ 2))⁻¹)
      (-((1 * Real.sqrt (1 + t⁻¹ ^ 2) +
          t * (2 * t⁻¹ * -(t ^ 2)⁻¹ / (2 * Real.sqrt (1 + t⁻¹ ^ 2)))) /
        (t * Real.sqrt (1 + t⁻¹ ^ 2)) ^ 2)) t := fun t ht ↦ by
    have hinv : HasDerivAt (fun s : ℝ ↦ s⁻¹) (-(t ^ 2)⁻¹) t := hasDerivAt_inv ht
    have hsq : HasDerivAt (fun s : ℝ ↦ 1 + s⁻¹ ^ 2) (2 * t⁻¹ ^ (2 - 1) * -(t ^ 2)⁻¹) t :=
      (hinv.pow 2).const_add 1
    have hmul : HasDerivAt (fun s ↦ s * Real.sqrt (1 + s⁻¹ ^ 2))
        (1 * Real.sqrt (1 + t⁻¹ ^ 2) +
          t * (2 * t⁻¹ * -(t ^ 2)⁻¹ / (2 * Real.sqrt (1 + t⁻¹ ^ 2)))) t := by
      convert (hasDerivAt_id' t).mul (hsq.sqrt (hpos t).ne') using 1
      simp
    convert hmul.inv (mul_ne_zero ht (hsqrt_pos t).ne') using 2
    ring
  have hu_sq_lt : ∀ t ∈ U, ((t * Real.sqrt (1 + t⁻¹ ^ 2))⁻¹) ^ 2 < 1 := fun t ht ↦ by
    have hmul_sq : (t * Real.sqrt (1 + t⁻¹ ^ 2)) ^ 2 = t ^ 2 + 1 := by
      rw [mul_pow, Real.sq_sqrt (hpos t).le, mul_add, mul_one, ← mul_pow,
        mul_inv_cancel₀ ht, one_pow]
    rw [inv_pow, hmul_sq, inv_lt_one_iff₀]
    right
    nlinarith [sq_pos_iff.mpr ht]
  have hu1 : ∀ t ∈ U, (t * Real.sqrt (1 + t⁻¹ ^ 2))⁻¹ ≠ 1 := fun t ht h ↦ by
    have := hu_sq_lt t ht
    rw [h, one_pow] at this
    exact lt_irrefl 1 this
  have hu2 : ∀ t ∈ U, (t * Real.sqrt (1 + t⁻¹ ^ 2))⁻¹ ≠ -1 := fun t ht h ↦ by
    have := hu_sq_lt t ht
    rw [h] at this
    norm_num at this
  refine legendreChi_eq_iteratedWeightedDeriv_of_deriv isOpen_ne
    (fun t ht ↦ (hu_deriv t ht).differentiableAt.differentiableWithinAt)
    hu1 hu2 (fun t ht ↦ ?_) (fun t ht ↦ ?_) n hx
  · rw [(hu_deriv t ht).deriv]
    have hs_ne : Real.sqrt (1 + t⁻¹ ^ 2) ≠ 0 := (hsqrt_pos t).ne'
    have hs_sq : Real.sqrt (1 + t⁻¹ ^ 2) ^ 2 = 1 + t⁻¹ ^ 2 := Real.sq_sqrt (hpos t).le
    revert hs_ne hs_sq
    generalize Real.sqrt (1 + t⁻¹ ^ 2) = s
    intro hs_ne hs_sq
    field_simp [ht, hs_ne]
    rw [hs_sq]
    field_simp [ht]
    ring
    rw [show t ^ 2 * t⁻¹ ^ 3 = (t * t⁻¹) ^ 2 * t⁻¹ by ring, mul_inv_cancel₀ ht]
    ring
  · have hφ : HasDerivAt arccsch ((Real.sqrt (1 + t⁻¹ ^ 2))⁻¹ * -(t ^ 2)⁻¹) t := by
      simpa [arccsch_def, Function.comp_def] using
        (Real.hasDerivAt_arsinh t⁻¹).comp t (hasDerivAt_inv ht)
    rw [hφ.deriv]
    have hs_ne : Real.sqrt (1 + t⁻¹ ^ 2) ≠ 0 := (hsqrt_pos t).ne'
    have hs_sq : Real.sqrt (1 + t⁻¹ ^ 2) ^ 2 = 1 + t⁻¹ ^ 2 := Real.sq_sqrt (hpos t).le
    revert hs_ne hs_sq
    generalize Real.sqrt (1 + t⁻¹ ^ 2) = s
    intro hs_ne hs_sq
    have hts_sq : (t * s) ^ 2 = t ^ 2 + 1 := by
      rw [mul_pow, hs_sq, mul_add, mul_one, ← mul_pow, mul_inv_cancel₀ ht, one_pow]
    have hden' : 1 - (t * s)⁻¹ ^ 2 ≠ 0 := by
      have hlt : (t * s)⁻¹ ^ 2 < 1 := by
        rw [inv_pow, hts_sq, inv_lt_one_iff₀]
        right
        nlinarith [sq_pos_iff.mpr ht]
      linarith
    field_simp [ht, hs_ne, hden']
    rw [hs_sq]
    field_simp [ht]
    ring
    rw [show t ^ 2 * t⁻¹ ^ 3 = (t * t⁻¹) ^ 2 * t⁻¹ by ring, mul_inv_cancel₀ ht]
    ring

/-- Section 5, Eq. (5.5):
$\chi_{-n}(\sqrt{x^2 - 1} / x) = \left(x(x^2 - 1)\frac{d}{dx}\right)^{n+1} \mathrm{arcosh}\,x$
for $1 < x$. -/
theorem legendreChi_neg_nat_sqrt_sub_one_div_eq_iteratedWeightedDeriv_arcosh
    (n : ℕ) {x : ℝ} (hx : 1 < x) :
    legendreChi (-(n : ℤ)) ((Real.sqrt (x ^ 2 - 1) / x : ℝ) : ℂ) =
      (iteratedWeightedDeriv (fun t ↦ t * (t ^ 2 - 1)) (n + 1) Real.arcosh x : ℂ) := by
  let U : Set ℝ := Set.Ioi 1
  have hpos : ∀ t ∈ U, 0 < t ^ 2 - 1 := fun t ht ↦ by
    change 1 < t at ht
    nlinarith
  have hsqrt_pos : ∀ t ∈ U, 0 < Real.sqrt (t ^ 2 - 1) := fun t ht ↦
    Real.sqrt_pos.mpr (hpos t ht)
  have hu_deriv : ∀ t ∈ U, HasDerivAt (fun s ↦ Real.sqrt (s ^ 2 - 1) / s)
      ((2 * t / (2 * Real.sqrt (t ^ 2 - 1)) * t - Real.sqrt (t ^ 2 - 1) * 1) / t ^ 2) t :=
    fun t ht ↦ by
      have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2 - 1) (2 * t) t := by
        simpa using (hasDerivAt_pow 2 t).sub_const 1
      exact (hsq.sqrt (hpos t ht).ne').div (hasDerivAt_id' t) (zero_lt_one.trans ht).ne'
  have hu_sq_lt : ∀ t ∈ U, (Real.sqrt (t ^ 2 - 1) / t) ^ 2 < 1 := fun t ht ↦ by
    have ht_pos : 0 < t := zero_lt_one.trans ht
    rw [div_pow, Real.sq_sqrt (hpos t ht).le, div_lt_one (by positivity)]
    linarith
  refine legendreChi_eq_iteratedWeightedDeriv_of_deriv isOpen_Ioi
    (fun t ht ↦ (hu_deriv t ht).differentiableAt.differentiableWithinAt)
    (fun t ht h ↦ by have := hu_sq_lt t ht; rw [h] at this; norm_num at this)
    (fun t ht h ↦ by have := hu_sq_lt t ht; rw [h] at this; norm_num at this)
    (fun t ht ↦ ?_) (fun t ht ↦ ?_) n hx
  · rw [(hu_deriv t ht).deriv]
    have ht0 : t ≠ 0 := (zero_lt_one.trans ht).ne'
    field_simp [ht0, (hsqrt_pos t ht).ne']
    rw [Real.sq_sqrt (hpos t ht).le]
    ring
  · rw [(Real.hasDerivAt_arcosh ht).deriv]
    have ht0 : t ≠ 0 := (zero_lt_one.trans ht).ne'
    have hden : 1 - (Real.sqrt (t ^ 2 - 1) / t) ^ 2 ≠ 0 := by linarith [hu_sq_lt t ht]
    field_simp [ht0, (hsqrt_pos t ht).ne', hden]
    rw [Real.sq_sqrt (hpos t ht).le]
    ring

/-- Section 5, Eq. (5.6) (repaired with `arcsech`):
$\chi_{-n}(\sqrt{1 - x^2}) = \left((x - x^{-1})\frac{d}{dx}\right)^{n+1} \mathrm{arcsech}\,x$
for $0 < x < 1$. -/
theorem legendreChi_neg_nat_sqrt_one_sub_sq_eq_iteratedWeightedDeriv_arcsech
    (n : ℕ) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    legendreChi (-(n : ℤ)) ((Real.sqrt (1 - x ^ 2) : ℝ) : ℂ) =
      (iteratedWeightedDeriv (fun t ↦ t - t⁻¹) (n + 1) arcsech x : ℂ) := by
  let U : Set ℝ := Set.Ioo 0 1
  have hpos : ∀ t ∈ U, 0 < 1 - t ^ 2 := fun t ht ↦ by nlinarith [ht.1, ht.2]
  have hsqrt_pos : ∀ t ∈ U, 0 < Real.sqrt (1 - t ^ 2) := fun t ht ↦
    Real.sqrt_pos.mpr (hpos t ht)
  have hu_deriv : ∀ t ∈ U, HasDerivAt (fun s ↦ Real.sqrt (1 - s ^ 2))
      ((-2 * t) / (2 * Real.sqrt (1 - t ^ 2))) t := fun t ht ↦ by
    have hsq : HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2) (0 - 2 * t) t := by
      convert (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_pow 2 t) using 1
      simp
    simpa [sub_eq_add_neg] using hsq.sqrt (hpos t ht).ne'
  have hu_sq_lt : ∀ t ∈ U, (Real.sqrt (1 - t ^ 2)) ^ 2 < 1 := fun t ht ↦ by
    rw [Real.sq_sqrt (hpos t ht).le]
    nlinarith [ht.1]
  refine legendreChi_eq_iteratedWeightedDeriv_of_deriv isOpen_Ioo
    (fun t ht ↦ (hu_deriv t ht).differentiableAt.differentiableWithinAt)
    (fun t ht h ↦ by have := hu_sq_lt t ht; rw [h] at this; norm_num at this)
    (fun t ht h ↦ by have := hu_sq_lt t ht; rw [h] at this; norm_num at this)
    (fun t ht ↦ ?_) (fun t ht ↦ ?_) n ⟨hx0, hx1⟩
  · rw [(hu_deriv t ht).deriv]
    field_simp [ht.1.ne', (hsqrt_pos t ht).ne']
    rw [Real.sq_sqrt (hpos t ht).le]
    ring
  · have hinv1 : 1 < t⁻¹ := (one_lt_inv₀ ht.1).mpr ht.2
    have hφ : HasDerivAt arcsech ((Real.sqrt (t⁻¹ ^ 2 - 1))⁻¹ * -(t ^ 2)⁻¹) t := by
      simpa [arcsech_def, Function.comp_def] using
        (Real.hasDerivAt_arcosh hinv1).comp t (hasDerivAt_inv ht.1.ne')
    have hsqrt_inv : Real.sqrt (t⁻¹ ^ 2 - 1) = Real.sqrt (1 - t ^ 2) / t := by
      have hsq : t⁻¹ ^ 2 - 1 = (1 - t ^ 2) / t ^ 2 := by field_simp [ht.1.ne']
      rw [hsq, Real.sqrt_div (hpos t ht).le, Real.sqrt_sq ht.1.le]
    rw [hφ.deriv, hsqrt_inv]
    have hden : 1 - (Real.sqrt (1 - t ^ 2)) ^ 2 ≠ 0 := by linarith [hu_sq_lt t ht]
    field_simp [ht.1.ne', (hsqrt_pos t ht).ne', hden]
    rw [Real.sq_sqrt (hpos t ht).le]
    ring

/-- Section 5, Eq. (5.7): $\mathrm{Ti}_{-n}(x) = \left(x \frac{d}{dx}\right)^{n+1} \arctan x$
for all $x \in \mathbb{R}$. -/
theorem inverseTangentIntegral_neg_nat_eq_iteratedWeightedDeriv_arctan (n : ℕ) (x : ℝ) :
    inverseTangentIntegral (-(n : ℤ)) (x : ℂ) =
      (iteratedWeightedDeriv id (n + 1) Real.arctan x : ℂ) := by
  refine inverseTangentIntegral_eq_iteratedWeightedDeriv_of_deriv isOpen_univ differentiableOn_id
    (fun t _ ↦ by simp) (fun t _ ↦ ?_) n (Set.mem_univ x)
  rw [id_eq, (Real.hasDerivAt_arctan t).deriv]
  ring

/-- Section 5, Eq. (5.8): $\mathrm{Ti}_{-n}(x) = -\left(x \frac{d}{dx}\right)^{n+1}
\mathrm{arccot}\,x$ for all $x \in \mathbb{R}$. -/
theorem inverseTangentIntegral_neg_nat_eq_neg_iteratedWeightedDeriv_arccot (n : ℕ) (x : ℝ) :
    inverseTangentIntegral (-(n : ℤ)) (x : ℂ) =
      -(iteratedWeightedDeriv id (n + 1) arccot x : ℂ) := by
  rw [inverseTangentIntegral_neg_nat_eq_iteratedWeightedDeriv_arctan n x]
  have hstep : weightedDeriv id Real.arctan = fun t ↦ -(weightedDeriv id arccot t) := by
    ext t
    have hcot : HasDerivAt arccot (-(1 / (1 + t ^ 2))) t := by
      rw [arccot_def]
      convert (hasDerivAt_const t (Real.pi / 2)).sub (Real.hasDerivAt_arctan t) using 2
      ring
    rw [weightedDeriv_apply, weightedDeriv_apply, hcot.deriv, (Real.hasDerivAt_arctan t).deriv]
    ring
  rw [iteratedWeightedDeriv_succ', hstep, iteratedWeightedDeriv_neg,
    ← iteratedWeightedDeriv_succ']
  simp

/-- Section 5, Eq. (5.9):
$\mathrm{Ti}_{-n}(x / \sqrt{1 - x^2}) = \left((x - x^3)\frac{d}{dx}\right)^{n+1} \arcsin x$
for $|x| < 1$. -/
theorem inverseTangentIntegral_neg_nat_div_sqrt_one_sub_sq_eq_iteratedWeightedDeriv_arcsin
    (n : ℕ) {x : ℝ} (hx : |x| < 1) :
    inverseTangentIntegral (-(n : ℤ)) ((x / Real.sqrt (1 - x ^ 2) : ℝ) : ℂ) =
      (iteratedWeightedDeriv (fun t ↦ t - t ^ 3) (n + 1) Real.arcsin x : ℂ) := by
  let U : Set ℝ := Set.Ioo (-1) 1
  have hpos : ∀ t ∈ U, 0 < 1 - t ^ 2 := fun t ht ↦ by nlinarith [ht.1, ht.2]
  have hsqrt_pos : ∀ t ∈ U, 0 < Real.sqrt (1 - t ^ 2) := fun t ht ↦
    Real.sqrt_pos.mpr (hpos t ht)
  have hu_deriv : ∀ t ∈ U, HasDerivAt (fun s ↦ s / Real.sqrt (1 - s ^ 2))
      ((Real.sqrt (1 - t ^ 2) - t * ((-2 * t) / (2 * Real.sqrt (1 - t ^ 2)))) /
        (Real.sqrt (1 - t ^ 2)) ^ 2) t := fun t ht ↦ by
    have hsq : HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2) (0 - 2 * t) t := by
      convert (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_pow 2 t) using 1
      simp
    convert (hasDerivAt_id' t).div (hsq.sqrt (hpos t ht).ne') (hsqrt_pos t ht).ne' using 2
    ring
  refine inverseTangentIntegral_eq_iteratedWeightedDeriv_of_deriv isOpen_Ioo
    (fun t ht ↦ (hu_deriv t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ ?_) (fun t ht ↦ ?_) n (abs_lt.mp hx)
  · rw [(hu_deriv t ht).deriv]
    field_simp [(hsqrt_pos t ht).ne']
    rw [Real.sq_sqrt (hpos t ht).le]
    ring
  · rw [(Real.hasDerivAt_arcsin ht.1.ne' ht.2.ne).deriv]
    have hden : 1 + (t / Real.sqrt (1 - t ^ 2)) ^ 2 ≠ 0 := by positivity
    field_simp [(hsqrt_pos t ht).ne', hden]
    rw [Real.sq_sqrt (hpos t ht).le]
    ring

/-- Section 5, Eq. (5.10):
$\mathrm{Ti}_{-n}(\sqrt{1 - x^2} / x) = \left((x^3 - x)\frac{d}{dx}\right)^{n+1} \arccos x$
for $0 < |x| < 1$. -/
theorem inverseTangentIntegral_neg_nat_sqrt_one_sub_sq_div_eq_iteratedWeightedDeriv_arccos
    (n : ℕ) {x : ℝ} (hx0 : 0 < |x|) (hx1 : |x| < 1) :
    inverseTangentIntegral (-(n : ℤ)) ((Real.sqrt (1 - x ^ 2) / x : ℝ) : ℂ) =
      (iteratedWeightedDeriv (fun t ↦ t ^ 3 - t) (n + 1) Real.arccos x : ℂ) := by
  let U : Set ℝ := {t : ℝ | 0 < |t| ∧ |t| < 1}
  have hU : IsOpen U :=
    (isOpen_lt continuous_const continuous_abs).inter (isOpen_lt continuous_abs continuous_const)
  have ht0 : ∀ t ∈ U, t ≠ 0 := fun t ht ↦ abs_pos.mp ht.1
  have ht_ioo : ∀ t ∈ U, t ∈ Set.Ioo (-1 : ℝ) 1 := fun t ht ↦ abs_lt.mp ht.2
  have hpos : ∀ t ∈ U, 0 < 1 - t ^ 2 := fun t ht ↦ by
    have := ht_ioo t ht
    nlinarith [this.1, this.2]
  have hsqrt_pos : ∀ t ∈ U, 0 < Real.sqrt (1 - t ^ 2) := fun t ht ↦
    Real.sqrt_pos.mpr (hpos t ht)
  have hu_deriv : ∀ t ∈ U, HasDerivAt (fun s ↦ Real.sqrt (1 - s ^ 2) / s)
      (((-2 * t) / (2 * Real.sqrt (1 - t ^ 2)) * t - Real.sqrt (1 - t ^ 2) * 1) / t ^ 2) t :=
    fun t ht ↦ by
      have hsq : HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2) (0 - 2 * t) t := by
        convert (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_pow 2 t) using 1
        simp
      convert (hsq.sqrt (hpos t ht).ne').div (hasDerivAt_id' t) (ht0 t ht) using 2
      ring
  refine inverseTangentIntegral_eq_iteratedWeightedDeriv_of_deriv hU
    (fun t ht ↦ (hu_deriv t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ ?_) (fun t ht ↦ ?_) n ⟨hx0, hx1⟩
  · rw [(hu_deriv t ht).deriv]
    field_simp [ht0 t ht, (hsqrt_pos t ht).ne']
    rw [Real.sq_sqrt (hpos t ht).le]
    ring
  · have hioo := ht_ioo t ht
    rw [(Real.hasDerivAt_arccos hioo.1.ne' hioo.2.ne).deriv]
    have hden : 1 + (Real.sqrt (1 - t ^ 2) / t) ^ 2 ≠ 0 := by positivity
    field_simp [ht0 t ht, (hsqrt_pos t ht).ne', hden]
    rw [Real.sq_sqrt (hpos t ht).le]
    ring

/-- Section 5, Eq. (5.11):
$\mathrm{Ti}_{-n}(1/(x\sqrt{1 - x^{-2}})) = \left((x^{-1} - x)\frac{d}{dx}\right)^{n+1}
\mathrm{arccsc}\,x$ for $1 < |x|$. -/
theorem inverseTangentIntegral_neg_nat_inv_mul_sqrt_eq_iteratedWeightedDeriv_arccsc
    (n : ℕ) {x : ℝ} (hx : 1 < |x|) :
    inverseTangentIntegral (-(n : ℤ)) (((x * Real.sqrt (1 - x⁻¹ ^ 2))⁻¹ : ℝ) : ℂ) =
      (iteratedWeightedDeriv (fun t ↦ t⁻¹ - t) (n + 1) arccsc x : ℂ) := by
  let U : Set ℝ := {t : ℝ | 1 < |t|}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_abs
  have ht0 : ∀ t ∈ U, t ≠ 0 := fun t ht h ↦ by simp [U, h] at ht; linarith
  have htinv_ioo : ∀ t ∈ U, t⁻¹ ∈ Set.Ioo (-1 : ℝ) 1 := fun t ht ↦
    abs_lt.mp (by rw [abs_inv]; exact inv_lt_one_of_one_lt₀ ht)
  have hpos : ∀ t ∈ U, 0 < 1 - t⁻¹ ^ 2 := fun t ht ↦ by
    have := htinv_ioo t ht
    nlinarith [this.1, this.2]
  have hsqrt_pos : ∀ t ∈ U, 0 < Real.sqrt (1 - t⁻¹ ^ 2) := fun t ht ↦
    Real.sqrt_pos.mpr (hpos t ht)
  have hu_deriv : ∀ t ∈ U, HasDerivAt (fun s ↦ (s * Real.sqrt (1 - s⁻¹ ^ 2))⁻¹)
      (-((1 * Real.sqrt (1 - t⁻¹ ^ 2) +
          t * ((-2 * t⁻¹ * -(t ^ 2)⁻¹) / (2 * Real.sqrt (1 - t⁻¹ ^ 2)))) /
        (t * Real.sqrt (1 - t⁻¹ ^ 2)) ^ 2)) t := fun t ht ↦ by
    have hinv : HasDerivAt (fun s : ℝ ↦ s⁻¹) (-(t ^ 2)⁻¹) t := hasDerivAt_inv (ht0 t ht)
    have hsq : HasDerivAt (fun s : ℝ ↦ 1 - s⁻¹ ^ 2) (0 - 2 * t⁻¹ ^ (2 - 1) * -(t ^ 2)⁻¹) t := by
      convert (hasDerivAt_const t (1 : ℝ)).sub (hinv.pow 2) using 1
    have hmul : HasDerivAt (fun s ↦ s * Real.sqrt (1 - s⁻¹ ^ 2))
        (1 * Real.sqrt (1 - t⁻¹ ^ 2) +
          t * ((-2 * t⁻¹ * -(t ^ 2)⁻¹) / (2 * Real.sqrt (1 - t⁻¹ ^ 2)))) t := by
      convert (hasDerivAt_id' t).mul (hsq.sqrt (hpos t ht).ne') using 2
      simp
    convert hmul.inv (mul_ne_zero (ht0 t ht) (hsqrt_pos t ht).ne') using 2
    ring
  refine inverseTangentIntegral_eq_iteratedWeightedDeriv_of_deriv hU
    (fun t ht ↦ (hu_deriv t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ ?_) (fun t ht ↦ ?_) n hx
  · rw [(hu_deriv t ht).deriv]
    have hs_ne : Real.sqrt (1 - t⁻¹ ^ 2) ≠ 0 := (hsqrt_pos t ht).ne'
    have hs_sq : Real.sqrt (1 - t⁻¹ ^ 2) ^ 2 = 1 - t⁻¹ ^ 2 := Real.sq_sqrt (hpos t ht).le
    revert hs_ne hs_sq
    generalize Real.sqrt (1 - t⁻¹ ^ 2) = s
    intro hs_ne hs_sq
    field_simp [ht0 t ht, hs_ne]
    rw [hs_sq]
    field_simp [ht0 t ht]
    ring
  · have hioo := htinv_ioo t ht
    have hφ : HasDerivAt arccsc (1 / Real.sqrt (1 - t⁻¹ ^ 2) * -(t ^ 2)⁻¹) t := by
      simpa [arccsc_def, Function.comp_def] using
        (Real.hasDerivAt_arcsin hioo.1.ne' hioo.2.ne).comp t (hasDerivAt_inv (ht0 t ht))
    rw [hφ.deriv]
    have hs_ne : Real.sqrt (1 - t⁻¹ ^ 2) ≠ 0 := (hsqrt_pos t ht).ne'
    have hs_sq : Real.sqrt (1 - t⁻¹ ^ 2) ^ 2 = 1 - t⁻¹ ^ 2 := Real.sq_sqrt (hpos t ht).le
    revert hs_ne hs_sq
    generalize Real.sqrt (1 - t⁻¹ ^ 2) = s
    intro hs_ne hs_sq
    have hden' : 1 + (t * s)⁻¹ ^ 2 ≠ 0 := by positivity
    field_simp [ht0 t ht, hs_ne, hden']
    rw [hs_sq]
    field_simp [ht0 t ht]
    ring

/-- Section 5, Eq. (5.12):
$\mathrm{Ti}_{-n}(x\sqrt{1 - x^{-2}}) = \left((x - x^{-1})\frac{d}{dx}\right)^{n+1}
\mathrm{arcsec}\,x$ for $1 < |x|$. -/
theorem inverseTangentIntegral_neg_nat_mul_sqrt_eq_iteratedWeightedDeriv_arcsec
    (n : ℕ) {x : ℝ} (hx : 1 < |x|) :
    inverseTangentIntegral (-(n : ℤ)) ((x * Real.sqrt (1 - x⁻¹ ^ 2) : ℝ) : ℂ) =
      (iteratedWeightedDeriv (fun t ↦ t - t⁻¹) (n + 1) arcsec x : ℂ) := by
  let U : Set ℝ := {t : ℝ | 1 < |t|}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_abs
  have ht0 : ∀ t ∈ U, t ≠ 0 := fun t ht h ↦ by simp [U, h] at ht; linarith
  have htinv_ioo : ∀ t ∈ U, t⁻¹ ∈ Set.Ioo (-1 : ℝ) 1 := fun t ht ↦
    abs_lt.mp (by rw [abs_inv]; exact inv_lt_one_of_one_lt₀ ht)
  have hpos : ∀ t ∈ U, 0 < 1 - t⁻¹ ^ 2 := fun t ht ↦ by
    have := htinv_ioo t ht
    nlinarith [this.1, this.2]
  have hsqrt_pos : ∀ t ∈ U, 0 < Real.sqrt (1 - t⁻¹ ^ 2) := fun t ht ↦
    Real.sqrt_pos.mpr (hpos t ht)
  have hu_deriv : ∀ t ∈ U, HasDerivAt (fun s ↦ s * Real.sqrt (1 - s⁻¹ ^ 2))
      (1 * Real.sqrt (1 - t⁻¹ ^ 2) +
        t * ((-2 * t⁻¹ * -(t ^ 2)⁻¹) / (2 * Real.sqrt (1 - t⁻¹ ^ 2)))) t := fun t ht ↦ by
    have hinv : HasDerivAt (fun s : ℝ ↦ s⁻¹) (-(t ^ 2)⁻¹) t := hasDerivAt_inv (ht0 t ht)
    have hsq : HasDerivAt (fun s : ℝ ↦ 1 - s⁻¹ ^ 2) (0 - 2 * t⁻¹ ^ (2 - 1) * -(t ^ 2)⁻¹) t := by
      convert (hasDerivAt_const t (1 : ℝ)).sub (hinv.pow 2) using 1
    convert (hasDerivAt_id' t).mul (hsq.sqrt (hpos t ht).ne') using 2
    simp
  refine inverseTangentIntegral_eq_iteratedWeightedDeriv_of_deriv hU
    (fun t ht ↦ (hu_deriv t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ ?_) (fun t ht ↦ ?_) n hx
  · rw [(hu_deriv t ht).deriv]
    have hs_ne : Real.sqrt (1 - t⁻¹ ^ 2) ≠ 0 := (hsqrt_pos t ht).ne'
    have hs_sq : Real.sqrt (1 - t⁻¹ ^ 2) ^ 2 = 1 - t⁻¹ ^ 2 := Real.sq_sqrt (hpos t ht).le
    revert hs_ne hs_sq
    generalize Real.sqrt (1 - t⁻¹ ^ 2) = s
    intro hs_ne hs_sq
    field_simp [ht0 t ht, hs_ne]
    rw [hs_sq]
    field_simp [ht0 t ht]
    ring
  · have hioo := htinv_ioo t ht
    have hφ : HasDerivAt arcsec (-(1 / Real.sqrt (1 - t⁻¹ ^ 2)) * -(t ^ 2)⁻¹) t := by
      simpa [arcsec_def, Function.comp_def] using
        (Real.hasDerivAt_arccos hioo.1.ne' hioo.2.ne).comp t (hasDerivAt_inv (ht0 t ht))
    rw [hφ.deriv]
    have hs_ne : Real.sqrt (1 - t⁻¹ ^ 2) ≠ 0 := (hsqrt_pos t ht).ne'
    have hs_sq : Real.sqrt (1 - t⁻¹ ^ 2) ^ 2 = 1 - t⁻¹ ^ 2 := Real.sq_sqrt (hpos t ht).le
    revert hs_ne hs_sq
    generalize Real.sqrt (1 - t⁻¹ ^ 2) = s
    intro hs_ne hs_sq
    have hden' : 1 + (t * s) ^ 2 ≠ 0 := by positivity
    field_simp [ht0 t ht, hs_ne, hden']
    rw [hs_sq]
    field_simp [ht0 t ht]
    ring

/-! ### 4. General transformation `z = f(x) / (1 + f(x))` and `sin`/`cos` specializations -/

/-- Section 5, Eq. (5.13) (differential operator form): for `f` differentiable on an open set
`U` with `f t ≠ -1` and `deriv f t ≠ 0` on `U`,
$\mathrm{Li}_{-n}(f(x) / (1 + f(x))) =
\left(\frac{f(x)}{f'(x)}(1 + f(x))\frac{d}{dx}\right)^n f(x)$. -/
theorem polylog_neg_nat_div_one_add_eq_iteratedWeightedDeriv (n : ℕ) {U : Set ℝ}
    (hU : IsOpen U) {f : ℝ → ℝ} (hf : DifferentiableOn ℝ f U)
    (hfm1 : ∀ t ∈ U, f t ≠ -1) (hf' : ∀ t ∈ U, deriv f t ≠ 0) {x : ℝ} (hx : x ∈ U) :
    TauCeti.Polylog.polylog (-(n : ℤ)) ((f x / (1 + f x) : ℝ) : ℂ) =
      (iteratedWeightedDeriv (fun t ↦ f t / deriv f t * (1 + f t)) n f x : ℂ) := by
  let u : ℝ → ℝ := fun t ↦ f t / (1 + f t)
  have h1f : ∀ t ∈ U, 1 + f t ≠ 0 := fun t ht h ↦ hfm1 t ht (by linarith)
  have hu1 : ∀ t ∈ U, u t ≠ 1 := fun t ht h ↦ by
    have heq : f t = 1 + f t := (div_eq_one_iff_eq (h1f t ht)).mp h
    linarith
  have hu_deriv : ∀ t ∈ U, HasDerivAt u (deriv f t / (1 + f t) ^ 2) t := fun t ht ↦ by
    have hdf : HasDerivAt f (deriv f t) t :=
      ((hf t ht).differentiableAt (hU.mem_nhds ht)).hasDerivAt
    have hden : HasDerivAt (fun s ↦ 1 + f s) (deriv f t) t := hdf.const_add 1
    convert hdf.div hden (h1f t ht) using 1
    ring
  have hgu : ∀ t ∈ U, (f t / deriv f t * (1 + f t)) * deriv u t = u t := fun t ht ↦ by
    rw [(hu_deriv t ht).deriv]
    dsimp [u]
    field_simp [h1f t ht, hf' t ht]
  have hFu : Set.EqOn (fun t ↦ (fun y ↦ y / (1 - y)) (u t)) f U := fun t ht ↦ by
    dsimp [u]
    have : 1 - f t / (1 + f t) = 1 / (1 + f t) := by
      field_simp [h1f t ht]
      ring
    rw [this]
    field_simp [h1f t ht]
  rw [← iteratedWeightedDeriv_eqOn_of_isOpen hU hFu n hx,
    iteratedWeightedDeriv_comp_eq hU isOpen_ne
      (fun t ht ↦ (hu_deriv t ht).differentiableAt.differentiableWithinAt)
      hu1 contDiffOn_li0 hgu n x hx]
  exact polylog_neg_nat_ofReal_eq n (hu1 x hx)

/-- Section 5, Eq. (5.13) (Stirling polynomial form): for `f x ≠ -1`,
$\mathrm{Li}_{-n}(f(x) / (1 + f(x))) = \sum_{k=0}^n k! {n+1 \brace k+1} f(x)^{k+1}$. -/
theorem polylog_neg_nat_div_one_add_eq_sum_stirlingSecond (n : ℕ) {y : ℝ} (hy : y ≠ -1) :
    TauCeti.Polylog.polylog (-(n : ℤ)) ((y / (1 + y) : ℝ) : ℂ) =
      ∑ k ∈ Finset.range (n + 1),
        (k.factorial : ℂ) * (Nat.stirlingSecond (n + 1) (k + 1) : ℂ) * (y : ℂ) ^ (k + 1) := by
  have h1y : (1 : ℝ) + y ≠ 0 := fun h ↦ hy (by linarith)
  have hne1 : ((y / (1 + y) : ℝ) : ℂ) ≠ 1 := by
    intro h
    have hre : y / (1 + y) = 1 := Complex.ofReal_injective h
    have heq : y = 1 + y := (div_eq_one_iff_eq h1y).mp hre
    linarith
  rw [polylog_neg_nat_eq_sum_stirlingSecond n hne1]
  have hquot : ((y / (1 + y) : ℝ) : ℂ) / (1 - ((y / (1 + y) : ℝ) : ℂ)) = (y : ℂ) := by
    have h1yC : (1 : ℂ) + (y : ℂ) ≠ 0 := by exact_mod_cast h1y
    push_cast
    field_simp [h1yC]
    ring
  rw [hquot]

/-- Section 5, Eq. (5.14): specialization of Eq. (5.13) to `Real.sin` when `Real.cos x ≠ 0`. -/
theorem polylog_neg_nat_sin_div_one_add_sin (n : ℕ) {x : ℝ} (hx : Real.cos x ≠ 0) :
    TauCeti.Polylog.polylog (-(n : ℤ)) ((Real.sin x / (1 + Real.sin x) : ℝ) : ℂ) =
        (iteratedWeightedDeriv (fun t ↦ Real.tan t * (1 + Real.sin t)) n Real.sin x : ℂ) ∧
      TauCeti.Polylog.polylog (-(n : ℤ)) ((Real.sin x / (1 + Real.sin x) : ℝ) : ℂ) =
        ∑ k ∈ Finset.range (n + 1),
          (k.factorial : ℂ) * (Nat.stirlingSecond (n + 1) (k + 1) : ℂ) *
            (Real.sin x : ℂ) ^ (k + 1) := by
  have hsin_m1 : ∀ t : ℝ, Real.cos t ≠ 0 → Real.sin t ≠ -1 := fun t ht h ↦ by
    have h1 : Real.sin t ^ 2 + Real.cos t ^ 2 = 1 := Real.sin_sq_add_cos_sq t
    rw [h] at h1
    have hc : Real.cos t ^ 2 = 0 := by linarith
    exact ht (sq_eq_zero_iff.mp hc)
  have hg_eq : (fun t ↦ Real.sin t / deriv Real.sin t * (1 + Real.sin t)) =
      fun t ↦ Real.tan t * (1 + Real.sin t) := by
    ext t
    rw [Real.deriv_sin, Real.tan_eq_sin_div_cos]
  constructor
  · rw [← hg_eq]
    exact polylog_neg_nat_div_one_add_eq_iteratedWeightedDeriv n
      (isOpen_ne.preimage Real.continuous_cos) Real.differentiable_sin.differentiableOn
      hsin_m1 (fun t ht ↦ by simpa [Real.deriv_sin] using ht) hx
  · exact polylog_neg_nat_div_one_add_eq_sum_stirlingSecond n (hsin_m1 x hx)

/-- Section 5, Eq. (5.15): specialization of Eq. (5.13) to `Real.cos` when `Real.sin x ≠ 0`. -/
theorem polylog_neg_nat_cos_div_one_add_cos (n : ℕ) {x : ℝ} (hx : Real.sin x ≠ 0) :
    TauCeti.Polylog.polylog (-(n : ℤ)) ((Real.cos x / (1 + Real.cos x) : ℝ) : ℂ) =
        (iteratedWeightedDeriv (fun t ↦ -Real.cot t * (1 + Real.cos t)) n Real.cos x : ℂ) ∧
      TauCeti.Polylog.polylog (-(n : ℤ)) ((Real.cos x / (1 + Real.cos x) : ℝ) : ℂ) =
        ∑ k ∈ Finset.range (n + 1),
          (k.factorial : ℂ) * (Nat.stirlingSecond (n + 1) (k + 1) : ℂ) *
            (Real.cos x : ℂ) ^ (k + 1) := by
  have hcos_m1 : ∀ t : ℝ, Real.sin t ≠ 0 → Real.cos t ≠ -1 := fun t ht h ↦ by
    have h1 : Real.sin t ^ 2 + Real.cos t ^ 2 = 1 := Real.sin_sq_add_cos_sq t
    rw [h] at h1
    have hs : Real.sin t ^ 2 = 0 := by linarith
    exact ht (sq_eq_zero_iff.mp hs)
  have hg_eq : (fun t ↦ Real.cos t / deriv Real.cos t * (1 + Real.cos t)) =
      fun t ↦ -Real.cot t * (1 + Real.cos t) := by
    ext t
    rw [Real.deriv_cos, Real.cot_eq_cos_div_sin, div_neg, neg_mul]
  constructor
  · rw [← hg_eq]
    exact polylog_neg_nat_div_one_add_eq_iteratedWeightedDeriv n
      (isOpen_ne.preimage Real.continuous_sin) Real.differentiable_cos.differentiableOn
      hcos_m1 (fun t ht ↦ by simpa [Real.deriv_cos] using ht) hx
  · exact polylog_neg_nat_div_one_add_eq_sum_stirlingSecond n (hcos_m1 x hx)

end

end Papers.arxiv_2405_19371
