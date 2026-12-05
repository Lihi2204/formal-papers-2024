module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jochem Hoogendijk, Ivan Kryven, Camillo
   Schenone, "Gelation and localization in multicomponent coagulation with multiplicative kernel
   through branching processes", arXiv:2401.12844 (v1), https://arxiv.org/abs/2401.12844.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.ENNReal.Basic
public import Papers.arxiv_2401_12844.Defs
public import Papers.arxiv_2401_12844.LocalizationMinor

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Legendre–Fenchel Duality, Convexity, and Extended Rate Function

Legendre–Fenchel representation of `localizationRate`, nonnegativity and convexity on the open
and positive-kernel closed probability simplices, and the lower-semicontinuous extended-real rate
`localizationExtRate` on $\mathbb{R}^m$ (`arXiv:2401.12844v1`, Section 2 and Section 3.4).

## Main declarations

* `Papers.«arxiv-2401.12844».localizationComponentRate`,
  `Papers.«arxiv-2401.12844».localizationComponentRate_eq_of_pos`,
  `Papers.«arxiv-2401.12844».localizationComponentRate_eq_of_zero`,
  `Papers.«arxiv-2401.12844».localizationRate_eq_sum_sup`: component Legendre–Fenchel suprema
  and exact variational representation of `localizationRate`.
* `Papers.«arxiv-2401.12844».localizationRate_nonneg`,
  `Papers.«arxiv-2401.12844».convexOn_posProbSimplex_localizationComponentRate`,
  `Papers.«arxiv-2401.12844».convexOn_posProbSimplex_localizationRate`,
  `Papers.«arxiv-2401.12844».convexOn_probSimplex_localizationRate_of_pos`: nonnegativity and
  convexity of the rate function on the open and positive-kernel closed simplices.
* `Papers.«arxiv-2401.12844».localizationExtRate`,
  `Papers.«arxiv-2401.12844».lowerSemicontinuous_localizationExtRate`,
  `Papers.«arxiv-2401.12844».localizationExtRate_convex_ineq`,
  `Papers.«arxiv-2401.12844».localizationExtRate_eq_ofReal_localizationRate`: extended
  $[0, \infty]$-valued rate, lower semicontinuity, convexity, and agreement with `localizationRate`
  on $\Delta_m^\circ$.

## Source correspondence

Corresponds to `multicomponent_smoluchowski_through_pde.tex`
(`arXiv:2401.12844v1`), Section 2 (`\label{cor:localization}`) and Section 3.4
(eqs. (3.42)–(3.44), lines 550–560).
-/

public section

noncomputable section

open Filter Real
open scoped BigOperators ENNReal Matrix Topology

namespace Papers.arxiv_2401_12844

section LegendreFenchelDuality

/-- Component Legendre–Fenchel supremum
$\Lambda_l(\boldsymbol{\rho}) = \sup_{x \in \mathbb{R}}
(x \rho_l - t ((A P)^T \boldsymbol{\rho})_l (e^x - 1))$. -/
def localizationComponentRate {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (p : Fin m → ℝ)
    (t : ℝ) (ρ : Fin m → ℝ) (l : Fin m) : ℝ :=
  ⨆ x : ℝ, (x * ρ l - t * (((A * Matrix.diagonal p)ᵀ *ᵥ ρ) l) * (Real.exp x - 1))

theorem localizationComponentRate_def {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (p : Fin m → ℝ)
    (t : ℝ) (ρ : Fin m → ℝ) (l : Fin m) :
    localizationComponentRate A p t ρ l =
      ⨆ x : ℝ, (x * ρ l - t * (((A * Matrix.diagonal p)ᵀ *ᵥ ρ) l) * (Real.exp x - 1)) := (rfl)

@[simp]
theorem localizationComponentRate_apply {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (p : Fin m → ℝ)
    (t : ℝ) (ρ : Fin m → ℝ) (l : Fin m) :
    localizationComponentRate A p t ρ l =
      ⨆ x : ℝ, (x * ρ l - t * (((A * Matrix.diagonal p)ᵀ *ᵥ ρ) l) * (Real.exp x - 1)) := (rfl)

private lemma le_of_add_one_le_exp_aux {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) :
    x * a - b * (Real.exp x - 1) ≤ a * Real.log (a / b) + b - a := by
  have hexp := Real.add_one_le_exp (x - Real.log (a / b))
  rw [Real.exp_sub, Real.exp_log (div_pos ha hb)] at hexp
  have hmul := mul_le_mul_of_nonneg_left hexp ha.le
  have hrhs : a * (Real.exp x / (a / b)) = b * Real.exp x := by
    field_simp [ha.ne', hb.ne']
  rw [hrhs] at hmul
  linarith

private lemma lt_of_ne_log_aux {a b x : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hne : x ≠ Real.log (a / b)) :
    x * a - b * (Real.exp x - 1) < a * Real.log (a / b) + b - a := by
  have hexp := Real.add_one_lt_exp (sub_ne_zero.mpr hne)
  rw [Real.exp_sub, Real.exp_log (div_pos ha hb)] at hexp
  have hmul := mul_lt_mul_of_pos_left hexp ha
  have hrhs : a * (Real.exp x / (a / b)) = b * Real.exp x := by
    field_simp [ha.ne', hb.ne']
  rw [hrhs] at hmul
  linarith

private lemma bddAbove_componentFun_of_pos {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (p : Fin m → ℝ) {t : ℝ} (ht : 0 < t) {ρ : Fin m → ℝ} {l : Fin m}
    (hρl : 0 ≤ ρ l) (hσl : 0 < ((A * Matrix.diagonal p)ᵀ *ᵥ ρ) l) :
    BddAbove (Set.range fun x : ℝ ↦
      x * ρ l - t * (((A * Matrix.diagonal p)ᵀ *ᵥ ρ) l) * (Real.exp x - 1)) := by
  by_cases h0 : ρ l = 0
  · refine ⟨t * ((A * Matrix.diagonal p)ᵀ *ᵥ ρ) l, ?_⟩
    rintro _ ⟨x, rfl⟩
    have hpos : 0 < t * ((A * Matrix.diagonal p)ᵀ *ᵥ ρ) l * Real.exp x :=
      mul_pos (mul_pos ht hσl) (Real.exp_pos x)
    dsimp only
    rw [h0, mul_zero, zero_sub]
    linarith
  · have hpos : 0 < ρ l := lt_of_le_of_ne hρl (Ne.symm h0)
    refine ⟨ρ l * Real.log (ρ l / (t * ((A * Matrix.diagonal p)ᵀ *ᵥ ρ) l)) +
        t * ((A * Matrix.diagonal p)ᵀ *ᵥ ρ) l - ρ l, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact le_of_add_one_le_exp_aux hpos (mul_pos ht hσl)

/-- Exact evaluation of `localizationComponentRate` when $\rho_l > 0$ and $\sigma_l > 0$. -/
theorem localizationComponentRate_eq_of_pos {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (p : Fin m → ℝ) {t : ℝ} (ht : 0 < t) {ρ : Fin m → ℝ} {l : Fin m}
    (hρl : 0 < ρ l) (hσl : 0 < ((A * Matrix.diagonal p)ᵀ *ᵥ ρ) l) :
    localizationComponentRate A p t ρ l =
      ρ l * Real.log (ρ l / (t * ((A * Matrix.diagonal p)ᵀ *ᵥ ρ) l)) +
        t * ((A * Matrix.diagonal p)ᵀ *ᵥ ρ) l - ρ l := by
  let b := t * ((A * Matrix.diagonal p)ᵀ *ᵥ ρ) l
  have hb : 0 < b := mul_pos ht hσl
  have hle : ∀ x : ℝ, x * ρ l - b * (Real.exp x - 1) ≤ ρ l * Real.log (ρ l / b) + b - ρ l :=
    fun x ↦ le_of_add_one_le_exp_aux hρl hb
  have hbdd : BddAbove (Set.range fun x : ℝ ↦ x * ρ l - b * (Real.exp x - 1)) :=
    bddAbove_componentFun_of_pos A p ht hρl.le hσl
  rw [localizationComponentRate_def]
  refine le_antisymm (ciSup_le hle) ?_
  have hval := le_ciSup hbdd (Real.log (ρ l / b))
  have hlhs : Real.log (ρ l / b) * ρ l - b * (Real.exp (Real.log (ρ l / b)) - 1) =
      ρ l * Real.log (ρ l / b) + b - ρ l := by
    rw [Real.exp_log (div_pos hρl hb)]
    field_simp [hb.ne']
    ring
  rwa [hlhs] at hval

/-- Exact evaluation of `localizationComponentRate` when $\rho_l = 0$ and $\sigma_l \ge 0$. -/
theorem localizationComponentRate_eq_of_zero {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (p : Fin m → ℝ) {t : ℝ} (ht : 0 < t) {ρ : Fin m → ℝ} {l : Fin m}
    (hρl : ρ l = 0) (hσl : 0 ≤ ((A * Matrix.diagonal p)ᵀ *ᵥ ρ) l) :
    localizationComponentRate A p t ρ l = t * ((A * Matrix.diagonal p)ᵀ *ᵥ ρ) l := by
  let b := t * ((A * Matrix.diagonal p)ᵀ *ᵥ ρ) l
  have hb : 0 ≤ b := mul_nonneg ht.le hσl
  have hle : ∀ x : ℝ, x * ρ l - b * (Real.exp x - 1) ≤ b := fun x ↦ by
    rw [hρl, mul_zero, zero_sub]
    have hexp : 0 ≤ b * Real.exp x := mul_nonneg hb (Real.exp_pos x).le
    linarith
  have hbdd : BddAbove (Set.range fun x : ℝ ↦ x * ρ l - b * (Real.exp x - 1)) :=
    ⟨b, by rintro _ ⟨x, rfl⟩; exact hle x⟩
  rw [localizationComponentRate_def]
  refine le_antisymm (ciSup_le hle) ?_
  by_cases hb0 : b = 0
  · have h0 := le_ciSup hbdd 0
    have hlhs : (0 : ℝ) * ρ l - b * (Real.exp 0 - 1) = 0 := by simp
    rw [hlhs] at h0
    change b ≤ ⨆ x : ℝ, (x * ρ l - b * (Real.exp x - 1))
    rw [hb0] at h0
    rw [hb0]
    exact h0
  · have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
    by_contra! hlt
    set M := ⨆ x : ℝ, (x * ρ l - b * (Real.exp x - 1))
    set y := (M + b) / 2
    change M < b at hlt
    have hMy : M < y := by dsimp only [y]; linarith
    have hyb : y < b := by dsimp only [y]; linarith
    have hy_ge : 0 ≤ y := by
      have h0 := le_ciSup hbdd 0
      have hlhs : (0 : ℝ) * ρ l - b * (Real.exp 0 - 1) = 0 := by simp
      rw [hlhs] at h0
      change 0 ≤ M at h0
      dsimp only [y]
      linarith
    let x := Real.log ((b - y) / b)
    have hval := le_ciSup hbdd x
    have hx_eq : x * ρ l - b * (Real.exp x - 1) = y := by
      rw [hρl, mul_zero, zero_sub, Real.exp_log (div_pos (by linarith) hb_pos)]
      field_simp [hb_pos.ne']
      ring
    rw [hx_eq] at hval
    change y ≤ M at hval
    exact hMy.not_ge hval

/-- **Legendre–Fenchel representation**: for irreducible $A$, $p > 0$, $t > 0$, and
$\boldsymbol{\rho} \in \Delta_m^\circ$, `localizationRate A p t ρ` equals the finite sum of the
component Legendre–Fenchel suprema `localizationComponentRate A p t ρ l`. -/
theorem localizationRate_eq_sum_sup {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} {p : Fin m → ℝ}
    {t : ℝ} (hA : A.IsIrreducible) (hp : ∀ i : Fin m, 0 < p i) (ht : 0 < t)
    {ρ : Fin m → ℝ} (hρ : ρ ∈ posProbSimplex m) :
    localizationRate A p t ρ = ∑ l : Fin m, localizationComponentRate A p t ρ l := by
  rw [mem_posProbSimplex_iff] at hρ
  rw [localizationRate_def]
  have hsum_eq :
      (∑ l : Fin m, localizationComponentRate A p t ρ l) =
        ∑ l : Fin m,
          (ρ l * Real.log (ρ l / (t * ((A * Matrix.diagonal p)ᵀ *ᵥ ρ) l)) +
            t * ((A * Matrix.diagonal p)ᵀ *ᵥ ρ) l - ρ l) := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    exact localizationComponentRate_eq_of_pos A p ht (hρ.1 l) (colRate_pos_of_pos hA hp hρ.1 l)
  rw [hsum_eq, Finset.sum_sub_distrib, hρ.2]

/-- Nonnegativity of `localizationComponentRate` when $\rho_l \ge 0$ and $\sigma_l > 0$. -/
theorem localizationComponentRate_nonneg_of_pos {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (p : Fin m → ℝ) {t : ℝ} (ht : 0 < t) {ρ : Fin m → ℝ} {l : Fin m}
    (hρl : 0 ≤ ρ l) (hσl : 0 < ((A * Matrix.diagonal p)ᵀ *ᵥ ρ) l) :
    0 ≤ localizationComponentRate A p t ρ l := by
  rw [localizationComponentRate_def]
  have h0 := le_ciSup (bddAbove_componentFun_of_pos A p ht hρl hσl) 0
  have hlhs : (0 : ℝ) * ρ l - t * ((A * Matrix.diagonal p)ᵀ *ᵥ ρ) l * (Real.exp 0 - 1) = 0 := by
    simp
  rwa [hlhs] at h0

/-- Nonnegativity of `localizationRate A p t ρ` on the open probability simplex $\Delta_m^\circ$
for all $t > 0$. -/
theorem localizationRate_nonneg {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} {p : Fin m → ℝ}
    {t : ℝ} (hA : A.IsIrreducible) (hp : ∀ i : Fin m, 0 < p i) (ht : 0 < t)
    {ρ : Fin m → ℝ} (hρ : ρ ∈ posProbSimplex m) :
    0 ≤ localizationRate A p t ρ := by
  rw [localizationRate_eq_sum_sup hA hp ht hρ]
  rw [mem_posProbSimplex_iff] at hρ
  exact Finset.sum_nonneg fun l _ ↦
    localizationComponentRate_nonneg_of_pos A p ht (hρ.1 l).le (colRate_pos_of_pos hA hp hρ.1 l)

private lemma localizationComponentRate_convex_ineq {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (p : Fin m → ℝ) {t : ℝ} (ht : 0 < t) (l : Fin m) {ρ₁ ρ₂ : Fin m → ℝ}
    (hρ₁ : 0 ≤ ρ₁ l) (hσ₁ : 0 < ((A * Matrix.diagonal p)ᵀ *ᵥ ρ₁) l)
    (hρ₂ : 0 ≤ ρ₂ l) (hσ₂ : 0 < ((A * Matrix.diagonal p)ᵀ *ᵥ ρ₂) l)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (_hab : a + b = 1) :
    localizationComponentRate A p t (a • ρ₁ + b • ρ₂) l ≤
      a * localizationComponentRate A p t ρ₁ l + b * localizationComponentRate A p t ρ₂ l := by
  have hbdd₁ := bddAbove_componentFun_of_pos A p ht hρ₁ hσ₁
  have hbdd₂ := bddAbove_componentFun_of_pos A p ht hρ₂ hσ₂
  rw [localizationComponentRate_def]
  refine ciSup_le fun x ↦ ?_
  have hlin_ρ : (a • ρ₁ + b • ρ₂) l = a * ρ₁ l + b * ρ₂ l := rfl
  have hlin_σ : ((A * Matrix.diagonal p)ᵀ *ᵥ (a • ρ₁ + b • ρ₂)) l =
      a * ((A * Matrix.diagonal p)ᵀ *ᵥ ρ₁) l + b * ((A * Matrix.diagonal p)ᵀ *ᵥ ρ₂) l := by
    simp only [colRate_eq_sum, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hsplit : x * (a • ρ₁ + b • ρ₂) l -
      t * (((A * Matrix.diagonal p)ᵀ *ᵥ (a • ρ₁ + b • ρ₂)) l) * (Real.exp x - 1) =
      a * (x * ρ₁ l - t * (((A * Matrix.diagonal p)ᵀ *ᵥ ρ₁) l) * (Real.exp x - 1)) +
      b * (x * ρ₂ l - t * (((A * Matrix.diagonal p)ᵀ *ᵥ ρ₂) l) * (Real.exp x - 1)) := by
    rw [hlin_ρ, hlin_σ]
    ring
  rw [hsplit]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (le_ciSup hbdd₁ x) ha)
    (mul_le_mul_of_nonneg_left (le_ciSup hbdd₂ x) hb)

/-- Each component Legendre–Fenchel rate `localizationComponentRate A p t · l` is convex on
`posProbSimplex m`. -/
theorem convexOn_posProbSimplex_localizationComponentRate {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} {p : Fin m → ℝ} {t : ℝ}
    (hA : A.IsIrreducible) (hp : ∀ i : Fin m, 0 < p i) (ht : 0 < t) (l : Fin m) :
    ConvexOn ℝ (posProbSimplex m) (fun ρ ↦ localizationComponentRate A p t ρ l) := by
  refine ⟨convex_posProbSimplex m, fun ρ₁ hρ₁ ρ₂ hρ₂ a b ha hb hab ↦ ?_⟩
  rw [mem_posProbSimplex_iff] at hρ₁ hρ₂
  simpa only [smul_eq_mul] using localizationComponentRate_convex_ineq A p ht l
    (hρ₁.1 l).le (colRate_pos_of_pos hA hp hρ₁.1 l)
    (hρ₂.1 l).le (colRate_pos_of_pos hA hp hρ₂.1 l) ha hb hab

/-- Convexity of `localizationRate A p t` on the open probability simplex `posProbSimplex m` for
irreducible $A$, $p > 0$, and $t > 0$. -/
theorem convexOn_posProbSimplex_localizationRate {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} {p : Fin m → ℝ} {t : ℝ}
    (hA : A.IsIrreducible) (hp : ∀ i : Fin m, 0 < p i) (ht : 0 < t) :
    ConvexOn ℝ (posProbSimplex m) (localizationRate A p t) := by
  refine ⟨convex_posProbSimplex m, fun ρ₁ hρ₁ ρ₂ hρ₂ a b ha hb hab ↦ ?_⟩
  have hmix : a • ρ₁ + b • ρ₂ ∈ posProbSimplex m :=
    convex_posProbSimplex m hρ₁ hρ₂ ha hb hab
  rw [localizationRate_eq_sum_sup hA hp ht hmix,
    localizationRate_eq_sum_sup hA hp ht hρ₁,
    localizationRate_eq_sum_sup hA hp ht hρ₂]
  simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun l _ ↦ ?_
  have hl := (convexOn_posProbSimplex_localizationComponentRate hA hp ht l).2 hρ₁ hρ₂ ha hb hab
  simpa only [smul_eq_mul] using hl

/-- Convexity of `localizationRate A p t` on the entire closed probability simplex `probSimplex m`
whenever $A$ has strictly positive entries. -/
theorem convexOn_probSimplex_localizationRate_of_pos {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} {p : Fin m → ℝ} {t : ℝ}
    (hA : ∀ k l : Fin m, 0 < A k l) (hp : ∀ i : Fin m, 0 < p i) (ht : 0 < t) :
    ConvexOn ℝ (probSimplex m) (localizationRate A p t) := by
  have hσ_pos : ∀ ρ ∈ probSimplex m, ∀ l : Fin m, 0 < ((A * Matrix.diagonal p)ᵀ *ᵥ ρ) l := by
    intro ρ hρ l
    rw [mem_probSimplex_iff] at hρ
    rw [colRate_eq_sum]
    have hex : ∃ k : Fin m, 0 < ρ k := by
      by_contra! hle
      have h0 : ∑ k : Fin m, ρ k = 0 :=
        Finset.sum_eq_zero fun k _ ↦ le_antisymm (hle k) (hρ.1 k)
      rw [hρ.2] at h0
      exact zero_ne_one h0.symm
    obtain ⟨k, hk⟩ := hex
    refine Finset.sum_pos'
      (fun r _ ↦ mul_nonneg (mul_nonneg (hρ.1 r) (hA r l).le) (hp l).le)
      ⟨k, Finset.mem_univ k, mul_pos (mul_pos hk (hA k l)) (hp l)⟩
  have heq_sum : ∀ ρ ∈ probSimplex m,
      localizationRate A p t ρ = ∑ l : Fin m, localizationComponentRate A p t ρ l := by
    intro ρ hρ
    have hmem := hρ
    rw [mem_probSimplex_iff] at hρ
    rw [localizationRate_def]
    have hcomp : (∑ l : Fin m, localizationComponentRate A p t ρ l) =
        ∑ l : Fin m,
          (ρ l * Real.log (ρ l / (t * ((A * Matrix.diagonal p)ᵀ *ᵥ ρ) l)) +
            t * ((A * Matrix.diagonal p)ᵀ *ᵥ ρ) l - ρ l) := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      by_cases h0 : ρ l = 0
      · rw [localizationComponentRate_eq_of_zero A p ht h0 (hσ_pos ρ hmem l).le]
        simp [h0]
      · exact localizationComponentRate_eq_of_pos A p ht
          (lt_of_le_of_ne (hρ.1 l) (Ne.symm h0)) (hσ_pos ρ hmem l)
    rw [hcomp, Finset.sum_sub_distrib, hρ.2]
  refine ⟨convex_probSimplex m, fun ρ₁ hρ₁ ρ₂ hρ₂ a b ha hb hab ↦ ?_⟩
  have hmix : a • ρ₁ + b • ρ₂ ∈ probSimplex m := convex_probSimplex m hρ₁ hρ₂ ha hb hab
  rw [heq_sum _ hmix, heq_sum _ hρ₁, heq_sum _ hρ₂]
  simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun l _ ↦ ?_
  have hmem₁ := hρ₁
  have hmem₂ := hρ₂
  rw [mem_probSimplex_iff] at hρ₁ hρ₂
  exact localizationComponentRate_convex_ineq A p ht l
    (hρ₁.1 l) (hσ_pos ρ₁ hmem₁ l) (hρ₂.1 l) (hσ_pos ρ₂ hmem₂ l) ha hb hab

/-- Extended-nonnegative Legendre–Fenchel localization rate
$\Gamma^{\mathrm{ext}}(\boldsymbol{\rho}) \in [0, \infty]$ defined globally on $\mathbb{R}^m$. -/
def localizationExtRate {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (p : Fin m → ℝ)
    (t : ℝ) (ρ : Fin m → ℝ) : ℝ≥0∞ :=
  ∑ l : Fin m, ⨆ x : ℝ,
    ENNReal.ofReal (x * ρ l - t * (((A * Matrix.diagonal p)ᵀ *ᵥ ρ) l) * (Real.exp x - 1))

theorem localizationExtRate_def {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (p : Fin m → ℝ)
    (t : ℝ) (ρ : Fin m → ℝ) :
    localizationExtRate A p t ρ = ∑ l : Fin m, ⨆ x : ℝ,
      ENNReal.ofReal (x * ρ l - t * (((A * Matrix.diagonal p)ᵀ *ᵥ ρ) l) * (Real.exp x - 1)) :=
  (rfl)

@[simp]
theorem localizationExtRate_apply {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (p : Fin m → ℝ)
    (t : ℝ) (ρ : Fin m → ℝ) :
    localizationExtRate A p t ρ = ∑ l : Fin m, ⨆ x : ℝ,
      ENNReal.ofReal (x * ρ l - t * (((A * Matrix.diagonal p)ᵀ *ᵥ ρ) l) * (Real.exp x - 1)) :=
  (rfl)

/-- Lower semicontinuity of `localizationExtRate A p t` on `Fin m → ℝ`. -/
theorem lowerSemicontinuous_localizationExtRate {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (p : Fin m → ℝ) (t : ℝ) :
    LowerSemicontinuous (localizationExtRate A p t) := by
  rw [show localizationExtRate A p t = fun ρ ↦ ∑ l : Fin m, ⨆ x : ℝ,
      ENNReal.ofReal (x * ρ l - t * (((A * Matrix.diagonal p)ᵀ *ᵥ ρ) l) * (Real.exp x - 1))
    from rfl]
  refine lowerSemicontinuous_sum fun l _ ↦ lowerSemicontinuous_iSup fun x ↦ ?_
  refine Continuous.lowerSemicontinuous ?_
  have hσ_cont : Continuous (fun ρ : Fin m → ℝ ↦ ((A * Matrix.diagonal p)ᵀ *ᵥ ρ) l) := by
    simp_rw [colRate_eq_sum]
    fun_prop
  exact ENNReal.continuous_ofReal.comp
    ((continuous_const.mul (continuous_apply l)).sub
      ((continuous_const.mul hσ_cont).mul continuous_const))

/-- Convexity inequality for `localizationExtRate A p t` on `Fin m → ℝ`. -/
theorem localizationExtRate_convex_ineq {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (p : Fin m → ℝ) (t : ℝ) (ρ₁ ρ₂ : Fin m → ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (_hab : a + b = 1) :
    localizationExtRate A p t (a • ρ₁ + b • ρ₂) ≤
      ENNReal.ofReal a * localizationExtRate A p t ρ₁ +
        ENNReal.ofReal b * localizationExtRate A p t ρ₂ := by
  rw [localizationExtRate_def, localizationExtRate_def, localizationExtRate_def,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun l _ ↦ ?_
  refine iSup_le fun x ↦ ?_
  have hlin_ρ : (a • ρ₁ + b • ρ₂) l = a * ρ₁ l + b * ρ₂ l := rfl
  have hlin_σ : ((A * Matrix.diagonal p)ᵀ *ᵥ (a • ρ₁ + b • ρ₂)) l =
      a * ((A * Matrix.diagonal p)ᵀ *ᵥ ρ₁) l + b * ((A * Matrix.diagonal p)ᵀ *ᵥ ρ₂) l := by
    simp only [colRate_eq_sum, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hsplit : x * (a • ρ₁ + b • ρ₂) l -
      t * (((A * Matrix.diagonal p)ᵀ *ᵥ (a • ρ₁ + b • ρ₂)) l) * (Real.exp x - 1) =
      a * (x * ρ₁ l - t * (((A * Matrix.diagonal p)ᵀ *ᵥ ρ₁) l) * (Real.exp x - 1)) +
      b * (x * ρ₂ l - t * (((A * Matrix.diagonal p)ᵀ *ᵥ ρ₂) l) * (Real.exp x - 1)) := by
    rw [hlin_ρ, hlin_σ]
    ring
  rw [hsplit]
  calc
    ENNReal.ofReal
        (a * (x * ρ₁ l - t * (((A * Matrix.diagonal p)ᵀ *ᵥ ρ₁) l) * (Real.exp x - 1)) +
          b * (x * ρ₂ l - t * (((A * Matrix.diagonal p)ᵀ *ᵥ ρ₂) l) * (Real.exp x - 1)))
      ≤ ENNReal.ofReal
            (a * (x * ρ₁ l - t * (((A * Matrix.diagonal p)ᵀ *ᵥ ρ₁) l) * (Real.exp x - 1))) +
          ENNReal.ofReal
            (b * (x * ρ₂ l - t * (((A * Matrix.diagonal p)ᵀ *ᵥ ρ₂) l) * (Real.exp x - 1))) :=
        ENNReal.ofReal_add_le
    _ = ENNReal.ofReal a * ENNReal.ofReal
            (x * ρ₁ l - t * (((A * Matrix.diagonal p)ᵀ *ᵥ ρ₁) l) * (Real.exp x - 1)) +
          ENNReal.ofReal b * ENNReal.ofReal
            (x * ρ₂ l - t * (((A * Matrix.diagonal p)ᵀ *ᵥ ρ₂) l) * (Real.exp x - 1)) := by
        rw [ENNReal.ofReal_mul ha, ENNReal.ofReal_mul hb]
    _ ≤ ENNReal.ofReal a * (⨆ y : ℝ, ENNReal.ofReal
            (y * ρ₁ l - t * (((A * Matrix.diagonal p)ᵀ *ᵥ ρ₁) l) * (Real.exp y - 1))) +
          ENNReal.ofReal b * (⨆ y : ℝ, ENNReal.ofReal
            (y * ρ₂ l - t * (((A * Matrix.diagonal p)ᵀ *ᵥ ρ₂) l) * (Real.exp y - 1))) :=
        add_le_add
          (mul_le_mul_of_nonneg_left (le_iSup (fun y : ℝ ↦ ENNReal.ofReal
            (y * ρ₁ l - t * (((A * Matrix.diagonal p)ᵀ *ᵥ ρ₁) l) * (Real.exp y - 1))) x)
            zero_le)
          (mul_le_mul_of_nonneg_left (le_iSup (fun y : ℝ ↦ ENNReal.ofReal
            (y * ρ₂ l - t * (((A * Matrix.diagonal p)ᵀ *ᵥ ρ₂) l) * (Real.exp y - 1))) x)
            zero_le)

/-- Evaluation of the extended component supremum when $\rho_l > 0$ and $\sigma_l > 0$. -/
theorem iSup_ofReal_component_eq_of_pos {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (p : Fin m → ℝ) {t : ℝ} (ht : 0 < t) {ρ : Fin m → ℝ} {l : Fin m}
    (hρl : 0 < ρ l) (hσl : 0 < ((A * Matrix.diagonal p)ᵀ *ᵥ ρ) l) :
    (⨆ x : ℝ, ENNReal.ofReal
        (x * ρ l - t * (((A * Matrix.diagonal p)ᵀ *ᵥ ρ) l) * (Real.exp x - 1))) =
      ENNReal.ofReal (localizationComponentRate A p t ρ l) := by
  have heq := localizationComponentRate_eq_of_pos A p ht hρl hσl
  have hle : ∀ x : ℝ, x * ρ l - t * (((A * Matrix.diagonal p)ᵀ *ᵥ ρ) l) * (Real.exp x - 1) ≤
      localizationComponentRate A p t ρ l := by
    intro x
    rw [heq]
    exact le_of_add_one_le_exp_aux hρl (mul_pos ht hσl)
  refine le_antisymm (iSup_le fun x ↦ ENNReal.ofReal_le_ofReal (hle x)) ?_
  have hx := le_iSup (fun x : ℝ ↦ ENNReal.ofReal
    (x * ρ l - t * (((A * Matrix.diagonal p)ᵀ *ᵥ ρ) l) * (Real.exp x - 1)))
    (Real.log (ρ l / (t * ((A * Matrix.diagonal p)ᵀ *ᵥ ρ) l)))
  have hlhs : Real.log (ρ l / (t * ((A * Matrix.diagonal p)ᵀ *ᵥ ρ) l)) * ρ l -
      t * (((A * Matrix.diagonal p)ᵀ *ᵥ ρ) l) *
        (Real.exp (Real.log (ρ l / (t * ((A * Matrix.diagonal p)ᵀ *ᵥ ρ) l))) - 1) =
      localizationComponentRate A p t ρ l := by
    rw [heq, Real.exp_log (div_pos hρl (mul_pos ht hσl))]
    field_simp [(mul_pos ht hσl).ne']
    ring
  rwa [hlhs] at hx

/-- Evaluation of the extended component supremum when $\rho_l = 0$ and $\sigma_l \ge 0$. -/
theorem iSup_ofReal_component_eq_of_zero {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (p : Fin m → ℝ) {t : ℝ} (ht : 0 < t) {ρ : Fin m → ℝ} {l : Fin m}
    (hρl : ρ l = 0) (hσl : 0 ≤ ((A * Matrix.diagonal p)ᵀ *ᵥ ρ) l) :
    (⨆ x : ℝ, ENNReal.ofReal
        (x * ρ l - t * (((A * Matrix.diagonal p)ᵀ *ᵥ ρ) l) * (Real.exp x - 1))) =
      ENNReal.ofReal (t * ((A * Matrix.diagonal p)ᵀ *ᵥ ρ) l) := by
  let b := t * ((A * Matrix.diagonal p)ᵀ *ᵥ ρ) l
  have hb : 0 ≤ b := mul_nonneg ht.le hσl
  refine le_antisymm (iSup_le fun x ↦ ENNReal.ofReal_le_ofReal ?_) ?_
  · rw [hρl, mul_zero, zero_sub]
    have hexp : 0 ≤ b * Real.exp x := mul_nonneg hb (Real.exp_pos x).le
    linarith
  · by_cases hb0 : b = 0
    · have hb0' : t * ((A * Matrix.diagonal p)ᵀ *ᵥ ρ) l = 0 := hb0
      rw [hb0', ENNReal.ofReal_zero]
      exact bot_le
    · have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
      by_contra! hlt
      change _ < ENNReal.ofReal b at hlt
      have hne_top : (⨆ x : ℝ, ENNReal.ofReal (x * ρ l - b * (Real.exp x - 1))) ≠ ⊤ :=
        (hlt.trans_le le_top).ne
      set S := ⨆ x : ℝ, ENNReal.ofReal (x * ρ l - b * (Real.exp x - 1))
      have hS_toReal : S.toReal < b := by
        rw [← ENNReal.ofReal_toReal hne_top] at hlt
        exact (ENNReal.ofReal_lt_ofReal_iff hb_pos).mp hlt
      set y := (S.toReal + b) / 2
      have hSy : S.toReal < y := by dsimp only [y]; linarith
      have hyb : y < b := by dsimp only [y]; linarith
      have hy_nn : 0 ≤ y := by dsimp only [y]; linarith [ENNReal.toReal_nonneg (a := S)]
      let x := Real.log ((b - y) / b)
      have hle_S := le_iSup (fun x : ℝ ↦ ENNReal.ofReal (x * ρ l - b * (Real.exp x - 1))) x
      have hx_eq : x * ρ l - b * (Real.exp x - 1) = y := by
        rw [hρl, mul_zero, zero_sub, Real.exp_log (div_pos (by linarith) hb_pos)]
        field_simp [hb_pos.ne']
        ring
      rw [hx_eq] at hle_S
      have hy_le : y ≤ S.toReal :=
        (ENNReal.ofReal_le_iff_le_toReal hne_top).mp hle_S
      exact hSy.not_ge hy_le

/-- Divergence to $\infty$ of the extended component supremum when $\rho_l > 0$ and
$\sigma_l = 0$. -/
theorem iSup_ofReal_component_eq_top {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (p : Fin m → ℝ) {t : ℝ} {ρ : Fin m → ℝ} {l : Fin m}
    (hρl : 0 < ρ l) (hσl : ((A * Matrix.diagonal p)ᵀ *ᵥ ρ) l = 0) :
    (⨆ x : ℝ, ENNReal.ofReal
        (x * ρ l - t * (((A * Matrix.diagonal p)ᵀ *ᵥ ρ) l) * (Real.exp x - 1))) = ⊤ := by
  by_contra hne_top
  set S := ⨆ x : ℝ, ENNReal.ofReal
    (x * ρ l - t * (((A * Matrix.diagonal p)ᵀ *ᵥ ρ) l) * (Real.exp x - 1))
  let x := (S.toReal + 1) / ρ l
  have hx_eq : x * ρ l - t * (((A * Matrix.diagonal p)ᵀ *ᵥ ρ) l) * (Real.exp x - 1) =
      S.toReal + 1 := by
    rw [hσl, mul_zero, zero_mul, sub_zero, div_mul_cancel₀ _ hρl.ne']
  have hle_S := le_iSup (fun y : ℝ ↦ ENNReal.ofReal
    (y * ρ l - t * (((A * Matrix.diagonal p)ᵀ *ᵥ ρ) l) * (Real.exp y - 1))) x
  rw [hx_eq] at hle_S
  have hle := (ENNReal.ofReal_le_iff_le_toReal hne_top).mp hle_S
  linarith

/-- On `posProbSimplex m`, `localizationExtRate A p t ρ` equals
`ENNReal.ofReal (localizationRate A p t ρ)`. -/
theorem localizationExtRate_eq_ofReal_localizationRate {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    {p : Fin m → ℝ} {t : ℝ} (hA : A.IsIrreducible) (hp : ∀ i : Fin m, 0 < p i) (ht : 0 < t)
    {ρ : Fin m → ℝ} (hρ : ρ ∈ posProbSimplex m) :
    localizationExtRate A p t ρ = ENNReal.ofReal (localizationRate A p t ρ) := by
  rw [localizationRate_eq_sum_sup hA hp ht hρ, localizationExtRate_def]
  rw [mem_posProbSimplex_iff] at hρ
  have hcomp : ∀ l : Fin m,
      (⨆ x : ℝ, ENNReal.ofReal
        (x * ρ l - t * (((A * Matrix.diagonal p)ᵀ *ᵥ ρ) l) * (Real.exp x - 1))) =
      ENNReal.ofReal (localizationComponentRate A p t ρ l) := fun l ↦
    iSup_ofReal_component_eq_of_pos A p ht (hρ.1 l) (colRate_pos_of_pos hA hp hρ.1 l)
  simp_rw [hcomp]
  rw [← ENNReal.ofReal_sum_of_nonneg]
  intro l _
  exact localizationComponentRate_nonneg_of_pos A p ht (hρ.1 l).le
    (colRate_pos_of_pos hA hp hρ.1 l)

end LegendreFenchelDuality

end Papers.arxiv_2401_12844
