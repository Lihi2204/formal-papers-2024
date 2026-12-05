module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rudrajit Das, Naman Agarwal, Sujay
   Sanghavi, Inderjit S. Dhillon, "Towards Quantifying the Preconditioning Effect of Adam",
   arXiv:2402.07114 (v1), https://arxiv.org/abs/2402.07114. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_07114.Defs
public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.FirstOrder.ProximalGradient

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Beyond Quadratics: Per-Coordinate Smoothness and Smoothness-Dependent PL

Formalization of Section 5 and Appendices I–J (`def-smooth`, `def-PL`, `thm-gd-plc`, `def-1-jan20`,
`new-PLC`, `asmp-3-jan19`, `cor1-jan20`, `rmk8-jan20`, `lower-bound`, `lem11-jan18`, `lem12-jan18`)
of Rudrajit Das, Naman Agarwal, Sujay Sanghavi, and Inderjit S. Dhillon, *Towards Quantifying the
Preconditioning Effect of Adam* (`arXiv:2402.07114v1`, 2024).

Downstream two-stage decay (`lem2_dec15`, `lem1_dec15`) and main convergence theorems
(`thm_adanorm_plc_full`, `thm_adanorm_plc`) are proved in `PerCoordinatePLDecay.lean` and
`PerCoordinatePLConvergence.lean`.

## Main declarations

- `Papers.«arxiv-2402.07114».thm_gd_plc_of_ge`, `Papers.«arxiv-2402.07114».thm_gd_plc`:
  gradient descent iteration complexity under `TauCeti.HasLipschitzGrad` and
  `TauCeti.IsPolyakLojasiewicz`.
- `Papers.«arxiv-2402.07114».IsPerCoordSmooth`, `Papers.«arxiv-2402.07114».lMin`,
  `Papers.«arxiv-2402.07114».lMax`, `Papers.«arxiv-2402.07114».IsSmoothDepGlobalPL`,
  `Papers.«arxiv-2402.07114».PerCoordPLInit`: per-coordinate smoothness, extremal smoothness
  constants, smoothness-dependent global PL, and initialization condition.
- `Papers.«arxiv-2402.07114».cor1_jan20`, `Papers.«arxiv-2402.07114».rmk8_jan20_gd_rate`:
  reduction from per-coordinate smoothness and smoothness-dependent global PL to global
  `lMax`-smoothness, `√(μ̃ * L_min)`-PL, and the resulting GD rate.
- `Papers.«arxiv-2402.07114».lem11_jan18`, `Papers.«arxiv-2402.07114».lem12_jan18_line`,
  `Papers.«arxiv-2402.07114».lem12_jan18`: per-coordinate descent and self-bounding lemmas.

## Source correspondence

- `def-smooth`, `def-PL`, `thm-gd-plc` (`main-adam.tex`, lines 454–476):
  `TauCeti.HasLipschitzGrad`, `TauCeti.IsPolyakLojasiewicz`, `thm_gd_plc`.
- `def-1-jan20`, `new-PLC`, `asmp-3-jan19`, `cor1-jan20`, `rmk8-jan20`, `lower-bound`
  (`main-adam.tex`, lines 479–518, 1726–1753): `IsPerCoordSmooth`, `lMin`, `lMax`,
  `IsSmoothDepGlobalPL`, `cor1_jan20`, `rmk8_jan20_gd_rate`, `PerCoordPLInit`.
- `lem11-jan18`, `lem12-jan18` (`main-adam.tex`, lines 1665–1724): `lem11_jan18`,
  `lem12_jan18_line`, `lem12_jan18`.

-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2402_07114

open Finset
open scoped RealInnerProductSpace

/-! ### Standard smoothness, Polyak–Łojasiewicz, and GD convergence (`thm-gd-plc`) -/

section StandardGD

private lemma gdIter_eq_iterate {E : Type*} [Sub E] [SMul ℝ E]
    (grad : E → E) (alpha : ℝ) (x0 : E) (k : ℕ) :
    gdIter grad alpha x0 k = (fun u ↦ u - alpha • grad u)^[k] x0 := by
  induction k with
  | zero => rw [gdIter_zero, Function.iterate_zero_apply]
  | succ k ih => rw [gdIter_succ, Function.iterate_succ_apply', ih]

/-- Iteration-count bound for gradient descent with step size `1 / L` on any `L`-smooth
`μ`-Polyak–Łojasiewicz objective (`thm-gd-plc`). -/
theorem thm_gd_plc_of_ge {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L μ fStar ε : ℝ} {f : E → ℝ} {grad : E → E} {x0 : E}
    (hL : 0 < L) (hsmooth : TauCeti.HasLipschitzGrad L f grad)
    (hpl : TauCeti.IsPolyakLojasiewicz μ fStar f grad) (hε : 0 < ε)
    {k : ℕ} (hk : (L / μ) * max 0 (Real.log ((f x0 - fStar) / ε)) ≤ (k : ℝ)) :
    0 ≤ f (gdIter grad (1 / L) x0 k) - fStar ∧
      f (gdIter grad (1 / L) x0 k) - fStar ≤ ε := by
  obtain ⟨hnonneg, hrate⟩ := TauCeti.sub_le_one_sub_div_pow_mul_of_isPolyakLojasiewicz
    hL hsmooth.apply_le_add_inner_add_div_norm_sq hpl x0 k
  rw [← gdIter_eq_iterate] at hnonneg hrate
  refine ⟨hnonneg, ?_⟩
  rcases (hpl.sub_nonneg x0).eq_or_lt with h0 | hΔ0
  · rw [← h0, mul_zero] at hrate; exact hrate.trans hε.le
  · obtain ⟨_, hrate1⟩ := TauCeti.sub_le_one_sub_div_pow_mul_of_isPolyakLojasiewicz
      hL hsmooth.apply_le_add_inner_add_div_norm_sq hpl x0 1
    have h1_nn : 0 ≤ 1 - μ / L := by
      have hnonneg1 := hpl.sub_nonneg ((fun u ↦ u - (1 / L) • grad u)^[1] x0)
      rw [pow_one] at hrate1
      exact nonneg_of_mul_nonneg_left (hnonneg1.trans hrate1) hΔ0
    by_cases hle : f x0 - fStar ≤ ε
    · have hpow : (1 - μ / L) ^ k ≤ 1 :=
        pow_le_one₀ h1_nn (sub_le_self 1 (div_pos hpl.pos hL).le)
      calc
        f (gdIter grad (1 / L) x0 k) - fStar ≤ (1 - μ / L) ^ k * (f x0 - fStar) := hrate
        _ ≤ 1 * (f x0 - fStar) := mul_le_mul_of_nonneg_right hpow hΔ0.le
        _ ≤ ε := by linarith only [hle]
    · push Not at hle
      rw [max_eq_right (Real.log_pos ((one_lt_div hε).mpr hle)).le] at hk
      have hexp1 : 1 - μ / L ≤ Real.exp (-(μ / L)) := by
        linarith only [Real.add_one_le_exp (-(μ / L))]
      have hexp_pow : (1 - μ / L) ^ k ≤ Real.exp (-((k : ℝ) * (μ / L))) :=
        (pow_le_pow_left₀ h1_nn hexp1 k).trans_eq (by rw [← Real.exp_nat_mul]; ring_nf)
      have hk_mul : Real.log ((f x0 - fStar) / ε) ≤ (k : ℝ) * (μ / L) := by
        have hmul := mul_le_mul_of_nonneg_right hk (div_pos hpl.pos hL).le
        have hLne : L ≠ 0 := hL.ne'
        have hμne : μ ≠ 0 := hpl.pos.ne'
        calc
          Real.log ((f x0 - fStar) / ε)
            = (L / μ) * Real.log ((f x0 - fStar) / ε) * (μ / L) := by field_simp
          _ ≤ (k : ℝ) * (μ / L) := hmul
      have hexp_le : Real.exp (-((k : ℝ) * (μ / L))) ≤ ε / (f x0 - fStar) := by
        calc
          Real.exp (-((k : ℝ) * (μ / L)))
            ≤ Real.exp (-Real.log ((f x0 - fStar) / ε)) :=
              Real.exp_le_exp.mpr (neg_le_neg hk_mul)
          _ = ε / (f x0 - fStar) := by
            rw [Real.exp_neg, Real.exp_log (div_pos hΔ0 hε), inv_div]
      calc
        f (gdIter grad (1 / L) x0 k) - fStar ≤ (1 - μ / L) ^ k * (f x0 - fStar) := hrate
        _ ≤ Real.exp (-((k : ℝ) * (μ / L))) * (f x0 - fStar) :=
            mul_le_mul_of_nonneg_right hexp_pow hΔ0.le
        _ ≤ (ε / (f x0 - fStar)) * (f x0 - fStar) :=
            mul_le_mul_of_nonneg_right hexp_le hΔ0.le
        _ = ε := div_mul_cancel₀ ε hΔ0.ne'

/-- Explicit `O((L / μ) * log((f x0 - fStar) / ε))` convergence theorem for gradient descent
with step size `1 / L` under `TauCeti.HasLipschitzGrad` and `TauCeti.IsPolyakLojasiewicz`
(`thm-gd-plc`). -/
theorem thm_gd_plc {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L μ fStar ε : ℝ} {f : E → ℝ} {grad : E → E} {x0 : E}
    (hL : 0 < L) (hsmooth : TauCeti.HasLipschitzGrad L f grad)
    (hpl : TauCeti.IsPolyakLojasiewicz μ fStar f grad) (hε : 0 < ε) :
    let Khat : ℕ := Nat.ceil ((L / μ) * max 0 (Real.log ((f x0 - fStar) / ε)))
    f (gdIter grad (1 / L) x0 Khat) - fStar ≤ ε ∧
      (Khat : ℝ) ≤ (L / μ) * max 0 (Real.log ((f x0 - fStar) / ε)) + 1 :=
  ⟨(thm_gd_plc_of_ge hL hsmooth hpl hε (Nat.le_ceil _)).2,
    (Nat.ceil_lt_add_one (mul_nonneg (div_nonneg hL.le hpl.pos.le) (le_max_left _ _))).le⟩

end StandardGD

/-! ### Per-coordinate smoothness and smoothness-dependent global PL -/

section PerCoordSmoothAndPL

/-- Per-coordinate `L`-smoothness (`def-1-jan20`): each coordinate has `0 ≤ L i`, `f` is
Fréchet differentiable with gradient `grad`, and `|grad y i - grad x i| ≤ L i * |y i - x i|`. -/
def IsPerCoordSmooth {d : ℕ} (L : Fin d → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ i, 0 ≤ L i) ∧ (∀ x, HasFDerivAt f (innerSL ℝ (grad x)) x) ∧
    ∀ x y i, |grad y i - grad x i| ≤ L i * |y i - x i|

/-- Defining formula for `IsPerCoordSmooth`. -/
theorem isPerCoordSmooth_def {d : ℕ} (L : Fin d → ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    IsPerCoordSmooth L f grad =
      ((∀ i, 0 ≤ L i) ∧ (∀ x, HasFDerivAt f (innerSL ℝ (grad x)) x) ∧
        ∀ x y i, |grad y i - grad x i| ≤ L i * |y i - x i|) := rfl

/-- Characterization of `IsPerCoordSmooth`. -/
@[simp, grind =]
theorem isPerCoordSmooth_iff {d : ℕ} {L : Fin d → ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} :
    IsPerCoordSmooth L f grad ↔
      (∀ i, 0 ≤ L i) ∧ (∀ x, HasFDerivAt f (innerSL ℝ (grad x)) x) ∧
        ∀ x y i, |grad y i - grad x i| ≤ L i * |y i - x i| := Iff.rfl

section IsPerCoordSmoothAPI

variable {d : ℕ} {L : Fin d → ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
  {grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

theorem IsPerCoordSmooth.nonneg (h : IsPerCoordSmooth L f grad) (i : Fin d) : 0 ≤ L i := h.1 i
theorem IsPerCoordSmooth.hasFDerivAt (h : IsPerCoordSmooth L f grad)
    (x : EuclideanSpace ℝ (Fin d)) : HasFDerivAt f (innerSL ℝ (grad x)) x := h.2.1 x
theorem IsPerCoordSmooth.coord_lipschitz (h : IsPerCoordSmooth L f grad)
    (x y : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    |grad y i - grad x i| ≤ L i * |y i - x i| := h.2.2 x y i

end IsPerCoordSmoothAPI

/-- Minimum per-coordinate smoothness constant `L_min = min_i L i` (`asmp-3-jan19`). -/
def lMin {d : ℕ} [NeZero d] (L : Fin d → ℝ) : ℝ :=
  Finset.inf' Finset.univ Finset.univ_nonempty L

/-- Maximum per-coordinate smoothness constant `L_max = max_i L i` (`asmp-3-jan19`). -/
def lMax {d : ℕ} [NeZero d] (L : Fin d → ℝ) : ℝ :=
  Finset.sup' Finset.univ Finset.univ_nonempty L

/-- Defining formula for `lMin`. -/
theorem lMin_def {d : ℕ} [NeZero d] (L : Fin d → ℝ) :
    lMin L = Finset.inf' Finset.univ Finset.univ_nonempty L := rfl

/-- Defining formula for `lMax`. -/
theorem lMax_def {d : ℕ} [NeZero d] (L : Fin d → ℝ) :
    lMax L = Finset.sup' Finset.univ Finset.univ_nonempty L := rfl

section LExtremalAPI

variable {d : ℕ} [NeZero d] (L : Fin d → ℝ)

theorem lMin_le (i : Fin d) : lMin L ≤ L i := Finset.inf'_le L (Finset.mem_univ i)
theorem le_lMax (i : Fin d) : L i ≤ lMax L := Finset.le_sup' L (Finset.mem_univ i)
theorem lMin_le_lMax : lMin L ≤ lMax L := (lMin_le L 0).trans (le_lMax L 0)
theorem lMin_pos {L : Fin d → ℝ} (hL : ∀ i, 0 < L i) : 0 < lMin L :=
  (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hL i
theorem lMax_pos {L : Fin d → ℝ} (hL : ∀ i, 0 < L i) : 0 < lMax L :=
  (hL 0).trans_le (le_lMax L 0)

end LExtremalAPI

/-- Smoothness-dependent global PL condition (`new-PLC` and `asmp-3-jan19`):
`0 < μTilde ≤ lMin L`, `∀ x, fStar ≤ f x`, and
`√(2 * μTilde) * (f x - fStar) ≤ ∑ i, (grad x i)^2 / √(2 * L i)`. -/
def IsSmoothDepGlobalPL {d : ℕ} [NeZero d] (μTilde fStar : ℝ) (L : Fin d → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  0 < μTilde ∧ μTilde ≤ lMin L ∧ (∀ x, fStar ≤ f x) ∧
    ∀ x, Real.sqrt (2 * μTilde) * (f x - fStar) ≤
      ∑ i : Fin d, (grad x i) ^ 2 / Real.sqrt (2 * L i)

/-- Defining formula for `IsSmoothDepGlobalPL`. -/
theorem isSmoothDepGlobalPL_def {d : ℕ} [NeZero d] (μTilde fStar : ℝ) (L : Fin d → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    IsSmoothDepGlobalPL μTilde fStar L f grad =
      (0 < μTilde ∧ μTilde ≤ lMin L ∧ (∀ x, fStar ≤ f x) ∧
        ∀ x, Real.sqrt (2 * μTilde) * (f x - fStar) ≤
          ∑ i : Fin d, (grad x i) ^ 2 / Real.sqrt (2 * L i)) := rfl

/-- Characterization of `IsSmoothDepGlobalPL`. -/
@[simp, grind =]
theorem isSmoothDepGlobalPL_iff {d : ℕ} [NeZero d] {μTilde fStar : ℝ} {L : Fin d → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} :
    IsSmoothDepGlobalPL μTilde fStar L f grad ↔
      0 < μTilde ∧ μTilde ≤ lMin L ∧ (∀ x, fStar ≤ f x) ∧
        ∀ x, Real.sqrt (2 * μTilde) * (f x - fStar) ≤
          ∑ i : Fin d, (grad x i) ^ 2 / Real.sqrt (2 * L i) := Iff.rfl

section IsSmoothDepGlobalPLAPI

variable {d : ℕ} [NeZero d] {μTilde fStar : ℝ} {L : Fin d → ℝ}
  {f : EuclideanSpace ℝ (Fin d) → ℝ}
  {grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

theorem IsSmoothDepGlobalPL.pos (h : IsSmoothDepGlobalPL μTilde fStar L f grad) : 0 < μTilde :=
  h.1
theorem IsSmoothDepGlobalPL.le_lMin (h : IsSmoothDepGlobalPL μTilde fStar L f grad) :
    μTilde ≤ lMin L := h.2.1
theorem IsSmoothDepGlobalPL.lMin_pos (h : IsSmoothDepGlobalPL μTilde fStar L f grad) :
    0 < lMin L := h.pos.trans_le h.le_lMin
theorem IsSmoothDepGlobalPL.lMax_pos (h : IsSmoothDepGlobalPL μTilde fStar L f grad) :
    0 < lMax L := h.lMin_pos.trans_le (lMin_le_lMax L)
theorem IsSmoothDepGlobalPL.coord_pos (h : IsSmoothDepGlobalPL μTilde fStar L f grad)
    (i : Fin d) : 0 < L i := h.lMin_pos.trans_le (lMin_le L i)
theorem IsSmoothDepGlobalPL.le_apply (h : IsSmoothDepGlobalPL μTilde fStar L f grad)
    (x : EuclideanSpace ℝ (Fin d)) : fStar ≤ f x := h.2.2.1 x
theorem IsSmoothDepGlobalPL.sub_nonneg (h : IsSmoothDepGlobalPL μTilde fStar L f grad)
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ f x - fStar := _root_.sub_nonneg.2 (h.le_apply x)
theorem IsSmoothDepGlobalPL.sum_sq_div_sqrt_ge (h : IsSmoothDepGlobalPL μTilde fStar L f grad)
    (x : EuclideanSpace ℝ (Fin d)) :
    Real.sqrt (2 * μTilde) * (f x - fStar) ≤
      ∑ i : Fin d, (grad x i) ^ 2 / Real.sqrt (2 * L i) := h.2.2.2 x

end IsSmoothDepGlobalPLAPI

/-- Corollary `cor1-jan20`: per-coordinate `L`-smoothness and smoothness-dependent
`μTilde`-global-PL imply standard `lMax L`-smoothness and `√(μTilde * lMin L)`-PL. -/
theorem cor1_jan20 {d : ℕ} [NeZero d] {μTilde fStar : ℝ} {L : Fin d → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hsm : IsPerCoordSmooth L f grad) (hpl : IsSmoothDepGlobalPL μTilde fStar L f grad) :
    TauCeti.HasLipschitzGrad (lMax L) f grad ∧
      TauCeti.IsPolyakLojasiewicz (Real.sqrt (μTilde * lMin L)) fStar f grad := by
  refine ⟨⟨hpl.lMax_pos.le, hsm.hasFDerivAt, fun x y ↦ ?_⟩,
    ⟨Real.sqrt_pos.mpr (mul_pos hpl.pos hpl.lMin_pos), fun x ↦ ⟨hpl.le_apply x, ?_⟩⟩⟩
  · have hsq : ‖grad x - grad y‖ ^ 2 ≤ (lMax L * ‖x - y‖) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hcoord : |grad x i - grad y i| ≤ lMax L * |x i - y i| := by
        rw [abs_sub_comm (grad x i), abs_sub_comm (x i)]
        exact (hsm.coord_lipschitz x y i).trans
          (mul_le_mul_of_nonneg_right (le_lMax L i) (abs_nonneg _))
      simpa only [Real.norm_eq_abs, mul_pow, PiLp.sub_apply] using
        pow_le_pow_left₀ (abs_nonneg _) hcoord 2
    exact le_of_sq_le_sq hsq (mul_nonneg hpl.lMax_pos.le (norm_nonneg _))
  · have hsqrt_pos : 0 < Real.sqrt (2 * lMin L) :=
      Real.sqrt_pos.mpr (mul_pos two_pos hpl.lMin_pos)
    have hsum : ∑ i : Fin d, (grad x i) ^ 2 / Real.sqrt (2 * L i) ≤
        ‖grad x‖ ^ 2 / Real.sqrt (2 * lMin L) := by
      rw [PiLp.norm_sq_eq_of_L2, Finset.sum_div]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simpa only [Real.norm_eq_abs, sq_abs] using div_le_div_of_nonneg_left (sq_nonneg (grad x i))
        hsqrt_pos (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (lMin_le L i) two_pos.le))
    have hmul : Real.sqrt (2 * μTilde) * Real.sqrt (2 * lMin L) * (f x - fStar) ≤
        ‖grad x‖ ^ 2 := by
      have hle := (le_div_iff₀ hsqrt_pos).mp ((hpl.sum_sq_div_sqrt_ge x).trans hsum)
      rwa [mul_assoc, mul_comm (f x - fStar), ← mul_assoc] at hle
    have hcoef : Real.sqrt (2 * μTilde) * Real.sqrt (2 * lMin L) =
        2 * Real.sqrt (μTilde * lMin L) := by
      rw [← Real.sqrt_mul (mul_pos two_pos hpl.pos).le,
        show 2 * μTilde * (2 * lMin L) = 2 ^ 2 * (μTilde * lMin L) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq two_pos.le]
    rwa [hcoef] at hmul

/-- Gradient descent rate implied by `cor1_jan20` (`rmk8-jan20`): iteration complexity scales as
`L_max / √(μ̃ * L_min) = √(L_max / μ̃) * √(L_max / L_min)`. -/
theorem rmk8_jan20_gd_rate {d : ℕ} [NeZero d] {μTilde fStar ε : ℝ} {L : Fin d → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x0 : EuclideanSpace ℝ (Fin d)}
    (hsm : IsPerCoordSmooth L f grad) (hpl : IsSmoothDepGlobalPL μTilde fStar L f grad)
    (hε : 0 < ε) :
    let Khat : ℕ :=
      Nat.ceil ((lMax L / Real.sqrt (μTilde * lMin L)) * max 0 (Real.log ((f x0 - fStar) / ε)))
    f (gdIter grad (1 / lMax L) x0 Khat) - fStar ≤ ε ∧
      (Khat : ℝ) ≤
        Real.sqrt (lMax L / μTilde) * Real.sqrt (lMax L / lMin L) *
          max 0 (Real.log ((f x0 - fStar) / ε)) + 1 := by
  obtain ⟨hsmooth, hpl_std⟩ := cor1_jan20 hsm hpl
  have hgd := thm_gd_plc hpl.lMax_pos hsmooth hpl_std hε (x0 := x0)
  have hkap : lMax L / Real.sqrt (μTilde * lMin L) =
      Real.sqrt (lMax L / μTilde) * Real.sqrt (lMax L / lMin L) := by
    rw [Real.sqrt_mul hpl.pos.le, Real.sqrt_div hpl.lMax_pos.le, Real.sqrt_div hpl.lMax_pos.le,
      ← mul_div_mul_comm, ← Real.sqrt_mul hpl.lMax_pos.le, Real.sqrt_mul_self hpl.lMax_pos.le]
  simpa only [hkap] using hgd

/-- Per-coordinate PL-like condition at initialization (`lower-bound`):
`0 < μ0 i ≤ L i`, `L i / μ0 i ≤ kappaMax0`, and `2 * μ0 i * (f x0 - fStar) ≤ (grad x0 i)^2`. -/
def PerCoordPLInit {d : ℕ} (μ0 : Fin d → ℝ) (kappaMax0 fStar : ℝ) (L : Fin d → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x0 : EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ i, 0 < μ0 i ∧ μ0 i ≤ L i ∧ L i / μ0 i ≤ kappaMax0) ∧
    ∀ i, 2 * μ0 i * (f x0 - fStar) ≤ (grad x0 i) ^ 2

/-- Defining formula for `PerCoordPLInit`. -/
theorem perCoordPLInit_def {d : ℕ} (μ0 : Fin d → ℝ) (kappaMax0 fStar : ℝ) (L : Fin d → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x0 : EuclideanSpace ℝ (Fin d)) :
    PerCoordPLInit μ0 kappaMax0 fStar L f grad x0 =
      ((∀ i, 0 < μ0 i ∧ μ0 i ≤ L i ∧ L i / μ0 i ≤ kappaMax0) ∧
        ∀ i, 2 * μ0 i * (f x0 - fStar) ≤ (grad x0 i) ^ 2) := rfl

/-- Characterization of `PerCoordPLInit`. -/
@[simp, grind =]
theorem perCoordPLInit_iff {d : ℕ} {μ0 : Fin d → ℝ} {kappaMax0 fStar : ℝ} {L : Fin d → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x0 : EuclideanSpace ℝ (Fin d)} :
    PerCoordPLInit μ0 kappaMax0 fStar L f grad x0 ↔
      (∀ i, 0 < μ0 i ∧ μ0 i ≤ L i ∧ L i / μ0 i ≤ kappaMax0) ∧
        ∀ i, 2 * μ0 i * (f x0 - fStar) ≤ (grad x0 i) ^ 2 := Iff.rfl

section PerCoordPLInitAPI

variable {d : ℕ} {μ0 : Fin d → ℝ} {kappaMax0 fStar : ℝ} {L : Fin d → ℝ}
  {f : EuclideanSpace ℝ (Fin d) → ℝ}
  {grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {x0 : EuclideanSpace ℝ (Fin d)}

theorem PerCoordPLInit.pos (h : PerCoordPLInit μ0 kappaMax0 fStar L f grad x0) (i : Fin d) :
    0 < μ0 i := (h.1 i).1
theorem PerCoordPLInit.le_coord (h : PerCoordPLInit μ0 kappaMax0 fStar L f grad x0) (i : Fin d) :
    μ0 i ≤ L i := (h.1 i).2.1
theorem PerCoordPLInit.div_le (h : PerCoordPLInit μ0 kappaMax0 fStar L f grad x0) (i : Fin d) :
    L i / μ0 i ≤ kappaMax0 := (h.1 i).2.2
theorem PerCoordPLInit.grad_sq_ge (h : PerCoordPLInit μ0 kappaMax0 fStar L f grad x0) (i : Fin d) :
    2 * μ0 i * (f x0 - fStar) ≤ (grad x0 i) ^ 2 := h.2 i
theorem PerCoordPLInit.one_le_kappaMax0 [NeZero d]
    (h : PerCoordPLInit μ0 kappaMax0 fStar L f grad x0) : 1 ≤ kappaMax0 :=
  ((one_le_div (h.pos 0)).mpr (h.le_coord 0)).trans (h.div_le 0)

end PerCoordPLInitAPI

end PerCoordSmoothAndPL

/-! ### Per-coordinate descent and self-bounding gradient lemmas (`lem11-jan18`, `lem12-jan18`) -/

section PerCoordDescent

/-- Per-coordinate descent lemma (`lem11-jan18`): for any `{L_i}`-smooth function `f`,
`f y ≤ f x + ⟪grad x, y - x⟫ + (1 / 2) * ∑ i, L i * (y i - x i) ^ 2`. -/
theorem lem11_jan18 {d : ℕ} {L : Fin d → ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hsm : IsPerCoordSmooth L f grad) (x y : EuclideanSpace ℝ (Fin d)) :
    f y ≤ f x + ⟪grad x, y - x⟫ + (1 / 2 : ℝ) * ∑ i : Fin d, L i * (y i - x i) ^ 2 := by
  set v : EuclideanSpace ℝ (Fin d) := y - x
  set S : ℝ := ∑ i : Fin d, L i * (v i) ^ 2
  set ψ : ℝ → ℝ := fun τ ↦ f (x + τ • v) - f x - τ * ⟪grad x, v⟫ - (τ ^ 2 / 2) * S
  have hderiv : ∀ τ : ℝ, HasDerivAt ψ (⟪grad (x + τ • v), v⟫ - ⟪grad x, v⟫ - τ * S) τ := by
    intro τ
    have hpath : HasDerivAt (fun t : ℝ ↦ x + t • v) v τ := by
      simpa only [one_smul] using ((hasDerivAt_id' τ).smul_const v).const_add x
    have hf : HasDerivAt (fun t : ℝ ↦ f (x + t • v)) ⟪grad (x + τ • v), v⟫ τ := by
      simpa only [Function.comp_def, innerSL_apply_apply] using
        (hsm.hasFDerivAt (x + τ • v)).comp_hasDerivAt τ hpath
    have hlin : HasDerivAt (fun t : ℝ ↦ t * ⟪grad x, v⟫) ⟪grad x, v⟫ τ := by
      simpa only [one_mul] using (hasDerivAt_id' τ).mul_const ⟪grad x, v⟫
    have hquad : HasDerivAt (fun t : ℝ ↦ (t ^ 2 / 2) * S) (τ * S) τ := by
      have hp := ((hasDerivAt_pow 2 τ).div_const 2).mul_const S
      convert hp using 1; ring
    exact ((hf.sub_const (f x)).sub hlin).sub hquad
  have hnonpos : ∀ τ ∈ interior (Set.Icc (0 : ℝ) 1),
      ⟪grad (x + τ • v), v⟫ - ⟪grad x, v⟫ - τ * S ≤ 0 := by
    intro τ hτ
    have hτ_nn : 0 ≤ τ := (interior_subset hτ).1
    have hsub : ⟪grad (x + τ • v), v⟫ - ⟪grad x, v⟫ = ⟪grad (x + τ • v) - grad x, v⟫ :=
      (inner_sub_left _ _ _).symm
    rw [hsub, PiLp.inner_apply]
    have hsum : ∑ i : Fin d, ⟪(grad (x + τ • v) - grad x) i, v i⟫ ≤ τ * S := by
      rw [show τ * S = ∑ i : Fin d, τ * (L i * (v i) ^ 2) by simp [S, Finset.mul_sum]]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hlip := hsm.coord_lipschitz x (x + τ • v) i
      have hdx : (x + τ • v) i - x i = τ * v i := by simp
      rw [hdx, abs_mul, abs_of_nonneg hτ_nn] at hlip
      have hterm : ⟪(grad (x + τ • v) - grad x) i, v i⟫ ≤
          |grad (x + τ • v) i - grad x i| * |v i| := by
        simpa [RCLike.inner_apply, conj_trivial, mul_comm, ← abs_mul] using
          le_abs_self ((grad (x + τ • v) i - grad x i) * v i)
      calc
        ⟪(grad (x + τ • v) - grad x) i, v i⟫ ≤ |grad (x + τ • v) i - grad x i| * |v i| := hterm
        _ ≤ (L i * (τ * |v i|)) * |v i| := mul_le_mul_of_nonneg_right hlip (abs_nonneg _)
        _ = τ * (L i * (v i) ^ 2) := by rw [← sq_abs (v i)]; ring
    linarith only [hsum]
  have hanti : AntitoneOn ψ (Set.Icc (0 : ℝ) 1) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
      (fun τ _ ↦ (hderiv τ).continuousAt.continuousWithinAt)
      (fun τ _ ↦ (hderiv τ).hasDerivWithinAt) hnonpos
  have hle := hanti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have h0 : ψ 0 = 0 := by simp [ψ]
  have h1 : ψ 1 = f y - f x - ⟪grad x, v⟫ - (1 / 2 : ℝ) * S := by simp [ψ, v]
  dsimp only [v, S] at h1
  simp only [PiLp.sub_apply] at h1
  linarith only [hle, h0, h1]

/-- Self-bounding gradient along the `i`-th coordinate line (`lem12-jan18`, part 1). -/
theorem lem12_jan18_line {d : ℕ} {L : Fin d → ℝ} {fStar : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hsm : IsPerCoordSmooth L f grad) (hfStar : ∀ z, fStar ≤ f z)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    BddBelow (Set.range fun h : ℝ ↦ f (x + h • EuclideanSpace.single i 1)) ∧
      (grad x i) ^ 2 ≤
        2 * L i * (f x - sInf (Set.range fun h : ℝ ↦ f (x + h • EuclideanSpace.single i 1))) := by
  have hbdd : BddBelow (Set.range fun h : ℝ ↦ f (x + h • EuclideanSpace.single i 1)) :=
    ⟨fStar, fun _ ⟨_, hr⟩ ↦ hr ▸ hfStar _⟩
  refine ⟨hbdd, ?_⟩
  have hstep : ∀ h : ℝ,
      f (x + h • EuclideanSpace.single i 1) ≤ f x + h * grad x i + (1 / 2 : ℝ) * (L i * h ^ 2) :=
    fun h ↦ by
      set y : EuclideanSpace ℝ (Fin d) := x + h • EuclideanSpace.single i 1
      have hdesc := lem11_jan18 hsm x y
      have hsub : y - x = h • EuclideanSpace.single i 1 := add_sub_cancel_left x _
      have hsingle : ∀ j : Fin d, (EuclideanSpace.single i (1 : ℝ)) j = if j = i then 1 else 0 :=
        fun j ↦ by
          change (PiLp.single 2 i (1 : ℝ) : EuclideanSpace ℝ (Fin d)).ofLp j = _
          rw [PiLp.single_apply, eq_comm]
      have hinner : ⟪grad x, y - x⟫ = h * grad x i := by
        rw [hsub, real_inner_smul_right, PiLp.inner_apply]
        simp [RCLike.inner_apply, conj_trivial]
      have hsum : ∑ j : Fin d, L j * (y j - x j) ^ 2 = L i * h ^ 2 := by
        have hcoord : ∀ j : Fin d, L j * (y j - x j) ^ 2 =
            if j = i then L i * h ^ 2 else 0 := fun j ↦ by
          have hj : y j - x j = h * (EuclideanSpace.single i (1 : ℝ)) j :=
            congr_fun (congrArg WithLp.ofLp hsub) j
          rw [hj, hsingle j]
          by_cases hji : j = i <;> simp [hji]
        simp [hcoord]
      rwa [hinner, hsum] at hdesc
  rcases (hsm.nonneg i).eq_or_lt with hL0 | hLi
  · have hg0 : grad x i = 0 := by
      by_contra hg_ne
      set h0 : ℝ := -(f x - fStar + 1) / grad x i
      have hlow := hfStar (x + h0 • EuclideanSpace.single i 1)
      have hup := hstep h0
      rw [← hL0, zero_mul, mul_zero, add_zero,
        show h0 * grad x i = -(f x - fStar + 1) by dsimp only [h0]; field_simp [hg_ne]] at hup
      linarith only [hlow, hup]
    rw [hg0, ← hL0]; norm_num
  · set h0 : ℝ := -(grad x i) / L i
    have hdesc := hstep h0
    rw [add_assoc, show h0 * grad x i + (1 / 2 : ℝ) * (L i * h0 ^ 2) =
      -((grad x i) ^ 2 / (2 * L i)) by dsimp only [h0]; field_simp [hLi.ne']; ring] at hdesc
    have hsInf : sInf (Set.range fun h : ℝ ↦ f (x + h • EuclideanSpace.single i 1)) ≤
        f (x + h0 • EuclideanSpace.single i 1) := csInf_le hbdd ⟨h0, rfl⟩
    rw [mul_comm (2 * L i)]
    exact (div_le_iff₀ (mul_pos two_pos hLi)).mp (by linarith only [hdesc, hsInf])

/-- Global coordinatewise self-bounding gradient inequality (`lem12-jan18`, part 2):
`(grad x i)^2 ≤ 2 * L i * (f x - fStar)`. -/
theorem lem12_jan18 {d : ℕ} {L : Fin d → ℝ} {fStar : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hsm : IsPerCoordSmooth L f grad) (hfStar : ∀ z, fStar ≤ f z)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (grad x i) ^ 2 ≤ 2 * L i * (f x - fStar) := by
  have hline := (lem12_jan18_line hsm hfStar x i).2
  have hle : fStar ≤ sInf (Set.range fun h : ℝ ↦ f (x + h • EuclideanSpace.single i 1)) :=
    le_csInf (Set.range_nonempty _) fun _ ⟨_, hr⟩ ↦ hr ▸ hfStar _
  exact hline.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left hle (f x))
    (mul_nonneg two_pos.le (hsm.nonneg i)))

end PerCoordDescent

end Papers.arxiv_2402_07114
