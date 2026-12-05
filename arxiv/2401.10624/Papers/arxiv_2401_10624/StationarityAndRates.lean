module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yassine Nabou, Francois Glineur, Ion
   Necoara, "Proximal gradient methods with inexact oracle of degree q for composite
   optimization", arXiv:2401.10624, https://arxiv.org/abs/2401.10624. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yassine Nabou, François Glineur, and Ion Necoara,
"Proximal gradient methods with inexact oracle of degree q for composite optimization",
arXiv:2401.10624 (arXiv:2401.10624v1), https://arxiv.org/abs/2401.10624 (Optimization Letters,
2024). Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2401_10624/README.md.
-/

public import Papers.arxiv_2401_10624.Examples
public import Papers.arxiv_2401_10624.NonconvexConvergence
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Stationarity Bounds, Hölder Optimal-`δ` Rates, and Section 5 Image-Restoration Model

Rate comparisons for approximate-gradient oracles (`q = 1` vs. `q = 0` on bounded-diameter
domains), optimal-`δ` nonconvex convergence rates for Hölder-continuous gradients, approximate
stationarity bounds for I-PGM iterates in the limiting subdifferential, and smoothness properties
of the Section 5 nonconvex image-restoration objective.

## Main declarations

* **Approximate-gradient degree `q = 1` vs. `q = 0` rate comparison**:
  `Papers.arxiv_2401_10624.minIpgmGradMappingSq_le_approx_grad_degree_one`,
  `Papers.arxiv_2401_10624.minIpgmGradMappingSq_le_approx_grad_degree_zero_diam`.
* **Hölder gradient optimal-`δ` convergence rate**:
  `Papers.arxiv_2401_10624.minIpgmGradMappingSq_le_holder_opt_delta`.
* **Approximate stationarity of I-PGM iterates**:
  `Papers.arxiv_2401_10624.infDist_zero_innerLimitingSubdiff_le_of_approx_grad`,
  `Papers.arxiv_2401_10624.infDist_zero_innerLimitingSubdiff_le_of_holder_frechet`,
  `Papers.arxiv_2401_10624.infDist_zero_innerLimitingSubdiff_le_of_holder_univ`.
* **Section 5 nonconvex image-restoration model**:
  `Papers.arxiv_2401_10624.imageRestorationLogObj`,
  `Papers.arxiv_2401_10624.imageRestorationLogObj_def`,
  `Papers.arxiv_2401_10624.imageRestorationLogGrad`,
  `Papers.arxiv_2401_10624.imageRestorationLogGrad_def`,
  `Papers.arxiv_2401_10624.hasFDerivAt_imageRestorationLogObj`,
  `Papers.arxiv_2401_10624.norm_imageRestorationLogGrad_sub_le`,
  `Papers.arxiv_2401_10624.isInexactOracleOfDegree_imageRestorationLogObj`.

## Source correspondence

Read against `sn-article.tex` (`arXiv:2401.10624v1`):

* Section 4.1, Remark 4 (lines 480–490):
  `Papers.arxiv_2401_10624.minIpgmGradMappingSq_le_approx_grad_degree_one` and
  `Papers.arxiv_2401_10624.minIpgmGradMappingSq_le_approx_grad_degree_zero_diam`.
* Section 4.1, Hölder gradient optimal-`δ` derivation and Remark 6 (lines 530–554):
  `Papers.arxiv_2401_10624.minIpgmGradMappingSq_le_holder_opt_delta`.
* Section 4.1, Theorem 3 (lines 563–588):
  `Papers.arxiv_2401_10624.infDist_zero_innerLimitingSubdiff_le_of_approx_grad`,
  `Papers.arxiv_2401_10624.infDist_zero_innerLimitingSubdiff_le_of_holder_frechet`, and
  `Papers.arxiv_2401_10624.infDist_zero_innerLimitingSubdiff_le_of_holder_univ`.
* Section 5, `\label{eq:prb_sm2}` (lines 736–748):
  `Papers.arxiv_2401_10624.imageRestorationLogObj`,
  `Papers.arxiv_2401_10624.imageRestorationLogGrad`,
  `Papers.arxiv_2401_10624.hasFDerivAt_imageRestorationLogObj`,
  `Papers.arxiv_2401_10624.norm_imageRestorationLogGrad_sub_le`, and
  `Papers.arxiv_2401_10624.isInexactOracleOfDegree_imageRestorationLogObj`.

## Formalization Notes

* In Section 4.1, Remark 4 (lines 481–484), using diameter `D` (`‖x - y‖ ≤ D`) gives degree-`0`
  accuracy `δ = Δ D` and leading coefficient `2 L_F Δ_0 / (k + 1) + 2 L_F Δ D`, rather than
  `4 L_F Δ_0 / (k + 1) + 4 D L_F Δ` (the factor `2` in `2 D Δ` corresponds to radius `R` with
  `D = 2 R`, and `2(q + 1) = 2` at `q = 0`).
* In Section 4.1 (lines 548–549), substituting `δ = C_3 (k + 1)^(-(1 + ν - q)/(1 + ν))` into
  `C_1 / (k + 1) * δ^(-(1 - ν)/(1 + ν - q)) + C_2 * δ^(2 ν / (1 + ν - q))` yields the numerator
  `C_1 C_3^(-(1 - ν)/(1 + ν - q)) + C_2 C_3^(2 ν / (1 + ν - q))` rather than `C_3 (C_1 + C_2)`
  (where the exponents on `C_3` were dropped in line 548).
* In Section 5 (line 743), the gradient Lipschitz constant of
  `F(x) = ∑_{i=1}^N log((a_i^T x - b_i)^2 + 1)` is `2 ∑_{i=1}^N ‖a_i‖^2` rather than
  `∑_{i=1}^N ‖a_i‖^2` (since `(d/dt) log(t^2 + 1) = 2 t / (t^2 + 1)` has second derivative
  `2 (1 - t^2) / (t^2 + 1)^2` equal to `2` at `t = 0`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2401_10624

open Filter Set Topology Optimization
open scoped NNReal InnerProductSpace

/-! ### Effective-domain convexity helper -/

section DomainConvex

variable {H : Type*} [AddCommMonoid H] [Module ℝ H]

private lemma convex_dom_of_convex_epigraph {h : H → EReal}
    (hh : TauCeti.IsProper h) (hconv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2}) :
    Convex ℝ {x : H | h x ≠ ⊤} := by
  intro x hx y hy a b ha hb hab
  have hxe : h x ≤ ((h x).toReal : EReal) := le_of_eq (EReal.coe_toReal hx (hh.ne_bot x)).symm
  have hye : h y ≤ ((h y).toReal : EReal) := le_of_eq (EReal.coe_toReal hy (hh.ne_bot y)).symm
  have hmem := hconv (x := (x, (h x).toReal)) (y := (y, (h y).toReal)) hxe hye ha hb hab
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mem_ofPred_eq] at hmem
  intro htop
  rw [htop] at hmem
  exact EReal.coe_ne_top _ (top_unique hmem)

end DomainConvex

/-! ### Remark 4: Approximate-gradient degree `q = 1` vs. `q = 0` rate comparison -/

section ApproxGradRates

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Degree `q = 1` convergence rate for approximate gradients (Remark 4):** if `F` has
`L_F`-Lipschitz Fréchet gradient `gradF` (`0 < L_F`), `h` is proper lower semicontinuous convex,
`h x₀ ≠ ⊤`, `f_inf` bounds `compositeObj F h` below on `{x | h x ≠ ⊤}`, `0 ≤ Δ`, and
`‖gradF x - g j x‖ ≤ Δ` for all `j` and `x` with `h x ≠ ⊤`, then with constant stepsize
`α = 1 / (2 * L_F)`,
`minIpgmGradMappingSq g h α x₀ k ≤ 4 * L_F * (compositeObj F h x₀ - f_inf) / (k + 1) + 2 * Δ ^ 2`.
-/
theorem minIpgmGradMappingSq_le_approx_grad_degree_one
    {F : H → ℝ} {gradF : H → H} {g : ℕ → H → H} {h : H → EReal} {L_F Δ f_inf : ℝ} {x₀ : H}
    (hh : TauCeti.IsProper h) (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2}) (hx₀ : h x₀ ≠ ⊤)
    (hinf : ∀ x, h x ≠ ⊤ → f_inf ≤ TauCeti.compositeObj F h x)
    (hL : 0 < L_F) (hΔ : 0 ≤ Δ)
    (hderiv : ∀ z : H, HasFDerivAt F (innerSL ℝ (gradF z)) z)
    (hlip : ∀ x y : H, ‖gradF x - gradF y‖ ≤ L_F * ‖x - y‖)
    (happrox : ∀ j, ∀ x, h x ≠ ⊤ → ‖gradF x - g j x‖ ≤ Δ) (k : ℕ) :
    let α : ℕ → ℝ := fun _ ↦ 1 / (2 * L_F)
    minIpgmGradMappingSq g h α x₀ k ≤
      4 * L_F * (TauCeti.compositeObj F h x₀ - f_inf) / ((k : ℝ) + 1) + 2 * Δ ^ 2 := by
  intro α
  have hdom : Convex ℝ {x : H | h x ≠ ⊤} := convex_dom_of_convex_epigraph hh hconv
  have horacle : ∀ j : ℕ, IsInexactOracleOfDegree F {x | h x ≠ ⊤} Δ L_F 1 (g j) := fun j ↦
    isInexactOracleOfDegree_of_approx_grad hdom hL.le hΔ
      (fun x _ ↦ hderiv x) (fun x _ y _ ↦ hlip x y) (fun x hx ↦ happrox j x hx)
  have hbase := minIpgmGradMappingSq_le_const_step_rho_eq_L
    hh hlsc hconv hx₀ hinf hL hΔ horacle k
  have hα_eq : (fun _ : ℕ ↦ 1 / (L_F + 1 * L_F)) = α :=
    funext fun _ ↦ by dsimp [α]; ring
  rw [hα_eq] at hbase
  refine hbase.trans_eq ?_
  have hpow0 : L_F ^ ((2 - 2 * (1 : ℝ)) / (2 - 1)) = 1 := by
    rw [show (2 - 2 * (1 : ℝ)) / (2 - 1) = 0 by norm_num, Real.rpow_zero]
  have hpow2 : Δ ^ ((2 : ℝ) / (2 - 1)) = Δ ^ 2 := by
    rw [show (2 : ℝ) / (2 - 1) = (2 : ℕ) by norm_num, Real.rpow_natCast]
  rw [hpow0, hpow2]
  ring

/-- **Degree `q = 0` bounded-diameter convergence rate for approximate gradients (Remark 4):**
under the same hypotheses as `minIpgmGradMappingSq_le_approx_grad_degree_one` together with `0 ≤ D`
and `‖x - y‖ ≤ D` on `{x | h x ≠ ⊤}`, viewing `g j` as a `(Δ * D, L_F)`-oracle of degree `0` via
`IsInexactOracleOfDegree.of_degree_one_on_diam_le` with stepsize `α = 1 / L_F` gives
`minIpgmGradMappingSq g h α x₀ k ≤
  2 * L_F * (compositeObj F h x₀ - f_inf) / (k + 1) + 2 * L_F * Δ * D`. -/
theorem minIpgmGradMappingSq_le_approx_grad_degree_zero_diam
    {F : H → ℝ} {gradF : H → H} {g : ℕ → H → H} {h : H → EReal} {L_F Δ D f_inf : ℝ} {x₀ : H}
    (hh : TauCeti.IsProper h) (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2}) (hx₀ : h x₀ ≠ ⊤)
    (hinf : ∀ x, h x ≠ ⊤ → f_inf ≤ TauCeti.compositeObj F h x)
    (hL : 0 < L_F) (hΔ : 0 ≤ Δ) (hD : 0 ≤ D)
    (hderiv : ∀ z : H, HasFDerivAt F (innerSL ℝ (gradF z)) z)
    (hlip : ∀ x y : H, ‖gradF x - gradF y‖ ≤ L_F * ‖x - y‖)
    (happrox : ∀ j, ∀ x, h x ≠ ⊤ → ‖gradF x - g j x‖ ≤ Δ)
    (hdiam : ∀ x y, h x ≠ ⊤ → h y ≠ ⊤ → ‖x - y‖ ≤ D) (k : ℕ) :
    let α : ℕ → ℝ := fun _ ↦ 1 / L_F
    minIpgmGradMappingSq g h α x₀ k ≤
      2 * L_F * (TauCeti.compositeObj F h x₀ - f_inf) / ((k : ℝ) + 1) + 2 * L_F * Δ * D := by
  intro α
  have hdom : Convex ℝ {x : H | h x ≠ ⊤} := convex_dom_of_convex_epigraph hh hconv
  have horacle1 : ∀ j : ℕ, IsInexactOracleOfDegree F {x | h x ≠ ⊤} Δ L_F 1 (g j) := fun j ↦
    isInexactOracleOfDegree_of_approx_grad hdom hL.le hΔ
      (fun x _ ↦ hderiv x) (fun x _ y _ ↦ hlip x y) (fun x hx ↦ happrox j x hx)
  have horacle0 : ∀ j : ℕ, IsInexactOracleOfDegree F {x | h x ≠ ⊤} (Δ * D) L_F 0 (g j) := fun j ↦ by
    have h0 := (horacle1 j).of_degree_one_on_diam_le hD
      (fun x hx y hy ↦ hdiam x y hx hy) le_rfl zero_le_one
    rwa [sub_zero, Real.rpow_one] at h0
  have hbase := minIpgmGradMappingSq_le_const_step_rho_eq_L
    hh hlsc hconv hx₀ hinf hL (mul_nonneg hΔ hD) horacle0 k
  have hα_eq : (fun _ : ℕ ↦ 1 / (L_F + 0 * L_F)) = α :=
    funext fun _ ↦ by dsimp [α]; ring
  rw [hα_eq] at hbase
  refine hbase.trans_eq ?_
  have hpow1 : L_F ^ ((2 - 2 * (0 : ℝ)) / (2 - 0)) = L_F := by
    rw [show (2 - 2 * (0 : ℝ)) / (2 - 0) = 1 by norm_num, Real.rpow_one]
  have hpow2 : (Δ * D) ^ ((2 : ℝ) / (2 - 0)) = Δ * D := by
    rw [show (2 : ℝ) / (2 - 0) = 1 by norm_num, Real.rpow_one]
  rw [hpow1, hpow2]
  ring

end ApproxGradRates

/-! ### Hölder gradient nonconvex optimal-`δ` convergence rate (Remark 6) -/

section HolderOptDelta

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Nonconvex I-PGM convergence rate with optimal Hölder accuracy `δ` (`O(k^(-2 ν / (1 + ν)))`,
Remark 6):** for `HasHolderGradOn ν H_ν F gradF Set.univ` with `0 < ν ≤ 1`, `0 < H_ν`,
`0 ≤ q < 1 + ν`, `0 < C₃`, and `0 < Δ₀ := compositeObj F h x₀ - f_inf`, choosing
`δ = C₃ * (k + 1)^(-(1 + ν - q)/(1 + ν))`, `L = holderOracleLip H_ν ν q δ`, and
`α = 1 / (L + q * L)` yields
`minIpgmGradMappingSq (fun _ ↦ gradF) h α x₀ k ≤
  (C₁ * C₃ ^ (-(1 - ν) / (1 + ν - q)) + C₂ * C₃ ^ (2 * ν / (1 + ν - q))) /
    ((k : ℝ) + 1) ^ (2 * ν / (1 + ν))`. -/
theorem minIpgmGradMappingSq_le_holder_opt_delta
    {F : H → ℝ} {gradF : H → H} {h : H → EReal} {H_ν ν q C₃ f_inf : ℝ} {x₀ : H}
    (hh : TauCeti.IsProper h) (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2}) (hx₀ : h x₀ ≠ ⊤)
    (hinf : ∀ x, h x ≠ ⊤ → f_inf ≤ TauCeti.compositeObj F h x)
    (hhg : HasHolderGradOn ν H_ν F gradF Set.univ)
    (hν0 : 0 < ν) (hν1 : ν ≤ 1) (hH : 0 < H_ν) (hq0 : 0 ≤ q) (hq : q < 1 + ν)
    (hC₃ : 0 < C₃) (hΔ : 0 < TauCeti.compositeObj F h x₀ - f_inf) (k : ℕ) :
    let Δ₀ : ℝ := TauCeti.compositeObj F h x₀ - f_inf
    let δ : ℝ := C₃ * ((k : ℝ) + 1) ^ (-(1 + ν - q) / (1 + ν))
    let L : ℝ := holderOracleLip H_ν ν q δ
    let α : ℕ → ℝ := fun _ ↦ 1 / (L + q * L)
    let C_H : ℝ := (2 * (1 + ν - q) / (2 - q)) * (H_ν / (1 + ν)) ^ ((2 - q) / (1 + ν - q)) *
      ((1 - ν) / (2 - q)) ^ ((1 - ν) / (1 + ν - q))
    let C₁ : ℝ := 2 * (q + 1) * Δ₀ * C_H
    let C₂ : ℝ := (q + 1) * (2 - q) * C_H ^ ((2 - 2 * q) / (2 - q))
    minIpgmGradMappingSq (fun _ ↦ gradF) h α x₀ k ≤
      (C₁ * C₃ ^ (-(1 - ν) / (1 + ν - q)) + C₂ * C₃ ^ (2 * ν / (1 + ν - q))) /
        ((k : ℝ) + 1) ^ (2 * ν / (1 + ν)) := by
  intro Δ₀ δ L α C_H C₁ C₂
  have h1ν : 0 < 1 + ν := by linarith
  have h1νq : 0 < 1 + ν - q := by linarith
  have h2q : 0 < 2 - q := by linarith
  have h1mν : 0 ≤ 1 - ν := by linarith
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hδ_pos : 0 < δ := mul_pos hC₃ (Real.rpow_pos_of_pos hk1 _)
  have hC_H_pos : 0 < C_H := by
    dsimp [C_H]
    rcases hν1.eq_or_lt with rfl | hν_lt
    · rw [sub_self, zero_div, zero_div, Real.rpow_zero, mul_one,
        show (1 : ℝ) + 1 - q = 2 - q by ring, show (1 : ℝ) + 1 = 2 by norm_num,
        div_self h2q.ne', Real.rpow_one]
      have : (2 * (2 - q) / (2 - q)) * (H_ν / 2) = H_ν := by field_simp [h2q.ne']
      linarith
    · have h1mν_pos : 0 < 1 - ν := sub_pos.2 hν_lt
      positivity
  have hL_eq : L = C_H * δ ^ (-(1 - ν) / (1 + ν - q)) := by
    dsimp [L, C_H]
    rw [holderOracleLip_def,
      show (1 - ν) / (δ * (2 - q)) = ((1 - ν) / (2 - q)) * δ⁻¹ by
        rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv]; ring,
      Real.mul_rpow (div_nonneg h1mν h2q.le) (inv_nonneg.2 hδ_pos.le),
      Real.inv_rpow hδ_pos.le, ← Real.rpow_neg hδ_pos.le, neg_div, ← mul_assoc]
  have hL_pos : 0 < L := by
    rw [hL_eq]; exact mul_pos hC_H_pos (Real.rpow_pos_of_pos hδ_pos _)
  have horacle : ∀ j : ℕ, IsInexactOracleOfDegree F {x | h x ≠ ⊤} δ L q gradF := fun _ ↦
    (isInexactOracleOfDegree_of_hasHolderGradOn convex_univ hhg hq0 hq hδ_pos).subset
      (subset_univ _)
  have hbase := minIpgmGradMappingSq_le_const_step_rho_eq_L
    hh hlsc hconv hx₀ hinf hL_pos hδ_pos.le horacle k
  refine hbase.trans_eq ?_
  have hC₁_pos : 0 < C₁ := by dsimp [C₁, Δ₀]; positivity
  set e₁ : ℝ := -(1 - ν) / (1 + ν - q)
  set e₂ : ℝ := 2 * ν / (1 + ν - q)
  set e_k : ℝ := 2 * ν / (1 + ν)
  have hδ_rpow : ∀ p : ℝ, δ ^ p = C₃ ^ p * ((k : ℝ) + 1) ^ ((-(1 + ν - q) / (1 + ν)) * p) :=
    fun p ↦ by
      dsimp [δ]
      rw [Real.mul_rpow hC₃.le (Real.rpow_nonneg hk1.le _), ← Real.rpow_mul hk1.le]
  have hexp1 : (-(1 + ν - q) / (1 + ν)) * e₁ - 1 = -e_k := by
    dsimp [e₁, e_k]; field_simp [h1ν.ne', h1νq.ne']; ring
  have hterm1 : 2 * (q + 1) * L * Δ₀ / ((k : ℝ) + 1) =
      (C₁ * C₃ ^ e₁) / ((k : ℝ) + 1) ^ e_k := by
    rw [hL_eq, hδ_rpow e₁]
    have hk_comb : ((k : ℝ) + 1) ^ ((-(1 + ν - q) / (1 + ν)) * e₁) / ((k : ℝ) + 1) =
        (((k : ℝ) + 1) ^ e_k)⁻¹ := by
      rw [← Real.rpow_neg hk1.le,
        show ((k : ℝ) + 1) ^ ((-(1 + ν - q) / (1 + ν)) * e₁) / ((k : ℝ) + 1) =
          ((k : ℝ) + 1) ^ ((-(1 + ν - q) / (1 + ν)) * e₁) / ((k : ℝ) + 1) ^ (1 : ℝ) by
          rw [Real.rpow_one],
        ← Real.rpow_sub hk1, hexp1]
    calc
      2 * (q + 1) * (C_H * (C₃ ^ e₁ * ((k : ℝ) + 1) ^ ((-(1 + ν - q) / (1 + ν)) * e₁))) *
          Δ₀ / ((k : ℝ) + 1)
        = C₁ * C₃ ^ e₁ *
            (((k : ℝ) + 1) ^ ((-(1 + ν - q) / (1 + ν)) * e₁) / ((k : ℝ) + 1)) := by
          dsimp [C₁]; ring
      _ = C₁ * C₃ ^ e₁ * (((k : ℝ) + 1) ^ e_k)⁻¹ := by rw [hk_comb]
      _ = (C₁ * C₃ ^ e₁) / ((k : ℝ) + 1) ^ e_k := (div_eq_mul_inv _ _).symm
  have hexp_L : e₁ * ((2 - 2 * q) / (2 - q)) + 2 / (2 - q) = e₂ := by
    dsimp [e₁, e₂]; field_simp [h1νq.ne', h2q.ne']; ring
  have hexp2 : (-(1 + ν - q) / (1 + ν)) * e₂ = -e_k := by
    dsimp [e₂, e_k]; field_simp [h1ν.ne', h1νq.ne']
  have hterm2 : (q + 1) * (2 - q) * L ^ ((2 - 2 * q) / (2 - q)) * δ ^ (2 / (2 - q)) =
      (C₂ * C₃ ^ e₂) / ((k : ℝ) + 1) ^ e_k := by
    rw [hL_eq, Real.mul_rpow hC_H_pos.le (Real.rpow_nonneg hδ_pos.le _),
      ← Real.rpow_mul hδ_pos.le]
    have hδ_comb : δ ^ (e₁ * ((2 - 2 * q) / (2 - q))) * δ ^ (2 / (2 - q)) = δ ^ e₂ := by
      rw [← Real.rpow_add hδ_pos, hexp_L]
    calc
      (q + 1) * (2 - q) * (C_H ^ ((2 - 2 * q) / (2 - q)) *
          δ ^ (e₁ * ((2 - 2 * q) / (2 - q)))) * δ ^ (2 / (2 - q))
        = C₂ * (δ ^ (e₁ * ((2 - 2 * q) / (2 - q))) * δ ^ (2 / (2 - q))) := by
          dsimp [C₂]; ring
      _ = C₂ * δ ^ e₂ := by rw [hδ_comb]
      _ = C₂ * (C₃ ^ e₂ * ((k : ℝ) + 1) ^ ((-(1 + ν - q) / (1 + ν)) * e₂)) := by
          rw [hδ_rpow e₂]
      _ = C₂ * C₃ ^ e₂ * (((k : ℝ) + 1) ^ e_k)⁻¹ := by
          rw [hexp2, Real.rpow_neg hk1.le, ← mul_assoc]
      _ = (C₂ * C₃ ^ e₂) / ((k : ℝ) + 1) ^ e_k := (div_eq_mul_inv _ _).symm
  rw [hterm1, hterm2, ← add_div]

end HolderOptDelta

/-! ### Theorem 3: Approximate stationarity of I-PGM iterates -/

section ApproximateStationarity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Approximate stationarity of `x_{k+1}` for smooth objectives with approximate gradients
(Theorem 3, part 1):** if `F` has `L_F`-Lipschitz Fréchet gradient `gradF`, `h` is proper lower
semicontinuous convex, `0 < α k`, and
`‖gradF (ipgmIter g h α x₀ k) - g k (ipgmIter g h α x₀ k)‖ ≤ Δ`, then
`Metric.infDist 0 (innerLimitingSubdiff (erealCompositeObj F h) (ipgmIter g h α x₀ (k + 1))) ≤
  ‖g k (ipgmIter g h α x₀ k) + ipgmSubgrad g h α x₀ k‖ +
    L_F * ‖ipgmIter g h α x₀ (k + 1) - ipgmIter g h α x₀ k‖ + Δ`. -/
theorem infDist_zero_innerLimitingSubdiff_le_of_approx_grad
    {F : H → ℝ} {gradF : H → H} {g : ℕ → H → H} {h : H → EReal} {α : ℕ → ℝ}
    {L_F Δ : ℝ} {x₀ : H} {k : ℕ}
    (hh : TauCeti.IsProper h) (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2}) (hα : 0 < α k)
    (hderiv : ∀ z : H, HasFDerivAt F (innerSL ℝ (gradF z)) z)
    (hlip : ∀ x y : H, ‖gradF x - gradF y‖ ≤ L_F * ‖x - y‖)
    (happrox : ‖gradF (ipgmIter g h α x₀ k) - g k (ipgmIter g h α x₀ k)‖ ≤ Δ) :
    Metric.infDist (0 : H)
        (VariationalAnalysis.innerLimitingSubdiff (TauCeti.erealCompositeObj F h)
          (ipgmIter g h α x₀ (k + 1))) ≤
      ‖g k (ipgmIter g h α x₀ k) + ipgmSubgrad g h α x₀ k‖ +
        L_F * ‖ipgmIter g h α x₀ (k + 1) - ipgmIter g h α x₀ k‖ + Δ := by
  set xk := ipgmIter g h α x₀ k
  set xk1 := ipgmIter g h α x₀ (k + 1)
  set pk1 := ipgmSubgrad g h α x₀ k
  have hmem : gradF xk1 + pk1 ∈
      VariationalAnalysis.innerLimitingSubdiff (TauCeti.erealCompositeObj F h) xk1 :=
    add_mem_innerLimitingSubdiff_erealCompositeObj_of_hasFDerivAt (hderiv xk1)
      (ipgmSubgrad_mem_subdifferential g hh hlsc hconv x₀ hα)
  have hdist : Metric.infDist (0 : H)
      (VariationalAnalysis.innerLimitingSubdiff (TauCeti.erealCompositeObj F h) xk1) ≤
      ‖gradF xk1 + pk1‖ := by
    simpa only [dist_zero_left] using Metric.infDist_le_dist_of_mem (x := (0 : H)) hmem
  have hsplit : gradF xk1 + pk1 =
      (g k xk + pk1) + (gradF xk - g k xk) + (gradF xk1 - gradF xk) := by abel
  have htri : ‖gradF xk1 + pk1‖ ≤
      ‖g k xk + pk1‖ + ‖gradF xk - g k xk‖ + ‖gradF xk1 - gradF xk‖ := by
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
  linarith [hlip xk1 xk]

/-- **Approximate stationarity of `x_{k+1}` via Fréchet subgradients with Hölder continuity
(Theorem 3, part 2):** if `h` is proper lower semicontinuous convex, `0 < α k`,
`g_next ∈ innerFrechetSubdiff (fun w ↦ (F w : EReal)) (ipgmIter g h α x₀ (k + 1))`, and
`‖g_next - g k (ipgmIter g h α x₀ k)‖ ≤
  H_ν * ‖ipgmIter g h α x₀ (k + 1) - ipgmIter g h α x₀ k‖ ^ ν`, then
`Metric.infDist 0 (innerLimitingSubdiff (erealCompositeObj F h) (ipgmIter g h α x₀ (k + 1))) ≤
  ‖g k (ipgmIter g h α x₀ k) + ipgmSubgrad g h α x₀ k‖ +
    H_ν * ‖ipgmIter g h α x₀ (k + 1) - ipgmIter g h α x₀ k‖ ^ ν`. -/
theorem infDist_zero_innerLimitingSubdiff_le_of_holder_frechet
    {F : H → ℝ} {g : ℕ → H → H} {h : H → EReal} {α : ℕ → ℝ}
    {H_ν ν : ℝ} {x₀ : H} {k : ℕ} {g_next : H}
    (hh : TauCeti.IsProper h) (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2}) (hα : 0 < α k)
    (hg_next : g_next ∈ VariationalAnalysis.innerFrechetSubdiff (fun w ↦ (F w : EReal))
      (ipgmIter g h α x₀ (k + 1)))
    (hhold : ‖g_next - g k (ipgmIter g h α x₀ k)‖ ≤
      H_ν * ‖ipgmIter g h α x₀ (k + 1) - ipgmIter g h α x₀ k‖ ^ ν) :
    Metric.infDist (0 : H)
        (VariationalAnalysis.innerLimitingSubdiff (TauCeti.erealCompositeObj F h)
          (ipgmIter g h α x₀ (k + 1))) ≤
      ‖g k (ipgmIter g h α x₀ k) + ipgmSubgrad g h α x₀ k‖ +
        H_ν * ‖ipgmIter g h α x₀ (k + 1) - ipgmIter g h α x₀ k‖ ^ ν := by
  set xk := ipgmIter g h α x₀ k
  set xk1 := ipgmIter g h α x₀ (k + 1)
  set pk1 := ipgmSubgrad g h α x₀ k
  have hmem : g_next + pk1 ∈
      VariationalAnalysis.innerLimitingSubdiff (TauCeti.erealCompositeObj F h) xk1 :=
    add_mem_innerLimitingSubdiff_erealCompositeObj hg_next
      (ipgmSubgrad_mem_subdifferential g hh hlsc hconv x₀ hα)
  have hdist : Metric.infDist (0 : H)
      (VariationalAnalysis.innerLimitingSubdiff (TauCeti.erealCompositeObj F h) xk1) ≤
      ‖g_next + pk1‖ := by
    simpa only [dist_zero_left] using Metric.infDist_le_dist_of_mem (x := (0 : H)) hmem
  have hsplit : g_next + pk1 = (g k xk + pk1) + (g_next - g k xk) := by abel
  have htri : ‖g_next + pk1‖ ≤ ‖g k xk + pk1‖ + ‖g_next - g k xk‖ := by
    rw [hsplit]; exact norm_add_le _ _
  linarith

/-- **Approximate stationarity of `x_{k+1}` under global Hölder limiting subdifferentials
(Theorem 3, finite-dimensional specialization):** on a finite-dimensional real inner product
space `H`, if `F` is locally Lipschitz with `(ν, H_ν)`-Hölder limiting subdifferential on
`Set.univ` (`0 ≤ H_ν`, `0 < ν`), `h` is proper lower semicontinuous convex, `0 < α k`, and
`g k x_k ∈ innerLimitingSubdiff (fun w ↦ (F w : EReal)) x_k`, then
`Metric.infDist 0 (innerLimitingSubdiff (erealCompositeObj F h) x_{k+1}) ≤
  ‖g k x_k + ipgmSubgrad g h α x₀ k‖ + H_ν * ‖x_{k+1} - x_k‖ ^ ν`. -/
theorem infDist_zero_innerLimitingSubdiff_le_of_holder_univ [FiniteDimensional ℝ H]
    {F : H → ℝ} {g₀ : H → H} {g : ℕ → H → H} {h : H → EReal} {α : ℕ → ℝ}
    {H_ν ν : ℝ} {x₀ : H} {k : ℕ}
    (hh : TauCeti.IsProper h) (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2}) (hα : 0 < α k)
    (hFlip : LocallyLipschitz F) (hH : 0 ≤ H_ν) (hν : 0 < ν)
    (hg₀ : ∀ x : H, g₀ x ∈ VariationalAnalysis.innerLimitingSubdiff (fun w ↦ (F w : EReal)) x)
    (hhold : ∀ x y : H,
      ∀ gx ∈ VariationalAnalysis.innerLimitingSubdiff (fun w ↦ (F w : EReal)) x,
      ∀ gy ∈ VariationalAnalysis.innerLimitingSubdiff (fun w ↦ (F w : EReal)) y,
      ‖gx - gy‖ ≤ H_ν * ‖y - x‖ ^ ν)
    (hg_step : g k (ipgmIter g h α x₀ k) ∈
      VariationalAnalysis.innerLimitingSubdiff (fun w ↦ (F w : EReal)) (ipgmIter g h α x₀ k)) :
    Metric.infDist (0 : H)
        (VariationalAnalysis.innerLimitingSubdiff (TauCeti.erealCompositeObj F h)
          (ipgmIter g h α x₀ (k + 1))) ≤
      ‖g k (ipgmIter g h α x₀ k) + ipgmSubgrad g h α x₀ k‖ +
        H_ν * ‖ipgmIter g h α x₀ (k + 1) - ipgmIter g h α x₀ k‖ ^ ν := by
  set xk := ipgmIter g h α x₀ k
  set xk1 := ipgmIter g h α x₀ (k + 1)
  set pk1 := ipgmSubgrad g h α x₀ k
  have hderiv : HasFDerivAt F (innerSL ℝ (g₀ xk1)) xk1 :=
    hasFDerivAt_of_holder_innerLimitingSubdiff_univ hFlip hH hν hg₀ hhold xk1
  have hmem : g₀ xk1 + pk1 ∈
      VariationalAnalysis.innerLimitingSubdiff (TauCeti.erealCompositeObj F h) xk1 :=
    add_mem_innerLimitingSubdiff_erealCompositeObj_of_hasFDerivAt hderiv
      (ipgmSubgrad_mem_subdifferential g hh hlsc hconv x₀ hα)
  have hdist : Metric.infDist (0 : H)
      (VariationalAnalysis.innerLimitingSubdiff (TauCeti.erealCompositeObj F h) xk1) ≤
      ‖g₀ xk1 + pk1‖ := by
    simpa only [dist_zero_left] using Metric.infDist_le_dist_of_mem (x := (0 : H)) hmem
  have hsplit : g₀ xk1 + pk1 = (g k xk + pk1) + (g₀ xk1 - g k xk) := by abel
  have htri : ‖g₀ xk1 + pk1‖ ≤ ‖g k xk + pk1‖ + ‖g₀ xk1 - g k xk‖ := by
    rw [hsplit]; exact norm_add_le _ _
  have hdiff : ‖g₀ xk1 - g k xk‖ ≤ H_ν * ‖xk1 - xk‖ ^ ν := by
    rw [norm_sub_rev xk1 xk]
    exact hhold xk1 xk (g₀ xk1) (hg₀ xk1) (g k xk) hg_step
  linarith

end ApproximateStationarity

/-! ### Section 5: Nonconvex image-restoration objective -/

section ImageRestoration

/-- Nonconvex image-restoration smooth data-fidelity objective:
`F(x) = ∑ i, Real.log ((⟪a i, x⟫_ℝ - b i) ^ 2 + 1)`. -/
def imageRestorationLogObj {N : ℕ} {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (a : Fin N → H) (b : Fin N → ℝ) (x : H) : ℝ :=
  ∑ i, Real.log ((⟪a i, x⟫_ℝ - b i) ^ 2 + 1)

/-- Definitional unfolding of `Papers.arxiv_2401_10624.imageRestorationLogObj`. -/
theorem imageRestorationLogObj_def {N : ℕ} {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] (a : Fin N → H) (b : Fin N → ℝ) (x : H) :
    imageRestorationLogObj a b x = ∑ i, Real.log ((⟪a i, x⟫_ℝ - b i) ^ 2 + 1) := rfl

/-- Exact gradient field of `imageRestorationLogObj`:
`∇F(x) = ∑ i, (2 * (⟪a i, x⟫_ℝ - b i) / ((⟪a i, x⟫_ℝ - b i) ^ 2 + 1)) • a i`. -/
def imageRestorationLogGrad {N : ℕ} {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] (a : Fin N → H) (b : Fin N → ℝ) (x : H) : H :=
  ∑ i, (2 * (⟪a i, x⟫_ℝ - b i) / ((⟪a i, x⟫_ℝ - b i) ^ 2 + 1)) • a i

/-- Definitional unfolding of `Papers.arxiv_2401_10624.imageRestorationLogGrad`. -/
theorem imageRestorationLogGrad_def {N : ℕ} {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] (a : Fin N → H) (b : Fin N → ℝ) (x : H) :
    imageRestorationLogGrad a b x =
      ∑ i, (2 * (⟪a i, x⟫_ℝ - b i) / ((⟪a i, x⟫_ℝ - b i) ^ 2 + 1)) • a i := rfl

private lemma hasDerivAt_log_sq_add_one (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Real.log (u ^ 2 + 1)) (2 * t / (t ^ 2 + 1)) t := by
  have hsq : HasDerivAt (fun u : ℝ ↦ u ^ 2 + 1) (2 * t) t := by
    simpa using ((hasDerivAt_pow 2 t).add_const (1 : ℝ))
  have hpos : t ^ 2 + 1 ≠ 0 := by positivity
  simpa [Function.comp_def, div_eq_mul_inv, mul_comm] using (Real.hasDerivAt_log hpos).comp t hsq

private lemma abs_log_sq_deriv_sub_le (t s : ℝ) :
    |2 * t / (t ^ 2 + 1) - 2 * s / (s ^ 2 + 1)| ≤ 2 * |t - s| := by
  have ht : 0 < t ^ 2 + 1 := by positivity
  have hs : 0 < s ^ 2 + 1 := by positivity
  have hden : 0 < (t ^ 2 + 1) * (s ^ 2 + 1) := mul_pos ht hs
  have hdiff : 2 * t / (t ^ 2 + 1) - 2 * s / (s ^ 2 + 1) =
      (2 * (t - s) * (1 - t * s)) / ((t ^ 2 + 1) * (s ^ 2 + 1)) := by
    field_simp [ht.ne', hs.ne']
    ring
  rw [hdiff, abs_div, abs_of_pos hden, div_le_iff₀ hden, abs_mul, abs_mul,
    abs_of_pos zero_lt_two]
  have habs_prod : |1 - t * s| ≤ (t ^ 2 + 1) * (s ^ 2 + 1) := by
    refine abs_le.2 ⟨?_, ?_⟩
    · nlinarith [sq_nonneg (t - s), sq_nonneg (t * s)]
    · nlinarith [sq_nonneg (t + s), sq_nonneg (t * s)]
  calc
    2 * |t - s| * |1 - t * s| ≤ 2 * |t - s| * ((t ^ 2 + 1) * (s ^ 2 + 1)) :=
      mul_le_mul_of_nonneg_left habs_prod (by positivity)
    _ = 2 * |t - s| * ((t ^ 2 + 1) * (s ^ 2 + 1)) := rfl

/-- **Fréchet differentiability of `imageRestorationLogObj`:** at every `x : H`,
`imageRestorationLogObj a b` has Fréchet derivative `innerSL ℝ (imageRestorationLogGrad a b x)`. -/
theorem hasFDerivAt_imageRestorationLogObj {N : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (a : Fin N → H) (b : Fin N → ℝ) (x : H) :
    HasFDerivAt (imageRestorationLogObj a b)
      (innerSL ℝ (imageRestorationLogGrad a b x)) x := by
  rw [show imageRestorationLogObj a b = fun z ↦ ∑ i, Real.log ((⟪a i, z⟫_ℝ - b i) ^ 2 + 1) from
      funext fun z ↦ imageRestorationLogObj_def a b z,
    imageRestorationLogGrad_def, map_sum]
  refine HasFDerivAt.fun_sum fun i _ ↦ ?_
  have hlin : HasFDerivAt (fun z : H ↦ ⟪a i, z⟫_ℝ - b i) (innerSL ℝ (a i)) x := by
    simpa using (innerSL ℝ (a i)).hasFDerivAt.sub_const (b i)
  have hcomp := (hasDerivAt_log_sq_add_one (⟪a i, x⟫_ℝ - b i)).comp_hasFDerivAt x hlin
  rw [map_smul]
  exact hcomp

/-- **Global gradient Lipschitz continuity of `imageRestorationLogObj`:** for all `x, y : H`,
`‖imageRestorationLogGrad a b x - imageRestorationLogGrad a b y‖ ≤
  (2 * ∑ i, ‖a i‖ ^ 2) * ‖x - y‖`. -/
theorem norm_imageRestorationLogGrad_sub_le {N : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (a : Fin N → H) (b : Fin N → ℝ) (x y : H) :
    ‖imageRestorationLogGrad a b x - imageRestorationLogGrad a b y‖ ≤
      (2 * ∑ i, ‖a i‖ ^ 2) * ‖x - y‖ := by
  rw [imageRestorationLogGrad_def, imageRestorationLogGrad_def, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ i : Fin N,
      ‖(2 * (⟪a i, x⟫_ℝ - b i) / ((⟪a i, x⟫_ℝ - b i) ^ 2 + 1)) • a i -
          (2 * (⟪a i, y⟫_ℝ - b i) / ((⟪a i, y⟫_ℝ - b i) ^ 2 + 1)) • a i‖ ≤
        (2 * ‖a i‖ ^ 2) * ‖x - y‖ := fun i ↦ by
    rw [← sub_smul, norm_smul, Real.norm_eq_abs]
    have h1 := abs_log_sq_deriv_sub_le (⟪a i, x⟫_ℝ - b i) (⟪a i, y⟫_ℝ - b i)
    have hsub : (⟪a i, x⟫_ℝ - b i) - (⟪a i, y⟫_ℝ - b i) = ⟪a i, x - y⟫_ℝ := by
      rw [inner_sub_right]; ring
    rw [hsub] at h1
    have h2 : |⟪a i, x - y⟫_ℝ| ≤ ‖a i‖ * ‖x - y‖ := abs_real_inner_le_norm (a i) (x - y)
    calc
      |2 * (⟪a i, x⟫_ℝ - b i) / ((⟪a i, x⟫_ℝ - b i) ^ 2 + 1) -
            2 * (⟪a i, y⟫_ℝ - b i) / ((⟪a i, y⟫_ℝ - b i) ^ 2 + 1)| * ‖a i‖
        ≤ (2 * |⟪a i, x - y⟫_ℝ|) * ‖a i‖ :=
          mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ ≤ (2 * (‖a i‖ * ‖x - y‖)) * ‖a i‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 zero_le_two) (norm_nonneg _)
      _ = (2 * ‖a i‖ ^ 2) * ‖x - y‖ := by ring
  calc
    ∑ i : Fin N,
        ‖(2 * (⟪a i, x⟫_ℝ - b i) / ((⟪a i, x⟫_ℝ - b i) ^ 2 + 1)) • a i -
          (2 * (⟪a i, y⟫_ℝ - b i) / ((⟪a i, y⟫_ℝ - b i) ^ 2 + 1)) • a i‖
      ≤ ∑ i : Fin N, (2 * ‖a i‖ ^ 2) * ‖x - y‖ := Finset.sum_le_sum fun i _ ↦ hterm i
    _ = (2 * ∑ i : Fin N, ‖a i‖ ^ 2) * ‖x - y‖ := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]

/-- **Degree-`q` inexact oracle for `imageRestorationLogObj` on norm-bounded domains (Section 5):**
if `‖imageRestorationLogGrad a b x - g x‖ ≤ Δ` whenever `‖x‖ ≤ R` (`0 ≤ R`, `0 ≤ Δ`) and
`0 ≤ q ≤ 1`, then `g` is a `(Δ * (2 * R) ^ (1 - q), 2 * ∑ i, ‖a i‖ ^ 2)`-oracle of degree `q`
for `imageRestorationLogObj a b` on `{x | ‖x‖ ≤ R}`. -/
theorem isInexactOracleOfDegree_imageRestorationLogObj {N : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (a : Fin N → H) (b : Fin N → ℝ) {g : H → H} {R Δ q : ℝ}
    (hR : 0 ≤ R) (hΔ : 0 ≤ Δ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (happrox : ∀ x : H, ‖x‖ ≤ R → ‖imageRestorationLogGrad a b x - g x‖ ≤ Δ) :
    IsInexactOracleOfDegree (imageRestorationLogObj a b) {x : H | ‖x‖ ≤ R}
      (Δ * (2 * R) ^ (1 - q)) (2 * ∑ i, ‖a i‖ ^ 2) q g := by
  have hconv : Convex ℝ {x : H | ‖x‖ ≤ R} := by
    simpa only [Metric.closedBall, dist_zero_right] using convex_closedBall (0 : H) R
  have horacle1 := isInexactOracleOfDegree_of_approx_grad hconv
    (by positivity : 0 ≤ 2 * ∑ i : Fin N, ‖a i‖ ^ 2) hΔ
    (fun x _ ↦ hasFDerivAt_imageRestorationLogObj a b x)
    (fun x _ y _ ↦ norm_imageRestorationLogGrad_sub_le a b x y)
    (fun x hx ↦ happrox x hx)
  exact horacle1.of_degree_one_on_norm_le hR (fun x hx ↦ hx) hq0 hq1

end ImageRestoration

end Papers.arxiv_2401_10624
