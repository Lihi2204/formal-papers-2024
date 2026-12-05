module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Misha Feigin, Leo Kaminski, Ian A. B.
   Strachan, "Legendre transforms for type $A_{n}$ and $B_{n}$ $\vee$-systems",
   arXiv:2407.20349v1, https://arxiv.org/abs/2407.20349, DOI:
   https://doi.org/10.1088/1751-8121/ad8cb3. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Trigonometric
public import Papers.arxiv_2407_20349.LegendreWDVV

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Type $B_n$ Rational Prepotentials, Domains, and Repaired Coordinate Inversion

Formalization of the first half of Section 3 of Feigin--Kaminski--Strachan
(`arXiv:2407.20349v1`): the $B_n$-type rational WDVV prepotential `bnRatPotential`, diagonal metric
`bnRatMetric` and inverse metric `bnRatInvMetric`, the explicit open nonempty domain `bnRatDomain`
with witness `bnRatWitness`, verification of the metric identity `\eqref{eqn: Vmetric}`, the
Legendre coordinate map `bnRatTransform`, repaired Lemma 3.1, and
invertibility of the Jacobian `fderiv ℂ (bnRatTransform k0 k γ) x`.

## Main declarations

* `Papers.arxiv_2407_20349.bnRatParamSum`, `Papers.arxiv_2407_20349.bnRatPotential`,
  `Papers.arxiv_2407_20349.bnRatMetric`, `Papers.arxiv_2407_20349.bnRatInvMetric`,
  `Papers.arxiv_2407_20349.bnRatMetric_mul_bnRatInvMetric`,
  `Papers.arxiv_2407_20349.isUnit_bnRatMetric_det`,
  `Papers.arxiv_2407_20349.bnRatMetric_inv_eq`
* `Papers.arxiv_2407_20349.bnRatDomain`, `Papers.arxiv_2407_20349.isOpen_bnRatDomain`,
  `Papers.arxiv_2407_20349.bnRatWitness`,
  `Papers.arxiv_2407_20349.bnRatWitness_mem_bnRatDomain`
* `Papers.arxiv_2407_20349.contDiffOn_bnRatPotential`,
  `Papers.arxiv_2407_20349.bnRatPotential_secondPartial_diag`,
  `Papers.arxiv_2407_20349.bnRatPotential_secondPartial_ne`,
  `Papers.arxiv_2407_20349.bnRatPotential_thirdPartial_eq`,
  `Papers.arxiv_2407_20349.bnRatMetric_eq_sum_mul_thirdDerivMatrix`
* `Papers.arxiv_2407_20349.bnRatTransform`,
  `Papers.arxiv_2407_20349.bnRat_cosh_transform_ne_zero`,
  `Papers.arxiv_2407_20349.bnRat_one_sub_tanh_sq_ne_zero`,
  `Papers.arxiv_2407_20349.bnRat_coord_inv`,
  `Papers.arxiv_2407_20349.bnRat_log_coord_gamma`,
  `Papers.arxiv_2407_20349.differentiableOn_bnRatTransform`,
  `Papers.arxiv_2407_20349.isUnit_fderiv_bnRatTransform_det`

## Source correspondence

Corresponds to `main.tex` Section 3,
equations `\eqref{eqn: Bn rat sol}`, `\eqref{eqn: Bn rat dpB}`, `\eqref{eqn.Bnrat.invmet}`,
`\eqref{eqn: Bn rat hat cov}`, `\eqref{eqn: Bn rat hat cont}`, and Lemma 3.1
(`\label{thm: Bn rat xinv}`, lines 337–403).

## Formalization notes

In `main.tex` Lemma 3.1 (`\label{thm: Bn rat xinv}`, lines
367–403), the paper writes $\frac{e^{2u} - 1}{e^{2u} + 1} = \coth(u)$, whereas
$\frac{e^{2u} - 1}{e^{2u} + 1} = \tanh(u)$. Consequently `\eqref{eqn: Bn rat xinv1}` and
`\eqref{eqn: Bn rat xinv2}` hold with `Complex.tanh` in place of `\coth`, formalized here as
`bnRat_coord_inv` and `bnRat_log_coord_gamma`.
-/

public section

namespace Papers.arxiv_2407_20349

open Filter Matrix Set TauCeti
open scoped ContDiff Topology

section BnRationalCoords

variable {n : ℕ}

/-! ### Prepotential and Metric -/

/-- Sum of deformation parameters $K = k_0 + \sum_{i=1}^n k_i$ (`\eqref{eqn: Bn rat dpB}`). -/
def bnRatParamSum (k0 : ℂ) (k : Fin n → ℂ) : ℂ :=
  k0 + ∑ i : Fin n, k i

/-- Definitional unfolding of `bnRatParamSum`. -/
theorem bnRatParamSum_def (k0 : ℂ) (k : Fin n → ℂ) :
    bnRatParamSum k0 k = k0 + ∑ i : Fin n, k i := by
  rfl

/-- The $B_n$-type rational WDVV prepotential (`\eqref{eqn: Bn rat sol}`). -/
noncomputable def bnRatPotential (k0 : ℂ) (k : Fin n → ℂ) (x : Fin n → ℂ) : ℂ :=
  ∑ i : Fin n, 2 * k i * (k0 + k i) * sqMulLog (x i) +
    ∑ i : Fin n, ∑ j : Fin n,
      if i < j then k i * k j * (sqMulLog (x i + x j) + sqMulLog (x i - x j)) else 0

/-- Definitional unfolding of `bnRatPotential`. -/
theorem bnRatPotential_def (k0 : ℂ) (k : Fin n → ℂ) (x : Fin n → ℂ) :
    bnRatPotential k0 k x =
      ∑ i : Fin n, 2 * k i * (k0 + k i) * sqMulLog (x i) +
        ∑ i : Fin n, ∑ j : Fin n,
          if i < j then k i * k j * (sqMulLog (x i + x j) + sqMulLog (x i - x j)) else 0 := by
  rfl

/-- Constant diagonal $B_n$ rational metric
$\eta_{\alpha\beta} = 4 k_\alpha K \delta_{\alpha\beta}$. -/
def bnRatMetric (k0 : ℂ) (k : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun α β ↦ if α = β then 4 * k α * bnRatParamSum k0 k else 0

/-- Definitional unfolding of `bnRatMetric`. -/
theorem bnRatMetric_def (k0 : ℂ) (k : Fin n → ℂ) :
    bnRatMetric k0 k = Matrix.of fun α β ↦ if α = β then 4 * k α * bnRatParamSum k0 k else 0 := by
  rfl

/-- Entry evaluation of `bnRatMetric`. -/
@[simp, grind =]
theorem bnRatMetric_apply (k0 : ℂ) (k : Fin n → ℂ) (α β : Fin n) :
    bnRatMetric k0 k α β = if α = β then 4 * k α * bnRatParamSum k0 k else 0 := by
  rfl

/-- Inverse $B_n$ rational metric
$\eta^{\alpha\beta} = \frac{\delta_{\alpha\beta}}{4 k_\alpha K}$ (`\eqref{eqn.Bnrat.invmet}`). -/
noncomputable def bnRatInvMetric (k0 : ℂ) (k : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun α β ↦ if α = β then 1 / (4 * k α * bnRatParamSum k0 k) else 0

/-- Definitional unfolding of `bnRatInvMetric`. -/
theorem bnRatInvMetric_def (k0 : ℂ) (k : Fin n → ℂ) :
    bnRatInvMetric k0 k =
      Matrix.of fun α β ↦ if α = β then 1 / (4 * k α * bnRatParamSum k0 k) else 0 := by
  rfl

/-- Entry evaluation of `bnRatInvMetric`. -/
@[simp, grind =]
theorem bnRatInvMetric_apply (k0 : ℂ) (k : Fin n → ℂ) (α β : Fin n) :
    bnRatInvMetric k0 k α β = if α = β then 1 / (4 * k α * bnRatParamSum k0 k) else 0 := by
  rfl

/-- Right inverse identity `bnRatMetric k0 k * bnRatInvMetric k0 k = 1`. -/
theorem bnRatMetric_mul_bnRatInvMetric {k0 : ℂ} {k : Fin n → ℂ} (hk : ∀ i, k i ≠ 0)
    (hK : bnRatParamSum k0 k ≠ 0) :
    bnRatMetric k0 k * bnRatInvMetric k0 k = 1 := by
  ext α β
  simp only [Matrix.mul_apply, bnRatMetric_apply, bnRatInvMetric_apply, Matrix.one_apply,
    ite_mul, zero_mul, mul_ite, mul_zero]
  by_cases hαβ : α = β
  · subst hαβ; simp; field_simp [hk α, hK]
  · simp [hαβ]

/-- Left inverse identity `bnRatInvMetric k0 k * bnRatMetric k0 k = 1`. -/
theorem bnRatInvMetric_mul_bnRatMetric {k0 : ℂ} {k : Fin n → ℂ} (hk : ∀ i, k i ≠ 0)
    (hK : bnRatParamSum k0 k ≠ 0) :
    bnRatInvMetric k0 k * bnRatMetric k0 k = 1 := by
  ext α β
  simp only [Matrix.mul_apply, bnRatMetric_apply, bnRatInvMetric_apply, Matrix.one_apply,
    ite_mul, zero_mul, mul_ite, mul_zero]
  by_cases hαβ : α = β
  · subst hαβ; simp; field_simp [hk α, hK]
  · simp [hαβ]

/-- Non-degeneracy of `bnRatMetric` when $k_i \ne 0$ and $K \ne 0$. -/
theorem isUnit_bnRatMetric_det {k0 : ℂ} {k : Fin n → ℂ} (hk : ∀ i, k i ≠ 0)
    (hK : bnRatParamSum k0 k ≠ 0) :
    IsUnit (bnRatMetric k0 k).det := by
  refine isUnit_iff_ne_zero.mpr fun h0 ↦ ?_
  have hdet := congrArg Matrix.det (bnRatMetric_mul_bnRatInvMetric hk hK)
  rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at hdet; exact zero_ne_one hdet

/-- Explicit inverse formula `(bnRatMetric k0 k)⁻¹ = bnRatInvMetric k0 k`. -/
theorem bnRatMetric_inv_eq {k0 : ℂ} {k : Fin n → ℂ} (hk : ∀ i, k i ≠ 0)
    (hK : bnRatParamSum k0 k ≠ 0) :
    (bnRatMetric k0 k)⁻¹ = bnRatInvMetric k0 k :=
  Matrix.inv_eq_right_inv (bnRatMetric_mul_bnRatInvMetric hk hK)

/-! ### Explicit Open Domain, Witness, and Branch-Cut Helpers -/

/-- Open nonempty domain `bnRatDomain γ` (independent of `k0, k`) on which `bnRatPotential`,
`bnRatTransform`, and all logarithmic branch cuts in §3 are holomorphic and single-valued. -/
def bnRatDomain (γ : Fin n) : Set (Fin n → ℂ) :=
  {x | (0 < (x γ).re ∧ |(x γ).im| < (x γ).re) ∧
    (∀ i : Fin n, i ≠ γ →
      0 < (x i).re ∧ 0 < (x i).im ∧ (x i).im < (x i).re ∧
      0 < (x γ - x i).re ∧ (x γ - x i).im < 0 ∧ -(x γ - x i).im < (x γ - x i).re ∧
      ‖x i‖ < ‖x γ‖ ∧ 0 < (x γ ^ 2 - x i ^ 2).re ∧
      (-4 * x γ * x i / (x γ - x i) ^ 2).im < 0) ∧
    (∀ i j : Fin n, i < j → i ≠ γ → j ≠ γ →
      0 < (x i - x j).im ∧
      (-2 * x γ * (x i + x j) / ((x γ - x i) * (x γ - x j))).im < 0 ∧
      (-2 * x γ * (x i - x j) / ((x γ - x i) * (x γ + x j))).im < 0 ∧
      0 < (-2 * x γ * (x j - x i) / ((x γ - x j) * (x γ + x i))).im)}

/-- Membership characterization of `bnRatDomain`. -/
theorem bnRatDomain_def (γ : Fin n) (x : Fin n → ℂ) :
    x ∈ bnRatDomain γ ↔
      (0 < (x γ).re ∧ |(x γ).im| < (x γ).re) ∧
      (∀ i : Fin n, i ≠ γ →
        0 < (x i).re ∧ 0 < (x i).im ∧ (x i).im < (x i).re ∧
        0 < (x γ - x i).re ∧ (x γ - x i).im < 0 ∧ -(x γ - x i).im < (x γ - x i).re ∧
        ‖x i‖ < ‖x γ‖ ∧ 0 < (x γ ^ 2 - x i ^ 2).re ∧
        (-4 * x γ * x i / (x γ - x i) ^ 2).im < 0) ∧
      (∀ i j : Fin n, i < j → i ≠ γ → j ≠ γ →
        0 < (x i - x j).im ∧
        (-2 * x γ * (x i + x j) / ((x γ - x i) * (x γ - x j))).im < 0 ∧
        (-2 * x γ * (x i - x j) / ((x γ - x i) * (x γ + x j))).im < 0 ∧
        0 < (-2 * x γ * (x j - x i) / ((x γ - x j) * (x γ + x i))).im) := by
  rfl

private lemma ev_lt {f g : (Fin n → ℂ) → ℝ} {x : Fin n → ℂ} (hf : Continuous f)
    (hg : Continuous g) (h : f x < g x) : ∀ᶠ y in 𝓝 x, f y < g y :=
  (isOpen_lt hf hg).mem_nhds h

private lemma ev_im_div_lt (f g : (Fin n → ℂ) → ℂ) {x : Fin n → ℂ} (hf : Continuous f)
    (hg : Continuous g) (hg0 : g x ≠ 0) (h : (f x / g x).im < 0) :
    ∀ᶠ y in 𝓝 x, (f y / g y).im < 0 :=
  (Complex.continuous_im.continuousAt.comp (hf.continuousAt.div hg.continuousAt hg0)).eventually
    (isOpen_Iio.mem_nhds h)

private lemma ev_im_div_pos (f g : (Fin n → ℂ) → ℂ) {x : Fin n → ℂ} (hf : Continuous f)
    (hg : Continuous g) (hg0 : g x ≠ 0) (h : 0 < (f x / g x).im) :
    ∀ᶠ y in 𝓝 x, 0 < (f y / g y).im :=
  (Complex.continuous_im.continuousAt.comp (hf.continuousAt.div hg.continuousAt hg0)).eventually
    (isOpen_Ioi.mem_nhds h)

/-- `bnRatDomain γ` is open in `Fin n → ℂ`. -/
theorem isOpen_bnRatDomain (γ : Fin n) : IsOpen (bnRatDomain γ) := by
  rw [isOpen_iff_mem_nhds]; intro x hx; rw [bnRatDomain_def] at hx
  rcases hx with ⟨⟨hreγ, himγ⟩, hi, hij⟩
  have h1 : ∀ᶠ y in 𝓝 x, 0 < (y γ).re ∧ |(y γ).im| < (y γ).re :=
    (ev_lt continuous_const (Complex.continuous_re.comp (continuous_apply γ)) hreγ).and
      (ev_lt (Complex.continuous_im.comp (continuous_apply γ)).abs
        (Complex.continuous_re.comp (continuous_apply γ)) himγ)
  have h2 : ∀ᶠ y in 𝓝 x, ∀ i : Fin n, i ≠ γ →
      0 < (y i).re ∧ 0 < (y i).im ∧ (y i).im < (y i).re ∧
      0 < (y γ - y i).re ∧ (y γ - y i).im < 0 ∧ -(y γ - y i).im < (y γ - y i).re ∧
      ‖y i‖ < ‖y γ‖ ∧ 0 < (y γ ^ 2 - y i ^ 2).re ∧
      (-4 * y γ * y i / (y γ - y i) ^ 2).im < 0 := by
    rw [Filter.eventually_all]; intro i; by_cases hiγ : i = γ
    · exact Filter.Eventually.of_forall fun _ h ↦ (h hiγ).elim
    · rcases hi i hiγ with ⟨hre, him, himre, hgre, hgim, hgabs, hnorm, hsq, hdiv⟩
      have hs0 : x γ - x i ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hgre; exact hgre.false
      filter_upwards [
        ev_lt continuous_const (Complex.continuous_re.comp (continuous_apply i)) hre,
        ev_lt continuous_const (Complex.continuous_im.comp (continuous_apply i)) him,
        ev_lt (Complex.continuous_im.comp (continuous_apply i))
          (Complex.continuous_re.comp (continuous_apply i)) himre,
        ev_lt continuous_const
          (Complex.continuous_re.comp ((continuous_apply γ).sub (continuous_apply i))) hgre,
        ev_lt (Complex.continuous_im.comp ((continuous_apply γ).sub (continuous_apply i)))
          continuous_const hgim,
        ev_lt (f := fun y ↦ -(y γ - y i).im) (g := fun y ↦ (y γ - y i).re)
          (by fun_prop) (by fun_prop) hgabs,
        ev_lt (continuous_apply i).norm (continuous_apply γ).norm hnorm,
        ev_lt continuous_const (Complex.continuous_re.comp
          (((continuous_apply γ).pow 2).sub ((continuous_apply i).pow 2))) hsq,
        ev_im_div_lt (fun y ↦ -4 * y γ * y i) (fun y ↦ (y γ - y i) ^ 2)
          (by fun_prop) (by fun_prop) (pow_ne_zero 2 hs0) hdiv]
        with y a b c d e f g h k _
      exact ⟨a, b, c, d, e, f, g, h, k⟩
  have h3 : ∀ᶠ y in 𝓝 x, ∀ i j : Fin n, i < j → i ≠ γ → j ≠ γ →
      0 < (y i - y j).im ∧
      (-2 * y γ * (y i + y j) / ((y γ - y i) * (y γ - y j))).im < 0 ∧
      (-2 * y γ * (y i - y j) / ((y γ - y i) * (y γ + y j))).im < 0 ∧
      0 < (-2 * y γ * (y j - y i) / ((y γ - y j) * (y γ + y i))).im := by
    rw [Filter.eventually_all]; intro i; rw [Filter.eventually_all]; intro j
    by_cases hc : i < j ∧ i ≠ γ ∧ j ≠ γ
    · rcases hc with ⟨hl, hiγ, hjγ⟩
      rcases hij i j hl hiγ hjγ with ⟨himij, hadd, hsub1, hsub2⟩
      have hne : ∀ u : Fin n, u ≠ γ → x γ - x u ≠ 0 ∧ x γ + x u ≠ 0 := fun u hu ↦
        ⟨fun h0 ↦ by have h := (hi u hu).2.2.2.1; rw [h0, Complex.zero_re] at h; exact h.false,
         fun h0 ↦ by
           have h : 0 < (x γ + x u).re := by rw [Complex.add_re]; exact add_pos hreγ (hi u hu).1
           rw [h0, Complex.zero_re] at h; exact h.false⟩
      filter_upwards [
        ev_lt continuous_const
          (Complex.continuous_im.comp ((continuous_apply i).sub (continuous_apply j))) himij,
        ev_im_div_lt (fun y ↦ -2 * y γ * (y i + y j)) (fun y ↦ (y γ - y i) * (y γ - y j))
          (by fun_prop) (by fun_prop) (mul_ne_zero (hne i hiγ).1 (hne j hjγ).1) hadd,
        ev_im_div_lt (fun y ↦ -2 * y γ * (y i - y j)) (fun y ↦ (y γ - y i) * (y γ + y j))
          (by fun_prop) (by fun_prop) (mul_ne_zero (hne i hiγ).1 (hne j hjγ).2) hsub1,
        ev_im_div_pos (fun y ↦ -2 * y γ * (y j - y i)) (fun y ↦ (y γ - y j) * (y γ + y i))
          (by fun_prop) (by fun_prop) (mul_ne_zero (hne j hjγ).1 (hne i hiγ).2) hsub2]
        with y a b c d _ _ _
      exact ⟨a, b, c, d⟩
    · exact Filter.Eventually.of_forall fun _ hl hiγ hjγ ↦ (hc ⟨hl, hiγ, hjγ⟩).elim
  filter_upwards [h1, h2, h3] with y hy1 hy2 hy3; exact ⟨hy1, hy2, hy3⟩

/-- Canonical witness in `bnRatDomain γ`: $x_\gamma = 3$ and
$x_i = 1 + \frac{n - i}{4 n} \mathrm{i}$ for $i \ne \gamma$. -/
noncomputable def bnRatWitness (γ : Fin n) : Fin n → ℂ := fun i ↦
  if i = γ then 3 else 1 + (((n : ℝ) - (i : ℝ)) / (4 * (n : ℝ))) * Complex.I

/-- Definitional unfolding of `bnRatWitness`. -/
theorem bnRatWitness_def (γ : Fin n) :
    bnRatWitness γ = fun i ↦
      if i = γ then 3 else 1 + (((n : ℝ) - (i : ℝ)) / (4 * (n : ℝ))) * Complex.I := by
  rfl

/-- Coordinate evaluation of `bnRatWitness`. -/
@[simp, grind =]
theorem bnRatWitness_apply (γ i : Fin n) :
    bnRatWitness γ i =
      if i = γ then 3 else 1 + (((n : ℝ) - (i : ℝ)) / (4 * (n : ℝ))) * Complex.I := by
  rfl

private lemma im_div_neg_of_mul_star_neg {z w : ℂ} (hw : w ≠ 0)
    (him : (z * star w).im < 0) : (z / w).im < 0 := by
  rw [div_eq_mul_inv, Complex.inv_def, ← mul_assoc, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, zero_add]
  exact mul_neg_of_neg_of_pos him (inv_pos.mpr (Complex.normSq_pos.mpr hw))

private lemma im_div_pos_of_mul_star_pos {z w : ℂ} (hw : w ≠ 0)
    (him : 0 < (z * star w).im) : 0 < (z / w).im := by
  rw [div_eq_mul_inv, Complex.inv_def, ← mul_assoc, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, zero_add]
  exact mul_pos him (inv_pos.mpr (Complex.normSq_pos.mpr hw))

/-- The canonical witness `bnRatWitness γ` lies in `bnRatDomain γ`. -/
theorem bnRatWitness_mem_bnRatDomain (γ : Fin n) : bnRatWitness γ ∈ bnRatDomain γ := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (Fin.pos γ).ne'
  let y : Fin n → ℝ := fun i ↦ ((n : ℝ) - (i : ℝ)) / (4 * (n : ℝ))
  have hy_pos : ∀ i : Fin n, 0 < y i := fun i ↦
    div_pos (sub_pos.mpr (by exact_mod_cast i.isLt)) (by positivity)
  have hy_le : ∀ i : Fin n, y i ≤ 1 / 4 := fun i ↦ by
    dsimp only [y]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [show (0 : ℝ) ≤ (i : ℝ) from Nat.cast_nonneg i.val]
  have hy_sub : ∀ {i j : Fin n}, i < j → 0 < y i - y j := fun {i j} hij ↦ by
    dsimp only [y]; rw [← sub_div]
    exact div_pos (by linarith [show (i : ℝ) < (j : ℝ) by exact_mod_cast hij]) (by positivity)
  have hwg : bnRatWitness γ γ = 3 := by simp [bnRatWitness_apply]
  have hx : ∀ {i : Fin n}, i ≠ γ → bnRatWitness γ i = 1 + (y i : ℂ) * Complex.I :=
    fun hi ↦ by simp [bnRatWitness_apply, hi, y]
  have hre_ne : ∀ {z : ℂ}, z.re ≠ 0 → z ≠ 0 := fun hr h0 ↦ hr (by rw [h0, Complex.zero_re])
  rw [bnRatDomain_def]; refine ⟨by simp, fun i hi ↦ ?_, fun i j hij hi hj ↦ ?_⟩
  · have hwi := hx hi; have hy0 := hy_pos i; have hy1 := hy_le i
    have hsub : bnRatWitness γ γ - bnRatWitness γ i = 2 - (y i : ℂ) * Complex.I := by
      rw [hwg, hwi]; ring
    have hs0 : bnRatWitness γ γ - bnRatWitness γ i ≠ 0 := hre_ne (by rw [hsub]; simp)
    have hnorm : ‖bnRatWitness γ i‖ < ‖bnRatWitness γ γ‖ := by
      rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
        ← Complex.normSq_eq_norm_sq, hwi, hwg, Complex.normSq_apply, Complex.normSq_apply]
      simp; nlinarith
    have hsq : 0 < (bnRatWitness γ γ ^ 2 - bnRatWitness γ i ^ 2).re := by
      rw [hwg, hwi, Complex.sub_re, sq, sq]; simp; nlinarith
    have hdiv : (-4 * bnRatWitness γ γ * bnRatWitness γ i /
        (bnRatWitness γ γ - bnRatWitness γ i) ^ 2).im < 0 := by
      refine im_div_neg_of_mul_star_neg (pow_ne_zero 2 hs0) ?_
      rw [hsub, hwg, hwi]
      have hid : (-4 * (3 : ℂ) * (1 + (y i : ℂ) * Complex.I) *
          star ((2 - (y i : ℂ) * Complex.I) ^ 2)).im = -12 * y i * (8 - y i ^ 2) := by
        simp [sq, Complex.conj_ofReal]; ring
      rw [hid]; exact mul_neg_of_neg_of_pos (by linarith) (by nlinarith)
    refine ⟨by rw [hwi]; simp, by rw [hwi]; simp [hy0], by rw [hwi]; simp; linarith,
      by rw [hsub]; simp, by rw [hsub]; simp [hy0], by rw [hsub]; simp; linarith,
      hnorm, hsq, hdiv⟩
  · have hwi := hx hi; have hwj := hx hj
    have hyi0 := hy_pos i; have hyi1 := hy_le i
    have hyj0 := hy_pos j; have hyj1 := hy_le j; have hyij := hy_sub hij
    have hsi : bnRatWitness γ γ - bnRatWitness γ i = 2 - (y i : ℂ) * Complex.I := by
      rw [hwg, hwi]; ring
    have hsj : bnRatWitness γ γ - bnRatWitness γ j = 2 - (y j : ℂ) * Complex.I := by
      rw [hwg, hwj]; ring
    have hai : bnRatWitness γ γ + bnRatWitness γ i = 4 + (y i : ℂ) * Complex.I := by
      rw [hwg, hwi]; ring
    have haj : bnRatWitness γ γ + bnRatWitness γ j = 4 + (y j : ℂ) * Complex.I := by
      rw [hwg, hwj]; ring
    have hsi0 := hre_ne (by rw [hsi]; simp : (bnRatWitness γ γ - bnRatWitness γ i).re ≠ 0)
    have hsj0 := hre_ne (by rw [hsj]; simp : (bnRatWitness γ γ - bnRatWitness γ j).re ≠ 0)
    have hai0 := hre_ne (by rw [hai]; simp : (bnRatWitness γ γ + bnRatWitness γ i).re ≠ 0)
    have haj0 := hre_ne (by rw [haj]; simp : (bnRatWitness γ γ + bnRatWitness γ j).re ≠ 0)
    refine ⟨by rw [hwi, hwj]; simp [hyij],
      im_div_neg_of_mul_star_neg (mul_ne_zero hsi0 hsj0) ?_,
      im_div_neg_of_mul_star_neg (mul_ne_zero hsi0 haj0) ?_,
      im_div_pos_of_mul_star_pos (mul_ne_zero hsj0 hai0) ?_⟩
    · rw [hsi, hsj, hwg, hwi, hwj]
      have hid : (-2 * (3 : ℂ) * (1 + (y i : ℂ) * Complex.I + (1 + (y j : ℂ) * Complex.I)) *
          star ((2 - (y i : ℂ) * Complex.I) * (2 - (y j : ℂ) * Complex.I))).im =
          -6 * (y i + y j) * (8 - y i * y j) := by
        simp [Complex.conj_ofReal]; ring
      rw [hid]; exact mul_neg_of_neg_of_pos (by linarith) (by nlinarith)
    · rw [hsi, haj, hwg, hwi, hwj]
      have hid : (-2 * (3 : ℂ) * (1 + (y i : ℂ) * Complex.I - (1 + (y j : ℂ) * Complex.I)) *
          star ((2 - (y i : ℂ) * Complex.I) * (4 + (y j : ℂ) * Complex.I))).im =
          -6 * (y i - y j) * (8 + y i * y j) := by
        simp [Complex.conj_ofReal]; ring
      rw [hid]
      exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) hyij) (by nlinarith)
    · rw [hsj, hai, hwg, hwi, hwj]
      have hid : (-2 * (3 : ℂ) * (1 + (y j : ℂ) * Complex.I - (1 + (y i : ℂ) * Complex.I)) *
          star ((2 - (y j : ℂ) * Complex.I) * (4 + (y i : ℂ) * Complex.I))).im =
          6 * (y i - y j) * (8 + y i * y j) := by
        simp [Complex.conj_ofReal]; ring
      rw [hid]; exact mul_pos (mul_pos (by linarith) hyij) (by nlinarith)

/-! ### Domain Consequences and Logarithmic Branch-Cut Identities -/

/-- Every coordinate `x i` has positive real part on `bnRatDomain γ`. -/
theorem bnRatDomain_re_pos {γ : Fin n} {x : Fin n → ℂ} (hx : x ∈ bnRatDomain γ) (i : Fin n) :
    0 < (x i).re := by
  rw [bnRatDomain_def] at hx; by_cases hi : i = γ
  · rw [hi]; exact hx.1.1
  · exact (hx.2.1 i hi).1

/-- Every coordinate `x i` lies in `Complex.slitPlane` on `bnRatDomain γ`. -/
theorem bnRatDomain_slit {γ : Fin n} {x : Fin n → ℂ} (hx : x ∈ bnRatDomain γ) (i : Fin n) :
    x i ∈ Complex.slitPlane :=
  Or.inl (bnRatDomain_re_pos hx i)

/-- Every pairwise sum `x i + x j` has positive real part on `bnRatDomain γ`. -/
theorem bnRatDomain_add_re_pos {γ : Fin n} {x : Fin n → ℂ} (hx : x ∈ bnRatDomain γ)
    (i j : Fin n) : 0 < (x i + x j).re := by
  rw [Complex.add_re]; exact add_pos (bnRatDomain_re_pos hx i) (bnRatDomain_re_pos hx j)

/-- Every pairwise sum `x i + x j` lies in `Complex.slitPlane` on `bnRatDomain γ`. -/
theorem bnRatDomain_add_slit {γ : Fin n} {x : Fin n → ℂ} (hx : x ∈ bnRatDomain γ)
    (i j : Fin n) : x i + x j ∈ Complex.slitPlane :=
  Or.inl (bnRatDomain_add_re_pos hx i j)

/-- For `i ≠ γ`, `x γ - x i` has positive real part on `bnRatDomain γ`. -/
theorem bnRatDomain_gamma_sub_re_pos {γ : Fin n} {x : Fin n → ℂ} (hx : x ∈ bnRatDomain γ)
    {i : Fin n} (hi : i ≠ γ) : 0 < (x γ - x i).re := by
  rw [bnRatDomain_def] at hx; exact (hx.2.1 i hi).2.2.2.1

/-- For distinct indices `i ≠ j`, `x i - x j ∈ Complex.slitPlane` on `bnRatDomain γ`. -/
theorem bnRatDomain_sub_slit {γ : Fin n} {x : Fin n → ℂ} (hx : x ∈ bnRatDomain γ)
    {i j : Fin n} (hij : i ≠ j) : x i - x j ∈ Complex.slitPlane := by
  rw [bnRatDomain_def] at hx; by_cases hi : i = γ
  · rw [hi]; exact Or.inl (hx.2.1 j (hi ▸ hij).symm).2.2.2.1
  · by_cases hj : j = γ
    · rw [hj]; right; rw [show x i - x γ = -(x γ - x i) by ring, Complex.neg_im]
      exact neg_ne_zero.mpr (hx.2.1 i hi).2.2.2.2.1.ne
    · rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact Or.inr (hx.2.2 i j hlt hi hj).1.ne'
      · right; rw [show x i - x j = -(x j - x i) by ring, Complex.neg_im]
        exact neg_ne_zero.mpr (hx.2.2 j i hgt hj hi).1.ne'

/-- For `i ≠ γ`, `x γ ^ 2 - x i ^ 2` has positive real part on `bnRatDomain γ`. -/
theorem bnRatDomain_sq_sub_sq_re_pos {γ : Fin n} {x : Fin n → ℂ} (hx : x ∈ bnRatDomain γ)
    {i : Fin n} (hi : i ≠ γ) : 0 < (x γ ^ 2 - x i ^ 2).re := by
  rw [bnRatDomain_def] at hx; exact (hx.2.1 i hi).2.2.2.2.2.2.2.1

/-- For `i ≠ γ`, `x γ ^ 2 - x i ^ 2 ∈ Complex.slitPlane` on `bnRatDomain γ`. -/
theorem bnRatDomain_sq_sub_sq_slit {γ : Fin n} {x : Fin n → ℂ} (hx : x ∈ bnRatDomain γ)
    {i : Fin n} (hi : i ≠ γ) : x γ ^ 2 - x i ^ 2 ∈ Complex.slitPlane :=
  Or.inl (bnRatDomain_sq_sub_sq_re_pos hx hi)

/-- Quotient `(x γ + x i) / (x γ - x i) ∈ Complex.slitPlane` for `i ≠ γ` on `bnRatDomain γ`. -/
theorem bnRatDomain_div_slit {γ : Fin n} {x : Fin n → ℂ} (hx : x ∈ bnRatDomain γ)
    {i : Fin n} (hi : i ≠ γ) : (x γ + x i) / (x γ - x i) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]; by_contra hnot; push Not at hnot
  have hv0 : x γ - x i ≠ 0 :=
    Complex.slitPlane_ne_zero (Or.inl (bnRatDomain_gamma_sub_re_pos hx hi))
  have hq : (x γ + x i) / (x γ - x i) = (((x γ + x i) / (x γ - x i)).re : ℂ) :=
    Complex.ext rfl (by simp [hnot.2])
  have hmul : x γ + x i = (((x γ + x i) / (x γ - x i)).re : ℂ) * (x γ - x i) := by
    rw [← hq, div_mul_cancel₀ _ hv0]
  have hre0 : (x γ + x i).re ≤ 0 := by
    rw [hmul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg hnot.1 (bnRatDomain_gamma_sub_re_pos hx hi).le
  exact (bnRatDomain_add_re_pos hx γ i).not_ge hre0

private lemma abs_arg_lt_pi_div_four_of_abs_im_lt {z : ℂ} (hre : 0 < z.re) (him : |z.im| < z.re) :
    |z.arg| < Real.pi / 4 := by
  have ha := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre))
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero (Or.inl hre)
  have hsq_re : 0 < (z ^ 2).re := by
    rw [sq, Complex.mul_re, ← sq, ← sq]; nlinarith [abs_lt.mp him]
  have hlog : Complex.log (z ^ 2) = 2 * Complex.log z := by
    have hexp : Complex.exp (2 * Complex.log z) = z ^ 2 := by
      rw [two_mul, Complex.exp_add, Complex.exp_log hz0, sq]
    rw [← hexp]; refine Complex.log_exp ?_ ?_ <;> · simp [Complex.log_im]; linarith
  have h2lt : |2 * z.arg| < Real.pi / 2 := by
    rw [show 2 * z.arg = (z ^ 2).arg by
      simpa [Complex.log_im] using (congrArg Complex.im hlog).symm]
    exact Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hsq_re)
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h2lt; linarith

/-- Argument bound `|(x i).arg| < π / 4` on `bnRatDomain γ`. -/
theorem bnRatDomain_abs_arg_lt_pi_div_four {γ : Fin n} {x : Fin n → ℂ} (hx : x ∈ bnRatDomain γ)
    (i : Fin n) : |(x i).arg| < Real.pi / 4 := by
  refine abs_arg_lt_pi_div_four_of_abs_im_lt (bnRatDomain_re_pos hx i) ?_
  rw [bnRatDomain_def] at hx; by_cases hi : i = γ
  · rw [hi]; exact hx.1.2
  · have h := (hx.2.1 i hi).2; rw [abs_of_pos h.1]; exact h.2.1

/-- Argument bound `-(π / 4) < (x γ - x i).arg < 0` for `i ≠ γ` on `bnRatDomain γ`. -/
theorem bnRatDomain_arg_gamma_sub {γ : Fin n} {x : Fin n → ℂ} (hx : x ∈ bnRatDomain γ)
    {i : Fin n} (hi : i ≠ γ) :
    -(Real.pi / 4) < (x γ - x i).arg ∧ (x γ - x i).arg < 0 := by
  have hre := bnRatDomain_gamma_sub_re_pos hx hi
  rw [bnRatDomain_def] at hx
  have him := (hx.2.1 i hi).2.2.2.2.1
  have habs : |(x γ - x i).im| < (x γ - x i).re := by
    rw [abs_of_neg him]; exact (hx.2.1 i hi).2.2.2.2.2.1
  exact ⟨(abs_lt.mp (abs_arg_lt_pi_div_four_of_abs_im_lt hre habs)).1,
    Complex.arg_neg_iff.mpr him⟩

/-- Log-quotient splitting `log ((x γ + x i) / (x γ - x i)) = log (x γ + x i) - log (x γ - x i)`
on `bnRatDomain γ`. -/
theorem bnRatDomain_log_gamma_sub_div {γ : Fin n} {x : Fin n → ℂ} (hx : x ∈ bnRatDomain γ)
    {i : Fin n} (hi : i ≠ γ) :
    Complex.log ((x γ + x i) / (x γ - x i)) =
      Complex.log (x γ + x i) - Complex.log (x γ - x i) := by
  have ha := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr
    (Or.inl (bnRatDomain_add_re_pos hx γ i)))
  have hb := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr
    (Or.inl (bnRatDomain_gamma_sub_re_pos hx hi)))
  rw [← show Complex.exp (Complex.log (x γ + x i) - Complex.log (x γ - x i)) =
      (x γ + x i) / (x γ - x i) by
    rw [Complex.exp_sub,
      Complex.exp_log (Complex.slitPlane_ne_zero (bnRatDomain_add_slit hx γ i)),
      Complex.exp_log (Complex.slitPlane_ne_zero (Or.inl (bnRatDomain_gamma_sub_re_pos hx hi)))]]
  exact Complex.log_exp (by simp [Complex.log_im]; linarith) (by simp [Complex.log_im]; linarith)

/-- Log-product splitting `log (x γ ^ 2 - x i ^ 2) = log (x γ + x i) + log (x γ - x i)`
on `bnRatDomain γ`. -/
theorem bnRatDomain_log_sq_sub_sq {γ : Fin n} {x : Fin n → ℂ} (hx : x ∈ bnRatDomain γ)
    {i : Fin n} (hi : i ≠ γ) :
    Complex.log (x γ ^ 2 - x i ^ 2) = Complex.log (x γ + x i) + Complex.log (x γ - x i) := by
  have ha := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr
    (Or.inl (bnRatDomain_add_re_pos hx γ i)))
  have hb := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr
    (Or.inl (bnRatDomain_gamma_sub_re_pos hx hi)))
  rw [← show Complex.exp (Complex.log (x γ + x i) + Complex.log (x γ - x i)) =
      x γ ^ 2 - x i ^ 2 by
    rw [Complex.exp_add,
      Complex.exp_log (Complex.slitPlane_ne_zero (bnRatDomain_add_slit hx γ i)),
      Complex.exp_log (Complex.slitPlane_ne_zero (Or.inl (bnRatDomain_gamma_sub_re_pos hx hi)))];
    ring]
  exact Complex.log_exp (by simp [Complex.log_im]; linarith) (by simp [Complex.log_im]; linarith)

/-- Branch-cut shift `log (x i - x γ) = log (x γ - x i) + π * I` for `i ≠ γ` on
`bnRatDomain γ`. -/
theorem bnRatDomain_log_sub_gamma_eq {γ : Fin n} {x : Fin n → ℂ} (hx : x ∈ bnRatDomain γ)
    {i : Fin n} (hi : i ≠ γ) :
    Complex.log (x i - x γ) = Complex.log (x γ - x i) + Real.pi * Complex.I := by
  have harg := bnRatDomain_arg_gamma_sub hx hi
  rw [← show Complex.exp (Complex.log (x γ - x i) + Real.pi * Complex.I) = x i - x γ by
    rw [Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one,
      Complex.exp_log (Complex.slitPlane_ne_zero (Or.inl (bnRatDomain_gamma_sub_re_pos hx hi)))];
    ring]
  exact Complex.log_exp (by simp [Complex.log_im]; linarith [Real.pi_pos])
    (by simp [Complex.log_im]; linarith)

/-- Branch-cut shift `log (x i - x j) = log (x j - x i) + π * I` for `i < j` with `i, j ≠ γ` on
`bnRatDomain γ`. -/
theorem bnRatDomain_log_sub_eq_of_lt {γ : Fin n} {x : Fin n → ℂ} (hx : x ∈ bnRatDomain γ)
    {i j : Fin n} (hij : i < j) (hi : i ≠ γ) (hj : j ≠ γ) :
    Complex.log (x i - x j) = Complex.log (x j - x i) + Real.pi * Complex.I := by
  rw [bnRatDomain_def] at hx
  have him_neg : (x j - x i).im < 0 := by
    rw [show x j - x i = -(x i - x j) by ring, Complex.neg_im]
    linarith [(hx.2.2 i j hij hi hj).1]
  have harg1 : -Real.pi < (x j - x i).arg := Complex.neg_pi_lt_arg (x j - x i)
  have harg2 : (x j - x i).arg < 0 := Complex.arg_neg_iff.mpr him_neg
  have hne : x j - x i ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_im] at him_neg; exact him_neg.false
  rw [← show Complex.exp (Complex.log (x j - x i) + Real.pi * Complex.I) = x i - x j by
    rw [Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one, Complex.exp_log hne]; ring]
  exact Complex.log_exp (by simp [Complex.log_im]; linarith) (by simp [Complex.log_im]; linarith)

/-- Splitting `log (x γ ^ 2 - x i ^ 2) = 2 * log (x γ) + log (1 - (x i / x γ) ^ 2)` on
`bnRatDomain γ`. -/
theorem bnRatDomain_log_one_sub_sq_div_eq {γ : Fin n} {x : Fin n → ℂ} (hx : x ∈ bnRatDomain γ)
    {i : Fin n} (hi : i ≠ γ) :
    Complex.log (x γ ^ 2 - x i ^ 2) =
      2 * Complex.log (x γ) + Complex.log (1 - (x i / x γ) ^ 2) := by
  have hxγ0 : x γ ≠ 0 := Complex.slitPlane_ne_zero (bnRatDomain_slit hx γ)
  have hdiv_lt : ‖(x i / x γ) ^ 2‖ < 1 := by
    rw [norm_pow, norm_div]
    refine pow_lt_one₀ (div_nonneg (norm_nonneg _) (norm_nonneg _)) ?_ (by norm_num)
    rw [bnRatDomain_def] at hx; rw [div_lt_one (norm_pos_iff.mpr hxγ0)]
    exact (hx.2.1 i hi).2.2.2.2.2.2.1
  have h1re : 0 < (1 - (x i / x γ) ^ 2).re := by
    rw [Complex.sub_re, Complex.one_re]; linarith [(Complex.re_le_norm _).trans_lt hdiv_lt]
  have h1ne : 1 - (x i / x γ) ^ 2 ≠ 0 := Complex.slitPlane_ne_zero (Or.inl h1re)
  have hargγ := abs_lt.mp (bnRatDomain_abs_arg_lt_pi_div_four hx γ)
  have harg1 := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl h1re))
  rw [← show Complex.exp (2 * Complex.log (x γ) + Complex.log (1 - (x i / x γ) ^ 2)) =
      x γ ^ 2 - x i ^ 2 by
    rw [Complex.exp_add, two_mul, Complex.exp_add, Complex.exp_log hxγ0, Complex.exp_log h1ne]
    field_simp [hxγ0]]
  exact Complex.log_exp (by simp [Complex.log_im]; linarith) (by simp [Complex.log_im]; linarith)

/-! ### Regularity and Derivatives of `bnRatPotential` -/

private noncomputable def bnCoordL (i : Fin n) : (Fin n → ℂ) →ₗ[ℂ] ℂ := LinearMap.proj i
private noncomputable def bnAddL (i j : Fin n) : (Fin n → ℂ) →ₗ[ℂ] ℂ :=
  (LinearMap.proj i : (Fin n → ℂ) →ₗ[ℂ] ℂ) + LinearMap.proj j
private noncomputable def bnSubL (i j : Fin n) : (Fin n → ℂ) →ₗ[ℂ] ℂ :=
  (LinearMap.proj i : (Fin n → ℂ) →ₗ[ℂ] ℂ) - LinearMap.proj j

@[simp]
private lemma bnCoordL_single (i r : Fin n) :
    bnCoordL i (Pi.single r (1 : ℂ)) = if r = i then 1 else 0 := by
  simp [bnCoordL, Pi.single_apply, eq_comm]

@[simp]
private lemma bnAddL_single (i j r : Fin n) :
    bnAddL i j (Pi.single r (1 : ℂ)) = (if r = i then 1 else 0) + (if r = j then 1 else 0) := by
  simp [bnAddL, Pi.single_apply, eq_comm]

@[simp]
private lemma bnSubL_single (i j r : Fin n) :
    bnSubL i j (Pi.single r (1 : ℂ)) = (if r = i then 1 else 0) - (if r = j then 1 else 0) := by
  simp [bnSubL, Pi.single_apply, eq_comm]

private lemma bnRatPotential_eq_linear :
    bnRatPotential (n := n) = fun k0 k y ↦
      (∑ i : Fin n, 2 * k i * (k0 + k i) * sqMulLog (bnCoordL i y + 0)) +
        ∑ i : Fin n, ∑ j : Fin n, if i < j then
          k i * k j * (sqMulLog (bnAddL i j y + 0) + sqMulLog (bnSubL i j y + 0)) else 0 := by
  funext k0 k y
  simp [bnRatPotential_def, bnCoordL, bnAddL, bnSubL]

private lemma contDiffAt_bnRatTerm1 (k0 : ℂ) (k : Fin n → ℂ) {γ : Fin n}
    {x : Fin n → ℂ} (hx : x ∈ bnRatDomain γ) (m : ℕ∞ω) (i : Fin n) :
    ContDiffAt ℂ m (fun y ↦ 2 * k i * (k0 + k i) * sqMulLog (bnCoordL i y + 0)) x :=
  contDiffAt_const.mul (contDiffAt_comp_linear (bnCoordL i) 0
    (contDiffAt_sqMulLog (by simpa [bnCoordL] using bnRatDomain_slit hx i)))

private lemma contDiffAt_bnRatTerm2 (k : Fin n → ℂ) {γ : Fin n} {x : Fin n → ℂ}
    (hx : x ∈ bnRatDomain γ) (m : ℕ∞ω) (i j : Fin n) :
    ContDiffAt ℂ m (fun y ↦ if i < j then
      k i * k j * (sqMulLog (bnAddL i j y + 0) + sqMulLog (bnSubL i j y + 0)) else 0) x := by
  by_cases hij : i < j
  · simp only [hij, ↓reduceIte]
    exact contDiffAt_const.mul ((contDiffAt_comp_linear (bnAddL i j) 0
        (contDiffAt_sqMulLog (by simpa [bnAddL] using bnRatDomain_add_slit hx i j))).add
      (contDiffAt_comp_linear (bnSubL i j) 0
        (contDiffAt_sqMulLog (by simpa [bnSubL] using bnRatDomain_sub_slit hx hij.ne))))
  · simp only [hij, ↓reduceIte]; exact contDiffAt_const

/-- `bnRatPotential` is $C^m$ (for any $m$) on `bnRatDomain γ`. -/
theorem contDiffOn_bnRatPotential {k0 : ℂ} {k : Fin n → ℂ} {γ : Fin n} {m : ℕ∞ω} :
    ContDiffOn ℂ m (bnRatPotential k0 k) (bnRatDomain γ) := fun x hx ↦ by
  rw [bnRatPotential_eq_linear]
  exact ((ContDiffAt.sum fun i _ ↦ contDiffAt_bnRatTerm1 k0 k hx m i).add
    (ContDiffAt.sum fun i _ ↦ ContDiffAt.sum fun j _ ↦
      contDiffAt_bnRatTerm2 k hx m i j)).contDiffWithinAt

private lemma secondPartial_bnRatPotential_raw (k0 : ℂ) (k : Fin n → ℂ) {γ : Fin n}
    {x : Fin n → ℂ} (hx : x ∈ bnRatDomain γ) (r s : Fin n) :
    secondPartial r s (bnRatPotential k0 k) x =
      (∑ i : Fin n, 2 * k i * (k0 + k i) *
          (bnCoordL i (Pi.single r 1) * bnCoordL i (Pi.single s 1) *
            (2 * Complex.log (x i) + 3))) +
        ∑ i : Fin n, ∑ j : Fin n, if i < j then
          k i * k j *
            (bnAddL i j (Pi.single r 1) * bnAddL i j (Pi.single s 1) *
              (2 * Complex.log (x i + x j) + 3) +
             bnSubL i j (Pi.single r 1) * bnSubL i j (Pi.single s 1) *
              (2 * Complex.log (x i - x j) + 3)) else 0 := by
  rw [bnRatPotential_eq_linear, secondPartial_add
    (ContDiffAt.sum fun i _ ↦ contDiffAt_bnRatTerm1 k0 k hx 2 i)
    (ContDiffAt.sum fun i _ ↦ ContDiffAt.sum fun j _ ↦ contDiffAt_bnRatTerm2 k hx 2 i j)]
  congr 1
  · rw [secondPartial_sum Finset.univ _ (fun i _ ↦ contDiffAt_bnRatTerm1 k0 k hx 2 i)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [secondPartial_const_mul,
      secondPartial_comp_linear (bnCoordL i) 0
        (contDiffAt_sqMulLog (m := 2) (by simpa [bnCoordL] using bnRatDomain_slit hx i)),
      show bnCoordL i x + 0 = x i by simp [bnCoordL],
      (hasDerivAt_sqMulLog_deriv (bnRatDomain_slit hx i)).deriv]
  · rw [secondPartial_sum Finset.univ _ (fun i _ ↦
      ContDiffAt.sum fun j _ ↦ contDiffAt_bnRatTerm2 k hx 2 i j)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [secondPartial_sum Finset.univ _ (fun j _ ↦ contDiffAt_bnRatTerm2 k hx 2 i j)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; by_cases hij : i < j
    · simp only [hij, ↓reduceIte]
      have ha := contDiffAt_comp_linear (bnAddL i j) 0
        (contDiffAt_sqMulLog (m := 2) (by simpa [bnAddL] using bnRatDomain_add_slit hx i j))
      have hs := contDiffAt_comp_linear (bnSubL i j) 0
        (contDiffAt_sqMulLog (m := 2) (by simpa [bnSubL] using bnRatDomain_sub_slit hx hij.ne))
      rw [secondPartial_const_mul, secondPartial_add ha hs,
        secondPartial_comp_linear (bnAddL i j) 0
          (contDiffAt_sqMulLog (m := 2) (by simpa [bnAddL] using bnRatDomain_add_slit hx i j)),
        secondPartial_comp_linear (bnSubL i j) 0
          (contDiffAt_sqMulLog (m := 2) (by simpa [bnSubL] using bnRatDomain_sub_slit hx hij.ne)),
        show bnAddL i j x + 0 = x i + x j by simp [bnAddL],
        show bnSubL i j x + 0 = x i - x j by simp [bnSubL],
        (hasDerivAt_sqMulLog_deriv (bnRatDomain_add_slit hx i j)).deriv,
        (hasDerivAt_sqMulLog_deriv (bnRatDomain_sub_slit hx hij.ne)).deriv]
    · simp [hij, secondPartial_const]

private lemma sum_pair_diag_collapse (α : Fin n) (A : Fin n → Fin n → ℂ) :
    (∑ i : Fin n, ∑ j : Fin n, if i < j then
      (if i = α ∨ j = α then A i j else 0) else 0) =
      ∑ i : Fin n, if i = α then 0 else if α < i then A α i else A i α := by
  have hsplit : ∀ i j : Fin n, (if i < j then (if i = α ∨ j = α then A i j else 0) else 0) =
      (if j = α then (if i < α then A i α else 0) else 0) +
      (if i = α then (if α < j then A α j else 0) else 0) := fun i j ↦ by
    by_cases hij : i < j <;> by_cases hi : i = α <;> by_cases hj : j = α
    · exact absurd (hi ▸ hj ▸ hij) (lt_irrefl _)
    · subst hi; simp [hij]
    · subst hj; simp [hij]
    · simp [hij, hi, hj]
    · subst hi hj; simp
    · subst hi; simp [hij, hj]
    · subst hj; simp [hij, hi]
    · simp [hij, hi, hj]
  rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hsplit i j]
  simp_rw [Finset.sum_add_distrib]
  have hf : (∑ i : Fin n, ∑ j : Fin n, if j = α then (if i < α then A i α else 0) else 0) =
      ∑ i : Fin n, if i < α then A i α else 0 :=
    Finset.sum_congr rfl fun i _ ↦ by simp
  have hs : (∑ i : Fin n, ∑ j : Fin n, if i = α then (if α < j then A α j else 0) else 0) =
      ∑ j : Fin n, if α < j then A α j else 0 := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ by simp
  rw [hf, hs, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases lt_trichotomy i α with hlt | rfl | hgt
  · simp [hlt, hlt.ne, hlt.not_gt]
  · simp
  · simp [hgt, hgt.ne', hgt.not_gt]

/-- Diagonal second partial derivative $\partial_\alpha \partial_\alpha F(x)$ of `bnRatPotential`
on `bnRatDomain γ`. -/
theorem bnRatPotential_secondPartial_diag (k0 : ℂ) (k : Fin n → ℂ) {γ : Fin n}
    {x : Fin n → ℂ} (hx : x ∈ bnRatDomain γ) (α : Fin n) :
    secondPartial α α (bnRatPotential k0 k) x =
      4 * k α * (k0 + k α) * Complex.log (x α) + 6 * k α * (k0 + k α) +
        ∑ i : Fin n, if i = α then 0 else
          k α * k i * (2 * Complex.log (x i + x α) +
            2 * Complex.log (if α < i then x α - x i else x i - x α) + 6) := by
  rw [secondPartial_bnRatPotential_raw k0 k hx α α]
  have h1 : (∑ i : Fin n, 2 * k i * (k0 + k i) *
      (bnCoordL i (Pi.single α 1) * bnCoordL i (Pi.single α 1) * (2 * Complex.log (x i) + 3))) =
      4 * k α * (k0 + k α) * Complex.log (x α) + 6 * k α * (k0 + k α) := by
    have h : ∀ i : Fin n, 2 * k i * (k0 + k i) *
        (bnCoordL i (Pi.single α 1) * bnCoordL i (Pi.single α 1) * (2 * Complex.log (x i) + 3)) =
        if α = i then 4 * k i * (k0 + k i) * Complex.log (x i) + 6 * k i * (k0 + k i) else 0 :=
      fun i ↦ by by_cases hi : α = i <;> simp [hi]; ring
    rw [Finset.sum_congr rfl fun i _ ↦ h i]; simp
  rw [h1]; congr 1
  let A : Fin n → Fin n → ℂ := fun i j ↦
    k i * k j * (2 * Complex.log (x i + x j) + 2 * Complex.log (x i - x j) + 6)
  have h2 : (∑ i : Fin n, ∑ j : Fin n, if i < j then
      k i * k j * (bnAddL i j (Pi.single α 1) * bnAddL i j (Pi.single α 1) *
          (2 * Complex.log (x i + x j) + 3) +
        bnSubL i j (Pi.single α 1) * bnSubL i j (Pi.single α 1) *
          (2 * Complex.log (x i - x j) + 3)) else 0) =
      ∑ i : Fin n, ∑ j : Fin n, if i < j then (if i = α ∨ j = α then A i j else 0) else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : i < j
    · by_cases hi : i = α <;> by_cases hj : j = α
      · exact absurd (hi ▸ hj ▸ hij) (lt_irrefl _)
      · subst hi
        simp only [bnAddL_single, bnSubL_single, hij, hj, Ne.symm hj, ↓reduceIte,
          true_or, A]; ring
      · subst hj
        simp only [bnAddL_single, bnSubL_single, hij, hi, Ne.symm hi, ↓reduceIte,
          false_or, A]; ring
      · simp [hij, hi, hj, Ne.symm hi, Ne.symm hj]
    · simp [hij]
  rw [h2, sum_pair_diag_collapse]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i = α <;> by_cases hlt : α < i <;> simp [hi, hlt, A, add_comm, mul_comm]

/-- Off-diagonal second partial derivative $\partial_r \partial_s F(x)$ ($r \ne s$) of
`bnRatPotential` on `bnRatDomain γ`. -/
theorem bnRatPotential_secondPartial_ne (k0 : ℂ) (k : Fin n → ℂ) {γ : Fin n}
    {x : Fin n → ℂ} (hx : x ∈ bnRatDomain γ) {r s : Fin n} (hrs : r ≠ s) :
    secondPartial r s (bnRatPotential k0 k) x =
      if r < s then 2 * k r * k s * (Complex.log (x r + x s) - Complex.log (x r - x s))
      else 2 * k r * k s * (Complex.log (x s + x r) - Complex.log (x s - x r)) := by
  rw [secondPartial_bnRatPotential_raw k0 k hx r s]
  have h1 : (∑ i : Fin n, 2 * k i * (k0 + k i) *
      (bnCoordL i (Pi.single r 1) * bnCoordL i (Pi.single s 1) * (2 * Complex.log (x i) + 3))) =
      0 := Finset.sum_eq_zero fun i _ ↦ by
    by_cases hir : r = i <;> by_cases his : s = i
    · exact absurd (hir.trans his.symm) hrs
    · simp [hir, his]
    · simp [hir, his]
    · simp [hir, his]
  rw [h1, zero_add]
  have h2 : (∑ i : Fin n, ∑ j : Fin n, if i < j then
      k i * k j * (bnAddL i j (Pi.single r 1) * bnAddL i j (Pi.single s 1) *
          (2 * Complex.log (x i + x j) + 3) +
        bnSubL i j (Pi.single r 1) * bnSubL i j (Pi.single s 1) *
          (2 * Complex.log (x i - x j) + 3)) else 0) =
      ∑ i : Fin n, ∑ j : Fin n,
        ((if j = s then if i = r then (if r < s then
          2 * k r * k s * (Complex.log (x r + x s) - Complex.log (x r - x s)) else 0) else 0
         else 0) +
        (if j = r then if i = s then (if s < r then
          2 * k r * k s * (Complex.log (x s + x r) - Complex.log (x s - x r)) else 0) else 0
         else 0)) := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : i < j
    · simp only [hij, ↓reduceIte]
      by_cases h1 : i = r ∧ j = s
      · rcases h1 with ⟨rfl, rfl⟩
        simp [hij, hij.ne, hij.ne']; ring
      · by_cases h2 : i = s ∧ j = r
        · rcases h2 with ⟨rfl, rfl⟩
          simp [hij, hij.ne, hij.ne']; ring
        · have hlhs : bnAddL i j (Pi.single r 1) * bnAddL i j (Pi.single s 1) = 0 ∧
              bnSubL i j (Pi.single r 1) * bnSubL i j (Pi.single s 1) = 0 := by
            by_cases hr : r = i ∨ r = j
            · have hs : s ≠ i ∧ s ≠ j := ⟨fun hsi ↦ by
                  rcases hr with rfl | rfl
                  · exact hrs hsi.symm
                  · exact h2 ⟨hsi.symm, rfl⟩,
                fun hsj ↦ by
                  rcases hr with rfl | rfl
                  · exact h1 ⟨rfl, hsj.symm⟩
                  · exact hrs hsj.symm⟩
              simp [bnAddL_single, bnSubL_single, hs.1, hs.2]
            · push Not at hr
              simp [bnAddL_single, bnSubL_single, hr.1, hr.2]
          have hrhs1 : (if j = s then if i = r then if r < s then
              2 * k r * k s * (Complex.log (x r + x s) - Complex.log (x r - x s)) else 0 else 0
              else 0) = 0 := by
            split_ifs with ha hb
            · exact absurd ⟨hb, ha⟩ h1
            all_goals rfl
          have hrhs2 : (if j = r then if i = s then if s < r then
              2 * k r * k s * (Complex.log (x s + x r) - Complex.log (x s - x r)) else 0 else 0
              else 0) = 0 := by
            split_ifs with ha hb
            · exact absurd ⟨hb, ha⟩ h2
            all_goals rfl
          rw [hlhs.1, hlhs.2, hrhs1, hrhs2]; ring
    · simp only [hij, ↓reduceIte]
      have ha : (if j = s then if i = r then (if r < s then
          2 * k r * k s * (Complex.log (x r + x s) - Complex.log (x r - x s)) else 0) else 0
          else 0) = 0 := by
        split_ifs with hjs hir hlt
        · subst hir hjs; exact absurd hlt hij
        all_goals rfl
      have hb : (if j = r then if i = s then (if s < r then
          2 * k r * k s * (Complex.log (x s + x r) - Complex.log (x s - x r)) else 0) else 0
          else 0) = 0 := by
        split_ifs with hjr his hlt
        · subst his hjr; exact absurd hlt hij
        all_goals rfl
      rw [ha, hb, add_zero]
  simp_rw [h2, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rcases lt_or_gt_of_ne hrs with hlt | hgt
  · simp [hlt, hlt.not_gt]
  · simp [hgt, hgt.not_gt]

/-- Third partial derivative $\partial_a \partial_b \partial_c F(x)$ of `bnRatPotential` on
`bnRatDomain γ`. -/
theorem bnRatPotential_thirdPartial_eq (k0 : ℂ) (k : Fin n → ℂ) {γ : Fin n}
    {x : Fin n → ℂ} (hx : x ∈ bnRatDomain γ) (a b c : Fin n) :
    thirdPartial a b c (bnRatPotential k0 k) x =
      (∑ i : Fin n, 2 * k i * (k0 + k i) *
          ((if a = i then 1 else 0) * (if b = i then 1 else 0) * (if c = i then 1 else 0) *
            (2 / x i))) +
        ∑ i : Fin n, ∑ j : Fin n, if i < j then
          k i * k j *
            (((if a = i then 1 else 0) + (if a = j then 1 else 0)) *
              ((if b = i then 1 else 0) + (if b = j then 1 else 0)) *
              ((if c = i then 1 else 0) + (if c = j then 1 else 0)) * (2 / (x i + x j)) +
             ((if a = i then 1 else 0) - (if a = j then 1 else 0)) *
              ((if b = i then 1 else 0) - (if b = j then 1 else 0)) *
              ((if c = i then 1 else 0) - (if c = j then 1 else 0)) * (2 / (x i - x j)))
        else 0 := by
  rw [bnRatPotential_eq_linear, thirdPartial_add
    (ContDiffAt.sum fun i _ ↦ contDiffAt_bnRatTerm1 k0 k hx 3 i)
    (ContDiffAt.sum fun i _ ↦ ContDiffAt.sum fun j _ ↦ contDiffAt_bnRatTerm2 k hx 3 i j)]
  congr 1
  · rw [thirdPartial_sum Finset.univ _ (fun i _ ↦ contDiffAt_bnRatTerm1 k0 k hx 3 i)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [thirdPartial_const_mul,
      thirdPartial_comp_linear (bnCoordL i) 0
        (contDiffAt_sqMulLog (m := 3) (by simpa [bnCoordL] using bnRatDomain_slit hx i)),
      show bnCoordL i x + 0 = x i by simp [bnCoordL],
      iteratedDeriv_three_sqMulLog (bnRatDomain_slit hx i)]
    simp [bnCoordL_single]
  · rw [thirdPartial_sum Finset.univ _ (fun i _ ↦
      ContDiffAt.sum fun j _ ↦ contDiffAt_bnRatTerm2 k hx 3 i j)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [thirdPartial_sum Finset.univ _ (fun j _ ↦ contDiffAt_bnRatTerm2 k hx 3 i j)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; by_cases hij : i < j
    · simp only [hij, ↓reduceIte]
      have ha := contDiffAt_comp_linear (bnAddL i j) 0
        (contDiffAt_sqMulLog (m := 3) (by simpa [bnAddL] using bnRatDomain_add_slit hx i j))
      have hs := contDiffAt_comp_linear (bnSubL i j) 0
        (contDiffAt_sqMulLog (m := 3) (by simpa [bnSubL] using bnRatDomain_sub_slit hx hij.ne))
      rw [thirdPartial_const_mul, thirdPartial_add ha hs,
        thirdPartial_comp_linear (bnAddL i j) 0
          (contDiffAt_sqMulLog (m := 3) (by simpa [bnAddL] using bnRatDomain_add_slit hx i j)),
        thirdPartial_comp_linear (bnSubL i j) 0
          (contDiffAt_sqMulLog (m := 3) (by simpa [bnSubL] using bnRatDomain_sub_slit hx hij.ne)),
        show bnAddL i j x + 0 = x i + x j by simp [bnAddL],
        show bnSubL i j x + 0 = x i - x j by simp [bnSubL],
        iteratedDeriv_three_sqMulLog (bnRatDomain_add_slit hx i j),
        iteratedDeriv_three_sqMulLog (bnRatDomain_sub_slit hx hij.ne)]
      simp [bnAddL_single, bnSubL_single]
    · simp [hij, thirdPartial_const]

/-- The $B_n$ metric identity `\eqref{eqn: Vmetric}`:
$\eta = \sum_{a=1}^n x^a F_a(x)$ on `bnRatDomain γ`. -/
theorem bnRatMetric_eq_sum_mul_thirdDerivMatrix (k0 : ℂ) (k : Fin n → ℂ) {γ : Fin n}
    {x : Fin n → ℂ} (hx : x ∈ bnRatDomain γ) :
    bnRatMetric k0 k = ∑ a : Fin n, x a • thirdDerivMatrix (bnRatPotential k0 k) a x := by
  ext r s
  simp only [bnRatMetric_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    thirdDerivMatrix_apply, bnRatPotential_thirdPartial_eq k0 k hx]
  have h1 : (∑ a : Fin n, x a * ∑ i : Fin n, 2 * k i * (k0 + k i) *
      ((if a = i then 1 else 0) * (if r = i then 1 else 0) * (if s = i then 1 else 0) *
        (2 / x i))) = if r = s then 4 * k r * (k0 + k r) else 0 := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    have hinner : ∀ i : Fin n, (∑ a : Fin n, x a * (2 * k i * (k0 + k i) *
        ((if a = i then 1 else 0) * (if r = i then 1 else 0) * (if s = i then 1 else 0) *
          (2 / x i)))) = if r = i ∧ s = i then 4 * k i * (k0 + k i) else 0 := fun i ↦ by
      have hterm : ∀ a : Fin n, x a * (2 * k i * (k0 + k i) *
          ((if a = i then 1 else 0) * (if r = i then 1 else 0) * (if s = i then 1 else 0) *
            (2 / x i))) = if a = i then (if r = i ∧ s = i then 4 * k i * (k0 + k i) else 0)
            else 0 := fun a ↦ by
        have hxi := Complex.slitPlane_ne_zero (bnRatDomain_slit hx i)
        by_cases hai : a = i <;> by_cases hri : r = i <;> by_cases hsi : s = i <;>
          simp [hai, hri, hsi]; field_simp [hxi]; ring
      rw [Finset.sum_congr rfl fun a _ ↦ hterm a]; simp
    simp_rw [hinner]; by_cases hrs : r = s
    · subst hrs; simp
    · simp only [hrs, ↓reduceIte]; exact Finset.sum_eq_zero fun i _ ↦ by
        by_cases hri : r = i <;> by_cases hsi : s = i <;>
          [exact absurd (hri.trans hsi.symm) hrs;
            simp [hri, hsi]; simp [hri, hsi]; simp [hri, hsi]]
  have hswap : (∑ a : Fin n, x a * ∑ i : Fin n, ∑ j : Fin n, if i < j then
      k i * k j *
        (((if a = i then 1 else 0) + (if a = j then 1 else 0)) *
          ((if r = i then 1 else 0) + (if r = j then 1 else 0)) *
          ((if s = i then 1 else 0) + (if s = j then 1 else 0)) * (2 / (x i + x j)) +
         ((if a = i then 1 else 0) - (if a = j then 1 else 0)) *
          ((if r = i then 1 else 0) - (if r = j then 1 else 0)) *
          ((if s = i then 1 else 0) - (if s = j then 1 else 0)) * (2 / (x i - x j))) else 0) =
      ∑ i : Fin n, ∑ j : Fin n, if i < j then
        2 * k i * k j *
          (((if r = i then 1 else 0) + (if r = j then 1 else 0)) *
            ((if s = i then 1 else 0) + (if s = j then 1 else 0)) +
           ((if r = i then 1 else 0) - (if r = j then 1 else 0)) *
            ((if s = i then 1 else 0) - (if s = j then 1 else 0))) else 0 := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : i < j
    · simp only [hij, ↓reduceIte]
      have had := Complex.slitPlane_ne_zero (bnRatDomain_add_slit hx i j)
      have hsb := Complex.slitPlane_ne_zero (bnRatDomain_sub_slit hx hij.ne)
      have hsplit : ∀ a : Fin n, x a * (k i * k j *
          (((if a = i then 1 else 0) + (if a = j then 1 else 0)) *
            ((if r = i then 1 else 0) + (if r = j then 1 else 0)) *
            ((if s = i then 1 else 0) + (if s = j then 1 else 0)) * (2 / (x i + x j)) +
           ((if a = i then 1 else 0) - (if a = j then 1 else 0)) *
            ((if r = i then 1 else 0) - (if r = j then 1 else 0)) *
            ((if s = i then 1 else 0) - (if s = j then 1 else 0)) * (2 / (x i - x j)))) =
          (if a = i then k i * k j * (
            ((if r = i then 1 else 0) + (if r = j then 1 else 0)) *
              ((if s = i then 1 else 0) + (if s = j then 1 else 0)) * (2 * x i / (x i + x j)) +
            ((if r = i then 1 else 0) - (if r = j then 1 else 0)) *
              ((if s = i then 1 else 0) - (if s = j then 1 else 0)) * (2 * x i / (x i - x j)))
           else 0) +
          (if a = j then k i * k j * (
            ((if r = i then 1 else 0) + (if r = j then 1 else 0)) *
              ((if s = i then 1 else 0) + (if s = j then 1 else 0)) * (2 * x j / (x i + x j)) -
            ((if r = i then 1 else 0) - (if r = j then 1 else 0)) *
              ((if s = i then 1 else 0) - (if s = j then 1 else 0)) * (2 * x j / (x i - x j)))
           else 0) := fun a ↦ by
        by_cases hai : a = i <;> by_cases haj : a = j
        · exact absurd (hai ▸ haj ▸ hij) (lt_irrefl _)
        · simp [hai, hij.ne]; ring
        · simp [haj, hij.ne']; ring
        · simp [hai, haj]
      rw [Finset.sum_congr rfl fun a _ ↦ hsplit a, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; field_simp [had, hsb]; ring
    · simp [hij]
  rw [Finset.sum_congr rfl fun a _ ↦ mul_add (x a) _ _, Finset.sum_add_distrib, h1, hswap]
  by_cases hrs : r = s
  · subst hrs; simp only [↓reduceIte, bnRatParamSum_def]
    have hdiag : (∑ i : Fin n, ∑ j : Fin n, if i < j then
        2 * k i * k j *
          (((if r = i then 1 else 0) + (if r = j then 1 else 0)) *
            ((if r = i then 1 else 0) + (if r = j then 1 else 0)) +
           ((if r = i then 1 else 0) - (if r = j then 1 else 0)) *
            ((if r = i then 1 else 0) - (if r = j then 1 else 0))) else 0) =
        ∑ i : Fin n, if i = r then 0 else 4 * k r * k i := by
      have hc : (∑ i : Fin n, if i = r then 0 else
            if r < i then 4 * k r * k i else 4 * k i * k r) =
          ∑ i : Fin n, if i = r then 0 else 4 * k r * k i :=
        Finset.sum_congr rfl fun i _ ↦ by
          by_cases hi : i = r <;> by_cases hlt : r < i <;> simp only [hi, hlt, ↓reduceIte]; ring
      rw [← hc, ← sum_pair_diag_collapse r (fun i j ↦ 4 * k i * k j)]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hij : i < j
      · by_cases hi : i = r <;> by_cases hj : j = r
        · exact absurd (hi ▸ hj ▸ hij) (lt_irrefl _)
        · subst hi; simp [hij, Ne.symm hj]; ring
        · subst hj; simp [hij, Ne.symm hi]; ring
        · simp [hij, hi, hj, Ne.symm hi, Ne.symm hj]
      · simp [hij]
    have hadd_sum : (∑ i : Fin n, if i = r then 0 else 4 * k r * k i) + 4 * k r * k r =
        ∑ i : Fin n, 4 * k r * k i := by
      have h : ∀ i : Fin n, (if i = r then 0 else 4 * k r * k i) =
          4 * k r * k i - if i = r then 4 * k r * k r else 0 := fun i ↦ by
        by_cases hi : i = r <;> simp [hi]
      rw [Finset.sum_congr rfl fun i _ ↦ h i]
      simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
    rw [hdiag, mul_add, Finset.mul_sum]; linear_combination -hadd_sum
  · have hzero : (∑ i : Fin n, ∑ j : Fin n, if i < j then
        2 * k i * k j *
          (((if r = i then 1 else 0) + (if r = j then 1 else 0)) *
            ((if s = i then 1 else 0) + (if s = j then 1 else 0)) +
           ((if r = i then 1 else 0) - (if r = j then 1 else 0)) *
            ((if s = i then 1 else 0) - (if s = j then 1 else 0))) else 0) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
        by_cases hij : i < j
        · simp only [hij, ↓reduceIte]
          by_cases hri : r = i
          · subst hri
            by_cases hsj : s = j
            · subst hsj; simp [hij.ne, hij.ne']
            · simp [Ne.symm hrs, hsj]
          · by_cases hrj : r = j
            · subst hrj
              by_cases hsi : s = i
              · subst hsi; simp [hij.ne, hij.ne']
              · simp [hsi, Ne.symm hrs]
            · simp [hri, hrj]
        · simp [hij]
    simp [hrs, hzero]

/-! ### Legendre Coordinate Map and Repaired Lemma 3.1 -/

/-- Contravariant coordinates $\hat{x}^\alpha$ of the Legendre transformation $S_\gamma$
for `bnRatPotential` (`\eqref{eqn: Bn rat hat cont}`). -/
noncomputable def bnRatTransform (k0 : ℂ) (k : Fin n → ℂ) (γ : Fin n) (x : Fin n → ℂ) :
    Fin n → ℂ := fun α ↦
  let K := bnRatParamSum k0 k
  if α = γ then
    ((k0 + k γ) / K) * Complex.log (x γ) +
      ∑ i : Fin n, if i = γ then 0 else (k i / (2 * K)) * Complex.log (x γ ^ 2 - x i ^ 2)
  else
    (k γ / (2 * K)) * Complex.log ((x γ + x α) / (x γ - x α))

/-- Definitional unfolding of `bnRatTransform`. -/
theorem bnRatTransform_def (k0 : ℂ) (k : Fin n → ℂ) (γ : Fin n) (x : Fin n → ℂ) :
    bnRatTransform k0 k γ x = fun α ↦
      let K := bnRatParamSum k0 k
      if α = γ then
        ((k0 + k γ) / K) * Complex.log (x γ) +
          ∑ i : Fin n, if i = γ then 0 else (k i / (2 * K)) * Complex.log (x γ ^ 2 - x i ^ 2)
      else
        (k γ / (2 * K)) * Complex.log ((x γ + x α) / (x γ - x α)) := by
  rfl

/-- Coordinate evaluation of `bnRatTransform`. -/
@[simp, grind =]
theorem bnRatTransform_apply (k0 : ℂ) (k : Fin n → ℂ) (γ : Fin n) (x : Fin n → ℂ)
    (α : Fin n) :
    bnRatTransform k0 k γ x α =
      let K := bnRatParamSum k0 k
      if α = γ then
        ((k0 + k γ) / K) * Complex.log (x γ) +
          ∑ i : Fin n, if i = γ then 0 else (k i / (2 * K)) * Complex.log (x γ ^ 2 - x i ^ 2)
      else
        (k γ / (2 * K)) * Complex.log ((x γ + x α) / (x γ - x α)) := by
  rfl

private lemma exp_two_mul_bnRat_eq {k0 : ℂ} {k : Fin n → ℂ} {γ α : Fin n}
    (hk : k γ ≠ 0) (hK : bnRatParamSum k0 k ≠ 0) (hαγ : α ≠ γ)
    {x : Fin n → ℂ} (hx : x ∈ bnRatDomain γ) :
    Complex.exp (2 * ((bnRatParamSum k0 k / k γ) * bnRatTransform k0 k γ x α)) =
      (x γ + x α) / (x γ - x α) := by
  have hu : 2 * ((bnRatParamSum k0 k / k γ) * bnRatTransform k0 k γ x α) =
      Complex.log ((x γ + x α) / (x γ - x α)) := by
    simp only [bnRatTransform_apply, hαγ, ↓reduceIte]; field_simp [hk, hK]
  rw [hu]; exact Complex.exp_log (Complex.slitPlane_ne_zero (bnRatDomain_div_slit hx hαγ))

/-- Nonvanishing of $\cosh((K / k_\gamma) \hat{x}^\alpha)$ for $\alpha \ne \gamma$ on
`bnRatDomain γ`. -/
theorem bnRat_cosh_transform_ne_zero {k0 : ℂ} {k : Fin n → ℂ} {γ α : Fin n}
    (hk : k γ ≠ 0) (hK : bnRatParamSum k0 k ≠ 0) (hαγ : α ≠ γ)
    {x : Fin n → ℂ} (hx : x ∈ bnRatDomain γ) :
    Complex.cosh ((bnRatParamSum k0 k / k γ) * bnRatTransform k0 k γ x α) ≠ 0 := by
  set u := (bnRatParamSum k0 k / k γ) * bnRatTransform k0 k γ x α
  have h2c : 2 * Complex.exp u * Complex.cosh u = Complex.exp (2 * u) + 1 := by
    calc 2 * Complex.exp u * Complex.cosh u = Complex.exp u * (2 * Complex.cosh u) := by ring
      _ = Complex.exp u * (Complex.exp u + Complex.exp (-u)) := by rw [Complex.two_cosh]
      _ = Complex.exp (2 * u) + 1 := by
          rw [mul_add, ← Complex.exp_add, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero,
            two_mul]
  have hsub := Complex.slitPlane_ne_zero (Or.inl (bnRatDomain_gamma_sub_re_pos hx hαγ))
  have hxγ0 := Complex.slitPlane_ne_zero (bnRatDomain_slit hx γ)
  have hne : Complex.exp (2 * u) + 1 ≠ 0 := by
    rw [exp_two_mul_bnRat_eq hk hK hαγ hx,
      show (x γ + x α) / (x γ - x α) + 1 = (2 * x γ) / (x γ - x α) by field_simp [hsub]; ring]
    exact div_ne_zero (mul_ne_zero (by norm_num) hxγ0) hsub
  intro hc0; rw [hc0, mul_zero] at h2c; exact hne h2c.symm

/-- Nonvanishing of $1 - \tanh^2((K / k_\gamma) \hat{x}^\alpha)$ for $\alpha \ne \gamma$ on
`bnRatDomain γ`. -/
theorem bnRat_one_sub_tanh_sq_ne_zero {k0 : ℂ} {k : Fin n → ℂ} {γ α : Fin n}
    (hk : k γ ≠ 0) (hK : bnRatParamSum k0 k ≠ 0) (hαγ : α ≠ γ)
    {x : Fin n → ℂ} (hx : x ∈ bnRatDomain γ) :
    1 - Complex.tanh ((bnRatParamSum k0 k / k γ) * bnRatTransform k0 k γ x α) ^ 2 ≠ 0 := by
  set u := (bnRatParamSum k0 k / k γ) * bnRatTransform k0 k γ x α
  have hc0 := bnRat_cosh_transform_ne_zero hk hK hαγ hx
  rw [Complex.tanh_eq_sinh_div_cosh, div_pow, one_sub_div (pow_ne_zero 2 hc0),
    Complex.cosh_sq_sub_sinh_sq]
  exact one_div_ne_zero (pow_ne_zero 2 hc0)

/-- Coordinate inversion for off-index variables (`\label{thm: Bn rat xinv}`,
`\eqref{eqn: Bn rat xinv1}`):
$x^\alpha = x^\gamma \tanh\bigl(\frac{K}{k_\gamma}\hat{x}^\alpha\bigr)$ for $\alpha \ne \gamma$
on `bnRatDomain γ`. -/
theorem bnRat_coord_inv {k0 : ℂ} {k : Fin n → ℂ} {γ α : Fin n}
    (hk : k γ ≠ 0) (hK : bnRatParamSum k0 k ≠ 0) (hαγ : α ≠ γ)
    {x : Fin n → ℂ} (hx : x ∈ bnRatDomain γ) :
    x α = x γ * Complex.tanh ((bnRatParamSum k0 k / k γ) * bnRatTransform k0 k γ x α) := by
  set u := (bnRatParamSum k0 k / k γ) * bnRatTransform k0 k γ x α
  have hc0 := bnRat_cosh_transform_ne_zero hk hK hαγ hx
  have h2s : 2 * Complex.exp u * Complex.sinh u = Complex.exp (2 * u) - 1 := by
    calc 2 * Complex.exp u * Complex.sinh u = Complex.exp u * (2 * Complex.sinh u) := by ring
      _ = Complex.exp u * (Complex.exp u - Complex.exp (-u)) := by rw [Complex.two_sinh]
      _ = Complex.exp (2 * u) - 1 := by
          rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero,
            two_mul]
  have h2c : 2 * Complex.exp u * Complex.cosh u = Complex.exp (2 * u) + 1 := by
    calc 2 * Complex.exp u * Complex.cosh u = Complex.exp u * (2 * Complex.cosh u) := by ring
      _ = Complex.exp u * (Complex.exp u + Complex.exp (-u)) := by rw [Complex.two_cosh]
      _ = Complex.exp (2 * u) + 1 := by
          rw [mul_add, ← Complex.exp_add, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero,
            two_mul]
  have htanh : Complex.tanh u = (Complex.exp (2 * u) - 1) / (Complex.exp (2 * u) + 1) := by
    rw [Complex.tanh_eq_sinh_div_cosh, ← h2s, ← h2c]; field_simp [Complex.exp_ne_zero u, hc0]
  have hsub := Complex.slitPlane_ne_zero (Or.inl (bnRatDomain_gamma_sub_re_pos hx hαγ))
  have hxγ0 := Complex.slitPlane_ne_zero (bnRatDomain_slit hx γ)
  rw [htanh, exp_two_mul_bnRat_eq hk hK hαγ hx,
    show ((x γ + x α) / (x γ - x α) - 1) / ((x γ + x α) / (x γ - x α) + 1) = x α / x γ by
      field_simp [hsub, hxγ0]; ring,
    mul_div_cancel₀ _ hxγ0]

/-- Logarithmic coordinate inversion for $x^\gamma$ (`\label{thm: Bn rat xinv}`,
`\eqref{eqn: Bn rat xinv2}`):
$\log(x^\gamma) = \hat{x}^\gamma - \sum_{i \ne \gamma} \frac{k_i}{2 K}
\log\bigl(1 - \tanh^2\bigl(\frac{K}{k_\gamma}\hat{x}^i\bigr)\bigr)$ on `bnRatDomain γ`. -/
theorem bnRat_log_coord_gamma {k0 : ℂ} {k : Fin n → ℂ} {γ : Fin n}
    (hk : k γ ≠ 0) (hK : bnRatParamSum k0 k ≠ 0)
    {x : Fin n → ℂ} (hx : x ∈ bnRatDomain γ) :
    Complex.log (x γ) = bnRatTransform k0 k γ x γ -
      ∑ i : Fin n, if i = γ then 0 else
        (k i / (2 * bnRatParamSum k0 k)) *
          Complex.log (1 - Complex.tanh
            ((bnRatParamSum k0 k / k γ) * bnRatTransform k0 k γ x i) ^ 2) := by
  have hxγ0 : x γ ≠ 0 := Complex.slitPlane_ne_zero (bnRatDomain_slit hx γ)
  have hterm : ∀ i : Fin n, (if i = γ then (0 : ℂ) else
      (k i / (2 * bnRatParamSum k0 k)) * Complex.log (x γ ^ 2 - x i ^ 2)) =
      (if i = γ then 0 else (k i / bnRatParamSum k0 k) * Complex.log (x γ)) +
      (if i = γ then 0 else (k i / (2 * bnRatParamSum k0 k)) *
        Complex.log (1 - Complex.tanh
          ((bnRatParamSum k0 k / k γ) * bnRatTransform k0 k γ x i) ^ 2)) := fun i ↦ by
    by_cases hi : i = γ
    · simp [hi]
    · simp only [hi, ↓reduceIte]
      rw [show Complex.tanh ((bnRatParamSum k0 k / k γ) * bnRatTransform k0 k γ x i) =
            x i / x γ by
          rw [bnRat_coord_inv hk hK hi hx, mul_comm (x γ), mul_div_cancel_right₀ _ hxγ0],
        bnRatDomain_log_one_sub_sq_div_eq hx hi, mul_add]
      congr 1; field_simp [hK]
  have hsum : k0 + k γ + ∑ i : Fin n, (if i = γ then 0 else k i) = bnRatParamSum k0 k := by
    have hsplit : ∀ i : Fin n, k i = (if i = γ then k γ else 0) + (if i = γ then 0 else k i) :=
      fun i ↦ by by_cases hi : i = γ <;> simp [hi]
    rw [bnRatParamSum_def, Finset.sum_congr rfl fun i _ ↦ hsplit i, Finset.sum_add_distrib]
    simp; ring
  have hhat : bnRatTransform k0 k γ x γ =
      ((k0 + k γ + ∑ i : Fin n, if i = γ then 0 else k i) / bnRatParamSum k0 k) *
        Complex.log (x γ) +
      ∑ i : Fin n, if i = γ then 0 else
        (k i / (2 * bnRatParamSum k0 k)) *
          Complex.log (1 - Complex.tanh
            ((bnRatParamSum k0 k / k γ) * bnRatTransform k0 k γ x i) ^ 2) := by
    rw [bnRatTransform_apply]; simp only [↓reduceIte]
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_add_distrib]
    have hs : (∑ i : Fin n, if i = γ then (0 : ℂ) else
        (k i / bnRatParamSum k0 k) * Complex.log (x γ)) =
        ((∑ i : Fin n, if i = γ then 0 else k i) / bnRatParamSum k0 k) * Complex.log (x γ) := by
      simp_rw [div_eq_mul_inv]; rw [Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by by_cases hi : i = γ <;> simp [hi]
    rw [← add_assoc, hs, ← add_mul, ← add_div, add_assoc]
  rw [hhat, hsum, div_self hK, one_mul, add_sub_cancel_right]

/-! ### Differentiability and Jacobian Invertibility of `bnRatTransform` -/

private noncomputable def bnRatTransformDeriv (k0 : ℂ) (k : Fin n → ℂ) (γ : Fin n)
    (x : Fin n → ℂ) : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) :=
  let K := bnRatParamSum k0 k
  let P : Fin n → (Fin n → ℂ) →L[ℂ] ℂ := fun i ↦ ContinuousLinearMap.proj i
  ContinuousLinearMap.pi fun α ↦
    if α = γ then
      ((k0 + k γ) / K / x γ) • P γ +
        ∑ i : Fin n, if i = γ then 0 else
          (k i / (2 * K)) • ((1 / (x γ + x i)) • (P γ + P i) +
            (1 / (x γ - x i)) • (P γ - P i))
    else
      (k γ / (2 * K)) • ((1 / (x γ + x α)) • (P γ + P α) -
        (1 / (x γ - x α)) • (P γ - P α))

private lemma bnRatTransformDeriv_apply_gamma (k0 : ℂ) (k : Fin n → ℂ) (γ : Fin n)
    (x v : Fin n → ℂ) :
    bnRatTransformDeriv k0 k γ x v γ =
      ((k0 + k γ) / bnRatParamSum k0 k / x γ) * v γ +
        ∑ i : Fin n, if i = γ then 0 else
          (k i / (2 * bnRatParamSum k0 k)) * (1 / (x γ + x i) * (v γ + v i) +
            1 / (x γ - x i) * (v γ - v i)) := by
  let P : Fin n → (Fin n → ℂ) →L[ℂ] ℂ := fun i ↦ ContinuousLinearMap.proj i
  change (ContinuousLinearMap.pi fun α ↦
    if α = γ then
      ((k0 + k γ) / bnRatParamSum k0 k / x γ) • P γ +
        ∑ i : Fin n, if i = γ then 0 else
          (k i / (2 * bnRatParamSum k0 k)) • ((1 / (x γ + x i)) • (P γ + P i) +
            (1 / (x γ - x i)) • (P γ - P i))
    else
      (k γ / (2 * bnRatParamSum k0 k)) • ((1 / (x γ + x α)) • (P γ + P α) -
        (1 / (x γ - x α)) • (P γ - P α))) v γ = _
  simp only [ContinuousLinearMap.pi_apply, ↓reduceIte, add_apply, smul_apply, sum_apply,
    smul_eq_mul]
  rw [show P γ v = v γ from rfl]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i = γ
  · simp [hi]
  · simp only [hi, ↓reduceIte, smul_apply, add_apply, sub_apply, smul_eq_mul]
    simp only [P, ContinuousLinearMap.proj_apply]

private lemma hasFDerivAt_bnRatTransform (k0 : ℂ) (k : Fin n → ℂ) (γ : Fin n)
    {x : Fin n → ℂ} (hx : x ∈ bnRatDomain γ) :
    HasFDerivAt (bnRatTransform k0 k γ) (bnRatTransformDeriv k0 k γ x) x := by
  let K := bnRatParamSum k0 k
  let P : Fin n → (Fin n → ℂ) →L[ℂ] ℂ := fun i ↦ ContinuousLinearMap.proj i
  change HasFDerivAt (fun y α ↦ bnRatTransform k0 k γ y α) (bnRatTransformDeriv k0 k γ x) x
  dsimp only [bnRatTransformDeriv]
  rw [hasFDerivAt_pi]; intro α; by_cases hαγ : α = γ
  · subst hαγ
    have hlogγ := ((Complex.hasStrictDerivAt_log
      (bnRatDomain_slit hx α)).hasDerivAt).comp_hasFDerivAt x (P α).hasFDerivAt
    have hsum : HasFDerivAt (fun y : Fin n → ℂ ↦
        ∑ i : Fin n, if i = α then 0 else (k i / (2 * K)) * Complex.log (y α ^ 2 - y i ^ 2))
        (∑ i : Fin n, if i = α then 0 else
          (k i / (2 * K)) • ((1 / (x α + x i)) • (P α + P i) +
            (1 / (x α - x i)) • (P α - P i))) x := by
      refine HasFDerivAt.fun_sum fun i _ ↦ ?_; by_cases hi : i = α
      · simp only [hi, ↓reduceIte]; exact hasFDerivAt_const 0 x
      · simp only [hi, ↓reduceIte]
        have hadd := ((Complex.hasStrictDerivAt_log
          (bnRatDomain_add_slit hx α i)).hasDerivAt).comp_hasFDerivAt x
          ((P α).hasFDerivAt.add (P i).hasFDerivAt)
        have hsub := ((Complex.hasStrictDerivAt_log
          (bnRatDomain_sub_slit hx (Ne.symm hi))).hasDerivAt).comp_hasFDerivAt x
          ((P α).hasFDerivAt.sub (P i).hasFDerivAt)
        have hev : (fun y : Fin n → ℂ ↦ (k i / (2 * K)) * Complex.log (y α ^ 2 - y i ^ 2)) =ᶠ[𝓝 x]
            fun y ↦ (k i / (2 * K)) * (Complex.log (y α + y i) + Complex.log (y α - y i)) := by
          filter_upwards [(isOpen_bnRatDomain α).mem_nhds hx] with y hy
          rw [bnRatDomain_log_sq_sub_sq hy hi]
        refine (((hadd.add hsub).const_mul (k i / (2 * K))).congr_of_eventuallyEq
          hev).congr_fderiv ?_
        ext v; simp [P, one_div]
    refine (((hlogγ.const_mul ((k0 + k α) / K)).add hsum).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by simp [bnRatTransform_apply, P, K])).congr_fderiv ?_
    ext v; simp [P, K, one_div]; ring
  · have hadd := ((Complex.hasStrictDerivAt_log
        (bnRatDomain_add_slit hx γ α)).hasDerivAt).comp_hasFDerivAt x
        ((P γ).hasFDerivAt.add (P α).hasFDerivAt)
    have hsub := ((Complex.hasStrictDerivAt_log
        (bnRatDomain_sub_slit hx (Ne.symm hαγ))).hasDerivAt).comp_hasFDerivAt x
        ((P γ).hasFDerivAt.sub (P α).hasFDerivAt)
    have hev : (fun y : Fin n → ℂ ↦ bnRatTransform k0 k γ y α) =ᶠ[𝓝 x]
        fun y ↦ (k γ / (2 * K)) * (Complex.log (y γ + y α) - Complex.log (y γ - y α)) := by
      filter_upwards [(isOpen_bnRatDomain γ).mem_nhds hx] with y hy
      simp [bnRatTransform_apply, hαγ, bnRatDomain_log_gamma_sub_div hy hαγ, K]
    refine (((hadd.sub hsub).const_mul (k γ / (2 * K))).congr_of_eventuallyEq hev).congr_fderiv
      ?_
    ext v; simp [hαγ, P, K, one_div]

/-- `bnRatTransform k0 k γ` is complex-differentiable on `bnRatDomain γ`. -/
theorem differentiableOn_bnRatTransform {k0 : ℂ} {k : Fin n → ℂ} {γ : Fin n} :
    DifferentiableOn ℂ (bnRatTransform k0 k γ) (bnRatDomain γ) := fun _ hx ↦
  (hasFDerivAt_bnRatTransform k0 k γ hx).differentiableAt.differentiableWithinAt

/-- Invertibility of the Jacobian matrix of `bnRatTransform k0 k γ` on `bnRatDomain γ`. -/
theorem isUnit_fderiv_bnRatTransform_det {k0 : ℂ} {k : Fin n → ℂ} {γ : Fin n}
    (hk : ∀ i, k i ≠ 0) (hK : bnRatParamSum k0 k ≠ 0)
    {x : Fin n → ℂ} (hx : x ∈ bnRatDomain γ) :
    IsUnit (LinearMap.toMatrix' (fderiv ℂ (bnRatTransform k0 k γ) x).toLinearMap).det := by
  have hfd := (hasFDerivAt_bnRatTransform k0 k γ hx).fderiv
  have hxγ0 := Complex.slitPlane_ne_zero (bnRatDomain_slit hx γ)
  have hinj : Function.Injective (fderiv ℂ (bnRatTransform k0 k γ) x).toLinearMap := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']; intro v hv
    have hv_apply : ∀ α : Fin n, bnRatTransformDeriv k0 k γ x v α = 0 := fun α ↦ by
      have hcon := congrFun hv α
      change (fderiv ℂ (bnRatTransform k0 k γ) x) v α = 0 at hcon
      rwa [hfd] at hcon
    have hvi : ∀ i : Fin n, i ≠ γ → v i = (x i / x γ) * v γ := fun i hi ↦ by
      have h0 := hv_apply i
      have had := Complex.slitPlane_ne_zero (bnRatDomain_add_slit hx γ i)
      have hsb := Complex.slitPlane_ne_zero (bnRatDomain_sub_slit hx (Ne.symm hi))
      simp only [bnRatTransformDeriv, hi, ↓reduceIte, ContinuousLinearMap.pi_apply, smul_apply,
        sub_apply, add_apply, ContinuousLinearMap.proj_apply, smul_eq_mul] at h0
      have h2 := (mul_eq_zero.mp h0).resolve_left
        (div_ne_zero (hk γ) (mul_ne_zero (by norm_num) hK))
      have hmul : ((x γ + x i) * (x γ - x i)) * (1 / (x γ + x i) * (v γ + v i) -
          1 / (x γ - x i) * (v γ - v i)) = 2 * (x γ * v i - x i * v γ) := by
        field_simp [had, hsb]; ring
      rw [h2, mul_zero] at hmul
      have hnum : x γ * v i = x i * v γ := sub_eq_zero.mp ((mul_eq_zero.mp hmul.symm).resolve_left
        (by norm_num))
      calc v i = (x γ * v i) / x γ := (mul_div_cancel_left₀ _ hxγ0).symm
        _ = (x i * v γ) / x γ := by rw [hnum]
        _ = (x i / x γ) * v γ := by ring
    have hγ0 : v γ = 0 := by
      have h0 := hv_apply γ
      rw [bnRatTransformDeriv_apply_gamma] at h0
      have hterm : ∀ i : Fin n, (if i = γ then (0 : ℂ) else
          k i / (2 * bnRatParamSum k0 k) * (1 / (x γ + x i) * (v γ + v i) +
            1 / (x γ - x i) * (v γ - v i))) =
          if i = γ then 0 else (k i / bnRatParamSum k0 k) * (v γ / x γ) := fun i ↦ by
        by_cases hi : i = γ
        · simp [hi]
        · simp only [hi, ↓reduceIte]
          have had := Complex.slitPlane_ne_zero (bnRatDomain_add_slit hx γ i)
          have hsb := Complex.slitPlane_ne_zero (bnRatDomain_sub_slit hx (Ne.symm hi))
          rw [hvi i hi]; field_simp [hK, hxγ0, had, hsb]; ring
      rw [Finset.sum_congr rfl fun i _ ↦ hterm i] at h0
      have hKeq : k0 + k γ + ∑ i : Fin n, (if i = γ then 0 else k i) = bnRatParamSum k0 k := by
        have hsplit : ∀ i : Fin n, k i =
            (if i = γ then k γ else 0) + (if i = γ then 0 else k i) := fun i ↦ by
          by_cases hi : i = γ <;> simp [hi]
        rw [bnRatParamSum_def, Finset.sum_congr rfl fun i _ ↦ hsplit i, Finset.sum_add_distrib]
        simp; ring
      have hsum' : (∑ i : Fin n, if i = γ then (0 : ℂ) else
          (k i / bnRatParamSum k0 k) * (v γ / x γ)) =
          ((∑ i : Fin n, if i = γ then 0 else k i) / bnRatParamSum k0 k) * (v γ / x γ) := by
        simp_rw [div_eq_mul_inv]; rw [Finset.sum_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ by by_cases hi : i = γ <;> simp [hi]
      rw [hsum', show (k0 + k γ) / bnRatParamSum k0 k / x γ * v γ =
          ((k0 + k γ) / bnRatParamSum k0 k) * (v γ / x γ) by ring,
        ← add_mul, ← add_div, hKeq, div_self hK, one_mul] at h0
      exact (div_eq_zero_iff.mp h0).resolve_right hxγ0
    ext α; by_cases hα : α = γ
    · subst hα; exact hγ0
    · rw [hvi α hα, hγ0, mul_zero]; rfl
  refine isUnit_iff_ne_zero.mpr fun h0 ↦ ?_
  obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  rw [LinearMap.toMatrix'_mulVec] at hv0
  exact hv_ne (hinj (hv0.trans (map_zero _).symm))

end BnRationalCoords

end Papers.arxiv_2407_20349
