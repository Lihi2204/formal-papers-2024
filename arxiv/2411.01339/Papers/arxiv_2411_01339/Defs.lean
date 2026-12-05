module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pham Viet Hai, Waleed Noor, Osmar Reis
   Severiano, "Cyclicity of composition operators on the Paley-Wiener spaces", arXiv:2411.01339,
   https://arxiv.org/abs/2411.01339v1, DOI: https://doi.org/10.5802/crmath.765. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.PaleyWienerSpace
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Affine Symbols and Composition Operators on Paley–Wiener Spaces

This module formalizes the preliminary definitions and basic operator identities for bounded
composition operators $C_\phi f = f \circ \phi$ induced by affine symbols $\phi(z) = a z + b$
($a \in \mathbb{R}$, $0 < |a| \le 1$, $b \in \mathbb{C}$) on the Paley–Wiener spaces $B^2_\sigma$
(`MeasureTheory.PaleyWienerSpace`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2411_01339.affineSymbol`: the affine self-map $\phi(z) = a z + b$ on
  $\mathbb{C}$, with composition, regularity, closed-form iterate formula `affineSymbol_iterate`,
  shift helper `iterateShift`, and `attractiveFixedPoint` convergence
  `tendsto_affineSymbol_iterate_attractiveFixedPoint`.
- `Papers.arxiv_2411_01339.compOp`: the bounded linear composition operator
  $C_\phi : B^2_\sigma \to B^2_\sigma$ for $0 \le \sigma$, $a \ne 0$, $|a| \le 1$, and
  $b \in \mathbb{C}$, together with `compOp_apply`, `compOp_one_zero`, `compOp_comp`,
  `compOp_pow`, `compOp_pow_apply`, and `compOp_neg_one_sq`.
- Reproducing-kernel actions: `adjoint_compOp_reproducingKernel`
  ($C_\phi^\dagger k_w = k_{\phi(w)}$), `adjoint_compOp_pow_reproducingKernel`
  ($(C_\phi^\dagger)^n k_w = k_{\phi^{[n]}(w)}$), `compOp_reproducingKernel_one`
  ($C_{z+b} k_w = k_{w - \overline{b}}$), and `compOp_pow_reproducingKernel_one`
  ($C_{z+b}^n k_w = k_{w - n\overline{b}}$).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2411.01339v1`), Section 1 and
Section 2.2:
- Equations `\eqref{b1}`, `\eqref{symbol}` (`main.tex:133, 248`): `affineSymbol`, `compOp`.
- Equation `\eqref{iterate}` and fixed-point convergence (`main.tex:252–258`): `iterateShift`,
  `affineSymbol_iterate`, `attractiveFixedPoint`,
  `tendsto_affineSymbol_iterate_attractiveFixedPoint`, `compOp_pow`.
- Reproducing-kernel identities (`main.tex:251, 475, 531`): `adjoint_compOp_reproducingKernel`,
  `adjoint_compOp_pow_reproducingKernel`, `compOp_reproducingKernel_one`,
  `compOp_pow_reproducingKernel_one`.

## Formalization Notes

None in the definitions and identities formalized in this module (see
`README.md#formalization-notes` for paper-wide
notes).
-/

public section
noncomputable section

namespace Papers.arxiv_2411_01339

open ContinuousLinearMap Filter MeasureTheory Metric Real Set
open scoped ContinuousLinearMap ENNReal InnerProductSpace Topology

/-! ### 1. Affine Symbols, Iterates, and Attractive Fixed Point -/

/-- The affine symbol $\phi(z) = a z + b$ on $\mathbb{C}$ with real dilation $a \in \mathbb{R}$
and complex translation $b \in \mathbb{C}$. -/
def affineSymbol (a : ℝ) (b : ℂ) (z : ℂ) : ℂ :=
  (a : ℂ) * z + b

theorem affineSymbol_def (a : ℝ) (b : ℂ) :
    affineSymbol a b = fun z : ℂ ↦ (a : ℂ) * z + b := by
  unfold affineSymbol; rfl

@[simp, grind =]
theorem affineSymbol_apply (a : ℝ) (b : ℂ) (z : ℂ) :
    affineSymbol a b z = (a : ℂ) * z + b := by
  unfold affineSymbol; rfl

/-- The identity affine symbol $\phi(z) = 1 \cdot z + 0 = z$. -/
@[simp]
theorem affineSymbol_one_zero : affineSymbol 1 0 = id := by
  ext z; simp

/-- Composition of two affine symbols multiplies dilations and transforms translations. -/
theorem affineSymbol_comp (a₁ : ℝ) (b₁ : ℂ) (a₂ : ℝ) (b₂ : ℂ) (z : ℂ) :
    affineSymbol a₁ b₁ (affineSymbol a₂ b₂ z) =
      affineSymbol (a₁ * a₂) ((a₁ : ℂ) * b₂ + b₁) z := by
  simp only [affineSymbol_apply, Complex.ofReal_mul]; ring

/-- Function-level composition law for affine symbols. -/
theorem affineSymbol_comp_eq (a₁ : ℝ) (b₁ : ℂ) (a₂ : ℝ) (b₂ : ℂ) :
    affineSymbol a₁ b₁ ∘ affineSymbol a₂ b₂ =
      affineSymbol (a₁ * a₂) ((a₁ : ℂ) * b₂ + b₁) := by
  ext z; exact affineSymbol_comp a₁ b₁ a₂ b₂ z

/-- Every affine symbol $\phi(z) = a z + b$ is entire on $\mathbb{C}$. -/
theorem differentiable_affineSymbol (a : ℝ) (b : ℂ) :
    Differentiable ℂ (affineSymbol a b) := by
  rw [affineSymbol_def]
  exact (differentiable_id.const_mul (a : ℂ)).add (differentiable_const b)

/-- Every affine symbol $\phi(z) = a z + b$ is continuous on $\mathbb{C}$. -/
theorem continuous_affineSymbol (a : ℝ) (b : ℂ) :
    Continuous (affineSymbol a b) :=
  (differentiable_affineSymbol a b).continuous

/-- For $a = -1$, every affine reflection $\phi(z) = -z + b$ is an involution on $\mathbb{C}$. -/
theorem affineSymbol_neg_one_involutive (b : ℂ) :
    Function.Involutive (affineSymbol (-1) b) := fun z ↦ by
  simp [affineSymbol_apply]

/-- For $a \ne 0$, the affine symbol $\phi(z) = a z + b$ is bijective on $\mathbb{C}$ with inverse
$w \mapsto a^{-1} w - a^{-1} b$. -/
theorem bijective_affineSymbol {a : ℝ} (ha : a ≠ 0) (b : ℂ) :
    Function.Bijective (affineSymbol a b) := by
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  refine Function.bijective_iff_has_inverse.mpr ⟨affineSymbol a⁻¹ (-(b / (a : ℂ))), ?_, ?_⟩
  · intro z; simp only [affineSymbol_apply, Complex.ofReal_inv]; field_simp [haC]; ring
  · intro z; simp only [affineSymbol_apply, Complex.ofReal_inv]; field_simp [haC]; ring

/-- The translation term of the $n$-th iterate
$\phi^{[n]}(z) = a^n z + \mathrm{iterateShift}(a,b,n)$ of $\phi(z) = a z + b$: equal to $n b$
when $a = 1$, and $\frac{1 - a^n}{1 - a} b$ when $a \ne 1$. -/
def iterateShift (a : ℝ) (b : ℂ) (n : ℕ) : ℂ :=
  if a = 1 then (n : ℂ) * b else ((1 - (a : ℂ) ^ n) / (1 - (a : ℂ))) * b

theorem iterateShift_def (a : ℝ) (b : ℂ) (n : ℕ) :
    iterateShift a b n =
      if a = 1 then (n : ℂ) * b else ((1 - (a : ℂ) ^ n) / (1 - (a : ℂ))) * b := by
  unfold iterateShift; rfl

@[simp, grind =]
theorem iterateShift_zero (a : ℝ) (b : ℂ) : iterateShift a b 0 = 0 := by
  rw [iterateShift_def]; split_ifs <;> simp

@[simp, grind =]
theorem iterateShift_one_right (a : ℝ) (b : ℂ) : iterateShift a b 1 = b := by
  rw [iterateShift_def]
  split_ifs with ha
  · simp
  · have hsub : 1 - (a : ℂ) ≠ 0 := sub_ne_zero.mpr fun h ↦ ha (Complex.ofReal_injective h.symm)
    rw [pow_one, div_self hsub, one_mul]

@[simp, grind =]
theorem iterateShift_of_eq_one (b : ℂ) (n : ℕ) :
    iterateShift 1 b n = (n : ℂ) * b := by
  simp [iterateShift_def]

/-- Closed-form expression for `iterateShift` when $a \ne 1$. -/
theorem iterateShift_of_ne_one {a : ℝ} (ha : a ≠ 1) (b : ℂ) (n : ℕ) :
    iterateShift a b n = ((1 - (a : ℂ) ^ n) / (1 - (a : ℂ))) * b := by
  rw [iterateShift_def, ite_eq_right_iff.mpr fun h ↦ (ha h).elim]

/-- Step recurrence
$\mathrm{iterateShift}(a, b, n + 1) = a \cdot \mathrm{iterateShift}(a, b, n) + b$. -/
theorem iterateShift_succ (a : ℝ) (b : ℂ) (n : ℕ) :
    iterateShift a b (n + 1) = (a : ℂ) * iterateShift a b n + b := by
  by_cases ha : a = 1
  · subst ha; simp [add_mul]
  · simp only [iterateShift_of_ne_one ha]
    have hsub : 1 - (a : ℂ) ≠ 0 := sub_ne_zero.mpr fun h ↦ ha (Complex.ofReal_injective h.symm)
    field_simp [hsub]
    ring

/-- The $n$-th iterate of $\phi(z) = a z + b$ is the affine symbol with dilation $a^n$ and shift
`iterateShift a b n`. -/
theorem affineSymbol_iterate_eq_affineSymbol (a : ℝ) (b : ℂ) (n : ℕ) :
    (affineSymbol a b)^[n] = affineSymbol (a ^ n) (iterateShift a b n) := by
  induction n with
  | zero =>
    ext z; simp
  | succ n ih =>
    ext z
    rw [Function.iterate_succ_apply', ih, affineSymbol_comp, mul_comm a (a ^ n), ← pow_succ,
      iterateShift_succ]

/-- Closed-form formula for the $n$-th iterate $\phi^{[n]}(z)$ of $\phi(z) = a z + b$:
$z + n b$ if $a = 1$, and $a^n z + \frac{1 - a^n}{1 - a} b$ if $a \ne 1$. -/
theorem affineSymbol_iterate (a : ℝ) (b : ℂ) (n : ℕ) (z : ℂ) :
    (affineSymbol a b)^[n] z =
      if a = 1 then z + (n : ℂ) * b
      else (a : ℂ) ^ n * z + ((1 - (a : ℂ) ^ n) / (1 - (a : ℂ))) * b := by
  rw [affineSymbol_iterate_eq_affineSymbol, affineSymbol_apply, iterateShift_def]
  split_ifs with ha
  · subst ha; simp
  · simp [Complex.ofReal_pow]

@[simp, grind =]
theorem affineSymbol_iterate_one (b : ℂ) (n : ℕ) (z : ℂ) :
    (affineSymbol 1 b)^[n] z = z + (n : ℂ) * b := by
  simp [affineSymbol_iterate]

/-- Closed-form iterate formula for $\phi(z) = a z + b$ when $a \ne 1$. -/
theorem affineSymbol_iterate_of_ne_one {a : ℝ} (ha : a ≠ 1) (b : ℂ) (n : ℕ) (z : ℂ) :
    (affineSymbol a b)^[n] z =
      (a : ℂ) ^ n * z + ((1 - (a : ℂ) ^ n) / (1 - (a : ℂ))) * b := by
  rw [affineSymbol_iterate, ite_eq_right_iff.mpr fun h ↦ (ha h).elim]

/-- The fixed point $\alpha = \frac{b}{1 - a}$ of the affine symbol $\phi(z) = a z + b$
for $a \ne 1$. -/
def attractiveFixedPoint (a : ℝ) (b : ℂ) : ℂ :=
  b / (1 - (a : ℂ))

theorem attractiveFixedPoint_def (a : ℝ) (b : ℂ) :
    attractiveFixedPoint a b = b / (1 - (a : ℂ)) := by
  unfold attractiveFixedPoint; rfl

/-- When $a \ne 1$, `attractiveFixedPoint a b` is fixed by `affineSymbol a b`. -/
theorem affineSymbol_attractiveFixedPoint {a : ℝ} (ha : a ≠ 1) (b : ℂ) :
    affineSymbol a b (attractiveFixedPoint a b) = attractiveFixedPoint a b := by
  rw [affineSymbol_apply, attractiveFixedPoint_def]
  have hsub : 1 - (a : ℂ) ≠ 0 := sub_ne_zero.mpr fun h ↦ ha (Complex.ofReal_injective h.symm)
  field_simp [hsub]
  ring

/-- When $a \ne 1$, `attractiveFixedPoint a b` is the unique fixed point of `affineSymbol a b`
in $\mathbb{C}$. -/
theorem affineSymbol_eq_self_iff {a : ℝ} (ha : a ≠ 1) (b z : ℂ) :
    affineSymbol a b z = z ↔ z = attractiveFixedPoint a b := by
  rw [affineSymbol_apply, attractiveFixedPoint_def]
  have hsub : 1 - (a : ℂ) ≠ 0 := sub_ne_zero.mpr fun h ↦ ha (Complex.ofReal_injective h.symm)
  constructor
  · intro hz
    have hmul : (1 - (a : ℂ)) * z = b := by linear_combination -hz
    exact eq_div_of_mul_eq hsub (by rw [mul_comm]; exact hmul)
  · rintro rfl; field_simp [hsub]; ring

/-- When $|a| < 1$, the iterates $\phi^{[n]}(z)$ of $\phi(z) = a z + b$ converge as
$n \to \infty$ to the attractive fixed point $\alpha = \frac{b}{1 - a}$ for every
$z \in \mathbb{C}$. -/
theorem tendsto_affineSymbol_iterate_attractiveFixedPoint {a : ℝ} (ha : |a| < 1) (b z : ℂ) :
    Tendsto (fun n : ℕ ↦ (affineSymbol a b)^[n] z) atTop (𝓝 (attractiveFixedPoint a b)) := by
  have ha1 : a ≠ 1 := fun h ↦ by subst h; norm_num at ha
  simp_rw [affineSymbol_iterate_of_ne_one ha1]
  have hnorm : ‖(a : ℂ)‖ < 1 := by simpa [Complex.norm_real] using ha
  have hpow : Tendsto (fun n : ℕ ↦ (a : ℂ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one hnorm
  have hlim : (0 : ℂ) * z + ((1 - 0) / (1 - (a : ℂ))) * b = attractiveFixedPoint a b := by
    rw [attractiveFixedPoint_def]; ring
  rw [← hlim]
  exact (hpow.mul_const z).add
    (((tendsto_const_nhds.sub hpow).div_const (1 - (a : ℂ))).mul_const b)

/-! ### 2. Bounded Composition Operator on `PaleyWienerSpace σ` -/

private lemma norm_exp_I_mul_le_of_mem_Icc {σ : ℝ} (b : ℂ) {t : ℝ} (ht : t ∈ Icc (-σ) σ) :
    ‖Complex.exp (Complex.I * b * (t : ℂ))‖ ≤ Real.exp (σ * |b.im|) := by
  rw [Complex.norm_exp]
  have hre : (Complex.I * b * (t : ℂ)).re = -(b.im * t) := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [hre]
  refine Real.exp_le_exp.mpr ?_
  calc -(b.im * t) ≤ |-(b.im * t)| := le_abs_self _
    _ = |b.im| * |t| := by rw [abs_neg, abs_mul]
    _ ≤ |b.im| * σ := mul_le_mul_of_nonneg_left (abs_le.mpr ht) (abs_nonneg _)
    _ = σ * |b.im| := mul_comm _ _

private lemma memLp_exp_mul_paleyWienerFourier {σ : ℝ} (hσ : 0 ≤ σ) (b : ℂ)
    (f : PaleyWienerSpace σ) :
    MemLp (fun t : ℝ ↦ Complex.exp (Complex.I * b * (t : ℂ)) *
        PaleyWienerSpace.paleyWienerFourier hσ f t)
      2 (volume.restrict (Icc (-σ) σ)) := by
  let F := PaleyWienerSpace.paleyWienerFourier hσ f
  refine ((Lp.memLp F).norm.const_mul (Real.exp (σ * |b.im|))).mono'
    ((Continuous.aestronglyMeasurable (by fun_prop)).mul (Lp.aestronglyMeasurable F)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (norm_exp_I_mul_le_of_mem_Icc b ht) (norm_nonneg _)

private lemma norm_toLp_exp_mul_paleyWienerFourier_le {σ : ℝ} (hσ : 0 ≤ σ) (b : ℂ)
    (f : PaleyWienerSpace σ) :
    ‖(memLp_exp_mul_paleyWienerFourier hσ b f).toLp _‖ ≤ Real.exp (σ * |b.im|) * ‖f‖ := by
  let μ : Measure ℝ := volume.restrict (Icc (-σ) σ)
  let F := PaleyWienerSpace.paleyWienerFourier hσ f
  let G := (memLp_exp_mul_paleyWienerFourier hσ b f).toLp _
  have hsq : ‖G‖ ^ 2 ≤ (Real.exp (σ * |b.im|) * ‖F‖) ^ 2 := by
    have hlp_sq : ∀ u : Lp ℂ 2 μ, ‖u‖ ^ 2 = ∫ t in Icc (-σ) σ, ‖u t‖ ^ 2 := fun u ↦ by
      rw [(inner_self_eq_norm_sq (𝕜 := ℂ) u).symm, L2.inner_def,
        ← integral_re (L2.integrable_inner u u)]
      exact integral_congr_ae (.of_forall fun t ↦ inner_self_eq_norm_sq (𝕜 := ℂ) (u t))
    rw [hlp_sq G, mul_pow, hlp_sq F, ← integral_const_mul]
    refine integral_mono_ae (Lp.memLp G).norm.integrable_sq
      ((Lp.memLp F).norm.integrable_sq.const_mul _) ?_
    filter_upwards [(memLp_exp_mul_paleyWienerFourier hσ b f).coeFn_toLp,
      ae_restrict_mem measurableSet_Icc] with t htG ht
    rw [htG, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (norm_exp_I_mul_le_of_mem_Icc b ht) 2) (sq_nonneg _)
  have hnonneg : 0 ≤ Real.exp (σ * |b.im|) * ‖F‖ := by positivity
  exact (abs_le_of_sq_le_sq' hsq hnonneg).2.trans_eq
    (by rw [(PaleyWienerSpace.paleyWienerFourier hσ).norm_map])

private def shiftPaleyWiener {σ : ℝ} (hσ : 0 ≤ σ) (b : ℂ) (f : PaleyWienerSpace σ) :
    PaleyWienerSpace σ :=
  PaleyWienerSpace.paleyWienerFourierInv hσ ((memLp_exp_mul_paleyWienerFourier hσ b f).toLp _)

private lemma shiftPaleyWiener_apply {σ : ℝ} (hσ : 0 ≤ σ) (b : ℂ) (f : PaleyWienerSpace σ)
    (z : ℂ) : shiftPaleyWiener hσ b f z = f (z + b) := by
  dsimp only [shiftPaleyWiener]
  rw [PaleyWienerSpace.paleyWienerFourierInv_apply,
    PaleyWienerSpace.apply_eq_integral_paleyWienerFourier hσ f (z + b)]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [(memLp_exp_mul_paleyWienerFourier hσ b f).coeFn_toLp] with t ht
  rw [ht, mul_right_comm, ← Complex.exp_add, mul_comm (Complex.exp _) _]
  congr 2; ring

private lemma memLp_comp_affineSymbol {σ : ℝ} (hσ : 0 ≤ σ) {a : ℝ} (ha0 : a ≠ 0) (b : ℂ)
    (f : PaleyWienerSpace σ) :
    MemLp (fun x : ℝ ↦ f (affineSymbol a b x)) 2 volume := by
  have hcont : Continuous (fun x : ℝ ↦ f (affineSymbol a b x)) :=
    f.continuous.comp ((continuous_affineSymbol a b).comp Complex.continuous_ofReal)
  refine (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).mpr ?_
  have hint := (shiftPaleyWiener hσ b f).memLp.norm.integrable_sq.comp_mul_left' ha0
  refine hint.congr (.of_forall fun x ↦ ?_)
  dsimp only
  rw [shiftPaleyWiener_apply hσ b f (a * x : ℝ), Complex.ofReal_mul, affineSymbol_apply]

private def compPaleyWiener {σ : ℝ} (hσ : 0 ≤ σ) {a : ℝ} (ha0 : a ≠ 0) (ha1 : |a| ≤ 1) (b : ℂ)
    (f : PaleyWienerSpace σ) : PaleyWienerSpace σ where
  toFun z := f (affineSymbol a b z)
  differentiable' := f.differentiable.comp (differentiable_affineSymbol a b)
  hasExponentialTypeLE' := by
    have hcomp := f.hasExponentialTypeLE.comp_affine hσ (a : ℂ) b
    have hle : ‖(a : ℂ)‖ * σ ≤ σ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_right ha1 hσ).trans_eq (one_mul σ)
    simpa [affineSymbol_def] using hcomp.mono hle
  memLp' := memLp_comp_affineSymbol hσ ha0 b f

private lemma norm_compPaleyWiener_le {σ : ℝ} (hσ : 0 ≤ σ) {a : ℝ} (ha0 : a ≠ 0) (ha1 : |a| ≤ 1)
    (b : ℂ) (f : PaleyWienerSpace σ) :
    ‖compPaleyWiener hσ ha0 ha1 b f‖ ≤ |a| ^ (-(1 / 2 : ℝ)) * Real.exp (σ * |b.im|) * ‖f‖ := by
  let g := compPaleyWiener hσ ha0 ha1 b f
  let s := shiftPaleyWiener hσ b f
  have hs_norm : ‖s‖ ≤ Real.exp (σ * |b.im|) * ‖f‖ := by
    have heq : s = (PaleyWienerSpace.paleyWienerFourier hσ).symm
        ((memLp_exp_mul_paleyWienerFourier hσ b f).toLp _) := by
      ext z; simp [s, shiftPaleyWiener]
    rw [heq, LinearIsometryEquiv.norm_map]
    exact norm_toLp_exp_mul_paleyWienerFourier_le hσ b f
  have hg_sq : ‖g‖ ^ 2 = |a|⁻¹ * ‖s‖ ^ 2 := by
    rw [g.norm_sq_eq_integral, s.norm_sq_eq_integral]
    have hfun : (fun x : ℝ ↦ ‖g x‖ ^ 2) = fun x : ℝ ↦ ‖s ((a * x : ℝ) : ℂ)‖ ^ 2 := by
      ext x
      change ‖f (affineSymbol a b x)‖ ^ 2 = ‖s ((a * x : ℝ) : ℂ)‖ ^ 2
      rw [shiftPaleyWiener_apply hσ b f (a * x : ℝ), Complex.ofReal_mul, affineSymbol_apply]
    rw [hfun, Measure.integral_comp_mul_left (fun y : ℝ ↦ ‖s y‖ ^ 2) a, abs_inv, smul_eq_mul]
  have hpow_sq : (|a| ^ (-(1 / 2 : ℝ))) ^ 2 = |a|⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg a),
      show -(1 / 2 : ℝ) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
  have hbound_sq : ‖g‖ ^ 2 ≤ (|a| ^ (-(1 / 2 : ℝ)) * Real.exp (σ * |b.im|) * ‖f‖) ^ 2 := by
    rw [hg_sq, mul_assoc, mul_pow, hpow_sq]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg s) hs_norm 2) (inv_nonneg.mpr (abs_nonneg a))
  exact (abs_le_of_sq_le_sq' hbound_sq (by positivity)).2

/-- The bounded linear composition operator $C_\phi : B^2_\sigma \to B^2_\sigma$ acting by
$(C_\phi f)(z) = f(\phi(z)) = f(a z + b)$ on `PaleyWienerSpace σ` for $0 \le \sigma$,
$a \in \mathbb{R}$ with $a \ne 0$ and $|a| \le 1$, and $b \in \mathbb{C}$. -/
def compOp {σ : ℝ} (hσ : 0 ≤ σ) {a : ℝ} (ha0 : a ≠ 0) (ha1 : |a| ≤ 1) (b : ℂ) :
    PaleyWienerSpace σ →L[ℂ] PaleyWienerSpace σ :=
  LinearMap.mkContinuous
    { toFun := compPaleyWiener hσ ha0 ha1 b
      map_add' := fun _ _ ↦ PaleyWienerSpace.ext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ PaleyWienerSpace.ext fun _ ↦ rfl }
    (|a| ^ (-(1 / 2 : ℝ)) * Real.exp (σ * |b.im|))
    (norm_compPaleyWiener_le hσ ha0 ha1 b)

@[simp, grind =]
theorem compOp_apply {σ : ℝ} (hσ : 0 ≤ σ) {a : ℝ} (ha0 : a ≠ 0) (ha1 : |a| ≤ 1) (b : ℂ)
    (f : PaleyWienerSpace σ) (z : ℂ) :
    compOp hσ ha0 ha1 b f z = f (affineSymbol a b z) := by
  unfold compOp compPaleyWiener; rfl

theorem compOp_def {σ : ℝ} (hσ : 0 ≤ σ) {a : ℝ} (ha0 : a ≠ 0) (ha1 : |a| ≤ 1) (b : ℂ)
    (f : PaleyWienerSpace σ) :
    ⇑(compOp hσ ha0 ha1 b f) = fun z : ℂ ↦ f (affineSymbol a b z) := by
  ext z; exact compOp_apply hσ ha0 ha1 b f z

/-- Pointwise `L²(ℝ)` norm bound $\|C_\phi f\| \le |a|^{-1/2} e^{\sigma |\mathrm{Im}(b)|} \|f\|$
for `compOp` on `PaleyWienerSpace σ`. -/
theorem norm_compOp_apply_le {σ : ℝ} (hσ : 0 ≤ σ) {a : ℝ} (ha0 : a ≠ 0) (ha1 : |a| ≤ 1)
    (b : ℂ) (f : PaleyWienerSpace σ) :
    ‖compOp hσ ha0 ha1 b f‖ ≤ |a| ^ (-(1 / 2 : ℝ)) * Real.exp (σ * |b.im|) * ‖f‖ :=
  norm_compPaleyWiener_le hσ ha0 ha1 b f

/-- Operator norm upper bound $\|C_\phi\| \le |a|^{-1/2} e^{\sigma |\mathrm{Im}(b)|}$ for `compOp`
on `PaleyWienerSpace σ`. -/
theorem opNorm_compOp_le {σ : ℝ} (hσ : 0 ≤ σ) {a : ℝ} (ha0 : a ≠ 0) (ha1 : |a| ≤ 1) (b : ℂ) :
    ‖compOp hσ ha0 ha1 b‖ ≤ |a| ^ (-(1 / 2 : ℝ)) * Real.exp (σ * |b.im|) := by
  unfold compOp
  exact LinearMap.mkContinuous_norm_le _ (by positivity) (norm_compPaleyWiener_le hσ ha0 ha1 b)

/-- The composition operator induced by the identity symbol $\phi(z) = z$ is the identity operator
on `PaleyWienerSpace σ`. -/
@[simp]
theorem compOp_one_zero {σ : ℝ} (hσ : 0 ≤ σ) :
    compOp hσ one_ne_zero (by norm_num) 0 = ContinuousLinearMap.id ℂ (PaleyWienerSpace σ) := by
  ext f z; simp

/-- Contravariant composition law $C_{\phi_1} \circ C_{\phi_2} = C_{\phi_2 \circ \phi_1}$ for
affine composition operators on `PaleyWienerSpace σ`. -/
theorem compOp_comp {σ : ℝ} (hσ : 0 ≤ σ) {a₁ : ℝ} (ha₁0 : a₁ ≠ 0) (ha₁1 : |a₁| ≤ 1) (b₁ : ℂ)
    {a₂ : ℝ} (ha₂0 : a₂ ≠ 0) (ha₂1 : |a₂| ≤ 1) (b₂ : ℂ) :
    (compOp hσ ha₁0 ha₁1 b₁).comp (compOp hσ ha₂0 ha₂1 b₂) =
      compOp hσ (mul_ne_zero ha₂0 ha₁0)
        (by
          rw [abs_mul]
          exact (mul_le_mul ha₂1 ha₁1 (abs_nonneg a₁) zero_le_one).trans_eq (one_mul 1))
        ((a₂ : ℂ) * b₁ + b₂) := by
  ext f z
  rw [ContinuousLinearMap.comp_apply, compOp_apply, compOp_apply, affineSymbol_comp, compOp_apply]

/-- Iterate identity $C_\phi^n = C_{\phi^{[n]}}$ on `PaleyWienerSpace σ`. -/
theorem compOp_pow {σ : ℝ} (hσ : 0 ≤ σ) {a : ℝ} (ha0 : a ≠ 0) (ha1 : |a| ≤ 1) (b : ℂ) (n : ℕ) :
    (compOp hσ ha0 ha1 b) ^ n =
      compOp hσ (pow_ne_zero n ha0) (by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg a) ha1)
        (iterateShift a b n) := by
  induction n with
  | zero =>
    ext f z; simp
  | succ n ih =>
    rw [pow_succ, ih]
    ext f z
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, compOp_apply, compOp_apply,
      affineSymbol_comp, mul_comm a (a ^ n), ← pow_succ, ← iterateShift_succ, compOp_apply]

@[simp, grind =]
theorem compOp_pow_apply {σ : ℝ} (hσ : 0 ≤ σ) {a : ℝ} (ha0 : a ≠ 0) (ha1 : |a| ≤ 1) (b : ℂ)
    (n : ℕ) (f : PaleyWienerSpace σ) (z : ℂ) :
    ((compOp hσ ha0 ha1 b) ^ n) f z = f ((affineSymbol a b)^[n] z) := by
  rw [compOp_pow, compOp_apply, affineSymbol_iterate_eq_affineSymbol]

/-- For $a = -1$ and any $b \in \mathbb{C}$, the reflection composition operator $C_{-z+b}$ is an
involution: $C_{-z+b}^2 = I$. -/
@[simp]
theorem compOp_neg_one_sq {σ : ℝ} (hσ : 0 ≤ σ) (b : ℂ) :
    (compOp hσ (by norm_num : (-1 : ℝ) ≠ 0) (by norm_num) b) ^ 2 = 1 := by
  ext f z
  simp [Function.iterate_succ_apply']

/-! ### 3. Action of `compOp` and `compOp.adjoint` on Reproducing Kernels -/

/-- Standard reproducing-kernel adjoint identity $C_\phi^\dagger k_w = k_{\phi(w)}$ on
`PaleyWienerSpace σ`. -/
@[simp, grind =]
theorem adjoint_compOp_reproducingKernel {σ : ℝ} (hσ : 0 ≤ σ) {a : ℝ} (ha0 : a ≠ 0)
    (ha1 : |a| ≤ 1) (b w : ℂ) :
    (compOp hσ ha0 ha1 b).adjoint (PaleyWienerSpace.reproducingKernel hσ w) =
      PaleyWienerSpace.reproducingKernel hσ (affineSymbol a b w) := by
  refine ext_inner_right ℂ fun f ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, PaleyWienerSpace.inner_reproducingKernel_left,
    compOp_apply, PaleyWienerSpace.inner_reproducingKernel_left]

/-- Iterated adjoint action $(C_\phi^\dagger)^n k_w = k_{\phi^{[n]}(w)}$ on reproducing kernels in
`PaleyWienerSpace σ`. -/
@[simp, grind =]
theorem adjoint_compOp_pow_reproducingKernel {σ : ℝ} (hσ : 0 ≤ σ) {a : ℝ} (ha0 : a ≠ 0)
    (ha1 : |a| ≤ 1) (b : ℂ) (n : ℕ) (w : ℂ) :
    (((compOp hσ ha0 ha1 b).adjoint) ^ n) (PaleyWienerSpace.reproducingKernel hσ w) =
      PaleyWienerSpace.reproducingKernel hσ ((affineSymbol a b)^[n] w) := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih,
      adjoint_compOp_reproducingKernel, Function.iterate_succ_apply']

/-- Action of a translation composition operator $\phi(z) = z + b$ on a reproducing kernel:
$C_{z+b} k_w = k_{w - \overline{b}}$. -/
@[simp, grind =]
theorem compOp_reproducingKernel_one {σ : ℝ} (hσ : 0 ≤ σ) (b w : ℂ) :
    compOp hσ one_ne_zero (by norm_num) b (PaleyWienerSpace.reproducingKernel hσ w) =
      PaleyWienerSpace.reproducingKernel hσ (w - star b) := by
  refine PaleyWienerSpace.ext fun z ↦ ?_
  simp only [compOp_apply, affineSymbol_apply, Complex.ofReal_one, one_mul,
    PaleyWienerSpace.reproducingKernel_apply, star_sub, star_star]
  congr 2
  ring

/-- Iterated action of $\phi(z) = z + b$ on a reproducing kernel:
$C_{z+b}^n k_w = k_{w - n\overline{b}}$. -/
@[simp, grind =]
theorem compOp_pow_reproducingKernel_one {σ : ℝ} (hσ : 0 ≤ σ) (b : ℂ) (n : ℕ) (w : ℂ) :
    ((compOp hσ one_ne_zero (by norm_num) b) ^ n) (PaleyWienerSpace.reproducingKernel hσ w) =
      PaleyWienerSpace.reproducingKernel hσ (w - (n : ℂ) * star b) := by
  refine PaleyWienerSpace.ext fun z ↦ ?_
  simp only [compOp_pow_apply, affineSymbol_iterate_one,
    PaleyWienerSpace.reproducingKernel_apply, star_sub, star_mul', star_natCast, star_star]
  congr 2
  ring

end Papers.arxiv_2411_01339
