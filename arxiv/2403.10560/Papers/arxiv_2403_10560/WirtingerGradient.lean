module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ittetsu Uchiyama, Chihiro Tsutake, Keita
   Takahashi, Toshiaki Fujii, "Holographic Phase Retrieval via Wirtinger Flow: Cartesian Form
   with Auxiliary Amplitude", arXiv:2403.10560 (v3), https://arxiv.org/abs/2403.10560, DOI:
   https://doi.org/10.1364/OE.523855. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Papers.arxiv_2403_10560.PolarForm
public import TauCeti.Analysis.Complex.Wirtinger.Basic

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Cartesian-Form Hologram, Wirtinger Calculus, and Gradient Formula

This module formalizes the Cartesian-form hologram representation, the scaled empirical loss
$L(\boldsymbol{c})$, Definition 1 (conjugate Wirtinger derivative), Lemmas 1–2, and the exact
gradient derivation from Section 3.1 and Appendix A of Uchiyama, Tsutake, Takahashi, and Fujii
(`arXiv:2403.10560v3`).

## Main declarations

* `Papers.arxiv_2403_10560.cartHologram`: normalized Cartesian hologram $h_n(c_n) = c_n / \|c_n\|$
  (vanishing only when $c_n = 0$).
* `Papers.arxiv_2403_10560.cartHologram_eq_unitPolarHologram`,
  `Papers.arxiv_2403_10560.cartHologram_eq_auxPolarHologram`: agreement with polar and
  auxiliary-amplitude holograms via $c_n = \|c_n\| \exp(i \arg c_n)$.
* `Papers.arxiv_2403_10560.cartLoss`: empirical Cartesian loss
  $L(\boldsymbol{c}) = \frac{1}{8 N^2} \sum_{m=0}^{M-1} (\|p_m(\boldsymbol{c})\|^2 -
  \|i_m\|^2)^2$.
* `Papers.arxiv_2403_10560.coordConjWirtinger`,
  `Papers.arxiv_2403_10560.coordConjWirtinger_eq_conjWirtingerDeriv`: partial conjugate
  Wirtinger derivative $\partial / \partial \bar{c}_n$ (Definition 1) and equivalence with
  `TauCeti.conjWirtingerDeriv` on the coordinate vector `Pi.single n (1 : ℂ)`.
* `Papers.arxiv_2403_10560.conjWirtinger_unitVec`,
  `Papers.arxiv_2403_10560.conjWirtinger_star_unitVec`: Lemmas 1 and 2 on the conjugate
  Wirtinger derivatives of $z \mapsto z / \|z\|$ and $z \mapsto \bar{z} / \|\bar{z}\|$.
* `Papers.arxiv_2403_10560.cartGradExact`,
  `Papers.arxiv_2403_10560.coordConjWirtinger_cartLoss`: exact Wirtinger gradient formula
  $\frac{\partial L}{\partial \bar{c}_n}(\boldsymbol{c})$ with the exact prefactor
  $\frac{i}{4 N^2}$ (and `cartGradPaper` recording the paper's stated prefactor
  $\frac{i}{2 N^2}$).
* `Papers.arxiv_2403_10560.cartGradExact_eq_polarPartialDeriv`: alignment of the Cartesian
  Wirtinger gradient with the polar partial derivative along the tangent direction
  $i \, h_n(c_n)$.

## Source correspondence

* `p.tex`:
  - `\eqref{eq:hol-c}`: `cartHologram`, `norm_cartHologram`, `cartHologram_eq_unitPolarHologram`,
    `cartHologram_eq_auxPolarHologram`.
  - `\eqref{eq:loss}`: `cartLoss`, `cartLoss_nonneg`, `cartLoss_unitPolarHologram`,
    `polarLoss_eq_eight_mul_sq_cartLoss`.
  - `\label{def:wirtinger}`: `coordConjWirtinger`, `coordConjWirtinger_eq_conjWirtingerDeriv`,
    `coordConjWirtinger_eq_oneVar`.
  - `\label{l1}`, `\eqref{eq:lemma1}`: `conjWirtinger_unitVec`,
    `coordConjWirtinger_cartHologram`.
  - `\label{l2}`, `\eqref{eq:lemma2}`: `conjWirtinger_star_unitVec`.
  - `\eqref{eq:g}`, `\eqref{eq:g'}`, `\eqref{eq:grad}`: `cartGradExact`, `cartGradPaper`,
    `coordConjWirtinger_cartLoss`, `cartGradExact_eq_polarPartialDeriv`.

## Formalization Notes

* In `p.tex` (`\eqref{eq:g}`, `\eqref{eq:g'}`, `\eqref{eq:grad}`),
  differentiating $\frac{1}{8 N^2} u^2$ yields $\frac{1}{4 N^2} u \frac{\partial u}{\partial
  \bar{c}_n}$, whereas `\eqref{eq:g}` writes $\frac{1}{2 N^2}$, propagating a factor-of-2
  discrepancy into `\eqref{eq:grad}`. `coordConjWirtinger_cartLoss` proves the exact derivative
  `cartGradExact` (with $\frac{i}{4 N^2}$), and `cartGradPaper` preserves the paper formula for
  comparison in `Counterexamples.lean`.
-/

@[expose] public section

open scoped BigOperators ComplexConjugate

namespace Papers.arxiv_2403_10560

/-! ### Cartesian-Form Hologram and Empirical Loss -/

section CartesianHologram

variable {M N : ℕ}

/-- Cartesian-form phase-only hologram $h_n(c_n) = c_n / \|c_n\|$, modeling the unit-amplitude
phase factor for $c_n \neq 0$ (totalized to $0$ when $c_n = 0$). -/
noncomputable def cartHologram (c : Fin N → ℂ) (n : Fin N) : ℂ :=
  c n / (‖c n‖ : ℂ)

/-- Definitional equation for `cartHologram`. -/
theorem cartHologram_def (c : Fin N → ℂ) :
    cartHologram c = fun n ↦ c n / (‖c n‖ : ℂ) := rfl

/-- Pointwise evaluation of `cartHologram`. -/
@[simp, grind =]
theorem cartHologram_apply (c : Fin N → ℂ) (n : Fin N) :
    cartHologram c n = c n / (‖c n‖ : ℂ) := rfl

/-- Whenever `c n ≠ 0`, `cartHologram c n` lies on the complex unit circle. -/
theorem norm_cartHologram {c : Fin N → ℂ} {n : Fin N} (hn : c n ≠ 0) :
    ‖cartHologram c n‖ = 1 := by
  have hnorm : ‖c n‖ ≠ 0 := norm_ne_zero_iff.mpr hn
  rw [cartHologram_apply, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _), div_self hnorm]

/-- For nonzero complex entries, the Cartesian hologram coincides with the unit polar hologram
evaluated at `Complex.arg (c n)`. -/
theorem cartHologram_eq_unitPolarHologram {c : Fin N → ℂ} (hc : ∀ n, c n ≠ 0) :
    cartHologram c = unitPolarHologram (fun n ↦ (c n).arg) := by
  ext n
  have hnorm : (‖c n‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hc n))
  have hpolar : c n = (‖c n‖ : ℂ) * Complex.exp (((c n).arg : ℂ) * Complex.I) :=
    (Complex.norm_mul_exp_arg_mul_I (c n)).symm
  rw [cartHologram_apply, unitPolarHologram_apply]
  calc
    c n / (‖c n‖ : ℂ)
        = ((‖c n‖ : ℂ) * Complex.exp (((c n).arg : ℂ) * Complex.I)) / (‖c n‖ : ℂ) := by
            rw [← hpolar]
    _ = Complex.exp (((c n).arg : ℂ) * Complex.I) := mul_div_cancel_left₀ _ hnorm

/-- For nonzero complex entries, `cartHologram c` coincides with the auxiliary-amplitude polar
hologram `auxPolarHologram (fun n ↦ ‖c n‖) (fun n ↦ (c n).arg)`. -/
theorem cartHologram_eq_auxPolarHologram {c : Fin N → ℂ} (hc : ∀ n, c n ≠ 0) :
    cartHologram c = auxPolarHologram (fun n ↦ ‖c n‖) (fun n ↦ (c n).arg) := by
  rw [cartHologram_eq_unitPolarHologram hc,
    auxPolarHologram_eq_unitPolarHologram (fun n ↦ norm_pos_iff.mpr (hc n))]

/-- Cartesian-form empirical phase-retrieval loss function
$L(\boldsymbol{c}) = \frac{1}{8 N^2} \sum_{m=0}^{M-1} (\|p_m(\boldsymbol{c})\|^2 -
\|i_m\|^2)^2$, where $p_m(\boldsymbol{c}) = p_m(\boldsymbol{h}(\boldsymbol{c}))$. -/
noncomputable def cartLoss (w : Matrix (Fin M) (Fin N) ℂ) (i : Fin M → ℂ)
    (c : Fin N → ℂ) : ℝ :=
  (1 / (8 * (N : ℝ) ^ 2)) *
    ∑ m : Fin M, (‖propagate w (cartHologram c) m‖ ^ 2 - ‖i m‖ ^ 2) ^ 2

/-- Definitional equation for `cartLoss`. -/
theorem cartLoss_def (w : Matrix (Fin M) (Fin N) ℂ) (i : Fin M → ℂ) (c : Fin N → ℂ) :
    cartLoss w i c = (1 / (8 * (N : ℝ) ^ 2)) *
      ∑ m : Fin M, (‖propagate w (cartHologram c) m‖ ^ 2 - ‖i m‖ ^ 2) ^ 2 := rfl

/-- The Cartesian-form loss is always nonnegative. -/
theorem cartLoss_nonneg (w : Matrix (Fin M) (Fin N) ℂ) (i : Fin M → ℂ) (c : Fin N → ℂ) :
    0 ≤ cartLoss w i c := by
  rw [cartLoss_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Evaluating `cartLoss` on `unitPolarHologram φ` recovers `1 / (8 N^2)` times `polarLoss` with
unit amplitude `A = 1`. -/
theorem cartLoss_unitPolarHologram (w : Matrix (Fin M) (Fin N) ℂ) (i : Fin M → ℂ)
    (φ : Fin N → ℝ) :
    cartLoss w i (unitPolarHologram φ) = (1 / (8 * (N : ℝ) ^ 2)) * polarLoss w i 1 φ := by
  have hcart : cartHologram (unitPolarHologram φ) = polarHologram 1 φ := by
    ext n
    rw [cartHologram_apply, norm_unitPolarHologram, Complex.ofReal_one, div_one,
      unitPolarHologram_def]
  rw [cartLoss_def, polarLoss_def, hcart]

/-- For nonzero `c`, the unscaled polar loss at `A = 1` and `φ n = (c n).arg` equals `8 N^2`
times the Cartesian loss `cartLoss w i c`. -/
theorem polarLoss_eq_eight_mul_sq_cartLoss [NeZero N] (w : Matrix (Fin M) (Fin N) ℂ)
    (i : Fin M → ℂ) {c : Fin N → ℂ} (hc : ∀ n, c n ≠ 0) :
    polarLoss w i 1 (fun n ↦ (c n).arg) = 8 * (N : ℝ) ^ 2 * cartLoss w i c := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hpos : (8 * (N : ℝ) ^ 2) ≠ 0 := by positivity
  rw [cartLoss_def, polarLoss_def, ← unitPolarHologram_def, ← cartHologram_eq_unitPolarHologram hc]
  field_simp [hpos]

end CartesianHologram

/-! ### Coordinate Conjugate Wirtinger Derivative (Definition 1) -/

section WirtingerCalculus

variable {N : ℕ}

/-- Coordinate conjugate Wirtinger derivative $\frac{\partial f}{\partial \bar{c}_n}(\boldsymbol{c})
= \frac{1}{2} \left( \frac{\partial f}{\partial a_n}(\boldsymbol{c}) +
i \frac{\partial f}{\partial b_n}(\boldsymbol{c}) \right)$ from Definition 1, computed via partial
real derivatives along real and imaginary perturbations of the $n$-th coordinate. -/
noncomputable def coordConjWirtinger (f : (Fin N → ℂ) → ℂ) (c : Fin N → ℂ)
    (n : Fin N) : ℂ :=
  (1 / 2 : ℂ) *
    (deriv (fun a : ℝ ↦ f (Function.update c n (c n + (a : ℂ)))) 0 +
      Complex.I * deriv (fun b : ℝ ↦ f (Function.update c n (c n + (b : ℂ) * Complex.I))) 0)

/-- Definitional equation for `coordConjWirtinger`. -/
theorem coordConjWirtinger_def (f : (Fin N → ℂ) → ℂ) (c : Fin N → ℂ) (n : Fin N) :
    coordConjWirtinger f c n = (1 / 2 : ℂ) *
      (deriv (fun a : ℝ ↦ f (Function.update c n (c n + (a : ℂ)))) 0 +
        Complex.I *
          deriv (fun b : ℝ ↦ f (Function.update c n (c n + (b : ℂ) * Complex.I))) 0) := rfl

private lemma update_add_single_real (c : Fin N → ℂ) (n : Fin N) (a : ℝ) :
    Function.update c n (c n + (a : ℂ)) = c + a • (Pi.single n (1 : ℂ) : Fin N → ℂ) := by
  ext k
  by_cases hkn : k = n
  · subst hkn
    simp [Complex.real_smul]
  · simp [hkn]

private lemma update_add_single_imag (c : Fin N → ℂ) (n : Fin N) (b : ℝ) :
    Function.update c n (c n + (b : ℂ) * Complex.I) =
      c + b • (Complex.I • (Pi.single n (1 : ℂ) : Fin N → ℂ)) := by
  ext k
  by_cases hkn : k = n
  · subst hkn
    simp [Complex.real_smul, mul_comm]
  · simp [hkn]

private lemma line_hasDerivAt_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℂ} {c v : E} (hf : DifferentiableAt ℝ f c) :
    HasDerivAt (fun t : ℝ ↦ f (c + t • v)) (fderiv ℝ f c v) 0 := by
  have hline : HasDerivAt (fun t : ℝ ↦ c + t • v) v 0 := by
    have hlin : HasFDerivAt (fun t : ℝ ↦ c + t • v)
        (ContinuousLinearMap.toSpanSingleton ℝ v) 0 := by
      simpa [ContinuousLinearMap.toSpanSingleton_apply] using
        ((ContinuousLinearMap.toSpanSingleton ℝ v).hasFDerivAt (x := (0 : ℝ))).const_add c
    simpa [ContinuousLinearMap.toSpanSingleton_apply] using hlin.hasDerivAt
  have hf0 : HasFDerivAt f (fderiv ℝ f c) (c + (0 : ℝ) • v) := by
    simpa [zero_smul, add_zero] using hf.hasFDerivAt
  exact hf0.comp_hasDerivAt (0 : ℝ) hline

/-- When $f : \mathbb{C}^N \to \mathbb{C}$ is real-differentiable at $\boldsymbol{c}$, Definition 1
agrees identically with `TauCeti.conjWirtingerDeriv f c (Pi.single n 1)`. -/
theorem coordConjWirtinger_eq_conjWirtingerDeriv {f : (Fin N → ℂ) → ℂ} {c : Fin N → ℂ}
    (hf : DifferentiableAt ℝ f c) (n : Fin N) :
    coordConjWirtinger f c n = TauCeti.conjWirtingerDeriv f c (Pi.single n (1 : ℂ)) := by
  have hre : HasDerivAt (fun a : ℝ ↦ f (Function.update c n (c n + (a : ℂ))))
      (fderiv ℝ f c (Pi.single n (1 : ℂ))) 0 := by
    have hfun : (fun a : ℝ ↦ f (Function.update c n (c n + (a : ℂ)))) =
        (fun a : ℝ ↦ f (c + a • (Pi.single n (1 : ℂ) : Fin N → ℂ))) :=
      funext fun a ↦ by rw [update_add_single_real]
    rw [hfun]
    exact line_hasDerivAt_fderiv hf
  have him : HasDerivAt (fun b : ℝ ↦ f (Function.update c n (c n + (b : ℂ) * Complex.I)))
      (fderiv ℝ f c (Complex.I • (Pi.single n (1 : ℂ) : Fin N → ℂ))) 0 := by
    have hfun : (fun b : ℝ ↦ f (Function.update c n (c n + (b : ℂ) * Complex.I))) =
        (fun b : ℝ ↦ f (c + b • (Complex.I • (Pi.single n (1 : ℂ) : Fin N → ℂ)))) :=
      funext fun b ↦ by rw [update_add_single_imag]
    rw [hfun]
    exact line_hasDerivAt_fderiv hf
  rw [coordConjWirtinger_def, hre.deriv, him.deriv, TauCeti.conjWirtingerDeriv_apply]
  simp [smul_eq_mul]

/-- The coordinate conjugate Wirtinger derivative also equals the 1-variable conjugate Wirtinger
derivative along $z \mapsto f(\mathrm{update}\ \boldsymbol{c}\ n\ z)$ at $z = c_n$. -/
theorem coordConjWirtinger_eq_oneVar {f : (Fin N → ℂ) → ℂ} {c : Fin N → ℂ}
    (hf : DifferentiableAt ℝ f c) (n : Fin N) :
    coordConjWirtinger f c n =
      TauCeti.conjWirtingerDeriv (fun z : ℂ ↦ f (Function.update c n z)) (c n) 1 := by
  have hline : (fun z : ℂ ↦ f (c + z • (Pi.single n (1 : ℂ) : Fin N → ℂ))) =
      (fun z : ℂ ↦ f (Function.update c n (c n + z))) := by
    ext z
    congr 1
    ext k
    by_cases hkn : k = n
    · subst hkn
      simp
    · simp [hkn]
  have hupd : HasFDerivAt (fun z : ℂ ↦ Function.update c n z)
      (ContinuousLinearMap.pi (Pi.single n (ContinuousLinearMap.id ℝ ℂ))) (c n) :=
    hasFDerivAt_update (𝕜 := ℝ) c (i := n) (c n)
  have hf_upd : DifferentiableAt ℝ f (Function.update c n (c n)) := by
    simpa [Function.update_eq_self] using hf
  have hu : DifferentiableAt ℝ (fun z : ℂ ↦ f (Function.update c n z)) (c n) :=
    hf_upd.comp (c n) hupd.differentiableAt
  have hcomp : HasFDerivAt (fun z : ℂ ↦ f (Function.update c n (c n + z)))
      (fderiv ℝ (fun z : ℂ ↦ f (Function.update c n z)) (c n)) 0 := by
    have hshift : HasFDerivAt (fun z : ℂ ↦ c n + z) (ContinuousLinearMap.id ℝ ℂ) 0 :=
      (hasFDerivAt_id (𝕜 := ℝ) (0 : ℂ)).const_add (c n)
    have hu0 : DifferentiableAt ℝ (fun z : ℂ ↦ f (Function.update c n z)) (c n + 0) := by
      simpa [add_zero] using hu
    have hcomp0 := hu0.hasFDerivAt.comp (0 : ℂ) hshift
    rw [ContinuousLinearMap.comp_id, add_zero] at hcomp0
    exact hcomp0
  rw [coordConjWirtinger_eq_conjWirtingerDeriv hf n,
    TauCeti.conjWirtingerDeriv_apply_eq_conjWirtingerDeriv_line hf, hline,
    TauCeti.conjWirtingerDeriv_apply, TauCeti.conjWirtingerDeriv_apply, hcomp.fderiv]

end WirtingerCalculus

/-! ### Lemmas 1 and 2: Wirtinger Derivatives of $z / \|z\|$ and $\bar{z} / \|\bar{z}\|$ -/

section UnitVectorLemmas

private lemma hasFDerivAt_norm_complex {z : ℂ} (hz : z ≠ 0) :
    HasFDerivAt (fun w : ℂ ↦ ‖w‖) ((1 / ‖z‖ : ℝ) • innerSL ℝ z) z := by
  have hnsq : HasFDerivAt (fun w : ℂ ↦ ‖w‖ ^ 2) ((2 : ℕ) • innerSL ℝ z) z :=
    (hasStrictFDerivAt_norm_sq z).hasFDerivAt
  have hpos : 0 < ‖z‖ ^ 2 := pow_pos (norm_pos_iff.mpr hz) 2
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (‖z‖ ^ 2))) (‖z‖ ^ 2) := by
    simpa [two_mul] using Real.hasDerivAt_sqrt hpos.ne'
  have hcomp := hsqrt.comp_hasFDerivAt z hnsq
  have heq : (Real.sqrt ∘ fun w : ℂ ↦ ‖w‖ ^ 2) = (fun w : ℂ ↦ ‖w‖) := by
    ext w
    exact Real.sqrt_sq (norm_nonneg w)
  have hn : Real.sqrt (‖z‖ ^ 2) = ‖z‖ := Real.sqrt_sq (norm_nonneg z)
  have hnz : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hderiv_eq : (1 / (2 * Real.sqrt (‖z‖ ^ 2))) • ((2 : ℕ) • innerSL ℝ z) =
      (1 / ‖z‖ : ℝ) • innerSL ℝ z := by
    rw [hn, two_smul, ← two_smul ℝ, smul_smul]
    congr 1
    field_simp [hnz]
  rw [heq, hderiv_eq] at hcomp
  exact hcomp

private lemma differentiableAt_norm_real_complex {z : ℂ} (hz : z ≠ 0) :
    DifferentiableAt ℝ (fun w : ℂ ↦ (‖w‖ : ℂ)) z :=
  Complex.ofRealCLM.differentiableAt.comp z (hasFDerivAt_norm_complex hz).differentiableAt

private lemma conjWirtingerDeriv_inv_norm {z : ℂ} (hz : z ≠ 0) :
    TauCeti.conjWirtingerDeriv (fun w : ℂ ↦ ((‖w‖ : ℂ)⁻¹)) z 1 =
      -(1 / (2 * (‖z‖ : ℂ) ^ 3)) * z := by
  have hnorm_deriv := hasFDerivAt_norm_complex hz
  have hf_norm : HasFDerivAt (fun w : ℂ ↦ (‖w‖ : ℂ))
      (Complex.ofRealCLM.comp ((1 / ‖z‖ : ℝ) • innerSL ℝ z)) z :=
    Complex.ofRealCLM.hasFDerivAt.comp z hnorm_deriv
  have hcw_norm : TauCeti.conjWirtingerDeriv (fun w : ℂ ↦ (‖w‖ : ℂ)) z 1 =
      z / (2 * (‖z‖ : ℂ)) := by
    rw [TauCeti.conjWirtingerDeriv_apply, hf_norm.fderiv]
    have hnz : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    have hnz_c : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnz
    apply Complex.ext
    · simp [Complex.inner, div_eq_mul_inv]
      ring
    · simp [Complex.inner, div_eq_mul_inv]
      ring
  have hnz_c : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  have hdiff_norm : DifferentiableAt ℝ (fun w : ℂ ↦ (‖w‖ : ℂ)) z :=
    differentiableAt_norm_real_complex hz
  have hdiff_inv : DifferentiableAt ℝ (fun w : ℂ ↦ (‖w‖ : ℂ)⁻¹) z :=
    hdiff_norm.inv hnz_c
  have hprod : TauCeti.conjWirtingerDeriv (fun w : ℂ ↦ (‖w‖ : ℂ)⁻¹ * (‖w‖ : ℂ)) z 1 = 0 := by
    have hev : (fun w : ℂ ↦ (‖w‖ : ℂ)⁻¹ * (‖w‖ : ℂ)) =ᶠ[nhds z] fun _ ↦ (1 : ℂ) := by
      filter_upwards [eventually_ne_nhds hz] with w hw
      exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw))
    rw [hev.conjWirtingerDeriv_eq]
    simp
  rw [TauCeti.conjWirtingerDeriv_fun_mul hdiff_inv hdiff_norm, add_apply, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul, hcw_norm] at hprod
  have hlin : (‖z‖ : ℂ) * TauCeti.conjWirtingerDeriv (fun w : ℂ ↦ (‖w‖ : ℂ)⁻¹) z 1 =
      -((‖z‖ : ℂ)⁻¹ * (z / (2 * (‖z‖ : ℂ)))) :=
    eq_neg_of_add_eq_zero_right hprod
  calc
    TauCeti.conjWirtingerDeriv (fun w : ℂ ↦ (‖w‖ : ℂ)⁻¹) z 1
        = (‖z‖ : ℂ)⁻¹ * ((‖z‖ : ℂ) *
            TauCeti.conjWirtingerDeriv (fun w : ℂ ↦ (‖w‖ : ℂ)⁻¹) z 1) := by
            rw [inv_mul_cancel_left₀ hnz_c]
    _ = (‖z‖ : ℂ)⁻¹ * (-((‖z‖ : ℂ)⁻¹ * (z / (2 * (‖z‖ : ℂ))))) := by rw [hlin]
    _ = -(1 / (2 * (‖z‖ : ℂ) ^ 3)) * z := by field_simp [hnz_c]

/-- **Lemma 1**: For $z \neq 0$, the conjugate Wirtinger derivative of
$z \mapsto z / \|z\|$ is
$\frac{\partial}{\partial \bar{z}} \left(\frac{z}{\|z\|}\right) =
-\frac{1}{2 \|z\|} \left(\frac{z}{\|z\|}\right)^2$. -/
theorem conjWirtinger_unitVec {z : ℂ} (hz : z ≠ 0) :
    TauCeti.conjWirtingerDeriv (fun w : ℂ ↦ w / (‖w‖ : ℂ)) z 1 =
      -(1 / 2 : ℂ) * (1 / (‖z‖ : ℂ)) * (z / (‖z‖ : ℂ)) ^ 2 := by
  have heq : (fun w : ℂ ↦ w / (‖w‖ : ℂ)) = (fun w : ℂ ↦ w * (‖w‖ : ℂ)⁻¹) := rfl
  have hdiff_id : DifferentiableAt ℝ (fun w : ℂ ↦ w) z :=
    (differentiableAt_id (𝕜 := ℝ))
  have hdiff_inv : DifferentiableAt ℝ (fun w : ℂ ↦ (‖w‖ : ℂ)⁻¹) z :=
    (differentiableAt_norm_real_complex hz).inv
      (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))
  rw [heq, TauCeti.conjWirtingerDeriv_fun_mul hdiff_id hdiff_inv,
    add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    show TauCeti.conjWirtingerDeriv (fun w : ℂ ↦ w) z = 0 from TauCeti.conjWirtingerDeriv_id z,
    zero_apply, mul_zero, add_zero, conjWirtingerDeriv_inv_norm hz]
  have hnz : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  field_simp [hnz]

/-- The conjugate map `star : ℂ → ℂ` has conjugate Wirtinger derivative `1` at every point. -/
private lemma conjWirtingerDeriv_star (z : ℂ) :
    TauCeti.conjWirtingerDeriv (fun w : ℂ ↦ star w) z 1 = 1 := by
  have hs : HasFDerivAt (fun w : ℂ ↦ star w) (Complex.conjCLE.toContinuousLinearMap) z :=
    Complex.conjCLE.hasFDerivAt
  rw [TauCeti.conjWirtingerDeriv_apply, hs.fderiv]
  simp
  norm_num

/-- **Lemma 2**: For $z \neq 0$, the conjugate Wirtinger derivative of
$z \mapsto \bar{z} / \|\bar{z}\|$ is
$\frac{\partial}{\partial \bar{z}} \left(\frac{\bar{z}}{\|\bar{z}\|}\right) = \frac{1}{2 \|z\|}$. -/
theorem conjWirtinger_star_unitVec {z : ℂ} (hz : z ≠ 0) :
    TauCeti.conjWirtingerDeriv (fun w : ℂ ↦ star w / (‖star w‖ : ℂ)) z 1 =
      (1 / 2 : ℂ) * (1 / (‖z‖ : ℂ)) := by
  have heq : (fun w : ℂ ↦ star w / (‖star w‖ : ℂ)) = (fun w : ℂ ↦ star w * (‖w‖ : ℂ)⁻¹) := by
    ext w
    rw [div_eq_mul_inv, norm_star]
  have hdiff_star : DifferentiableAt ℝ (fun w : ℂ ↦ star w) z :=
    Complex.conjCLE.differentiableAt
  have hdiff_inv : DifferentiableAt ℝ (fun w : ℂ ↦ (‖w‖ : ℂ)⁻¹) z :=
    (differentiableAt_norm_real_complex hz).inv
      (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))
  rw [heq, TauCeti.conjWirtingerDeriv_fun_mul hdiff_star hdiff_inv,
    add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    conjWirtingerDeriv_star z, conjWirtingerDeriv_inv_norm hz]
  have hnz : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  have hstar_mul : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  calc
    star z * (-(1 / (2 * (‖z‖ : ℂ) ^ 3)) * z) + (‖z‖ : ℂ)⁻¹ * 1
        = -(star z * z) / (2 * (‖z‖ : ℂ) ^ 3) + 1 / (‖z‖ : ℂ) := by ring
    _ = -((‖z‖ : ℂ) ^ 2) / (2 * (‖z‖ : ℂ) ^ 3) + 1 / (‖z‖ : ℂ) := by
        rw [hstar_mul]; push_cast; rfl
    _ = (1 / 2 : ℂ) * (1 / (‖z‖ : ℂ)) := by field_simp [hnz]; ring

private lemma differentiableAt_norm_div_coord {z : ℂ} (hz : z ≠ 0) :
    DifferentiableAt ℝ (fun w : ℂ ↦ w / (‖w‖ : ℂ)) z := by
  have heq : (fun w : ℂ ↦ w / (‖w‖ : ℂ)) = (fun w : ℂ ↦ w * (‖w‖ : ℂ)⁻¹) := rfl
  rw [heq]
  have hid : DifferentiableAt ℝ (fun w : ℂ ↦ w) z := differentiableAt_id
  have hinv : DifferentiableAt ℝ (fun w : ℂ ↦ (‖w‖ : ℂ)⁻¹) z :=
    (differentiableAt_norm_real_complex hz).inv
      (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))
  exact hid.mul hinv

private lemma differentiableAt_star_norm_div_coord {z : ℂ} (hz : z ≠ 0) :
    DifferentiableAt ℝ (fun w : ℂ ↦ star w / (‖star w‖ : ℂ)) z := by
  have heq : (fun w : ℂ ↦ star w / (‖star w‖ : ℂ)) = (fun w : ℂ ↦ star w * (‖w‖ : ℂ)⁻¹) := by
    ext w
    rw [div_eq_mul_inv, norm_star]
  rw [heq]
  have hstar : DifferentiableAt ℝ (fun w : ℂ ↦ star w) z := Complex.conjCLE.differentiableAt
  have hinv : DifferentiableAt ℝ (fun w : ℂ ↦ (‖w‖ : ℂ)⁻¹) z :=
    (differentiableAt_norm_real_complex hz).inv
      (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))
  exact hstar.mul hinv

/-- **Lemma 1 in coordinate form**: for $c_n \neq 0$, the coordinate conjugate
Wirtinger derivative of $\boldsymbol{x} \mapsto h_n(x_n) = x_n / \|x_n\|$ at $\boldsymbol{c}$
equals $-\frac{1}{2 \|c_n\|} \left(\frac{c_n}{\|c_n\|}\right)^2$. -/
theorem coordConjWirtinger_cartHologram {N : ℕ} {c : Fin N → ℂ} {n : Fin N}
    (hcn : c n ≠ 0) :
    coordConjWirtinger (fun x : Fin N → ℂ ↦ cartHologram x n) c n =
      -(1 / 2 : ℂ) * (1 / (‖c n‖ : ℂ)) * (c n / (‖c n‖ : ℂ)) ^ 2 := by
  have hproj : DifferentiableAt ℝ (fun x : Fin N → ℂ ↦ x n) c :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℂ) n).differentiableAt
  have hdiff : DifferentiableAt ℝ (fun x : Fin N → ℂ ↦ cartHologram x n) c := by
    change DifferentiableAt ℝ ((fun z : ℂ ↦ z / (‖z‖ : ℂ)) ∘ (fun x : Fin N → ℂ ↦ x n)) c
    exact (differentiableAt_norm_div_coord hcn).comp c hproj
  rw [coordConjWirtinger_eq_oneVar hdiff n]
  have heq : (fun z : ℂ ↦ cartHologram (Function.update c n z) n) =
      (fun z : ℂ ↦ z / (‖z‖ : ℂ)) := by
    ext z
    simp [cartHologram_apply]
  rw [heq, conjWirtinger_unitVec hcn]

end UnitVectorLemmas

/-! ### Exact Wirtinger Gradient of the Cartesian Loss and Paper Comparison -/

section LossGradient

variable {M N : ℕ}

/-- Exact coordinate conjugate Wirtinger derivative $\frac{\partial L}{\partial \bar{c}_n}
(\boldsymbol{c})$ of the Cartesian loss `cartLoss`:
$\frac{\partial L}{\partial \bar{c}_n}(\boldsymbol{c}) = \frac{i}{4 N^2} \frac{1}{\|c_n\|}
\frac{c_n}{\|c_n\|} \mathrm{Im} \left[ \sum_{m=0}^{M-1} (\|p_m(\boldsymbol{c})\|^2 -
\|i_m\|^2) \, p_m(\boldsymbol{c}) \, \overline{w_{mn}} \, \frac{\bar{c}_n}{\|\bar{c}_n\|}
\right]$. -/
noncomputable def cartGradExact (w : Matrix (Fin M) (Fin N) ℂ) (i : Fin M → ℂ)
    (c : Fin N → ℂ) (n : Fin N) : ℂ :=
  (Complex.I / (4 * (N : ℂ) ^ 2)) * (1 / (‖c n‖ : ℂ)) * (c n / (‖c n‖ : ℂ)) *
    ((∑ m : Fin M,
      ((‖propagate w (cartHologram c) m‖ ^ 2 - ‖i m‖ ^ 2 : ℝ) : ℂ) *
        propagate w (cartHologram c) m * star (w m n) *
          (star (c n) / (‖star (c n)‖ : ℂ))).im : ℂ)

/-- Definitional equation for `cartGradExact`. -/
theorem cartGradExact_def (w : Matrix (Fin M) (Fin N) ℂ) (i : Fin M → ℂ)
    (c : Fin N → ℂ) (n : Fin N) :
    cartGradExact w i c n =
      (Complex.I / (4 * (N : ℂ) ^ 2)) * (1 / (‖c n‖ : ℂ)) * (c n / (‖c n‖ : ℂ)) *
        ((∑ m : Fin M,
          ((‖propagate w (cartHologram c) m‖ ^ 2 - ‖i m‖ ^ 2 : ℝ) : ℂ) *
            propagate w (cartHologram c) m * star (w m n) *
              (star (c n) / (‖star (c n)‖ : ℂ))).im : ℂ) := rfl

/-- The formula written in `\eqref{eq:grad}` of `p.tex`, which
differs from `cartGradExact` by a factor of `2` due to differentiating `(1 / 8N^2) u^2` as
`(1 / 2N^2) u ∂u` in `\eqref{eq:g}`. -/
noncomputable def cartGradPaper (w : Matrix (Fin M) (Fin N) ℂ) (i : Fin M → ℂ)
    (c : Fin N → ℂ) (n : Fin N) : ℂ :=
  (Complex.I / (2 * (N : ℂ) ^ 2)) * (1 / (‖c n‖ : ℂ)) * (c n / (‖c n‖ : ℂ)) *
    ((∑ m : Fin M,
      ((‖propagate w (cartHologram c) m‖ ^ 2 - ‖i m‖ ^ 2 : ℝ) : ℂ) *
        propagate w (cartHologram c) m * star (w m n) *
          (star (c n) / (‖star (c n)‖ : ℂ))).im : ℂ)

/-- Definitional equation for `cartGradPaper`. -/
theorem cartGradPaper_def (w : Matrix (Fin M) (Fin N) ℂ) (i : Fin M → ℂ)
    (c : Fin N → ℂ) (n : Fin N) :
    cartGradPaper w i c n =
      (Complex.I / (2 * (N : ℂ) ^ 2)) * (1 / (‖c n‖ : ℂ)) * (c n / (‖c n‖ : ℂ)) *
        ((∑ m : Fin M,
          ((‖propagate w (cartHologram c) m‖ ^ 2 - ‖i m‖ ^ 2 : ℝ) : ℂ) *
            propagate w (cartHologram c) m * star (w m n) *
              (star (c n) / (‖star (c n)‖ : ℂ))).im : ℂ) := rfl

/-- The paper's stated formula `cartGradPaper` equals `2 * cartGradExact`. -/
theorem cartGradPaper_eq_two_mul_cartGradExact (w : Matrix (Fin M) (Fin N) ℂ) (i : Fin M → ℂ)
    (c : Fin N → ℂ) (n : Fin N) :
    cartGradPaper w i c n = 2 * cartGradExact w i c n := by
  rw [cartGradPaper_def, cartGradExact_def]
  ring

private lemma propagate_update_cart (w : Matrix (Fin M) (Fin N) ℂ) (c : Fin N → ℂ)
    (n : Fin N) (z : ℂ) (m : Fin M) :
    propagate w (cartHologram (Function.update c n z)) m =
      w m n * (z / (‖z‖ : ℂ)) + ∑ k ∈ Finset.univ.erase n, w m k * cartHologram c k := by
  rw [propagate_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ n)]
  congr 1
  · simp [cartHologram_apply]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≠ n := Finset.ne_of_mem_erase hk
    simp [cartHologram_apply, hkn]

private lemma differentiableAt_propagate_line (w : Matrix (Fin M) (Fin N) ℂ) (c : Fin N → ℂ)
    (n : Fin N) (m : Fin M) (hcn : c n ≠ 0) :
    DifferentiableAt ℝ (fun z : ℂ ↦ propagate w (cartHologram (Function.update c n z)) m)
      (c n) := by
  have hfn : (fun z : ℂ ↦ propagate w (cartHologram (Function.update c n z)) m) =
      (fun z : ℂ ↦ w m n * (z / (‖z‖ : ℂ)) +
        ∑ k ∈ Finset.univ.erase n, w m k * cartHologram c k) :=
    funext fun z ↦ propagate_update_cart w c n z m
  rw [hfn]
  exact ((differentiableAt_norm_div_coord hcn).const_mul (w m n)).add_const _

private lemma differentiableAt_propagate_coord (w : Matrix (Fin M) (Fin N) ℂ) {c : Fin N → ℂ}
    (hc : ∀ k, c k ≠ 0) (m : Fin M) :
    DifferentiableAt ℝ (fun x : Fin N → ℂ ↦ propagate w (cartHologram x) m) c := by
  have hproj : ∀ k : Fin N, DifferentiableAt ℝ (fun x : Fin N → ℂ ↦ x k) c :=
    fun k ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℂ) k).differentiableAt
  have hcart : ∀ k : Fin N, DifferentiableAt ℝ (fun x : Fin N → ℂ ↦ cartHologram x k) c := by
    intro k
    have heq : (fun x : Fin N → ℂ ↦ cartHologram x k) =
        (fun z : ℂ ↦ z / (‖z‖ : ℂ)) ∘ (fun x : Fin N → ℂ ↦ x k) := rfl
    rw [heq]
    exact (differentiableAt_norm_div_coord (hc k)).comp c (hproj k)
  have heq : (fun x : Fin N → ℂ ↦ propagate w (cartHologram x) m) =
      (fun x : Fin N → ℂ ↦ ∑ k : Fin N, w m k * cartHologram x k) := by
    ext x
    rw [propagate_apply]
  rw [heq]
  exact DifferentiableAt.fun_sum fun k _ ↦ (hcart k).const_mul (w m k)

/-- If every entry of $\boldsymbol{c}$ is nonzero, `cartLoss w i` is real-differentiable at
$\boldsymbol{c}$. -/
theorem differentiableAt_cartLoss (w : Matrix (Fin M) (Fin N) ℂ) (i : Fin M → ℂ)
    {c : Fin N → ℂ} (hc : ∀ k, c k ≠ 0) :
    DifferentiableAt ℝ (fun x : Fin N → ℂ ↦ (cartLoss w i x : ℂ)) c := by
  have hterm : ∀ m ∈ (Finset.univ : Finset (Fin M)),
      DifferentiableAt ℝ
        (fun x : Fin N → ℂ ↦ ((‖propagate w (cartHologram x) m‖ ^ 2 - ‖i m‖ ^ 2 : ℝ) : ℂ) ^ 2)
        c := by
    intro m _
    have hp : DifferentiableAt ℝ (fun x : Fin N → ℂ ↦ propagate w (cartHologram x) m) c :=
      differentiableAt_propagate_coord w hc m
    have hnorm : DifferentiableAt ℝ (fun x : Fin N → ℂ ↦ ‖propagate w (cartHologram x) m‖ ^ 2) c :=
      hp.norm_sq ℝ
    have hsub : DifferentiableAt ℝ
        (fun x : Fin N → ℂ ↦ ‖propagate w (cartHologram x) m‖ ^ 2 - ‖i m‖ ^ 2) c :=
      hnorm.sub_const _
    have hof : DifferentiableAt ℝ (fun r : ℝ ↦ (r : ℂ))
        (‖propagate w (cartHologram c) m‖ ^ 2 - ‖i m‖ ^ 2) :=
      Complex.ofRealCLM.differentiableAt
    have hcomp : DifferentiableAt ℝ
        (fun x : Fin N → ℂ ↦ ((‖propagate w (cartHologram x) m‖ ^ 2 - ‖i m‖ ^ 2 : ℝ) : ℂ))
        c := by
      change DifferentiableAt ℝ ((fun r : ℝ ↦ (r : ℂ)) ∘
        (fun x : Fin N → ℂ ↦ ‖propagate w (cartHologram x) m‖ ^ 2 - ‖i m‖ ^ 2)) c
      exact hof.comp c hsub
    exact hcomp.pow 2
  have hsum := DifferentiableAt.fun_sum hterm
  have heq : (fun x : Fin N → ℂ ↦ (cartLoss w i x : ℂ)) =
      fun x : Fin N → ℂ ↦ ((1 / (8 * (N : ℝ) ^ 2) : ℝ) : ℂ) *
        ∑ m : Fin M, ((‖propagate w (cartHologram x) m‖ ^ 2 - ‖i m‖ ^ 2 : ℝ) : ℂ) ^ 2 := by
    ext x
    rw [cartLoss_def]
    push_cast
    rfl
  rw [heq]
  exact hsum.const_mul _

/-- Helper: coordinate conjugate Wirtinger derivative of $x \mapsto p_m(h(x))$ equals
$-\frac{1}{2} w_{mn} \frac{1}{\|c_n\|} \left(\frac{c_n}{\|c_n\|}\right)^2$ (`\eqref{eq:d4}`). -/
private lemma conjWirtinger_propagate_line (w : Matrix (Fin M) (Fin N) ℂ) (c : Fin N → ℂ)
    {n : Fin N} (hcn : c n ≠ 0) (m : Fin M) :
    TauCeti.conjWirtingerDeriv
        (fun z : ℂ ↦ propagate w (cartHologram (Function.update c n z)) m) (c n) 1 =
      -(1 / 2 : ℂ) * w m n * (1 / (‖c n‖ : ℂ)) * (c n / (‖c n‖ : ℂ)) ^ 2 := by
  let g₁ : ℂ → ℂ := fun z ↦ w m n * (z / (‖z‖ : ℂ))
  let g₂ : ℂ → ℂ := fun _ ↦ ∑ k ∈ Finset.univ.erase n, w m k * cartHologram c k
  have hfn : (fun z : ℂ ↦ propagate w (cartHologram (Function.update c n z)) m) = g₁ + g₂ :=
    funext fun z ↦ propagate_update_cart w c n z m
  have h1 : DifferentiableAt ℝ g₁ (c n) :=
    (differentiableAt_norm_div_coord hcn).const_mul (w m n)
  have h2 : DifferentiableAt ℝ g₂ (c n) := differentiableAt_const _
  rw [hfn, TauCeti.conjWirtingerDeriv_add h1 h2, add_apply]
  have hconst : TauCeti.conjWirtingerDeriv g₂ (c n) = 0 := by
    ext v
    simp [g₂]
  have hsmul : g₁ = w m n • (fun z : ℂ ↦ z / (‖z‖ : ℂ)) := rfl
  rw [hconst, zero_apply, add_zero, hsmul, TauCeti.conjWirtingerDeriv_const_smul,
    smul_apply, smul_eq_mul, conjWirtinger_unitVec hcn]
  ring

/-- Helper: coordinate conjugate Wirtinger derivative of $x \mapsto \overline{p_m(h(x))}$ equals
$\frac{1}{2} \overline{w_{mn}} \frac{1}{\|c_n\|}$ (`\eqref{eq:d4c}`). -/
private lemma conjWirtinger_star_propagate_line (w : Matrix (Fin M) (Fin N) ℂ) (c : Fin N → ℂ)
    {n : Fin N} (hcn : c n ≠ 0) (m : Fin M) :
    TauCeti.conjWirtingerDeriv
        (fun z : ℂ ↦ star (propagate w (cartHologram (Function.update c n z)) m)) (c n) 1 =
      (1 / 2 : ℂ) * star (w m n) * (1 / (‖c n‖ : ℂ)) := by
  let g₁ : ℂ → ℂ := fun z ↦ star (w m n) * (star z / (‖star z‖ : ℂ))
  let g₂ : ℂ → ℂ := fun _ ↦ star (∑ k ∈ Finset.univ.erase n, w m k * cartHologram c k)
  have hfn : (fun z : ℂ ↦ star (propagate w (cartHologram (Function.update c n z)) m)) =
      g₁ + g₂ := by
    ext z
    rw [propagate_update_cart]
    dsimp [g₁, g₂]
    simp only [map_add, map_mul, map_div₀, Complex.conj_ofReal, Complex.norm_conj]
  have h1 : DifferentiableAt ℝ g₁ (c n) :=
    (differentiableAt_star_norm_div_coord hcn).const_mul (star (w m n))
  have h2 : DifferentiableAt ℝ g₂ (c n) := differentiableAt_const _
  rw [hfn, TauCeti.conjWirtingerDeriv_add h1 h2, add_apply]
  have hconst : TauCeti.conjWirtingerDeriv g₂ (c n) = 0 := by
    ext v
    simp [g₂]
  have hsmul : g₁ = star (w m n) • (fun z : ℂ ↦ star z / (‖star z‖ : ℂ)) := rfl
  rw [hconst, zero_apply, add_zero, hsmul, TauCeti.conjWirtingerDeriv_const_smul, smul_apply,
    smul_eq_mul, conjWirtinger_star_unitVec hcn]
  ring

/-- Helper: conjugate Wirtinger derivative of $z \mapsto \|p_m(h(\mathrm{update}\ c\ n\ z))\|^2$
equals $\frac{1}{2 \|c_n\|} \left( p_m \overline{w_{mn}} - \overline{p_m} w_{mn}
\left(\frac{c_n}{\|c_n\|}\right)^2 \right)$. -/
private lemma conjWirtinger_norm_sq_propagate_line (w : Matrix (Fin M) (Fin N) ℂ) (c : Fin N → ℂ)
    {n : Fin N} (hcn : c n ≠ 0) (m : Fin M) :
    TauCeti.conjWirtingerDeriv
        (fun z : ℂ ↦ (‖propagate w (cartHologram (Function.update c n z)) m‖ ^ 2 : ℂ)) (c n) 1 =
      (1 / (2 * (‖c n‖ : ℂ))) *
        (propagate w (cartHologram c) m * star (w m n) -
          star (propagate w (cartHologram c) m) * w m n * (c n / (‖c n‖ : ℂ)) ^ 2) := by
  have hsq : ∀ x : ℂ, (‖x‖ : ℂ) ^ 2 = star x * x := fun x ↦ by
    rw [← Complex.ofReal_pow]
    apply Complex.ext <;> simp [Complex.sq_norm, Complex.normSq_apply]; ring
  have heq : (fun z : ℂ ↦ (‖propagate w (cartHologram (Function.update c n z)) m‖ ^ 2 : ℂ)) =
      (fun z : ℂ ↦ star (propagate w (cartHologram (Function.update c n z)) m) *
        propagate w (cartHologram (Function.update c n z)) m) :=
    funext fun z ↦ hsq _
  have hp : DifferentiableAt ℝ
      (fun z : ℂ ↦ propagate w (cartHologram (Function.update c n z)) m) (c n) :=
    differentiableAt_propagate_line w c n m hcn
  have hps : DifferentiableAt ℝ
      (fun z : ℂ ↦ star (propagate w (cartHologram (Function.update c n z)) m)) (c n) :=
    Complex.conjCLE.differentiableAt.comp (c n) hp
  rw [heq, TauCeti.conjWirtingerDeriv_fun_mul hps hp, add_apply, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul, conjWirtinger_propagate_line w c hcn m,
    conjWirtinger_star_propagate_line w c hcn m, Function.update_eq_self]
  ring

/-- Helper: identity `\eqref{eq:id}` relating $I_m - \overline{I_m}$ to $2 i \, \mathrm{Im}(I_m)$
combined with factor $\frac{c_n}{\|c_n\|} \frac{\bar{c}_n}{\|\bar{c}_n\|} = 1$. -/
private lemma conj_sub_mul_unit_eq (p wmn cn : ℂ) (hcn : cn ≠ 0) :
    p * star wmn - star p * wmn * (cn / (‖cn‖ : ℂ)) ^ 2 =
      2 * Complex.I * (cn / (‖cn‖ : ℂ)) *
        ((p * star wmn * (star cn / (‖star cn‖ : ℂ))).im : ℂ) := by
  have hnz : (‖cn‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hcn)
  have hunit : (cn / (‖cn‖ : ℂ)) * (star cn / (‖star cn‖ : ℂ)) = 1 := by
    rw [norm_star]
    have hmul : cn * star cn = (‖cn‖ : ℂ) ^ 2 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast
      rfl
    calc
      (cn / (‖cn‖ : ℂ)) * (star cn / (‖cn‖ : ℂ)) = (cn * star cn) / (‖cn‖ : ℂ) ^ 2 := by ring
      _ = 1 := by rw [hmul, div_self (pow_ne_zero 2 hnz)]
  set u := cn / (‖cn‖ : ℂ)
  set v := star cn / (‖star cn‖ : ℂ)
  set I_m := p * star wmn * v
  have hv_star : star v = u := by
    simp only [v, u, Complex.star_def, map_div₀]
    have hn_real : (starRingEnd ℂ) (‖(starRingEnd ℂ) cn‖ : ℂ) = (‖cn‖ : ℂ) := by
      rw [← Complex.star_def, norm_star, Complex.star_def, Complex.conj_ofReal]
    rw [hn_real, ← Complex.star_def, star_star]
  have hI_star : star I_m = star p * wmn * u := by
    calc
      star I_m = star (p * star wmn * v) := rfl
      _ = star v * (star (star wmn) * star p) := by rw [star_mul, star_mul]
      _ = star p * wmn * u := by rw [star_star, hv_star]; ring
  have him : I_m - star I_m = 2 * Complex.I * (I_m.im : ℂ) := by
    apply Complex.ext <;> simp [two_mul]; ring
  calc
    p * star wmn - star p * wmn * u ^ 2
        = u * (p * star wmn * v - star p * wmn * u) := by
            calc
              p * star wmn - star p * wmn * u ^ 2
                  = p * star wmn * (u * v) - star p * wmn * u ^ 2 := by rw [hunit, mul_one]
              _ = u * (p * star wmn * v - star p * wmn * u) := by ring
    _ = u * (I_m - star I_m) := by rw [hI_star]
    _ = 2 * Complex.I * u * (I_m.im : ℂ) := by rw [him]; ring

/-- **Main gradient identity of Appendix A (`\eqref{eq:grad}` corrected)**:
For every $\boldsymbol{c} \in \mathbb{C}^N$ with all $c_n \neq 0$, the exact coordinate conjugate
Wirtinger derivative of the Cartesian loss `cartLoss w i` is `cartGradExact w i c n`. -/
theorem coordConjWirtinger_cartLoss (w : Matrix (Fin M) (Fin N) ℂ) (i : Fin M → ℂ)
    {c : Fin N → ℂ} (hc : ∀ k, c k ≠ 0) (n : Fin N) :
    coordConjWirtinger (fun x : Fin N → ℂ ↦ (cartLoss w i x : ℂ)) c n =
      cartGradExact w i c n := by
  have hdiff := differentiableAt_cartLoss w i hc
  rw [coordConjWirtinger_eq_oneVar hdiff n]
  have hline : (fun z : ℂ ↦ (cartLoss w i (Function.update c n z) : ℂ)) =
      (1 / (8 * (N : ℂ) ^ 2)) • fun z : ℂ ↦
        ∑ m : Fin M,
          ((‖propagate w (cartHologram (Function.update c n z)) m‖ ^ 2 : ℂ) -
            (‖i m‖ ^ 2 : ℂ)) ^ 2 := by
    ext z
    rw [cartLoss_def]
    push_cast
    simp [smul_eq_mul]
  have hdiff_res : ∀ m : Fin M, DifferentiableAt ℝ
      (fun z : ℂ ↦ (‖propagate w (cartHologram (Function.update c n z)) m‖ ^ 2 : ℂ) -
        (‖i m‖ ^ 2 : ℂ)) (c n) := by
    intro m
    have hp := differentiableAt_propagate_line w c n m (hc n)
    have hof : DifferentiableAt ℝ (fun r : ℝ ↦ (r : ℂ))
        (‖propagate w (cartHologram (Function.update c n (c n))) m‖ ^ 2) :=
      Complex.ofRealCLM.differentiableAt
    have hnsq : DifferentiableAt ℝ
        (fun z : ℂ ↦ (‖propagate w (cartHologram (Function.update c n z)) m‖ ^ 2 : ℂ)) (c n) := by
      simp_rw [← Complex.ofReal_pow]
      change DifferentiableAt ℝ ((fun r : ℝ ↦ (r : ℂ)) ∘
        (fun z : ℂ ↦ ‖propagate w (cartHologram (Function.update c n z)) m‖ ^ 2)) (c n)
      exact hof.comp (c n) (hp.norm_sq ℝ)
    exact hnsq.sub_const _
  have hdiff_sq : ∀ m ∈ (Finset.univ : Finset (Fin M)), DifferentiableAt ℝ
      (fun z : ℂ ↦ ((‖propagate w (cartHologram (Function.update c n z)) m‖ ^ 2 : ℂ) -
        (‖i m‖ ^ 2 : ℂ)) ^ 2) (c n) :=
    fun m _ ↦ (hdiff_res m).pow 2
  rw [hline, TauCeti.conjWirtingerDeriv_const_smul, smul_apply, smul_eq_mul,
    TauCeti.conjWirtingerDeriv_fun_sum hdiff_sq, sum_apply]
  have hterm : ∀ m : Fin M,
      TauCeti.conjWirtingerDeriv
          (fun z : ℂ ↦ ((‖propagate w (cartHologram (Function.update c n z)) m‖ ^ 2 : ℂ) -
            (‖i m‖ ^ 2 : ℂ)) ^ 2) (c n) 1 =
        (2 * Complex.I / (‖c n‖ : ℂ)) * (c n / (‖c n‖ : ℂ)) *
          ((‖propagate w (cartHologram c) m‖ ^ 2 - ‖i m‖ ^ 2 : ℝ) : ℂ) *
            ((propagate w (cartHologram c) m * star (w m n) *
              (star (c n) / (‖star (c n)‖ : ℂ))).im : ℂ) := by
    intro m
    rw [TauCeti.conjWirtingerDeriv_fun_pow (hdiff_res m) 2, smul_apply,
      smul_eq_mul, Function.update_eq_self]
    have hsub : TauCeti.conjWirtingerDeriv
        (fun z : ℂ ↦ (‖propagate w (cartHologram (Function.update c n z)) m‖ ^ 2 : ℂ) -
          (‖i m‖ ^ 2 : ℂ)) (c n) =
        TauCeti.conjWirtingerDeriv
          (fun z : ℂ ↦ (‖propagate w (cartHologram (Function.update c n z)) m‖ ^ 2 : ℂ))
          (c n) := by
      have hof : DifferentiableAt ℝ (fun r : ℝ ↦ (r : ℂ))
          (‖propagate w (cartHologram (Function.update c n (c n))) m‖ ^ 2) :=
        Complex.ofRealCLM.differentiableAt
      have hd1 : DifferentiableAt ℝ
          (fun z : ℂ ↦ (‖propagate w (cartHologram (Function.update c n z)) m‖ ^ 2 : ℂ))
          (c n) := by
        simp_rw [← Complex.ofReal_pow]
        change DifferentiableAt ℝ ((fun r : ℝ ↦ (r : ℂ)) ∘
          (fun z : ℂ ↦ ‖propagate w (cartHologram (Function.update c n z)) m‖ ^ 2)) (c n)
        exact hof.comp (c n) ((differentiableAt_propagate_line w c n m (hc n)).norm_sq ℝ)
      have hfn_sub : (fun z : ℂ ↦ (‖propagate w (cartHologram (Function.update c n z)) m‖ ^ 2 : ℂ) -
          (‖i m‖ ^ 2 : ℂ)) =
          (fun z : ℂ ↦ (‖propagate w (cartHologram (Function.update c n z)) m‖ ^ 2 : ℂ)) -
            (fun _ : ℂ ↦ (‖i m‖ ^ 2 : ℂ)) := rfl
      rw [hfn_sub, TauCeti.conjWirtingerDeriv_sub hd1 (differentiableAt_const _)]
      have h0 : TauCeti.conjWirtingerDeriv (fun _ : ℂ ↦ (‖i m‖ ^ 2 : ℂ)) (c n) = 0 := by
        ext v
        simp
      rw [h0, sub_zero]
    rw [hsub, conjWirtinger_norm_sq_propagate_line w c (hc n) m,
      conj_sub_mul_unit_eq (propagate w (cartHologram c) m) (w m n) (c n) (hc n)]
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    push_cast
    ring
  simp_rw [hterm]
  rw [cartGradExact_def]
  have him_sum : (∑ m : Fin M,
      ((‖propagate w (cartHologram c) m‖ ^ 2 - ‖i m‖ ^ 2 : ℝ) : ℂ) *
        propagate w (cartHologram c) m * star (w m n) *
          (star (c n) / (‖star (c n)‖ : ℂ))).im =
      ∑ m : Fin M,
        (‖propagate w (cartHologram c) m‖ ^ 2 - ‖i m‖ ^ 2) *
          (propagate w (cartHologram c) m * star (w m n) *
            (star (c n) / (‖star (c n)‖ : ℂ))).im := by
    rw [Complex.im_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hr : ∀ (r : ℝ) (z : ℂ), ((r : ℂ) * z).im = r * z.im := fun r z ↦ by
      simp [Complex.mul_im]
    simp only [mul_assoc]
    rw [hr]
  rw [him_sum]
  push_cast
  calc
    (1 / (8 * (N : ℂ) ^ 2)) * ∑ m : Fin M,
        (2 * Complex.I / (‖c n‖ : ℂ)) * (c n / (‖c n‖ : ℂ)) *
          ((‖propagate w (cartHologram c) m‖ ^ 2 : ℂ) - (‖i m‖ ^ 2 : ℂ)) *
            ((propagate w (cartHologram c) m * star (w m n) *
              (star (c n) / (‖star (c n)‖ : ℂ))).im : ℂ)
        = (1 / (8 * (N : ℂ) ^ 2)) *
            ((2 * Complex.I / (‖c n‖ : ℂ)) * (c n / (‖c n‖ : ℂ)) *
              ∑ m : Fin M,
                ((‖propagate w (cartHologram c) m‖ ^ 2 : ℂ) - (‖i m‖ ^ 2 : ℂ)) *
                  ((propagate w (cartHologram c) m * star (w m n) *
                    (star (c n) / (‖star (c n)‖ : ℂ))).im : ℂ)) := by
            congr 1
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ ↦ by ring
    _ = (Complex.I / (4 * (N : ℂ) ^ 2)) * (1 / (‖c n‖ : ℂ)) * (c n / (‖c n‖ : ℂ)) *
          ∑ m : Fin M,
            ((‖propagate w (cartHologram c) m‖ ^ 2 : ℂ) - (‖i m‖ ^ 2 : ℂ)) *
              ((propagate w (cartHologram c) m * star (w m n) *
                (star (c n) / (‖star (c n)‖ : ℂ))).im : ℂ) := by
          ring

/-- Exact relationship between the Cartesian Wirtinger gradient `cartGradExact` and the polar
partial derivative `polarPartialDeriv` (Remark 1 / Section 3.2): when all `c k ≠ 0` and
`φ k = (c k).arg`,
`cartGradExact w i c n = (Complex.I / (16 * N^2 * ‖c n‖)) * h_n(c_n) * ∂L_PF/∂φ_n(φ)`. -/
theorem cartGradExact_eq_polarPartialDeriv (w : Matrix (Fin M) (Fin N) ℂ) (i : Fin M → ℂ)
    {c : Fin N → ℂ} (hc : ∀ k, c k ≠ 0) (n : Fin N) :
    cartGradExact w i c n =
      (Complex.I / (16 * (N : ℂ) ^ 2 * (‖c n‖ : ℂ))) * cartHologram c n *
        (polarPartialDeriv w i 1 (fun k ↦ (c k).arg) n : ℂ) := by
  have hunit : polarHologram 1 (fun k ↦ (c k).arg) = cartHologram c := by
    rw [← unitPolarHologram_def, ← cartHologram_eq_unitPolarHologram hc]
  have hstar : star (c n) / (‖star (c n)‖ : ℂ) = star (cartHologram c n) := by
    rw [cartHologram_apply, Complex.star_def, map_div₀, Complex.conj_ofReal, ← Complex.star_def,
      norm_star]
  have him_sum : (∑ m : Fin M,
      ((‖propagate w (cartHologram c) m‖ ^ 2 - ‖i m‖ ^ 2 : ℝ) : ℂ) *
        propagate w (cartHologram c) m * star (w m n) *
          (star (c n) / (‖star (c n)‖ : ℂ))).im =
      ∑ m : Fin M,
        (‖propagate w (cartHologram c) m‖ ^ 2 - ‖i m‖ ^ 2) *
          (propagate w (cartHologram c) m * star (w m n) * star (cartHologram c n)).im := by
    rw [hstar, Complex.im_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hr : ∀ (r : ℝ) (z : ℂ), ((r : ℂ) * z).im = r * z.im := fun r z ↦ by
      simp [Complex.mul_im]
    simp only [mul_assoc]
    rw [hr]
  rw [cartGradExact_def, polarPartialDeriv_def, hunit, him_sum, cartHologram_apply]
  push_cast
  ring

end LossGradient

end Papers.arxiv_2403_10560
