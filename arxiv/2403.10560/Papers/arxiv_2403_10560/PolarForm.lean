module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ittetsu Uchiyama, Chihiro Tsutake, Keita
   Takahashi, Toshiaki Fujii, "Holographic Phase Retrieval via Wirtinger Flow: Cartesian Form
   with Auxiliary Amplitude", arXiv:2403.10560 (v1), https://arxiv.org/abs/2403.10560, DOI:
   https://doi.org/10.1364/OE.523855. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Polar-Form Holographic Phase Retrieval and Auxiliary Amplitude Formulation

This module formalizes the polar-form Wirtinger flow (WFPF) baseline and the auxiliary-amplitude
hologram representation from Sections 2 and 3.1 of Uchiyama, Tsutake, Takahashi, and Fujii
(`arXiv:2403.10560v1`).

## Main declarations

* `Papers.arxiv_2403_10560.polarHologram`, `Papers.arxiv_2403_10560.unitPolarHologram`:
  constant-amplitude polar hologram $h_n(\phi_n) = A \exp(i \phi_n)$ and its $A = 1$
  specialization.
* `Papers.arxiv_2403_10560.propagate`: discrete wavefront propagation
  $p_m(\boldsymbol{h}) = \sum_{n=0}^{N-1} w_{mn} h_n$.
* `Papers.arxiv_2403_10560.polarLoss`: polar-form empirical intensity loss
  $L_{\mathrm{PF}}(\boldsymbol{\phi}) = \sum_{m=0}^{M-1} (\|p_m(\boldsymbol{\phi})\|^2 -
  \|i_m\|^2)^2$.
* `Papers.arxiv_2403_10560.polarPartialDeriv`,
  `Papers.arxiv_2403_10560.hasDerivAt_polarLoss_update`: exact partial derivative
  $\partial L_{\mathrm{PF}} / \partial \phi_n$.
* `Papers.arxiv_2403_10560.wfpfStep`, `Papers.arxiv_2403_10560.wfpfIter`,
  `Papers.arxiv_2403_10560.norm_polarHologram_wfpfIter`: WFPF gradient descent updates and
  circle-evolution invariance $\|h_n(\phi_n[\tau])\| = A$.
* `Papers.arxiv_2403_10560.auxPolarHologram`,
  `Papers.arxiv_2403_10560.auxPolarHologram_eq_unitPolarHologram`: auxiliary-amplitude polar
  hologram $h_n(A_n, \phi_n) = A_n \exp(i\phi_n) / \|A_n \exp(i\phi_n)\|$ and invariance of the
  normalized wavefront for $A_n > 0$.

## Source correspondence

* `p.tex`:
  - `\eqref{eq:hol-p}`: `polarHologram`, `unitPolarHologram`, `norm_polarHologram`.
  - `\eqref{eq:prop}`: `propagate`.
  - `\eqref{eq:prpf}` & `\eqref{eq:losspf}`: `polarLoss`, `polarLoss_nonneg`,
    `polarLoss_eq_zero_iff`.
  - `\eqref{eq:WFPF}`: `polarPartialDeriv`, `hasDerivAt_polarLoss_update`, `wfpfStep`, `wfpfIter`,
    `norm_polarHologram_wfpfIter`.
  - `\eqref{eq:hol-our}`: `auxPolarHologram`, `auxPolarHologram_eq_unitPolarHologram`.

## Formalization Notes

None in the polar-form formulation of Section 2.
-/

@[expose] public section

open scoped BigOperators ComplexConjugate

namespace Papers.arxiv_2403_10560

/-! ### Polar-Form Hologram and Discrete Wavefront Propagation -/

section PolarHologram

variable {M N : ℕ}

/-- Polar-form phase-only hologram $h_n(\phi_n) = A \exp(i \phi_n)$ with constant amplitude
$A \in \mathbb{R}$ and phase vector $\phi : \mathrm{Fin}\ N \to \mathbb{R}$. -/
noncomputable def polarHologram (A : ℝ) (φ : Fin N → ℝ) (n : Fin N) : ℂ :=
  (A : ℂ) * Complex.exp ((φ n : ℂ) * Complex.I)

/-- Definitional equation for `polarHologram`. -/
theorem polarHologram_def (A : ℝ) (φ : Fin N → ℝ) :
    polarHologram A φ = fun n ↦ (A : ℂ) * Complex.exp ((φ n : ℂ) * Complex.I) := rfl

/-- Pointwise evaluation of `polarHologram`. -/
@[simp, grind =]
theorem polarHologram_apply (A : ℝ) (φ : Fin N → ℝ) (n : Fin N) :
    polarHologram A φ n = (A : ℂ) * Complex.exp ((φ n : ℂ) * Complex.I) := rfl

/-- Unit-amplitude normalized polar hologram ($A = 1$). -/
noncomputable def unitPolarHologram (φ : Fin N → ℝ) (n : Fin N) : ℂ :=
  polarHologram 1 φ n

/-- Definitional equation for `unitPolarHologram`. -/
theorem unitPolarHologram_def (φ : Fin N → ℝ) :
    unitPolarHologram φ = polarHologram 1 φ := rfl

/-- Pointwise evaluation of `unitPolarHologram`. -/
@[simp, grind =]
theorem unitPolarHologram_apply (φ : Fin N → ℝ) (n : Fin N) :
    unitPolarHologram φ n = Complex.exp ((φ n : ℂ) * Complex.I) := by
  simp [unitPolarHologram, polarHologram]

/-- Every element of `polarHologram A φ` lies on the complex circle of radius `|A|`. -/
theorem norm_polarHologram (A : ℝ) (φ : Fin N → ℝ) (n : Fin N) :
    ‖polarHologram A φ n‖ = |A| := by
  rw [polarHologram_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_exp_ofReal_mul_I, mul_one]

/-- For `0 ≤ A`, every element of `polarHologram A φ` has modulus `A`. -/
theorem norm_polarHologram_of_nonneg {A : ℝ} (hA : 0 ≤ A) (φ : Fin N → ℝ) (n : Fin N) :
    ‖polarHologram A φ n‖ = A := by
  rw [norm_polarHologram, abs_of_nonneg hA]

/-- Every element of `unitPolarHologram φ` lies on the complex unit circle. -/
theorem norm_unitPolarHologram (φ : Fin N → ℝ) (n : Fin N) :
    ‖unitPolarHologram φ n‖ = 1 := by
  simp [unitPolarHologram]

/-- Discrete wavefront propagation $p_m(\boldsymbol{h}) = \sum_{n=0}^{N-1} w_{mn} h_n$ from the
hologram plane to the image screen plane. -/
def propagate (w : Matrix (Fin M) (Fin N) ℂ) (h : Fin N → ℂ) (m : Fin M) : ℂ :=
  ∑ n : Fin N, w m n * h n

/-- Definitional equation for `propagate`. -/
theorem propagate_def (w : Matrix (Fin M) (Fin N) ℂ) (h : Fin N → ℂ) :
    propagate w h = fun m ↦ ∑ n : Fin N, w m n * h n := rfl

/-- Pointwise evaluation of `propagate`. -/
@[simp, grind =]
theorem propagate_apply (w : Matrix (Fin M) (Fin N) ℂ) (h : Fin N → ℂ) (m : Fin M) :
    propagate w h m = ∑ n : Fin N, w m n * h n := rfl

/-- Polar-form empirical phase-retrieval loss function
$L_{\mathrm{PF}}(\boldsymbol{\phi}) = \sum_{m=0}^{M-1} (\|p_m(\boldsymbol{\phi})\|^2 -
\|i_m\|^2)^2$. -/
noncomputable def polarLoss (w : Matrix (Fin M) (Fin N) ℂ) (i : Fin M → ℂ) (A : ℝ)
    (φ : Fin N → ℝ) : ℝ :=
  ∑ m : Fin M, (‖propagate w (polarHologram A φ) m‖ ^ 2 - ‖i m‖ ^ 2) ^ 2

/-- Definitional equation for `polarLoss`. -/
theorem polarLoss_def (w : Matrix (Fin M) (Fin N) ℂ) (i : Fin M → ℂ) (A : ℝ)
    (φ : Fin N → ℝ) :
    polarLoss w i A φ =
      ∑ m : Fin M, (‖propagate w (polarHologram A φ) m‖ ^ 2 - ‖i m‖ ^ 2) ^ 2 := rfl

/-- The polar-form loss is always nonnegative. -/
theorem polarLoss_nonneg (w : Matrix (Fin M) (Fin N) ℂ) (i : Fin M → ℂ) (A : ℝ)
    (φ : Fin N → ℝ) : 0 ≤ polarLoss w i A φ :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The polar-form loss vanishes if and only if the target screen magnitudes are matched at every
pixel $m \in \mathrm{Fin}\ M$. -/
theorem polarLoss_eq_zero_iff (w : Matrix (Fin M) (Fin N) ℂ) (i : Fin M → ℂ) (A : ℝ)
    (φ : Fin N → ℝ) :
    polarLoss w i A φ = 0 ↔
      ∀ m : Fin M, ‖propagate w (polarHologram A φ) m‖ ^ 2 = ‖i m‖ ^ 2 := by
  rw [polarLoss_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  refine forall_congr' fun m ↦ ?_
  simp [sub_eq_zero]

end PolarHologram

/-! ### Partial Derivative and Polar-Form Wirtinger Flow (WFPF) -/

section PolarFlow

variable {M N : ℕ}

/-- Exact partial derivative $\partial L_{\mathrm{PF}} / \partial \phi_n$ of the polar-form loss
with respect to the $n$-th phase coordinate $\phi_n$:
$\frac{\partial L_{\mathrm{PF}}}{\partial \phi_n}(\boldsymbol{\phi}) = 4 \sum_{m=0}^{M-1}
(\|p_m(\boldsymbol{\phi})\|^2 - \|i_m\|^2) \, \mathrm{Im}(p_m(\boldsymbol{\phi}) \,
\overline{w_{mn}} \, \overline{h_n(\phi_n)})$. -/
noncomputable def polarPartialDeriv (w : Matrix (Fin M) (Fin N) ℂ) (i : Fin M → ℂ) (A : ℝ)
    (φ : Fin N → ℝ) (n : Fin N) : ℝ :=
  4 * ∑ m : Fin M,
    (‖propagate w (polarHologram A φ) m‖ ^ 2 - ‖i m‖ ^ 2) *
      (propagate w (polarHologram A φ) m * star (w m n) * star (polarHologram A φ n)).im

/-- Definitional equation for `polarPartialDeriv`. -/
theorem polarPartialDeriv_def (w : Matrix (Fin M) (Fin N) ℂ) (i : Fin M → ℂ) (A : ℝ)
    (φ : Fin N → ℝ) (n : Fin N) :
    polarPartialDeriv w i A φ n =
      4 * ∑ m : Fin M,
        (‖propagate w (polarHologram A φ) m‖ ^ 2 - ‖i m‖ ^ 2) *
          (propagate w (polarHologram A φ) m * star (w m n) * star (polarHologram A φ n)).im := rfl

private lemma hasDerivAt_polarHologram_coord (A : ℝ) (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (A : ℂ) * Complex.exp ((x : ℂ) * Complex.I))
      ((A : ℂ) * Complex.exp ((t : ℂ) * Complex.I) * Complex.I) t := by
  have h1 : HasDerivAt (fun x : ℝ ↦ (x : ℂ) * Complex.I) (1 * Complex.I) t :=
    (hasDerivAt_id t).ofReal_comp.mul_const Complex.I
  simpa [mul_assoc] using (h1.cexp).const_mul (A : ℂ)

private lemma hasDerivAt_norm_sq_complex {f : ℝ → ℂ} {f' : ℂ} {t : ℝ}
    (hf : HasDerivAt f f' t) :
    HasDerivAt (fun x : ℝ ↦ ‖f x‖ ^ 2) (2 * (star (f t) * f').re) t := by
  have hre : HasDerivAt (fun x : ℝ ↦ (f x).re) f'.re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hf
  have him : HasDerivAt (fun x : ℝ ↦ (f x).im) f'.im t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hf
  have hsq : HasDerivAt (fun x : ℝ ↦ (f x).re ^ 2 + (f x).im ^ 2)
      (2 * (f t).re ^ 1 * f'.re + 2 * (f t).im ^ 1 * f'.im) t :=
    (hre.pow 2).add (him.pow 2)
  have heq : (fun x : ℝ ↦ ‖f x‖ ^ 2) = (fun x : ℝ ↦ (f x).re ^ 2 + (f x).im ^ 2) := by
    ext x
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [heq]
  convert hsq using 1
  simp
  ring

private lemma propagate_update_polarHologram (w : Matrix (Fin M) (Fin N) ℂ) (A : ℝ)
    (φ : Fin N → ℝ) (n : Fin N) (x : ℝ) (m : Fin M) :
    propagate w (polarHologram A (Function.update φ n x)) m =
      w m n * ((A : ℂ) * Complex.exp ((x : ℂ) * Complex.I)) +
        ∑ k ∈ Finset.univ.erase n, w m k * polarHologram A φ k := by
  rw [propagate_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ n)]
  congr 1
  · simp [polarHologram_apply]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≠ n := Finset.ne_of_mem_erase hk
    simp [polarHologram_apply, hkn]

/-- `polarPartialDeriv w i A φ n` is the exact real derivative of `polarLoss w i A` along the
$n$-th phase coordinate $\phi_n$. -/
theorem hasDerivAt_polarLoss_update (w : Matrix (Fin M) (Fin N) ℂ) (i : Fin M → ℂ) (A : ℝ)
    (φ : Fin N → ℝ) (n : Fin N) :
    HasDerivAt (fun x : ℝ ↦ polarLoss w i A (Function.update φ n x))
      (polarPartialDeriv w i A φ n) (φ n) := by
  have hterm : ∀ m ∈ (Finset.univ : Finset (Fin M)),
      HasDerivAt
        (fun x : ℝ ↦ (‖propagate w (polarHologram A (Function.update φ n x)) m‖ ^ 2 -
          ‖i m‖ ^ 2) ^ 2)
        (4 * (‖propagate w (polarHologram A φ) m‖ ^ 2 - ‖i m‖ ^ 2) *
          (propagate w (polarHologram A φ) m * star (w m n) *
            star (polarHologram A φ n)).im)
        (φ n) := by
    intro m _
    have hp : HasDerivAt (fun x : ℝ ↦ propagate w (polarHologram A (Function.update φ n x)) m)
        (w m n * ((A : ℂ) * Complex.exp ((φ n : ℂ) * Complex.I) * Complex.I)) (φ n) := by
      have hfn : (fun x : ℝ ↦ propagate w (polarHologram A (Function.update φ n x)) m) =
          (fun x : ℝ ↦ w m n * ((A : ℂ) * Complex.exp ((x : ℂ) * Complex.I)) +
            ∑ k ∈ Finset.univ.erase n, w m k * polarHologram A φ k) :=
        funext fun x ↦ propagate_update_polarHologram w A φ n x m
      rw [hfn]
      exact ((hasDerivAt_polarHologram_coord A (φ n)).const_mul (w m n)).add_const _
    have hp_val : propagate w (polarHologram A (Function.update φ n (φ n))) m =
        propagate w (polarHologram A φ) m := by
      simp
    have hnorm := hasDerivAt_norm_sq_complex hp
    rw [hp_val] at hnorm
    have hsub := hnorm.sub_const (‖i m‖ ^ 2)
    have hsq := hsub.pow 2
    rw [hp_val] at hsq
    have him : (star (propagate w (polarHologram A φ) m) *
        (w m n * ((A : ℂ) * Complex.exp ((φ n : ℂ) * Complex.I) * Complex.I))).re =
        (propagate w (polarHologram A φ) m * star (w m n) * star (polarHologram A φ n)).im := by
      rw [polarHologram_apply]
      set p := propagate w (polarHologram A φ) m
      set q := w m n * ((A : ℂ) * Complex.exp ((φ n : ℂ) * Complex.I))
      have hrel : star p * (q * Complex.I) = star (p * star q) * Complex.I := by
        simp [mul_assoc]
      rw [show w m n * ((A : ℂ) * Complex.exp ((φ n : ℂ) * Complex.I) * Complex.I) =
        q * Complex.I by simp [q, mul_assoc], hrel,
        show p * star (w m n) * star ((A : ℂ) * Complex.exp ((φ n : ℂ) * Complex.I)) =
          p * star q by simp [q, mul_assoc]]
      simp
      ring
    rw [him] at hsq
    have hsq' : HasDerivAt
        (fun x : ℝ ↦ (‖propagate w (polarHologram A (Function.update φ n x)) m‖ ^ 2 -
          ‖i m‖ ^ 2) ^ 2)
        (4 * (‖propagate w (polarHologram A φ) m‖ ^ 2 - ‖i m‖ ^ 2) *
          (propagate w (polarHologram A φ) m * star (w m n) *
            star (polarHologram A φ n)).im)
        (φ n) := by
      convert hsq using 1
      norm_num
      ring
    exact hsq'
  have hfn : (fun x : ℝ ↦ polarLoss w i A (Function.update φ n x)) =
      ∑ m : Fin M, fun x : ℝ ↦
        (‖propagate w (polarHologram A (Function.update φ n x)) m‖ ^ 2 - ‖i m‖ ^ 2) ^ 2 := by
    ext x
    simp [polarLoss_def]
  have hd : polarPartialDeriv w i A φ n =
      ∑ m : Fin M,
        4 * (‖propagate w (polarHologram A φ) m‖ ^ 2 - ‖i m‖ ^ 2) *
          (propagate w (polarHologram A φ) m * star (w m n) *
            star (polarHologram A φ n)).im := by
    rw [polarPartialDeriv_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  rw [hfn, hd]
  exact HasDerivAt.sum hterm

/-- One step of Wirtinger flow in polar form (WFPF):
$\phi_n[\tau + 1] = \phi_n[\tau] - \alpha \, \frac{\partial L_{\mathrm{PF}}}{\partial \phi_n}
(\boldsymbol{\phi}[\tau])$. -/
noncomputable def wfpfStep (w : Matrix (Fin M) (Fin N) ℂ) (i : Fin M → ℂ) (A α : ℝ)
    (φ : Fin N → ℝ) (n : Fin N) : ℝ :=
  φ n - α * polarPartialDeriv w i A φ n

/-- Definitional equation for `wfpfStep`. -/
theorem wfpfStep_def (w : Matrix (Fin M) (Fin N) ℂ) (i : Fin M → ℂ) (A α : ℝ)
    (φ : Fin N → ℝ) (n : Fin N) :
    wfpfStep w i A α φ n = φ n - α * polarPartialDeriv w i A φ n := rfl

/-- Multi-step WFPF trajectory $\tau \mapsto \boldsymbol{\phi}[\tau]$ starting from
$\boldsymbol{\phi}[0] = \boldsymbol{\phi}_0$. -/
noncomputable def wfpfIter (w : Matrix (Fin M) (Fin N) ℂ) (i : Fin M → ℂ) (A α : ℝ)
    (φ₀ : Fin N → ℝ) : ℕ → Fin N → ℝ
  | 0 => φ₀
  | τ + 1 => wfpfStep w i A α (wfpfIter w i A α φ₀ τ)

/-- Zero-th iterate of `wfpfIter`. -/
@[simp]
theorem wfpfIter_zero (w : Matrix (Fin M) (Fin N) ℂ) (i : Fin M → ℂ) (A α : ℝ)
    (φ₀ : Fin N → ℝ) :
    wfpfIter w i A α φ₀ 0 = φ₀ := rfl

/-- Recurrence relation for `wfpfIter`. -/
@[simp]
theorem wfpfIter_succ (w : Matrix (Fin M) (Fin N) ℂ) (i : Fin M → ℂ) (A α : ℝ)
    (φ₀ : Fin N → ℝ) (τ : ℕ) :
    wfpfIter w i A α φ₀ (τ + 1) = wfpfStep w i A α (wfpfIter w i A α φ₀ τ) := rfl

/-- Along any WFPF trajectory with $A \ge 0$, every normalized hologram element remains on the
complex circle of radius $A$ at every iteration $\tau \in \mathbb{N}$. -/
theorem norm_polarHologram_wfpfIter (w : Matrix (Fin M) (Fin N) ℂ) (i : Fin M → ℂ) {A : ℝ}
    (hA : 0 ≤ A) (α : ℝ) (φ₀ : Fin N → ℝ) (τ : ℕ) (n : Fin N) :
    ‖polarHologram A (wfpfIter w i A α φ₀ τ) n‖ = A :=
  norm_polarHologram_of_nonneg hA (wfpfIter w i A α φ₀ τ) n

end PolarFlow

/-! ### Auxiliary-Amplitude Polar Formulation -/

section AuxiliaryAmplitude

variable {M N : ℕ}

/-- Polar-form hologram formulated with per-element auxiliary amplitude $A_n$:
$h_n(A_n, \phi_n) = \frac{A_n \exp(i \phi_n)}{|A_n \exp(i \phi_n)|}$. -/
noncomputable def auxPolarHologram (A : Fin N → ℝ) (φ : Fin N → ℝ) (n : Fin N) : ℂ :=
  ((A n : ℂ) * Complex.exp ((φ n : ℂ) * Complex.I)) /
    (‖(A n : ℂ) * Complex.exp ((φ n : ℂ) * Complex.I)‖ : ℂ)

/-- Definitional equation for `auxPolarHologram`. -/
theorem auxPolarHologram_def (A : Fin N → ℝ) (φ : Fin N → ℝ) :
    auxPolarHologram A φ = fun n ↦
      ((A n : ℂ) * Complex.exp ((φ n : ℂ) * Complex.I)) /
        (‖(A n : ℂ) * Complex.exp ((φ n : ℂ) * Complex.I)‖ : ℂ) := rfl

/-- Pointwise evaluation of `auxPolarHologram`. -/
@[simp, grind =]
theorem auxPolarHologram_apply (A : Fin N → ℝ) (φ : Fin N → ℝ) (n : Fin N) :
    auxPolarHologram A φ n =
      ((A n : ℂ) * Complex.exp ((φ n : ℂ) * Complex.I)) /
        (‖(A n : ℂ) * Complex.exp ((φ n : ℂ) * Complex.I)‖ : ℂ) := rfl

/-- Whenever all auxiliary amplitudes are strictly positive ($A_n > 0$), `auxPolarHologram A φ`
coincides identically with the unit-amplitude normalized hologram `unitPolarHologram φ`. -/
theorem auxPolarHologram_eq_unitPolarHologram {A : Fin N → ℝ} (hA : ∀ n, 0 < A n)
    (φ : Fin N → ℝ) :
    auxPolarHologram A φ = unitPolarHologram φ := by
  ext n
  have hnorm : ‖(A n : ℂ) * Complex.exp ((φ n : ℂ) * Complex.I)‖ = A n := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hA n),
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hAne : (A n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hA n).ne'
  rw [auxPolarHologram_apply, unitPolarHologram_apply, hnorm, mul_div_cancel_left₀ _ hAne]

/-- Positive auxiliary amplitudes do not alter the propagated screen wavefront. -/
theorem propagate_auxPolarHologram (w : Matrix (Fin M) (Fin N) ℂ) {A : Fin N → ℝ}
    (hA : ∀ n, 0 < A n) (φ : Fin N → ℝ) :
    propagate w (auxPolarHologram A φ) = propagate w (unitPolarHologram φ) := by
  rw [auxPolarHologram_eq_unitPolarHologram hA φ]

end AuxiliaryAmplitude

end Papers.arxiv_2403_10560
