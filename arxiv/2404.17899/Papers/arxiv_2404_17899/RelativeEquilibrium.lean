module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna-Monika Muscas, Daniel Pasca, Cristina
   Stoica, "Stability of the regular $n$-gon rotating equilibria with logarithm interaction",
   arXiv:2404.17899, https://arxiv.org/abs/2404.17899. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import PaperLib.Analysis.Fourier.CosecantSum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Regular $n$-Gon Relative Equilibria with Logarithmic Interaction

This module formalizes the equations of motion, dimensional-to-dimensionless rescaling, and
angular-velocity-to-radius relations for regular $n$-gon rotating relative equilibria in the planar
$(n + 1)$-body and central-massless $n$-body problems with logarithmic pairwise potential, together
with the Newtonian inverse-square comparison.

## Main declarations

- **Polygon angles and roots of unity**: `ngonAngle`, `ngonRoot`, `ngonRoot_add`, `ngonRoot_sub`,
  `ngonRoot_zero`, `ngonRoot_natCast`, `norm_ngonRoot`, `ngonRoot_ne_zero`.
- **Logarithmic $(n + 1)$-body equations and rescaling**: `logAccelDimensional`, `logAccel`,
  `IsLogNBodySolution`, `logAccelDimensional_rescale`, `isLogNBodySolution_of_dimensional`.
- **Regular $n$-gon relative equilibrium ansatz**: `ngonRelativeEquilibrium`,
  `deriv_deriv_ngonRelativeEquilibrium`, `ngonRelativeEquilibrium_sub_eq`,
  `norm_ngonRelativeEquilibrium_sub`, `logAccel_ngonRelativeEquilibrium_sum_Ico`,
  `logAccel_ngonRelativeEquilibrium`, `isLogNBodySolution_ngonRelativeEquilibrium_iff`,
  `omega_ne_zero_of_isLogNBodySolution_ngonRelativeEquilibrium`.
- **Central-massless logarithmic $n$-ring**: `masslessLogAccel`, `IsMasslessLogNBodySolution`,
  `masslessNgonRelativeEquilibrium`, `masslessLogAccel_ngonRelativeEquilibrium`,
  `isMasslessLogNBodySolution_ngon_iff`.
- **Newtonian inverse-square comparison**: `newtonianAccel`, `newtonianRadialAccel`,
  `newtonianAngularVelSq_iff`.

## Source correspondence

Anchored to `main.tex` (Sections 2 and 5):

- `\label{e1}`: `logAccelDimensional`.
- `\label{e2}`: `logAccel`, `IsLogNBodySolution`, `logAccelDimensional_rescale`,
  `isLogNBodySolution_of_dimensional`.
- `\label{e3}`: `ngonAngle`, `ngonRoot`, `ngonRelativeEquilibrium`.
- `\label{e4}`: `deriv_deriv_ngonRelativeEquilibrium`.
- `\label{e5}`: `ngonRelativeEquilibrium_sub_eq`, `ngonRelativeEquilibrium_sub_zero_eq`.
- `\label{e6}`: `norm_ngonRelativeEquilibrium_sub`, `normSq_ngonRelativeEquilibrium_sub`.
- `\label{e7}`: `logAccel_ngonRelativeEquilibrium_sum_Ico`.
- `\label{e8_n}`, `\label{e8}`: `logAccel_ngonRelativeEquilibrium`,
  `isLogNBodySolution_ngonRelativeEquilibrium_iff`.
- `\label{eq-RE-Newton}`: `newtonianAccel`, `newtonianRadialAccel`, `newtonianAngularVelSq_iff`.
- `\label{wcm1}`: `masslessLogAccel`, `IsMasslessLogNBodySolution`,
  `masslessNgonRelativeEquilibrium`, `masslessLogAccel_ngonRelativeEquilibrium`,
  `isMasslessLogNBodySolution_ngon_iff`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2404_17899

@[expose] public section

/-! ### Polygon vertex angles and roots of unity -/

/-- The $j$-th vertex angle `2 * π * j / n` of a regular $n$-gon. -/
noncomputable def ngonAngle (n : ℕ) (j : ℕ) : ℝ :=
  2 * Real.pi * j / n

/-- Definitional unfolding of `ngonAngle`. -/
theorem ngonAngle_def (n j : ℕ) : ngonAngle n j = 2 * Real.pi * j / n :=
  rfl

@[simp, grind =]
theorem ngonAngle_zero (n : ℕ) : ngonAngle n 0 = 0 := by
  simp [ngonAngle]

/-- Additivity of `ngonAngle` in the vertex index. -/
theorem ngonAngle_add (n j k : ℕ) : ngonAngle n (j + k) = ngonAngle n j + ngonAngle n k := by
  simp only [ngonAngle, Nat.cast_add]
  ring

/-- Subtractivity of `ngonAngle` for `k ≤ j`. -/
theorem ngonAngle_sub (n : ℕ) {j k : ℕ} (h : k ≤ j) :
    ngonAngle n (j - k) = ngonAngle n j - ngonAngle n k := by
  simp only [ngonAngle, Nat.cast_sub h]
  ring

/-- The $j$-th $n$-th root of unity `exp (I * (2 * π * j / n))`. -/
noncomputable def ngonRoot (n : ℕ) (j : ℕ) : ℂ :=
  Complex.exp (Complex.I * ngonAngle n j)

/-- Definitional unfolding of `ngonRoot`. -/
theorem ngonRoot_def (n j : ℕ) : ngonRoot n j = Complex.exp (Complex.I * ngonAngle n j) :=
  rfl

@[simp, grind =]
theorem ngonRoot_zero (n : ℕ) : ngonRoot n 0 = 1 := by
  simp [ngonRoot]

@[simp, grind =]
theorem ngonRoot_natCast (n : ℕ) : ngonRoot n n = 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hang : Complex.I * (ngonAngle n n : ℂ) = 2 * Real.pi * Complex.I := by
      simp only [ngonAngle]
      push_cast
      field_simp
    rw [ngonRoot_def, hang, Complex.exp_two_pi_mul_I]

/-- Multiplicativity of `ngonRoot` in the vertex index. -/
theorem ngonRoot_add (n j k : ℕ) : ngonRoot n (j + k) = ngonRoot n j * ngonRoot n k := by
  rw [ngonRoot_def, ngonRoot_def, ngonRoot_def, ngonAngle_add, Complex.ofReal_add, mul_add,
    Complex.exp_add]

/-- Division property of `ngonRoot` for `k ≤ j`. -/
theorem ngonRoot_sub (n : ℕ) {j k : ℕ} (h : k ≤ j) :
    ngonRoot n (j - k) = ngonRoot n j / ngonRoot n k := by
  rw [ngonRoot_def, ngonRoot_def, ngonRoot_def, ngonAngle_sub n h, Complex.ofReal_sub, mul_sub,
    Complex.exp_sub]

@[simp, grind =]
theorem norm_ngonRoot (n j : ℕ) : ‖ngonRoot n j‖ = 1 := by
  rw [ngonRoot_def, mul_comm, Complex.norm_exp_ofReal_mul_I]

@[simp]
theorem ngonRoot_ne_zero (n j : ℕ) : ngonRoot n j ≠ 0 :=
  Complex.exp_ne_zero _

private lemma ngonRoot_add_mul_left (n m q : ℕ) :
    ngonRoot n (m + n * q) = ngonRoot n m := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, ngonRoot_add, ngonRoot_natCast, mul_one, ih]

private lemma ngonRoot_mod (n m : ℕ) :
    ngonRoot n (m % n) = ngonRoot n m := by
  conv_rhs => rw [← Nat.mod_add_div m n, ngonRoot_add_mul_left]

private lemma fin_sub_val_ge_one {n : ℕ} {j k : Fin n} (hkj : k ≠ j) :
    1 ≤ (k - j).val := by
  have hne : NeZero n := ⟨j.pos.ne'⟩
  refine Nat.one_le_iff_ne_zero.mpr fun h ↦ hkj ?_
  have hsub0 : k - j = 0 := Fin.ext h
  calc
    k = (k - j) + j := (sub_add_cancel k j).symm
    _ = 0 + j := by rw [hsub0]
    _ = j := zero_add j

private lemma ngonRoot_fin_eq_mul {n : ℕ} (j k : Fin n) :
    ngonRoot n k.val = ngonRoot n j.val * ngonRoot n (k - j).val := by
  have hne : NeZero n := ⟨j.pos.ne'⟩
  have hval : ((k - j).val + j.val) % n = k.val := by
    rw [← Fin.val_add, sub_add_cancel]
  rw [← ngonRoot_add, Nat.add_comm j.val, ← ngonRoot_mod n ((k - j).val + j.val), hval]

/-! ### Logarithmic $(n + 1)$-body equations of motion and rescaling -/

/-- Dimensional acceleration of the $j$-th outer body (`0 ≤ j < n`) in the planar $(n + 1)$-body
problem with logarithmic potential, central mass `M` at index `Fin.last n`, equal outer masses `m`,
and coupling constant `G`. -/
noncomputable def logAccelDimensional (G M m : ℝ) (n : ℕ) (z : Fin (n + 1) → ℂ) (j : Fin n) : ℂ :=
  -((G * M : ℝ) : ℂ) * (z j.castSucc - z (Fin.last n)) /
      (Complex.normSq (z j.castSucc - z (Fin.last n)) : ℂ) +
    ∑ k ∈ Finset.univ.erase j,
      ((G * m : ℝ) : ℂ) * (z k.castSucc - z j.castSucc) /
        (Complex.normSq (z k.castSucc - z j.castSucc) : ℂ)

/-- Dimensionless acceleration of the $j$-th outer body (`0 ≤ j < n`) in the planar $(n + 1)$-body
problem with logarithmic potential and mass ratio `μ = m / M`. -/
noncomputable def logAccel (n : ℕ) (μ : ℝ) (z : Fin (n + 1) → ℂ) (j : Fin n) : ℂ :=
  -(z j.castSucc - z (Fin.last n)) /
      (Complex.normSq (z j.castSucc - z (Fin.last n)) : ℂ) +
    ∑ k ∈ Finset.univ.erase j,
      (μ : ℂ) * (z k.castSucc - z j.castSucc) /
        (Complex.normSq (z k.castSucc - z j.castSucc) : ℂ)

/-- Definitional unfolding of `logAccel`. -/
theorem logAccel_def (n : ℕ) (μ : ℝ) (z : Fin (n + 1) → ℂ) (j : Fin n) :
    logAccel n μ z j =
      -(z j.castSucc - z (Fin.last n)) /
          (Complex.normSq (z j.castSucc - z (Fin.last n)) : ℂ) +
        ∑ k ∈ Finset.univ.erase j,
          (μ : ℂ) * (z k.castSucc - z j.castSucc) /
            (Complex.normSq (z k.castSucc - z j.castSucc) : ℂ) :=
  rfl

/-- A trajectory `z : Fin (n + 1) → ℝ → ℂ` solves the dimensionless logarithmic $(n + 1)$-body
equations of motion with fixed central body at the origin and mass ratio `μ`. -/
def IsLogNBodySolution (n : ℕ) (μ : ℝ) (z : Fin (n + 1) → ℝ → ℂ) : Prop :=
  z (Fin.last n) = 0 ∧
    ∀ j : Fin n, ∀ t : ℝ, deriv (deriv (z j.castSucc)) t = logAccel n μ (fun i ↦ z i t) j

private lemma rescale_log_term {c r₀ : ℝ} (hr₀ : r₀ ≠ 0) (w : ℂ) :
    ((c * r₀ : ℝ) : ℂ) * ((r₀ : ℂ) * w) / (Complex.normSq ((r₀ : ℂ) * w) : ℂ) =
      (c : ℂ) * w / (Complex.normSq w : ℂ) := by
  have hr₀_c : (r₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₀
  rw [Complex.normSq_mul, Complex.normSq_ofReal]
  push_cast
  field_simp

/-- Spatial rescaling `Z = r₀ • z` transforms the dimensional logarithmic $(n + 1)$-body
acceleration into `(G * M / r₀) • logAccel n (m / M) z`. -/
theorem logAccelDimensional_rescale {G M m r₀ : ℝ} (hM : M ≠ 0) (hr₀ : r₀ ≠ 0)
    (n : ℕ) (z : Fin (n + 1) → ℂ) (j : Fin n) :
    logAccelDimensional G M m n (fun i ↦ (r₀ : ℂ) * z i) j =
      ((G * M / r₀ : ℝ) : ℂ) * logAccel n (m / M) z j := by
  have hM_c : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM
  have hr₀_c : (r₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₀
  simp only [logAccelDimensional, logAccel]
  have hcentral :
      -((G * M : ℝ) : ℂ) * ((r₀ : ℂ) * z j.castSucc - (r₀ : ℂ) * z (Fin.last n)) /
          (Complex.normSq ((r₀ : ℂ) * z j.castSucc - (r₀ : ℂ) * z (Fin.last n)) : ℂ) =
        ((G * M / r₀ : ℝ) : ℂ) *
          (-(z j.castSucc - z (Fin.last n)) /
            (Complex.normSq (z j.castSucc - z (Fin.last n)) : ℂ)) := by
    have hdiff : (r₀ : ℂ) * z j.castSucc - (r₀ : ℂ) * z (Fin.last n) =
        (r₀ : ℂ) * (z j.castSucc - z (Fin.last n)) := by ring
    rw [hdiff, Complex.normSq_mul, Complex.normSq_ofReal]
    push_cast
    field_simp
  have hpair : ∀ k ∈ Finset.univ.erase j,
      ((G * m : ℝ) : ℂ) * ((r₀ : ℂ) * z k.castSucc - (r₀ : ℂ) * z j.castSucc) /
          (Complex.normSq ((r₀ : ℂ) * z k.castSucc - (r₀ : ℂ) * z j.castSucc) : ℂ) =
        ((G * M / r₀ : ℝ) : ℂ) *
          (((m / M : ℝ) : ℂ) * (z k.castSucc - z j.castSucc) /
            (Complex.normSq (z k.castSucc - z j.castSucc) : ℂ)) := by
    intro k _
    have hdiff : (r₀ : ℂ) * z k.castSucc - (r₀ : ℂ) * z j.castSucc =
        (r₀ : ℂ) * (z k.castSucc - z j.castSucc) := by ring
    have hcoef : (G * m : ℝ) = ((G * M / r₀) * (m / M)) * r₀ := by field_simp
    rw [hdiff, hcoef, rescale_log_term hr₀]
    push_cast
    ring
  rw [hcentral, Finset.sum_congr rfl hpair, ← Finset.mul_sum, ← mul_add]

private lemma deriv_comp_div_const (f : ℝ → ℂ) {t₀ : ℝ} (ht₀ : t₀ ≠ 0) :
    deriv (fun T ↦ f (T / t₀)) = fun T ↦ deriv f (T / t₀) * ((t₀ : ℂ))⁻¹ := by
  ext T
  by_cases hf : DifferentiableAt ℝ f (T / t₀)
  · have hlin : HasDerivAt (fun s : ℝ ↦ s / t₀) t₀⁻¹ T := by
      simpa using (hasDerivAt_id T).div_const t₀
    have hcomp : HasDerivAt (fun s : ℝ ↦ f (s / t₀)) (t₀⁻¹ • deriv f (T / t₀)) T :=
      HasDerivAt.scomp T hf.hasDerivAt hlin
    rw [hcomp.deriv, Complex.real_smul, Complex.ofReal_inv, mul_comm]
  · have hnot : ¬ DifferentiableAt ℝ (fun s ↦ f (s / t₀)) T := by
      intro hcomp
      have hmul : HasDerivAt (fun u : ℝ ↦ u * t₀) t₀ (T / t₀) := by
        simpa using (hasDerivAt_id (T / t₀)).mul_const t₀
      have hcomp' : DifferentiableAt ℝ (fun s ↦ f (s / t₀)) ((T / t₀) * t₀) := by
        rwa [div_mul_cancel₀ T ht₀]
      have hrec : DifferentiableAt ℝ ((fun s ↦ f (s / t₀)) ∘ (fun u ↦ u * t₀)) (T / t₀) :=
        hcomp'.comp (T / t₀) hmul.differentiableAt
      have heq : ((fun s ↦ f (s / t₀)) ∘ (fun u ↦ u * t₀)) = f := by
        ext u
        simp [mul_div_cancel_right₀ u ht₀]
      rw [heq] at hrec
      exact hf hrec
    rw [deriv_zero_of_not_differentiableAt hf, deriv_zero_of_not_differentiableAt hnot,
      zero_mul]

/-- Under characteristic space-time scales `(t₀, r₀)` satisfying `r₀ ^ 2 = G * M * t₀ ^ 2`, a
dimensional trajectory `Z i T = r₀ * z i (T / t₀)` solving the dimensional logarithmic
$(n + 1)$-body equations yields a solution `z` to the dimensionless system with `μ = m / M`. -/
theorem isLogNBodySolution_of_dimensional {G M m r₀ t₀ : ℝ} (hM : M ≠ 0) (hr₀ : r₀ ≠ 0)
    (ht₀ : t₀ ≠ 0) (hscale : r₀ ^ 2 = G * M * t₀ ^ 2) {n : ℕ}
    {z : Fin (n + 1) → ℝ → ℂ}
    (hZ_last : (fun T ↦ (r₀ : ℂ) * z (Fin.last n) (T / t₀)) = 0)
    (hZ_eq : ∀ j : Fin n, ∀ T : ℝ,
      deriv (deriv (fun S ↦ (r₀ : ℂ) * z j.castSucc (S / t₀))) T =
        logAccelDimensional G M m n (fun i ↦ (r₀ : ℂ) * z i (T / t₀)) j) :
    IsLogNBodySolution n (m / M) z := by
  have hr₀_c : (r₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₀
  have ht₀_c : (t₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht₀
  refine ⟨?_, ?_⟩
  · ext t
    have h0 := congrFun hZ_last (t * t₀)
    simp only [Pi.zero_apply, mul_div_cancel_right₀ t ht₀, mul_eq_zero, hr₀_c, false_or] at h0
    exact h0
  · intro j t
    have h1 : deriv (fun S ↦ (r₀ : ℂ) * z j.castSucc (S / t₀)) =
        fun S ↦ (r₀ : ℂ) * (deriv (z j.castSucc) (S / t₀) * (t₀ : ℂ)⁻¹) := by
      ext S
      rw [deriv_const_mul_field]
      congr 1
      exact congrFun (deriv_comp_div_const _ ht₀) S
    have h2 : deriv (deriv (fun S ↦ (r₀ : ℂ) * z j.castSucc (S / t₀))) (t * t₀) =
        ((r₀ / t₀ ^ 2 : ℝ) : ℂ) * deriv (deriv (z j.castSucc)) t := by
      rw [h1, deriv_const_mul_field]
      have hmul : deriv (fun S ↦ deriv (z j.castSucc) (S / t₀) * (t₀ : ℂ)⁻¹) =
          fun S ↦ deriv (fun u ↦ deriv (z j.castSucc) (u / t₀)) S * (t₀ : ℂ)⁻¹ := by
        ext S
        exact deriv_mul_const_field (t₀ : ℂ)⁻¹
      rw [hmul, deriv_comp_div_const _ ht₀]
      simp only [mul_div_cancel_right₀ t ht₀]
      push_cast
      ring
    have heq := hZ_eq j (t * t₀)
    simp only [mul_div_cancel_right₀ t ht₀] at heq
    rw [h2, logAccelDimensional_rescale hM hr₀] at heq
    have hcoef : (r₀ / t₀ ^ 2 : ℝ) = G * M / r₀ := by
      field_simp
      linarith
    have hcoef_ne : ((r₀ / t₀ ^ 2 : ℝ) : ℂ) ≠ 0 := by
      rw [Complex.ofReal_ne_zero]
      exact div_ne_zero hr₀ (pow_ne_zero 2 ht₀)
    rw [hcoef] at heq
    exact mul_left_cancel₀ (hcoef ▸ hcoef_ne) heq

/-! ### Regular $n$-gon relative equilibrium ansatz and force balance -/

/-- Regular $n$-gon rotating relative equilibrium ansatz of circumradius `r` and angular velocity
`ω`: outer body `j.castSucc` moves along `r * exp (I * (ω * t + 2 * π * j / n))` while the central
body `Fin.last n` remains fixed at `0`. -/
noncomputable def ngonRelativeEquilibrium (r ω : ℝ) (n : ℕ) (i : Fin (n + 1)) (t : ℝ) : ℂ :=
  Fin.lastCases 0
    (fun j ↦ (r : ℂ) * Complex.exp (Complex.I * ((ω : ℂ) * t + ngonAngle n j))) i

@[simp, grind =]
theorem ngonRelativeEquilibrium_castSucc (r ω : ℝ) (n : ℕ) (j : Fin n) (t : ℝ) :
    ngonRelativeEquilibrium r ω n j.castSucc t =
      (r : ℂ) * Complex.exp (Complex.I * ((ω : ℂ) * t + ngonAngle n j)) := by
  simp [ngonRelativeEquilibrium]

@[simp, grind =]
theorem ngonRelativeEquilibrium_last (r ω : ℝ) (n : ℕ) (t : ℝ) :
    ngonRelativeEquilibrium r ω n (Fin.last n) t = 0 := by
  simp [ngonRelativeEquilibrium]

@[simp, grind =]
theorem ngonRelativeEquilibrium_last_eq_zero (r ω : ℝ) (n : ℕ) :
    ngonRelativeEquilibrium r ω n (Fin.last n) = 0 := by
  ext t
  simp

theorem ngonRelativeEquilibrium_castSucc_ne_zero {r : ℝ} (hr : r ≠ 0) (ω : ℝ) (n : ℕ)
    (j : Fin n) (t : ℝ) :
    ngonRelativeEquilibrium r ω n j.castSucc t ≠ 0 := by
  rw [ngonRelativeEquilibrium_castSucc]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hr) (Complex.exp_ne_zero _)

/-- Squared modulus of an outer body position along `ngonRelativeEquilibrium`. -/
theorem normSq_ngonRelativeEquilibrium_castSucc (r ω : ℝ) (n : ℕ) (j : Fin n) (t : ℝ) :
    Complex.normSq (ngonRelativeEquilibrium r ω n j.castSucc t) = r ^ 2 := by
  have hang : Complex.I * ((ω : ℂ) * t + ngonAngle n j) =
      ((ω * t + ngonAngle n j : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [ngonRelativeEquilibrium_castSucc, Complex.normSq_mul, Complex.normSq_ofReal, hang,
    Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]
  ring

/-- Second time derivative of an outer body along `ngonRelativeEquilibrium`. -/
theorem deriv_deriv_ngonRelativeEquilibrium (r ω : ℝ) (n : ℕ) (j : Fin n) (t : ℝ) :
    deriv (deriv (ngonRelativeEquilibrium r ω n j.castSucc)) t =
      -((ω : ℂ) ^ 2) * ngonRelativeEquilibrium r ω n j.castSucc t := by
  have hd1 : deriv (ngonRelativeEquilibrium r ω n j.castSucc) =
      fun s : ℝ ↦ (r : ℂ) *
        (Complex.exp (Complex.I * ((ω : ℂ) * (s : ℂ) + ngonAngle n j)) * (Complex.I * ω)) := by
    ext s
    have hlin : HasDerivAt (fun u : ℝ ↦ Complex.I * ((ω : ℂ) * (u : ℂ) + ngonAngle n j))
        (Complex.I * ω) s := by
      have hid : HasDerivAt (fun u : ℝ ↦ (u : ℂ)) 1 s := by
        simpa using (hasDerivAt_id s).ofReal_comp
      simpa using ((hid.const_mul (ω : ℂ)).add_const (ngonAngle n j : ℂ)).const_mul Complex.I
    have hexp :
        HasDerivAt (fun u : ℝ ↦ Complex.exp (Complex.I * ((ω : ℂ) * (u : ℂ) + ngonAngle n j)))
          (Complex.exp (Complex.I * ((ω : ℂ) * (s : ℂ) + ngonAngle n j)) * (Complex.I * ω)) s :=
      hlin.cexp
    have heq_fn : ngonRelativeEquilibrium r ω n j.castSucc =
        fun u : ℝ ↦
          (r : ℂ) * Complex.exp (Complex.I * ((ω : ℂ) * (u : ℂ) + ngonAngle n j)) := by
      ext u
      exact ngonRelativeEquilibrium_castSucc r ω n j u
    rw [heq_fn]
    exact (hexp.const_mul (r : ℂ)).deriv
  rw [hd1]
  have hlin2 : HasDerivAt (fun u : ℝ ↦ Complex.I * ((ω : ℂ) * (u : ℂ) + ngonAngle n j))
      (Complex.I * ω) t := by
    have hid : HasDerivAt (fun u : ℝ ↦ (u : ℂ)) 1 t := by
      simpa using (hasDerivAt_id t).ofReal_comp
    simpa using ((hid.const_mul (ω : ℂ)).add_const (ngonAngle n j : ℂ)).const_mul Complex.I
  have hexp2 : HasDerivAt
      (fun u : ℝ ↦
        (r : ℂ) *
          (Complex.exp (Complex.I * ((ω : ℂ) * (u : ℂ) + ngonAngle n j)) * (Complex.I * ω)))
      ((r : ℂ) * ((Complex.exp (Complex.I * ((ω : ℂ) * (t : ℂ) + ngonAngle n j)) *
        (Complex.I * ω)) * (Complex.I * ω))) t :=
    ((hlin2.cexp).mul_const (Complex.I * ω)).const_mul (r : ℂ)
  rw [hexp2.deriv, ngonRelativeEquilibrium_castSucc]
  calc
    (r : ℂ) * ((Complex.exp (Complex.I * ((ω : ℂ) * t + ngonAngle n j)) * (Complex.I * ω)) *
        (Complex.I * ω))
      = (r : ℂ) * Complex.exp (Complex.I * ((ω : ℂ) * t + ngonAngle n j)) *
          (Complex.I * Complex.I) * (ω : ℂ) ^ 2 := by ring
    _ = -((ω : ℂ) ^ 2) * ((r : ℂ) * Complex.exp (Complex.I * ((ω : ℂ) * t + ngonAngle n j))) := by
          rw [Complex.I_mul_I]
          ring

private lemma ngonRoot_sub_one_eq (n m : ℕ) :
    ngonRoot n m - 1 =
      Complex.exp (Complex.I * (Real.pi * m / n)) *
        (2 * Complex.I * Real.sin (Real.pi * m / n)) := by
  set α : ℝ := Real.pi * m / n
  have hα : Complex.I * (Real.pi * (m : ℂ) / n) = (α : ℂ) * Complex.I := by
    simp only [α]
    push_cast
    ring
  have h1 : Complex.I * (ngonAngle n m : ℂ) =
      ((α : ℂ) * Complex.I) + ((α : ℂ) * Complex.I) := by
    simp only [ngonAngle, α]
    push_cast
    ring
  have h2 : (1 : ℂ) =
      Complex.exp ((α : ℂ) * Complex.I) * Complex.exp (((-α : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    simp
  rw [ngonRoot_def, h1, Complex.exp_add, h2, ← mul_sub, Complex.exp_ofReal_mul_I,
    Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg, hα, Complex.exp_ofReal_mul_I]
  push_cast
  ring

/-- Chord vector between two outer bodies `k` and `j` in `ngonRelativeEquilibrium`. -/
theorem ngonRelativeEquilibrium_sub_eq (r ω : ℝ) (n : ℕ) (j k : Fin n) (t : ℝ) :
    ngonRelativeEquilibrium r ω n k.castSucc t - ngonRelativeEquilibrium r ω n j.castSucc t =
      ngonRelativeEquilibrium r ω n j.castSucc t *
        Complex.exp (Complex.I * (Real.pi * ((k - j).val : ℕ) / n)) *
        (2 * Complex.I * Real.sin (Real.pi * ((k - j).val : ℕ) / n)) := by
  have hz : ∀ l : Fin n,
      ngonRelativeEquilibrium r ω n l.castSucc t =
        (r : ℂ) * Complex.exp (Complex.I * ((ω : ℂ) * t)) * ngonRoot n l.val := by
    intro l
    rw [ngonRelativeEquilibrium_castSucc, ngonRoot_def, mul_add, Complex.exp_add]
    ring
  calc
    ngonRelativeEquilibrium r ω n k.castSucc t - ngonRelativeEquilibrium r ω n j.castSucc t
      = (r : ℂ) * Complex.exp (Complex.I * ((ω : ℂ) * t)) * ngonRoot n j.val *
          (ngonRoot n (k - j).val - 1) := by
        rw [hz k, hz j, ngonRoot_fin_eq_mul j k]
        ring
    _ = ngonRelativeEquilibrium r ω n j.castSucc t *
          Complex.exp (Complex.I * (Real.pi * ((k - j).val : ℕ) / n)) *
          (2 * Complex.I * Real.sin (Real.pi * ((k - j).val : ℕ) / n)) := by
        rw [ngonRoot_sub_one_eq, hz j]
        ring

/-- Chord vector specialization at `j = 0`. -/
theorem ngonRelativeEquilibrium_sub_zero_eq (r ω : ℝ) {n : ℕ} [NeZero n] (k : Fin n) (t : ℝ) :
    ngonRelativeEquilibrium r ω n k.castSucc t -
        ngonRelativeEquilibrium r ω n (0 : Fin n).castSucc t =
      (r : ℂ) * Complex.exp (Complex.I * ((ω : ℂ) * t)) *
        Complex.exp (Complex.I * (Real.pi * k.val / n)) *
        (2 * Complex.I * Real.sin (Real.pi * k.val / n)) := by
  rw [ngonRelativeEquilibrium_sub_eq, sub_zero, ngonRelativeEquilibrium_castSucc]
  simp

/-- Squared chord length between two outer bodies `k` and `j` in `ngonRelativeEquilibrium`. -/
theorem normSq_ngonRelativeEquilibrium_sub (r ω : ℝ) (n : ℕ) (j k : Fin n) (t : ℝ) :
    Complex.normSq
        (ngonRelativeEquilibrium r ω n k.castSucc t -
          ngonRelativeEquilibrium r ω n j.castSucc t) =
      4 * r ^ 2 * (Real.sin (Real.pi * ((k - j).val : ℕ) / n)) ^ 2 := by
  have hz : ∀ l : Fin n,
      ngonRelativeEquilibrium r ω n l.castSucc t =
        (r : ℂ) * Complex.exp (Complex.I * ((ω : ℂ) * t)) * ngonRoot n l.val := by
    intro l
    rw [ngonRelativeEquilibrium_castSucc, ngonRoot_def, mul_add, Complex.exp_add]
    ring
  have hsub : ngonRelativeEquilibrium r ω n k.castSucc t -
      ngonRelativeEquilibrium r ω n j.castSucc t =
      (r : ℂ) * Complex.exp (Complex.I * ((ω : ℂ) * t)) * ngonRoot n j.val *
        (ngonRoot n (k - j).val - 1) := by
    rw [hz k, hz j, ngonRoot_fin_eq_mul j k]
    ring
  have hang : Complex.I * ((ω : ℂ) * t) = ((ω * t : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  have hroot : ngonRoot n (k - j).val =
      Complex.exp (2 * Real.pi * Complex.I * (((k - j).val : ℤ)) / n) := by
    rw [ngonRoot_def, ngonAngle_def]
    congr 1
    push_cast
    ring
  rw [hsub, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_ofReal,
    hang, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I,
    Complex.normSq_eq_norm_sq (ngonRoot n j.val), norm_ngonRoot, hroot,
    PaperLib.Complex.normSq_exp_two_pi_I_mul_div_sub_one]
  simp only [Int.cast_natCast]
  ring

/-- Euclidean chord length `‖z_k - z_j‖ = 2 * r * sin (π * (k - j) / n)` between distinct outer
bodies `k ≠ j` along `ngonRelativeEquilibrium` for `r > 0`. -/
theorem norm_ngonRelativeEquilibrium_sub {r : ℝ} (hr : 0 < r) (ω : ℝ) (n : ℕ) {j k : Fin n}
    (hkj : k ≠ j) (t : ℝ) :
    ‖ngonRelativeEquilibrium r ω n k.castSucc t - ngonRelativeEquilibrium r ω n j.castSucc t‖ =
      2 * r * Real.sin (Real.pi * ((k - j).val : ℕ) / n) := by
  have hm₁ : 1 ≤ (k - j).val := fin_sub_val_ge_one hkj
  have hmn : (k - j).val < n := (k - j).isLt
  have hsin_pos : 0 < Real.sin (Real.pi * ((k - j).val : ℕ) / n) :=
    PaperLib.Real.sin_pi_mul_div_pos hm₁ hmn
  have hsq : ‖ngonRelativeEquilibrium r ω n k.castSucc t -
      ngonRelativeEquilibrium r ω n j.castSucc t‖ ^ 2 =
      (2 * r * Real.sin (Real.pi * ((k - j).val : ℕ) / n)) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, normSq_ngonRelativeEquilibrium_sub]
    ring
  have hpos1 : 0 ≤ ‖ngonRelativeEquilibrium r ω n k.castSucc t -
      ngonRelativeEquilibrium r ω n j.castSucc t‖ := norm_nonneg _
  have hpos2 : 0 ≤ 2 * r * Real.sin (Real.pi * ((k - j).val : ℕ) / n) := by positivity
  nlinarith

private lemma pairwise_ngon_summand {r : ℝ} (hr : r ≠ 0) (ω : ℝ) (n : ℕ) (j k : Fin n)
    (hkj : k ≠ j) (t : ℝ) :
    (ngonRelativeEquilibrium r ω n k.castSucc t - ngonRelativeEquilibrium r ω n j.castSucc t) /
        (Complex.normSq
          (ngonRelativeEquilibrium r ω n k.castSucc t -
            ngonRelativeEquilibrium r ω n j.castSucc t) : ℂ) =
      -(((1 / (2 * r ^ 2) : ℝ) : ℂ) *
          (1 - Complex.I *
            (Real.cos (Real.pi * ((k - j).val : ℕ) / n) /
              Real.sin (Real.pi * ((k - j).val : ℕ) / n)))) *
        ngonRelativeEquilibrium r ω n j.castSucc t := by
  have hm₁ : 1 ≤ (k - j).val := fin_sub_val_ge_one hkj
  have hmn : (k - j).val < n := (k - j).isLt
  have hsin_ne : Real.sin (Real.pi * ((k - j).val : ℕ) / n) ≠ 0 :=
    PaperLib.Real.sin_pi_mul_div_ne_zero hm₁ hmn
  have hsin_c : (Real.sin (Real.pi * ((k - j).val : ℕ) / n) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hsin_ne
  have hr_c : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have hang : Complex.I * (Real.pi * ((k - j).val : ℕ) / n : ℂ) =
      ((Real.pi * ((k - j).val : ℕ) / n : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [normSq_ngonRelativeEquilibrium_sub, ngonRelativeEquilibrium_sub_eq, hang,
    Complex.exp_ofReal_mul_I]
  push_cast
  set c : ℂ := Complex.cos (Real.pi * ((k - j).val : ℕ) / n)
  set s : ℂ := Complex.sin (Real.pi * ((k - j).val : ℕ) / n)
  have hs : s ≠ 0 := by
    dsimp only [s]
    exact_mod_cast hsin_ne
  field_simp
  calc
    Complex.I * (c + s * Complex.I) * 2 ^ 2
      = 4 * (c * Complex.I + s * (Complex.I * Complex.I)) := by ring
    _ = -(4 * (s - c * Complex.I)) := by
          rw [Complex.I_mul_I]
          ring

/-- Intermediate force-balance decomposition of `logAccel` on `ngonRelativeEquilibrium` over
`Finset.Ico 1 n` before cotangent cancellation. -/
theorem logAccel_ngonRelativeEquilibrium_sum_Ico {r : ℝ} (hr : r ≠ 0) (μ ω : ℝ) (n : ℕ)
    (j : Fin n) (t : ℝ) :
    logAccel n μ (fun i ↦ ngonRelativeEquilibrium r ω n i t) j =
      -(((1 / r ^ 2 : ℝ) : ℂ) +
          ((μ / (2 * r ^ 2) : ℝ) : ℂ) *
            ∑ k ∈ Finset.Ico 1 n,
              (1 - Complex.I *
                (Real.cos (Real.pi * k / n) / Real.sin (Real.pi * k / n)))) *
        ngonRelativeEquilibrium r ω n j.castSucc t := by
  have hr_c : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  simp only [logAccel, ngonRelativeEquilibrium_last, sub_zero,
    normSq_ngonRelativeEquilibrium_castSucc]
  have hcentral :
      -ngonRelativeEquilibrium r ω n j.castSucc t / ((r ^ 2 : ℝ) : ℂ) =
        -((1 / r ^ 2 : ℝ) : ℂ) * ngonRelativeEquilibrium r ω n j.castSucc t := by
    push_cast
    field_simp
  have hsum :
      ∑ k ∈ Finset.univ.erase j,
        (μ : ℂ) *
          (ngonRelativeEquilibrium r ω n k.castSucc t -
            ngonRelativeEquilibrium r ω n j.castSucc t) /
          (Complex.normSq
            (ngonRelativeEquilibrium r ω n k.castSucc t -
              ngonRelativeEquilibrium r ω n j.castSucc t) : ℂ) =
      -((μ / (2 * r ^ 2) : ℝ) : ℂ) *
        (∑ k ∈ Finset.Ico 1 n,
          (1 - Complex.I * (Real.cos (Real.pi * k / n) / Real.sin (Real.pi * k / n)))) *
        ngonRelativeEquilibrium r ω n j.castSucc t := by
    have hterm : ∀ k ∈ Finset.univ.erase j,
        (μ : ℂ) *
          (ngonRelativeEquilibrium r ω n k.castSucc t -
            ngonRelativeEquilibrium r ω n j.castSucc t) /
          (Complex.normSq
            (ngonRelativeEquilibrium r ω n k.castSucc t -
              ngonRelativeEquilibrium r ω n j.castSucc t) : ℂ) =
        (-((μ / (2 * r ^ 2) : ℝ) : ℂ) *
          (1 - Complex.I *
            (Real.cos (Real.pi * ((k - j).val : ℕ) / n) /
              Real.sin (Real.pi * ((k - j).val : ℕ) / n)))) *
          ngonRelativeEquilibrium r ω n j.castSucc t := by
      intro k hk
      have hkj : k ≠ j := Finset.ne_of_mem_erase hk
      rw [mul_div_assoc, pairwise_ngon_summand hr ω n j k hkj t]
      push_cast
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← Finset.mul_sum,
      PaperLib.Fin.sum_univ_erase_sub_val j
        (fun m ↦ 1 - Complex.I * (Real.cos (Real.pi * m / n) / Real.sin (Real.pi * m / n)))]
  rw [hcentral, hsum]
  ring

/-- Evaluation of the dimensionless logarithmic $(n + 1)$-body acceleration on
`ngonRelativeEquilibrium` for `2 ≤ n` and `r ≠ 0`: odd reflection cancels the imaginary cotangent
sum, leaving radial acceleration `-(1 + μ * (n - 1) / 2) / r ^ 2`. -/
theorem logAccel_ngonRelativeEquilibrium {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr : r ≠ 0) (μ ω : ℝ)
    (j : Fin n) (t : ℝ) :
    logAccel n μ (fun i ↦ ngonRelativeEquilibrium r ω n i t) j =
      -(((1 + μ * (n - 1) / 2) / r ^ 2 : ℝ) : ℂ) *
        ngonRelativeEquilibrium r ω n j.castSucc t := by
  have hr_c : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have hcot :
      ∑ k ∈ Finset.Ico 1 n,
        (1 - Complex.I * (Real.cos (Real.pi * k / n) / Real.sin (Real.pi * k / n))) =
      ((n - 1 : ℝ) : ℂ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one,
      ← Finset.mul_sum]
    simp_rw [← Complex.ofReal_div]
    rw [← Complex.ofReal_sum, PaperLib.Real.sum_cot_pi_mul_div_eq_zero, Complex.ofReal_zero,
      mul_zero, sub_zero, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    push_cast
    rfl
  rw [logAccel_ngonRelativeEquilibrium_sum_Ico hr μ ω n j t, hcot]
  push_cast
  field_simp

/-- Necessary and sufficient condition for `ngonRelativeEquilibrium r ω n` (`2 ≤ n`, `r ≠ 0`) to
solve the dimensionless logarithmic $(n + 1)$-body equations of motion:
`r ^ 2 * ω ^ 2 = 1 + μ * (n - 1) / 2`. -/
theorem isLogNBodySolution_ngonRelativeEquilibrium_iff {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr : r ≠ 0)
    (μ ω : ℝ) :
    IsLogNBodySolution n μ (ngonRelativeEquilibrium r ω n) ↔
      r ^ 2 * ω ^ 2 = 1 + μ * (n - 1) / 2 := by
  have hr_c : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  simp only [IsLogNBodySolution, ngonRelativeEquilibrium_last_eq_zero, true_and]
  constructor
  · intro hsol
    let j0 : Fin n := ⟨0, by omega⟩
    have heq := hsol j0 0
    rw [deriv_deriv_ngonRelativeEquilibrium, logAccel_ngonRelativeEquilibrium hn hr] at heq
    have hz_ne : ngonRelativeEquilibrium r ω n j0.castSucc 0 ≠ 0 :=
      ngonRelativeEquilibrium_castSucc_ne_zero hr ω n j0 0
    have hcoef : -((ω : ℂ) ^ 2) = -(((1 + μ * (n - 1) / 2) / r ^ 2 : ℝ) : ℂ) :=
      mul_right_cancel₀ hz_ne heq
    have hreal : ω ^ 2 = (1 + μ * (n - 1) / 2) / r ^ 2 := by
      refine Complex.ofReal_inj.mp ?_
      push_cast at hcoef ⊢
      linear_combination -hcoef
    field_simp at hreal
    linarith
  · intro hrel j t
    rw [deriv_deriv_ngonRelativeEquilibrium, logAccel_ngonRelativeEquilibrium hn hr]
    have hreal : ω ^ 2 = (1 + μ * (n - 1) / 2) / r ^ 2 := by
      field_simp
      linarith
    have hcoef : ((ω : ℂ) ^ 2) = (((1 + μ * (n - 1) / 2) / r ^ 2 : ℝ) : ℂ) := by
      exact_mod_cast hreal
    rw [hcoef]

/-- Because logarithmic attraction is strictly inward when `1 + μ * (n - 1) / 2 > 0`, no static
(`ω = 0`) regular $n$-gon equilibrium exists. -/
theorem omega_ne_zero_of_isLogNBodySolution_ngonRelativeEquilibrium {n : ℕ} (hn : 2 ≤ n)
    {r μ ω : ℝ} (hr : r ≠ 0) (hpos : 0 < 1 + μ * (n - 1) / 2)
    (hsol : IsLogNBodySolution n μ (ngonRelativeEquilibrium r ω n)) :
    ω ≠ 0 := by
  intro hω
  have hrel := (isLogNBodySolution_ngonRelativeEquilibrium_iff hn hr μ ω).mp hsol
  rw [hω] at hrel
  linarith

/-! ### Central-massless logarithmic $n$-ring relative equilibrium -/

/-- Acceleration of the $j$-th body in the central-massless ($M = 0$) logarithmic $n$-body
problem normalized by `G * m = 1`. -/
noncomputable def masslessLogAccel (n : ℕ) (z : Fin n → ℂ) (j : Fin n) : ℂ :=
  ∑ k ∈ Finset.univ.erase j,
    (z k - z j) / (Complex.normSq (z k - z j) : ℂ)

/-- A trajectory `z : Fin n → ℝ → ℂ` solves the central-massless logarithmic $n$-body equations of
motion. -/
def IsMasslessLogNBodySolution (n : ℕ) (z : Fin n → ℝ → ℂ) : Prop :=
  ∀ j : Fin n, ∀ t : ℝ, deriv (deriv (z j)) t = masslessLogAccel n (fun i ↦ z i t) j

/-- Regular $n$-gon rotating relative equilibrium ansatz for the central-massless $n$-ring. -/
noncomputable def masslessNgonRelativeEquilibrium (r ω : ℝ) (n : ℕ) (j : Fin n) (t : ℝ) : ℂ :=
  ngonRelativeEquilibrium r ω n j.castSucc t

/-- Evaluation of `masslessLogAccel` along `masslessNgonRelativeEquilibrium` for `2 ≤ n` and
`r ≠ 0`. -/
theorem masslessLogAccel_ngonRelativeEquilibrium {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr : r ≠ 0)
    (ω : ℝ) (j : Fin n) (t : ℝ) :
    masslessLogAccel n (fun i ↦ masslessNgonRelativeEquilibrium r ω n i t) j =
      -((((n - 1 : ℝ) / 2) / r ^ 2 : ℝ) : ℂ) * masslessNgonRelativeEquilibrium r ω n j t := by
  have hr_c : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  simp only [masslessLogAccel, masslessNgonRelativeEquilibrium]
  have hterm : ∀ k ∈ Finset.univ.erase j,
      (ngonRelativeEquilibrium r ω n k.castSucc t -
          ngonRelativeEquilibrium r ω n j.castSucc t) /
        (Complex.normSq
          (ngonRelativeEquilibrium r ω n k.castSucc t -
            ngonRelativeEquilibrium r ω n j.castSucc t) : ℂ) =
      (-(((1 / (2 * r ^ 2) : ℝ) : ℂ)) *
          (1 - Complex.I *
            (Real.cos (Real.pi * ((k - j).val : ℕ) / n) /
              Real.sin (Real.pi * ((k - j).val : ℕ) / n)))) *
        ngonRelativeEquilibrium r ω n j.castSucc t := by
    intro k hk
    rw [pairwise_ngon_summand hr ω n j k (Finset.ne_of_mem_erase hk) t]
    ring
  have hcot :
      ∑ k ∈ Finset.Ico 1 n,
        (1 - Complex.I * (Real.cos (Real.pi * k / n) / Real.sin (Real.pi * k / n))) =
      ((n - 1 : ℝ) : ℂ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one,
      ← Finset.mul_sum]
    simp_rw [← Complex.ofReal_div]
    rw [← Complex.ofReal_sum, PaperLib.Real.sum_cot_pi_mul_div_eq_zero, Complex.ofReal_zero,
      mul_zero, sub_zero, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    push_cast
    rfl
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← Finset.mul_sum,
    PaperLib.Fin.sum_univ_erase_sub_val j
      (fun m ↦ 1 - Complex.I * (Real.cos (Real.pi * m / n) / Real.sin (Real.pi * m / n))),
    hcot]
  push_cast
  field_simp

/-- Necessary and sufficient condition for `masslessNgonRelativeEquilibrium r ω n`
(`2 ≤ n`, `r ≠ 0`) to solve the central-massless logarithmic $n$-body equations of motion:
`r ^ 2 * ω ^ 2 = (n - 1) / 2`. -/
theorem isMasslessLogNBodySolution_ngon_iff {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr : r ≠ 0) (ω : ℝ) :
    IsMasslessLogNBodySolution n (masslessNgonRelativeEquilibrium r ω n) ↔
      r ^ 2 * ω ^ 2 = (n - 1 : ℝ) / 2 := by
  simp only [IsMasslessLogNBodySolution]
  constructor
  · intro hsol
    let j0 : Fin n := ⟨0, by omega⟩
    have heq := hsol j0 0
    change deriv (deriv (ngonRelativeEquilibrium r ω n j0.castSucc)) 0 =
      masslessLogAccel n (fun i ↦ masslessNgonRelativeEquilibrium r ω n i 0) j0 at heq
    rw [deriv_deriv_ngonRelativeEquilibrium, masslessLogAccel_ngonRelativeEquilibrium hn hr] at heq
    have hz_ne : masslessNgonRelativeEquilibrium r ω n j0 0 ≠ 0 :=
      ngonRelativeEquilibrium_castSucc_ne_zero hr ω n j0 0
    have hcoef : -((ω : ℂ) ^ 2) = -((((n - 1 : ℝ) / 2) / r ^ 2 : ℝ) : ℂ) :=
      mul_right_cancel₀ hz_ne heq
    have hreal : ω ^ 2 = ((n - 1 : ℝ) / 2) / r ^ 2 := by
      refine Complex.ofReal_inj.mp ?_
      push_cast at hcoef ⊢
      linear_combination -hcoef
    field_simp at hreal
    linarith
  · intro hrel j t
    change deriv (deriv (ngonRelativeEquilibrium r ω n j.castSucc)) t =
      masslessLogAccel n (fun i ↦ masslessNgonRelativeEquilibrium r ω n i t) j
    rw [deriv_deriv_ngonRelativeEquilibrium, masslessLogAccel_ngonRelativeEquilibrium hn hr]
    have hreal : ω ^ 2 = ((n - 1 : ℝ) / 2) / r ^ 2 := by
      field_simp
      linarith
    have hcoef : ((ω : ℂ) ^ 2) = ((((n - 1 : ℝ) / 2) / r ^ 2 : ℝ) : ℂ) := by
      exact_mod_cast hreal
    simp only [masslessNgonRelativeEquilibrium, hcoef]

/-! ### Newtonian inverse-square comparison -/

/-- Dimensionless Newtonian inverse-square acceleration of the $j$-th outer body in the planar
$(n + 1)$-body problem with mass ratio `μ`. -/
noncomputable def newtonianAccel (n : ℕ) (μ : ℝ) (z : Fin (n + 1) → ℂ) (j : Fin n) : ℂ :=
  -(z j.castSucc - z (Fin.last n)) /
      ((‖z j.castSucc - z (Fin.last n)‖ ^ 3 : ℝ) : ℂ) +
    ∑ k ∈ Finset.univ.erase j,
      (μ : ℂ) * (z k.castSucc - z j.castSucc) /
        ((‖z k.castSucc - z j.castSucc‖ ^ 3 : ℝ) : ℂ)

/-- Radial acceleration factor `ω ^ 2` for a regular $n$-gon relative equilibrium of radius `r`
in the Newtonian inverse-square $(n + 1)$-body problem with mass ratio `μ`. -/
noncomputable def newtonianRadialAccel (n : ℕ) (μ r : ℝ) : ℝ :=
  1 / r ^ 3 + (μ / (2 * r ^ 3)) * ∑ k ∈ Finset.Ico 1 n, 1 / (2 * Real.sin (Real.pi * k / n))

/-- Necessary and sufficient angular-velocity-to-radius relation for the Newtonian inverse-square
regular $n$-gon relative equilibrium when `r ≠ 0`:
`ω ^ 2 = newtonianRadialAccel n μ r` if and only if
`r ^ 3 * ω ^ 2 = 1 + (μ / 2) * ∑ k ∈ Finset.Ico 1 n, 1 / (2 * sin (π * k / n))`. -/
theorem newtonianAngularVelSq_iff (n : ℕ) (μ : ℝ) {r : ℝ} (hr : r ≠ 0) (ω : ℝ) :
    ω ^ 2 = newtonianRadialAccel n μ r ↔
      r ^ 3 * ω ^ 2 =
        1 + (μ / 2) * ∑ k ∈ Finset.Ico 1 n, 1 / (2 * Real.sin (Real.pi * k / n)) := by
  simp only [newtonianRadialAccel]
  constructor
  · intro h
    rw [h]
    field_simp
  · intro h
    field_simp
    linarith

end

end Papers.arxiv_2404_17899
