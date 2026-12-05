module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. Hamil, B. C. Lütfüoğlu, M. Merad,
   "Dunkl-Schrodinger Equation in Higher Dimension", arXiv:2409.12653 (v1),
   https://arxiv.org/abs/2409.12653, DOI: https://doi.org/10.1088/1402-4896/ada9b2. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_12653.Operators
public import PaperLib.Analysis.OrthogonalPolynomials.Jacobi

import all Papers.arxiv_2409_12653.Operators
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Exact Angular Eigenfunctions and Separation Eigenvalues

Formalizes Section 2.2 (`main.tex:324-422`) of `arXiv:2409.12653v1`: the exact Jacobi-polynomial
angular eigenfunctions `Θ₁, Θ₂, ..., Θ_k`, their reflection parities, their separated
differential equations for `angularOpFirst` (`J_{θ₁}`) and `angularOpHigher` (`J_{θ_j}`),
the separation eigenvalues `λ_j²`, and the explicit `Θ₂`, Table 1, and Table 2 specializations.

## Main declarations

* `parityNat`, `angularQuantumNumFirst`, `angularSolFirst`, `angularOpFirst_angularSolFirst`,
  `angularOpFirstR_angularSolFirst`: parity exponent and first angular eigenfunction (`sol1`).
* `angularQuantumNumHigher`, `angularSolHigher`, `angularOpHigher_angularSolHigher`,
  `angularOpHigherR_angularSolHigher`: higher angular eigenfunctions `Θ_j^{s_{j+1}}` and ODEs.
* `angularQuantumFamily`, `twoPartialAngularNat`, `angularSolAt`,
  `angularOpHigher_angularSolAt`: `d`-dimensional indexed family.
* `angularSolSecond_eq`, `angularOpHigher_angularSolSecond`, `angularSolHigher_table1_j3`..`j6`,
  `angularEigenval_first`, `angularEigenval_second`, `angularEigenval_table2_j3`..`j6`,
  `angularEigenval_table2_general`, and `angularWitness3D`: `Θ₂`, Tables 1–2, `d = 3` witness.

## Source correspondence

`main.tex` (`arXiv:2409.12653v1`), Section 2.2, lines 324–422.
-/

public section

noncomputable section

open Finset Filter
open scoped Real Topology

namespace Papers.arxiv_2409_12653

section PrivateHelpers

private lemma angularOpFirst_def (μ₀ μ₁ s₀ s₁ : ℝ) (g : ℝ → ℝ) (θ : ℝ) :
    angularOpFirst μ₀ μ₁ s₀ s₁ g θ = -deriv (deriv g) θ +
      2 * (μ₀ * Real.tan θ - μ₁ / Real.tan θ) * deriv g θ +
      (μ₀ * (1 - s₀) / (Real.cos θ) ^ 2 + μ₁ * (1 - s₁) / (Real.sin θ) ^ 2) * g θ := by rfl

private lemma angularOpHigher_def (Mprev μnext : ℝ) (k : ℕ) (snext : ℝ)
    (g : ℝ → ℝ) (θ : ℝ) :
    angularOpHigher Mprev μnext k snext g θ = -deriv (deriv g) θ -
      (((k : ℝ) + 2 * Mprev) / Real.tan θ - 2 * μnext * Real.tan θ) * deriv g θ +
      (μnext * (1 - snext) / (Real.cos θ) ^ 2) * g θ := by rfl

private lemma partialAngularSum_def {d : ℕ} (ℓ : Fin (d - 1) → ℝ) (k : ℕ) :
    partialAngularSum ℓ k = ∑ i : Fin (d - 1), if i.1 ≤ k then ℓ i else 0 := by rfl

private lemma partialDunklSum_def {d : ℕ} (μ : Fin d → ℝ) (k : ℕ) :
    partialDunklSum μ k = ∑ j : Fin d, if j.1 ≤ k then μ j else 0 := by rfl

private lemma angularEigenval_def {d : ℕ} (μ : Fin d → ℝ) (ℓ : Fin (d - 1) → ℝ) (k : ℕ) :
    angularEigenval μ ℓ k = 4 * partialAngularSum ℓ k *
      (partialAngularSum ℓ k + partialDunklSum μ (k + 1) + (k : ℝ) / 2) := by rfl

private lemma contDiff_poly_eval (P : Polynomial ℝ) : ContDiff ℝ ⊤ (fun x : ℝ ↦ P.eval x) := by
  induction P using Polynomial.induction_on with
  | C a => simpa using contDiff_const (c := a)
  | add p q hp hq => simpa only [Polynomial.eval_add] using hp.add hq
  | monomial n a _ =>
    simpa [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow,
      pow_succ, mul_assoc] using (contDiff_const.mul (contDiff_id.pow (n + 1)) :
        ContDiff ℝ ⊤ (fun x : ℝ ↦ a * x ^ (n + 1)))

private lemma sum_ite_le_step {n : ℕ} (f : Fin n → ℝ) {k : ℕ} (hk : 1 ≤ k) (hkd : k < n) :
    (∑ i : Fin n, if i.1 ≤ k then f i else 0) =
      (∑ i : Fin n, if i.1 ≤ k - 1 then f i else 0) + f ⟨k, hkd⟩ := by
  let idx : Fin n := ⟨k, hkd⟩
  rw [← Finset.add_sum_erase _ _ (mem_univ idx), ← Finset.add_sum_erase _ _ (mem_univ idx),
    ite_eq_left_iff.mpr fun h ↦ False.elim (h (Nat.le_refl k)),
    ite_eq_right_iff.mpr fun h ↦ by dsimp [idx] at h; omega, zero_add, add_comm]
  congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hne : i.1 ≠ k := Fin.val_ne_of_ne (mem_erase.mp hi).1
  split_ifs <;> first | rfl | omega

private lemma sum_ite_le_eq_sum_fin {n : ℕ} (f : Fin n → ℝ) {k : ℕ} (hk : k + 1 ≤ n) :
    (∑ i : Fin n, if i.1 ≤ k then f i else 0) = ∑ i : Fin (k + 1), f ⟨i.1, by omega⟩ := by
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.image
    (fun i : Fin (k + 1) ↦ (⟨i.1, by omega⟩ : Fin n)) univ))]
  · rw [Finset.sum_image (fun a _ b _ hab ↦ Fin.ext (Fin.mk.inj hab))]
    exact Finset.sum_congr rfl fun i _ ↦ by
      have hi := i.isLt; dsimp only; split_ifs <;> first | rfl | omega
  · intro x _ hx; split_ifs with hxk
    · exact False.elim (hx (Finset.mem_image.mpr ⟨⟨x.1, by omega⟩, mem_univ _, Fin.ext rfl⟩))
    · rfl

end PrivateHelpers

section Parity

/-- Reflection parity exponent `e ∈ {0, 1}` (`main.tex:342-349`): `0` if `s = 1`, `1` else. -/
def parityNat (s : ℝ) : ℕ := if s = 1 then 0 else 1

theorem parityNat_def (s : ℝ) : parityNat s = if s = 1 then 0 else 1 := by rfl

@[simp] theorem parityNat_one : parityNat 1 = 0 := by simp [parityNat]

@[simp] theorem parityNat_neg_one : parityNat (-1) = 1 := by norm_num [parityNat]

theorem parityNat_le_one (s : ℝ) : parityNat s ≤ 1 := by rw [parityNat_def]; split_ifs <;> omega

theorem parityNat_mul_sub_one_eq_zero (s : ℝ) :
    (parityNat s : ℝ) * ((parityNat s : ℝ) - 1) = 0 := by
  rw [parityNat_def]; split_ifs <;> norm_num

theorem cast_parityNat_eq {s : ℝ} (hs : s = 1 ∨ s = -1) : (parityNat s : ℝ) = (1 - s) / 2 := by
  rcases hs with rfl | rfl <;> norm_num

theorem two_mul_cast_parityNat {s : ℝ} (hs : s = 1 ∨ s = -1) :
    2 * (parityNat s : ℝ) = 1 - s := by rw [cast_parityNat_eq hs]; ring

theorem neg_one_pow_parityNat {s : ℝ} (hs : s = 1 ∨ s = -1) : (-1 : ℝ) ^ parityNat s = s := by
  rcases hs with rfl | rfl <;> simp

end Parity

section JacobiTrigODE

private lemma hasDerivAt_two_mul (θ : ℝ) : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 θ :=
  ((hasDerivAt_const θ (2 : ℝ)).mul (hasDerivAt_id' θ)).congr_deriv (by ring)

private lemma hasDerivAt_jacobi_cosTwo (α β : ℝ) (m : ℕ) (θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (Polynomial.jacobiPoly ℝ α β m).eval (Real.cos (2 * t)))
      (-2 * Real.sin (2 * θ) *
        (Polynomial.jacobiPoly ℝ α β m).derivative.eval (Real.cos (2 * θ))) θ := by
  have hcos := (Real.hasDerivAt_cos (2 * θ)).comp θ (hasDerivAt_two_mul θ)
  refine (((Polynomial.jacobiPoly ℝ α β m).hasDerivAt (Real.cos (2 * θ))).comp θ
    hcos).congr_deriv ?_; ring

private lemma hasDerivAt_deriv_jacobi_cosTwo (α β : ℝ) (m : ℕ) (θ : ℝ) :
    HasDerivAt
      (deriv (fun t : ℝ ↦ (Polynomial.jacobiPoly ℝ α β m).eval (Real.cos (2 * t))))
      (-4 * Real.cos (2 * θ) *
          (Polynomial.jacobiPoly ℝ α β m).derivative.eval (Real.cos (2 * θ)) +
        4 * Real.sin (2 * θ) ^ 2 *
          (Polynomial.jacobiPoly ℝ α β m).derivative.derivative.eval (Real.cos (2 * θ))) θ := by
  set P := Polynomial.jacobiPoly ℝ α β m
  rw [show deriv (fun t : ℝ ↦ P.eval (Real.cos (2 * t))) =
      fun t : ℝ ↦ -2 * Real.sin (2 * t) * P.derivative.eval (Real.cos (2 * t)) from
    funext fun t ↦ (hasDerivAt_jacobi_cosTwo α β m t).deriv]
  have h1 : HasDerivAt (fun t : ℝ ↦ -2 * Real.sin (2 * t)) (-4 * Real.cos (2 * θ)) θ := by
    refine (((Real.hasDerivAt_sin (2 * θ)).comp θ (hasDerivAt_two_mul θ)).const_mul
      (-2 : ℝ)).congr_deriv ?_; ring
  have h2 : HasDerivAt (fun t : ℝ ↦ P.derivative.eval (Real.cos (2 * t)))
      (-2 * Real.sin (2 * θ) * P.derivative.derivative.eval (Real.cos (2 * θ))) θ := by
    refine ((P.derivative.hasDerivAt (Real.cos (2 * θ))).comp θ
      ((Real.hasDerivAt_cos (2 * θ)).comp θ (hasDerivAt_two_mul θ))).congr_deriv ?_; ring
  exact (h1.mul h2).congr_deriv (by ring)

private lemma jacobi_cosTwo_ode (α β : ℝ) (m : ℕ) {θ : ℝ}
    (hcos : Real.cos θ ≠ 0) (hsin : Real.sin θ ≠ 0) :
    let y : ℝ → ℝ := fun t ↦ (Polynomial.jacobiPoly ℝ α β m).eval (Real.cos (2 * t));
    -deriv (deriv y) θ + ((2 * β + 1) * Real.tan θ - (2 * α + 1) / Real.tan θ) * deriv y θ =
      4 * (m : ℝ) * ((m : ℝ) + α + β + 1) * y θ := by
  intro y; set P := Polynomial.jacobiPoly ℝ α β m
  have hdy : deriv y θ = -4 * Real.sin θ * Real.cos θ * P.derivative.eval (Real.cos (2 * θ)) := by
    rw [(hasDerivAt_jacobi_cosTwo α β m θ).deriv, Real.sin_two_mul]; ring
  have hode := congrArg (Polynomial.eval (Real.cos (2 * θ))) (Polynomial.jacobiPoly_ode ℝ α β m)
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_zero] at hode
  have hsq : Real.sin (2 * θ) ^ 2 = 1 - Real.cos (2 * θ) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (2 * θ)]
  have hcos2 : Real.cos (2 * θ) = Real.cos θ ^ 2 - Real.sin θ ^ 2 := by
    rw [Real.cos_two_mul]; linarith [Real.sin_sq_add_cos_sq θ]
  change -deriv (deriv y) θ + _ = _
  rw [(hasDerivAt_deriv_jacobi_cosTwo α β m θ).deriv, hdy, hsq, Real.tan_eq_sin_div_cos]
  dsimp only [y]; field_simp [hcos, hsin]; rw [hcos2] at hode ⊢
  linear_combination -hode +
    (α - β) * P.derivative.eval (Real.cos θ ^ 2 - Real.sin θ ^ 2) * Real.sin_sq_add_cos_sq θ

private lemma angular_master_ode (a b m : ℕ) (A B C D : ℝ)
    (ha : (a : ℝ) * ((a : ℝ) - 1) = 0) (hC : C = (a : ℝ) * A)
    (hD : D = (b : ℝ) * ((b : ℝ) - 1) + (b : ℝ) * B)
    {θ : ℝ} (hcos : Real.cos θ ≠ 0) (hsin : Real.sin θ ≠ 0) :
    let α : ℝ := (B + 2 * (b : ℝ) - 1) / 2;
    let β : ℝ := (A + 2 * (a : ℝ) - 1) / 2;
    let φ : ℝ → ℝ := fun t ↦ Real.cos t ^ a * Real.sin t ^ b *
      (Polynomial.jacobiPoly ℝ α β m).eval (Real.cos (2 * t));
    let L : ℝ := (m : ℝ) + ((a : ℝ) + (b : ℝ)) / 2;
    -deriv (deriv φ) θ + (A * Real.tan θ - B / Real.tan θ) * deriv φ θ +
        (C / Real.cos θ ^ 2 + D / Real.sin θ ^ 2) * φ θ =
      4 * L * (L + (A + B) / 2) * φ θ := by
  intro α β φ L
  set y : ℝ → ℝ := fun t ↦ (Polynomial.jacobiPoly ℝ α β m).eval (Real.cos (2 * t))
  set u : ℝ → ℝ := fun t ↦ Real.cos t ^ a * Real.sin t ^ b
  have hu_deriv : ∀ {t : ℝ}, Real.cos t ≠ 0 → Real.sin t ≠ 0 →
      HasDerivAt u ((-(a : ℝ) * Real.tan t + (b : ℝ) / Real.tan t) * u t) t := by
    intro t hct hst
    refine (((Real.hasDerivAt_cos t).pow a).mul ((Real.hasDerivAt_sin t).pow b)).congr_deriv ?_
    have hpa : (a : ℝ) * Real.cos t ^ (a - 1) * (-Real.sin t) =
        -(a : ℝ) * Real.tan t * Real.cos t ^ a := by
      cases a with | zero => simp | succ _ =>
        rw [Nat.add_sub_cancel, Real.tan_eq_sin_div_cos, pow_succ]; field_simp [hct]
    have hpb : (b : ℝ) * Real.sin t ^ (b - 1) * Real.cos t =
        ((b : ℝ) / Real.tan t) * Real.sin t ^ b := by
      cases b with | zero => simp | succ _ =>
        rw [Nat.add_sub_cancel, Real.tan_eq_sin_div_cos, pow_succ]; field_simp [hst]
    dsimp only [Pi.pow_apply]; rw [hpa, hpb]; dsimp only [u]; ring
  have hy_diff : ∀ t : ℝ, DifferentiableAt ℝ y t := fun t ↦
    (hasDerivAt_jacobi_cosTwo α β m t).differentiableAt
  have hfun : u * y = φ := funext fun _ ↦ rfl
  have hφ_dv : ∀ {t : ℝ}, Real.cos t ≠ 0 → Real.sin t ≠ 0 →
      deriv φ t = (-(a : ℝ) * Real.tan t + (b : ℝ) / Real.tan t) * φ t + u t * deriv y t := by
    intro t hct hst
    rw [← hfun, ((hu_deriv hct hst).mul (hy_diff t).hasDerivAt).deriv]
    dsimp only [Pi.mul_apply, φ, u, y]; ring
  have hev_deriv : deriv φ =ᶠ[𝓝 θ]
      fun t ↦ (-(a : ℝ) * Real.tan t + (b : ℝ) / Real.tan t) * φ t + u t * deriv y t := by
    filter_upwards [(isOpen_ne.preimage Real.continuous_cos).mem_nhds hcos,
      (isOpen_ne.preimage Real.continuous_sin).mem_nhds hsin] with t hc hs
    exact hφ_dv hc hs
  have htan : HasDerivAt Real.tan (1 / Real.cos θ ^ 2) θ := by
    rw [show Real.tan = fun t ↦ Real.sin t / Real.cos t from funext Real.tan_eq_sin_div_cos]
    refine ((Real.hasDerivAt_sin θ).div (Real.hasDerivAt_cos θ) hcos).congr_deriv ?_
    field_simp [hcos]; linear_combination Real.sin_sq_add_cos_sq θ
  have hcot : HasDerivAt (fun t ↦ 1 / Real.tan t) (-1 / Real.sin θ ^ 2) θ := by
    rw [show (fun t ↦ 1 / Real.tan t) = fun t ↦ Real.cos t / Real.sin t from
      funext fun t ↦ by rw [Real.tan_eq_sin_div_cos, one_div_div]]
    refine ((Real.hasDerivAt_cos θ).div (Real.hasDerivAt_sin θ) hsin).congr_deriv ?_
    field_simp [hsin]; linear_combination -(Real.sin_sq_add_cos_sq θ)
  have hcoeff_d : HasDerivAt (fun t ↦ -(a : ℝ) * Real.tan t + (b : ℝ) / Real.tan t)
      (-(a : ℝ) / Real.cos θ ^ 2 - (b : ℝ) / Real.sin θ ^ 2) θ := by
    have h2 : HasDerivAt (fun t ↦ (b : ℝ) / Real.tan t) ((b : ℝ) * (-1 / Real.sin θ ^ 2)) θ :=
      (funext fun t ↦ div_eq_mul_one_div (b : ℝ) (Real.tan t)) ▸ hcot.const_mul (b : ℝ)
    exact ((htan.const_mul (-(a : ℝ))).add h2).congr_deriv (by ring)
  set K : ℝ := -(a : ℝ) * Real.tan θ + (b : ℝ) / Real.tan θ
  set K' : ℝ := -(a : ℝ) / Real.cos θ ^ 2 - (b : ℝ) / Real.sin θ ^ 2
  have hd2φ : deriv (deriv φ) θ =
      K' * φ θ + K * deriv φ θ + (K * u θ * deriv y θ + u θ * deriv (deriv y) θ) := by
    have hφ_d : HasDerivAt φ (deriv φ θ) θ :=
      (hfun ▸ ((hu_deriv hcos hsin).mul (hy_diff θ).hasDerivAt)).differentiableAt.hasDerivAt
    have hdy_d : HasDerivAt (deriv y) (deriv (deriv y) θ) θ :=
      (hasDerivAt_deriv_jacobi_cosTwo α β m θ).differentiableAt.hasDerivAt
    rw [hev_deriv.deriv_eq]
    exact ((hcoeff_d.mul hφ_d).add ((hu_deriv hcos hsin).mul hdy_d)).deriv
  have hy_ode : -deriv (deriv y) θ + (A * Real.tan θ - B / Real.tan θ - 2 * K) * deriv y θ =
      4 * (m : ℝ) * ((m : ℝ) + α + β + 1) * y θ := by
    rw [show A * Real.tan θ - B / Real.tan θ - 2 * K =
        (2 * β + 1) * Real.tan θ - (2 * α + 1) / Real.tan θ by dsimp only [K, α, β]; ring]
    exact jacobi_cosTwo_ode α β m hcos hsin
  have hcoeff_id : -(K' + K ^ 2) + (A * Real.tan θ - B / Real.tan θ) * K +
      C / Real.cos θ ^ 2 + D / Real.sin θ ^ 2 =
      ((a : ℝ) + (b : ℝ)) * ((a : ℝ) + (b : ℝ) + A + B) := by
    dsimp only [K, K']; rw [hC, hD, Real.tan_eq_sin_div_cos]; field_simp [hcos, hsin]
    linear_combination -Real.sin θ ^ 2 * ha -
      ((a : ℝ) * ((a : ℝ) + A) * Real.sin θ ^ 2 + (b : ℝ) * ((b : ℝ) + B) * Real.cos θ ^ 2) *
        Real.sin_sq_add_cos_sq θ
  have heig : ((a : ℝ) + (b : ℝ)) * ((a : ℝ) + (b : ℝ) + A + B) +
      4 * (m : ℝ) * ((m : ℝ) + α + β + 1) = 4 * L * (L + (A + B) / 2) := by
    dsimp only [α, β, L]; ring
  rw [hd2φ, hφ_dv hcos hsin]
  change -(K' * (u θ * y θ) + K * (K * (u θ * y θ) + u θ * deriv y θ) +
      (K * u θ * deriv y θ + u θ * deriv (deriv y) θ)) +
    (A * Real.tan θ - B / Real.tan θ) * (K * (u θ * y θ) + u θ * deriv y θ) +
    (C / Real.cos θ ^ 2 + D / Real.sin θ ^ 2) * (u θ * y θ) =
    4 * L * (L + (A + B) / 2) * (u θ * y θ)
  linear_combination (u θ * y θ) * hcoeff_id + u θ * hy_ode + (u θ * y θ) * heig

end JacobiTrigODE

section FirstAngularEigenfunction

/-- First angular quantum number `ℓ₀ = m₀ + (e₀ + e₁) / 2` (`main.tex:337, 354-355`). -/
def angularQuantumNumFirst (s₀ s₁ : ℝ) (m₀ : ℕ) : ℝ :=
  (m₀ : ℝ) + ((parityNat s₀ + parityNat s₁ : ℕ) : ℝ) / 2

theorem angularQuantumNumFirst_def (s₀ s₁ : ℝ) (m₀ : ℕ) :
    angularQuantumNumFirst s₀ s₁ m₀ =
      (m₀ : ℝ) + ((parityNat s₀ + parityNat s₁ : ℕ) : ℝ) / 2 := by rfl

theorem angularQuantumNumFirst_nonneg (s₀ s₁ : ℝ) (m₀ : ℕ) :
    0 ≤ angularQuantumNumFirst s₀ s₁ m₀ := by rw [angularQuantumNumFirst_def]; positivity

theorem angularQuantumNumFirst_eq_zero_iff (s₀ s₁ : ℝ) (m₀ : ℕ) :
    angularQuantumNumFirst s₀ s₁ m₀ = 0 ↔ m₀ = 0 ∧ s₀ = 1 ∧ s₁ = 1 := by
  rw [angularQuantumNumFirst_def]; constructor
  · intro h
    have hm : (m₀ : ℝ) = 0 := by
      have hp : 0 ≤ ((parityNat s₀ + parityNat s₁ : ℕ) : ℝ) / 2 := by positivity
      linarith [Nat.cast_nonneg (α := ℝ) m₀]
    have hp0 : parityNat s₀ + parityNat s₁ = 0 :=
      Nat.cast_eq_zero.mp (by linarith : ((parityNat s₀ + parityNat s₁ : ℕ) : ℝ) = 0)
    simp only [parityNat_def] at hp0; split_ifs at hp0 <;> simp_all [Nat.cast_eq_zero.mp hm]
  · rintro ⟨rfl, rfl, rfl⟩; simp

theorem angularQuantumNumFirst_one_one (m₀ : ℕ) :
    angularQuantumNumFirst 1 1 m₀ = (m₀ : ℝ) := by simp [angularQuantumNumFirst_def]

theorem angularQuantumNumFirst_neg_one_neg_one (m₀ : ℕ) :
    angularQuantumNumFirst (-1) (-1) m₀ = (m₀ : ℝ) + 1 := by
  rw [angularQuantumNumFirst_def, parityNat_neg_one]; norm_num

theorem one_le_angularQuantumNumFirst_neg_one (m₀ : ℕ) :
    1 ≤ angularQuantumNumFirst (-1) (-1) m₀ := by
  rw [angularQuantumNumFirst_neg_one_neg_one]; linarith [Nat.cast_nonneg (α := ℝ) m₀]

theorem angularQuantumNumFirst_opp {s₀ s₁ : ℝ} (hs₀ : s₀ = 1 ∨ s₀ = -1)
    (hs₁ : s₁ = 1 ∨ s₁ = -1) (hopp : s₀ * s₁ = -1) (m₀ : ℕ) :
    angularQuantumNumFirst s₀ s₁ m₀ = (m₀ : ℝ) + 1 / 2 := by
  rw [angularQuantumNumFirst_def]
  rcases hs₀ with rfl | rfl <;> rcases hs₁ with rfl | rfl <;> first | linarith | norm_num

theorem two_mul_angularQuantumNumFirst (s₀ s₁ : ℝ) (m₀ : ℕ) :
    2 * angularQuantumNumFirst s₀ s₁ m₀ = ((2 * m₀ + parityNat s₀ + parityNat s₁ : ℕ) : ℝ) := by
  rw [angularQuantumNumFirst_def]; push_cast; ring

/-- First angular eigenfunction `Θ₁^{s₀,s₁}(θ)` (`main.tex:336-340`, Eq. `sol1`). -/
def angularSolFirst (μ₀ μ₁ s₀ s₁ : ℝ) (m₀ : ℕ) (θ : ℝ) : ℝ :=
  Real.cos θ ^ parityNat s₀ * Real.sin θ ^ parityNat s₁ *
    (Polynomial.jacobiPoly ℝ (μ₁ + (parityNat s₁ : ℝ) - 1 / 2)
      (μ₀ + (parityNat s₀ : ℝ) - 1 / 2) m₀).eval (Real.cos (2 * θ))

theorem angularSolFirst_def (μ₀ μ₁ s₀ s₁ : ℝ) (m₀ : ℕ) :
    angularSolFirst μ₀ μ₁ s₀ s₁ m₀ = fun θ ↦
      Real.cos θ ^ parityNat s₀ * Real.sin θ ^ parityNat s₁ *
        (Polynomial.jacobiPoly ℝ (μ₁ + (parityNat s₁ : ℝ) - 1 / 2)
          (μ₀ + (parityNat s₀ : ℝ) - 1 / 2) m₀).eval (Real.cos (2 * θ)) := by rfl

@[simp] theorem angularSolFirst_apply (μ₀ μ₁ s₀ s₁ : ℝ) (m₀ : ℕ) (θ : ℝ) :
    angularSolFirst μ₀ μ₁ s₀ s₁ m₀ θ =
      Real.cos θ ^ parityNat s₀ * Real.sin θ ^ parityNat s₁ *
        (Polynomial.jacobiPoly ℝ (μ₁ + (parityNat s₁ : ℝ) - 1 / 2)
          (μ₀ + (parityNat s₀ : ℝ) - 1 / 2) m₀).eval (Real.cos (2 * θ)) := by rfl

theorem contDiff_angularSolFirst (μ₀ μ₁ s₀ s₁ : ℝ) (m₀ : ℕ) :
    ContDiff ℝ ⊤ (angularSolFirst μ₀ μ₁ s₀ s₁ m₀) := by
  rw [angularSolFirst_def]
  exact ((Real.contDiff_cos.pow _).mul (Real.contDiff_sin.pow _)).mul
    ((contDiff_poly_eval _).comp (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)))

theorem angularSolFirst_pi_sub (μ₀ μ₁ : ℝ) {s₀ : ℝ} (hs₀ : s₀ = 1 ∨ s₀ = -1)
    (s₁ : ℝ) (m₀ : ℕ) (θ : ℝ) :
    angularSolFirst μ₀ μ₁ s₀ s₁ m₀ (Real.pi - θ) = s₀ * angularSolFirst μ₀ μ₁ s₀ s₁ m₀ θ := by
  simp only [angularSolFirst_apply, Real.cos_pi_sub, Real.sin_pi_sub]
  rw [show Real.cos (2 * (Real.pi - θ)) = Real.cos (2 * θ) by
    rw [show 2 * (Real.pi - θ) = 2 * Real.pi - 2 * θ by ring, Real.cos_two_pi_sub],
    neg_eq_neg_one_mul, mul_pow, neg_one_pow_parityNat hs₀]; ring

theorem angularSolFirst_neg (μ₀ μ₁ s₀ : ℝ) {s₁ : ℝ} (hs₁ : s₁ = 1 ∨ s₁ = -1)
    (m₀ : ℕ) (θ : ℝ) :
    angularSolFirst μ₀ μ₁ s₀ s₁ m₀ (-θ) = s₁ * angularSolFirst μ₀ μ₁ s₀ s₁ m₀ θ := by
  simp only [angularSolFirst_apply, Real.cos_neg, Real.sin_neg, mul_neg]
  rw [neg_eq_neg_one_mul, mul_pow, neg_one_pow_parityNat hs₁]; ring

/-- First angular eigenvalue equation `J_{θ₁} Θ₁ = 4 ℓ₀ (ℓ₀ + μ₀ + μ₁) Θ₁`
(`main.tex:325, 352`). -/
theorem angularOpFirst_angularSolFirst (μ₀ μ₁ : ℝ) {s₀ s₁ : ℝ}
    (hs₀ : s₀ = 1 ∨ s₀ = -1) (hs₁ : s₁ = 1 ∨ s₁ = -1) (m₀ : ℕ)
    {θ : ℝ} (hcos : Real.cos θ ≠ 0) (hsin : Real.sin θ ≠ 0) :
    angularOpFirst μ₀ μ₁ s₀ s₁ (angularSolFirst μ₀ μ₁ s₀ s₁ m₀) θ =
      4 * angularQuantumNumFirst s₀ s₁ m₀ *
        (angularQuantumNumFirst s₀ s₁ m₀ + μ₀ + μ₁) *
        angularSolFirst μ₀ μ₁ s₀ s₁ m₀ θ := by
  have hm := angular_master_ode (parityNat s₀) (parityNat s₁) m₀
    (2 * μ₀) (2 * μ₁) (μ₀ * (1 - s₀)) (μ₁ * (1 - s₁)) (parityNat_mul_sub_one_eq_zero s₀)
    (by have h := two_mul_cast_parityNat hs₀; linear_combination -μ₀ * h)
    (by have h := two_mul_cast_parityNat hs₁
        rw [parityNat_mul_sub_one_eq_zero s₁]; linear_combination -μ₁ * h) hcos hsin
  dsimp only at hm
  rw [show (2 * μ₁ + 2 * (parityNat s₁ : ℝ) - 1) / 2 = μ₁ + (parityNat s₁ : ℝ) - 1 / 2 by ring,
    show (2 * μ₀ + 2 * (parityNat s₀ : ℝ) - 1) / 2 = μ₀ + (parityNat s₀ : ℝ) - 1 / 2 by ring,
    show (m₀ : ℝ) + ((parityNat s₀ : ℝ) + (parityNat s₁ : ℝ)) / 2 =
      angularQuantumNumFirst s₀ s₁ m₀ by rw [angularQuantumNumFirst_def]; push_cast; ring,
    show (2 * μ₀ + 2 * μ₁) / 2 = μ₀ + μ₁ by ring,
    ← angularSolFirst_def μ₀ μ₁ s₀ s₁ m₀, ← angularSolFirst_apply] at hm
  rw [angularOpFirst_def]; linear_combination hm

/-- Reflection-operator form of `angularOpFirst_angularSolFirst` (`J_{θ₁}` via `R₀, R₁`). -/
theorem angularOpFirstR_angularSolFirst (μ₀ μ₁ : ℝ) {s₀ s₁ : ℝ}
    (hs₀ : s₀ = 1 ∨ s₀ = -1) (hs₁ : s₁ = 1 ∨ s₁ = -1) (m₀ : ℕ)
    {θ : ℝ} (hcos : Real.cos θ ≠ 0) (hsin : Real.sin θ ≠ 0) :
    angularOpFirstR μ₀ μ₁ (angularSolFirst μ₀ μ₁ s₀ s₁ m₀) θ =
      4 * angularQuantumNumFirst s₀ s₁ m₀ *
        (angularQuantumNumFirst s₀ s₁ m₀ + μ₀ + μ₁) *
        angularSolFirst μ₀ μ₁ s₀ s₁ m₀ θ := by
  rw [angularOpFirstR_eq_of_parity μ₀ μ₁ s₀ s₁
    (angularSolFirst_pi_sub μ₀ μ₁ hs₀ s₁ m₀ θ) (angularSolFirst_neg μ₀ μ₁ s₀ hs₁ m₀ θ)]
  exact angularOpFirst_angularSolFirst μ₀ μ₁ hs₀ hs₁ m₀ hcos hsin

end FirstAngularEigenfunction

section HigherAngularEigenfunctions

/-- Higher angular quantum number `ℓ_k = m_k + e_{k+1} / 2` (`main.tex:361, 391`). -/
def angularQuantumNumHigher (snext : ℝ) (mk : ℕ) : ℝ :=
  (mk : ℝ) + (parityNat snext : ℝ) / 2

theorem angularQuantumNumHigher_def (snext : ℝ) (mk : ℕ) :
    angularQuantumNumHigher snext mk = (mk : ℝ) + (parityNat snext : ℝ) / 2 := by rfl

theorem angularQuantumNumHigher_nonneg (snext : ℝ) (mk : ℕ) :
    0 ≤ angularQuantumNumHigher snext mk := by rw [angularQuantumNumHigher_def]; positivity

theorem angularQuantumNumHigher_one (mk : ℕ) :
    angularQuantumNumHigher 1 mk = (mk : ℝ) := by simp [angularQuantumNumHigher_def]

theorem angularQuantumNumHigher_neg_one (mk : ℕ) :
    angularQuantumNumHigher (-1) mk = (mk : ℝ) + 1 / 2 := by
  rw [angularQuantumNumHigher_def, parityNat_neg_one]; norm_num

theorem two_mul_angularQuantumNumHigher (snext : ℝ) (mk : ℕ) :
    2 * angularQuantumNumHigher snext mk = ((2 * mk + parityNat snext : ℕ) : ℝ) := by
  rw [angularQuantumNumHigher_def]; push_cast; ring

/-- Higher angular eigenfunction `Θ_j^{s_{j+1}}(θ_j)` for 0-based `k = j - 1 ≥ 1`
(`main.tex:359, 390-393`). -/
def angularSolHigher (twoLprev : ℕ) (Mprev μnext snext : ℝ) (k mk : ℕ) (θ : ℝ) : ℝ :=
  Real.cos θ ^ parityNat snext * Real.sin θ ^ twoLprev *
    (Polynomial.jacobiPoly ℝ (((k : ℝ) - 1) / 2 + (twoLprev : ℝ) + Mprev)
      (μnext + (parityNat snext : ℝ) - 1 / 2) mk).eval (Real.cos (2 * θ))

theorem angularSolHigher_def (twoLprev : ℕ) (Mprev μnext snext : ℝ) (k mk : ℕ) :
    angularSolHigher twoLprev Mprev μnext snext k mk = fun θ ↦
      Real.cos θ ^ parityNat snext * Real.sin θ ^ twoLprev *
        (Polynomial.jacobiPoly ℝ (((k : ℝ) - 1) / 2 + (twoLprev : ℝ) + Mprev)
          (μnext + (parityNat snext : ℝ) - 1 / 2) mk).eval (Real.cos (2 * θ)) := by rfl

@[simp] theorem angularSolHigher_apply (twoLprev : ℕ) (Mprev μnext snext : ℝ)
    (k mk : ℕ) (θ : ℝ) :
    angularSolHigher twoLprev Mprev μnext snext k mk θ =
      Real.cos θ ^ parityNat snext * Real.sin θ ^ twoLprev *
        (Polynomial.jacobiPoly ℝ (((k : ℝ) - 1) / 2 + (twoLprev : ℝ) + Mprev)
          (μnext + (parityNat snext : ℝ) - 1 / 2) mk).eval (Real.cos (2 * θ)) := by rfl

theorem contDiff_angularSolHigher (twoLprev : ℕ) (Mprev μnext snext : ℝ) (k mk : ℕ) :
    ContDiff ℝ ⊤ (angularSolHigher twoLprev Mprev μnext snext k mk) := by
  rw [angularSolHigher_def]
  exact ((Real.contDiff_cos.pow _).mul (Real.contDiff_sin.pow _)).mul
    ((contDiff_poly_eval _).comp (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)))

theorem angularSolHigher_pi_sub (twoLprev : ℕ) (Mprev μnext : ℝ) {snext : ℝ}
    (hsnext : snext = 1 ∨ snext = -1) (k mk : ℕ) (θ : ℝ) :
    angularSolHigher twoLprev Mprev μnext snext k mk (Real.pi - θ) =
      snext * angularSolHigher twoLprev Mprev μnext snext k mk θ := by
  simp only [angularSolHigher_apply, Real.cos_pi_sub, Real.sin_pi_sub]
  rw [show Real.cos (2 * (Real.pi - θ)) = Real.cos (2 * θ) by
    rw [show 2 * (Real.pi - θ) = 2 * Real.pi - 2 * θ by ring, Real.cos_two_pi_sub],
    neg_eq_neg_one_mul, mul_pow, neg_one_pow_parityNat hsnext]; ring

/-- General separated higher angular ODE (`main.tex:326-329, 363, 390-418`):
`(J_{θ_{k+1}} + λ_k² / sin² θ) Θ_{k+1} = λ_{k+1}² Θ_{k+1}` for 0-based `k ≥ 1`. -/
theorem angularOpHigher_angularSolHigher (twoLprev : ℕ) (Mprev μnext : ℝ) {snext : ℝ}
    (hsnext : snext = 1 ∨ snext = -1) {k : ℕ} (_hk : 1 ≤ k) (mk : ℕ)
    {θ : ℝ} (hcos : Real.cos θ ≠ 0) (hsin : Real.sin θ ≠ 0) :
    let Lprev : ℝ := (twoLprev : ℝ) / 2;
    let lamPrev : ℝ := 4 * Lprev * (Lprev + Mprev + ((k : ℝ) - 1) / 2);
    let Lnext : ℝ := Lprev + angularQuantumNumHigher snext mk;
    let Mnext : ℝ := Mprev + μnext;
    let lamNext : ℝ := 4 * Lnext * (Lnext + Mnext + (k : ℝ) / 2);
    angularOpHigher Mprev μnext k snext
        (angularSolHigher twoLprev Mprev μnext snext k mk) θ +
      (lamPrev / Real.sin θ ^ 2) * angularSolHigher twoLprev Mprev μnext snext k mk θ =
      lamNext * angularSolHigher twoLprev Mprev μnext snext k mk θ := by
  intro Lprev lamPrev Lnext Mnext lamNext
  have hm := angular_master_ode (parityNat snext) twoLprev mk
    (2 * μnext) ((k : ℝ) + 2 * Mprev) (μnext * (1 - snext)) lamPrev
    (parityNat_mul_sub_one_eq_zero snext)
    (by have h := two_mul_cast_parityNat hsnext; linear_combination -μnext * h)
    (by dsimp only [lamPrev, Lprev]; ring) hcos hsin
  dsimp only at hm
  rw [show ((k : ℝ) + 2 * Mprev + 2 * (twoLprev : ℝ) - 1) / 2 =
      ((k : ℝ) - 1) / 2 + (twoLprev : ℝ) + Mprev by ring,
    show (2 * μnext + 2 * (parityNat snext : ℝ) - 1) / 2 =
      μnext + (parityNat snext : ℝ) - 1 / 2 by ring,
    show (mk : ℝ) + ((parityNat snext : ℝ) + (twoLprev : ℝ)) / 2 = Lnext by
      dsimp only [Lnext, Lprev]; rw [angularQuantumNumHigher_def]; ring,
    show (2 * μnext + ((k : ℝ) + 2 * Mprev)) / 2 = Mnext + (k : ℝ) / 2 by
      dsimp only [Mnext]; ring,
    ← angularSolHigher_def twoLprev Mprev μnext snext k mk, ← angularSolHigher_apply] at hm
  rw [angularOpHigher_def]; dsimp only [lamPrev, Lprev, lamNext, Lnext, Mnext]
  linear_combination hm

/-- Reflection-operator form of `angularOpHigher_angularSolHigher`. -/
theorem angularOpHigherR_angularSolHigher (twoLprev : ℕ) (Mprev μnext : ℝ) {snext : ℝ}
    (hsnext : snext = 1 ∨ snext = -1) {k : ℕ} (hk : 1 ≤ k) (mk : ℕ)
    {θ : ℝ} (hcos : Real.cos θ ≠ 0) (hsin : Real.sin θ ≠ 0) :
    let Lprev : ℝ := (twoLprev : ℝ) / 2;
    let lamPrev : ℝ := 4 * Lprev * (Lprev + Mprev + ((k : ℝ) - 1) / 2);
    let Lnext : ℝ := Lprev + angularQuantumNumHigher snext mk;
    let Mnext : ℝ := Mprev + μnext;
    let lamNext : ℝ := 4 * Lnext * (Lnext + Mnext + (k : ℝ) / 2);
    angularOpHigherR Mprev μnext k (angularSolHigher twoLprev Mprev μnext snext k mk) θ +
      (lamPrev / Real.sin θ ^ 2) * angularSolHigher twoLprev Mprev μnext snext k mk θ =
      lamNext * angularSolHigher twoLprev Mprev μnext snext k mk θ := by
  dsimp only; rw [angularOpHigherR_eq_of_parity Mprev μnext k snext
    (angularSolHigher_pi_sub twoLprev Mprev μnext hsnext k mk θ)]
  exact angularOpHigher_angularSolHigher twoLprev Mprev μnext hsnext hk mk hcos hsin

/-- Indexed `d`-dimensional angular quantum number family `ℓ_i` (`i : Fin (d - 1)`). -/
def angularQuantumFamily {d : ℕ} (s : Fin d → ℝ) (m : Fin (d - 1) → ℕ) (i : Fin (d - 1)) : ℝ :=
  if _ : i.1 = 0 then angularQuantumNumFirst (s ⟨0, by omega⟩) (s ⟨1, by omega⟩) (m i)
  else angularQuantumNumHigher (s ⟨i.1 + 1, by omega⟩) (m i)

theorem angularQuantumFamily_zero {d : ℕ} (hd : 2 ≤ d) (s : Fin d → ℝ) (m : Fin (d - 1) → ℕ) :
    angularQuantumFamily s m ⟨0, by omega⟩ =
      angularQuantumNumFirst (s ⟨0, by omega⟩) (s ⟨1, by omega⟩) (m ⟨0, by omega⟩) := by
  simp [angularQuantumFamily]

theorem angularQuantumFamily_of_pos {d : ℕ} (s : Fin d → ℝ) (m : Fin (d - 1) → ℕ)
    {i : Fin (d - 1)} (hi : 1 ≤ i.1) :
    angularQuantumFamily s m i = angularQuantumNumHigher (s ⟨i.1 + 1, by omega⟩) (m i) := by
  have hne : i.1 ≠ 0 := by omega
  simp [angularQuantumFamily, hne]

/-- Natural number `2 * ∑_{i ≤ k} ℓ_i` for the indexed angular quantum family. -/
def twoPartialAngularNat {d : ℕ} (s : Fin d → ℝ) (m : Fin (d - 1) → ℕ) (k : ℕ) : ℕ :=
  ∑ i : Fin (d - 1), if i.1 ≤ k then
      if _ : i.1 = 0 then 2 * m i + parityNat (s ⟨0, by omega⟩) + parityNat (s ⟨1, by omega⟩)
      else 2 * m i + parityNat (s ⟨i.1 + 1, by omega⟩)
    else 0

theorem twoPartialAngularNat_eq {d : ℕ} (s : Fin d → ℝ) (m : Fin (d - 1) → ℕ) (k : ℕ) :
    (twoPartialAngularNat s m k : ℝ) = 2 * partialAngularSum (angularQuantumFamily s m) k := by
  rw [twoPartialAngularNat, partialAngularSum_def, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with hik hi0
  · simp [angularQuantumFamily, hi0, two_mul_angularQuantumNumFirst]
  · simp [angularQuantumFamily, hi0, two_mul_angularQuantumNumHigher]
  · simp

/-- Indexed `d`-dimensional angular eigenfunction `Θ_{k+1}` for `k : Fin (d - 1)`. -/
def angularSolAt {d : ℕ} (s μ : Fin d → ℝ) (m : Fin (d - 1) → ℕ)
    (k : Fin (d - 1)) (θ : ℝ) : ℝ :=
  angularSolHigher (twoPartialAngularNat s m (k.1 - 1)) (partialDunklSum μ k.1)
    (μ ⟨k.1 + 1, by omega⟩) (s ⟨k.1 + 1, by omega⟩) k.1 (m k) θ

theorem angularSolAt_def {d : ℕ} (s μ : Fin d → ℝ) (m : Fin (d - 1) → ℕ) (k : Fin (d - 1)) :
    angularSolAt s μ m k = fun θ ↦
      angularSolHigher (twoPartialAngularNat s m (k.1 - 1)) (partialDunklSum μ k.1)
        (μ ⟨k.1 + 1, by omega⟩) (s ⟨k.1 + 1, by omega⟩) k.1 (m k) θ := by rfl

@[simp] theorem angularSolAt_apply {d : ℕ} (s μ : Fin d → ℝ) (m : Fin (d - 1) → ℕ)
    (k : Fin (d - 1)) (θ : ℝ) :
    angularSolAt s μ m k θ =
      angularSolHigher (twoPartialAngularNat s m (k.1 - 1)) (partialDunklSum μ k.1)
        (μ ⟨k.1 + 1, by omega⟩) (s ⟨k.1 + 1, by omega⟩) k.1 (m k) θ := by rfl

/-- Indexed `d`-dimensional higher angular eigenvalue equation in terms of `angularEigenval`. -/
theorem angularOpHigher_angularSolAt {d : ℕ} {s : Fin d → ℝ}
    (hs : ∀ j : Fin d, s j = 1 ∨ s j = -1) (μ : Fin d → ℝ) (m : Fin (d - 1) → ℕ)
    {k : Fin (d - 1)} (hk : 1 ≤ k.1) {θ : ℝ}
    (hcos : Real.cos θ ≠ 0) (hsin : Real.sin θ ≠ 0) :
    angularOpHigher (partialDunklSum μ k.1) (μ ⟨k.1 + 1, by omega⟩) k.1
        (s ⟨k.1 + 1, by omega⟩) (angularSolAt s μ m k) θ +
      (angularEigenval μ (angularQuantumFamily s m) (k.1 - 1) / Real.sin θ ^ 2) *
        angularSolAt s μ m k θ =
      angularEigenval μ (angularQuantumFamily s m) k.1 * angularSolAt s μ m k θ := by
  have hm := angularOpHigher_angularSolHigher (twoPartialAngularNat s m (k.1 - 1))
    (partialDunklSum μ k.1) (μ ⟨k.1 + 1, by omega⟩) (hs ⟨k.1 + 1, by omega⟩) hk (m k) hcos hsin
  have hLprev : (twoPartialAngularNat s m (k.1 - 1) : ℝ) / 2 =
      partialAngularSum (angularQuantumFamily s m) (k.1 - 1) := by
    rw [twoPartialAngularNat_eq]; ring
  have hLnext : (twoPartialAngularNat s m (k.1 - 1) : ℝ) / 2 +
      angularQuantumNumHigher (s ⟨k.1 + 1, by omega⟩) (m k) =
      partialAngularSum (angularQuantumFamily s m) k.1 := by
    rw [hLprev, partialAngularSum_def, partialAngularSum_def,
      sum_ite_le_step _ hk k.isLt, angularQuantumFamily_of_pos s m hk]
  have hMnext : partialDunklSum μ k.1 + μ ⟨k.1 + 1, by omega⟩ =
      partialDunklSum μ (k.1 + 1) := by
    rw [partialDunklSum_def, partialDunklSum_def]
    exact (sum_ite_le_step μ (by omega : 1 ≤ k.1 + 1) (by omega)).symm
  dsimp only at hm
  rw [angularEigenval_def, angularEigenval_def, show k.1 - 1 + 1 = k.1 by omega, Nat.cast_sub hk,
    Nat.cast_one, ← hLprev, ← hLnext, ← hMnext, angularSolAt_apply, angularSolAt_def]; exact hm

end HigherAngularEigenfunctions

section TablesAndWitness

/-- Explicit formula for `Θ₂` (`main.tex:359`, `k = 1`, `j = 2`). -/
theorem angularSolSecond_eq (twoL₁ : ℕ) (μ₀ μ₁ μ₂ s₂ : ℝ) (m₁ : ℕ) (θ : ℝ) :
    angularSolHigher twoL₁ (μ₀ + μ₁) μ₂ s₂ 1 m₁ θ =
      Real.cos θ ^ parityNat s₂ * Real.sin θ ^ twoL₁ *
        (Polynomial.jacobiPoly ℝ ((twoL₁ : ℝ) + μ₀ + μ₁)
          (μ₂ + (parityNat s₂ : ℝ) - 1 / 2) m₁).eval (Real.cos (2 * θ)) := by
  rw [angularSolHigher_apply]; congr 3; ring

/-- Explicit ODE for `Θ₂` (`main.tex:359-364`, `k = 1`, `j = 2`). -/
theorem angularOpHigher_angularSolSecond (s₀ s₁ : ℝ) (m₀ : ℕ)
    (μ₀ μ₁ μ₂ : ℝ) {s₂ : ℝ} (hs₂ : s₂ = 1 ∨ s₂ = -1) (m₁ : ℕ)
    {θ : ℝ} (hcos : Real.cos θ ≠ 0) (hsin : Real.sin θ ≠ 0) :
    let ℓ₁ := angularQuantumNumFirst s₀ s₁ m₀;
    let ℓ₂ := angularQuantumNumHigher s₂ m₁;
    let twoL₁ := 2 * m₀ + parityNat s₀ + parityNat s₁;
    let lam₁ := 4 * ℓ₁ * (ℓ₁ + μ₀ + μ₁);
    let lam₂ := 4 * (ℓ₁ + ℓ₂) * (ℓ₁ + ℓ₂ + μ₀ + μ₁ + μ₂ + 1 / 2);
    angularOpHigher (μ₀ + μ₁) μ₂ 1 s₂ (angularSolHigher twoL₁ (μ₀ + μ₁) μ₂ s₂ 1 m₁) θ +
      (lam₁ / Real.sin θ ^ 2) * angularSolHigher twoL₁ (μ₀ + μ₁) μ₂ s₂ 1 m₁ θ =
      lam₂ * angularSolHigher twoL₁ (μ₀ + μ₁) μ₂ s₂ 1 m₁ θ := by
  intro ℓ₁ ℓ₂ twoL₁ lam₁ lam₂
  have hm := angularOpHigher_angularSolHigher twoL₁ (μ₀ + μ₁) μ₂ hs₂ le_rfl m₁ hcos hsin
  have hL1 : (twoL₁ : ℝ) / 2 = ℓ₁ := by
    dsimp only [twoL₁, ℓ₁]; rw [angularQuantumNumFirst_def]; push_cast; ring
  dsimp only at hm; rw [hL1] at hm; push_cast at hm; dsimp only [lam₁, lam₂, ℓ₂]
  linear_combination hm

/-- Table 1 (`j = 3`, `k = 2`, `main.tex:373-376`): explicit `Θ₃` expression. -/
theorem angularSolHigher_table1_j3 (twoL₂ : ℕ) (μ₀ μ₁ μ₂ μ₃ s₃ : ℝ) (m₂ : ℕ) (θ : ℝ) :
    angularSolHigher twoL₂ (μ₀ + μ₁ + μ₂) μ₃ s₃ 2 m₂ θ =
      Real.cos θ ^ parityNat s₃ * Real.sin θ ^ twoL₂ *
        (Polynomial.jacobiPoly ℝ (1 / 2 + (twoL₂ : ℝ) + (μ₀ + μ₁ + μ₂))
          (μ₃ + (parityNat s₃ : ℝ) - 1 / 2) m₂).eval (Real.cos (2 * θ)) := by
  rw [angularSolHigher_apply]; congr 3; norm_num

/-- Table 1 (`j = 4`, `k = 3`, `main.tex:377-380`, using `θ₄`): explicit `Θ₄` expression. -/
theorem angularSolHigher_table1_j4 (twoL₃ : ℕ) (μ₀ μ₁ μ₂ μ₃ μ₄ s₄ : ℝ) (m₃ : ℕ) (θ : ℝ) :
    angularSolHigher twoL₃ (μ₀ + μ₁ + μ₂ + μ₃) μ₄ s₄ 3 m₃ θ =
      Real.cos θ ^ parityNat s₄ * Real.sin θ ^ twoL₃ *
        (Polynomial.jacobiPoly ℝ (1 + (twoL₃ : ℝ) + (μ₀ + μ₁ + μ₂ + μ₃))
          (μ₄ + (parityNat s₄ : ℝ) - 1 / 2) m₃).eval (Real.cos (2 * θ)) := by
  rw [angularSolHigher_apply]; congr 3; norm_num

/-- Table 1 (`j = 5`, `k = 4`, `main.tex:381-384`): explicit `Θ₅` expression. -/
theorem angularSolHigher_table1_j5 (twoL₄ : ℕ) (μ₀ μ₁ μ₂ μ₃ μ₄ μ₅ s₅ : ℝ) (m₄ : ℕ) (θ : ℝ) :
    angularSolHigher twoL₄ (μ₀ + μ₁ + μ₂ + μ₃ + μ₄) μ₅ s₅ 4 m₄ θ =
      Real.cos θ ^ parityNat s₅ * Real.sin θ ^ twoL₄ *
        (Polynomial.jacobiPoly ℝ (3 / 2 + (twoL₄ : ℝ) + (μ₀ + μ₁ + μ₂ + μ₃ + μ₄))
          (μ₅ + (parityNat s₅ : ℝ) - 1 / 2) m₄).eval (Real.cos (2 * θ)) := by
  rw [angularSolHigher_apply]; congr 3; norm_num

/-- Table 1 (`j = 6`, `k = 5`, `main.tex:385-388`, including `μ₆` = 0-based `μ₅`). -/
theorem angularSolHigher_table1_j6 (twoL₅ : ℕ) (μ₀ μ₁ μ₂ μ₃ μ₄ μ₅ μ₆ s₆ : ℝ) (m₅ : ℕ) (θ : ℝ) :
    angularSolHigher twoL₅ (μ₀ + μ₁ + μ₂ + μ₃ + μ₄ + μ₅) μ₆ s₆ 5 m₅ θ =
      Real.cos θ ^ parityNat s₆ * Real.sin θ ^ twoL₅ *
        (Polynomial.jacobiPoly ℝ (2 + (twoL₅ : ℝ) + (μ₀ + μ₁ + μ₂ + μ₃ + μ₄ + μ₅))
          (μ₆ + (parityNat s₆ : ℝ) - 1 / 2) m₅).eval (Real.cos (2 * θ)) := by
  rw [angularSolHigher_apply]; congr 3; norm_num

/-- Table 2 general row (`k` 0-based, `j = k + 1`, `main.tex:416-418`). -/
theorem angularEigenval_table2_general {d : ℕ} (μ : Fin d → ℝ) (ℓ : Fin (d - 1) → ℝ)
    {k : ℕ} (hk : k + 2 ≤ d) :
    angularEigenval μ ℓ k =
      4 * (∑ i : Fin (k + 1), ℓ ⟨i.1, by omega⟩) *
        ((∑ i : Fin (k + 1), ℓ ⟨i.1, by omega⟩) +
          (∑ j : Fin (k + 2), μ ⟨j.1, by omega⟩) + (k : ℝ) / 2) := by
  rw [angularEigenval_def, partialAngularSum_def, partialDunklSum_def,
    sum_ite_le_eq_sum_fin ℓ (by omega), sum_ite_le_eq_sum_fin μ (by omega)]

/-- Table 2 (`j = 1`, `k = 0`, `main.tex:352`): `λ₁² = 4 ℓ₀ (ℓ₀ + μ₀ + μ₁)`. -/
theorem angularEigenval_first {d : ℕ} (hd : 2 ≤ d) (μ : Fin d → ℝ) (ℓ : Fin (d - 1) → ℝ) :
    angularEigenval μ ℓ 0 =
      4 * ℓ ⟨0, by omega⟩ * (ℓ ⟨0, by omega⟩ + μ ⟨0, by omega⟩ + μ ⟨1, by omega⟩) := by
  rw [angularEigenval_table2_general μ ℓ hd]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, add_zero]; ring

/-- Table 2 (`j = 2`, `k = 1`, `main.tex:363`). -/
theorem angularEigenval_second {d : ℕ} (hd : 3 ≤ d) (μ : Fin d → ℝ) (ℓ : Fin (d - 1) → ℝ) :
    angularEigenval μ ℓ 1 =
      4 * (ℓ ⟨0, by omega⟩ + ℓ ⟨1, by omega⟩) * (ℓ ⟨0, by omega⟩ + ℓ ⟨1, by omega⟩ +
        μ ⟨0, by omega⟩ + μ ⟨1, by omega⟩ + μ ⟨2, by omega⟩ + 1 / 2) := by
  rw [angularEigenval_table2_general μ ℓ hd]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, add_zero]; ring

/-- Table 2 (`j = 3`, `k = 2`, `main.tex:406-407`). -/
theorem angularEigenval_table2_j3 {d : ℕ} (hd : 4 ≤ d) (μ : Fin d → ℝ) (ℓ : Fin (d - 1) → ℝ) :
    angularEigenval μ ℓ 2 =
      4 * (ℓ ⟨0, by omega⟩ + ℓ ⟨1, by omega⟩ + ℓ ⟨2, by omega⟩) *
        (ℓ ⟨0, by omega⟩ + ℓ ⟨1, by omega⟩ + ℓ ⟨2, by omega⟩ +
          μ ⟨0, by omega⟩ + μ ⟨1, by omega⟩ + μ ⟨2, by omega⟩ + μ ⟨3, by omega⟩ + 1) := by
  rw [angularEigenval_table2_general μ ℓ hd]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, add_zero]; ring

/-- Table 2 (`j = 4`, `k = 3`, `main.tex:408-409`). -/
theorem angularEigenval_table2_j4 {d : ℕ} (hd : 5 ≤ d) (μ : Fin d → ℝ) (ℓ : Fin (d - 1) → ℝ) :
    angularEigenval μ ℓ 3 =
      4 * (ℓ ⟨0, by omega⟩ + ℓ ⟨1, by omega⟩ + ℓ ⟨2, by omega⟩ + ℓ ⟨3, by omega⟩) *
        (ℓ ⟨0, by omega⟩ + ℓ ⟨1, by omega⟩ + ℓ ⟨2, by omega⟩ + ℓ ⟨3, by omega⟩ +
          μ ⟨0, by omega⟩ + μ ⟨1, by omega⟩ + μ ⟨2, by omega⟩ + μ ⟨3, by omega⟩ +
          μ ⟨4, by omega⟩ + 3 / 2) := by
  rw [angularEigenval_table2_general μ ℓ hd]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, add_zero]; ring

/-- Table 2 (`j = 5`, `k = 4`, `main.tex:410-411`). -/
theorem angularEigenval_table2_j5 {d : ℕ} (hd : 6 ≤ d) (μ : Fin d → ℝ) (ℓ : Fin (d - 1) → ℝ) :
    angularEigenval μ ℓ 4 = 4 * (ℓ ⟨0, by omega⟩ + ℓ ⟨1, by omega⟩ + ℓ ⟨2, by omega⟩ +
        ℓ ⟨3, by omega⟩ + ℓ ⟨4, by omega⟩) *
      (ℓ ⟨0, by omega⟩ + ℓ ⟨1, by omega⟩ + ℓ ⟨2, by omega⟩ + ℓ ⟨3, by omega⟩ + ℓ ⟨4, by omega⟩ +
        μ ⟨0, by omega⟩ + μ ⟨1, by omega⟩ + μ ⟨2, by omega⟩ + μ ⟨3, by omega⟩ +
        μ ⟨4, by omega⟩ + μ ⟨5, by omega⟩ + 2) := by
  rw [angularEigenval_table2_general μ ℓ hd]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, add_zero]; ring

/-- Table 2 (`j = 6`, `k = 5`, `main.tex:412-413`). -/
theorem angularEigenval_table2_j6 {d : ℕ} (hd : 7 ≤ d) (μ : Fin d → ℝ) (ℓ : Fin (d - 1) → ℝ) :
    angularEigenval μ ℓ 5 = 4 * (ℓ ⟨0, by omega⟩ + ℓ ⟨1, by omega⟩ + ℓ ⟨2, by omega⟩ +
        ℓ ⟨3, by omega⟩ + ℓ ⟨4, by omega⟩ + ℓ ⟨5, by omega⟩) *
      (ℓ ⟨0, by omega⟩ + ℓ ⟨1, by omega⟩ + ℓ ⟨2, by omega⟩ + ℓ ⟨3, by omega⟩ + ℓ ⟨4, by omega⟩ +
        ℓ ⟨5, by omega⟩ + μ ⟨0, by omega⟩ + μ ⟨1, by omega⟩ + μ ⟨2, by omega⟩ +
        μ ⟨3, by omega⟩ + μ ⟨4, by omega⟩ + μ ⟨5, by omega⟩ + μ ⟨6, by omega⟩ + 5 / 2) := by
  rw [angularEigenval_table2_general μ ℓ hd]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, add_zero]; ring

/-- Concrete `d = 3` non-vacuity witness with `μ = (1/2, 1/2, 1/2)`, `s = (-1, 1, -1)`,
`m = (0, 1)`, `θ = π / 6`, `Θ₁ θ ≠ 0`, `Θ₂ θ ≠ 0`, `λ₁² = 3`, `λ₂² = ϖ² = 32`, and both ODEs. -/
theorem angularWitness3D :
    let μ : Fin 3 → ℝ := ![1 / 2, 1 / 2, 1 / 2];
    let s : Fin 3 → ℝ := ![-1, 1, -1];
    let m : Fin 2 → ℕ := ![0, 1];
    let ℓ := angularQuantumFamily s m;
    let Θ₁ := angularSolFirst (μ 0) (μ 1) (s 0) (s 1) (m 0);
    let Θ₂ := angularSolAt s μ m ⟨1, by omega⟩;
    let θ := Real.pi / 6;
    Θ₁ θ ≠ 0 ∧ Θ₂ θ ≠ 0 ∧
      angularEigenval μ ℓ 0 = 3 ∧ angularEigenval μ ℓ 1 = 32 ∧ separationConst μ ℓ = 32 ∧
      angularOpFirst (μ 0) (μ 1) (s 0) (s 1) Θ₁ θ = 3 * Θ₁ θ ∧
      angularOpFirstR (μ 0) (μ 1) Θ₁ θ = 3 * Θ₁ θ ∧
      angularOpHigher (μ 0 + μ 1) (μ 2) 1 (s 2) Θ₂ θ + (3 / Real.sin θ ^ 2) * Θ₂ θ = 32 * Θ₂ θ ∧
      angularOpHigherR (μ 0 + μ 1) (μ 2) 1 Θ₂ θ + (3 / Real.sin θ ^ 2) * Θ₂ θ = 32 * Θ₂ θ := by
  intro μ s m ℓ Θ₁ Θ₂ θ
  have hcos : Real.cos θ ≠ 0 := by dsimp only [θ]; rw [Real.cos_pi_div_six]; positivity
  have hsin : Real.sin θ ≠ 0 := by dsimp only [θ]; rw [Real.sin_pi_div_six]; norm_num
  have hℓ0 : ℓ ⟨0, by omega⟩ = 1 / 2 := by
    dsimp only [ℓ]; rw [angularQuantumFamily_zero (by omega), angularQuantumNumFirst_def]
    simp [s, m]
  have hℓ1 : ℓ ⟨1, by omega⟩ = 3 / 2 := by
    dsimp only [ℓ]
    rw [angularQuantumFamily_of_pos s m (by decide : 1 ≤ (⟨1, by omega⟩ : Fin 2).1),
      angularQuantumNumHigher_def]; simp [s, m]; norm_num
  have hLam1 : angularEigenval μ ℓ 0 = 3 := by
    rw [angularEigenval_first (by omega) μ ℓ, hℓ0]; dsimp only [μ]; norm_num
  have hLam2 : angularEigenval μ ℓ 1 = 32 := by
    rw [angularEigenval_second (by omega) μ ℓ, hℓ0, hℓ1]; dsimp only [μ]; norm_num
  have hVarpi : separationConst μ ℓ = 32 := by
    rw [separationConst_eq_angularEigenval (by omega : 2 ≤ 3), hLam2]
  have hΘ1_ne : Θ₁ θ ≠ 0 := by
    dsimp only [Θ₁, μ, s, m, θ]; rw [angularSolFirst_apply]
    simp [Polynomial.jacobiPoly_zero, Real.cos_pi_div_six]
  have hM : partialDunklSum μ 1 = 1 := by
    rw [partialDunklSum_def, sum_ite_le_eq_sum_fin μ (by omega)]; simp [μ, Fin.sum_univ_succ]
    norm_num
  have hΘ2_ne : Θ₂ θ ≠ 0 := by
    have htwo : twoPartialAngularNat s m 0 = 1 := by simp [twoPartialAngularNat, s, m]
    have hval : Θ₂ θ = Real.cos (Real.pi / 6) ^ 1 * Real.sin (Real.pi / 6) ^ 1 *
        (Polynomial.jacobiPoly ℝ 2 1 1).eval (Real.cos (2 * (Real.pi / 6))) := by
      change angularSolHigher (twoPartialAngularNat s m 0) (partialDunklSum μ 1)
        (1 / 2) (-1) 1 1 (Real.pi / 6) = _
      rw [angularSolHigher_apply, htwo, hM, parityNat_neg_one]; norm_num
    rw [hval, Polynomial.jacobiPoly_one, Real.cos_pi_div_six, Real.sin_pi_div_six,
      show (2 : ℝ) * (Real.pi / 6) = Real.pi / 3 by ring, Real.cos_pi_div_three]; norm_num
  have hode1 : angularOpFirst (μ 0) (μ 1) (s 0) (s 1) Θ₁ θ = 3 * Θ₁ θ := by
    have h := angularOpFirst_angularSolFirst (μ 0) (μ 1)
      (s₀ := s 0) (s₁ := s 1) (Or.inr rfl) (Or.inl rfl) (m 0) hcos hsin
    have hq : angularQuantumNumFirst (s 0) (s 1) (m 0) = 1 / 2 := hℓ0
    rwa [hq, show μ 0 = 1 / 2 from rfl, show μ 1 = 1 / 2 from rfl,
      show 4 * (1 / 2 : ℝ) * (1 / 2 + 1 / 2 + 1 / 2) = 3 by norm_num] at h
  have hode1R : angularOpFirstR (μ 0) (μ 1) Θ₁ θ = 3 * Θ₁ θ := by
    rw [angularOpFirstR_eq_of_parity _ _ (s 0) (s 1)
      (angularSolFirst_pi_sub _ _ (s₀ := s 0) (Or.inr rfl) _ _ θ)
      (angularSolFirst_neg _ _ _ (s₁ := s 1) (Or.inl rfl) _ θ)]; exact hode1
  have hode2 : angularOpHigher (μ 0 + μ 1) (μ 2) 1 (s 2) Θ₂ θ +
      (3 / Real.sin θ ^ 2) * Θ₂ θ = 32 * Θ₂ θ := by
    have h := angularOpHigher_angularSolAt (s := s)
      (fun j ↦ match j with | 0 => Or.inr rfl | 1 => Or.inl rfl | 2 => Or.inr rfl)
      μ m (k := ⟨1, by omega⟩) le_rfl hcos hsin
    have hM' : partialDunklSum μ 1 = μ 0 + μ 1 := by rw [hM]; dsimp only [μ]; norm_num
    change angularOpHigher (partialDunklSum μ 1) (μ 2) 1 (s 2) Θ₂ θ +
        (angularEigenval μ ℓ 0 / Real.sin θ ^ 2) * Θ₂ θ = angularEigenval μ ℓ 1 * Θ₂ θ at h
    rw [hM', hLam1, hLam2] at h; exact h
  have hode2R : angularOpHigherR (μ 0 + μ 1) (μ 2) 1 Θ₂ θ +
      (3 / Real.sin θ ^ 2) * Θ₂ θ = 32 * Θ₂ θ := by
    rw [angularOpHigherR_eq_of_parity _ _ 1 (s 2) (by
      dsimp only [Θ₂]; rw [angularSolAt_apply, angularSolAt_apply]
      exact angularSolHigher_pi_sub _ _ _ (Or.inr rfl) 1 (m 1) θ)]
    exact hode2
  exact ⟨hΘ1_ne, hΘ2_ne, hLam1, hLam2, hVarpi, hode1, hode1R, hode2, hode2R⟩

end TablesAndWitness

end Papers.arxiv_2409_12653
