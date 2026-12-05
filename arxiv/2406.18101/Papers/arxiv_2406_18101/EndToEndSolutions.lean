module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong-juan Tian, Abdselam Silem, "Cauchy
   matrix approach to novel extended semi-discrete KP-type systems", arXiv:2406.18101 (v1),
   https://arxiv.org/abs/2406.18101. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_18101.ExtendedFirstTypeSystems
public import Papers.arxiv_2406_18101.ExtendedSecondTypeSystems
public import Papers.arxiv_2406_18101.JordanSolutions
public import Papers.arxiv_2406_18101.MixedSolutions
public import Papers.arxiv_2406_18101.PlaneWaveSolutions
public import Papers.arxiv_2406_18101.SemiDiscreteKP
public import Papers.arxiv_2406_18101.SemiDiscreteKPBilinear

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# End-to-End Exact Solutions & Joint Intended-Domain Witnesses (Sections 2–3)

This module connects the Section 3 spectral families (Case 1 diagonal, Case 2 Jordan, and
Case 3 mixed diagonal + multiple Jordan blocks) to the Section 2 semi-discrete KP-type systems,
and constructs explicit non-degenerate domain witnesses (`N = 2` diagonal, `N = 2` Jordan, and
`N = 3` mixed) proving that all hypotheses of the main solution theorems are jointly satisfiable.
-/

namespace Papers.arxiv_2406_18101

open scoped Matrix

public section

section EndToEnd

/-- **Case 1 (diagonal) solves unextended D\Delta^2 pKP (`\eqref{2pKP-1}`), D\Delta^2 pmKP
(`\eqref{2pmKP-1}`), D\Delta^2 SKP (`\eqref{2SKP}`), and Bilinear D\Delta^2 KP
(`\eqref{B-DKP-1}`)**. -/
theorem diag_solves_semiDiscreteKP_and_bilinear {N : ℕ} (p q h₀ r₀ : ℂ)
    (k l eta0 zeta0 : Fin N → ℂ)
    (hp : p ≠ 0) (hq : q ≠ 0)
    (hk0 : ∀ i, k i ≠ 0) (hl0 : ∀ i, l i ≠ 0)
    (hpK : ∀ i, p + k i ≠ 0) (hqK : ∀ i, q + k i ≠ 0)
    (hpL : ∀ i, p - l i ≠ 0) (hqL : ∀ i, q - l i ≠ 0)
    (hkl : ∀ i j, k i + l j ≠ 0)
    {n m : ℤ} {x : ℝ}
    (hM : IsUnit (1 + diagCauchyMatrix k l
      (fun i ↦ pwfRho p q (k i) (eta0 i) n m x)
      (fun j ↦ pwfSigma p q (l j) (zeta0 j) n m x)))
    (hMn : IsUnit (1 + diagCauchyMatrix k l
      (fun i ↦ pwfRho p q (k i) (eta0 i) (n + 1) m x)
      (fun j ↦ pwfSigma p q (l j) (zeta0 j) (n + 1) m x)))
    (hMm : IsUnit (1 + diagCauchyMatrix k l
      (fun i ↦ pwfRho p q (k i) (eta0 i) n (m + 1) x)
      (fun j ↦ pwfSigma p q (l j) (zeta0 j) n (m + 1) x)))
    (hMnm : IsUnit (1 + diagCauchyMatrix k l
      (fun i ↦ pwfRho p q (k i) (eta0 i) (n + 1) (m + 1) x)
      (fun j ↦ pwfSigma p q (l j) (zeta0 j) (n + 1) (m + 1) x)))
    (hvn : 1 - cauchyScalar (Matrix.diagonal k) (Matrix.diagonal l)
      (fun a b t ↦ diagCauchyMatrix k l
        (fun i ↦ pwfRho p q (k i) (eta0 i) a b t)
        (fun j ↦ pwfSigma p q (l j) (zeta0 j) a b t))
      (fun a b t i ↦ pwfRho p q (k i) (eta0 i) a b t)
      (fun a b t j ↦ pwfSigma p q (l j) (zeta0 j) a b t) (-1) 0 (n + 1) m x ≠ 0)
    (hvm : 1 - cauchyScalar (Matrix.diagonal k) (Matrix.diagonal l)
      (fun a b t ↦ diagCauchyMatrix k l
        (fun i ↦ pwfRho p q (k i) (eta0 i) a b t)
        (fun j ↦ pwfSigma p q (l j) (zeta0 j) a b t))
      (fun a b t i ↦ pwfRho p q (k i) (eta0 i) a b t)
      (fun a b t j ↦ pwfSigma p q (l j) (zeta0 j) a b t) (-1) 0 n (m + 1) x ≠ 0)
    (hvnm : 1 - cauchyScalar (Matrix.diagonal k) (Matrix.diagonal l)
      (fun a b t ↦ diagCauchyMatrix k l
        (fun i ↦ pwfRho p q (k i) (eta0 i) a b t)
        (fun j ↦ pwfSigma p q (l j) (zeta0 j) a b t))
      (fun a b t i ↦ pwfRho p q (k i) (eta0 i) a b t)
      (fun a b t j ↦ pwfSigma p q (l j) (zeta0 j) a b t) (-1) 0 (n + 1) (m + 1) x ≠ 0)
    (hw0 : 1 - cauchyScalar (Matrix.diagonal k) (Matrix.diagonal l)
      (fun a b t ↦ diagCauchyMatrix k l
        (fun i ↦ pwfRho p q (k i) (eta0 i) a b t)
        (fun j ↦ pwfSigma p q (l j) (zeta0 j) a b t))
      (fun a b t i ↦ pwfRho p q (k i) (eta0 i) a b t)
      (fun a b t j ↦ pwfSigma p q (l j) (zeta0 j) a b t) 0 (-1) n m x ≠ 0)
    (hwn : 1 - cauchyScalar (Matrix.diagonal k) (Matrix.diagonal l)
      (fun a b t ↦ diagCauchyMatrix k l
        (fun i ↦ pwfRho p q (k i) (eta0 i) a b t)
        (fun j ↦ pwfSigma p q (l j) (zeta0 j) a b t))
      (fun a b t i ↦ pwfRho p q (k i) (eta0 i) a b t)
      (fun a b t j ↦ pwfSigma p q (l j) (zeta0 j) a b t) 0 (-1) (n + 1) m x ≠ 0) :
    let K := Matrix.diagonal k
    let L := Matrix.diagonal l
    let r := fun a b t i ↦ pwfRho p q (k i) (eta0 i) a b t
    let s := fun a b t j ↦ pwfSigma p q (l j) (zeta0 j) a b t
    let M := fun a b t ↦ diagCauchyMatrix k l (r a b t) (s a b t)
    let u := cauchyScalar K L M r s 0 0
    let v := fun a b t ↦ 1 - cauchyScalar K L M r s (-1) 0 a b t
    let z := fun a b t ↦
      cauchyScalar K L M r s (-1) (-1) a b t - (a : ℂ) / p - (b : ℂ) / q - h₀ / r₀
    let tau := cauchyTau M
    (deriv (fun t ↦ shiftM u n m t - shiftN u n m t) x =
      (p - q + shiftM u n m x - shiftN u n m x) *
        (u n m x + shiftNM u n m x - shiftM u n m x - shiftN u n m x)) ∧
    ((p * shiftM v n m x - q * shiftN v n m x) / shiftNM v n m x -
      (deriv (fun t ↦ shiftN v n m t) x + p * v n m x) / shiftN v n m x +
      (deriv (fun t ↦ shiftM v n m t) x + q * v n m x) / shiftM v n m x = 0) ∧
    ((1 - deriv (fun t ↦ shiftM z n m t) x) / (1 - deriv (fun t ↦ shiftN z n m t) x) =
      ((z n m x - shiftM z n m x) * (shiftM z n m x - shiftNM z n m x)) /
        ((z n m x - shiftN z n m x) * (shiftN z n m x - shiftNM z n m x))) ∧
    ((p - q) * (shiftNM tau n m x * tau n m x - shiftN tau n m x * shiftM tau n m x) +
      shiftM tau n m x * deriv (fun t ↦ shiftN tau n m t) x -
      shiftN tau n m x * deriv (fun t ↦ shiftM tau n m t) x = 0) := by
  obtain ⟨hcop, hsylv, hsn, hsm, htn, htm, hdxr, hdxs⟩ :=
    diag_dispersion_base p q k l eta0 zeta0 hpK hqK hpL hqL hkl
  have hK : IsUnit (Matrix.diagonal k) :=
    Matrix.isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun i ↦ IsUnit.mk0 (k i) (hk0 i))
  have hL : IsUnit (Matrix.diagonal l) :=
    Matrix.isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun i ↦ IsUnit.mk0 (l i) (hl0 i))
  exact ⟨semiDiscretePKP_eq hcop hsylv hsn hsm hdxr htn htm hdxs hM hMn hMm hMnm,
    semiDiscretePMKP_v_eq hcop hK hsylv hsn hsm hdxr htn htm hdxs hM hMn hMm hMnm hvn hvm hvnm,
    semiDiscreteSKP_eq (h₀ := h₀) (r₀ := r₀) hcop hK hL hp hq hsylv hsn hsm hdxr htn htm hdxs
      hM hMn hMm hMnm hvn hvnm hw0 hwn,
    bilinearSemiDiscreteKP_eq hcop hsylv hsn hsm hdxr htn htm hdxs hM hMn hMm⟩

/-- **Case 1 (diagonal) solves first-type extended D\Delta^2 pKP (`\eqref{2pKP+SCS1}`),
D\Delta^2 pmKP (`\eqref{2pmKP-1+scs}`), D\Delta^2 SKP (`\eqref{2SKP+scs=1}`), and Extended Bilinear
D\Delta^2 KP (`\eqref{2dkpscs}`)**. -/
theorem diag_solves_extFirst_systems {N : ℕ} (p q h₀ r₀ : ℂ)
    (k l eta0 zeta0 : Fin N → ℂ) (CInt c : ℝ → Fin N → ℂ)
    (hC : ∀ i x, HasDerivAt (fun t ↦ CInt t i) (c x i) x)
    (hp : p ≠ 0) (hq : q ≠ 0) (hpq : p ≠ q)
    (hk0 : ∀ i, k i ≠ 0) (hl0 : ∀ i, l i ≠ 0)
    (hpK : ∀ i, p + k i ≠ 0) (hqK : ∀ i, q + k i ≠ 0)
    (hpL : ∀ i, p - l i ≠ 0) (hqL : ∀ i, q - l i ≠ 0)
    (hkl : ∀ i j, k i + l j ≠ 0)
    {n m : ℤ} {x : ℝ}
    (hM : IsUnit (1 + diagCauchyMatrix k l
      (fun i ↦ pwfRhoExt p q (k i) (eta0 i) (fun τ ↦ CInt τ i) n m x)
      (fun j ↦ pwfSigmaExt p q (l j) (zeta0 j) (fun τ ↦ CInt τ j) n m x)))
    (hMn : IsUnit (1 + diagCauchyMatrix k l
      (fun i ↦ pwfRhoExt p q (k i) (eta0 i) (fun τ ↦ CInt τ i) (n + 1) m x)
      (fun j ↦ pwfSigmaExt p q (l j) (zeta0 j) (fun τ ↦ CInt τ j) (n + 1) m x)))
    (hMm : IsUnit (1 + diagCauchyMatrix k l
      (fun i ↦ pwfRhoExt p q (k i) (eta0 i) (fun τ ↦ CInt τ i) n (m + 1) x)
      (fun j ↦ pwfSigmaExt p q (l j) (zeta0 j) (fun τ ↦ CInt τ j) n (m + 1) x)))
    (hMnm : IsUnit (1 + diagCauchyMatrix k l
      (fun i ↦ pwfRhoExt p q (k i) (eta0 i) (fun τ ↦ CInt τ i) (n + 1) (m + 1) x)
      (fun j ↦ pwfSigmaExt p q (l j) (zeta0 j) (fun τ ↦ CInt τ j) (n + 1) (m + 1) x)))
    (hvn : 1 - cauchyScalar (Matrix.diagonal k) (Matrix.diagonal l)
      (fun a b t ↦ diagCauchyMatrix k l
        (fun i ↦ pwfRhoExt p q (k i) (eta0 i) (fun τ ↦ CInt τ i) a b t)
        (fun j ↦ pwfSigmaExt p q (l j) (zeta0 j) (fun τ ↦ CInt τ j) a b t))
      (fun a b t i ↦ pwfRhoExt p q (k i) (eta0 i) (fun τ ↦ CInt τ i) a b t)
      (fun a b t j ↦ pwfSigmaExt p q (l j) (zeta0 j) (fun τ ↦ CInt τ j) a b t)
      (-1) 0 (n + 1) m x ≠ 0)
    (hvm : 1 - cauchyScalar (Matrix.diagonal k) (Matrix.diagonal l)
      (fun a b t ↦ diagCauchyMatrix k l
        (fun i ↦ pwfRhoExt p q (k i) (eta0 i) (fun τ ↦ CInt τ i) a b t)
        (fun j ↦ pwfSigmaExt p q (l j) (zeta0 j) (fun τ ↦ CInt τ j) a b t))
      (fun a b t i ↦ pwfRhoExt p q (k i) (eta0 i) (fun τ ↦ CInt τ i) a b t)
      (fun a b t j ↦ pwfSigmaExt p q (l j) (zeta0 j) (fun τ ↦ CInt τ j) a b t)
      (-1) 0 n (m + 1) x ≠ 0)
    (hvnm : 1 - cauchyScalar (Matrix.diagonal k) (Matrix.diagonal l)
      (fun a b t ↦ diagCauchyMatrix k l
        (fun i ↦ pwfRhoExt p q (k i) (eta0 i) (fun τ ↦ CInt τ i) a b t)
        (fun j ↦ pwfSigmaExt p q (l j) (zeta0 j) (fun τ ↦ CInt τ j) a b t))
      (fun a b t i ↦ pwfRhoExt p q (k i) (eta0 i) (fun τ ↦ CInt τ i) a b t)
      (fun a b t j ↦ pwfSigmaExt p q (l j) (zeta0 j) (fun τ ↦ CInt τ j) a b t)
      (-1) 0 (n + 1) (m + 1) x ≠ 0)
    (hw0 : 1 - cauchyScalar (Matrix.diagonal k) (Matrix.diagonal l)
      (fun a b t ↦ diagCauchyMatrix k l
        (fun i ↦ pwfRhoExt p q (k i) (eta0 i) (fun τ ↦ CInt τ i) a b t)
        (fun j ↦ pwfSigmaExt p q (l j) (zeta0 j) (fun τ ↦ CInt τ j) a b t))
      (fun a b t i ↦ pwfRhoExt p q (k i) (eta0 i) (fun τ ↦ CInt τ i) a b t)
      (fun a b t j ↦ pwfSigmaExt p q (l j) (zeta0 j) (fun τ ↦ CInt τ j) a b t)
      0 (-1) n m x ≠ 0)
    (hwn : 1 - cauchyScalar (Matrix.diagonal k) (Matrix.diagonal l)
      (fun a b t ↦ diagCauchyMatrix k l
        (fun i ↦ pwfRhoExt p q (k i) (eta0 i) (fun τ ↦ CInt τ i) a b t)
        (fun j ↦ pwfSigmaExt p q (l j) (zeta0 j) (fun τ ↦ CInt τ j) a b t))
      (fun a b t i ↦ pwfRhoExt p q (k i) (eta0 i) (fun τ ↦ CInt τ i) a b t)
      (fun a b t j ↦ pwfSigmaExt p q (l j) (zeta0 j) (fun τ ↦ CInt τ j) a b t)
      0 (-1) (n + 1) m x ≠ 0) :
    let K := Matrix.diagonal k
    let L := Matrix.diagonal l
    let r := fun a b t i ↦ pwfRhoExt p q (k i) (eta0 i) (fun τ ↦ CInt τ i) a b t
    let s := fun a b t j ↦ pwfSigmaExt p q (l j) (zeta0 j) (fun τ ↦ CInt τ j) a b t
    let M := fun a b t ↦ diagCauchyMatrix k l (r a b t) (s a b t)
    let u := cauchyScalar K L M r s 0 0
    let v := fun a b t ↦ 1 - cauchyScalar K L M r s (-1) 0 a b t
    let z := fun a b t ↦
      cauchyScalar K L M r s (-1) (-1) a b t - (a : ℂ) / p - (b : ℂ) / q - h₀ / r₀
    let tau := cauchyTau M
    let phi0 : Fin N → ℤ → ℤ → ℝ → ℂ :=
      fun a n m x ↦ Complex.sqrt (2 * c x a) * cauchyAuxW L M s 0 n m x a
    let psi0 : Fin N → ℤ → ℤ → ℝ → ℂ :=
      fun a n m x ↦ Complex.sqrt (2 * c x a) * cauchyAuxU K M r 0 n m x a
    let psiM1 : Fin N → ℤ → ℤ → ℝ → ℂ :=
      fun a n m x ↦ Complex.sqrt (2 * c x a) * cauchyAuxU K M r (-1) n m x a
    let phiM1 : Fin N → ℤ → ℤ → ℝ → ℂ :=
      fun a n m x ↦ Complex.sqrt (2 * c x a) * cauchyAuxW L M s (-1) n m x a
    let sigma : Fin N → ℤ → ℤ → ℝ → ℂ := fun i a b t ↦ tau a b t * psi0 i a b t
    let rhoStar : Fin N → ℤ → ℤ → ℝ → ℂ := fun i a b t ↦ tau a b t * phi0 i a b t
    let tauG : ℤ → ℤ → ℝ → ℂ := fun a b t ↦
      Complex.exp (((b : ℂ) - (a : ℂ)) * (p - q) / 2 * (t : ℂ)) *
        ((p - q) ^ (b * a + b + a) * tau a b t)
    let sigmaG : Fin N → ℤ → ℤ → ℝ → ℂ := fun i a b t ↦ tauG a b t * psi0 i a b t
    let rhoStarG : Fin N → ℤ → ℤ → ℝ → ℂ := fun i a b t ↦ tauG a b t * phi0 i a b t
    ((deriv (fun t ↦ shiftM u n m t - shiftN u n m t) x =
        (p - q + shiftM u n m x - shiftN u n m x) *
          (u n m x + shiftNM u n m x - shiftM u n m x - shiftN u n m x) +
        ((fun a ↦ shiftM (phi0 a) n m x) ⬝ᵥ (fun a ↦ shiftM (psi0 a) n m x) -
          (fun a ↦ shiftN (phi0 a) n m x) ⬝ᵥ (fun a ↦ shiftN (psi0 a) n m x))) ∧
      (∀ a, shiftN (psi0 a) n m x - shiftM (psi0 a) n m x =
        (p - q - shiftN u n m x + shiftM u n m x) * psi0 a n m x) ∧
      (∀ a, shiftM (phi0 a) n m x - shiftN (phi0 a) n m x =
        (p - q - shiftN u n m x + shiftM u n m x) * shiftNM (phi0 a) n m x)) ∧
    (((p * shiftM v n m x - q * shiftN v n m x) / shiftNM v n m x -
        (deriv (fun t ↦ shiftN v n m t) x + p * v n m x) / shiftN v n m x +
        (deriv (fun t ↦ shiftM v n m t) x + q * v n m x) / shiftM v n m x =
        ((fun a ↦ shiftN (phi0 a) n m x) ⬝ᵥ (fun a ↦ shiftN (psiM1 a) n m x)) / shiftN v n m x -
          ((fun a ↦ shiftM (phi0 a) n m x) ⬝ᵥ (fun a ↦ shiftM (psiM1 a) n m x)) /
            shiftM v n m x) ∧
      (∀ a, (shiftM (phi0 a) n m x - shiftN (phi0 a) n m x) * shiftNM v n m x =
        shiftNM (phi0 a) n m x * (p * shiftM v n m x - q * shiftN v n m x)) ∧
      (∀ a, shiftN (psiM1 a) n m x * shiftM v n m x - shiftM (psiM1 a) n m x * shiftN v n m x =
        psiM1 a n m x * (p * shiftM v n m x - q * shiftN v n m x))) ∧
    (((1 - deriv (fun t ↦ shiftM z n m t) x +
          (fun a ↦ shiftM (phiM1 a) n m x) ⬝ᵥ (fun a ↦ shiftM (psiM1 a) n m x)) /
        (1 - deriv (fun t ↦ shiftN z n m t) x +
          (fun a ↦ shiftN (phiM1 a) n m x) ⬝ᵥ (fun a ↦ shiftN (psiM1 a) n m x)) =
        ((z n m x - shiftM z n m x) * (shiftM z n m x - shiftNM z n m x)) /
          ((z n m x - shiftN z n m x) * (shiftN z n m x - shiftNM z n m x))) ∧
      (∀ a, q * (shiftN z n m x - shiftNM z n m x) *
          (shiftM (phiM1 a) n m x - p * shiftNM (phiM1 a) n m x) =
        p * (shiftM z n m x - shiftNM z n m x) *
          (shiftN (phiM1 a) n m x - q * shiftNM (phiM1 a) n m x)) ∧
      (∀ a, (shiftM (psiM1 a) n m x - q * psiM1 a n m x) * (p * (z n m x - shiftN z n m x)) =
        q * (z n m x - shiftM z n m x) * (shiftN (psiM1 a) n m x - p * psiM1 a n m x))) ∧
    (((p - q) * (shiftNM tau n m x * tau n m x - shiftN tau n m x * shiftM tau n m x) +
        shiftM tau n m x * deriv (fun t ↦ shiftN tau n m t) x -
        shiftN tau n m x * deriv (fun t ↦ shiftM tau n m t) x =
        -(p - q) * ((fun a ↦ shiftNM (rhoStar a) n m x) ⬝ᵥ (fun a ↦ sigma a n m x))) ∧
      (shiftNM tauG n m x * tauG n m x +
        shiftM tauG n m x * deriv (fun t ↦ shiftN tauG n m t) x -
        shiftN tauG n m x * deriv (fun t ↦ shiftM tauG n m t) x =
        -((fun a ↦ shiftNM (rhoStarG a) n m x) ⬝ᵥ (fun a ↦ sigmaG a n m x))) ∧
      (∀ a, shiftM tauG n m x * shiftN (sigmaG a) n m x -
          shiftN tauG n m x * shiftM (sigmaG a) n m x =
        shiftNM tauG n m x * sigmaG a n m x) ∧
      (∀ a, shiftN tauG n m x * shiftM (rhoStarG a) n m x -
          shiftM tauG n m x * shiftN (rhoStarG a) n m x =
        tauG n m x * shiftNM (rhoStarG a) n m x)) := by
  obtain ⟨hcop, hsylv, hsn, hsm, htn, htm, hdxr, hdxs, hcomm⟩ :=
    diag_dispersion_ext1 p q k l eta0 zeta0 CInt c hC hpK hqK hpL hqL hkl
  have hCK : ∀ t, Matrix.diagonal (fun a ↦ c t a) * Matrix.diagonal k =
      Matrix.diagonal k * Matrix.diagonal (fun a ↦ c t a) := fun t ↦ (hcomm t).2.eq
  have hCL : ∀ t, Matrix.diagonal (fun a ↦ c t a) * Matrix.diagonal l =
      Matrix.diagonal l * Matrix.diagonal (fun a ↦ c t a) := fun t ↦ (hcomm t).1.eq
  have hdxr' : ∀ n m x a,
      HasDerivAt (fun t ↦ pwfRhoExt p q (k a) (eta0 a) (fun τ ↦ CInt τ a) n m t)
        (((Matrix.diagonal k *ᵥ fun i ↦ pwfRhoExt p q (k i) (eta0 i) (fun τ ↦ CInt τ i) n m x) +
          (Matrix.diagonal (fun i ↦ c x i) *ᵥ
            fun i ↦ pwfRhoExt p q (k i) (eta0 i) (fun τ ↦ CInt τ i) n m x)) a) x :=
    fun n m x a ↦ by simpa only [Matrix.add_mulVec, Pi.add_apply] using hdxr n m x a
  have htn' : ∀ n m x,
      shiftN (fun a b t j ↦ pwfSigmaExt p q (l j) (zeta0 j) (fun τ ↦ CInt τ j) a b t) n m x ᵥ*
        (p • (1 : Matrix (Fin N) (Fin N) ℂ) - Matrix.diagonal l) =
      fun j ↦ pwfSigmaExt p q (l j) (zeta0 j) (fun τ ↦ CInt τ j) n m x := fun n m x ↦ by
    have h0 := htn n m x
    rw [show p • (1 : Matrix (Fin N) (Fin N) ℂ) - Matrix.diagonal l =
        (p • (1 : Matrix (Fin N) (Fin N) ℂ) - Matrix.diagonal l)ᵀ by
      simp [Matrix.diagonal_transpose], ← Matrix.vecMul_transpose] at h0
    exact h0
  have htm' : ∀ n m x,
      shiftM (fun a b t j ↦ pwfSigmaExt p q (l j) (zeta0 j) (fun τ ↦ CInt τ j) a b t) n m x ᵥ*
        (q • (1 : Matrix (Fin N) (Fin N) ℂ) - Matrix.diagonal l) =
      fun j ↦ pwfSigmaExt p q (l j) (zeta0 j) (fun τ ↦ CInt τ j) n m x := fun n m x ↦ by
    have h0 : (q • (1 : Matrix (Fin N) (Fin N) ℂ) - Matrix.diagonal l) *ᵥ
        shiftM (fun a b t j ↦ pwfSigmaExt p q (l j) (zeta0 j) (fun τ ↦ CInt τ j) a b t) n m x =
        fun j ↦ pwfSigmaExt p q (l j) (zeta0 j) (fun τ ↦ CInt τ j) n m x := htm n m x
    rw [show q • (1 : Matrix (Fin N) (Fin N) ℂ) - Matrix.diagonal l =
        (q • (1 : Matrix (Fin N) (Fin N) ℂ) - Matrix.diagonal l)ᵀ by
      simp [Matrix.diagonal_transpose], ← Matrix.vecMul_transpose] at h0
    exact h0
  have hdxs' : ∀ n m x b,
      HasDerivAt (fun t ↦ pwfSigmaExt p q (l b) (zeta0 b) (fun τ ↦ CInt τ b) n m t)
        (((fun j ↦ pwfSigmaExt p q (l j) (zeta0 j) (fun τ ↦ CInt τ j) n m x) ᵥ*
            Matrix.diagonal l +
          (fun j ↦ pwfSigmaExt p q (l j) (zeta0 j) (fun τ ↦ CInt τ j) n m x) ᵥ*
            Matrix.diagonal (fun i ↦ c x i)) b) x := fun n m x b ↦ by
    have h0 := hdxs n m x b
    rw [Matrix.add_mulVec, Pi.add_apply, ← Matrix.vecMul_transpose, ← Matrix.vecMul_transpose,
      Matrix.diagonal_transpose, Matrix.diagonal_transpose] at h0
    exact h0
  have hK : IsUnit (Matrix.diagonal k) :=
    Matrix.isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun i ↦ IsUnit.mk0 (k i) (hk0 i))
  have hL : IsUnit (Matrix.diagonal l) :=
    Matrix.isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun i ↦ IsUnit.mk0 (l i) (hl0 i))
  exact ⟨extFirst_pKP_eq (c := fun a t ↦ c t a) hcop hsylv hCK hCL hsn hsm hdxr'
      htn' htm' hdxs' hM hMn hMm hMnm,
    extFirst_pmKP_eq (c := fun a t ↦ c t a) hcop hK hsylv hCK hCL hsn hsm hdxr'
      htn' htm' hdxs' hM hMn hMm hMnm hvn hvm hvnm,
    extFirst_SKP_eq (c := fun a t ↦ c t a) (h₀ := h₀) (r₀ := r₀) hcop hK hL hp hq
      hsylv hCK hCL hsn hsm hdxr' htn' htm' hdxs' hM hMn hMm hMnm hvn hvnm hw0 hwn,
    (extFirst_bilinear_tau_eq (c := fun a t ↦ c t a) hcop hsylv hCK hCL hsn hsm hdxr'
      htn' htm' hdxs' hM hMn hMm hMnm).1,
    extFirst_bilinear_gaugeNormalized_eq (c := fun a t ↦ c t a) hpq hcop hsylv hCK hCL
      hsn hsm hdxr' htn' htm' hdxs' hM hMn hMm hMnm⟩

/-- **Case 1 (diagonal) solves second-type dressed D\Delta^2 pKP (`\eqref{2pKP+SCS2}`)**. -/
theorem diag_solves_extSecond_pKP {N : ℕ} (p q : ℂ)
    (k l eta0 zeta0 : Fin N → ℂ) (c : Fin N → ℤ → ℂ)
    (hpK : ∀ i, p + k i ≠ 0) (hqK : ∀ i, q + k i ≠ 0)
    (hpL : ∀ i, p - l i ≠ 0) (hqL : ∀ i, q - l i ≠ 0)
    (hkl : ∀ i j, k i + l j ≠ 0)
    {n m : ℤ} {x : ℝ}
    (hM : IsUnit (1 + dressedCauchyMatrix
      (fun a b t ↦ diagCauchyMatrix k l
        (fun i ↦ pwfRho p q (k i) (eta0 i) a b t)
        (fun j ↦ pwfSigma p q (l j) (zeta0 j) a b t))
      (fun b ↦ Matrix.diagonal fun a ↦ c a b) n m x))
    (hMn : IsUnit (1 + shiftN (dressedCauchyMatrix
      (fun a b t ↦ diagCauchyMatrix k l
        (fun i ↦ pwfRho p q (k i) (eta0 i) a b t)
        (fun j ↦ pwfSigma p q (l j) (zeta0 j) a b t))
      (fun b ↦ Matrix.diagonal fun a ↦ c a b)) n m x))
    (hMm : IsUnit (1 + shiftM (dressedCauchyMatrix
      (fun a b t ↦ diagCauchyMatrix k l
        (fun i ↦ pwfRho p q (k i) (eta0 i) a b t)
        (fun j ↦ pwfSigma p q (l j) (zeta0 j) a b t))
      (fun b ↦ Matrix.diagonal fun a ↦ c a b)) n m x))
    (hMnm : IsUnit (1 + shiftNM (dressedCauchyMatrix
      (fun a b t ↦ diagCauchyMatrix k l
        (fun i ↦ pwfRho p q (k i) (eta0 i) a b t)
        (fun j ↦ pwfSigma p q (l j) (zeta0 j) a b t))
      (fun b ↦ Matrix.diagonal fun a ↦ c a b)) n m x)) :
    let K := Matrix.diagonal k
    let L := Matrix.diagonal l
    let r := fun a b t i ↦ pwfRho p q (k i) (eta0 i) a b t
    let s := fun a b t j ↦ pwfSigma p q (l j) (zeta0 j) a b t
    let M := fun a b t ↦ diagCauchyMatrix k l (r a b t) (s a b t)
    let C := fun b ↦ Matrix.diagonal fun a ↦ c a b
    let Mplus := dressedCauchyMatrix M C
    let u := cauchyScalar K L Mplus r s 0 0
    let psi0 : Fin N → ℤ → ℤ → ℝ → ℂ := fun a n m x ↦ cauchyAuxU K Mplus r 0 n m x a
    let phi0 : Fin N → ℤ → ℤ → ℝ → ℂ :=
      fun a n m x ↦ (c a (m + 1) - c a m) * cauchyAuxW L Mplus s 0 n m x a
    (deriv (fun t ↦ shiftM u n m t - shiftN u n m t) x =
      (p - q + shiftM u n m x - shiftN u n m x) *
        (u n m x + shiftNM u n m x - shiftM u n m x - shiftN u n m x) +
      ((fun a ↦ phi0 a n m x) ⬝ᵥ (fun a ↦ shiftM (psi0 a) n m x) -
        (fun a ↦ shiftN (phi0 a) n m x) ⬝ᵥ (fun a ↦ shiftNM (psi0 a) n m x))) ∧
    (∀ a, shiftN (psi0 a) n m x - deriv (fun t ↦ psi0 a n m t) x =
      (p + u n m x - shiftN u n m x) * psi0 a n m x) ∧
    (∀ a, phi0 a n m x + deriv (fun t ↦ shiftN (phi0 a) n m t) x =
      (p + u n m x - shiftN u n m x) * shiftN (phi0 a) n m x) := by
  obtain ⟨hcop, hsylv, hsn, hsm, htn, htm, hdxr, hdxs⟩ :=
    diag_dispersion_base p q k l eta0 zeta0 hpK hqK hpL hqL hkl
  exact extSecond_pKP_eq (c := c) hcop hsylv hsn hsm hdxr htn htm hdxs hM hMn hMm hMnm

/-- **Case 2 (Jordan) solves unextended D\Delta^2 pKP (`\eqref{2pKP-1}`) and Bilinear
D\Delta^2 KP (`\eqref{B-DKP-1}`)**. -/
theorem jordan_solves_semiDiscreteKP_and_bilinear (N : ℕ) (p q k₁ l₁ eta0 zeta0 : ℂ)
    (hpK : p + k₁ ≠ 0) (hqK : q + k₁ ≠ 0)
    (hpL : p - l₁ ≠ 0) (hqL : q - l₁ ≠ 0)
    (hkl : k₁ + l₁ ≠ 0)
    {n m : ℤ} {x : ℝ}
    (hM : IsUnit (1 + lowerToeplitz N (jordanVecRBase N p q k₁ eta0 n m x) *
      cauchyJordanMatrix N k₁ l₁ *
      skewLowerToeplitz N (jordanVecSBase N p q l₁ zeta0 n m x)))
    (hMn : IsUnit (1 + lowerToeplitz N (jordanVecRBase N p q k₁ eta0 (n + 1) m x) *
      cauchyJordanMatrix N k₁ l₁ *
      skewLowerToeplitz N (jordanVecSBase N p q l₁ zeta0 (n + 1) m x)))
    (hMm : IsUnit (1 + lowerToeplitz N (jordanVecRBase N p q k₁ eta0 n (m + 1) x) *
      cauchyJordanMatrix N k₁ l₁ *
      skewLowerToeplitz N (jordanVecSBase N p q l₁ zeta0 n (m + 1) x)))
    (hMnm : IsUnit (1 + lowerToeplitz N (jordanVecRBase N p q k₁ eta0 (n + 1) (m + 1) x) *
      cauchyJordanMatrix N k₁ l₁ *
      skewLowerToeplitz N (jordanVecSBase N p q l₁ zeta0 (n + 1) (m + 1) x))) :
    let K := jordanBlock N k₁
    let L := jordanBlock N l₁
    let r := jordanVecRBase N p q k₁ eta0
    let s := jordanVecSBase N p q l₁ zeta0
    let M := fun a b t ↦ lowerToeplitz N (r a b t) * cauchyJordanMatrix N k₁ l₁ *
      skewLowerToeplitz N (s a b t)
    let u := cauchyScalar K L M r s 0 0
    let tau := cauchyTau M
    (deriv (fun t ↦ shiftM u n m t - shiftN u n m t) x =
      (p - q + shiftM u n m x - shiftN u n m x) *
        (u n m x + shiftNM u n m x - shiftM u n m x - shiftN u n m x)) ∧
    ((p - q) * (shiftNM tau n m x * tau n m x - shiftN tau n m x * shiftM tau n m x) +
      shiftM tau n m x * deriv (fun t ↦ shiftN tau n m t) x -
      shiftN tau n m x * deriv (fun t ↦ shiftM tau n m t) x = 0) := by
  obtain ⟨hcop, hsylv, hsn, hsm, htn, htm, hdxr, hdxs⟩ :=
    jordan_dispersion_base N p q k₁ l₁ eta0 zeta0 hpK hqK hpL hqL hkl
  exact ⟨semiDiscretePKP_eq hcop hsylv hsn hsm hdxr htn htm hdxs hM hMn hMm hMnm,
    bilinearSemiDiscreteKP_eq hcop hsylv hsn hsm hdxr htn htm hdxs hM hMn hMm⟩

/-- **Case 3 (mixed diagonal + multiple Jordan blocks) solves unextended D\Delta^2 pKP
(`\eqref{2pKP-1}`) and Bilinear D\Delta^2 KP (`\eqref{B-DKP-1}`)**. -/
theorem mixed_solves_semiDiscreteKP_and_bilinear {N : ℕ} (N₁ : ℕ) {S : ℕ} (B : Fin S → ℕ)
    (p q : ℂ) (kD lD eta0D zeta0D : Fin N₁ → ℂ) (kJ lJ eta0J zeta0J : Fin S → ℂ)
    (hpKD : ∀ i, p + kD i ≠ 0) (hqKD : ∀ i, q + kD i ≠ 0)
    (hpLD : ∀ i, p - lD i ≠ 0) (hqLD : ∀ i, q - lD i ≠ 0)
    (hpKJ : ∀ b, p + kJ b ≠ 0) (hqKJ : ∀ b, q + kJ b ≠ 0)
    (hpLJ : ∀ b, p - lJ b ≠ 0) (hqLJ : ∀ b, q - lJ b ≠ 0)
    (hDD : ∀ i j, kD i + lD j ≠ 0) (hDJ : ∀ i b, kD i + lJ b ≠ 0)
    (hJD : ∀ b j, kJ b + lD j ≠ 0) (hJJ : ∀ b₁ b₂, kJ b₁ + lJ b₂ ≠ 0)
    (e : BlockIdx N₁ B ≃ Fin N)
    {n m : ℤ} {x : ℝ}
    (hM : IsUnit (1 + Matrix.reindex e e
      (mixedBlockM N₁ B kD lD kJ lJ
        (fun i ↦ pwfRho p q (kD i) (eta0D i) n m x)
        (fun j ↦ pwfSigma p q (lD j) (zeta0D j) n m x)
        (fun blk u ↦ jordanVecRBase (B blk) p q (kJ blk) (eta0J blk) n m x u)
        (fun blk v ↦ jordanVecSBase (B blk) p q (lJ blk) (zeta0J blk) n m x v))))
    (hMn : IsUnit (1 + Matrix.reindex e e
      (mixedBlockM N₁ B kD lD kJ lJ
        (fun i ↦ pwfRho p q (kD i) (eta0D i) (n + 1) m x)
        (fun j ↦ pwfSigma p q (lD j) (zeta0D j) (n + 1) m x)
        (fun blk u ↦ jordanVecRBase (B blk) p q (kJ blk) (eta0J blk) (n + 1) m x u)
        (fun blk v ↦ jordanVecSBase (B blk) p q (lJ blk) (zeta0J blk) (n + 1) m x v))))
    (hMm : IsUnit (1 + Matrix.reindex e e
      (mixedBlockM N₁ B kD lD kJ lJ
        (fun i ↦ pwfRho p q (kD i) (eta0D i) n (m + 1) x)
        (fun j ↦ pwfSigma p q (lD j) (zeta0D j) n (m + 1) x)
        (fun blk u ↦ jordanVecRBase (B blk) p q (kJ blk) (eta0J blk) n (m + 1) x u)
        (fun blk v ↦ jordanVecSBase (B blk) p q (lJ blk) (zeta0J blk) n (m + 1) x v))))
    (hMnm : IsUnit (1 + Matrix.reindex e e
      (mixedBlockM N₁ B kD lD kJ lJ
        (fun i ↦ pwfRho p q (kD i) (eta0D i) (n + 1) (m + 1) x)
        (fun j ↦ pwfSigma p q (lD j) (zeta0D j) (n + 1) (m + 1) x)
        (fun blk u ↦ jordanVecRBase (B blk) p q (kJ blk) (eta0J blk) (n + 1) (m + 1) x u)
        (fun blk v ↦ jordanVecSBase (B blk) p q (lJ blk) (zeta0J blk) (n + 1) (m + 1) x v)))) :
    let K := Matrix.reindex e e (mixedBlockK N₁ B kD kJ)
    let L := Matrix.reindex e e (mixedBlockL N₁ B lD lJ)
    let r := fun a b t ↦ mixedVecRBase N₁ B p q kD eta0D kJ eta0J a b t ∘ e.symm
    let s := fun a b t ↦ mixedVecSBase N₁ B p q lD zeta0D lJ zeta0J a b t ∘ e.symm
    let M := fun a b t ↦ Matrix.reindex e e
      (mixedBlockM N₁ B kD lD kJ lJ
        (fun i ↦ pwfRho p q (kD i) (eta0D i) a b t)
        (fun j ↦ pwfSigma p q (lD j) (zeta0D j) a b t)
        (fun blk u ↦ jordanVecRBase (B blk) p q (kJ blk) (eta0J blk) a b t u)
        (fun blk v ↦ jordanVecSBase (B blk) p q (lJ blk) (zeta0J blk) a b t v))
    let u := cauchyScalar K L M r s 0 0
    let tau := cauchyTau M
    (deriv (fun t ↦ shiftM u n m t - shiftN u n m t) x =
      (p - q + shiftM u n m x - shiftN u n m x) *
        (u n m x + shiftNM u n m x - shiftM u n m x - shiftN u n m x)) ∧
    ((p - q) * (shiftNM tau n m x * tau n m x - shiftN tau n m x * shiftM tau n m x) +
      shiftM tau n m x * deriv (fun t ↦ shiftN tau n m t) x -
      shiftN tau n m x * deriv (fun t ↦ shiftM tau n m t) x = 0) := by
  obtain ⟨hcop, hsylv, hsn, hsm, htn, htm, hdxr, hdxs⟩ :=
    mixed_dispersion_base N₁ B p q kD lD eta0D zeta0D kJ lJ eta0J zeta0J
      hpKD hqKD hpLD hqLD hpKJ hqKJ hpLJ hqLJ hDD hDJ hJD hJJ e
  exact ⟨semiDiscretePKP_eq hcop hsylv hsn hsm hdxr htn htm hdxs hM hMn hMm hMnm,
    bilinearSemiDiscreteKP_eq hcop hsylv hsn hsm hdxr htn htm hdxs hM hMn hMm⟩

end EndToEnd

section JointNonVacuity

/-- **Joint intended-domain witness (Case 1, `N = 2` diagonal)**:
For `p = 2, q = 3, k = (1, 4), l = (1, 5), eta0 = 0, zeta0 = 0`, the matrices `K = diag(1, 4)`
and `L = diag(1, 5)` are invertible, `IsCoprime K.charpoly (-L).charpoly` holds, all lattice-shift
denominators `p + k_i, q + k_i, p - l_i, q - l_i, k_i + l_j` are nonzero, and `1 + M(0, 0, 0)`
is invertible (`det(1 + M(0, 0, 0)) ≠ 0`). -/
theorem intendedDomain_diag_N2_inhabited :
    let p : ℂ := 2
    let q : ℂ := 3
    let k : Fin 2 → ℂ := ![1, 4]
    let l : Fin 2 → ℂ := ![1, 5]
    let eta0 : Fin 2 → ℂ := 0
    let zeta0 : Fin 2 → ℂ := 0
    let K := Matrix.diagonal k
    let L := Matrix.diagonal l
    let M := diagCauchyMatrix k l
      (fun i ↦ pwfRho p q (k i) (eta0 i) 0 0 0)
      (fun j ↦ pwfSigma p q (l j) (zeta0 j) 0 0 0)
    IsUnit K ∧ IsUnit L ∧ IsCoprime K.charpoly (-L).charpoly ∧
      (∀ i, p + k i ≠ 0) ∧ (∀ i, q + k i ≠ 0) ∧
      (∀ i, p - l i ≠ 0) ∧ (∀ i, q - l i ≠ 0) ∧
      (∀ i j, k i + l j ≠ 0) ∧ IsUnit (1 + M) := by
  intro p q k l eta0 zeta0 K L M
  have hk0 : ∀ i : Fin 2, k i ≠ 0 := fun i ↦ by fin_cases i <;> simp [k]
  have hl0 : ∀ i : Fin 2, l i ≠ 0 := fun i ↦ by fin_cases i <;> simp [l]
  have hpK : ∀ i : Fin 2, p + k i ≠ 0 := fun i ↦ by fin_cases i <;> simp [p, k] <;> norm_num
  have hqK : ∀ i : Fin 2, q + k i ≠ 0 := fun i ↦ by fin_cases i <;> simp [q, k] <;> norm_num
  have hpL : ∀ i : Fin 2, p - l i ≠ 0 := fun i ↦ by fin_cases i <;> simp [p, l] <;> norm_num
  have hqL : ∀ i : Fin 2, q - l i ≠ 0 := fun i ↦ by fin_cases i <;> simp [q, l] <;> norm_num
  have hkl : ∀ i j : Fin 2, k i + l j ≠ 0 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [k, l] <;> norm_num
  have hdet : (1 + M).det ≠ 0 := by
    rw [Matrix.det_fin_two]
    simp [M, diagCauchyMatrix_apply, pwfRho_apply, pwfSigma_apply, k, l, eta0, zeta0]
    norm_num
  exact ⟨Matrix.isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun i ↦ IsUnit.mk0 _ (hk0 i)),
    Matrix.isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun i ↦ IsUnit.mk0 _ (hl0 i)),
    diagIsCoprime_charpoly k l hkl,
    hpK, hqK, hpL, hqL, hkl,
    (Matrix.isUnit_iff_isUnit_det _).mpr (IsUnit.mk0 _ hdet)⟩

/-- **Joint intended-domain witness (Case 2, `N = 2` Jordan)**:
For `p = 2, q = 3, k₁ = 1, l₁ = 1, eta0 = 0, zeta0 = 0`, the Jordan blocks `K = J^{[2]}(1)` and
`L = J^{[2]}(1)` are invertible, `IsCoprime K.charpoly (-L).charpoly` holds, all lattice-shift
denominators are nonzero, and `1 + M(0, 0, 0)` is invertible. -/
theorem intendedDomain_jordan_N2_inhabited :
    let p : ℂ := 2
    let q : ℂ := 3
    let k₁ : ℂ := 1
    let l₁ : ℂ := 1
    let K := jordanBlock 2 k₁
    let L := jordanBlock 2 l₁
    let M := lowerToeplitz 2 (jordanVecRBase 2 p q k₁ 0 0 0 0) *
      cauchyJordanMatrix 2 k₁ l₁ *
      skewLowerToeplitz 2 (jordanVecSBase 2 p q l₁ 0 0 0 0)
    IsUnit K ∧ IsUnit L ∧ IsCoprime K.charpoly (-L).charpoly ∧
      p + k₁ ≠ 0 ∧ q + k₁ ≠ 0 ∧ p - l₁ ≠ 0 ∧ q - l₁ ≠ 0 ∧ k₁ + l₁ ≠ 0 ∧
      IsUnit (1 + M) := by
  intro p q k₁ l₁ K L M
  have hdetK : K.det ≠ 0 := by
    rw [Matrix.det_fin_two]; simp [K, jordanBlock_apply, k₁]
  have hdetL : L.det ≠ 0 := by
    rw [Matrix.det_fin_two]; simp [L, jordanBlock_apply, l₁]
  have hkl : k₁ + l₁ ≠ 0 := by simp [k₁, l₁]
  have hdetM : (1 + M).det ≠ 0 := by
    rw [Matrix.det_fin_two]
    simp [M, Matrix.mul_apply, Fin.sum_univ_two, lowerToeplitz_apply, skewLowerToeplitz_apply,
      cauchyJordanMatrix_apply, jordanVecR_apply, jordanVecS_apply,
      pwfRhoExt_apply, pwfSigmaExt_apply, k₁, l₁]
    norm_num
  exact ⟨(Matrix.isUnit_iff_isUnit_det _).mpr (IsUnit.mk0 _ hdetK),
    (Matrix.isUnit_iff_isUnit_det _).mpr (IsUnit.mk0 _ hdetL),
    jordanIsCoprime_charpoly 2 k₁ l₁ hkl,
    by simp [p, k₁]; norm_num,
    by simp [q, k₁]; norm_num,
    by simp [p, l₁]; norm_num,
    by simp [q, l₁]; norm_num,
    hkl,
    (Matrix.isUnit_iff_isUnit_det _).mpr (IsUnit.mk0 _ hdetM)⟩

/-- **Joint intended-domain witness (Case 3, `N = 3` mixed `1` diagonal + `1` size-`2` Jordan)**:
With `N₁ = 1, S = 1, B _ = 2`, `p = 2, q = 3`, `kD = ![1], lD = ![1]`, `kJ = ![4], lJ = ![5]`,
all spectral coprimality and shift hypotheses hold jointly and `1 + M(0, 0, 0)` is invertible. -/
theorem intendedDomain_mixed_N3_inhabited :
    let B : Fin 1 → ℕ := fun _ ↦ 2
    let e : BlockIdx 1 B ≃ Fin 3 :=
      { toFun := fun x ↦ match x with
          | Sum.inl _ => 0
          | Sum.inr ⟨_, ⟨0, _⟩⟩ => 1
          | Sum.inr ⟨_, ⟨_ + 1, _⟩⟩ => 2
        invFun := fun i ↦ match i with
          | 0 => Sum.inl 0
          | 1 => Sum.inr ⟨0, ⟨0, by decide⟩⟩
          | 2 => Sum.inr ⟨0, ⟨1, by decide⟩⟩
        left_inv := fun x ↦ by
          rcases x with i | ⟨b, u⟩
          · fin_cases i; rfl
          · fin_cases b; fin_cases u <;> rfl
        right_inv := fun i ↦ by fin_cases i <;> rfl }
    let p : ℂ := 2
    let q : ℂ := 3
    let kD : Fin 1 → ℂ := ![1]
    let lD : Fin 1 → ℂ := ![1]
    let kJ : Fin 1 → ℂ := ![4]
    let lJ : Fin 1 → ℂ := ![5]
    let K := Matrix.reindex e e (mixedBlockK 1 B kD kJ)
    let L := Matrix.reindex e e (mixedBlockL 1 B lD lJ)
    let M := Matrix.reindex e e
      (mixedBlockM 1 B kD lD kJ lJ
        (fun i ↦ pwfRho p q (kD i) 0 0 0 0)
        (fun j ↦ pwfSigma p q (lD j) 0 0 0 0)
        (fun blk u ↦ jordanVecRBase (B blk) p q (kJ blk) 0 0 0 0 u)
        (fun blk v ↦ jordanVecSBase (B blk) p q (lJ blk) 0 0 0 0 v))
    IsCoprime K.charpoly (-L).charpoly ∧
      (∀ i, p + kD i ≠ 0) ∧ (∀ i, q + kD i ≠ 0) ∧
      (∀ i, p - lD i ≠ 0) ∧ (∀ i, q - lD i ≠ 0) ∧
      (∀ b, p + kJ b ≠ 0) ∧ (∀ b, q + kJ b ≠ 0) ∧
      (∀ b, p - lJ b ≠ 0) ∧ (∀ b, q - lJ b ≠ 0) ∧
      (∀ i j, kD i + lD j ≠ 0) ∧ (∀ i b, kD i + lJ b ≠ 0) ∧
      (∀ b j, kJ b + lD j ≠ 0) ∧ (∀ b₁ b₂, kJ b₁ + lJ b₂ ≠ 0) ∧
      IsUnit (1 + M) := by
  intro B e p q kD lD kJ lJ K L M
  have hDD : ∀ i j : Fin 1, kD i + lD j ≠ 0 := fun i j ↦ by
    fin_cases i; fin_cases j; simp [kD, lD]
  have hDJ : ∀ (i : Fin 1) (b : Fin 1), kD i + lJ b ≠ 0 := fun i b ↦ by
    fin_cases i; fin_cases b; simp [kD, lJ]; norm_num
  have hJD : ∀ (b : Fin 1) (j : Fin 1), kJ b + lD j ≠ 0 := fun b j ↦ by
    fin_cases b; fin_cases j; simp [kJ, lD]; norm_num
  have hJJ : ∀ b₁ b₂ : Fin 1, kJ b₁ + lJ b₂ ≠ 0 := fun b₁ b₂ ↦ by
    fin_cases b₁; fin_cases b₂; simp [kJ, lJ]; norm_num
  have hdet : (1 + M).det ≠ 0 := by
    rw [Matrix.det_fin_three]
    simp [M, e, B, Matrix.reindex_apply, Matrix.submatrix_apply, mixedBlockM_def,
      mixedBlockF_def, mixedBlockG_def, mixedBlockH_def, Matrix.mul_apply,
      Fintype.sum_sum_type, Fintype.sum_sigma, Finset.univ_unique, Fin.default_eq_zero,
      Fin.sum_univ_two, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.blockDiagonal'_apply_eq,
      lowerToeplitz_apply, skewLowerToeplitz_apply, cauchyJordanRect_apply, pwfRho_apply,
      pwfSigma_apply, jordanVecR_apply, jordanVecS_apply,
      pwfRhoExt_apply, pwfSigmaExt_apply, kD, lD, kJ, lJ]
    norm_num
  exact ⟨mixedIsCoprime_charpoly 1 B kD lD kJ lJ hDD
      (fun i b _ ↦ hDJ i b) (fun b j _ ↦ hJD b j) (fun b₁ b₂ _ _ ↦ hJJ b₁ b₂) e,
    fun i ↦ by fin_cases i; simp [p, kD]; norm_num,
    fun i ↦ by fin_cases i; simp [q, kD]; norm_num,
    fun i ↦ by fin_cases i; simp [p, lD]; norm_num,
    fun i ↦ by fin_cases i; simp [q, lD]; norm_num,
    fun b ↦ by fin_cases b; simp [p, kJ]; norm_num,
    fun b ↦ by fin_cases b; simp [q, kJ]; norm_num,
    fun b ↦ by fin_cases b; simp [p, lJ]; norm_num,
    fun b ↦ by fin_cases b; simp [q, lJ]; norm_num,
    hDD, hDJ, hJD, hJJ,
    (Matrix.isUnit_iff_isUnit_det _).mpr (IsUnit.mk0 _ hdet)⟩

end JointNonVacuity

end

end Papers.arxiv_2406_18101
