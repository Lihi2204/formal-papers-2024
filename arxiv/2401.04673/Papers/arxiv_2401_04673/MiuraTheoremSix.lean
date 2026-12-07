module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maciej Blaszak, Krzysztof Marciniak,
   "Algebraic curves as a source of separable multi-Hamiltonian systems", arXiv:2401.04673 (v2),
   https://arxiv.org/abs/2401.04673, DOI: https://doi.org/10.46298/ocnmp.12861. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_04673.MiuraDerivatives

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pushforward of Hamiltonian Vector Fields Under the Inverse Miura Map

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), this module derives the
partial derivative transformation formulas for $\bar{h}_r^{(k)} \circ \mathfrak{M}_s$ and proves
that the inverse Miura map $\mathfrak{M}_s^{-1}$ pushes each Hamiltonian vector field
$\bar{X}_r^{(k)}(\mathfrak{M}_s(\xi))$ onto $X_r^{(k)}(\xi)$.

## Main declarations

- **Transformed Hamiltonian derivatives**: `partialDeriv_hbar_mu`, `partialDeriv_hbar_lam`.
- **Involution of shifted Hamiltonians**: `shiftedBlock_involution`.
- **Pushforward of Hamiltonian vector fields**: `miura_preserves_hamiltonianVec`,
  `miura_preserves_hamiltonianVec_nondegenerate_witness`.

## Source correspondence

From `main.tex` (Section 5 and Appendix, lines 1290–1360 and
1832–2107):
- `\label{Ap2}`: `partialDeriv_hbar_mu`.
- `\label{Ap3}`: `partialDeriv_hbar_lam`.
- Theorem 6: `shiftedBlock_involution`, `miura_preserves_hamiltonianVec`,
  `miura_preserves_hamiltonianVec_nondegenerate_witness`.
-/

public section

namespace Papers.arxiv_2401_04673

open Dynamics
open scoped Matrix Topology

section MiuraTheoremSix

variable {n m α : ℕ}

private lemma hbar_miuraMap_setup (blockLen : Fin m → ℕ)
    (hsum : ∑ k : Fin m, blockLen k = n) (hα : ∀ k, α ≤ blockLen k) (s : ℕ) (hs : s ≤ α)
    (φ₀ : ℝ → ℝ → ℝ) (φ : Fin m → ℝ → ℝ → ℝ)
    (h hbar : (k : Fin m) → Fin (blockLen k) → (Fin ((n + n) + m * α) → ℝ) → ℝ)
    {ξ : Fin ((n + n) + m * α) → ℝ} (hlam : ∀ p : Fin n, extLamCoord p ξ ≠ 0)
    (hdet : IsUnit (blockSepMatrix blockLen hsum φ ξ).det)
    (hcurve : ∀ᶠ y in 𝓝 ξ, ∀ i : Fin n, blockSeparationCurve blockLen φ₀ φ
      (extLamCoord i y) (extMuCoord i y) (fun k r ↦ h k r y)
      (fun k j ↦ extCasimirCoord k j y) = 0)
    (hbar_curve : ∀ᶠ yBar in 𝓝 (miuraMap blockLen hα s hs h ξ), ∀ i : Fin n,
      shiftedBlockSeparationCurve blockLen s φ₀ φ
        (extLamCoord i yBar) (extMuCoord i yBar) (fun k r ↦ hbar k r yBar)
        (fun k j ↦ extCasimirCoord k j yBar) = 0) :
    (∀ i : Fin n, extLamCoord i (miuraMap blockLen hα s hs h ξ) ^ s *
        extMuCoord i (miuraMap blockLen hα s hs h ξ) = extMuCoord i ξ) ∧
    (∀ i : Fin n, (![extLamCoord i (miuraMap blockLen hα s hs h ξ),
        extLamCoord i (miuraMap blockLen hα s hs h ξ) ^ s *
          extMuCoord i (miuraMap blockLen hα s hs h ξ)] : Fin 2 → ℝ) =
      ![extLamCoord i ξ, extMuCoord i ξ]) ∧
    (∀ (i : Fin n) (l : Fin m),
        extLamCoord i (miuraMap blockLen hα s hs h ξ) ^ s *
          shiftedBlockPoly (blockLen l) s (extLamCoord i (miuraMap blockLen hα s hs h ξ))
            (fun r' ↦ hbar l r' (miuraMap blockLen hα s hs h ξ))
            (fun j ↦ extCasimirCoord l j (miuraMap blockLen hα s hs h ξ)) =
        blockPoly (blockLen l) (extLamCoord i ξ) (fun r' ↦ h l r' ξ)
          (fun j ↦ extCasimirCoord l j ξ)) := by
  have hbar_eq := hbar_comp_miuraMap_eq_miuraParamForward blockLen hsum hα s hs φ₀ φ h hbar
    hlam hdet hcurve.self_of_nhds hbar_curve.self_of_nhds
  have hmuBar : ∀ i : Fin n,
      extLamCoord i (miuraMap blockLen hα s hs h ξ) ^ s *
        extMuCoord i (miuraMap blockLen hα s hs h ξ) = extMuCoord i ξ := fun i ↦ by
    rw [extLamCoord_miuraMap, extMuCoord_miuraMap, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero s (hlam i)), one_mul]
  refine ⟨hmuBar, fun i ↦ ?_, fun i l ↦ ?_⟩
  · ext ⟨j, hj⟩
    rcases j with _ | _ | _
    · exact extLamCoord_miuraMap blockLen hα s hs h ξ i
    · exact hmuBar i
    · omega
  · rw [extLamCoord_miuraMap]
    have hc_l : (fun j ↦ extCasimirCoord l j (miuraMap blockLen hα s hs h ξ)) =
        (miuraParamForward (blockLen l) α s (hα l) hs
          (fun r' ↦ h l r' ξ) (fun j ↦ extCasimirCoord l j ξ)).2 := by
      funext j; rw [extCasimirCoord_miuraMap, miuraParamForward_snd]
      by_cases hj : j.val < s <;> simp [hj]
    rw [congrFun hbar_eq l, hc_l, mul_comm]
    exact shiftedBlockPoly_mul_pow_eq_blockPoly (blockLen l) α s (hα l) hs (hlam i)
      (fun r' ↦ h l r' ξ) (fun j ↦ extCasimirCoord l j ξ)

/-- Momentum partial derivative identity:
$\frac{\partial \bar{h}_r^{(k)}}{\partial \bar{\mu}_p}(\mathfrak{M}_s(\xi)) =
\frac{\partial h_r^{(k)}}{\partial \mu_p}(\xi)$. -/
theorem partialDeriv_hbar_mu (blockLen : Fin m → ℕ)
    (hsum : ∑ k : Fin m, blockLen k = n) (hα : ∀ k, α ≤ blockLen k) (s : ℕ) (hs : s ≤ α)
    (φ₀ : ℝ → ℝ → ℝ) (φ : Fin m → ℝ → ℝ → ℝ)
    (h hbar : (k : Fin m) → Fin (blockLen k) → (Fin ((n + n) + m * α) → ℝ) → ℝ)
    {ξ : Fin ((n + n) + m * α) → ℝ} (hlam : ∀ p : Fin n, extLamCoord p ξ ≠ 0)
    (hdet : IsUnit (blockSepMatrix blockLen hsum φ ξ).det)
    (hφ₀ : ∀ i : Fin n, DifferentiableAt ℝ (fun uv : Fin 2 → ℝ ↦ φ₀ (uv 0) (uv 1))
      ![extLamCoord i ξ, extMuCoord i ξ])
    (hφ : ∀ (k : Fin m) (i : Fin n), DifferentiableAt ℝ (fun uv : Fin 2 → ℝ ↦ φ k (uv 0) (uv 1))
      ![extLamCoord i ξ, extMuCoord i ξ])
    (hh : ∀ (k : Fin m) (r : Fin (blockLen k)), DifferentiableAt ℝ (h k r) ξ)
    (hhbar : ∀ (k : Fin m) (r : Fin (blockLen k)),
      DifferentiableAt ℝ (hbar k r) (miuraMap blockLen hα s hs h ξ))
    (hcurve : ∀ᶠ y in 𝓝 ξ, ∀ i : Fin n, blockSeparationCurve blockLen φ₀ φ
      (extLamCoord i y) (extMuCoord i y) (fun k r ↦ h k r y)
      (fun k j ↦ extCasimirCoord k j y) = 0)
    (hbar_curve : ∀ᶠ yBar in 𝓝 (miuraMap blockLen hα s hs h ξ), ∀ i : Fin n,
      shiftedBlockSeparationCurve blockLen s φ₀ φ
        (extLamCoord i yBar) (extMuCoord i yBar) (fun k r ↦ hbar k r yBar)
        (fun k j ↦ extCasimirCoord k j yBar) = 0)
    (p : Fin n) (k : Fin m) (r : Fin (blockLen k)) :
    partialDeriv (extMuIdx p) (hbar k r) (miuraMap blockLen hα s hs h ξ) =
      partialDeriv (extMuIdx p) (h k r) ξ := by
  obtain ⟨hmuBar, hpt, hpoly_eq⟩ := hbar_miuraMap_setup blockLen hsum hα s hs φ₀ φ h hbar
    hlam hdet hcurve hbar_curve
  have hlamBar : ∀ q : Fin n, extLamCoord q (miuraMap blockLen hα s hs h ξ) ≠ 0 :=
    fun q ↦ by rw [extLamCoord_miuraMap]; exact hlam q
  have hfn_eq : (fun l r' ↦ partialDeriv (extMuIdx p) (hbar l r') (miuraMap blockLen hα s hs h ξ)) =
      fun l r' ↦ partialDeriv (extMuIdx p) (h l r') ξ := by
    refine block_eq_of_blockSepMatrix_mulVec_eq blockLen hsum φ hdet fun i ↦ ?_
    have hdwa := partialDeriv_muBar_shifted_separation_eq blockLen s φ₀ φ hbar hlamBar
      (fun j ↦ by rw [hpt]; exact hφ₀ j) (fun l j ↦ by rw [hpt]; exact hφ l j)
      hhbar hbar_curve i p
    have hjeden := partialDeriv_mu_separation_eq blockLen φ₀ φ h hlam hφ₀ hφ hh hcurve i p
    simp_rw [hpoly_eq, hpt, hmuBar] at hdwa
    simp only [extLamCoord_miuraMap] at hdwa
    linarith
  exact congrFun (congrFun hfn_eq k) r

/-- Position partial derivative identity:
$\frac{\partial \bar{h}_r^{(k)}}{\partial \bar{\lambda}_p}(\mathfrak{M}_s(\xi)) =
\lambda_p^{-s} \frac{\partial h_r^{(k)}}{\partial \lambda_p}(\xi) +
s \lambda_p^{-s-1} \mu_p \frac{\partial h_r^{(k)}}{\partial \mu_p}(\xi)$. -/
theorem partialDeriv_hbar_lam (blockLen : Fin m → ℕ)
    (hsum : ∑ k : Fin m, blockLen k = n) (hα : ∀ k, α ≤ blockLen k) (s : ℕ) (hs : s ≤ α)
    (φ₀ : ℝ → ℝ → ℝ) (φ : Fin m → ℝ → ℝ → ℝ)
    (h hbar : (k : Fin m) → Fin (blockLen k) → (Fin ((n + n) + m * α) → ℝ) → ℝ)
    {ξ : Fin ((n + n) + m * α) → ℝ} (hlam : ∀ p : Fin n, extLamCoord p ξ ≠ 0)
    (hdet : IsUnit (blockSepMatrix blockLen hsum φ ξ).det)
    (hφ₀ : ∀ i : Fin n, DifferentiableAt ℝ (fun uv : Fin 2 → ℝ ↦ φ₀ (uv 0) (uv 1))
      ![extLamCoord i ξ, extMuCoord i ξ])
    (hφ : ∀ (k : Fin m) (i : Fin n), DifferentiableAt ℝ (fun uv : Fin 2 → ℝ ↦ φ k (uv 0) (uv 1))
      ![extLamCoord i ξ, extMuCoord i ξ])
    (hh : ∀ (k : Fin m) (r : Fin (blockLen k)), DifferentiableAt ℝ (h k r) ξ)
    (hhbar : ∀ (k : Fin m) (r : Fin (blockLen k)),
      DifferentiableAt ℝ (hbar k r) (miuraMap blockLen hα s hs h ξ))
    (hcurve : ∀ᶠ y in 𝓝 ξ, ∀ i : Fin n, blockSeparationCurve blockLen φ₀ φ
      (extLamCoord i y) (extMuCoord i y) (fun k r ↦ h k r y)
      (fun k j ↦ extCasimirCoord k j y) = 0)
    (hbar_curve : ∀ᶠ yBar in 𝓝 (miuraMap blockLen hα s hs h ξ), ∀ i : Fin n,
      shiftedBlockSeparationCurve blockLen s φ₀ φ
        (extLamCoord i yBar) (extMuCoord i yBar) (fun k r ↦ hbar k r yBar)
        (fun k j ↦ extCasimirCoord k j yBar) = 0)
    (p : Fin n) (k : Fin m) (r : Fin (blockLen k)) :
    partialDeriv (extLamIdx p) (hbar k r) (miuraMap blockLen hα s hs h ξ) =
      (extLamCoord p ξ ^ s)⁻¹ * partialDeriv (extLamIdx p) (h k r) ξ +
        (s : ℝ) * (extLamCoord p ξ ^ (s + 1))⁻¹ * extMuCoord p ξ *
          partialDeriv (extMuIdx p) (h k r) ξ := by
  have hbar_eq := hbar_comp_miuraMap_eq_miuraParamForward blockLen hsum hα s hs φ₀ φ h hbar
    hlam hdet hcurve.self_of_nhds hbar_curve.self_of_nhds
  obtain ⟨hmuBar, hpt, hpoly_eq⟩ := hbar_miuraMap_setup blockLen hsum hα s hs φ₀ φ h hbar
    hlam hdet hcurve hbar_curve
  have hlamBar : ∀ q : Fin n, extLamCoord q (miuraMap blockLen hα s hs h ξ) ≠ 0 :=
    fun q ↦ by rw [extLamCoord_miuraMap]; exact hlam q
  have hfn_eq : (fun l r' ↦ partialDeriv (extLamIdx p) (hbar l r')
        (miuraMap blockLen hα s hs h ξ)) =
      fun l r' ↦ (extLamCoord p ξ ^ s)⁻¹ * partialDeriv (extLamIdx p) (h l r') ξ +
        (s : ℝ) * (extLamCoord p ξ ^ (s + 1))⁻¹ * extMuCoord p ξ *
          partialDeriv (extMuIdx p) (h l r') ξ := by
    refine block_eq_of_blockSepMatrix_mulVec_eq blockLen hsum φ hdet fun i ↦ ?_
    have hipbar := partialDeriv_lamBar_shifted_separation_eq blockLen s φ₀ φ hbar hlamBar
      (fun j ↦ by rw [hpt]; exact hφ₀ j) (fun l j ↦ by rw [hpt]; exact hφ l j)
      hhbar hbar_curve i p
    have hip := partialDeriv_lam_separation_eq blockLen φ₀ φ h hlam hφ₀ hφ hh hcurve i p
    have hjeden := partialDeriv_mu_separation_eq blockLen φ₀ φ h hlam hφ₀ hφ hh hcurve i p
    have hderiv_eq : ∀ l : Fin m,
        deriv (fun t ↦ shiftedBlockPoly (blockLen l) s t
          (fun r' ↦ hbar l r' (miuraMap blockLen hα s hs h ξ))
          (fun j ↦ extCasimirCoord l j (miuraMap blockLen hα s hs h ξ)) * t ^ s)
          (extLamCoord i (miuraMap blockLen hα s hs h ξ)) =
        deriv (fun t ↦ blockPoly (blockLen l) t (fun r' ↦ h l r' ξ)
          (fun j ↦ extCasimirCoord l j ξ)) (extLamCoord i ξ) := fun l ↦ by
      have hc_bar : (fun j ↦ extCasimirCoord l j (miuraMap blockLen hα s hs h ξ)) =
          (miuraParamForward (blockLen l) α s (hα l) hs
            (fun r' ↦ h l r' ξ) (fun j ↦ extCasimirCoord l j ξ)).2 := by
        funext j; rw [extCasimirCoord_miuraMap, miuraParamForward_snd]
        by_cases hj : j.val < s <;> simp [hj]
      rw [extLamCoord_miuraMap, congrFun hbar_eq l, hc_bar]
      refine Filter.EventuallyEq.deriv_eq ?_
      filter_upwards [isOpen_ne.mem_nhds (hlam i)] with t ht
      exact shiftedBlockPoly_mul_pow_eq_blockPoly (blockLen l) α s (hα l) hs ht
        (fun r' ↦ h l r' ξ) (fun j ↦ extCasimirCoord l j ξ)
    simp_rw [hpoly_eq, hderiv_eq, hpt, hmuBar] at hipbar
    simp only [extLamCoord_miuraMap, extMuCoord_miuraMap] at hipbar
    by_cases hpi : p = i
    · subst hpi
      simp only [↓reduceIte, add_mul, Finset.sum_add_distrib] at hipbar hip hjeden
      set cp :=
        (s : ℝ) * extLamCoord p ξ ^ (s - 1) * ((extLamCoord p ξ ^ s)⁻¹ * extMuCoord p ξ)
      have hcp_sum : (∑ x : Fin m,
          partialDeriv 1 (fun uv : Fin 2 → ℝ ↦ φ x (uv 0) (uv 1))
            ![extLamCoord p ξ, extMuCoord p ξ] * cp *
            blockPoly (blockLen x) (extLamCoord p ξ) (fun r' ↦ h x r' ξ)
              (fun j ↦ extCasimirCoord x j ξ)) =
          cp * ∑ k : Fin m,
            partialDeriv 1 (fun uv : Fin 2 → ℝ ↦ φ k (uv 0) (uv 1))
              ![extLamCoord p ξ, extMuCoord p ξ] *
              blockPoly (blockLen k) (extLamCoord p ξ) (fun r ↦ h k r ξ)
                (fun j ↦ extCasimirCoord k j ξ) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by ring
      have hlin : (∑ l : Fin m, φ l (extLamCoord p ξ) (extMuCoord p ξ) *
            (extLamCoord p ξ ^ s * ∑ r' : Fin (blockLen l),
              partialDeriv (extLamIdx p) (hbar l r') (miuraMap blockLen hα s hs h ξ) *
              extLamCoord p ξ ^ (blockLen l - 1 - r'.val))) -
          (∑ l : Fin m, φ l (extLamCoord p ξ) (extMuCoord p ξ) *
            ∑ r' : Fin (blockLen l), partialDeriv (extLamIdx p) (h l r') ξ *
              extLamCoord p ξ ^ (blockLen l - 1 - r'.val)) -
          cp * (∑ l : Fin m, φ l (extLamCoord p ξ) (extMuCoord p ξ) *
            ∑ r' : Fin (blockLen l), partialDeriv (extMuIdx p) (h l r') ξ *
              extLamCoord p ξ ^ (blockLen l - 1 - r'.val)) = 0 := by
        have hcp_jeden := congrArg (cp * ·) hjeden
        rw [mul_add, mul_add, mul_zero] at hcp_jeden
        rw [hcp_sum] at hipbar
        linarith
      have hlin' := congrArg ((extLamCoord p ξ ^ s)⁻¹ * ·) hlin
      rw [mul_zero] at hlin'
      have hinv_p : (extLamCoord p ξ ^ s)⁻¹ * extLamCoord p ξ ^ s = 1 :=
        inv_mul_cancel₀ (pow_ne_zero s (hlam p))
      have hsc := shift_coeff_mul_inv_pow s (hlam p) (extMuCoord p ξ)
      refine sub_eq_zero.mp (Eq.trans ?_ hlin')
      have h1 : (∑ l : Fin m, φ l (extLamCoord p ξ) (extMuCoord p ξ) *
          ∑ r' : Fin (blockLen l),
            partialDeriv (extLamIdx p) (hbar l r') (miuraMap blockLen hα s hs h ξ) *
              extLamCoord p ξ ^ (blockLen l - 1 - r'.val)) =
          (extLamCoord p ξ ^ s)⁻¹ * ∑ l : Fin m, φ l (extLamCoord p ξ) (extMuCoord p ξ) *
            (extLamCoord p ξ ^ s * ∑ r' : Fin (blockLen l),
              partialDeriv (extLamIdx p) (hbar l r') (miuraMap blockLen hα s hs h ξ) *
                extLamCoord p ξ ^ (blockLen l - 1 - r'.val)) := by
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun r' _ ↦ ?_
        calc _ = ((extLamCoord p ξ ^ s)⁻¹ * extLamCoord p ξ ^ s) *
              (φ l (extLamCoord p ξ) (extMuCoord p ξ) *
                partialDeriv (extLamIdx p) (hbar l r') (miuraMap blockLen hα s hs h ξ) *
                extLamCoord p ξ ^ (blockLen l - 1 - r'.val)) := by rw [hinv_p, one_mul]; ring
          _ = _ := by ring
      have h2 : (∑ l : Fin m, φ l (extLamCoord p ξ) (extMuCoord p ξ) *
          ∑ r' : Fin (blockLen l),
            ((extLamCoord p ξ ^ s)⁻¹ * partialDeriv (extLamIdx p) (h l r') ξ +
              (s : ℝ) * (extLamCoord p ξ ^ (s + 1))⁻¹ * extMuCoord p ξ *
                partialDeriv (extMuIdx p) (h l r') ξ) *
              extLamCoord p ξ ^ (blockLen l - 1 - r'.val)) =
          (extLamCoord p ξ ^ s)⁻¹ * (∑ l : Fin m, φ l (extLamCoord p ξ) (extMuCoord p ξ) *
            ∑ r' : Fin (blockLen l), partialDeriv (extLamIdx p) (h l r') ξ *
              extLamCoord p ξ ^ (blockLen l - 1 - r'.val)) +
          (extLamCoord p ξ ^ s)⁻¹ * (cp * ∑ l : Fin m, φ l (extLamCoord p ξ) (extMuCoord p ξ) *
            ∑ r' : Fin (blockLen l), partialDeriv (extMuIdx p) (h l r') ξ *
              extLamCoord p ξ ^ (blockLen l - 1 - r'.val)) := by
        simp_rw [add_mul, Finset.sum_add_distrib, mul_add, Finset.mul_sum]
        rw [Finset.sum_add_distrib]
        congr 1 <;> refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun r' _ ↦ ?_
        · ring
        · dsimp only [cp] at hsc ⊢
          calc _ = φ l (extLamCoord p ξ) (extMuCoord p ξ) *
                (((s : ℝ) * extLamCoord p ξ ^ (s - 1) *
                  ((extLamCoord p ξ ^ s)⁻¹ * extMuCoord p ξ) * (extLamCoord p ξ ^ s)⁻¹) *
                  partialDeriv (extMuIdx p) (h l r') ξ *
                  extLamCoord p ξ ^ (blockLen l - 1 - r'.val)) := by rw [hsc]
            _ = _ := by ring
      rw [h1, h2]; ring
    · simp only [hpi, ↓reduceIte, zero_add] at hipbar hip hjeden
      have hbar_zero : ∑ l : Fin m, φ l (extLamCoord i ξ) (extMuCoord i ξ) *
          ∑ r' : Fin (blockLen l),
            partialDeriv (extLamIdx p) (hbar l r') (miuraMap blockLen hα s hs h ξ) *
            extLamCoord i ξ ^ (blockLen l - 1 - r'.val) = 0 := by
        refine (mul_eq_zero.mp ?_).resolve_left (pow_ne_zero s (hlam i))
        rw [Finset.mul_sum]; exact Eq.trans (Finset.sum_congr rfl fun l _ ↦ by ring) hipbar
      rw [hbar_zero]
      simp_rw [add_mul, Finset.sum_add_distrib, mul_add, Finset.mul_sum]
      rw [Finset.sum_add_distrib]
      have h1 : (∑ l : Fin m, ∑ r' : Fin (blockLen l),
          φ l (extLamCoord i ξ) (extMuCoord i ξ) *
            ((extLamCoord p ξ ^ s)⁻¹ * partialDeriv (extLamIdx p) (h l r') ξ *
              extLamCoord i ξ ^ (blockLen l - 1 - r'.val))) =
          (extLamCoord p ξ ^ s)⁻¹ * ∑ l : Fin m, φ l (extLamCoord i ξ) (extMuCoord i ξ) *
            ∑ r' : Fin (blockLen l), partialDeriv (extLamIdx p) (h l r') ξ *
              extLamCoord i ξ ^ (blockLen l - 1 - r'.val) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun r' _ ↦ by ring
      have h2 : (∑ l : Fin m, ∑ r' : Fin (blockLen l),
          φ l (extLamCoord i ξ) (extMuCoord i ξ) *
            ((s : ℝ) * (extLamCoord p ξ ^ (s + 1))⁻¹ * extMuCoord p ξ *
              partialDeriv (extMuIdx p) (h l r') ξ *
              extLamCoord i ξ ^ (blockLen l - 1 - r'.val))) =
          ((s : ℝ) * (extLamCoord p ξ ^ (s + 1))⁻¹ * extMuCoord p ξ) *
            ∑ l : Fin m, φ l (extLamCoord i ξ) (extMuCoord i ξ) *
              ∑ r' : Fin (blockLen l), partialDeriv (extMuIdx p) (h l r') ξ *
                extLamCoord i ξ ^ (blockLen l - 1 - r'.val) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun r' _ ↦ by ring
      rw [h1, h2, hip, hjeden]; ring
  exact congrFun (congrFun hfn_eq k) r

/-- Mutual Poisson-commutativity of the $s$-shifted Hamiltonians $\bar{h}_r^{(k)}$ with respect
to the canonical degenerate Poisson tensor $\bar{\pi}_0$ at $\mathfrak{M}_s(\xi)$. -/
theorem shiftedBlock_involution (blockLen : Fin m → ℕ)
    (hsum : ∑ k : Fin m, blockLen k = n) (hα : ∀ k, α ≤ blockLen k) (s : ℕ) (hs : s ≤ α)
    (φ₀ : ℝ → ℝ → ℝ) (φ : Fin m → ℝ → ℝ → ℝ)
    (h hbar : (k : Fin m) → Fin (blockLen k) → (Fin ((n + n) + m * α) → ℝ) → ℝ)
    {ξ : Fin ((n + n) + m * α) → ℝ} (hlam : ∀ p : Fin n, extLamCoord p ξ ≠ 0)
    (hdet : IsUnit (blockSepMatrix blockLen hsum φ ξ).det)
    (hφ₀ : ∀ i : Fin n, DifferentiableAt ℝ (fun uv : Fin 2 → ℝ ↦ φ₀ (uv 0) (uv 1))
      ![extLamCoord i ξ, extMuCoord i ξ])
    (hφ : ∀ (k : Fin m) (i : Fin n), DifferentiableAt ℝ
      (fun uv : Fin 2 → ℝ ↦ φ k (uv 0) (uv 1)) ![extLamCoord i ξ, extMuCoord i ξ])
    (hhbar : ∀ (k : Fin m) (r : Fin (blockLen k)),
      DifferentiableAt ℝ (hbar k r) (miuraMap blockLen hα s hs h ξ))
    (hbar_curve : ∀ᶠ yBar in 𝓝 (miuraMap blockLen hα s hs h ξ), ∀ i : Fin n,
      shiftedBlockSeparationCurve blockLen s φ₀ φ
        (extLamCoord i yBar) (extMuCoord i yBar) (fun k r ↦ hbar k r yBar)
        (fun k j ↦ extCasimirCoord k j yBar) = 0)
    (l k : Fin m) (r₁ : Fin (blockLen l)) (r₂ : Fin (blockLen k)) :
    noncanonicalBracket (fun _ ↦ piZeroMatrix n m α) (hbar l r₁) (hbar k r₂)
      (miuraMap blockLen hα s hs h ξ) = 0 := by
  set ξBar := miuraMap blockLen hα s hs h ξ
  set S := blockSepMatrix blockLen hsum φ ξ
  have hlamBar_eq : ∀ q : Fin n, extLamCoord q ξBar = extLamCoord q ξ :=
    fun q ↦ extLamCoord_miuraMap blockLen hα s hs h ξ q
  have hlamBar : ∀ q : Fin n, extLamCoord q ξBar ≠ 0 :=
    fun q ↦ by rw [hlamBar_eq]; exact hlam q
  have hmuBar' : ∀ i : Fin n,
      extLamCoord i ξBar ^ s * extMuCoord i ξBar = extMuCoord i ξ := fun i ↦ by
    rw [extLamCoord_miuraMap, extMuCoord_miuraMap, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero s (hlam i)), one_mul]
  have hpt' : ∀ i : Fin n,
      (![extLamCoord i ξBar, extLamCoord i ξBar ^ s * extMuCoord i ξBar] : Fin 2 → ℝ) =
        ![extLamCoord i ξ, extMuCoord i ξ] := fun i ↦ by
    ext ⟨j, hj⟩
    rcases j with _ | _ | _
    · exact hlamBar_eq i
    · exact hmuBar' i
    · omega
  have hS_inv := Matrix.nonsing_inv_mul S hdet
  have hsol : ∀ (p : Fin n) (c : ℝ) (w : Fin n → ℝ), S.mulVec w = c • Pi.single p (1 : ℝ) →
      ∀ (k' : Fin m) (r' : Fin (blockLen k')),
        w ((blockIdxEquiv blockLen hsum) ⟨k', r'⟩) =
          c * (S⁻¹.mulVec (Pi.single p (1 : ℝ))) ((blockIdxEquiv blockLen hsum) ⟨k', r'⟩) := by
    intro p c w hw k' r'
    have hw_eq : w = c • S⁻¹.mulVec (Pi.single p (1 : ℝ)) := by
      have h1 : w = (S⁻¹ * S).mulVec w := by rw [hS_inv, Matrix.one_mulVec]
      rw [h1, ← Matrix.mulVec_mulVec, hw, Matrix.mulVec_smul]
    rw [hw_eq, Pi.smul_apply, smul_eq_mul]
  let bMu : Fin n → ℝ := fun p ↦
    partialDeriv 1 (fun uv : Fin 2 → ℝ ↦ φ₀ (uv 0) (uv 1))
      ![extLamCoord p ξ, extMuCoord p ξ] +
    ∑ k' : Fin m,
      partialDeriv 1 (fun uv : Fin 2 → ℝ ↦ φ k' (uv 0) (uv 1))
        ![extLamCoord p ξ, extMuCoord p ξ] *
        (extLamCoord p ξ ^ s *
          shiftedBlockPoly (blockLen k') s (extLamCoord p ξ)
            (fun r' ↦ hbar k' r' ξBar) (fun j ↦ extCasimirCoord k' j ξBar))
  let bLam : Fin n → ℝ := fun p ↦ (extLamCoord p ξ ^ s)⁻¹ * (
    (partialDeriv 0 (fun uv : Fin 2 → ℝ ↦ φ₀ (uv 0) (uv 1))
        ![extLamCoord p ξ, extMuCoord p ξ] +
      partialDeriv 1 (fun uv : Fin 2 → ℝ ↦ φ₀ (uv 0) (uv 1))
        ![extLamCoord p ξ, extMuCoord p ξ] *
        ((s : ℝ) * extLamCoord p ξ ^ (s - 1) * extMuCoord p ξBar)) +
    ∑ k' : Fin m,
      ((partialDeriv 0 (fun uv : Fin 2 → ℝ ↦ φ k' (uv 0) (uv 1))
          ![extLamCoord p ξ, extMuCoord p ξ] +
        partialDeriv 1 (fun uv : Fin 2 → ℝ ↦ φ k' (uv 0) (uv 1))
          ![extLamCoord p ξ, extMuCoord p ξ] *
          ((s : ℝ) * extLamCoord p ξ ^ (s - 1) * extMuCoord p ξBar)) *
         (extLamCoord p ξ ^ s *
           shiftedBlockPoly (blockLen k') s (extLamCoord p ξ)
             (fun r' ↦ hbar k' r' ξBar) (fun j ↦ extCasimirCoord k' j ξBar)) +
       φ k' (extLamCoord p ξ) (extMuCoord p ξ) *
         deriv (fun t ↦ shiftedBlockPoly (blockLen k') s t
           (fun r' ↦ hbar k' r' ξBar) (fun j ↦ extCasimirCoord k' j ξBar) * t ^ s)
           (extLamCoord p ξ)))
  have hmu_eq : ∀ (p : Fin n) (k' : Fin m) (r' : Fin (blockLen k')),
      partialDeriv (extMuIdx p) (hbar k' r') ξBar =
        (-bMu p) * (S⁻¹.mulVec (Pi.single p (1 : ℝ)))
          ((blockIdxEquiv blockLen hsum) ⟨k', r'⟩) := by
    intro p k' r'
    let v : Fin n → ℝ := fun idx ↦
      let kr := (blockIdxEquiv blockLen hsum).symm idx
      partialDeriv (extMuIdx p) (hbar kr.1 kr.2) ξBar
    have hmul : S.mulVec v = (-bMu p) • Pi.single p (1 : ℝ) := by
      ext i
      have hdwa := partialDeriv_muBar_shifted_separation_eq blockLen s φ₀ φ hbar hlamBar
        (fun j ↦ by rw [hpt']; exact hφ₀ j) (fun m' j ↦ by rw [hpt']; exact hφ m' j)
        hhbar hbar_curve i p
      simp_rw [hpt', hmuBar', hlamBar_eq] at hdwa
      have hmv := blockSepMatrix_mulVec_apply blockLen hsum φ ξ
        (fun m' q' ↦ partialDeriv (extMuIdx p) (hbar m' q') ξBar) i
      change (S.mulVec v) i = _ at hmv
      by_cases hpi : p = i
      · subst hpi
        simp only [↓reduceIte] at hdwa
        simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
        dsimp only [bMu]
        linarith
      · simp only [hpi, ↓reduceIte, zero_add] at hdwa
        simp only [Pi.smul_apply, Pi.single_eq_of_ne (Ne.symm hpi), smul_eq_mul, mul_zero]
        linarith
    have hv := hsol p (-bMu p) v hmul k' r'
    dsimp only [v] at hv
    rwa [Equiv.symm_apply_apply] at hv
  have hlam_eq : ∀ (p : Fin n) (k' : Fin m) (r' : Fin (blockLen k')),
      partialDeriv (extLamIdx p) (hbar k' r') ξBar =
        (-bLam p) * (S⁻¹.mulVec (Pi.single p (1 : ℝ)))
          ((blockIdxEquiv blockLen hsum) ⟨k', r'⟩) := by
    intro p k' r'
    let v : Fin n → ℝ := fun idx ↦
      let kr := (blockIdxEquiv blockLen hsum).symm idx
      partialDeriv (extLamIdx p) (hbar kr.1 kr.2) ξBar
    have hmul : S.mulVec v = (-bLam p) • Pi.single p (1 : ℝ) := by
      ext i
      have hipbar := partialDeriv_lamBar_shifted_separation_eq blockLen s φ₀ φ hbar hlamBar
        (fun j ↦ by rw [hpt']; exact hφ₀ j) (fun m' j ↦ by rw [hpt']; exact hφ m' j)
        hhbar hbar_curve i p
      simp_rw [hpt', hmuBar', hlamBar_eq] at hipbar
      have hmv := blockSepMatrix_mulVec_apply blockLen hsum φ ξ
        (fun m' q' ↦ partialDeriv (extLamIdx p) (hbar m' q') ξBar) i
      change (S.mulVec v) i = _ at hmv
      have hsum_s : (∑ k' : Fin m, φ k' (extLamCoord i ξ) (extMuCoord i ξ) *
          (extLamCoord i ξ ^ s * ∑ q' : Fin (blockLen k'),
            partialDeriv (extLamIdx p) (hbar k' q') ξBar *
              extLamCoord i ξ ^ (blockLen k' - 1 - q'.val))) =
          extLamCoord i ξ ^ s * (S.mulVec v) i := by
        rw [hmv, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k' _ ↦ by ring
      rw [hsum_s] at hipbar
      have hscaled := congrArg ((extLamCoord i ξ ^ s)⁻¹ * ·) hipbar
      rw [mul_add, mul_zero, inv_mul_cancel_left₀ (pow_ne_zero s (hlam i))] at hscaled
      by_cases hpi : p = i
      · subst hpi
        simp only [↓reduceIte] at hscaled
        simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
        dsimp only [bLam]
        linarith
      · simp only [hpi, ↓reduceIte, mul_zero, zero_add] at hscaled
        simp only [Pi.smul_apply, Pi.single_eq_of_ne (Ne.symm hpi), smul_eq_mul, mul_zero]
        linarith
    have hv := hsol p (-bLam p) v hmul k' r'
    dsimp only [v] at hv
    rwa [Equiv.symm_apply_apply] at hv
  rw [noncanonicalBracket_piZeroMatrix_apply]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  rw [hlam_eq p l r₁, hmu_eq p k r₂, hmu_eq p l r₁, hlam_eq p k r₂]
  ring

/-- For every $s \le \alpha$, block $k$, and index $r$, the inverse Miura map
$\mathfrak{M}_s^{-1}$ pushes the Hamiltonian vector field $\bar{X}_r^{(k)}$ at
$\mathfrak{M}_s(\xi)$ onto $X_r^{(k)}$ at $\xi$. -/
theorem miura_preserves_hamiltonianVec (blockLen : Fin m → ℕ)
    (hsum : ∑ k : Fin m, blockLen k = n) (hα : ∀ k, α ≤ blockLen k) (s : ℕ) (hs : s ≤ α)
    (φ₀ : ℝ → ℝ → ℝ) (φ : Fin m → ℝ → ℝ → ℝ)
    (h hbar : (k : Fin m) → Fin (blockLen k) → (Fin ((n + n) + m * α) → ℝ) → ℝ)
    {ξ : Fin ((n + n) + m * α) → ℝ} (hlam : ∀ p : Fin n, extLamCoord p ξ ≠ 0)
    (hdet : IsUnit (blockSepMatrix blockLen hsum φ ξ).det)
    (hφ₀ : ∀ i : Fin n, DifferentiableAt ℝ (fun uv : Fin 2 → ℝ ↦ φ₀ (uv 0) (uv 1))
      ![extLamCoord i ξ, extMuCoord i ξ])
    (hφ : ∀ (k : Fin m) (i : Fin n), DifferentiableAt ℝ (fun uv : Fin 2 → ℝ ↦ φ k (uv 0) (uv 1))
      ![extLamCoord i ξ, extMuCoord i ξ])
    (hh : ∀ (k : Fin m) (r : Fin (blockLen k)), DifferentiableAt ℝ (h k r) ξ)
    (hhbar : ∀ (k : Fin m) (r : Fin (blockLen k)),
      DifferentiableAt ℝ (hbar k r) (miuraMap blockLen hα s hs h ξ))
    (hcurve : ∀ᶠ y in 𝓝 ξ, ∀ i : Fin n, blockSeparationCurve blockLen φ₀ φ
      (extLamCoord i y) (extMuCoord i y) (fun k r ↦ h k r y)
      (fun k j ↦ extCasimirCoord k j y) = 0)
    (hbar_curve : ∀ᶠ yBar in 𝓝 (miuraMap blockLen hα s hs h ξ), ∀ i : Fin n,
      shiftedBlockSeparationCurve blockLen s φ₀ φ
        (extLamCoord i yBar) (extMuCoord i yBar) (fun k r ↦ hbar k r yBar)
        (fun k j ↦ extCasimirCoord k j yBar) = 0)
    (k : Fin m) (r : Fin (blockLen k)) :
    (coordJacobianMatrix (miuraInv blockLen hα s hs hbar)
        (miuraMap blockLen hα s hs h ξ)).mulVec
      (noncanonicalHamiltonianVec (fun _ ↦ piZeroMatrix n m α) (hbar k r)
        (miuraMap blockLen hα s hs h ξ)) =
    noncanonicalHamiltonianVec (fun _ ↦ piZeroMatrix n m α) (h k r) ξ := by
  ext idx
  rcases extIdx_cases idx with ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨l, j, rfl⟩
  · rw [coordJacobianMatrix_miuraInv_mulVec_extLam,
      noncanonicalHamiltonianVec_piZeroMatrix_extLam,
      noncanonicalHamiltonianVec_piZeroMatrix_extLam]
    exact partialDeriv_hbar_mu blockLen hsum hα s hs φ₀ φ h hbar hlam hdet
      hφ₀ hφ hh hhbar hcurve hbar_curve p k r
  · rw [coordJacobianMatrix_miuraInv_mulVec_extMu,
      noncanonicalHamiltonianVec_piZeroMatrix_extLam,
      noncanonicalHamiltonianVec_piZeroMatrix_extMu,
      noncanonicalHamiltonianVec_piZeroMatrix_extMu,
      extLamCoord_miuraMap, extMuCoord_miuraMap,
      partialDeriv_hbar_mu blockLen hsum hα s hs φ₀ φ h hbar hlam hdet
        hφ₀ hφ hh hhbar hcurve hbar_curve p k r,
      partialDeriv_hbar_lam blockLen hsum hα s hs φ₀ φ h hbar hlam hdet
        hφ₀ hφ hh hhbar hcurve hbar_curve p k r]
    have hsc := shift_coeff_mul_inv_pow s (hlam p) (extMuCoord p ξ)
    have hinv_p : extLamCoord p ξ ^ s * (extLamCoord p ξ ^ s)⁻¹ = 1 :=
      mul_inv_cancel₀ (pow_ne_zero s (hlam p))
    have hdiff : (s : ℝ) * extLamCoord p ξ ^ (s - 1) * ((extLamCoord p ξ ^ s)⁻¹ * extMuCoord p ξ) -
        extLamCoord p ξ ^ s * ((s : ℝ) * (extLamCoord p ξ ^ (s + 1))⁻¹ * extMuCoord p ξ) = 0 := by
      calc _ = (extLamCoord p ξ ^ s * (extLamCoord p ξ ^ s)⁻¹) *
            ((s : ℝ) * extLamCoord p ξ ^ (s - 1) * ((extLamCoord p ξ ^ s)⁻¹ * extMuCoord p ξ)) -
            extLamCoord p ξ ^ s * ((s : ℝ) * (extLamCoord p ξ ^ (s + 1))⁻¹ * extMuCoord p ξ) := by
              rw [hinv_p, one_mul]
        _ = extLamCoord p ξ ^ s * (((s : ℝ) * extLamCoord p ξ ^ (s - 1) *
              ((extLamCoord p ξ ^ s)⁻¹ * extMuCoord p ξ) * (extLamCoord p ξ ^ s)⁻¹) -
              (s : ℝ) * (extLamCoord p ξ ^ (s + 1))⁻¹ * extMuCoord p ξ) := by ring
        _ = 0 := by rw [hsc, sub_self, mul_zero]
    calc _ = ((s : ℝ) * extLamCoord p ξ ^ (s - 1) * ((extLamCoord p ξ ^ s)⁻¹ * extMuCoord p ξ) -
            extLamCoord p ξ ^ s * ((s : ℝ) * (extLamCoord p ξ ^ (s + 1))⁻¹ * extMuCoord p ξ)) *
            partialDeriv (extMuIdx p) (h k r) ξ -
          (extLamCoord p ξ ^ s * (extLamCoord p ξ ^ s)⁻¹) *
            partialDeriv (extLamIdx p) (h k r) ξ := by ring
      _ = -partialDeriv (extLamIdx p) (h k r) ξ := by rw [hdiff, hinv_p]; ring
  · by_cases hj : j.val < s
    · rw [coordJacobianMatrix_miuraInv_mulVec_extCasimir_lt blockLen hα s hs hbar _ _ l hj,
        noncanonicalHamiltonianVec_piZeroMatrix_extCasimir]
      exact shiftedBlock_involution blockLen hsum hα s hs φ₀ φ h hbar hlam hdet hφ₀ hφ hhbar
        hbar_curve l k ⟨s - 1 - j.val, by have := hα l; omega⟩ r
    · rw [coordJacobianMatrix_miuraInv_mulVec_extCasimir_ge blockLen hα s hs hbar _ _ l hj,
        noncanonicalHamiltonianVec_piZeroMatrix_extCasimir,
        noncanonicalHamiltonianVec_piZeroMatrix_extCasimir]

/-- Unconditional non-degenerate multi-block ($m = 2$, $n = 2$, $n_1 = n_2 = 1$, $\alpha = 1$,
$s = 1$) joint-hypothesis witness for `miura_preserves_hamiltonianVec`, `miuraInv_left_inv`,
and `miuraInv_right_inv`, with nonzero Hamiltonian vector field. -/
theorem miura_preserves_hamiltonianVec_nondegenerate_witness :
    let blockLen : Fin 2 → ℕ := fun _ ↦ 1
    let hsum : ∑ k : Fin 2, blockLen k = 2 := by simp [blockLen]
    let hα : ∀ k : Fin 2, (1 : ℕ) ≤ blockLen k := fun _ ↦ le_rfl
    let hs : (1 : ℕ) ≤ 1 := le_rfl
    ∃ (φ₀ : ℝ → ℝ → ℝ) (φ : Fin 2 → ℝ → ℝ → ℝ)
      (h hbar : (k : Fin 2) → Fin (blockLen k) → (Fin ((2 + 2) + 2 * 1) → ℝ) → ℝ)
      (ξ : Fin ((2 + 2) + 2 * 1) → ℝ),
      (∀ p : Fin 2, extLamCoord p ξ ≠ 0) ∧
      IsUnit (blockSepMatrix blockLen hsum φ ξ).det ∧
      (∀ i : Fin 2, DifferentiableAt ℝ (fun uv : Fin 2 → ℝ ↦ φ₀ (uv 0) (uv 1))
        ![extLamCoord i ξ, extMuCoord i ξ]) ∧
      (∀ (k : Fin 2) (i : Fin 2), DifferentiableAt ℝ (fun uv : Fin 2 → ℝ ↦ φ k (uv 0) (uv 1))
        ![extLamCoord i ξ, extMuCoord i ξ]) ∧
      (∀ (k : Fin 2) (r : Fin (blockLen k)), DifferentiableAt ℝ (h k r) ξ) ∧
      (∀ (k : Fin 2) (r : Fin (blockLen k)),
        DifferentiableAt ℝ (hbar k r) (miuraMap blockLen hα 1 hs h ξ)) ∧
      (∀ᶠ y in 𝓝 ξ, ∀ i : Fin 2, blockSeparationCurve blockLen φ₀ φ
        (extLamCoord i y) (extMuCoord i y) (fun k r ↦ h k r y)
        (fun k j ↦ extCasimirCoord k j y) = 0) ∧
      (∀ᶠ yBar in 𝓝 (miuraMap blockLen hα 1 hs h ξ), ∀ i : Fin 2,
        shiftedBlockSeparationCurve blockLen 1 φ₀ φ
          (extLamCoord i yBar) (extMuCoord i yBar) (fun k r ↦ hbar k r yBar)
          (fun k j ↦ extCasimirCoord k j yBar) = 0) ∧
      miuraInv blockLen hα 1 hs hbar (miuraMap blockLen hα 1 hs h ξ) = ξ ∧
      miuraMap blockLen hα 1 hs h
        (miuraInv blockLen hα 1 hs hbar (miuraMap blockLen hα 1 hs h ξ)) =
        miuraMap blockLen hα 1 hs h ξ ∧
      (∀ (k : Fin 2) (r : Fin (blockLen k)),
        (coordJacobianMatrix (miuraInv blockLen hα 1 hs hbar)
            (miuraMap blockLen hα 1 hs h ξ)).mulVec
          (noncanonicalHamiltonianVec (fun _ ↦ piZeroMatrix 2 2 1) (hbar k r)
            (miuraMap blockLen hα 1 hs h ξ)) =
        noncanonicalHamiltonianVec (fun _ ↦ piZeroMatrix 2 2 1) (h k r) ξ) ∧
      noncanonicalHamiltonianVec (fun _ ↦ piZeroMatrix 2 2 1) (h 0 0) ξ ≠ 0 := by
  let blockLen : Fin 2 → ℕ := fun _ ↦ 1
  let hsum : ∑ k : Fin 2, blockLen k = 2 := by simp [blockLen]
  let hα : ∀ k : Fin 2, (1 : ℕ) ≤ blockLen k := fun _ ↦ le_rfl
  let hs : (1 : ℕ) ≤ 1 := le_rfl
  let φ₀ : ℝ → ℝ → ℝ := fun _ mu ↦ -mu
  let φ : Fin 2 → ℝ → ℝ → ℝ := ![fun lam _ ↦ lam, fun _ _ ↦ 1]
  let h : (k : Fin 2) → Fin (blockLen k) → (Fin ((2 + 2) + 2 * 1) → ℝ) → ℝ :=
    fun k _ y ↦
      if k = 0 then
        (extMuCoord 0 y - extMuCoord 1 y) / (extLamCoord 0 y - extLamCoord 1 y) -
          extCasimirCoord 0 0 y * (extLamCoord 0 y + extLamCoord 1 y) - extCasimirCoord 1 0 y
      else
        (extLamCoord 0 y * extMuCoord 1 y - extLamCoord 1 y * extMuCoord 0 y) /
          (extLamCoord 0 y - extLamCoord 1 y) +
          extCasimirCoord 0 0 y * (extLamCoord 0 y * extLamCoord 1 y)
  let hbar : (k : Fin 2) → Fin (blockLen k) → (Fin ((2 + 2) + 2 * 1) → ℝ) → ℝ :=
    fun k _ y ↦
      if k = 0 then
        (extMuCoord 0 y - extMuCoord 1 y) / (extLamCoord 0 y - extLamCoord 1 y) +
          extCasimirCoord 1 0 y / (extLamCoord 0 y * extLamCoord 1 y)
      else
        (extLamCoord 0 y * extMuCoord 1 y - extLamCoord 1 y * extMuCoord 0 y) /
          (extLamCoord 0 y - extLamCoord 1 y) - extCasimirCoord 0 0 y -
          extCasimirCoord 1 0 y * (extLamCoord 0 y + extLamCoord 1 y) /
            (extLamCoord 0 y * extLamCoord 1 y)
  let ξ : Fin ((2 + 2) + 2 * 1) → ℝ := extPhaseCoord ![1, 2] ![1, 0] (fun _ _ ↦ 0)
  let ξBar := miuraMap blockLen hα 1 hs h ξ
  have hlam0 : extLamCoord 0 ξ = 1 := by simp [ξ]
  have hlam1 : extLamCoord 1 ξ = 2 := by simp [ξ]
  have hlamBar0 : extLamCoord 0 ξBar = 1 := by simp [ξBar, hlam0]
  have hlamBar1 : extLamCoord 1 ξBar = 2 := by simp [ξBar, hlam1]
  have hlam : ∀ p : Fin 2, extLamCoord p ξ ≠ 0 := by
    intro p; fin_cases p <;> simp [hlam0, hlam1]
  have hdet : IsUnit (blockSepMatrix blockLen hsum φ ξ).det := by
    refine (Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.mulVec_injective_iff_isUnit.mp fun v₁ v₂ hvw ↦ ?_)
    let a₁ : (k : Fin 2) → Fin (blockLen k) → ℝ :=
      fun k r ↦ v₁ (blockIdxEquiv blockLen hsum ⟨k, r⟩)
    let a₂ : (k : Fin 2) → Fin (blockLen k) → ℝ :=
      fun k r ↦ v₂ (blockIdxEquiv blockLen hsum ⟨k, r⟩)
    have hv₁ : (fun idx ↦ let kr := (blockIdxEquiv blockLen hsum).symm idx; a₁ kr.1 kr.2) = v₁ :=
      funext fun idx ↦ by dsimp only [a₁]; rw [Equiv.apply_symm_apply]
    have hv₂ : (fun idx ↦ let kr := (blockIdxEquiv blockLen hsum).symm idx; a₂ kr.1 kr.2) = v₂ :=
      funext fun idx ↦ by dsimp only [a₂]; rw [Equiv.apply_symm_apply]
    have hrow : ∀ i : Fin 2,
        extLamCoord i ξ * a₁ 0 0 + a₁ 1 0 = extLamCoord i ξ * a₂ 0 0 + a₂ 1 0 := fun i ↦ by
      have h1 := blockSepMatrix_mulVec_apply blockLen hsum φ ξ a₁ i
      have h2 := blockSepMatrix_mulVec_apply blockLen hsum φ ξ a₂ i
      rw [hv₁] at h1; rw [hv₂] at h2
      have heq := congrFun hvw i
      rw [h1, h2] at heq
      simpa [Fin.sum_univ_two, φ, blockLen] using heq
    have hr0 := hrow 0; have hr1 := hrow 1
    rw [hlam0] at hr0; rw [hlam1] at hr1
    have ha0 : a₁ 0 0 = a₂ 0 0 := by linarith
    have ha1 : a₁ 1 0 = a₂ 1 0 := by linarith
    have ha : a₁ = a₂ := funext fun k ↦ funext fun r ↦ by
      obtain rfl : r = 0 := Fin.eq_zero r
      exact Fin.cases ha0 (fun j ↦ by obtain rfl : j = 0 := Fin.eq_zero j; exact ha1) k
    funext idx
    rw [← hv₁, ← hv₂]; exact congrFun (congrFun ha _) _
  have hφ₀ : ∀ i : Fin 2, DifferentiableAt ℝ (fun uv : Fin 2 → ℝ ↦ φ₀ (uv 0) (uv 1))
      ![extLamCoord i ξ, extMuCoord i ξ] :=
    fun i ↦ (differentiableAt_apply 1 _).neg
  have hφ : ∀ (k : Fin 2) (i : Fin 2), DifferentiableAt ℝ (fun uv : Fin 2 → ℝ ↦ φ k (uv 0) (uv 1))
      ![extLamCoord i ξ, extMuCoord i ξ] := fun k i ↦ by
    fin_cases k
    · exact differentiableAt_apply 0 _
    · exact differentiableAt_const 1
  have hdiff_sub_ξ : extLamCoord 0 ξ - extLamCoord 1 ξ ≠ 0 := by rw [hlam0, hlam1]; norm_num
  have hdiff_sub_ξBar : extLamCoord 0 ξBar - extLamCoord 1 ξBar ≠ 0 := by
    rw [hlamBar0, hlamBar1]; norm_num
  have hprod_ξBar : extLamCoord 0 ξBar * extLamCoord 1 ξBar ≠ 0 := by
    rw [hlamBar0, hlamBar1]; norm_num
  have hh : ∀ (k : Fin 2) (r : Fin (blockLen k)), DifferentiableAt ℝ (h k r) ξ := by
    have dl0 := differentiableAt_extLamCoord (n := 2) (m := 2) (α := 1) 0 ξ
    have dl1 := differentiableAt_extLamCoord (n := 2) (m := 2) (α := 1) 1 ξ
    have dm0 := differentiableAt_extMuCoord (n := 2) (m := 2) (α := 1) 0 ξ
    have dm1 := differentiableAt_extMuCoord (n := 2) (m := 2) (α := 1) 1 ξ
    have dc0 := differentiableAt_extCasimirCoord (n := 2) (m := 2) (α := 1) 0 0 ξ
    have dc1 := differentiableAt_extCasimirCoord (n := 2) (m := 2) (α := 1) 1 0 ξ
    intro k r; fin_cases k
    · change DifferentiableAt ℝ (fun y ↦
        (extMuCoord 0 y - extMuCoord 1 y) / (extLamCoord 0 y - extLamCoord 1 y) -
          extCasimirCoord 0 0 y * (extLamCoord 0 y + extLamCoord 1 y) -
          extCasimirCoord 1 0 y) ξ
      simp_rw [div_eq_mul_inv]
      exact (((dm0.fun_sub dm1).fun_mul ((dl0.fun_sub dl1).inv hdiff_sub_ξ)).fun_sub
        (dc0.fun_mul (dl0.fun_add dl1))).fun_sub dc1
    · change DifferentiableAt ℝ (fun y ↦
        (extLamCoord 0 y * extMuCoord 1 y - extLamCoord 1 y * extMuCoord 0 y) /
          (extLamCoord 0 y - extLamCoord 1 y) +
          extCasimirCoord 0 0 y * (extLamCoord 0 y * extLamCoord 1 y)) ξ
      simp_rw [div_eq_mul_inv]
      exact (((dl0.fun_mul dm1).fun_sub (dl1.fun_mul dm0)).fun_mul
        ((dl0.fun_sub dl1).inv hdiff_sub_ξ)).fun_add (dc0.fun_mul (dl0.fun_mul dl1))
  have hhbar : ∀ (k : Fin 2) (r : Fin (blockLen k)), DifferentiableAt ℝ (hbar k r) ξBar := by
    have dl0 := differentiableAt_extLamCoord (n := 2) (m := 2) (α := 1) 0 ξBar
    have dl1 := differentiableAt_extLamCoord (n := 2) (m := 2) (α := 1) 1 ξBar
    have dm0 := differentiableAt_extMuCoord (n := 2) (m := 2) (α := 1) 0 ξBar
    have dm1 := differentiableAt_extMuCoord (n := 2) (m := 2) (α := 1) 1 ξBar
    have dc0 := differentiableAt_extCasimirCoord (n := 2) (m := 2) (α := 1) 0 0 ξBar
    have dc1 := differentiableAt_extCasimirCoord (n := 2) (m := 2) (α := 1) 1 0 ξBar
    intro k r; fin_cases k
    · change DifferentiableAt ℝ (fun y ↦
        (extMuCoord 0 y - extMuCoord 1 y) / (extLamCoord 0 y - extLamCoord 1 y) +
          extCasimirCoord 1 0 y / (extLamCoord 0 y * extLamCoord 1 y)) ξBar
      simp_rw [div_eq_mul_inv]
      exact ((dm0.fun_sub dm1).fun_mul ((dl0.fun_sub dl1).inv hdiff_sub_ξBar)).fun_add
        (dc1.fun_mul ((dl0.fun_mul dl1).inv hprod_ξBar))
    · change DifferentiableAt ℝ (fun y ↦
        (extLamCoord 0 y * extMuCoord 1 y - extLamCoord 1 y * extMuCoord 0 y) /
          (extLamCoord 0 y - extLamCoord 1 y) - extCasimirCoord 0 0 y -
          extCasimirCoord 1 0 y * (extLamCoord 0 y + extLamCoord 1 y) /
            (extLamCoord 0 y * extLamCoord 1 y)) ξBar
      simp_rw [div_eq_mul_inv]
      exact ((((dl0.fun_mul dm1).fun_sub (dl1.fun_mul dm0)).fun_mul
        ((dl0.fun_sub dl1).inv hdiff_sub_ξBar)).fun_sub dc0).fun_sub
        ((dc1.fun_mul (dl0.fun_add dl1)).fun_mul ((dl0.fun_mul dl1).inv hprod_ξBar))
  have hcurve : ∀ᶠ y in 𝓝 ξ, ∀ i : Fin 2, blockSeparationCurve blockLen φ₀ φ
      (extLamCoord i y) (extMuCoord i y) (fun k r ↦ h k r y)
      (fun k j ↦ extCasimirCoord k j y) = 0 := by
    have hcont : ContinuousAt (fun y ↦ extLamCoord 0 y - extLamCoord 1 y) ξ :=
      ((differentiableAt_extLamCoord 0 ξ).fun_sub (differentiableAt_extLamCoord 1 ξ)).continuousAt
    filter_upwards [hcont.eventually_ne hdiff_sub_ξ] with y hne
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;>
    · simp only [blockSeparationCurve_apply, blockPoly_apply, Fin.sum_univ_two, Fin.sum_univ_one,
        Fin.val_zero, Nat.add_zero, Nat.sub_self, pow_zero, pow_one, mul_one,
        φ₀, φ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, h, blockLen,
        ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one]
      field_simp [hne]; ring
  have hbar_curve : ∀ᶠ yBar in 𝓝 ξBar, ∀ i : Fin 2,
      shiftedBlockSeparationCurve blockLen 1 φ₀ φ
        (extLamCoord i yBar) (extMuCoord i yBar) (fun k r ↦ hbar k r yBar)
        (fun k j ↦ extCasimirCoord k j yBar) = 0 := by
    have hne0 : ∀ᶠ yBar in 𝓝 ξBar, extLamCoord 0 yBar ≠ 0 :=
      (differentiableAt_extLamCoord 0 ξBar).continuousAt.eventually_ne (by rw [hlamBar0]; norm_num)
    have hne1 : ∀ᶠ yBar in 𝓝 ξBar, extLamCoord 1 yBar ≠ 0 :=
      (differentiableAt_extLamCoord 1 ξBar).continuousAt.eventually_ne (by rw [hlamBar1]; norm_num)
    have hne01 : ∀ᶠ yBar in 𝓝 ξBar, extLamCoord 0 yBar - extLamCoord 1 yBar ≠ 0 :=
      ((differentiableAt_extLamCoord 0 ξBar).fun_sub
        (differentiableAt_extLamCoord 1 ξBar)).continuousAt.eventually_ne hdiff_sub_ξBar
    filter_upwards [hne0, hne1, hne01] with yBar h0 h1 h01
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;>
    · simp only [shiftedBlockSeparationCurve_apply, shiftedBlockPoly_apply, Fin.sum_univ_two,
        Fin.sum_univ_one, Fin.val_zero, Nat.not_le.mpr Nat.zero_lt_one, ↓reduceIte,
        Nat.sub_self, Nat.sub_zero, pow_zero, pow_one, mul_one, φ₀, φ, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, hbar, blockLen, Fin.one_eq_zero_iff,
        OfNat.ofNat_ne_one]
      field_simp [h0, h1, h01]; ring
  have hleft : miuraInv blockLen hα 1 hs hbar ξBar = ξ :=
    miuraInv_left_inv blockLen hsum hα 1 hs φ₀ φ h hbar hlam hdet
      hcurve.self_of_nhds hbar_curve.self_of_nhds
  have hright : miuraMap blockLen hα 1 hs h (miuraInv blockLen hα 1 hs hbar ξBar) = ξBar :=
    miuraInv_right_inv blockLen hsum hα 1 hs φ₀ φ h hbar
      (fun p ↦ by rw [extLamCoord_miuraMap]; exact hlam p)
      (by rw [hleft]; exact hdet) hbar_curve.self_of_nhds (by rw [hleft]; exact hcurve.self_of_nhds)
  have hpush : ∀ (k : Fin 2) (r : Fin (blockLen k)),
      (coordJacobianMatrix (miuraInv blockLen hα 1 hs hbar) ξBar).mulVec
        (noncanonicalHamiltonianVec (fun _ ↦ piZeroMatrix 2 2 1) (hbar k r) ξBar) =
      noncanonicalHamiltonianVec (fun _ ↦ piZeroMatrix 2 2 1) (h k r) ξ :=
    fun k r ↦ miura_preserves_hamiltonianVec blockLen hsum hα 1 hs φ₀ φ h hbar hlam hdet
      hφ₀ hφ hh hhbar hcurve hbar_curve k r
  have hnonzero : noncanonicalHamiltonianVec (fun _ ↦ piZeroMatrix 2 2 1) (h 0 0) ξ ≠ 0 := by
    intro hzero
    have hcomp0 := congrFun hzero (extLamIdx 0)
    rw [noncanonicalHamiltonianVec_piZeroMatrix_extLam, Pi.zero_apply] at hcomp0
    have hd0 := partialDeriv_mu_separation_eq blockLen φ₀ φ h hlam hφ₀ hφ hh hcurve 0 0
    have hd1 := partialDeriv_mu_separation_eq blockLen φ₀ φ h hlam hφ₀ hφ hh hcurve 1 0
    have hdφ₀ : ∀ x : Fin 2 → ℝ,
        partialDeriv 1 (fun uv : Fin 2 → ℝ ↦ φ₀ (uv 0) (uv 1)) x = -1 := fun x ↦ by
      have hneg := partialDeriv_neg (n := 2) 1 (f := fun uv : Fin 2 → ℝ ↦ uv 1) x
      rw [partialDeriv_coord_self] at hneg
      exact hneg
    have hdφ_zero : ∀ (k : Fin 2) (x : Fin 2 → ℝ),
        partialDeriv 1 (fun uv : Fin 2 → ℝ ↦ φ k (uv 0) (uv 1)) x = 0 := fun k x ↦ by
      refine Fin.cases ?_ (fun j ↦ ?_) k
      · exact partialDeriv_coord_of_ne (by decide : (1 : Fin 2) ≠ 0) x
      · fin_cases j; exact partialDeriv_const 1 1 x
    simp only [Fin.sum_univ_two, Fin.sum_univ_one, Fin.val_zero, Nat.sub_self,
      pow_zero, mul_one, ↓reduceIte, Fin.zero_eq_one_iff, OfNat.ofNat_ne_one, hdφ₀, hdφ_zero,
      zero_mul, add_zero, zero_add, φ, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, blockLen, hlam0, hlam1] at hd0 hd1
    linarith
  exact ⟨φ₀, φ, h, hbar, ξ, hlam, hdet, hφ₀, hφ, hh, hhbar, hcurve, hbar_curve,
    hleft, hright, hpush, hnonzero⟩

end MiuraTheoremSix

end Papers.arxiv_2401_04673
